"""Viewer data contracts exercised with synthetic station responses and a temporary database."""

import json
import tempfile
import threading
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from http.client import HTTPConnection
from pathlib import Path
from unittest.mock import patch

from viewer import aggregation
from viewer.server import ThreadingHTTPServer, ViewerHandler, _node_candidate_from_body
from viewer.storage import ConfigStore


class ViewerDataTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.store = ConfigStore(Path(temp.name) / "viewer.db")
        self.node = self.store.upsert_node({"base_url": "http://station.invalid", "token": "fixture"})
        self.points = [{"ts": 1}, {"ts": 2}]
        self.offline = False

    def station_response(self, base, token, path, **kwargs):
        self.assertEqual(token, "fixture")
        if self.offline:
            return None, "offline", None
        if path == "/api/v1/snapshot":
            return {"data": {"drones": [{"sn": "TEST", "rssi": -65, "age": 1}],
                             "meta": {"base_name": "Test", "sniff_state": "ok"}}}, None, 200
        if path == "/api/v1/tracks/TEST":
            return {"track": self.points, "tracks": {"aircraft": self.points, "operator": [{"ts": 1}]}}, None, 200
        if path.startswith("/api/v1/metrics"):
            return {"items": [{"ts": 1, "temp": 42, "cpu": 8, "mem": 26}]}, None, 200
        self.fail(f"unexpected station path: {path}")

    def test_http_page_routes_preserve_track_groups_and_refresh_live_detail(self):
        class Handler(ViewerHandler):
            store = self.store
            def log_message(self, *args):
                pass

        with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
            t = threading.Thread(target=server.serve_forever, daemon=True)
            t.start()
            try:
                def get(path):
                    with closing(HTTPConnection(*server.server_address, timeout=3)) as client:
                        client.request("GET", path)
                        response = client.getresponse()
                        self.assertEqual(response.status, 200)
                        return json.loads(response.read())
                with patch.object(aggregation, "_fetch_json", side_effect=self.station_response) as fetch:
                    detail = get("/api/drones/get?sn=TEST&include_tracks=0")
                    self.assertEqual(detail["item"]["sn"], "TEST")
                    self.assertNotIn("tracks", detail)
                    self.assertEqual(fetch.call_count, 1)
                    tracks = get("/api/tracks/get?sn=TEST&limit=1")
                    self.assertEqual(tracks["count_total"], 2)
                    self.assertEqual([p["ts"] for p in tracks["track"]], [2])
                    self.assertEqual([p["ts"] for p in tracks["tracks"]["operator"]], [1])
                    self.points.append({"ts": 3})
                    self.assertEqual(get("/api/v1/drones/TEST")["track_count"], 3)
                    node = get("/api/aggregate")["nodes"][0]
                    self.assertEqual(node["service"]["sniff_state"], "ok")
                    self.assertEqual(node["host"]["temperature_c"], 42)
            finally:
                server.shutdown()
                t.join(3)

    def test_password_page_and_session_round_trip(self):
        self.store.save_auth_config({"enabled": True, "username": "test", "password": "test-pass"})

        class Handler(ViewerHandler):
            store = self.store
            def log_message(self, *args):
                pass

        with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                def request(method, path, body=None, headers=None):
                    with closing(HTTPConnection(*server.server_address, timeout=3)) as client:
                        client.request(method, path, body=body, headers=headers or {})
                        response = client.getresponse()
                        return response.status, response.headers, response.read()

                status, headers, _ = request("GET", "/nodes")
                self.assertEqual(status, 302)
                status, _, form = request("GET", headers["Location"])
                self.assertEqual(status, 200)
                self.assertIn(b"/api/login", form)
                status, headers, _ = request("POST", "/api/login", json.dumps({"username": "test", "password": "test-pass"}))
                self.assertEqual(status, 200)
                cookie = {"Cookie": headers["Set-Cookie"].split(";")[0]}
                status, _, session = request("GET", "/api/session", headers=cookie)
                self.assertEqual(status, 200)
                self.assertEqual(json.loads(session)["subject"], "test")
                self.assertEqual(request("GET", "/login?next=/nodes", headers=cookie)[1]["Location"], "/nodes")
                self.assertEqual(request("POST", "/api/logout", headers=cookie)[0], 200)
                self.assertEqual(request("GET", "/api/nodes", headers=cookie)[0], 401)
            finally:
                server.shutdown()
                thread.join(3)

    def test_failed_history_refresh_keeps_complete_cache(self):
        with patch.object(aggregation, "_fetch_json", side_effect=self.station_response):
            first = aggregation.aggregate_history(self.store)
            self.assertEqual(first["items"][0]["operator_track_count"], 1)
            self.offline = True
            self.assertFalse(aggregation.aggregate_history(self.store, force=True)["ok"])
            cached = aggregation.aggregate_history(self.store)
            self.assertTrue(cached["cached"])
            self.assertEqual(cached["items"], first["items"])
            self.assertFalse(aggregation.aggregate_track_for_sn(self.store, "TEST")["ok"])

    def test_node_change_invalidates_in_flight_history(self):
        generation = self.store.get_setting("cache.generation", "0")
        self.store.delete_node(self.node["id"])
        self.store.set_cache_payload("history.aggregate", {"items": ["stale"]}, 24, generation=generation)
        self.assertIsNone(self.store.get_cache_payload("history.aggregate"))

    def test_transient_disconnect_marks_observations_lost_until_recovery_or_expiry(self):
        with patch.object(aggregation, "_fetch_json", side_effect=self.station_response):
            aggregation.aggregate_nodes(self.store)
            self.offline = True
            lost = aggregation.aggregate_nodes(self.store, force=True)
            self.assertFalse(lost["nodes"][0]["ok"])
            self.assertTrue(lost["drones"][0]["viewer_stale"])
            self.assertEqual(lost["online_drone_count"], 0)
            with patch.object(aggregation.time, "time", return_value=lost["fetched_at"] + 61):
                self.assertEqual(aggregation.aggregate_nodes(self.store, force=True)["drones"], [])
            self.offline = False
            aggregation.aggregate_nodes(self.store, force=True)
        with patch.object(aggregation, "_fetch_json", return_value=({"data": {"drones": []}}, None, 200)):
            self.assertEqual(aggregation.aggregate_nodes(self.store, force=True)["drones"], [])

    def test_empty_snapshot_and_concurrent_refresh(self):
        started = threading.Event()
        release = threading.Event()

        def empty(*args):
            started.set()
            release.wait(3)
            return {"data": {"drones": []}}, None, 200

        with patch.object(aggregation, "_fetch_json", side_effect=empty) as fetch:
            with ThreadPoolExecutor(4) as pool:
                futures = [pool.submit(aggregation.aggregate_nodes, self.store) for _ in range(4)]
                self.assertTrue(started.wait(3))
                release.set()
            self.assertTrue(all(f.result()["online_node_count"] == 1 for f in futures))
            self.assertEqual(fetch.call_count, 1)

    def test_settings_rollback_and_section_updates(self):
        self.store.save_settings({"auth": {"enabled": True, "password": "test-pass"},
                                  "map": {"base_name": "Test"}})
        session = self.store.create_session("admin")
        with self.assertRaises(ValueError):
            self.store.save_settings({"auth": {"enabled": False}, "map": {"base_lat": 91}})
        self.assertTrue(self.store.auth_config()["enabled"])
        self.assertEqual(self.store.session_subject(session), "admin")
        self.store.save_settings({"map": {"base_zoom": 10}})
        self.assertEqual(self.store.map_config()["base_name"], "Test")
        self.assertTrue(self.store.auth_config()["enabled"])
        self.store.save_settings({"auth": {"password": "new-test-pass"}})
        self.assertIsNone(self.store.session_subject(session))

    def test_editing_node_keeps_token_on_same_address_only(self):
        body = {"id": self.node["id"], "base_url": self.node["base_url"]}
        self.assertEqual(_node_candidate_from_body(self.store, body)["token"], "fixture")
        self.store.upsert_node({"base_url": self.node["base_url"]})
        self.assertEqual(self.store.list_nodes(True)[0]["token"], "fixture")
        body["base_url"] = "http://new-station.invalid"
        self.assertFalse(_node_candidate_from_body(self.store, body)["token"])
        self.store.upsert_node(body)
        self.assertFalse(self.store.list_nodes(True)[0]["token_configured"])


if __name__ == "__main__":
    unittest.main()
