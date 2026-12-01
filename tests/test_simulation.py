import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from station_edition.light_rid.runtime import create_runtime_context, load_namespace


def simulation_namespace():
    return load_namespace(
        create_runtime_context(
            chunk_files=(
                "common_core.py",
                "hardware_core.py",
                "scan_core.py",
                "process_core.py",
                "simulation_core.py",
            ),
            module_name="station_edition.light_rid._test_simulation",
        )
    )


class SimulationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ns = simulation_namespace()

    def tearDown(self):
        self.ns["simulation_stop"]()
        self.ns["state_table"].clear()
        self.ns["history_table"].clear()

    def _start_memory(self, body=None):
        payload = {"transport": "memory", "center_lat": 30.0, "center_lon": 121.0}
        payload.update(body or {})
        return self.ns["simulation_start"](payload)

    def test_simulated_targets_appear_in_lightweight_snapshot_only_in_memory(self):
        result = self._start_memory({
            "count": 3,
            "pattern": "circle",
            "center_lat": 30.0,
            "center_lon": 121.0,
            "radius_m": 250,
            "speed_mps": 10,
        })

        self.assertTrue(result["ok"])
        self.assertEqual(3, result["count"])
        rows = [
            row for row in self.ns["_state_snapshot"](lightweight=True)["drones"]
            if row.get("capture_type") == "simulation"
        ]
        self.assertEqual(3, len(rows))
        self.assertTrue(all(len(row["sn"]) == 20 for row in rows))
        self.assertEqual({}, self.ns["history_table"])

    def test_stop_removes_simulated_targets_without_touching_real_target(self):
        self.ns["state_table"]["REAL-TARGET"] = {"sn": "REAL-TARGET"}
        self._start_memory({"count": 2})

        result = self.ns["simulation_stop"]()

        self.assertEqual(2, result["removed"])
        self.assertIn("REAL-TARGET", self.ns["state_table"])
        self.assertFalse(any(entry.get("_simulation") for entry in self.ns["state_table"].values()))

    def test_rejects_invalid_scenario(self):
        result = self._start_memory({"count": 101})
        self.assertFalse(result["ok"])
        self.assertIn("between 1 and 100", result["error"])

    def test_defaults_to_configured_base_station_coordinates(self):
        self.ns["WEB_CFG"] = {"base_lat": 31.25, "base_lon": 121.5}
        result = self.ns["simulation_start"]({"transport": "memory", "count": 1})
        self.assertTrue(result["ok"])
        self.assertEqual(31.25, result["options"]["center_lat"])
        self.assertEqual(121.5, result["options"]["center_lon"])

    def test_missing_base_station_coordinates_has_no_hardcoded_fallback(self):
        self.ns["WEB_CFG"] = {}
        result = self.ns["simulation_start"]({"transport": "memory", "count": 1})
        self.assertFalse(result["ok"])
        self.assertIn("not configured", result["error"])

    def test_default_transport_uses_memory_with_capture_running(self):
        with patch.dict(self.ns, {"_sniff_health_meta": lambda *args: {"state": "ok", "msg": "receiving"}}):
            result = self.ns["simulation_start"]({
                "center_lat": 30.0, "center_lon": 121.0, "pattern": "line", "speed_mps": 0,
            })
            self.assertTrue(result["ok"])
            self.assertEqual("memory", result["options"]["transport"])
            snapshot = self.ns["_state_snapshot"](lightweight=True)
            self.assertEqual("ok", snapshot["meta"]["sniff_state"])
            self.assertEqual(3, len(snapshot["drones"]))

    def test_unsupported_transport_keeps_active_scenario(self):
        current = self._start_memory({"count": 1})
        for value in ("network", "invalid"):
            with self.subTest(value=value):
                result = self.ns["simulation_start"]({"transport": value})
                self.assertFalse(result["ok"])
                self.assertIn("memory", result["error"])
                self.assertEqual(current["targets"], self.ns["simulation_status"]()["targets"])

    def test_received_target_supersedes_simulated_target_with_same_serial(self):
        simulated = self._start_memory({"count": 1})
        sn = simulated["targets"][0]
        decoded = {
            "basic_id": {"uas_id": sn, "id_type": "Serial"},
            "location": {"lat": 30.25, "lon": 121.25, "alt_geodetic": 20},
        }
        with tempfile.TemporaryDirectory() as tmp, patch.dict(self.ns, {
            "HISTORY_STORE_PATH": str(Path(tmp) / "history.db"),
            "queue_online_notification": lambda *args, **kwargs: None,
            "queue_zone_alarm_notification": lambda *args, **kwargs: None,
            "_fmt": lambda value, *args: str(value),
        }):
            try:
                self.ns["state_update"]("02:00:00:00:00:01", decoded, -42, 6, False, 123)
                self.ns["simulation_stop"]()
                live = self.ns["state_table"][sn]
                self.assertFalse(live.get("_simulation"))
                self.assertEqual(1, live["pkt_count"])
                self.assertEqual([30.25], [p["lat"] for p in self.ns["history_table"][sn]["track"]])
            finally:
                self.ns["_history_db_close_locked"]()


if __name__ == "__main__":
    unittest.main()
