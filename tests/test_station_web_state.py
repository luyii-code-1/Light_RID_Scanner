import json
import os
import re
import shutil
import subprocess
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from station_edition.light_rid.runtime import create_runtime_context, load_namespace


class StationWebStateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = load_namespace(create_runtime_context())

    def test_pages_and_assets_from_separate_service_directory(self):
        root = Path(__file__).resolve().parents[1]
        ctx = create_runtime_context(entrypoint=root / "station_edition" / "run.py")
        ns = load_namespace(ctx)
        with tempfile.TemporaryDirectory() as service_dir:
            previous = os.getcwd()
            try:
                os.chdir(service_dir)
                ns["APP_CONFIG_PATH"] = os.path.join(service_dir, "config.json")
                self.assertIn('id="mobile-map"', ns["_build_mobile_html"]())
                self.assertIn("/assets/vue/station-settings.js?v=", ns["_build_settings_html"]())
                self.assertIn("/assets/vue/rid-home.js?v=", ns["_build_html"]())
                self.assertEqual((root / "EULA.md").read_text("utf-8").strip(), ns["_load_eula_markdown"]())
            finally:
                os.chdir(previous)

    def test_home_snapshot_initial_delta_and_expiry(self):
        ns = self.runtime
        ns["ap_buf"].append("sample AP event")
        ns["ap_seq"] += 1
        ns["ap_table"]["sample"] = {"mac": "sample", "last_seen_wall_ts": time.time()}
        ns["ap_list_seq"] += 1
        initial = ns["_state_snapshot"](lightweight=True)
        self.assertEqual(["sample AP event"], initial["logs"])
        self.assertEqual(1, initial["aps_total"])
        self.assertEqual("sample", initial["aps"][0]["mac"])
        previous = {"known_aps_seq": initial["aps_seq"], "known_logs_seq": initial["logs_seq"]}
        delta = ns["_state_snapshot"](lightweight=True, **previous)
        self.assertNotIn("logs", delta)
        self.assertNotIn("aps", delta)
        ns["ap_table"]["sample"]["last_seen_wall_ts"] -= 4 * ns["AP_STALE_TIMEOUT"]
        expired = ns["_state_snapshot"](lightweight=True, **previous)
        self.assertEqual([], expired["aps"])
        self.assertEqual(0, expired["aps_total"])
        self.assertGreater(expired["aps_seq"], initial["aps_seq"])

    def test_config_and_rollback_agree_after_concurrent_saves(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "config.json"
            with ThreadPoolExecutor(max_workers=4) as pool:
                results = list(pool.map(
                    lambda i: self.runtime["save_app_config"](str(path), {"revision": i}),
                    range(12),
                ))
            self.assertTrue(all(ok for ok, message in results))
            saved = json.loads(path.read_text("utf-8"))
            backup = json.loads(Path(str(path) + self.runtime["CONFIG_ROLLBACK_SUFFIX"]).read_text("utf-8"))
            self.assertEqual(saved, backup)
            self.assertIn(saved["revision"], range(12))

    def test_page_destinations_preserve_local_query(self):
        target = '/settings?tab=map&name="base"'
        for builder in ("_build_login_html", "_build_eula_html"):
            page = self.runtime[builder](target)
            self.assertIn('data-next="/settings?tab=map&amp;name=&quot;base&quot;"', page)
            self.assertNotIn(target, page)

    @unittest.skipUnless(shutil.which("node"), "Node.js is required for mobile page state tests")
    def test_mobile_detail_race_and_live_frames(self):
        html = self.runtime["_build_mobile_html"]()
        handlers = []
        for name in ("selectSn", "onData", "refreshLogs"):
            pattern = rf"^  (?:async )?function {name}\([^\n]*\n.*?^  \}}"
            handlers.append(re.search(pattern, html, re.M | re.S).group())
        scenario = """
        const assert = require('node:assert/strict');
        const state = {detailRequest:0, selectedSn:'', loading:{}, panel:'list', details:{},
                       tracks:{}, logs:['saved'], rows:[], mapRows:[], meta:{}};
        const requests = [], drawn = [];
        function fetchJson(url){return new Promise(resolve => requests.push({url, resolve}));}
        function drawTracks(sn){drawn.push(sn);}
        function clearTrackLayers(){} function renderList(){} function renderDetail(){}
        function setMapLoading(){} function renderMap(){} function syncMapApiRisk(){}
        function applyTileLayer(){} function renderSummary(){} function renderLogs(){}
        (async () => {
          const a = selectSn('A', false), b = selectSn('B', false);
          assert.ok(requests.every(r => r.url.includes('include_tracks=1')));
          requests[0].resolve({item:{sn:'A'}}); await a;
          assert.equal(state.loading.detail,true);
          requests[1].resolve({item:{sn:'B'}}); await b;
          assert.deepEqual(drawn,['B']);
          onData({drones:[{sn:'B'}],meta:{}}); onData({kind:'pong'});
          assert.deepEqual(state.rows,[{sn:'B'}]);
          assert.deepEqual(state.logs,['saved']);
          const logs = refreshLogs(true);
          assert.match(requests[2].url, /type=scan/);
          requests[2].resolve({items:[]}); await logs;
          assert.deepEqual(state.logs,[]);
        })().catch(e => { console.error(e); process.exitCode = 1; });
        """
        result = subprocess.run(["node", "-"], input="\n".join([*handlers, scenario]),
                                encoding="utf-8", capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stderr)
