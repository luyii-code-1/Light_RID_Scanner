"""Exercise the shared desktop page's asynchronous handlers without a browser."""

import re
import shutil
import subprocess
import unittest
from pathlib import Path

from viewer.station_ui import build_station_viewer_page


@unittest.skipUnless(shutil.which("node"), "Node.js is required for page state tests")
class HomePageStateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.page = build_station_viewer_page()

    def run_handlers(self, names, script, source=None):
        functions = []
        for name in names:
            match = re.search(rf"^function {name}\([^\n]*\n.*?^\}}", source or self.page, re.M | re.S)
            self.assertIsNotNone(match, name)
            functions.append(match.group())
        source = "\n".join(["const assert = require('node:assert/strict');", *functions, script])
        result = subprocess.run(["node", "-"], input=source, encoding="utf-8", capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_detail_responses_follow_selection_and_preserve_newer_snapshot_fields(self):
        self.run_handlers(
            ["currentDroneDetail", "mergeDroneDetailPayload", "fetchDroneDetail", "openDroneDetail"],
            """
            const window = {}, droneDetailCache = {}, droneDetailLoading = {};
            const TRACK_HISTORY_FETCH_LIMIT = 4000;
            const latestDroneMap = {A:{sn:'A', pkts:2}, B:{sn:'B', pkts:3}};
            const pending = {}, shown = [];
            let activeInfoSn = '';
            function droneDetailFetchUrl(sn){return sn;}
            function getJson(sn){return new Promise(resolve => pending[sn] = resolve);}
            function showDroneInfoCard(row){shown.push(row);}
            function hasTrackPayload(){return false;}
            function focusEntryOnMap(){}
            const tick = () => new Promise(resolve => setImmediate(resolve));
            (async () => {
              openDroneDetail('A'); openDroneDetail('B');
              latestDroneMap.B = {sn:'B', pkts:4};
              pending.B({item:{sn:'B', pkts:3, format:'detail'}});
              await tick();
              pending.A({item:{sn:'A', pkts:1}});
              await tick();
              assert.deepEqual(shown.map(row => row.sn), ['A','B','B']);
              assert.deepEqual(shown.at(-1), {sn:'B', pkts:4, format:'detail'});
              assert.deepEqual(latestDroneMap.B, {sn:'B', pkts:4});
              openDroneDetail('A'); activeInfoSn = '';
              const count = shown.length;
              delete latestDroneMap.A;
              pending.A({item:{sn:'A', pkts:8}});
              await tick();
              assert.equal(shown.length, count);
              assert.equal(latestDroneMap.A, undefined);
            })().catch(error => {console.error(error); process.exitCode = 1;});
            """,
        )

    def test_freeze_keeps_changed_panels_and_accepts_authoritative_empty_lists(self):
        self.run_handlers(
            ["connect"],
            """
            let ws, frozenPendingData = null, uiFrozen = true, replaySyncPaused = false;
            const location = {protocol:'http:', host:'localhost'};
            class WebSocket {}
            const noteWsSample = d => d && d.kind === 'pong';
            function renderReplayCard(){}
            function onData(){throw new Error('unexpected render while frozen');}
            connect();
            const send = d => ws.onmessage({data:JSON.stringify(d)});
            send({drones:[{sn:'A'}], aps:['old'], aps_seq:1, logs:['line'], logs_seq:2});
            send({drones:[], aps:[], aps_seq:3});
            send({drones:[], meta:{viewer_loading:true}});
            send({kind:'pong'}); send({kind:'status'}); ws.onmessage({data:'invalid json'});
            assert.deepEqual(frozenPendingData, {drones:[], aps:[], aps_seq:3, logs:['line'], logs_seq:2});
            """,
        )

    def test_checkbox_save_preserves_draft_and_full_save_keeps_concurrent_edits(self):
        source = (Path(__file__).resolve().parents[1] / "frontend/src/viewer-settings.js").read_text(encoding="utf-8")
        self.run_handlers(
            ["numText", "deepClone", "applySettingsData", "buildPayload", "saveSettings"],
            """
            const state = {statuses:{}};
            let settingsSave = Promise.resolve();
            const saved = {auth:{username:'admin'}, notify:{enabled:false}, map:{base_name:'Office'}};
            const requests = [];
            function postJson(url, payload){
              return new Promise(resolve => requests.push({payload, resolve}));
            }
            (async () => {
              applySettingsData(saved);
              state.draft.auth.password = 'draft';
              state.draft.map.base_name = 'Annex';
              state.draft.notify.enabled = true;
              const checkbox = saveSettings({notify:{enabled:true}});
              const full = saveSettings();
              await Promise.resolve();
              assert.equal(requests.length, 1);
              assert.deepEqual(requests[0].payload, {notify:{enabled:true}});
              requests[0].resolve({...saved, notify:{enabled:true}});
              await checkbox;
              assert.equal(state.initial.notify.enabled, true);
              assert.equal(state.draft.map.base_name, 'Annex');
              assert.equal(state.draft.auth.password, 'draft');
              await Promise.resolve();
              assert.equal(requests[1].payload.map.base_name, 'Annex');
              state.draft.map.base_name = 'Roof';
              requests[1].resolve({...saved, notify:{enabled:true}, map:{base_name:'Annex'}});
              await full;
              assert.equal(state.draft.auth.password, '');
              assert.equal(state.initial.map.base_name, 'Annex');
              assert.equal(state.draft.map.base_name, 'Roof');
            })().catch(error => {console.error(error); process.exitCode = 1;});
            """,
            source=source,
        )
