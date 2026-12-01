import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock

from station_edition.light_rid.runtime import create_runtime_context, load_namespace


class StationStateTests(unittest.TestCase):
    def setUp(self):
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.ns = load_namespace(create_runtime_context())
        self.ns["HISTORY_STORE_PATH"] = str(Path(temp_dir.name) / "station.db")
        self.addCleanup(self.ns["_history_db_close_locked"])
        self.ns["queue_online_notification"] = Mock()
        self.ns["queue_zone_alarm_notification"] = Mock()

    def test_partial_frame_and_reload_preserve_available_telemetry(self):
        sn = "A" * 20
        basic = {"uas_id": sn, "id_type": "Serial"}
        telemetry = {
            "basic_id": basic,
            "location": {"lat": 30, "lon": 120, "speed_ms": 0, "vspeed_ms": 1, "alt_geodetic": 17},
            "system": {"pilot_lat": 30.1, "pilot_lon": 120, "pilot_alt": 4},
            "metadata": {"format": "GB46750_2025", "aircraft_classification": 2, "operational_status": 0},
        }
        partial = {
            "basic_id": basic,
            "location": {"lat": 30.01, "lon": 120, "alt_geodetic": None},
            "metadata": {"format": "GB46750_2025", "operator_positions": [], "operational_status": None},
        }
        for index, decoded in enumerate((telemetry, partial)):
            self.ns["state_update"](
                "aa:bb:cc:dd:ee:ff", decoded, -40, 6, False, index,
                raw_pkt_hex=f"{index:02x}", firmware_type="new",
            )
        self.assertTrue(self.ns["save_history_store"](force=True))
        before = dict(self.ns["history_table"][sn])
        self.ns["_history_db_close_locked"]()
        self.ns["history_table"].clear()
        self.ns["load_history_store"](self.ns["HISTORY_STORE_PATH"])
        after = self.ns["history_table"][sn]
        for record in (before, after):
            self.assertEqual(record["lat"], 30.01)
            self.assertEqual(record["speed"], 0)
            self.assertEqual(record["vspeed"], 1)
            self.assertEqual(record["alt"], 17)
            self.assertEqual(record["pilot_alt"], 4)
            self.assertEqual(record["aircraft_category"], 2)
            self.assertEqual(record["operation_state"], 0)
            self.assertEqual(len(record["tracks"]["operator"]), 1)
            self.assertEqual(len(record["tracks"]["aircraft"]), 2)

    def test_track_order_survives_a_delayed_packet(self):
        store = self.ns["_empty_track_store"]()
        for stamp in (1000, 3000, 2000):
            self.ns["_track_store_append_sample"](store, {
                "track_type": "aircraft", "lat": 30, "lon": 120, "timestamp_ms": stamp,
            })
        self.assertEqual([point["timestamp_ms"] for point in store["aircraft"]], [1000, 2000, 3000])
        self.assertEqual(store["last_aircraft"]["timestamp_ms"], 3000)
