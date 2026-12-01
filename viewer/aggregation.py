"""Live aggregation from station_edition token APIs."""

from __future__ import annotations

import json
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import Future, ThreadPoolExecutor, as_completed
from typing import Any

from viewer.paths import APP_VERSION
from viewer.storage import ConfigStore


HTTP_TIMEOUT_SEC = 15.0
MAX_JSON_BYTES = 16 * 1024 * 1024
LIVE_CACHE_SEC = 1.0
OFFLINE_GRACE_SEC = 60.0
_LIVE_CACHE_LOCK = threading.Lock()
_LIVE_CACHE: dict[str, tuple[float, dict[str, Any]]] = {}
_LIVE_IN_FLIGHT: dict[str, Future] = {}


def _clear_live_cache(store: ConfigStore | None = None) -> None:
    prefix = str(getattr(store, "path", "") or "")
    with _LIVE_CACHE_LOCK:
        if not prefix:
            _LIVE_CACHE.clear()
            return
        for key in list(_LIVE_CACHE):
            if key.startswith(prefix + "|"):
                _LIVE_CACHE.pop(key, None)


def _safe_float(value: Any) -> float | None:
    try:
        if value in (None, ""):
            return None
        if str(value).strip().lower() in {"na", "n/a", "none", "null", "-", "--"}:
            return None
        out = float(value)
        return None if out != out or out in (float("inf"), float("-inf")) else out
    except Exception:
        return None


def _request_json(
    base_url: str,
    token: str,
    path: str,
    *,
    method: str = "GET",
    body: dict[str, Any] | None = None,
    page_request: bool = False,
) -> tuple[dict[str, Any] | None, str | None, int | None]:
    url = base_url.rstrip("/") + path
    headers = {
        "Accept": "application/json",
        "User-Agent": f"LightRIDNodeCenter/{APP_VERSION}",
    }
    if page_request:
        headers["X-LightRID-Page"] = "1"
    data = None
    if body is not None:
        data = json.dumps(body, ensure_ascii=False).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method.upper())
    if token:
        req.add_unredirected_header("X-API-Token", token)
        req.add_unredirected_header("Authorization", "Bearer " + token)
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT_SEC) as resp:
            raw = resp.read(MAX_JSON_BYTES + 1)
            code = int(resp.status)
            if len(raw) > MAX_JSON_BYTES:
                return None, "response too large", code
            text = raw.decode("utf-8", "replace")
            try:
                payload = json.loads(text)
            except Exception:
                ctype = str(resp.headers.get("Content-Type") or "").strip()
                snippet = " ".join(text.strip().split())[:160]
                detail = f"invalid JSON response from {path} (HTTP {code}"
                if ctype:
                    detail += f", {ctype}"
                detail += ")"
                if snippet:
                    detail += f": {snippet}"
                return None, detail, code
            if not isinstance(payload, dict):
                return None, f"invalid API response from {path}: JSON root is not an object", code
            return payload, None, code
    except urllib.error.HTTPError as exc:
        msg = exc.read(8192).decode("utf-8", "replace")
        try:
            payload = json.loads(msg)
            if isinstance(payload, dict):
                msg = str(payload.get("error") or payload.get("message") or msg)
        except Exception:
            pass
        return None, msg or exc.reason, int(exc.code)
    except Exception as exc:
        return None, str(exc), None


def _fetch_json(
    base_url: str,
    token: str,
    path: str,
    *,
    page_request: bool = False,
) -> tuple[dict[str, Any] | None, str | None, int | None]:
    return _request_json(base_url, token, path, page_request=page_request)


def _payload_ok(payload: dict[str, Any] | None) -> bool:
    return isinstance(payload, dict) and payload.get("ok", True) is not False


def _payload_error(payload: dict[str, Any] | None, fallback: str = "invalid API response") -> str:
    if isinstance(payload, dict):
        msg = str(payload.get("error") or payload.get("message") or "").strip()
        if msg:
            return msg
    return fallback


def test_node_communication(node: dict[str, Any]) -> dict[str, Any]:
    started = time.time()
    base_url = str(node.get("base_url") or "")
    token = str(node.get("token") or "")
    api_root = base_url.rstrip("/") + "/api/v1"
    root, root_err, root_code = _fetch_json(base_url, token, "/api/v1")
    if not _payload_ok(root):
        err = root_err or _payload_error(root)
        return {
            "id": node.get("id", 0),
            "name": node.get("name") or base_url,
            "base_url": base_url,
            "api_root": api_root,
            "enabled": bool(node.get("enabled", True)),
            "ok": False,
            "error": "api root failed: " + err,
            "status_code": root_code,
            "latency_ms": int((time.time() - started) * 1000),
            "station": {"name": node.get("name") or base_url, "lat": None, "lon": None, "zoom": 13},
            "drones": [],
            "count": 0,
            "online_count": 0,
            "fetched_at": time.time(),
        }
    snapshot, snap_err, snap_code = _fetch_json(base_url, token, "/api/v1/snapshot")
    if not _payload_ok(snapshot):
        err = snap_err or _payload_error(snapshot)
        return {
            "id": node.get("id", 0),
            "name": node.get("name") or base_url,
            "base_url": base_url,
            "api_root": api_root,
            "enabled": bool(node.get("enabled", True)),
            "ok": False,
            "error": "snapshot API failed: " + err,
            "status_code": snap_code,
            "latency_ms": int((time.time() - started) * 1000),
            "station": {"name": node.get("name") or base_url, "lat": None, "lon": None, "zoom": 13},
            "drones": [],
            "count": 0,
            "online_count": 0,
            "fetched_at": time.time(),
        }
    drones = _rows_from_snapshot(snapshot or {})
    return {
        "id": node.get("id", 0),
        "name": node.get("name") or base_url,
        "base_url": base_url,
        "api_root": api_root,
        "enabled": bool(node.get("enabled", True)),
        "ok": True,
        "error": None,
        "status_code": snap_code or root_code,
        "latency_ms": int((time.time() - started) * 1000),
        "station": _station_position_from_snapshot(snapshot or {}),
        "drones": drones,
        "count": len(drones),
        "online_count": len([x for x in drones if not bool(x.get("lost")) and not bool(x.get("archived"))]),
        "fetched_at": time.time(),
    }


def post_node_json(node: dict[str, Any], path: str, body: dict[str, Any] | None = None) -> dict[str, Any]:
    payload, err, code = _request_json(
        str(node.get("base_url") or ""),
        str(node.get("token") or ""),
        path,
        method="POST",
        body=body or {},
    )
    if payload is None:
        return {"ok": False, "error": err or "request failed", "status_code": code}
    if payload.get("ok") is False:
        payload.setdefault("status_code", code)
    return payload


def _station_position_from_snapshot(snapshot: dict[str, Any]) -> dict[str, Any]:
    data = snapshot.get("data") if isinstance(snapshot.get("data"), dict) else snapshot
    meta = data.get("meta") if isinstance(data.get("meta"), dict) else {}
    source = meta if isinstance(meta, dict) else {}
    name = str(source.get("base_name") or "基站").strip() or "基站"
    lat = _safe_float(source.get("base_lat"))
    lon = _safe_float(source.get("base_lon"))
    if lat is not None and not (-90 <= lat <= 90):
        lat = None
    if lon is not None and not (-180 <= lon <= 180):
        lon = None
    return {
        "name": name,
        "lat": lat,
        "lon": lon,
        "zoom": _safe_float(source.get("base_zoom")) or 13,
    }


def _rows_from_snapshot(snapshot: dict[str, Any]) -> list[dict[str, Any]]:
    data = snapshot.get("data") if isinstance(snapshot.get("data"), dict) else snapshot
    rows = data.get("drones")
    if isinstance(rows, list):
        return [x for x in rows if isinstance(x, dict)]
    rows = data.get("items")
    if isinstance(rows, list):
        return [x for x in rows if isinstance(x, dict)]
    return []


def _node_label(node: dict[str, Any], station: dict[str, Any] | None = None) -> str:
    raw = ""
    if isinstance(station, dict):
        raw = str(station.get("name") or "").strip()
    return raw or str(node.get("name") or node.get("base_url") or "基站").strip() or "基站"


def _rssi_score(value: Any) -> float:
    val = _safe_float(value)
    return -9999.0 if val is None else float(val)


def _best_row(rows: list[dict[str, Any]]) -> dict[str, Any]:
    if not rows:
        return {}
    return max(rows, key=lambda row: (
        not (row.get("archived") or row.get("lost")),
        _rssi_score(row.get("rssi")),
        _safe_float(row.get("track_count")) or 0,
        -(_safe_float(row.get("age")) or 0),
        -(_safe_float(row.get("_node_id")) or 0),
    ))


def _merge_track_points(tracks: list[list[dict[str, Any]]]) -> list[dict[str, Any]]:
    by_slot: dict[str, dict[str, Any]] = {}
    for track in tracks:
        for point in track if isinstance(track, list) else []:
            if not isinstance(point, dict):
                continue
            ts = _safe_float(point.get("ts"))
            if ts is None:
                slot = f"idx:{len(by_slot)}"
            else:
                slot = f"{ts:.3f}"
            old = by_slot.get(slot)
            if old is None or _rssi_score(point.get("rssi")) > _rssi_score(old.get("rssi")):
                by_slot[slot] = dict(point)
    return sorted(
        by_slot.values(),
        key=lambda p: (_safe_float(p.get("ts")) is None, _safe_float(p.get("ts")) or 0.0),
    )


def _merge_rows_by_sn(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    grouped: dict[str, list[dict[str, Any]]] = {}
    passthrough: list[dict[str, Any]] = []
    for row in rows:
        if not isinstance(row, dict):
            continue
        sn = str(row.get("sn") or "").strip()
        if not sn:
            passthrough.append(row)
            continue
        grouped.setdefault(sn, []).append(row)
    out: list[dict[str, Any]] = list(passthrough)
    for sn, items in sorted(grouped.items()):
        items.sort(key=lambda row: _safe_float(row.get("_node_id")) or 0)
        best = dict(_best_row(items))
        names: list[str] = []
        versions = []
        for row in items:
            name = str(row.get("_node_name") or row.get("_station_name") or "").strip()
            if name and name not in names:
                names.append(name)
            versions.append(
                {
                    "node_id": row.get("_node_id"),
                    "node_name": row.get("_node_name"),
                    "node_url": row.get("_node_url"),
                    "rssi": row.get("rssi"),
                    "age": row.get("age"),
                    "last_pkt_time": row.get("last_pkt_time") or row.get("capture_time"),
                    "track_count": row.get("track_count"),
                }
            )
        best["sn"] = sn
        best["_node_names"] = names
        best["_node_observations"] = versions
        best["discovered_base_names"] = names
        best["discovered_base_text"] = "、".join(names) if names else ""
        best["viewer_aggregate_count"] = len(items)
        best["lost"] = all(bool(x.get("lost") or x.get("archived")) for x in items)
        best["archived"] = all(bool(x.get("archived")) for x in items)
        if len(items) > 1:
            best["viewer_aggregate_mode"] = True
        out.append(best)
    return out


def fetch_node_live(node: dict[str, Any], *, include_hw: bool = False) -> dict[str, Any]:
    started = time.time()
    base_url = str(node.get("base_url") or "")
    token = str(node.get("token") or "")
    snapshot, snap_err, snap_code = _fetch_json(base_url, token, "/api/v1/snapshot")
    health: dict[str, Any] | None = None
    health_err: str | None = None
    health_code: int | None = None
    if snapshot is not None and not _payload_ok(snapshot) and not snap_err:
        snap_err = _payload_error(snapshot, "invalid API response")
    can_try_fallback = snap_code is not None and snap_code not in (401, 403)
    if snapshot is None and can_try_fallback:
        health, health_err, health_code = _fetch_json(base_url, token, "/api/health")
    drones = _rows_from_snapshot(snapshot or {})
    data = (snapshot or {}).get("data", snapshot) or {}
    has_rows = isinstance(data, dict) and any(isinstance(data.get(k), list) for k in ("drones", "items"))
    fallback_ok = False
    if can_try_fallback and (not _payload_ok(snapshot) or not has_rows):
        drones_payload, drones_err, drones_code = _fetch_json(base_url, token, "/api/v1/drones")
        if _payload_ok(drones_payload) and isinstance(drones_payload.get("items"), list):
            fallback_ok = True
            snap_code = drones_code
            drones = [x for x in drones_payload["items"] if isinstance(x, dict)]
        elif not snap_err:
            snap_err = drones_err
            snap_code = drones_code
    station = _station_position_from_snapshot(snapshot or {})
    ok = (_payload_ok(snapshot) and has_rows) or fallback_ok
    snapshot_error = snap_err or _payload_error(snapshot, "")
    service = (health or {}).get("service") if isinstance((health or {}).get("service"), dict) else {}
    host = {}
    if include_hw and ok:
        metrics = fetch_node_metrics(node, "12h")
        rows = metrics.get("items") or []
        if rows:
            latest = max(rows, key=lambda row: _safe_float(row.get("ts")) or 0)
            host = {"cpu_percent": latest.get("cpu"), "mem_percent": latest.get("mem"),
                    "temperature_c": latest.get("temp"), "load1": latest.get("load1")}
    snapshot_meta = data.get("meta") if isinstance(data, dict) else None
    if isinstance(snapshot_meta, dict):
        for key in ("sniff_state", "sniff_msg", "sniff_iface"):
            if key in snapshot_meta:
                service[key] = snapshot_meta[key]
    enriched = []
    node_name = _node_label(node, station)
    for item in drones:
        row = dict(item)
        row["_node_id"] = node["id"]
        row["_node_name"] = node_name
        row["_node_url"] = base_url
        row["_station_name"] = station.get("name")
        enriched.append(row)
    return {
        "id": node["id"],
        "name": node["name"],
        "base_url": base_url,
        "enabled": bool(node.get("enabled")),
        "ok": ok,
        "error": None if ok else (snapshot_error or health_err or "request failed"),
        "status_code": snap_code or health_code,
        "latency_ms": int((time.time() - started) * 1000),
        "station": station,
        "service": service,
        "host": host,
        "drones": enriched,
        "count": len(enriched),
        "online_count": len([x for x in enriched if not bool(x.get("lost")) and not bool(x.get("archived"))]),
        "fetched_at": time.time(),
    }


def fetch_node_track(node: dict[str, Any], sn: str) -> dict[str, Any]:
    encoded_sn = urllib.parse.quote(str(sn or "").strip(), safe="")
    if not encoded_sn:
        raise ValueError("sn required")
    payload, err, code = _fetch_json(str(node.get("base_url") or ""), str(node.get("token") or ""), f"/api/v1/tracks/{encoded_sn}")
    if not _payload_ok(payload):
        return {"ok": False, "error": err or _payload_error(payload), "status_code": code, "track": []}
    tracks = payload.get("tracks") if isinstance(payload.get("tracks"), dict) else {}
    aircraft = tracks.get("aircraft", payload.get("track", payload.get("items")))
    if not isinstance(aircraft, list):
        return {"ok": False, "error": "invalid track response", "status_code": code, "track": []}
    groups = {}
    for kind, points in (("aircraft", aircraft), ("operator", tracks.get("operator", []))):
        groups[kind] = [
            dict(point, _node_id=node.get("id"), _node_name=node.get("name"), _node_url=node.get("base_url"))
            for point in (points if isinstance(points, list) else []) if isinstance(point, dict)
        ]
    return {"ok": True, "status_code": code, "track": groups["aircraft"], "tracks": groups, "count": len(groups["aircraft"])}


def aggregate_track_for_sn(store: ConfigStore, sn: str, *, force: bool = False) -> dict[str, Any]:
    sn = str(sn or "").strip()
    if not sn:
        return {"ok": False, "error": "sn required", "track": []}
    nodes = [node for node in store.list_nodes(reveal_token=True) if node.get("enabled")]
    tracks = {"aircraft": [], "operator": []}
    results = []
    with ThreadPoolExecutor(max_workers=max(1, min(12, len(nodes)))) as pool:
        # Resolve in node order so equal-strength observations have a stable tie-break.
        futures = [(node, pool.submit(fetch_node_track, node, sn)) for node in nodes]
        for node, future in futures:
            try:
                payload = future.result()
            except Exception as exc:
                payload = {"ok": False, "error": str(exc)}
            if payload.get("ok"):
                for kind in tracks:
                    tracks[kind].append(payload["tracks"][kind])
            results.append({
                "node_id": node["id"], "node_name": node["name"], "ok": bool(payload.get("ok")),
                "count": payload.get("count", 0), "error": payload.get("error"),
            })
    merged = {kind: _merge_track_points(observations) for kind, observations in tracks.items()}
    ok = any(row["ok"] for row in results)
    return {
        "ok": ok,
        "error": None if ok else "没有可读取轨迹的节点",
        "sn": sn,
        "cached": False,
        "count": len(merged["aircraft"]),
        "count_total": len(merged["aircraft"]),
        "track": merged["aircraft"],
        "tracks": merged,
        "nodes": results,
    }


def aggregate_aircraft_detail(store: ConfigStore, sn: str, *, force: bool = False, include_tracks: bool = True) -> dict[str, Any]:
    target_sn = str(sn or "").strip()
    if not target_sn:
        return {"ok": False, "error": "sn required", "item": None, "track": []}
    aggregate = aggregate_nodes(store, force=force)
    item = None
    for row in aggregate.get("drones") or []:
        if isinstance(row, dict) and str(row.get("sn") or "").strip() == target_sn:
            item = dict(row)
            break
    if not item:
        return {"ok": False, "error": "sn not found", "sn": target_sn, "item": None, "track": []}
    if not include_tracks:
        return {"ok": True, "sn": target_sn, "sn_now": target_sn, "item": item, "track_count": item.get("track_count", 0)}
    track_payload = aggregate_track_for_sn(store, target_sn, force=force)
    if not track_payload.get("ok"):
        return dict(track_payload, item=item)
    track = track_payload.get("track") if isinstance(track_payload.get("track"), list) else []
    return {
        "ok": True,
        "sn": target_sn,
        "sn_now": target_sn,
        "item": item,
        "track_count": len(track),
        "track": track,
        "tracks": track_payload["tracks"],
        "nodes": track_payload.get("nodes") or [],
        "cached": bool(aggregate.get("cached") or track_payload.get("cached")),
    }


def fetch_node_metrics(node: dict[str, Any], window: str = "12h") -> dict[str, Any]:
    raw = str(window or "12h").strip().lower()
    if raw not in {"12h", "24h", "7d"}:
        raw = "12h"
    payload, err, code = _fetch_json(
        str(node.get("base_url") or ""),
        str(node.get("token") or ""),
        "/api/v1/metrics?window=" + urllib.parse.quote(raw, safe=""),
    )
    if payload is None and code in (404, 405):
        payload, err, code = _fetch_json(
            str(node.get("base_url") or ""),
            str(node.get("token") or ""),
            "/api/settings/metrics?window=" + urllib.parse.quote(raw, safe=""),
            page_request=True,
        )
    if payload is None:
        if str(err or "").strip().lower() == "login required":
            return {
                "ok": True,
                "enabled": False,
                "error": "远程节点不支持此功能，请升级节点版本。",
                "status_code": code,
                "items": [],
            }
        return {"ok": False, "error": err or "request failed", "status_code": code, "items": []}
    items = payload.get("items")
    if not isinstance(items, list):
        items = []
    payload["items"] = [x for x in items if isinstance(x, dict)]
    payload.setdefault("ok", True)
    payload["status_code"] = code
    return payload


def create_node_sso_url(node: dict[str, Any], name: str = "Viewer one-click login") -> dict[str, Any]:
    payload = post_node_json(
        node,
        "/api/v1/auth/sso-links/create",
        {"name": name, "next": "/", "ttl_sec": 3600, "single_use": False},
    )
    url = str(payload.get("url") or payload.get("path") or "")
    if url.startswith("/"):
        url = str(node.get("base_url") or "").rstrip("/") + url
        payload["url"] = url
    return payload


def run_node_operation(node: dict[str, Any], operation: str) -> dict[str, Any]:
    op = str(operation or "").strip().lower()
    if op == "restart":
        return post_node_json(node, "/api/admin/restart", {"save": False, "args": ""})
    if op == "update_models":
        return post_node_json(node, "/api/settings/models/update", {"url": ""})
    if op == "reidentify_recent":
        return post_node_json(node, "/api/v1/history/reidentify-recent", {"limit": 100})
    return {"ok": False, "error": f"unsupported operation: {operation}"}


def reparse_node_aircraft(store: ConfigStore, sn: str, mode: str = "auto") -> dict[str, Any]:
    target_sn = str(sn or "").strip()
    if not target_sn:
        return {"ok": False, "error": "sn required", "results": []}
    mode_key = str(mode or "auto").strip() or "auto"
    nodes = [node for node in store.list_nodes(reveal_token=True) if bool(node.get("enabled"))]
    results: list[dict[str, Any]] = []
    if nodes:
        with ThreadPoolExecutor(max_workers=max(1, min(12, len(nodes)))) as pool:
            futures = {
                pool.submit(post_node_json, node, "/api/v1/history/reparse", {"sn": target_sn, "mode": mode_key}): node
                for node in nodes
            }
            for future in as_completed(futures):
                node = futures[future]
                try:
                    payload = future.result()
                except Exception as exc:
                    payload = {"ok": False, "error": str(exc)}
                results.append(
                    {
                        "id": node.get("id"),
                        "name": node.get("name"),
                        "base_url": node.get("base_url"),
                        "ok": bool(payload.get("ok")),
                        "error": payload.get("error"),
                        "response": payload,
                    }
                )
    ok_count = sum(1 for item in results if item.get("ok"))
    if ok_count:
        store.clear_cache_payload(None)
        _clear_live_cache(store)
    sn_now = target_sn
    for item in results:
        response = item.get("response") if isinstance(item.get("response"), dict) else {}
        candidate = str(response.get("sn_now") or response.get("sn") or "").strip()
        if item.get("ok") and candidate:
            sn_now = candidate
            break
    detail = aggregate_aircraft_detail(store, sn_now, force=True) if ok_count else {}
    return {
        "ok": bool(ok_count),
        "sn": target_sn,
        "sn_now": sn_now,
        "mode": mode_key,
        "updated_nodes": ok_count,
        "node_count": len(results),
        "results": results,
        "refresh": bool(ok_count),
        "item": detail.get("item") if isinstance(detail, dict) else None,
        "track": detail.get("track") if isinstance(detail, dict) else [],
        "track_count": detail.get("track_count", 0) if isinstance(detail, dict) else 0,
        "message": f"重新解析完成 {ok_count}/{len(results)}",
    }


def aggregate_nodes(store: ConfigStore, *, include_hw: bool = False, force: bool = False) -> dict[str, Any]:
    nodes = store.list_nodes(reveal_token=True)
    signature = tuple((node["id"], node["updated_at"]) for node in nodes)
    cache_key = f"{store.path}|{include_hw}|{signature}"
    now = time.monotonic()
    with _LIVE_CACHE_LOCK:
        for key, (saved_at, _) in list(_LIVE_CACHE.items()):
            if now - saved_at > OFFLINE_GRACE_SEC:
                del _LIVE_CACHE[key]
        previous = _LIVE_CACHE.get(cache_key)
        if not force and previous and now - previous[0] <= LIVE_CACHE_SEC:
            return dict(previous[1])
        pending = _LIVE_IN_FLIGHT.get(cache_key)
        if pending is None:
            refresh = Future()
            _LIVE_IN_FLIGHT[cache_key] = refresh
    if pending is not None:
        return dict(pending.result())
    try:
        payload = _collect_nodes(nodes, include_hw, previous[1] if previous else {})
        with _LIVE_CACHE_LOCK:
            _LIVE_CACHE[cache_key] = (time.monotonic(), payload)
        refresh.set_result(payload)
        return dict(payload)
    except BaseException as exc:
        refresh.set_exception(exc)
        raise
    finally:
        with _LIVE_CACHE_LOCK:
            _LIVE_IN_FLIGHT.pop(cache_key, None)


def _retain_offline_observations(live: dict[str, Any], previous: dict[str, Any]) -> None:
    node_id = live["id"]
    last = next((node for node in previous.get("nodes", []) if node["id"] == node_id), {})
    last_success = last.get("fetched_at") if last.get("ok") else last.get("last_success_at")
    if last_success is None or not 0 <= live["fetched_at"] - last_success <= OFFLINE_GRACE_SEC:
        return
    elapsed = max(0, live["fetched_at"] - last["fetched_at"])
    rows = []
    for row in previous.get("raw_drones", []):
        if row.get("_node_id") == node_id:
            age = round((_safe_float(row.get("age")) or 0) + elapsed)
            rows.append(dict(row, age=age, age_text=f"{age}s", lost=True, viewer_stale=True))
    live.update(drones=rows, count=len(rows), online_count=0, last_success_at=last_success, station=last["station"])


def _collect_nodes(nodes: list[dict[str, Any]], include_hw: bool, previous: dict[str, Any]) -> dict[str, Any]:
    live_nodes = []
    drones = []
    enabled_nodes = []
    for node in nodes:
        if not bool(node.get("enabled")):
            live_nodes.append(
                {
                    "id": node["id"],
                    "name": node["name"],
                    "base_url": node["base_url"],
                    "enabled": False,
                    "ok": False,
                    "error": "disabled",
                    "station": {"name": node["name"], "lat": None, "lon": None, "zoom": 13},
                    "service": {},
                    "count": 0,
                    "online_count": 0,
                    "fetched_at": time.time(),
                }
            )
            continue
        enabled_nodes.append(node)
    max_workers = max(1, min(12, len(enabled_nodes)))
    if enabled_nodes:
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            futures = {pool.submit(fetch_node_live, node, include_hw=include_hw): node for node in enabled_nodes}
            for future in as_completed(futures):
                node = futures[future]
                try:
                    live = future.result()
                except Exception as exc:
                    live = {
                        "id": node["id"],
                        "name": node["name"],
                        "base_url": node["base_url"],
                        "enabled": bool(node.get("enabled")),
                        "ok": False,
                        "error": str(exc),
                        "station": {"name": node["name"], "lat": None, "lon": None, "zoom": 13},
                        "service": {},
                        "count": 0,
                        "online_count": 0,
                        "fetched_at": time.time(),
                    }
                if not live.get("ok") and (live.get("status_code") is None or live["status_code"] >= 500):
                    _retain_offline_observations(live, previous)
                live_nodes.append({k: v for k, v in live.items() if k != "drones"})
                drones.extend(live.get("drones") or [])
    merged = _merge_rows_by_sn(drones)
    payload = {
        "ok": True,
        "version": APP_VERSION,
        "fetched_at": time.time(),
        "nodes": sorted(live_nodes, key=lambda n: int(n.get("id") or 0)),
        "drones": merged,
        "raw_drones": drones,
        "node_count": len(live_nodes),
        "online_node_count": len([n for n in live_nodes if n.get("ok")]),
        "drone_count": len(merged),
        "raw_drone_count": len(drones),
        "online_drone_count": len([x for x in merged if not bool(x.get("lost")) and not bool(x.get("archived"))]),
    }
    return payload


def aggregate_history(store: ConfigStore, *, force: bool = False) -> dict[str, Any]:
    generation = store.get_setting("cache.generation", "0")
    ttl_hours = store.aggregate_config().get("cache_ttl_hours", 24)
    if not force:
        cached = store.get_cache_payload("history.aggregate")
        if cached:
            cached["cached"] = True
            return cached
    live = aggregate_nodes(store, force=True)
    raw_rows = [x for x in live.get("raw_drones") or [] if isinstance(x, dict) and not x.get("viewer_stale")]
    nodes = store.list_nodes(reveal_token=True)
    node_by_id = {node["id"]: node for node in nodes if node["enabled"]}
    errors = [str(node.get("error") or "snapshot failed") for node in live["nodes"] if node["enabled"] and not node["ok"]]
    grouped = {}
    with ThreadPoolExecutor(max_workers=max(1, min(12, len(nodes) * 2))) as pool:
        tasks = {}
        for row in sorted(raw_rows, key=lambda r: _safe_float(r.get("_node_id")) or 0):
            sn = str(row.get("sn") or "").strip()
            node = node_by_id.get(row.get("_node_id"))
            if not sn or not node or (sn, node["id"]) in tasks:
                continue
            tasks[(sn, node["id"])] = pool.submit(fetch_node_track, node, sn)
        for (sn, node_id), future in tasks.items():
            try:
                result = future.result()
            except Exception as exc:
                result = {"ok": False, "error": str(exc)}
            if not result.get("ok"):
                errors.append(f"{node_id}/{sn}: {result.get('error') or 'track failed'}")
                continue
            group = grouped.setdefault(sn, {"aircraft": [], "operator": []})
            for kind in group:
                group[kind].append(result["tracks"][kind])
    aggregated = _merge_rows_by_sn(raw_rows)
    for item in aggregated:
        group = grouped.get(item.get("sn"))
        if group is not None:
            item["tracks"] = {kind: _merge_track_points(parts) for kind, parts in group.items()}
            item["track"] = item["tracks"]["aircraft"]
            item["track_count"] = len(item["track"])
            item["operator_track_count"] = len(item["tracks"]["operator"])
    payload = {
        "ok": not errors,
        "error": "；".join(errors[:5]) if errors else None,
        "version": APP_VERSION,
        "cached": False,
        "cache_ttl_hours": ttl_hours,
        "generated_at": time.time(),
        "nodes": live.get("nodes") or [],
        "items": aggregated,
        "drones": aggregated,
        "raw_count": len(raw_rows),
        "count": len(aggregated),
        "aggregate_count": len([x for x in aggregated if x.get("viewer_aggregate_mode")]),
    }
    if not errors:
        store.set_cache_payload("history.aggregate", payload, ttl_hours, generation=generation)
    return payload


def viewer_state_snapshot(store: ConfigStore) -> dict[str, Any]:
    aggregate = aggregate_nodes(store)
    drones = list(aggregate.get("drones") or [])
    nodes = list(aggregate.get("nodes") or [])
    map_cfg = store.map_config()
    logs = []
    for node in nodes:
        status = "online" if node.get("ok") else "offline"
        detail = str(node.get("error") or node.get("base_url") or "")
        logs.append(f"[{status}] {node.get('name') or node.get('base_url')}: {detail}")
    return {
        "ts": time.strftime("%H:%M:%S"),
        "ch": "node-center",
        "drones": drones,
        "map_drones": [x for x in drones if not bool(x.get("archived"))],
        "logs": logs[-80:],
        "logs_seq": int(time.time()),
        "viewer_nodes": nodes,
        "aps": [],
        "aps_seq": int(time.time()),
        "aps_total": 0,
        "meta": {
            "dji_lookup_url": "",
            "allow_restart": False,
            "restart_args_current": "",
            "restart_args_saved": "",
            "base_name": map_cfg.get("base_name") or "Node Center",
            "base_lat": map_cfg.get("base_lat"),
            "base_lon": map_cfg.get("base_lon"),
            "base_zoom": map_cfg.get("base_zoom") or 5,
            "heading_ref_deg": map_cfg.get("heading_ref_deg") or 0,
            "map_auto_center_idle_sec": map_cfg.get("map_auto_center_idle_sec") or 20,
            "config_path": str(store.path),
            "iface_selected": "viewer",
            "scan_wifi_fast": False,
            "wifi_fast_supported": False,
            "wifi_fast_msg": "viewer aggregates remote station APIs",
            "sniff_state": "ok",
            "sniff_msg": f"nodes {aggregate.get('online_node_count', 0)}/{aggregate.get('node_count', 0)}",
            "sniff_iface": "node-center",
            "sniff_idle_sec": 0,
            "sniff_last_pkt": time.strftime("%H:%M:%S"),
            "settings_path": "/settings",
        },
    }


def viewer_loading_snapshot(store: ConfigStore) -> dict[str, Any]:
    """Return an immediate shell snapshot without touching remote stations."""
    map_cfg = store.map_config()
    nodes = store.list_nodes(reveal_token=False)
    enabled = [node for node in nodes if bool(node.get("enabled"))]
    node_count = len(nodes)
    enabled_count = len(enabled)
    target_names = [
        str(node.get("name") or node.get("base_url") or "").strip()
        for node in enabled
        if str(node.get("name") or node.get("base_url") or "").strip()
    ]
    return {
        "ts": time.strftime("%H:%M:%S"),
        "ch": "node-center",
        "drones": [],
        "map_drones": [],
        "logs": [
            f"[loading] 正在请求 {enabled_count} 个节点…",
            "[loading] 等待节点响应",
        ],
        "logs_seq": int(time.time()),
        "aps": [],
        "aps_seq": int(time.time()),
        "aps_total": 0,
        "meta": {
            "dji_lookup_url": "",
            "allow_restart": False,
            "restart_args_current": "",
            "restart_args_saved": "",
            "base_name": map_cfg.get("base_name") or "Node Center",
            "base_lat": map_cfg.get("base_lat"),
            "base_lon": map_cfg.get("base_lon"),
            "base_zoom": map_cfg.get("base_zoom") or 5,
            "heading_ref_deg": map_cfg.get("heading_ref_deg") or 0,
            "map_auto_center_idle_sec": map_cfg.get("map_auto_center_idle_sec") or 20,
            "config_path": str(store.path),
            "iface_selected": "viewer",
            "scan_wifi_fast": False,
            "wifi_fast_supported": False,
            "wifi_fast_msg": "viewer aggregates remote station APIs",
            "sniff_state": "ok",
            "sniff_msg": "正在读取节点",
            "sniff_iface": "node-center",
            "sniff_idle_sec": 0,
            "sniff_last_pkt": "",
            "settings_path": "/settings",
            "viewer_loading": True,
            "viewer_loading_targets": target_names[:8],
            "viewer_loading_timeout_sec": 15,
        },
    }
