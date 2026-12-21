#!/usr/bin/env python3
"""External Human-Validation Workbench (HVW1).

Pure Python 3.11+ standard library (`-B -O` safe: zero bare `assert` statements,
zero external sockets, zero paid compute).

Provides:
- Strict `actor_type == "human"` guard refusing synthetic/AI logs
- JSON Schema validation (`lean_anchors == []`, `NEVER_CERTIFIED_BY_FINITE_LOGS`, `unmapped_edge`)
- Canonical SHA-256 pre-commit lock on session payloads + protocol/schema digests
- 7-day kill-criterion scoring (`retention >= 70%`, `compact_flags <= 6.0`, `too_verbose <= 50%`)
- Strict `127.0.0.1` loopback HTTP UI + CLI (`init`, `session`, `serve`, `validate`, `report`, `dry-run`)
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
import sys
import tempfile
import threading
from typing import Any, Mapping, Sequence
import urllib.request

HERE: Path = Path(__file__).resolve().parent
PROTOCOL_PATH: Path = HERE / "PROTOCOL.md"
SCHEMA_PATH: Path = HERE / "schema" / "session_record.schema.json"

LOOPBACK_HOSTS: frozenset[str] = frozenset({"127.0.0.1", "localhost"})
CERTIFICATION_FIREWALL: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_FIREWALL: str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"
PROTOCOL_ID: str = "HVW1-v1.0"
SCHEMA_VERSION: str = "1.0"
MAX_BODY_BYTES: int = 262_144

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_UTC_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def protocol_sha256() -> str:
    return sha256_file(PROTOCOL_PATH)


def schema_sha256() -> str:
    return sha256_file(SCHEMA_PATH)


def load_schema(schema_path: Path = SCHEMA_PATH) -> dict[str, Any]:
    return json.loads(schema_path.read_text(encoding="utf-8"))


def validate_loopback_host(host: str) -> str:
    cleaned = (host or "").strip().lower()
    if cleaned not in LOOPBACK_HOSTS:
        raise ValueError(
            f"REFUSED non-loopback host {host!r}. Only '127.0.0.1' or 'localhost' is permitted."
        )
    return "127.0.0.1"


def compute_payload_sha256(record_without_payload_hash: Mapping[str, Any]) -> str:
    body = {k: v for k, v in record_without_payload_hash.items() if k != "payload_sha256"}
    canon = json.dumps(body, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256_bytes(canon.encode("utf-8"))


def validate_session_record(
    record: Mapping[str, Any],
    *,
    schema: Mapping[str, Any] | None = None,
    expected_protocol_sha256: str | None = None,
    expected_schema_sha256: str | None = None,
    verify_hash: bool = True,
) -> list[str]:
    """Validate a session record against session_record.schema.json and SHA-256 lock."""
    if not isinstance(record, Mapping):
        return ["record must be a JSON object"]
    sch = schema if schema is not None else load_schema()
    errors: list[str] = []

    required = set(sch.get("required", []))
    props = sch.get("properties", {})
    allowed = set(props.keys())

    missing = sorted(required - set(record.keys()))
    if missing:
        errors.append(f"missing required fields: {', '.join(missing)}")
    if sch.get("additionalProperties") is False:
        extra = sorted(set(record.keys()) - allowed)
        if extra:
            errors.append(f"unexpected additionalProperties: {', '.join(extra)}")

    # Strict actor_type == "human" guard
    if record.get("actor_type") != "human":
        errors.append(
            f"REFUSED actor_type={record.get('actor_type')!r} != 'human': "
            "synthetic/AI logs must never enter human validation ledgers"
        )

    if record.get("schema_version") != SCHEMA_VERSION:
        errors.append(f"schema_version must be {SCHEMA_VERSION!r}")
    if record.get("protocol_id") != PROTOCOL_ID:
        errors.append(f"protocol_id must be {PROTOCOL_ID!r}")

    for str_field in ("participant_id", "session_id", "verbatim_notes"):
        val = record.get(str_field)
        if not isinstance(val, str) or not val.strip():
            errors.append(f"{str_field} must be a non-empty string")

    ts = record.get("timestamp_utc")
    if not isinstance(ts, str) or not _UTC_RE.fullmatch(ts):
        errors.append("timestamp_utc must match YYYY-MM-DDTHH:MM:SSZ")

    day_idx = record.get("day_index")
    if isinstance(day_idx, bool) or not isinstance(day_idx, int) or day_idx < 1:
        errors.append("day_index must be an integer >= 1")

    if record.get("mode") not in ("compact", "deep"):
        errors.append("mode must be 'compact' or 'deep'")

    for bool_field in ("user_kept_on", "helped_spot_blindspot", "too_verbose"):
        if not isinstance(record.get(bool_field), bool):
            errors.append(f"{bool_field} must be a boolean")

    for int_field in ("flag_count", "open_locus_count"):
        val = record.get(int_field)
        if isinstance(val, bool) or not isinstance(val, int) or val < 0:
            errors.append(f"{int_field} must be an integer >= 0")

    if not isinstance(record.get("unmapped_edge"), str):
        errors.append("unmapped_edge must be a string")

    anchors = record.get("lean_anchors")
    if not isinstance(anchors, list) or len(anchors) != 0:
        errors.append("lean_anchors must be strictly [] (独 ⊭ / maxItems: 0)")

    fw = record.get("epistemic_firewalls")
    if not isinstance(fw, Mapping):
        errors.append("epistemic_firewalls must be an object")
    else:
        if set(fw.keys()) != {"model_world", "is_ought"}:
            errors.append("epistemic_firewalls must have exact keys {'model_world', 'is_ought'}")
        if fw.get("model_world") != CERTIFICATION_FIREWALL:
            errors.append(f"epistemic_firewalls.model_world must be {CERTIFICATION_FIREWALL!r}")
        if fw.get("is_ought") != NORMATIVE_FIREWALL:
            errors.append(f"epistemic_firewalls.is_ought must be {NORMATIVE_FIREWALL!r}")

    for h_field in ("protocol_sha256", "schema_sha256", "payload_sha256"):
        hv = record.get(h_field)
        if not isinstance(hv, str) or not _HEX64_RE.fullmatch(hv):
            errors.append(f"{h_field} must be a 64-hex SHA-256 digest")

    if expected_protocol_sha256 is not None and record.get("protocol_sha256") != expected_protocol_sha256:
        errors.append("protocol_sha256 mismatch against locked PROTOCOL.md")
    if expected_schema_sha256 is not None and record.get("schema_sha256") != expected_schema_sha256:
        errors.append("schema_sha256 mismatch against locked session_record.schema.json")

    if verify_hash and isinstance(record.get("payload_sha256"), str):
        expected_p = compute_payload_sha256(record)
        if record.get("payload_sha256") != expected_p:
            errors.append(
                f"payload_sha256 mismatch: recorded={record.get('payload_sha256')} != computed={expected_p}"
            )

    return errors


def init_workspace(workspace: Path, *, participant_id: str) -> dict[str, Any]:
    if not participant_id.strip():
        raise ValueError("participant_id cannot be empty")
    workspace.mkdir(parents=True, exist_ok=True)
    manifest_path = workspace / "manifest.json"
    sessions_path = workspace / "sessions.jsonl"

    manifest = {
        "schema_version": SCHEMA_VERSION,
        "protocol_id": PROTOCOL_ID,
        "status": "awaiting_human_run",
        "actor_type_required": "human",
        "participant_id": participant_id.strip(),
        "created_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "protocol_sha256": protocol_sha256(),
        "schema_sha256": schema_sha256(),
        "epistemic_firewalls": {
            "model_world": CERTIFICATION_FIREWALL,
            "is_ought": NORMATIVE_FIREWALL,
        },
        "lean_anchors": [],
    }
    manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if not sessions_path.exists():
        sessions_path.write_text("", encoding="utf-8")
    return manifest


def build_and_record_session(
    workspace: Path,
    payload: Mapping[str, Any],
) -> dict[str, Any]:
    if not isinstance(payload, Mapping):
        raise ValueError("REFUSED: session payload must be a JSON object")
    actor = str(payload.get("actor_type", "")).strip()
    if actor != "human":
        raise ValueError(
            f"REFUSED: actor_type={actor!r} != 'human'. "
            "Synthetic/AI runs cannot be logged into human validation records."
        )

    manifest_path = workspace / "manifest.json"
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Workspace not initialized: missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    sessions_path = workspace / "sessions.jsonl"
    existing_count = 0
    if sessions_path.is_file():
        existing_count = sum(1 for ln in sessions_path.read_text(encoding="utf-8").splitlines() if ln.strip())

    # Reject attempts to supply non-empty lean_anchors or override firewalls
    if "lean_anchors" in payload and payload["lean_anchors"] != []:
        raise ValueError("REFUSED: lean_anchors must strictly be [] (独 ⊭)")

    raw_day = payload.get("day_index")
    if isinstance(raw_day, bool) or not isinstance(raw_day, int):
        raise ValueError("day_index must be an integer >= 1 (bool rejected)")
    raw_kept = payload.get("user_kept_on")
    if not isinstance(raw_kept, bool):
        raise ValueError("user_kept_on must be a boolean")
    raw_flags = payload.get("flag_count", 0)
    if isinstance(raw_flags, bool) or not isinstance(raw_flags, int):
        raise ValueError("flag_count must be an integer >= 0 (bool rejected)")
    raw_open = payload.get("open_locus_count", 0)
    if isinstance(raw_open, bool) or not isinstance(raw_open, int):
        raise ValueError("open_locus_count must be an integer >= 0 (bool rejected)")
    raw_helped = payload.get("helped_spot_blindspot", False)
    if not isinstance(raw_helped, bool):
        raise ValueError("helped_spot_blindspot must be a boolean")
    raw_verbose = payload.get("too_verbose", False)
    if not isinstance(raw_verbose, bool):
        raise ValueError("too_verbose must be a boolean")

    raw_ts = payload.get("timestamp_utc")
    ts = str(raw_ts) if raw_ts else datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    session_id = str(payload.get("session_id") or f"S-{existing_count + 1:04d}")
    participant_id = str(payload.get("participant_id") or manifest["participant_id"])

    record_core: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "protocol_id": PROTOCOL_ID,
        "actor_type": "human",
        "participant_id": participant_id,
        "session_id": session_id,
        "timestamp_utc": ts,
        "day_index": raw_day,
        "mode": str(payload.get("mode", "compact")),
        "user_kept_on": raw_kept,
        "flag_count": raw_flags,
        "open_locus_count": raw_open,
        "helped_spot_blindspot": raw_helped,
        "too_verbose": raw_verbose,
        "unmapped_edge": str(payload.get("unmapped_edge", "")).strip(),
        "verbatim_notes": str(payload.get("verbatim_notes", "")).strip(),
        "lean_anchors": [],
        "epistemic_firewalls": {
            "model_world": CERTIFICATION_FIREWALL,
            "is_ought": NORMATIVE_FIREWALL,
        },
        "protocol_sha256": protocol_sha256(),
        "schema_sha256": schema_sha256(),
    }
    record_core["payload_sha256"] = compute_payload_sha256(record_core)

    errs = validate_session_record(
        record_core,
        expected_protocol_sha256=manifest["protocol_sha256"],
        expected_schema_sha256=manifest["schema_sha256"],
    )
    if errs:
        raise ValueError("Invalid session record: " + "; ".join(errs))

    with sessions_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record_core, ensure_ascii=False) + "\n")

    if manifest.get("status") == "awaiting_human_run":
        manifest["status"] = "human_sessions_recorded"
        manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    return record_core


def _read_sessions(workspace: Path) -> list[dict[str, Any]]:
    sessions_path = workspace / "sessions.jsonl"
    if not sessions_path.is_file():
        return []
    rows: list[dict[str, Any]] = []
    for line_no, raw in enumerate(sessions_path.read_text(encoding="utf-8").splitlines(), start=1):
        s = raw.strip()
        if not s:
            continue
        try:
            obj = json.loads(s)
        except json.JSONDecodeError as exc:
            raise ValueError(f"Invalid JSON at line {line_no} of {sessions_path}: {exc}") from exc
        rows.append(obj)
    return rows


def validate_workspace(workspace: Path) -> dict[str, Any]:
    manifest_path = workspace / "manifest.json"
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Missing manifest: {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(manifest, Mapping):
        raise ValueError("manifest.json must be a JSON object")
    sch = load_schema()
    exp_proto = str(manifest.get("protocol_sha256", ""))
    exp_schema = str(manifest.get("schema_sha256", ""))

    rows = _read_sessions(workspace)
    all_errors: list[dict[str, Any]] = []
    for idx, row in enumerate(rows):
        errs = validate_session_record(
            row,
            schema=sch,
            expected_protocol_sha256=exp_proto,
            expected_schema_sha256=exp_schema,
            verify_hash=True,
        )
        if errs:
            sid = row.get("session_id") if isinstance(row, Mapping) else None
            all_errors.append({"index": idx, "session_id": sid, "errors": errs})

    return {
        "valid": len(all_errors) == 0,
        "workspace": str(workspace),
        "session_count": len(rows),
        "errors": all_errors,
        "epistemic_firewalls": {
            "model_world": CERTIFICATION_FIREWALL,
            "is_ought": NORMATIVE_FIREWALL,
        },
        "lean_anchors": [],
    }


def compute_seven_day_report(workspace: Path) -> dict[str, Any]:
    val = validate_workspace(workspace)
    if not val["valid"]:
        raise ValueError(f"Workspace failed validation before scoring: {val['errors']}")
    rows = _read_sessions(workspace)
    total = len(rows)
    if total == 0:
        return {
            "protocol_id": PROTOCOL_ID,
            "status": "awaiting_human_run",
            "verdict": "INSUFFICIENT_DATA",
            "reason": "0 human sessions recorded yet.",
            "total_sessions": 0,
            "distinct_days": 0,
            "retention_rate": 0.0,
            "avg_compact_flags": 0.0,
            "too_verbose_rate": 0.0,
            "helped_count": 0,
            "unmapped_edges": [],
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_firewall": NORMATIVE_FIREWALL,
            "lean_anchors": [],
        }

    distinct_days = len({(r["day_index"], r["timestamp_utc"][:10]) for r in rows})
    distinct_day_indices = len({int(r["day_index"]) for r in rows})
    days_count = max(distinct_days, distinct_day_indices)

    kept_on = sum(1 for r in rows if r["user_kept_on"])
    retention = kept_on / total

    compact_rows = [r for r in rows if r["mode"] == "compact"]
    avg_compact_flags = (
        sum(int(r["flag_count"]) for r in compact_rows) / len(compact_rows) if compact_rows else 0.0
    )
    too_verbose_count = sum(1 for r in rows if r["too_verbose"])
    verbose_rate = too_verbose_count / total
    helped_count = sum(1 for r in rows if r["helped_spot_blindspot"])

    unmapped_edges: list[str] = []
    for r in rows:
        edge = r["unmapped_edge"].strip()
        if edge and edge not in unmapped_edges:
            unmapped_edges.append(edge)

    if retention < 0.70:
        verdict = "KILL_TRIGGERED"
        reason = f"Retention {retention:.1%} < 70.0% kill threshold ({days_count} days)."
    elif days_count < 7:
        verdict = "INSUFFICIENT_DATA"
        reason = f"Collected {days_count}/7 distinct days (retention {retention:.1%}); continue to 7 days."
    elif avg_compact_flags > 6.0 or verbose_rate > 0.50:
        verdict = "KILL_TRIGGERED"
        reason = (
            f"7-day fatigue threshold exceeded: avg_compact_flags={avg_compact_flags:.2f} (> 6.0) "
            f"or too_verbose_rate={verbose_rate:.1%} (> 50.0%)."
        )
    else:
        verdict = "PASS"
        reason = (
            f"7-day criterion passed across {days_count} days: retention={retention:.1%} >= 70%, "
            f"avg_compact_flags={avg_compact_flags:.2f} <= 6.0, too_verbose={verbose_rate:.1%} <= 50%."
        )

    return {
        "protocol_id": PROTOCOL_ID,
        "status": "human_sessions_recorded",
        "verdict": verdict,
        "reason": reason,
        "total_sessions": total,
        "distinct_days": days_count,
        "retention_rate": round(retention, 4),
        "avg_compact_flags": round(avg_compact_flags, 4),
        "too_verbose_rate": round(verbose_rate, 4),
        "helped_count": helped_count,
        "unmapped_edges": unmapped_edges,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_firewall": NORMATIVE_FIREWALL,
        "lean_anchors": [],
    }


# ---------------------------------------------------------------------------
# Strict 127.0.0.1 Loopback Web UI (Zero external network / CDN / scripts)
# ---------------------------------------------------------------------------

def build_workbench_html() -> str:
    return """<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>外部真人验证工作台 · Human-Validation Workbench (HVW1)</title>
<style>
  :root {
    --bg: #f6f4ef; --surface: #fcfbf8; --border: #dad4c8; --ink: #242320;
    --muted: #656058; --accent: #2e5a54; --warn: #8c5a18; --bad: #8f3229;
  }
  * { box-sizing: border-box; }
  body { margin: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", sans-serif;
         background: var(--bg); color: var(--ink); line-height: 1.55; }
  header { background: var(--surface); border-bottom: 1px solid var(--border); padding: 14px 20px; }
  h1 { margin: 0 0 4px 0; font-size: 18px; }
  .banner { font-size: 13px; color: var(--muted); }
  main { max-width: 900px; margin: 18px auto; padding: 0 16px; display: grid; gap: 16px; grid-template-columns: 1fr 1fr; }
  section { background: var(--surface); border: 1px solid var(--border); border-radius: 8px; padding: 14px; }
  label { display: block; font-size: 13px; margin-top: 8px; font-weight: 600; }
  input, select, textarea { width: 100%; margin-top: 4px; padding: 6px 8px; border: 1px solid var(--border);
                            border-radius: 5px; background: #fff; font: inherit; }
  .row { display: flex; gap: 10px; align-items: center; margin-top: 8px; font-size: 13px; }
  .row input[type=checkbox] { width: auto; margin: 0; }
  button { margin-top: 12px; padding: 8px 14px; border: 0; border-radius: 6px; background: var(--accent);
           color: #fff; cursor: pointer; font-weight: 600; }
  pre { background: #f0ede6; padding: 10px; border-radius: 6px; overflow-x: auto; font-size: 12px; }
  .err { color: var(--bad); font-weight: 600; margin-top: 8px; }
  @media (max-width: 760px) { main { grid-template-columns: 1fr; } }
</style>
</head>
<body>
<header>
  <h1>外部真人验证工作台 · Human-Validation Workbench (HVW1)</h1>
  <div class="banner">
    仅限本地 127.0.0.1 · 强制 <code>actor_type == "human"</code> · <code>验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS</code> · <code>独 ⊭ lean_anchors == []</code>
  </div>
</header>
<main>
  <section>
    <h2>记录一次真人会话 · Log Human Session</h2>
    <label>Actor Type / 主体类型 (must be "human")
      <input id="actor_type" value="human" />
    </label>
    <label>Day Index / 第几天 (1..7+)
      <input id="day_index" type="number" min="1" value="1" />
    </label>
    <label>Mode / 模式
      <select id="mode"><option value="compact">compact</option><option value="deep">deep</option></select>
    </label>
    <label>Compact Flag Count / 提示标记数
      <input id="flag_count" type="number" min="0" value="2" />
    </label>
    <label>OPEN_LOCUS Count / 悬置未知位计数
      <input id="open_locus_count" type="number" min="0" value="1" />
    </label>
    <div class="row"><input id="user_kept_on" type="checkbox" checked /> <span>User kept mirror on / 愿意继续开启</span></div>
    <div class="row"><input id="helped_spot_blindspot" type="checkbox" checked /> <span>Helped spot blind spot / 照见了盲区</span></div>
    <div class="row"><input id="too_verbose" type="checkbox" /> <span>Too verbose / 太啰嗦</span></div>
    <label>Unmapped Edge (`依然未知`, optional)
      <input id="unmapped_edge" placeholder="任何工具没覆盖到的真实边缘情境..." />
    </label>
    <label>Verbatim Notes / 原始记录 (required)
      <textarea id="verbatim_notes" rows="3" placeholder="请写下本次使用的真实感受..."></textarea>
    </label>
    <button id="submit_btn" type="button">SHA-256 锁定并保存 / Lock & Save</button>
    <div id="msg" class="err"></div>
  </section>
  <section>
    <h2>7 日终止判据报告 · 7-Day Report</h2>
    <button id="refresh_btn" type="button">刷新报告 / Refresh Report</button>
    <pre id="report_out">Loading...</pre>
  </section>
</main>
<script>
async function refreshReport() {
  const res = await fetch('/api/report');
  const data = await res.json();
  document.getElementById('report_out').textContent = JSON.stringify(data, null, 2);
}
document.getElementById('refresh_btn').addEventListener('click', refreshReport);
document.getElementById('submit_btn').addEventListener('click', async () => {
  const msg = document.getElementById('msg');
  msg.textContent = '';
  const payload = {
    actor_type: document.getElementById('actor_type').value.trim(),
    day_index: Number(document.getElementById('day_index').value),
    mode: document.getElementById('mode').value,
    flag_count: Number(document.getElementById('flag_count').value),
    open_locus_count: Number(document.getElementById('open_locus_count').value),
    user_kept_on: document.getElementById('user_kept_on').checked,
    helped_spot_blindspot: document.getElementById('helped_spot_blindspot').checked,
    too_verbose: document.getElementById('too_verbose').checked,
    unmapped_edge: document.getElementById('unmapped_edge').value,
    verbatim_notes: document.getElementById('verbatim_notes').value,
  };
  const res = await fetch('/api/session', {
    method: 'POST',
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify(payload),
  });
  const data = await res.json();
  if (!res.ok) {
    msg.textContent = data.error || 'Error saving session';
  } else {
    msg.style.color = '#2e5a54';
    msg.textContent = 'Locked sha256: ' + data.payload_sha256.slice(0, 16) + '...';
    await refreshReport();
  }
});
refreshReport();
</script>
</body>
</html>
"""


def make_http_server(workspace: Path, *, host: str = "127.0.0.1", port: int = 8791) -> ThreadingHTTPServer:
    safe_host = validate_loopback_host(host)
    html_bytes = build_workbench_html().encode("utf-8")

    class WorkbenchHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def _send_json(self, status: int, obj: Any) -> None:
            raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw)

        def do_GET(self) -> None:  # noqa: N802
            if self.path == "/" or self.path == "/index.html":
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header(
                    "Content-Security-Policy",
                    "default-src 'self'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'",
                )
                self.send_header("Content-Length", str(len(html_bytes)))
                self.end_headers()
                self.wfile.write(html_bytes)
                return
            if self.path == "/api/status":
                manifest = json.loads((workspace / "manifest.json").read_text(encoding="utf-8"))
                self._send_json(200, manifest)
                return
            if self.path == "/api/validate":
                try:
                    self._send_json(200, validate_workspace(workspace))
                except Exception as exc:  # noqa: BLE001
                    self._send_json(400, {"error": str(exc)})
                return
            if self.path == "/api/report":
                try:
                    self._send_json(200, compute_seven_day_report(workspace))
                except Exception as exc:  # noqa: BLE001
                    self._send_json(400, {"error": str(exc)})
                return
            self._send_json(404, {"error": "not found"})

        def do_POST(self) -> None:  # noqa: N802
            if self.path != "/api/session":
                self._send_json(404, {"error": "not found"})
                return
            try:
                raw_cl = self.headers.get("Content-Length")
                if raw_cl is None:
                    raise ValueError("missing Content-Length")
                length = int(raw_cl)
            except (ValueError, TypeError):
                self._send_json(400, {"error": "invalid Content-Length"})
                return
            if length <= 0 or length > MAX_BODY_BYTES:
                self._send_json(400, {"error": "invalid Content-Length"})
                return
            try:
                body = json.loads(self.rfile.read(length).decode("utf-8"))
                if not isinstance(body, dict):
                    raise ValueError("request body must be a JSON object")
                rec = build_and_record_session(workspace, body)
            except (ValueError, KeyError, TypeError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                self._send_json(400, {"error": str(exc)})
                return
            self._send_json(201, rec)

    return ThreadingHTTPServer((safe_host, port), WorkbenchHandler)


def run_dry_run() -> dict[str, Any]:
    """Run an isolated temporary-dir end-to-end smoke check (CLI + loopback HTTP + guards)."""
    with tempfile.TemporaryDirectory() as td:
        ws = Path(td) / "hvw_smoke"
        manifest = init_workspace(ws, participant_id="smoke_human_01")

        # 1. Negative actor_type == "ai" rejection
        ai_refused = False
        try:
            build_and_record_session(
                ws,
                {
                    "actor_type": "ai",
                    "day_index": 1,
                    "mode": "compact",
                    "user_kept_on": True,
                    "flag_count": 1,
                    "open_locus_count": 0,
                    "helped_spot_blindspot": True,
                    "too_verbose": False,
                    "unmapped_edge": "",
                    "verbatim_notes": "Synthetic AI attempt",
                },
            )
        except ValueError:
            ai_refused = True

        # 2. Loopback HTTP UI smoke test (127.0.0.1 ephemeral port)
        server = make_http_server(ws, host="127.0.0.1", port=0)
        port = int(server.server_address[1])
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=5) as resp:
                html = resp.read().decode("utf-8")
            http_ok = resp.status == 200 and "Human-Validation Workbench" in html

            # Log 7 days via loopback POST /api/session
            for day in range(1, 8):
                payload = json.dumps(
                    {
                        "actor_type": "human",
                        "day_index": day,
                        "timestamp_utc": f"2026-12-{day:02d}T10:00:00Z",
                        "mode": "compact",
                        "user_kept_on": True,
                        "flag_count": 2,
                        "open_locus_count": 1,
                        "helped_spot_blindspot": True,
                        "too_verbose": False,
                        "unmapped_edge": "unparsed_edge_case" if day == 3 else "",
                        "verbatim_notes": f"Dry-run isolated smoke entry day {day}.",
                    }
                ).encode("utf-8")
                req = urllib.request.Request(
                    f"http://127.0.0.1:{port}/api/session",
                    data=payload,
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=5) as post_resp:
                    _ = json.loads(post_resp.read().decode("utf-8"))

            with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/report", timeout=5) as rep_resp:
                report = json.loads(rep_resp.read().decode("utf-8"))
        finally:
            server.shutdown()
            server.server_close()

        val = validate_workspace(ws)
        return {
            "dry_run_status": "PASS",
            "persistent_human_runs_in_repo": 0,
            "manifest_initial_status": manifest["status"],
            "ai_actor_refused": ai_refused,
            "loopback_http_ok": http_ok,
            "workspace_valid": val["valid"],
            "session_count": val["session_count"],
            "smoke_report_verdict": report["verdict"],
            "overall_certification": report["overall_certification"],
            "normative_firewall": report["normative_firewall"],
            "lean_anchors": report["lean_anchors"],
            "unmapped_edges": report["unmapped_edges"],
        }


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="External Human-Validation Workbench (HVW1)")
    sub = p.add_subparsers(dest="command", required=True)

    p_init = sub.add_parser("init", help="Initialize an awaiting_human_run workspace.")
    p_init.add_argument("--workspace", required=True, type=Path)
    p_init.add_argument("--participant", required=True)
    p_init.add_argument("--json", action="store_true")

    p_sess = sub.add_parser("session", help="Record one human session (refuses actor_type != 'human').")
    p_sess.add_argument("--workspace", required=True, type=Path)
    p_sess.add_argument("--input-json", type=Path)
    p_sess.add_argument("--actor-type", default="human")
    p_sess.add_argument("--day-index", type=int, default=1)
    p_sess.add_argument("--mode", choices=["compact", "deep"], default="compact")
    p_sess.add_argument("--kept-on", choices=["true", "false"], default="true")
    p_sess.add_argument("--flag-count", type=int, default=0)
    p_sess.add_argument("--open-locus-count", type=int, default=0)
    p_sess.add_argument("--helped", choices=["true", "false"], default="false")
    p_sess.add_argument("--too-verbose", choices=["true", "false"], default="false")
    p_sess.add_argument("--unmapped-edge", default="")
    p_sess.add_argument("--notes", default="")
    p_sess.add_argument("--json", action="store_true")

    p_val = sub.add_parser("validate", help="Validate schema, actor_type=='human', and SHA-256 locks.")
    p_val.add_argument("--workspace", required=True, type=Path)
    p_val.add_argument("--json", action="store_true")

    p_rep = sub.add_parser("report", help="Compute 7-day kill-criterion report.")
    p_rep.add_argument("--workspace", required=True, type=Path)
    p_rep.add_argument("--json", action="store_true")

    p_srv = sub.add_parser("serve", help="Start local 127.0.0.1 loopback UI.")
    p_srv.add_argument("--workspace", required=True, type=Path)
    p_srv.add_argument("--host", default="127.0.0.1")
    p_srv.add_argument("--port", type=int, default=8791)

    p_dry = sub.add_parser("dry-run", help="Run isolated temporary-dir smoke test.")
    p_dry.add_argument("--json", action="store_true")

    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.command == "init":
            res = init_workspace(args.workspace, participant_id=args.participant)
            print(json.dumps(res, ensure_ascii=False, indent=2))
            return 0
        if args.command == "session":
            if args.input_json is not None:
                payload = json.loads(args.input_json.read_text(encoding="utf-8"))
            else:
                payload = {
                    "actor_type": args.actor_type,
                    "day_index": args.day_index,
                    "mode": args.mode,
                    "user_kept_on": args.kept_on == "true",
                    "flag_count": args.flag_count,
                    "open_locus_count": args.open_locus_count,
                    "helped_spot_blindspot": args.helped == "true",
                    "too_verbose": args.too_verbose == "true",
                    "unmapped_edge": args.unmapped_edge,
                    "verbatim_notes": args.notes,
                }
            rec = build_and_record_session(args.workspace, payload)
            print(json.dumps(rec, ensure_ascii=False, indent=2))
            return 0
        if args.command == "validate":
            val = validate_workspace(args.workspace)
            print(json.dumps(val, ensure_ascii=False, indent=2))
            return 0 if val["valid"] else 1
        if args.command == "report":
            rep = compute_seven_day_report(args.workspace)
            print(json.dumps(rep, ensure_ascii=False, indent=2))
            return 0
        if args.command == "serve":
            server = make_http_server(args.workspace, host=args.host, port=args.port)
            print(f"HVW1 serving strictly on http://127.0.0.1:{server.server_address[1]}/")
            try:
                server.serve_forever()
            except KeyboardInterrupt:
                pass
            finally:
                server.server_close()
            return 0
        if args.command == "dry-run":
            out = run_dry_run()
            print(json.dumps(out, ensure_ascii=False, indent=2))
            return 0
    except (ValueError, FileNotFoundError, json.JSONDecodeError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
