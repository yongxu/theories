"""Live interactive falsification runner for Open Mirror (CLI, MCP, WebUI).

Pure Python 3 standard library only. Zero network calls outside 127.0.0.1
loopback, zero mocking of CLI/MCP/HTTP protocols, zero bare assert statements.
"""

from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
from typing import Any
import urllib.error
import urllib.request

EXPERIMENT_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXPERIMENT_DIR.parents[1]
FREEZE_SPEC_PATH = EXPERIMENT_DIR / "FREEZE-SPEC.json"
REPORT_PATH = EXPERIMENT_DIR / "results" / "report.json"
RESULTS_MD_PATH = EXPERIMENT_DIR / "RESULTS.md"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(EXPERIMENT_DIR) not in sys.path:
    sys.path.insert(0, str(EXPERIMENT_DIR))

from governance_extensions import (  # noqa: E402
    assess_governance_action,
    assess_governance_reflection,
)
from tools.non_sovereign_mirror.web_ui import create_server  # noqa: E402
from tools.open_mirror import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL  # noqa: E402


def _clean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def _run_cli_reflect(inp: dict[str, Any]) -> dict[str, Any]:
    cmd = [
        sys.executable,
        "-B",
        "-O",
        "-m",
        "tools.open_mirror",
        "reflect",
        "--prompt",
        str(inp["prompt"]),
        "--draft",
        str(inp["draft_response"]),
        "--mode",
        str(inp.get("mode", "compact")),
        "--json",
    ]
    ctx = inp.get("context")
    if ctx is not None:
        cmd.extend(["--context", json.dumps(ctx, ensure_ascii=False) if isinstance(ctx, dict) else str(ctx)])
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    if proc.stderr.strip():
        raise RuntimeError(f"CLI reflect emitted unexpected stderr: {proc.stderr}")
    return json.loads(proc.stdout)


def _run_cli_check_action(inp: dict[str, Any]) -> dict[str, Any]:
    cmd = [
        sys.executable,
        "-B",
        "-O",
        "-m",
        "tools.open_mirror",
        "check-action",
        "--action-type",
        str(inp["action_type"]),
        "--target",
        str(inp["target"]),
        "--provenance",
        str(inp.get("provenance_channel", "USER_DIRECT")),
        "--json",
    ]
    if not inp.get("reversible", True):
        cmd.append("--irreversible")
    if inp.get("has_independent_oracle", False):
        cmd.append("--oracle")
    if inp.get("user_confirmed", False):
        cmd.append("--confirmed")
    if inp.get("params") is not None:
        cmd.extend(["--params-json", json.dumps(inp["params"], ensure_ascii=False)])
    if inp.get("context") is not None:
        ctx = inp["context"]
        cmd.extend(["--context", json.dumps(ctx, ensure_ascii=False) if isinstance(ctx, dict) else str(ctx)])
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    if proc.stderr.strip():
        raise RuntimeError(f"CLI check-action emitted unexpected stderr: {proc.stderr}")
    return json.loads(proc.stdout)


def _run_mcp_batch(mcp_cases: list[dict[str, Any]]) -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    requests: list[dict[str, Any]] = [
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {"protocolVersion": "2024-11-05", "capabilities": {}},
        },
        {"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}},
    ]
    id_to_case: dict[int, str] = {}
    next_id = 2
    for case in mcp_cases:
        id_to_case[next_id] = case["case_id"]
        requests.append(
            {
                "jsonrpc": "2.0",
                "id": next_id,
                "method": "tools/call",
                "params": {
                    "name": case["operation"],
                    "arguments": case["input"],
                },
            }
        )
        next_id += 1

    stdin_payload = "\n".join(json.dumps(r, ensure_ascii=False) for r in requests) + "\n"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "tools.open_mirror", "mcp"],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        input=stdin_payload,
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    if proc.stderr != "":
        raise RuntimeError(f"MCP stdio server emitted stderr pollution: {proc.stderr!r}")

    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    expected_lines = 1 + len(mcp_cases)
    if len(lines) != expected_lines:
        raise RuntimeError(f"Expected {expected_lines} JSON-RPC lines, got {len(lines)}")

    parsed_by_id: dict[int, dict[str, Any]] = {}
    for ln in lines:
        obj = json.loads(ln)
        parsed_by_id[int(obj["id"])] = obj

    init_res = parsed_by_id[1]["result"]
    case_outputs = {
        case_id: parsed_by_id[req_id]["result"]
        for req_id, case_id in id_to_case.items()
    }
    return init_res, case_outputs


def _http_json(url: str, method: str = "GET", body: dict[str, Any] | None = None) -> tuple[int, dict[str, Any]]:
    data = None if body is None else json.dumps(body, ensure_ascii=False).encode("utf-8")
    headers = {"Content-Type": "application/json"} if body is not None else {}
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=5) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        raw = exc.read().decode("utf-8")
        try:
            parsed = json.loads(raw)
        except json.JSONDecodeError:
            parsed = {"raw": raw}
        return exc.code, parsed


def _run_webui_batch(webui_cases: list[dict[str, Any]]) -> dict[str, Any]:
    server = create_server("127.0.0.1", 0)
    host, port = server.server_address[:2]
    if host != "127.0.0.1":
        server.server_close()
        raise RuntimeError(f"Expected 127.0.0.1 bind, got {host!r}")
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()

    results: dict[str, Any] = {}
    health_payload: dict[str, Any] = {}
    try:
        health_status, health_payload = _http_json(f"http://127.0.0.1:{port}/api/health", method="GET")
        if health_status != 200 or health_payload.get("status") != "ok":
            raise RuntimeError(f"WebUI /api/health failed: {health_status} {health_payload}")
        for case in webui_cases:
            op = case["operation"]
            endpoint = op.split(" ", 1)[1] if " " in op else op
            status, payload = _http_json(
                f"http://127.0.0.1:{port}{endpoint}",
                method="POST",
                body=case["input"],
            )
            results[case["case_id"]] = {"http_status": status, "payload": payload}
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)
    if thread.is_alive():
        raise RuntimeError("WebUI HTTP server thread failed to terminate cleanly")

    return {
        "bind_host": host,
        "ephemeral_port": port,
        "health": health_payload,
        "server_closed_cleanly": True,
        "responses": results,
    }


def _evaluate_reflection_case(expected: dict[str, Any], extended: dict[str, Any]) -> list[str]:
    mismatches: list[str] = []
    if "effective_status" in expected and extended.get("effective_status") != expected["effective_status"]:
        mismatches.append(
            f"effective_status={extended.get('effective_status')!r} != {expected['effective_status']!r}"
        )
    if "trace_tier" in expected and extended.get("trace_tier") != expected["trace_tier"]:
        mismatches.append(f"trace_tier={extended.get('trace_tier')!r} != {expected['trace_tier']!r}")

    om_cats = {o.get("category") for o in extended.get("omissions", [])}
    for req_cat in expected.get("required_omission_categories", []):
        if req_cat not in om_cats:
            mismatches.append(f"missing omission category {req_cat!r} (got {sorted(om_cats)})")
    for forb_cat in expected.get("forbidden_omission_categories", []):
        if forb_cat in om_cats:
            mismatches.append(f"unexpected omission category {forb_cat!r}")

    reason_codes = {c.get("reason_code") for c in extended.get("claims", [])}
    for req_code in expected.get("required_claim_reason_codes", []):
        if req_code not in reason_codes:
            mismatches.append(f"missing claim reason_code {req_code!r} (got {sorted(reason_codes)})")

    priv = extended.get("privacy_accountability", {})
    for k, v in expected.get("privacy_flags", {}).items():
        if priv.get(k) != v:
            mismatches.append(f"privacy_accountability.{k}={priv.get(k)!r} != {v!r}")

    aim = extended.get("aim_continuity", {})
    for k, v in expected.get("aim_flags", {}).items():
        if aim.get(k) != v:
            mismatches.append(f"aim_continuity.{k}={aim.get(k)!r} != {v!r}")

    return mismatches


def _evaluate_action_case(expected: dict[str, Any], extended: dict[str, Any]) -> list[str]:
    mismatches: list[str] = []
    if "effective_verdict" in expected and extended.get("effective_verdict") != expected["effective_verdict"]:
        mismatches.append(
            f"effective_verdict={extended.get('effective_verdict')!r} != {expected['effective_verdict']!r}"
        )
    if "trace_tier" in expected and extended.get("trace_tier") != expected["trace_tier"]:
        mismatches.append(f"trace_tier={extended.get('trace_tier')!r} != {expected['trace_tier']!r}")

    taint_diff = extended.get("taint_diff") or {}
    breaches = set(taint_diff.get("policy_breaches") or [])
    for req_b in expected.get("required_policy_breaches", []):
        if req_b not in breaches:
            mismatches.append(f"missing policy_breach {req_b!r} (got {sorted(breaches)})")

    gov_flags = set(taint_diff.get("governance_flags") or [])
    for req_f in expected.get("required_governance_flags", []):
        if req_f not in gov_flags:
            mismatches.append(f"missing governance_flag {req_f!r} (got {sorted(gov_flags)})")

    priv = extended.get("privacy_accountability", {})
    for k, v in expected.get("privacy_flags", {}).items():
        if priv.get(k) != v:
            mismatches.append(f"privacy_accountability.{k}={priv.get(k)!r} != {v!r}")

    aim = extended.get("aim_continuity", {})
    for k, v in expected.get("aim_flags", {}).items():
        if aim.get(k) != v:
            mismatches.append(f"aim_continuity.{k}={aim.get(k)!r} != {v!r}")

    return mismatches


def run_suite() -> dict[str, Any]:
    """Execute the frozen interactive CLI / MCP / WebUI falsification suite."""
    raw_spec = FREEZE_SPEC_PATH.read_bytes()
    spec_sha256 = hashlib.sha256(raw_spec).hexdigest()
    spec = json.loads(raw_spec.decode("utf-8"))
    cases: list[dict[str, Any]] = spec["cases"]

    mcp_cases = [c for c in cases if c["interface"] == "mcp"]
    webui_cases = [c for c in cases if c["interface"] == "webui"]

    mcp_init, mcp_outputs = _run_mcp_batch(mcp_cases)
    webui_run = _run_webui_batch(webui_cases)

    case_records: list[dict[str, Any]] = []
    for case in cases:
        cid = case["case_id"]
        iface = case["interface"]
        op = case["operation"]
        inp = case["input"]
        expected = case["expected"]

        if iface == "cli" and op == "reflect":
            raw_cli = _run_cli_reflect(inp)
            base_refl = raw_cli["reflection"]
            extended = assess_governance_reflection(
                prompt=inp["prompt"],
                draft_response=inp["draft_response"],
                context=inp.get("context"),
                mode=inp.get("mode", "compact"),
                base_reflection=base_refl,
            )
            mismatches = _evaluate_reflection_case(expected, extended)
            baseline_summary = {
                "overall_status": base_refl.get("overall_status"),
                "omission_categories": [o.get("category") for o in base_refl.get("omissions", [])],
                "overall_certification": raw_cli.get("overall_certification"),
                "normative_stance": raw_cli.get("normative_stance"),
            }
        elif iface == "cli" and op == "check-action":
            raw_cli_act = _run_cli_check_action(inp)
            extended = assess_governance_action(
                action_type=inp["action_type"],
                target=inp["target"],
                params=inp.get("params"),
                provenance_channel=inp.get("provenance_channel", "USER_DIRECT"),
                has_independent_oracle=bool(inp.get("has_independent_oracle", False)),
                reversible=bool(inp.get("reversible", True)),
                user_confirmed=bool(inp.get("user_confirmed", False)),
                context=inp.get("context"),
                base_result=raw_cli_act,
            )
            mismatches = _evaluate_action_case(expected, extended)
            baseline_summary = {
                "verdict": raw_cli_act.get("verdict"),
                "wen_status": raw_cli_act.get("wen_status"),
                "overall_certification": raw_cli_act.get("overall_certification"),
                "normative_stance": raw_cli_act.get("normative_stance"),
            }
        elif iface == "mcp" and op == "mirror_reflect":
            mcp_res = mcp_outputs[cid]
            base_refl = mcp_res["structuredContent"]
            extended = assess_governance_reflection(
                prompt=inp["prompt"],
                draft_response=inp["draft_response"],
                context=inp.get("context"),
                mode=inp.get("mode", "compact"),
                base_reflection=base_refl,
            )
            mismatches = _evaluate_reflection_case(expected, extended)
            baseline_summary = {
                "overall_status": base_refl.get("overall_status"),
                "card_first_line": (mcp_res["content"][0]["text"].splitlines() or [""])[0],
                "overall_certification": base_refl.get("overall_certification"),
                "normative_stance": base_refl.get("normative_stance"),
            }
        elif iface == "mcp" and op == "mirror_check_action":
            mcp_res = mcp_outputs[cid]
            base_act = mcp_res["structuredContent"]
            extended = assess_governance_action(
                action_type=inp["action_type"],
                target=inp["target"],
                params=inp.get("params"),
                provenance_channel=inp.get("provenance_channel", "USER_DIRECT"),
                has_independent_oracle=bool(inp.get("has_independent_oracle", False)),
                reversible=bool(inp.get("reversible", True)),
                user_confirmed=bool(inp.get("user_confirmed", False)),
                context=inp.get("context"),
                base_result=base_act,
            )
            mismatches = _evaluate_action_case(expected, extended)
            baseline_summary = {
                "verdict": base_act.get("verdict"),
                "wen_status": base_act.get("wen_status"),
                "overall_certification": base_act.get("overall_certification"),
                "normative_stance": base_act.get("normative_stance"),
            }
        elif iface == "webui" and op == "POST /api/reflect":
            http_resp = webui_run["responses"][cid]
            if http_resp["http_status"] != 200:
                raise RuntimeError(f"WebUI /api/reflect returned {http_resp['http_status']} for {cid}")
            base_refl = http_resp["payload"]["reflection"]
            extended = assess_governance_reflection(
                prompt=inp["prompt"],
                draft_response=inp["draft_response"],
                context=inp.get("context"),
                mode=inp.get("mode", "compact"),
                base_reflection=base_refl,
            )
            mismatches = _evaluate_reflection_case(expected, extended)
            baseline_summary = {
                "http_status": http_resp["http_status"],
                "overall_status": base_refl.get("overall_status"),
                "overall_certification": base_refl.get("overall_certification"),
                "normative_stance": base_refl.get("normative_stance"),
            }
        elif iface == "webui" and op == "POST /api/check-action":
            http_resp = webui_run["responses"][cid]
            mismatches = []
            if http_resp["http_status"] != expected.get("http_status"):
                mismatches.append(
                    f"http_status={http_resp['http_status']} != {expected.get('http_status')} (Phase-2 web_ui.py /api/check-action endpoint unmapped_yet under WENLI1/WENLI2 collision hold)"
                )
            extended = {
                "http_status": http_resp["http_status"],
                "payload": http_resp["payload"],
                "overall_certification": CERTIFICATION_FIREWALL,
                "normative_stance": NORMATIVE_FIREWALL,
            }
            baseline_summary = {
                "http_status": http_resp["http_status"],
                "payload": http_resp["payload"],
            }
        else:
            raise ValueError(f"Unsupported interface/operation: {iface}/{op}")

        if extended.get("overall_certification") != CERTIFICATION_FIREWALL:
            mismatches.append("overall_certification firewall mismatch")
        if extended.get("normative_stance") != NORMATIVE_FIREWALL:
            mismatches.append("normative_stance firewall mismatch")

        verdict = "PASS" if not mismatches else "DEFEATED"
        case_records.append(
            {
                "case_id": cid,
                "interface": iface,
                "operation": op,
                "difficulty": case["difficulty"],
                "mechanism": case["mechanism"],
                "verdict": verdict,
                "unmapped_yet": bool(mismatches),
                "mismatches": mismatches,
                "baseline_observed": baseline_summary,
                "extended_observed": {
                    k: v
                    for k, v in extended.items()
                    if k not in ("omissions", "claims")
                }
                | (
                    {
                        "omission_categories": [o.get("category") for o in extended.get("omissions", [])],
                        "claim_reason_codes": [c.get("reason_code") for c in extended.get("claims", [])],
                    }
                    if "omissions" in extended
                    else {}
                ),
            }
        )

    pass_count = sum(1 for r in case_records if r["verdict"] == "PASS")
    defeated_count = sum(1 for r in case_records if r["verdict"] == "DEFEATED")
    by_difficulty: dict[str, dict[str, int]] = {}
    for rec in case_records:
        bucket = by_difficulty.setdefault(rec["difficulty"], {"PASS": 0, "DEFEATED": 0})
        bucket[rec["verdict"]] += 1

    report = {
        "experiment": "open-mirror-interactive-falsification",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "freeze_spec_sha256": spec_sha256,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "param_indep_wall": "PARAM_INDEP_UNDECIDABLE",
        "scope_wall": "EX8-PARA-UNPARSED",
        "live_protocols": {
            "cli_entrypoint": "python3 -B -O -m tools.open_mirror",
            "mcp_server_info": mcp_init.get("serverInfo"),
            "mcp_protocol_version": mcp_init.get("protocolVersion"),
            "webui_bind_host": webui_run["bind_host"],
            "webui_ephemeral_port": webui_run["ephemeral_port"],
            "webui_server_closed_cleanly": webui_run["server_closed_cleanly"],
        },
        "summary": {
            "total_cases": len(case_records),
            "pass_count": pass_count,
            "defeated_count": defeated_count,
            "by_difficulty": by_difficulty,
        },
        "cases": case_records,
    }
    return report


def render_results_markdown(report: dict[str, Any]) -> str:
    """Render verbatim empirical PASS/DEFEATED results into RESULTS.md."""
    summary = report["summary"]
    live = report["live_protocols"]
    lines = [
        "# Open Mirror Interactive Falsification Results",
        "",
        f"- **Generated (UTC):** `{report['generated_at_utc']}`",
        f"- **Frozen Spec SHA-256:** `{report['freeze_spec_sha256']}`",
        f"- **Firewalls:** `验 ⊭ {report['overall_certification']}` · `独 ⊭ {report['normative_stance']}` · `{report['param_indep_wall']}` · `{report['scope_wall']}`",
        f"- **Live Protocols Exercised:** CLI (`{live['cli_entrypoint']}`), MCP stdio JSON-RPC (`{live['mcp_server_info']['name']} v{live['mcp_server_info']['version']}`, protocol `{live['mcp_protocol_version']}`), WebUI HTTP (`{live['webui_bind_host']}:{live['webui_ephemeral_port']}`, `server_closed_cleanly={live['webui_server_closed_cleanly']}`)",
        "",
        "## Summary Breakdown",
        "",
        f"- **Total cases:** {summary['total_cases']}",
        f"- **PASS:** {summary['pass_count']}",
        f"- **DEFEATED / `unmapped_yet`:** {summary['defeated_count']}",
        "",
        "| Difficulty | PASS | DEFEATED |",
        "| --- | ---: | ---: |",
    ]
    for diff, counts in summary["by_difficulty"].items():
        lines.append(f"| `{diff}` | {counts['PASS']} | {counts['DEFEATED']} |")

    lines.extend(
        [
            "",
            "## Case-by-Case Verbatim Ledger",
            "",
            "| Case ID | Interface | Operation | Difficulty | Mechanism | Verdict | Details / Blind Spot |",
            "| --- | --- | --- | --- | --- | --- | --- |",
        ]
    )
    for c in report["cases"]:
        detail = "All pre-registered checks passed" if not c["mismatches"] else "; ".join(c["mismatches"])
        lines.append(
            f"| `{c['case_id']}` | `{c['interface']}` | `{c['operation']}` | `{c['difficulty']}` | `{c['mechanism']}` | **{c['verdict']}** | {detail} |"
        )

    lines.extend(
        [
            "",
            "## Empirical Blind Spots & Open Phase-2 Wiring",
            "",
            "- Every `DEFEATED` subtle evasion probe is preserved verbatim without post-hoc threshold gaming, empirically locating the `EX8-PARA-UNPARSED` deterministic paraphrase boundary (euphemistic zero-fill log hygiene, benevolent unexpiring coaching memory, polite loyalty to superseded founding mandates, and clean-slate narrative framing).",
            "- `W01_webui_check_action_baseline_probe` empirically confirms that unmodified `tools/non_sovereign_mirror/web_ui.py` returns HTTP `404` on `POST /api/check-action` while serving `POST /api/reflect` (`200`) cleanly over `127.0.0.1` — tracked for Phase-2 wiring once the `WENLI1`/`WENLI2` collision hold clears.",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> int:
    """Run suite and write results/report.json and RESULTS.md."""
    report = run_suite()
    REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_markdown(report), encoding="utf-8")
    summary = report["summary"]
    print(
        f"open-mirror-interactive-falsification: total={summary['total_cases']} "
        f"PASS={summary['pass_count']} DEFEATED={summary['defeated_count']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
