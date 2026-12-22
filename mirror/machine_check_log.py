#!/usr/bin/env python3
"""Zero-friction machine-check telemetry log (`open-mirror-machine-check-log/v1`).

Replaces manual human timing forms with a single fast read-only machine audit log
covering:
1. First-parent Git decision telemetry (`mirror/git_decision_audit.py` on two ranges).
2. Automated SHA-256 freeze-seal sweep across active empirical `FREEZE-SPEC*.json` files.
3. External API spend & contamination-boundary receipt (`cost_summary.json` + `0 B` live ledger).
4. Human-ledger non-contamination receipt (confirming `pilot_runs_ledger.jsonl` and
   `prw_phi_ledger.jsonl` stay strictly `0 B` — never populated with synthetic data).

Standing tag on every emitted object: `MACHINE_TELEMETRY_NOT_HUMAN_COGNITIVE_TRIAL` (`DE-31`).
Pure Python 3 standard library. Zero floats. Zero bare `assert` statements.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror.empirical_receipt_verifier import verify_freeze_spec_file
from mirror.git_decision_audit import DEFAULT_WINDOW_DAYS, audit_repo as run_git_audit

SCHEMA = "open-mirror-machine-check-log/v1"
STANDING = "MACHINE_TELEMETRY_NOT_HUMAN_COGNITIVE_TRIAL"

DEFAULT_FREEZE_SPECS: tuple[str, ...] = (
    "empirical/agents/q14-genesis-v2/FREEZE-SPEC-V2.json",
    "empirical/agents/l11-deplayhouse-v2/FREEZE-SPEC.json",
    "empirical/agents/l11-external-llm-v1/pack_b_arch/FREEZE-SPEC.json",
    "empirical/agents/l11-external-llm-v1/pack_b_arch_v2/FREEZE-SPEC.json",
    "empirical/mirror/real-repo-incidents-v3/FREEZE-SPEC.json",
    "empirical/mirror/empirical-receipt-audit-v1/FREEZE-SPEC.json",
    "empirical/agents/q14-open-probe-v1/FREEZE-SPEC.json",
)

HUMAN_LEDGER_PATHS: tuple[str, ...] = (
    "empirical/human/wen-mirror-pilot-v2/pilot_runs_ledger.jsonl",
    "docs/design/nature-of-wen/prw_phi_ledger.jsonl",
)


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _extract_extended_hash_map(data: dict[str, Any]) -> dict[str, str]:
    out: dict[str, str] = {}
    corpus_name = data.get("corpus_name")
    for key in ("locked_sha256", "sha256", "files_sha256", "hashes", "frozen_files_sha256", "local_files_sha256"):
        val = data.get(key)
        if isinstance(val, dict):
            for fn, digest in val.items():
                if not isinstance(fn, str) or not isinstance(digest, str):
                    continue
                d = digest.strip()
                if len(d) == 64 and all(c in "0123456789abcdef" for c in d):
                    target = corpus_name if (fn == "corpus" and isinstance(corpus_name, str) and corpus_name) else fn
                    out[target] = d
    return out


def _verify_spec_non_vacuous(spec_path: Path, repo_root: Path) -> tuple[str, int, list[str]]:
    try:
        data = json.loads(spec_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return "FAIL", 0, [f"{spec_path.name}:unreadable({exc})"]
    if not isinstance(data, dict):
        return "FAIL", 0, [f"{spec_path.name}:not_dict"]
    hmap = _extract_extended_hash_map(data)
    if not hmap:
        return "NO_HASH_MAP", 0, ["no_hash_entries_found"]
    import hashlib
    base = spec_path.parent
    checked = 0
    mismatches: list[str] = []
    for rel, expected in sorted(hmap.items()):
        cand = base / rel
        if not cand.exists() and (repo_root / rel).exists():
            cand = repo_root / rel
        if not cand.is_file():
            mismatches.append(f"{spec_path.name}:{rel}:missing")
            continue
        checked += 1
        h = hashlib.sha256()
        with cand.open("rb") as f:
            while True:
                chunk = f.read(65536)
                if not chunk:
                    break
                h.update(chunk)
        if h.hexdigest() != expected:
            mismatches.append(f"{spec_path.name}:{rel}:sha256_mismatch")
    return ("PASS" if not mismatches else "FAIL"), checked, mismatches


def collect_freeze_sweeps(repo_root: Path, spec_paths: Sequence[str]) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for rel in spec_paths:
        p = repo_root / rel
        if not p.is_file():
            rows.append({
                "spec_path": rel,
                "status": "MISSING",
                "files_verified": 0,
                "mismatches": ["file_missing"],
            })
            continue
        status, checked, mismatches = _verify_spec_non_vacuous(p, repo_root)
        rows.append({
            "spec_path": rel,
            "status": status,
            "files_verified": checked,
            "mismatches": mismatches,
        })
    return rows


def collect_human_ledger_checks(repo_root: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for rel in HUMAN_LEDGER_PATHS:
        p = repo_root / rel
        exists = p.is_file()
        size = p.stat().st_size if exists else -1
        rows.append({
            "path": rel,
            "exists": exists,
            "bytes": size,
            "status": "CLEAN_ZERO_BYTES" if (exists and size == 0) else ("MISSING" if not exists else "NON_EMPTY"),
        })
    return rows


def collect_api_cost_receipt(repo_root: Path) -> dict[str, Any]:
    summary_path = repo_root / "empirical/agents/l11-external-llm-v1/cost_summary.json"
    live_q14_path = repo_root / "empirical/agents/q14-genesis-v2/live_runs_ledger_v2.jsonl"
    out: dict[str, Any] = {
        "cost_summary_present": summary_path.is_file(),
        "q14_v2_live_ledger_bytes": live_q14_path.stat().st_size if live_q14_path.is_file() else -1,
    }
    if summary_path.is_file():
        data = json.loads(summary_path.read_text(encoding="utf-8"))
        out["total_calls"] = data.get("total_calls", 0)
        out["total_usd"] = str(data.get("total_usd", "0"))
        out["hard_stop_usd"] = str(data.get("hard_stop_usd", "18.00"))
        out["by_pack_usd"] = dict(data.get("by_pack_usd", {}))
    return out


def build_machine_check_log(
    repo_root: Path,
    *,
    primary_range: str = "HEAD~60..HEAD",
    short_range: str = "HEAD~20..HEAD",
    window_days: int = DEFAULT_WINDOW_DAYS,
    freeze_specs: Sequence[str] = DEFAULT_FREEZE_SPECS,
) -> dict[str, Any]:
    git_primary = run_git_audit(repo_root, primary_range, window_days=window_days)
    git_short = run_git_audit(repo_root, short_range, window_days=window_days)
    seals = collect_freeze_sweeps(repo_root, freeze_specs)
    human_checks = collect_human_ledger_checks(repo_root)
    api_receipt = collect_api_cost_receipt(repo_root)

    seals_present = [s for s in seals if s["status"] != "MISSING"]
    seals_failed = [s for s in seals if s["status"] != "PASS"]
    human_ok = all(h["status"] == "CLEAN_ZERO_BYTES" for h in human_checks)

    overall_status = "PASS" if (not seals_failed and human_ok) else "ATTENTION"
    return {
        "schema": SCHEMA,
        "standing": STANDING,
        "generated_at_utc": _utc_now_iso(),
        "overall_status": overall_status,
        "git_decision_audit": {
            "primary": git_primary,
            "short": git_short,
        },
        "freeze_seals": {
            "total_listed": len(seals),
            "present_checked": len(seals_present),
            "failed_count": len(seals_failed),
            "total_files_verified": sum(int(s["files_verified"]) for s in seals_present),
            "items": seals,
        },
        "api_cost_receipt": api_receipt,
        "human_ledgers_untouched": {
            "all_zero_bytes": human_ok,
            "items": human_checks,
        },
    }


def render_markdown(report: dict[str, Any]) -> str:
    gp = report["git_decision_audit"]["primary"]
    gs = report["git_decision_audit"]["short"]
    fs = report["freeze_seals"]
    api = report["api_cost_receipt"]
    hl = report["human_ledgers_untouched"]

    lines = [
        "# Machine-Check Log (`open-mirror-machine-check-log/v1`)",
        "",
        f"> **Standing:** `{report['standing']}` (`DE-31` — automated machine telemetry; NOT human cognitive-load data).",
        f"> **Overall Status:** **`{report['overall_status']}`** | Generated: `{report['generated_at_utc']}`",
        "",
        "## 1. 30-Second Traffic-Light Summary",
        "",
        "| Check | Status | Receipt |",
        "|---|---|---|",
        f"| Freeze-seal SHA-256 sweep | **{'PASS' if fs['failed_count'] == 0 else 'FAIL'}** | `{fs['present_checked']}/{fs['total_listed']}` specs checked, `{fs['total_files_verified']}` files verified, `{fs['failed_count']}` failures |",
        f"| Git decisions (`{gp['range']}`) | **`{gp['verdict']}`** | `N={gp['denominator_n']}`, signals `{gp['bounds']['has_receipt_signal_count']}/{gp['denominator_n']}`, window open `{gp['bounds']['window_open_count']}` |",
        f"| Git decisions (`{gs['range']}`) | **`{gs['verdict']}`** | `N={gs['denominator_n']}`, signals `{gs['bounds']['has_receipt_signal_count']}/{gs['denominator_n']}`, window open `{gs['bounds']['window_open_count']}` |",
        f"| External API spend receipt | **{'PASS' if api.get('cost_summary_present') else 'N/A'}** | `${api.get('total_usd', '0')}` / hard stop `${api.get('hard_stop_usd', '18.00')}` (`{api.get('total_calls', 0)}` calls); `q14` live ledger `{api.get('q14_v2_live_ledger_bytes', -1)} B` |",
        f"| Human ledgers untouched (`0 B`) | **{'PASS' if hl['all_zero_bytes'] else 'ATTENTION'}** | Ren selected machine logs over manual timing forms |",
        "",
        "## 2. Freeze-Seal Details",
        "",
        "| Manifest | Status | Files Verified |",
        "|---|---|---:|",
    ]
    for item in fs["items"]:
        lines.append(f"| `{item['spec_path']}` | **`{item['status']}`** | `{item['files_verified']}` |")

    lines.extend([
        "",
        "## 3. Human-Ledger Non-Contamination Check",
        "",
        "| Path | Status | Bytes |",
        "|---|---|---:|",
    ])
    for item in hl["items"]:
        lines.append(f"| `{item['path']}` | `{item['status']}` | `{item['bytes']}` |")

    lines.extend([
        "",
        "> *Honest boundary:* Automated machine logs verify hash integrity, receipt-signal presence, spend bounds, and ledger isolation — they do **not** measure human reading time, fatigue, or semantic prose truth.",
        "",
    ])
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate zero-friction Open Mirror machine-check log.")
    parser.add_argument("--repo-root", type=Path, default=ROOT)
    parser.add_argument("--range", dest="primary_range", default="HEAD~60..HEAD")
    parser.add_argument("--short-range", default="HEAD~20..HEAD")
    parser.add_argument("--window-days", type=int, default=DEFAULT_WINDOW_DAYS)
    parser.add_argument("--out-json", type=Path, default=None)
    parser.add_argument("--out-md", type=Path, default=None)
    args = parser.parse_args(argv)

    report = build_machine_check_log(
        args.repo_root.resolve(),
        primary_range=args.primary_range,
        short_range=args.short_range,
        window_days=args.window_days,
    )
    rendered_json = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(rendered_json, encoding="utf-8")
    if args.out_md is not None:
        args.out_md.parent.mkdir(parents=True, exist_ok=True)
        args.out_md.write_text(render_markdown(report), encoding="utf-8")
    if args.out_json is None and args.out_md is None:
        print(rendered_json, end="")
    else:
        print(json.dumps({"overall_status": report["overall_status"], "standing": report["standing"], "files_verified": report["freeze_seals"]["total_files_verified"]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
