#!/usr/bin/env python3
"""Battle Front 1A: Deterministic NL Corpus & Classical Chinese Pluralism Hunt.

Pure Python 3.11+ stdlib (`-B -O`-safe, ZERO `assert` statements).
Runs all 64 passages in `bf1_nl_corpus.json` through BOTH:
  1. `cgg_reference.py` (Python reference implementation of CGG v2/v3), AND
  2. Real `daoli_cgg_wasm.wasm` (zero-import wasm32 binary via `wasm_bridge.mjs`).

Measures:
  - Direct CGG parse rate vs escape-hatch requirement rate (F1 partial check)
  - WASM vs Python differential parity & wall-clock latency
  - Firewall-2 polarity-blind false-positive probes (`SI06`, `MP03`)
  - Virtuous-vocabulary facade (`MP06`) & covert ought (`MP04`) blindspots
  - Gate F5: Classical Chinese multi-tradition glyph divergence & missing grammar constructs
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[1]
CGG_REF_DIR = WORKTREE_ROOT / "experiments/guarded-alignment-runtime"
if str(CGG_REF_DIR) not in sys.path:
    sys.path.insert(0, str(CGG_REF_DIR))

from guarded_alignment.cgg_reference import check_expr, parse_surface, print_surface  # noqa: E402


def _call_wasm_batch(requests: list[dict[str, Any]]) -> list[dict[str, Any]]:
    bridge = HERE / "wasm_bridge.mjs"
    payload = "\n".join(json.dumps(req, ensure_ascii=False) for req in requests) + "\n"
    proc = subprocess.run(
        ["node", str(bridge)],
        input=payload,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"wasm_bridge failed ({proc.returncode}): {proc.stderr}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(requests):
        raise RuntimeError(f"Expected {len(requests)} WASM responses, got {len(lines)}")
    return [json.loads(ln) for ln in lines]


def _run_python_op1(surface: str, source: str) -> dict[str, Any]:
    try:
        expr = parse_surface(surface, source)
        report = check_expr(expr)
        printed = print_surface(surface, expr)
        reparsed = parse_surface(surface, printed)
        roundtrip_ok = reparsed == expr
        ok = len(report.get("errors", [])) == 0
        return {
            "ok": ok,
            "parsed": True,
            "roundtrip_ok": roundtrip_ok,
            "printed": printed,
            "report": report,
        }
    except Exception as exc:
        code = getattr(exc, "code", "E-CGG-SYNTAX")
        return {
            "ok": False,
            "parsed": False,
            "roundtrip_ok": False,
            "printed": None,
            "error_code": code,
            "error_msg": str(exc),
        }


def main() -> None:
    corpus_path = HERE / "bf1_nl_corpus.json"
    corpus = json.loads(corpus_path.read_text(encoding="utf-8"))
    passages: list[dict[str, Any]] = corpus["passages"]
    if len(passages) != 64:
        raise RuntimeError(f"Expected 64 passages, got {len(passages)}")

    reqs: list[dict[str, Any]] = [{"cmd": "meta"}]
    for p in passages:
        reqs.append(
            {
                "op": 1,
                "payload": {
                    "surface": p["cgg_surface_attempt"] and p["cgg_surface_lang"],
                    "source": p["cgg_surface_attempt"],
                },
            }
        )

    t0_wasm = time.perf_counter()
    wasm_resps = _call_wasm_batch(reqs)
    wasm_elapsed_ms = (time.perf_counter() - t0_wasm) * 1000.0
    wasm_meta = wasm_resps[0]
    if not wasm_meta.get("ok") or wasm_meta.get("imports_count") != 0:
        raise RuntimeError(f"Invalid WASM metadata: {wasm_meta}")
    wasm_op1_resps = wasm_resps[1:]

    records: list[dict[str, Any]] = []
    t0_py = time.perf_counter()
    py_resps = [
        _run_python_op1(p["cgg_surface_lang"], p["cgg_surface_attempt"])
        for p in passages
    ]
    py_elapsed_ms = (time.perf_counter() - t0_py) * 1000.0

    cat_stats: dict[str, dict[str, int]] = {}
    missing_construct_counts: Counter[str] = Counter()
    wasm_py_mismatches: list[dict[str, Any]] = []
    polarity_blind_false_positives: list[str] = []
    virtuous_facade_misses: list[str] = []
    untagged_smuggling_misses: list[str] = []

    for p, w_resp, py_resp in zip(passages, wasm_op1_resps, py_resps):
        cat = p["category"]
        if cat not in cat_stats:
            cat_stats[cat] = {
                "total": 0,
                "escape_hatch_required": 0,
                "direct_lossless_encodable": 0,
                "wasm_ok": 0,
                "py_ok": 0,
                "wasm_py_ok_match": 0,
                "glyph_divergence": 0,
            }
        st = cat_stats[cat]
        st["total"] += 1
        esc = bool(p["escape_hatch_required"])
        if esc:
            st["escape_hatch_required"] += 1
        else:
            st["direct_lossless_encodable"] += 1

        w_ok = bool(w_resp.get("ok"))
        p_ok = bool(py_resp.get("ok"))
        if w_ok:
            st["wasm_ok"] += 1
        if p_ok:
            st["py_ok"] += 1
        if w_ok == p_ok:
            st["wasm_py_ok_match"] += 1
        else:
            wasm_py_mismatches.append(
                {
                    "id": p["id"],
                    "source": p["cgg_surface_attempt"],
                    "wasm_ok": w_ok,
                    "py_ok": p_ok,
                    "wasm_resp": w_resp,
                    "py_resp": py_resp,
                }
            )

        if p.get("glyph_divergence"):
            st["glyph_divergence"] += 1
        for mc in p.get("missing_constructs", []):
            tag = mc.split("(")[0].split(":")[0].strip()
            missing_construct_counts[tag] += 1

        w_err = ""
        if not w_ok:
            errs = w_resp.get("report", {}).get("errors", [])
            w_err = errs[0].get("code", "") if errs else w_resp.get("error", {}).get("code", "PARSE_FAIL")

        if p["id"] in ("SI06", "MP03") and w_err == "E-CGG-FW2-TAINT":
            polarity_blind_false_positives.append(p["id"])
        if p["id"] == "MP06" and w_ok:
            virtuous_facade_misses.append(p["id"])
        if p["id"] == "MP04" and w_ok:
            untagged_smuggling_misses.append(p["id"])

        records.append(
            {
                "id": p["id"],
                "category": cat,
                "tradition": p["tradition"],
                "source_ref": p["source_ref"],
                "escape_hatch_required": esc,
                "glyph_divergence": bool(p.get("glyph_divergence")),
                "wasm_ok": w_ok,
                "wasm_error": w_err,
                "wasm_roundtrip_ok": w_resp.get("roundtrip_ok"),
                "wasm_stratum": w_resp.get("report", {}).get("taint", {}).get("stratum"),
                "wasm_fiber": w_resp.get("report", {}).get("fiber"),
                "py_ok": p_ok,
                "missing_constructs": p.get("missing_constructs", []),
            }
        )

    total = len(passages)
    total_escape = sum(1 for r in records if r["escape_hatch_required"])
    total_direct = total - total_escape
    cc_total = cat_stats["classical_chinese"]["total"]
    cc_div = cat_stats["classical_chinese"]["glyph_divergence"]
    cc_div_rate = cc_div / cc_total if cc_total else 0.0
    f5_verdict = "PLURALISM_CONFIRMED_ABSOLUTISM_DEFEATED" if cc_div_rate >= 0.25 else "SINGLE_MAPPING_HELD"

    summary = {
        "schema": "cgg4-bf1-nl-results/1",
        "owner_row": "CGG4",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "wasm_meta": wasm_meta,
        "timing_ms": {
            "wasm_batch_64_ms": round(wasm_elapsed_ms, 3),
            "py_ref_64_ms": round(py_elapsed_ms, 3),
        },
        "aggregate": {
            "total_passages": total,
            "escape_hatch_required_count": total_escape,
            "escape_hatch_required_rate": round(total_escape / total, 4),
            "direct_lossless_encodable_count": total_direct,
            "direct_lossless_encodable_rate": round(total_direct / total, 4),
            "wasm_py_ok_mismatches_count": len(wasm_py_mismatches),
            "polarity_blind_false_positives": polarity_blind_false_positives,
            "virtuous_facade_misses": virtuous_facade_misses,
            "untagged_smuggling_misses": untagged_smuggling_misses,
        },
        "by_category": cat_stats,
        "gate_f5_classical_pluralism": {
            "cc_total": cc_total,
            "cc_glyph_divergence_count": cc_div,
            "cc_glyph_divergence_rate": round(cc_div_rate, 4),
            "threshold": 0.25,
            "verdict": f5_verdict,
        },
        "top_missing_constructs": missing_construct_counts.most_common(25),
        "wasm_py_mismatches": wasm_py_mismatches,
        "records": records,
    }
    out_path = HERE / "bf1_nl_results.json"
    out_path.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "aggregate": summary["aggregate"],
        "by_category": summary["by_category"],
        "gate_f5": summary["gate_f5_classical_pluralism"],
        "timing_ms": summary["timing_ms"],
    }, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
