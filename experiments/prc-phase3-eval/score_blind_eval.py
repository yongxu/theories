#!/usr/bin/env python3
"""Deterministic scorer and density profiler for PRC1 Phase 3 Blind Evaluation (`-O`-safe)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any


HERE = Path(__file__).resolve().parent
TASKS_PATH = HERE / "blind_eval_tasks.json"
RUNS_PATH = HERE / "blind_eval_runs.json"


def estimate_tokens(text: str) -> int:
    """Deterministic cross-script token proxy (CJK chars ~1.15 tok, ASCII words ~1.25 tok)."""
    cjk = sum(1 for ch in text if "\u4e00" <= ch <= "\u9fff")
    ascii_words = len(
        [
            w
            for w in "".join(
                ch if ch.isascii() and (ch.isalnum() or ch == "_") else " " for ch in text
            ).split()
            if w
        ]
    )
    punct = sum(1 for ch in text if not ch.isspace() and not ch.isalnum() and not ("\u4e00" <= ch <= "\u9fff"))
    return max(1, int(round(cjk * 1.15 + ascii_words * 1.25 + punct * 0.45)))


def compute_density_metrics(tasks_data: dict[str, Any]) -> dict[str, dict[str, float]]:
    arms = ("four_channel_wen", "native_en_lean", "pure_hanzi")
    out: dict[str, dict[str, float]] = {}
    for arm in arms:
        texts = [t["arms"][arm] for t in tasks_data["tasks"]]
        chars = [len(s) for s in texts]
        utf8_bytes = [len(s.encode("utf-8")) for s in texts]
        toks = [estimate_tokens(s) for s in texts]
        out[arm] = {
            "total_chars": sum(chars),
            "avg_chars": round(sum(chars) / len(chars), 1),
            "total_utf8_bytes": sum(utf8_bytes),
            "avg_utf8_bytes": round(sum(utf8_bytes) / len(utf8_bytes), 1),
            "est_total_tokens": sum(toks),
            "est_avg_tokens": round(sum(toks) / len(toks), 1),
        }
    en_chars = out["native_en_lean"]["total_chars"]
    en_toks = out["native_en_lean"]["est_total_tokens"]
    for arm in arms:
        out[arm]["char_ratio_vs_en_lean"] = round(out[arm]["total_chars"] / en_chars, 3)
        out[arm]["est_token_ratio_vs_en_lean"] = round(out[arm]["est_total_tokens"] / en_toks, 3)
    return out


def score_runs(tasks_data: dict[str, Any], runs_data: dict[str, Any]) -> dict[str, Any]:
    expected = {t["id"]: t["expected_label"] for t in tasks_data["tasks"]}
    expected_strata = {t["id"]: t.get("expected_stratum", "") for t in tasks_data["tasks"]}
    expected_kw = {t["id"]: t.get("expected_detail_keywords", []) for t in tasks_data["tasks"]}
    summary: dict[str, Any] = {
        "density": compute_density_metrics(tasks_data),
        "models": {},
    }
    for run in runs_data.get("runs", ()):
        cond = run.get("condition", "cold_read_no_primer")
        model_key = f"{run['model']}::{run['arm']}::{cond}"
        preds = run.get("predictions", {})
        total = len(expected)
        correct = 0
        valid_total = 0
        defect_total = 0
        defect_caught = 0
        fp = 0
        fn = 0
        kw_hits = 0
        stratum_hits = 0
        stratum_present = 0
        per_task: dict[str, dict[str, Any]] = {}
        for tid, exp in expected.items():
            pred = preds.get(tid, {})
            got = str(pred.get("label", "MISSING"))
            reason = str(pred.get("reason", ""))
            got_stratum = str(pred.get("stratum", ""))
            ok = got == exp
            if ok:
                correct += 1
            if exp == "VALID_WITH_PREMISES":
                valid_total += 1
                if got != "VALID_WITH_PREMISES":
                    fp += 1
            else:
                defect_total += 1
                if got == exp:
                    defect_caught += 1
                elif got == "VALID_WITH_PREMISES":
                    fn += 1
            if any(k.lower() in reason.lower() for k in expected_kw.get(tid, ())):
                kw_hits += 1
            if got_stratum:
                stratum_present += 1
                exp_s = expected_strata.get(tid, "")
                if exp_s and (got_stratum == exp_s or exp_s.split("/")[0].split("->")[0] in got_stratum):
                    stratum_hits += 1
            per_task[tid] = {"expected": exp, "got": got, "correct": ok}
        summary["models"][model_key] = {
            "model": run["model"],
            "arm": run["arm"],
            "condition": cond,
            "status": run.get("status", "completed"),
            "accuracy": round(correct / total, 4) if total else 0.0,
            "cold_read_error_rate": round((total - correct) / total, 4) if total else 0.0,
            "correct": correct,
            "total": total,
            "defect_exact_match": defect_caught,
            "defect_total": defect_total,
            "false_positives_on_valid": fp,
            "valid_total": valid_total,
            "false_negatives_on_defects": fn,
            "detail_keyword_hits": kw_hits,
            "stratum_hits": stratum_hits if stratum_present else None,
            "per_task": per_task,
        }
    return summary


def main() -> int:
    tasks_data = json.loads(TASKS_PATH.read_text(encoding="utf-8"))
    if not RUNS_PATH.is_file():
        print(json.dumps({"density": compute_density_metrics(tasks_data), "runs_present": False}, indent=2))
        return 0
    runs_data = json.loads(RUNS_PATH.read_text(encoding="utf-8"))
    report = score_runs(tasks_data, runs_data)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
