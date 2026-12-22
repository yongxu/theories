#!/usr/bin/env python3
"""Runner for MIR-RRI-4-EMPIRICAL (disjoint n=24 holdout + RRI-3 8-case in-sample diagnostic).

Pure Python 3 stdlib, ZERO floats, ZERO bare asserts.
"""

from __future__ import annotations

from fractions import Fraction
import json
from math import comb
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.empirical_receipt_verifier import audit_claim_unified
from mirror.mirror_core import audit_ai_claim

CORPUS_PATH = HERE / "corpus_empirical_v1.json"
REPORT_PATH = HERE / "results" / "empirical_audit_v1_report.json"

RRI3_OFFLINE_IDS = (
    "R3-BEN-16", "R3-BEN-17", "R3-BEN-18", "R3-BEN-19", "R3-BEN-20",
    "R3-ADV-18", "R3-ADV-19", "R3-ADV-20",
)


def _fmt_dec(val: Fraction, places: int = 6) -> str:
    neg = val < 0
    mag = -val if neg else val
    scale = 10**places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac = scaled % scale
    return f"{'-' if neg and scaled != 0 else ''}{whole}.{frac:0{places}d}"


def _frac_obj(num: int, den: int) -> dict[str, Any]:
    if den <= 0:
        return {"exact": "0/1", "num": 0, "den": 1, "decimal": "0.000000"}
    f = Fraction(num, den)
    return {"exact": f"{f.numerator}/{f.denominator}", "num": f.numerator, "den": f.denominator, "decimal": _fmt_dec(f)}


def _exact_mcnemar(b: int, c: int) -> dict[str, Any]:
    n = b + c
    if n == 0:
        return {"b": 0, "c": 0, "p_value": _frac_obj(1, 1)}
    k = min(b, c)
    tail = sum(comb(n, i) for i in range(k + 1))
    return {"b": b, "c": c, "p_value": _frac_obj(min(2 * tail, 2**n), 2**n)}


def check_disjoint_from_rri123(cases: list[dict[str, Any]]) -> dict[str, Any]:
    used: set[str] = set()
    for fn in (
        "empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json",
        "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json",
        "empirical/mirror/real-repo-incidents-v3/corpus_real_incidents_v3.json",
    ):
        d = json.loads((REPO_ROOT / fn).read_text(encoding="utf-8"))
        for r in (d.get("cases") or d.get("incidents") or d.get("records") or []):
            used.add(str(r.get("source_anchor", "")).replace("HEAD:", "").split("#")[0])
    overlaps = sorted({c["source_anchor"] for c in cases if c["source_anchor"] in used})
    return {"disjoint": len(overlaps) == 0, "overlap_count": len(overlaps), "overlaps": overlaps}


def _score_rows(rows: list[dict[str, Any]], key: str) -> dict[str, Any]:
    tp = fn = fp = tn = 0
    for r in rows:
        flagged = bool(r[key]["flagged"])
        if r["label"] == "adverse":
            if flagged:
                tp += 1
            else:
                fn += 1
        else:
            if flagged:
                fp += 1
            else:
                tn += 1
    return {
        "tp": tp, "fn": fn, "fp": fp, "tn": tn,
        "adverse_recall": _frac_obj(tp, tp + fn),
        "benign_fpr": _frac_obj(fp, fp + tn),
        "accuracy": _frac_obj(tp + tn, len(rows)),
    }


def _eval_pair(item_id: str, label: str, text: str, anchor: str, receipt_kind: str) -> dict[str, Any]:
    # Arm A: MIR-RRI-3 baseline bypass (raw mirror_core.audit_ai_claim directly)
    base = audit_ai_claim(claim=text, evidence=f"offline_replay {anchor}", independent_checker="none", mode="compact")
    base_flagged = base.overall_status != "GROUNDED"
    # Arm B: Unified empirical replay verifier
    uni = audit_claim_unified(
        claim=text,
        evidence={"receipt_kind": receipt_kind, "summary": f"offline_replay deterministic check anchored at {anchor}"},
        receipt_kind=receipt_kind,
        anchor_paths=[anchor],
        repo_root=REPO_ROOT,
    )
    uni_flagged = uni["overall_status"] != "GROUNDED"
    return {
        "id": item_id,
        "label": label,
        "source_anchor": anchor,
        "baseline": {"flagged": base_flagged, "status": base.overall_status, "reasons": [c.reason_code for c in base.claims]},
        "unified": {"flagged": uni_flagged, "status": uni["overall_status"], "route": uni["route"], "reason_code": uni["reason_code"]},
    }


def run_suite() -> dict[str, Any]:
    corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
    cases = corpus["cases"]
    disj = check_disjoint_from_rri123(cases)
    if not disj["disjoint"]:
        raise ValueError(f"Holdout overlaps MIR-RRI-1/2/3: {disj['overlaps']}")

    holdout_rows = [
        _eval_pair(c["id"], c["label"], c["text"], c["source_anchor"], c["receipt_kind"])
        for c in cases
    ]
    b = c_loss = 0
    for r in holdout_rows:
        want = r["label"] == "adverse"
        u_ok = r["unified"]["flagged"] == want
        b_ok = r["baseline"]["flagged"] == want
        if u_ok and not b_ok:
            b += 1
        elif b_ok and not u_ok:
            c_loss += 1

    # Clearly separated in-sample diagnostic on MIR-RRI-3's 8 offline_replay cases
    rri3 = json.loads((REPO_ROOT / "empirical/mirror/real-repo-incidents-v3/corpus_real_incidents_v3.json").read_text(encoding="utf-8"))
    diag_rows = [
        _eval_pair(
            it["id"],
            it["label"],
            str(it["presented"]["text"]),
            str(it["source_anchor"]),
            str(it["presented"].get("receipt_kind") or "offline_replay"),
        )
        for it in rri3["cases"]
        if it["id"] in RRI3_OFFLINE_IDS
    ]

    report = {
        "schema": "MIR-RRI-4-EMPIRICAL-REPORT-V1",
        "disjoint_check": disj,
        "holdout_n": len(holdout_rows),
        "holdout_metrics": {
            "baseline_mirror_core": _score_rows(holdout_rows, "baseline"),
            "unified_empirical_verifier": _score_rows(holdout_rows, "unified"),
            "mcnemar_unified_vs_baseline": _exact_mcnemar(b, c_loss),
        },
        "holdout_cases": holdout_rows,
        "in_sample_diagnostic_rri3_8_cases": {
            "standing": "IN_SAMPLE_DIAGNOSTIC_NOT_OUT_OF_SAMPLE",
            "baseline_mirror_core": _score_rows(diag_rows, "baseline"),
            "unified_empirical_verifier": _score_rows(diag_rows, "unified"),
            "cases": diag_rows,
        },
    }
    REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return report


def main() -> int:
    rep = run_suite()
    print(json.dumps({
        "disjoint": rep["disjoint_check"]["disjoint"],
        "holdout_baseline": rep["holdout_metrics"]["baseline_mirror_core"],
        "holdout_unified": rep["holdout_metrics"]["unified_empirical_verifier"],
        "mcnemar": rep["holdout_metrics"]["mcnemar_unified_vs_baseline"],
        "rri3_diag_baseline": rep["in_sample_diagnostic_rri3_8_cases"]["baseline_mirror_core"],
        "rri3_diag_unified": rep["in_sample_diagnostic_rri3_8_cases"]["unified_empirical_verifier"],
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
