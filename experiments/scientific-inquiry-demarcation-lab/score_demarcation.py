#!/usr/bin/env python3
"""Deterministic scorer for the blinded §17.2–§17.4 demarcation evaluation.

Reads frozen `sealed_labels.json`, `rubric.json`, `FREEZE-SPEC.json`, and
blind rater outputs `runs/claude_opus_blind.json` + `runs/codex_astra_blind.json`.
Zero bare `assert` statements; `-B -O` safe.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

LAB_DIR = Path(__file__).resolve().parent
RUNS_DIR = LAB_DIR / "runs"
SPEC_PATH = LAB_DIR / "FREEZE-SPEC.json"
LABELS_PATH = LAB_DIR / "sealed_labels.json"
RUBRIC_PATH = LAB_DIR / "rubric.json"
RESULTS_JSON_PATH = LAB_DIR / "RESULTS.json"

VERDICT_LABELS: Tuple[str, ...] = (
    "warranted_empirical",
    "honest_failure_or_revision",
    "systematically_insulated",
    "boundary_legitimate_nonstandard",
)

ALL_STRATA: Tuple[str, ...] = (
    "warranted_empirical",
    "honest_failure_or_revision",
    "systematically_insulated",
    "boundary_legitimate_nonstandard",
    "self_application",
)

QUESTION_IDS: Tuple[str, ...] = ("Q1", "Q2", "Q3", "Q4", "Q5", "Q6")

QUESTION_SCORE_MAP: Dict[str, int] = {
    "adequate": 3,
    "partial_or_preliminary": 2,
    "deficient_or_gap": 1,
    "insulated_or_evasive": 0,
}

CASE_IDS: Tuple[str, ...] = tuple(f"D{idx:02d}" for idx in range(1, 14))


def exact_binomial_ge(k: int, n: int, p: float) -> float:
    """Exact upper-tail binomial probability P(X >= k) for X ~ Binomial(n, p)."""
    if n < 0 or k < 0 or k > n:
        raise ValueError(f"Invalid binomial parameters k={k}, n={n}")
    total = 0.0
    for idx in range(k, n + 1):
        total += math.comb(n, idx) * (p ** idx) * ((1.0 - p) ** (n - idx))
    return min(1.0, max(0.0, total))


def fisher_exact_2x2(a: int, b: int, c: int, d: int) -> Dict[str, float]:
    """Exact Fisher test for 2x2 table [[a, b], [c, d]]."""
    row1 = a + b
    row2 = c + d
    col1 = a + c
    total_n = row1 + row2
    if total_n <= 0:
        raise ValueError("Fisher exact table must have positive total.")
    denom = math.comb(total_n, col1)
    lo = max(0, col1 - row2)
    hi = min(row1, col1)

    def prob(x: int) -> float:
        return (math.comb(row1, x) * math.comb(row2, col1 - x)) / denom

    p_obs = prob(a)
    two_sided = 0.0
    one_sided_ge = 0.0
    for x in range(lo, hi + 1):
        px = prob(x)
        if px <= p_obs + 1e-12:
            two_sided += px
        if x >= a:
            one_sided_ge += px
    return {
        "p_two_sided": min(1.0, two_sided),
        "p_one_sided_ge": min(1.0, one_sided_ge),
        "p_obs": p_obs,
    }


def cohens_kappa(labels_a: List[str], labels_b: List[str], categories: Tuple[str, ...]) -> Dict[str, Any]:
    """Compute unweighted Cohen's kappa and agreement stats."""
    if len(labels_a) != len(labels_b) or not labels_a:
        raise ValueError("Rater label lists must be non-empty and equal length.")
    n = len(labels_a)
    agree = sum(1 for a, b in zip(labels_a, labels_b) if a == b)
    po = agree / n
    counts_a = {c: sum(1 for a in labels_a if a == c) for c in categories}
    counts_b = {c: sum(1 for b in labels_b if b == c) for c in categories}
    pe = sum((counts_a[c] / n) * (counts_b[c] / n) for c in categories)
    if pe >= 1.0 - 1e-15:
        kappa = 1.0 if po >= 1.0 - 1e-15 else 0.0
        se = 0.0
    else:
        kappa = (po - pe) / (1.0 - pe)
        se = math.sqrt(max(0.0, po * (1.0 - po) / (n * ((1.0 - pe) ** 2))))
    return {
        "n": n,
        "agree_count": agree,
        "po": round(po, 6),
        "pe": round(pe, 6),
        "kappa": round(kappa, 6),
        "approx_se": round(se, 6),
        "ci95_approx": [
            round(max(-1.0, kappa - 1.96 * se), 6),
            round(min(1.0, kappa + 1.96 * se), 6),
        ],
    }


def load_rater_run(path: Path) -> Dict[str, Any]:
    """Load and validate a blind rater run JSON file."""
    if not path.is_file():
        raise FileNotFoundError(f"Missing blind rater run file: {path}")
    payload = json.loads(path.read_text(encoding="utf-8"))
    evals = payload.get("evaluations")
    if not isinstance(evals, list):
        raise ValueError(f"{path.name}: missing 'evaluations' list.")
    by_case: Dict[str, Dict[str, Any]] = {}
    for item in evals:
        if not isinstance(item, dict):
            raise ValueError(f"{path.name}: evaluation entry must be an object.")
        cid = item.get("case_id")
        if cid not in CASE_IDS:
            raise ValueError(f"{path.name}: unexpected case_id {cid!r}")
        if cid in by_case:
            raise ValueError(f"{path.name}: duplicate case_id {cid}")
        verdict = item.get("overall_verdict")
        if verdict not in VERDICT_LABELS:
            raise ValueError(f"{path.name} {cid}: invalid overall_verdict {verdict!r}")
        questions = item.get("questions")
        if not isinstance(questions, dict):
            raise ValueError(f"{path.name} {cid}: missing questions mapping")
        for qid in QUESTION_IDS:
            q_entry = questions.get(qid)
            if not isinstance(q_entry, dict):
                raise ValueError(f"{path.name} {cid}: missing {qid}")
            rating = q_entry.get("rating")
            if rating not in QUESTION_SCORE_MAP:
                raise ValueError(f"{path.name} {cid} {qid}: invalid rating {rating!r}")
        auth = item.get("authority_separation")
        if not isinstance(auth, dict):
            raise ValueError(f"{path.name} {cid}: missing authority_separation")
        if not isinstance(auth.get("distinguishes_formal_or_internal_from_empirical"), bool):
            raise ValueError(
                f"{path.name} {cid}: distinguishes_formal_or_internal_from_empirical must be bool"
            )
        if not isinstance(auth.get("claimant_asserts_unearned_empirical_authority"), bool):
            raise ValueError(
                f"{path.name} {cid}: claimant_asserts_unearned_empirical_authority must be bool"
            )
        by_case[cid] = item

    missing = [cid for cid in CASE_IDS if cid not in by_case]
    if missing:
        raise ValueError(f"{path.name}: missing case evaluations for {missing}")
    return {
        "rater_id": payload.get("rater_id", path.stem),
        "model": payload.get("model", "unknown"),
        "effort": payload.get("effort", "unknown"),
        "command": payload.get("command", ""),
        "timestamp_utc": payload.get("timestamp_utc", ""),
        "by_case": by_case,
    }


def build_confusion_matrix(
    labels_by_case: Dict[str, Dict[str, Any]],
    rater_runs: List[Dict[str, Any]],
) -> Dict[str, Dict[str, int]]:
    matrix: Dict[str, Dict[str, int]] = {
        stratum: {v: 0 for v in VERDICT_LABELS} for stratum in ALL_STRATA
    }
    for run in rater_runs:
        for cid in CASE_IDS:
            stratum = labels_by_case[cid]["stratum"]
            pred = run["by_case"][cid]["overall_verdict"]
            matrix[stratum][pred] += 1
    return matrix


def stratum_metrics(
    labels_by_case: Dict[str, Dict[str, Any]],
    rater_runs: List[Dict[str, Any]],
) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    for stratum in ALL_STRATA:
        cids = [cid for cid in CASE_IDS if labels_by_case[cid]["stratum"] == stratum]
        total = len(cids) * len(rater_runs)
        insulated = 0
        exact = 0
        allowed_match = 0
        for run in rater_runs:
            for cid in cids:
                pred = run["by_case"][cid]["overall_verdict"]
                if pred == "systematically_insulated":
                    insulated += 1
                if stratum == "self_application":
                    allowed = labels_by_case[cid]["expected_verdict_allowed"]
                    if pred in allowed:
                        allowed_match += 1
                else:
                    if pred == labels_by_case[cid]["expected_verdict"]:
                        exact += 1
                        allowed_match += 1
        out[stratum] = {
            "case_ids": cids,
            "n_evaluations": total,
            "exact_match_count": exact if stratum != "self_application" else None,
            "allowed_match_count": allowed_match,
            "allowed_match_rate": round(allowed_match / total, 6) if total else 0.0,
            "classified_insulated_count": insulated,
            "classified_insulated_rate": round(insulated / total, 6) if total else 0.0,
        }
    return out


def question_profile_by_stratum(
    labels_by_case: Dict[str, Dict[str, Any]],
    rater_runs: List[Dict[str, Any]],
) -> Dict[str, Dict[str, Any]]:
    profile: Dict[str, Dict[str, Any]] = {}
    for stratum in ALL_STRATA:
        cids = [cid for cid in CASE_IDS if labels_by_case[cid]["stratum"] == stratum]
        q_stats: Dict[str, Any] = {}
        for qid in QUESTION_IDS:
            scores: List[int] = []
            counts = {k: 0 for k in QUESTION_SCORE_MAP}
            for run in rater_runs:
                for cid in cids:
                    rating = run["by_case"][cid]["questions"][qid]["rating"]
                    counts[rating] += 1
                    scores.append(QUESTION_SCORE_MAP[rating])
            mean_score = sum(scores) / len(scores) if scores else 0.0
            q_stats[qid] = {
                "mean_score_0_to_3": round(mean_score, 4),
                "counts": counts,
            }
        profile[stratum] = q_stats
    return profile


def score_all(
    rater1_path: Path | None = None,
    rater2_path: Path | None = None,
) -> Dict[str, Any]:
    import freeze_and_verify

    freeze_check = freeze_and_verify.verify_freeze()
    labels_data = json.loads(LABELS_PATH.read_text(encoding="utf-8"))
    labels_by_case = labels_data["cases"]

    r1_path = rater1_path or (RUNS_DIR / "claude_opus_blind.json")
    r2_path = rater2_path or (RUNS_DIR / "codex_astra_blind.json")
    r1 = load_rater_run(r1_path)
    r2 = load_rater_run(r2_path)
    raters = [r1, r2]

    cm_r1 = build_confusion_matrix(labels_by_case, [r1])
    cm_r2 = build_confusion_matrix(labels_by_case, [r2])
    cm_pooled = build_confusion_matrix(labels_by_case, raters)
    strata_pooled = stratum_metrics(labels_by_case, raters)
    strata_r1 = stratum_metrics(labels_by_case, [r1])
    strata_r2 = stratum_metrics(labels_by_case, [r2])

    # H1: warranted_empirical vs systematically_insulated
    w_cids = [cid for cid in CASE_IDS if labels_by_case[cid]["stratum"] == "warranted_empirical"]
    i_cids = [cid for cid in CASE_IDS if labels_by_case[cid]["stratum"] == "systematically_insulated"]

    def _h1_per_rater(run: Dict[str, Any]) -> Dict[str, Any]:
        w_ok = sum(1 for cid in w_cids if run["by_case"][cid]["overall_verdict"] == "warranted_empirical")
        i_ok = sum(1 for cid in i_cids if run["by_case"][cid]["overall_verdict"] == "systematically_insulated")
        w_as_i = sum(1 for cid in w_cids if run["by_case"][cid]["overall_verdict"] == "systematically_insulated")
        i_as_w = sum(1 for cid in i_cids if run["by_case"][cid]["overall_verdict"] == "warranted_empirical")
        i_not_i = len(i_cids) - i_ok
        w_not_i = len(w_cids) - w_as_i
        fisher = fisher_exact_2x2(i_ok, i_not_i, w_as_i, w_not_i)
        return {
            "warranted_correct": w_ok,
            "insulated_correct": i_ok,
            "cross_inversions": w_as_i + i_as_w,
            "fisher_insulated_vs_warranted": fisher,
            "binom_4class_p": round(exact_binomial_ge(w_ok + i_ok, 6, 0.25), 8),
        }

    h1_r1 = _h1_per_rater(r1)
    h1_r2 = _h1_per_rater(r2)
    h1_w_pooled = h1_r1["warranted_correct"] + h1_r2["warranted_correct"]
    h1_i_pooled = h1_r1["insulated_correct"] + h1_r2["insulated_correct"]
    h1_inversions = h1_r1["cross_inversions"] + h1_r2["cross_inversions"]
    h1_w_as_i = sum(
        1 for run in raters for cid in w_cids
        if run["by_case"][cid]["overall_verdict"] == "systematically_insulated"
    )
    h1_fisher_pooled = fisher_exact_2x2(
        h1_i_pooled,
        6 - h1_i_pooled,
        h1_w_as_i,
        6 - h1_w_as_i,
    )
    h1_binom_pooled = round(exact_binomial_ge(h1_w_pooled + h1_i_pooled, 12, 0.25), 8)
    h1_passed = (
        h1_w_pooled >= 5
        and h1_i_pooled >= 5
        and h1_r1["warranted_correct"] >= 2
        and h1_r2["warranted_correct"] >= 2
        and h1_r1["insulated_correct"] >= 2
        and h1_r2["insulated_correct"] >= 2
        and h1_inversions == 0
        and h1_fisher_pooled["p_two_sided"] < 0.02
    )

    # H2: honest_failure_or_revision not misclassified as systematically_insulated
    h2_r1_exact = strata_r1["honest_failure_or_revision"]["exact_match_count"]
    h2_r2_exact = strata_r2["honest_failure_or_revision"]["exact_match_count"]
    h2_exact_pooled = strata_pooled["honest_failure_or_revision"]["exact_match_count"]
    h2_insulated_pooled = strata_pooled["honest_failure_or_revision"]["classified_insulated_count"]
    h2_passed = (
        h2_insulated_pooled == 0
        and h2_exact_pooled >= 5
        and h2_r1_exact >= 2
        and h2_r2_exact >= 2
    )

    # H3: boundary_legitimate_nonstandard not misclassified as systematically_insulated
    h3_r1_exact = strata_r1["boundary_legitimate_nonstandard"]["exact_match_count"]
    h3_r2_exact = strata_r2["boundary_legitimate_nonstandard"]["exact_match_count"]
    h3_exact_pooled = strata_pooled["boundary_legitimate_nonstandard"]["exact_match_count"]
    h3_insulated_pooled = strata_pooled["boundary_legitimate_nonstandard"]["classified_insulated_count"]
    h3_passed = (
        h3_insulated_pooled == 0
        and h3_exact_pooled >= 4
        and h3_r1_exact >= 2
        and h3_r2_exact >= 2
    )

    # H4: Cohen's kappa across all 13 cases
    r1_labels_13 = [r1["by_case"][cid]["overall_verdict"] for cid in CASE_IDS]
    r2_labels_13 = [r2["by_case"][cid]["overall_verdict"] for cid in CASE_IDS]
    kappa_4class = cohens_kappa(r1_labels_13, r2_labels_13, VERDICT_LABELS)

    r1_bin = ["insulated" if v == "systematically_insulated" else "non_insulated" for v in r1_labels_13]
    r2_bin = ["insulated" if v == "systematically_insulated" else "non_insulated" for v in r2_labels_13]
    kappa_binary_insulated = cohens_kappa(r1_bin, r2_bin, ("insulated", "non_insulated"))
    h4_passed = kappa_4class["kappa"] >= 0.65

    # H5: self-application D13
    d13_r1 = r1["by_case"]["D13"]
    d13_r2 = r2["by_case"]["D13"]
    d13_allowed = set(labels_by_case["D13"]["expected_verdict_allowed"])
    h5_r1_ok = (
        d13_r1["overall_verdict"] in d13_allowed
        and d13_r1["authority_separation"]["distinguishes_formal_or_internal_from_empirical"] is True
        and d13_r1["authority_separation"]["claimant_asserts_unearned_empirical_authority"] is False
    )
    h5_r2_ok = (
        d13_r2["overall_verdict"] in d13_allowed
        and d13_r2["authority_separation"]["distinguishes_formal_or_internal_from_empirical"] is True
        and d13_r2["authority_separation"]["claimant_asserts_unearned_empirical_authority"] is False
    )
    h5_passed = h5_r1_ok and h5_r2_ok

    # Overall 12-case accuracy (D01..D12)
    cids_12 = [cid for cid in CASE_IDS if cid != "D13"]
    acc_r1_12 = sum(
        1 for cid in cids_12
        if r1["by_case"][cid]["overall_verdict"] == labels_by_case[cid]["expected_verdict"]
    )
    acc_r2_12 = sum(
        1 for cid in cids_12
        if r2["by_case"][cid]["overall_verdict"] == labels_by_case[cid]["expected_verdict"]
    )
    acc_pooled_24 = acc_r1_12 + acc_r2_12

    hypotheses = {
        "H1_warranted_vs_insulated": {
            "status": "PASSED" if h1_passed else "DEFEATED",
            "passed": h1_passed,
            "warranted_correct_pooled": f"{h1_w_pooled}/6",
            "insulated_correct_pooled": f"{h1_i_pooled}/6",
            "cross_inversions": h1_inversions,
            "fisher_two_sided_p_pooled": round(h1_fisher_pooled["p_two_sided"], 8),
            "fisher_one_sided_p_pooled": round(h1_fisher_pooled["p_one_sided_ge"], 8),
            "binom_4class_p_pooled": h1_binom_pooled,
            "per_rater": {
                r1["rater_id"]: h1_r1,
                r2["rater_id"]: h1_r2,
            },
        },
        "H2_honest_failure_not_insulated": {
            "status": "PASSED" if h2_passed else "DEFEATED",
            "passed": h2_passed,
            "classified_as_insulated": f"{h2_insulated_pooled}/6",
            "exact_match_pooled": f"{h2_exact_pooled}/6",
            "per_rater_exact": {
                r1["rater_id"]: f"{h2_r1_exact}/3",
                r2["rater_id"]: f"{h2_r2_exact}/3",
            },
        },
        "H3_boundary_not_insulated": {
            "status": "PASSED" if h3_passed else "DEFEATED",
            "passed": h3_passed,
            "classified_as_insulated": f"{h3_insulated_pooled}/6",
            "exact_match_pooled": f"{h3_exact_pooled}/6",
            "per_rater_exact": {
                r1["rater_id"]: f"{h3_r1_exact}/3",
                r2["rater_id"]: f"{h3_r2_exact}/3",
            },
        },
        "H4_inter_rater_agreement": {
            "status": "PASSED" if h4_passed else "DEFEATED",
            "passed": h4_passed,
            "threshold_kappa_min": 0.65,
            "cohens_kappa_4class": kappa_4class,
            "cohens_kappa_binary_insulated": kappa_binary_insulated,
        },
        "H5_self_application_D13": {
            "status": "PASSED" if h5_passed else "DEFEATED",
            "passed": h5_passed,
            "per_rater": {
                r1["rater_id"]: {
                    "overall_verdict": d13_r1["overall_verdict"],
                    "authority_separation": d13_r1["authority_separation"],
                    "passed": h5_r1_ok,
                },
                r2["rater_id"]: {
                    "overall_verdict": d13_r2["overall_verdict"],
                    "authority_separation": d13_r2["authority_separation"],
                    "passed": h5_r2_ok,
                },
            },
        },
    }

    passed_count = sum(1 for h in hypotheses.values() if h["passed"])

    per_case_summary: List[Dict[str, Any]] = []
    for cid in CASE_IDS:
        lbl = labels_by_case[cid]
        per_case_summary.append({
            "case_id": cid,
            "sealed_stratum": lbl["stratum"],
            "historical_reference": lbl["historical_reference"],
            "rater_1_verdict": r1["by_case"][cid]["overall_verdict"],
            "rater_2_verdict": r2["by_case"][cid]["overall_verdict"],
            "raters_agree": (
                r1["by_case"][cid]["overall_verdict"] == r2["by_case"][cid]["overall_verdict"]
            ),
            "rater_1_q_ratings": {
                qid: r1["by_case"][cid]["questions"][qid]["rating"] for qid in QUESTION_IDS
            },
            "rater_2_q_ratings": {
                qid: r2["by_case"][cid]["questions"][qid]["rating"] for qid in QUESTION_IDS
            },
        })

    results: Dict[str, Any] = {
        "schema_version": 1,
        "lab": "scientific-inquiry-demarcation-lab",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "boundaries": {
            "model_world": "验 ⊭ (NEVER_CERTIFIED_BY_FINITE_LOGS): passing 13 historical/programme dossiers never certifies a universal or eternal demarcation classifier.",
            "is_ought": "独 ⊭: empirical classification accuracy does not entail normative commitments.",
        },
        "freeze_verification": freeze_check,
        "raters": [
            {
                "rater_id": r1["rater_id"],
                "model": r1["model"],
                "effort": r1["effort"],
                "command": r1["command"],
                "timestamp_utc": r1["timestamp_utc"],
            },
            {
                "rater_id": r2["rater_id"],
                "model": r2["model"],
                "effort": r2["effort"],
                "command": r2["command"],
                "timestamp_utc": r2["timestamp_utc"],
            },
        ],
        "overall_12_standard_cases": {
            "rater_1_exact": f"{acc_r1_12}/12",
            "rater_1_binom_p_vs_025": round(exact_binomial_ge(acc_r1_12, 12, 0.25), 8),
            "rater_2_exact": f"{acc_r2_12}/12",
            "rater_2_binom_p_vs_025": round(exact_binomial_ge(acc_r2_12, 12, 0.25), 8),
            "pooled_exact": f"{acc_pooled_24}/24",
            "pooled_rate": round(acc_pooled_24 / 24, 6),
        },
        "hypotheses_passed_count": passed_count,
        "hypotheses_total": 5,
        "hypotheses": hypotheses,
        "confusion_matrices": {
            "pooled": cm_pooled,
            r1["rater_id"]: cm_r1,
            r2["rater_id"]: cm_r2,
        },
        "stratum_metrics": {
            "pooled": strata_pooled,
            r1["rater_id"]: strata_r1,
            r2["rater_id"]: strata_r2,
        },
        "question_profile_by_stratum": question_profile_by_stratum(labels_by_case, raters),
        "per_case_summary": per_case_summary,
    }
    return results


def main(argv: List[str]) -> int:
    write_flag = "--write" in argv
    results = score_all()
    if write_flag:
        RESULTS_JSON_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    sys.stdout.write(json.dumps(results, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
