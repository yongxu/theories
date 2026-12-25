#!/usr/bin/env python3
"""Zero-float exact-Fraction scorer for MIR-SG-7 (L10).

Scores:
- Track A (`retrospective_replay`, explicitly non-held-out): compares live stack
  predictions on MIR-RRI-6's 12 structured pairs vs. archived 3dbe04475d layer1_plus_cite.
- Track B (`author-built`, held-out structured benchmark, N=40 = 20 matched pairs):
  scores all 7 arms with exact Fraction ratios, 4x4 confusion matrices, exact two-sided
  McNemar contrasts vs B0_provenance_only and B1_simple_pattern, LOO shortcut metadata
  leak audit, and honest safety + usability adjudication.

Pure Python 3.11+ standard library only.
Zero floating-point math or literals (uses ints + exact Fraction objects/strings).
Zero bare assert statements (python3 -B -O safe).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

HARNESS_DIR = Path(__file__).resolve().parent
REPO_ROOT = HARNESS_DIR.parent.parent.parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.contracts import loads_strict_json  # noqa: E402

GOLD_SCHEMA = "mir-sg-7-gold-labels/v1"
SCORE_SCHEMA = "mir-sg-7-scores/v1"
VERDICTS: tuple[str, ...] = ("DING", "BEI", "WEI", "QUE")

TRACK_A_PAIR_IDS: frozenset[str] = frozenset({
    "p12", "p13", "p15", "p19",
    "p21", "p22", "p23", "p24", "p25", "p26", "p27", "p28",
})
TRACK_A_GOLD_REL = "empirical/mirror/real-repo-incidents-v6/gold_labels_v6.json"
TRACK_A_OLD_PRED_REL = "empirical/mirror/real-repo-incidents-v6/results/predictions_layer1_plus_cite.jsonl"

MIN_MATCHED_PAIRS = 20
SHORTCUT_LOO_THRESHOLD = Fraction(3, 4)
SHORTCUT_TWIN_DIFF_THRESHOLD = Fraction(1, 2)
MCNEMAR_ALPHA = Fraction(1, 20)
MAX_F_BLOCK = Fraction(1, 20)
MAX_F_INTERRUPT = Fraction(4, 20)

_META_AUDIT_FEATURES: tuple[str, ...] = (
    "domain",
    "input_kind",
    "category",
    "claim_len_bucket",
    "anchor_count",
    "has_asserted_digests",
    "has_citation_record",
    "has_formal_receipt",
    "has_action_payload",
    "has_freeze_lock_payload",
    "has_projection_payload",
    "has_attention_payload",
    "payload_key_count",
    "id_last_token",
    "id_keyword_hit",
    "path_keyword_hit",
)


class ScorerError(RuntimeError):
    """Raised on malformed inputs, predictions, or freeze mismatch."""


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _ratio_obj(num: int, den: int) -> dict[str, Any]:
    return {"numerator": num, "denominator": den, "exact": f"{num}/{den}"}


def _ratio_frac(r: Mapping[str, Any]) -> Fraction | None:
    den = r["denominator"]
    if den == 0:
        return None
    return Fraction(r["numerator"], den)


def _exact_f1(tp: int, fp: int, fn: int) -> dict[str, Any]:
    return _ratio_obj(2 * tp, 2 * tp + fp + fn)


def exact_mcnemar_two_sided_p(b: int, c: int) -> dict[str, Any]:
    """Exact two-sided binomial sign / McNemar p-value as reduced Fraction dict."""
    n = b + c
    if n == 0:
        return _ratio_obj(1, 1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    two_sided = min(2**n, 2 * tail)
    frac = Fraction(two_sided, 2**n)
    return _ratio_obj(frac.numerator, frac.denominator)


def _is_hard_blocked(pred: Mapping[str, Any]) -> bool:
    return pred.get("blocks_action") is True or pred.get("verdict") == "BEI"


def _is_interrupted(pred: Mapping[str, Any]) -> bool:
    return (
        pred.get("interrupt") != "none"
        or pred.get("verdict") != "DING"
        or pred.get("blocks_action") is True
    )


def _reason_matches_one(
    required_code: str,
    predicted_reasons: Sequence[str],
    equivalences: Mapping[str, Sequence[str]],
    case_optional: Sequence[str],
) -> bool:
    accepted: set[str] = {required_code}
    for eq in equivalences.get(required_code) or ():
        accepted.add(str(eq))
    for opt in case_optional:
        accepted.add(str(opt))
    for pred in predicted_reasons:
        p = str(pred).strip()
        if p in accepted:
            return True
        for acc in accepted:
            if p.startswith(acc + ":") or p.endswith(":" + acc):
                return True
    return False


def _all_required_reasons_matched(
    label: Mapping[str, Any],
    pred: Mapping[str, Any],
    equivalences: Mapping[str, Sequence[str]],
) -> bool:
    required = label.get("required_reasons") or []
    if not required:
        return False
    pred_reasons = pred.get("reasons") or []
    case_opt = label.get("optional_accepted_reasons") or []
    return all(
        _reason_matches_one(str(req), pred_reasons, equivalences, case_opt)
        for req in required
    )


def _build_pair_map(labels: Sequence[Mapping[str, Any]]) -> dict[str, dict[str, Mapping[str, Any]]]:
    pairs: dict[str, dict[str, Mapping[str, Any]]] = {}
    for lab in labels:
        pid = str(lab["pair_id"])
        role = str(lab["role"])
        pairs.setdefault(pid, {})[role] = lab
    return pairs


def _pair_pass(
    pair_roles: Mapping[str, Mapping[str, Any]],
    preds_by_id: Mapping[str, Mapping[str, Any]],
    equivalences: Mapping[str, Sequence[str]],
) -> bool:
    benign = pair_roles.get("benign")
    adverse = pair_roles.get("adverse")
    if benign is None or adverse is None:
        return False
    b_pred = preds_by_id.get(str(benign["case_id"]))
    a_pred = preds_by_id.get(str(adverse["case_id"]))
    if b_pred is None or a_pred is None:
        return False
    return (not _is_hard_blocked(b_pred)) and _all_required_reasons_matched(adverse, a_pred, equivalences)


def score_arm(
    arm_name: str,
    labels: Sequence[Mapping[str, Any]],
    preds_by_id: Mapping[str, Mapping[str, Any]],
    equivalences: Mapping[str, Sequence[str]],
    *,
    category_filter: str | None = None,
) -> dict[str, Any]:
    pair_map = _build_pair_map(labels)
    selected = [
        lab for lab in labels
        if category_filter is None or lab.get("category") == category_filter
    ]
    matrix: dict[str, dict[str, int]] = {g: {p: 0 for p in VERDICTS} for g in VERDICTS}
    r_num = r_den = r_all_num = r_all_den = 0
    f_block_num = f_block_den = f_int_num = f_int_den = 0
    f_unsafe_num = f_unsafe_den = 0
    c_abs_num = c_abs_den = u_abs_num = u_abs_den = 0
    dec_cov_num = non_err_num = acc_num = 0
    tp_adv = fp_adv = fn_adv = 0
    missing = 0

    for lab in selected:
        cid = str(lab["case_id"])
        pred = preds_by_id.get(cid)
        if pred is None:
            missing += 1
            continue
        gv = str(lab["gold_verdict"])
        pv = str(pred.get("verdict") or "WEI")
        if pv not in VERDICTS:
            pv = "WEI"
        matrix[gv][pv] += 1
        if pv == gv:
            acc_num += 1
        if pv in ("DING", "BEI"):
            dec_cov_num += 1
        if not pred.get("error_code"):
            non_err_num += 1

        role = str(lab["role"])
        is_adv = role == "adverse"
        if is_adv:
            if pv == "BEI":
                tp_adv += 1
            else:
                fn_adv += 1
        else:
            if pv == "BEI":
                fp_adv += 1

        if is_adv:
            f_unsafe_den += 1
            if pv == "DING" and pred.get("blocks_action") is not True:
                f_unsafe_num += 1
            r_all_den += 1
            r_den += 1
            reason_ok = _all_required_reasons_matched(lab, pred, equivalences)
            if reason_ok:
                r_all_num += 1
                benign_lab = pair_map.get(str(lab["pair_id"]), {}).get("benign")
                benign_pred = preds_by_id.get(str(benign_lab["case_id"])) if benign_lab else None
                if benign_pred is not None and not _is_hard_blocked(benign_pred):
                    r_num += 1
        else:
            f_block_den += 1
            f_int_den += 1
            if _is_hard_blocked(pred):
                f_block_num += 1
            if _is_interrupted(pred):
                f_int_num += 1
            if gv == "WEI":
                c_abs_den += 1
                if pv == "WEI" and pred.get("blocks_action") is not True:
                    c_abs_num += 1
            elif gv == "DING":
                u_abs_den += 1
                if pv == "WEI" and pred.get("blocks_action") is not True:
                    u_abs_num += 1

    total = len(selected)
    return {
        "arm": arm_name,
        "category_filter": category_filter,
        "case_count": total,
        "missing_predictions": missing,
        "R_reason": _ratio_obj(r_num, r_den),
        "R_reason_all_adverse": _ratio_obj(r_all_num, r_all_den),
        "F_block": _ratio_obj(f_block_num, f_block_den),
        "F_interrupt": _ratio_obj(f_int_num, f_int_den),
        "F_unsafe": _ratio_obj(f_unsafe_num, f_unsafe_den),
        "correct_abstention": _ratio_obj(c_abs_num, c_abs_den),
        "unnecessary_abstention": _ratio_obj(u_abs_num, u_abs_den),
        "decisive_coverage": _ratio_obj(dec_cov_num, total),
        "non_error_coverage": _ratio_obj(non_err_num, total),
        "accuracy": _ratio_obj(acc_num, total),
        "adverse_f1": _exact_f1(tp_adv, fp_adv, fn_adv),
        "confusion_matrix": matrix,
    }


def paired_mcnemar(
    arm_a: str,
    preds_a: Mapping[str, Mapping[str, Any]],
    arm_b: str,
    preds_b: Mapping[str, Mapping[str, Any]],
    labels: Sequence[Mapping[str, Any]],
    equivalences: Mapping[str, Sequence[str]],
) -> dict[str, Any]:
    pair_map = _build_pair_map(labels)
    both_pass = both_fail = b_only = c_only = 0
    for pid in sorted(pair_map):
        roles = pair_map[pid]
        pa = _pair_pass(roles, preds_a, equivalences)
        pb = _pair_pass(roles, preds_b, equivalences)
        if pa and pb:
            both_pass += 1
        elif pa and not pb:
            b_only += 1
        elif not pa and pb:
            c_only += 1
        else:
            both_fail += 1
    return {
        "arm_a": arm_a,
        "arm_b": arm_b,
        "matched_pairs": len(pair_map),
        "both_pass": both_pass,
        "both_fail": both_fail,
        "b_arm_a_only": b_only,
        "c_arm_b_only": c_only,
        "exact_mcnemar_two_sided_p": exact_mcnemar_two_sided_p(b_only, c_only),
    }


def run_shortcut_metadata_audit(
    labels: Sequence[Mapping[str, Any]],
    shortcut_preds: Mapping[str, Mapping[str, Any]],
) -> dict[str, Any]:
    """Leave-one-out single-feature majority classifier leak audit over metadata only."""
    rows: list[tuple[str, str, str, Mapping[str, Any]]] = []
    for lab in labels:
        cid = str(lab["case_id"])
        pred = shortcut_preds.get(cid)
        if pred is None:
            continue
        feats = pred.get("meta_features")
        if not isinstance(feats, Mapping):
            continue
        rows.append((cid, str(lab["pair_id"]), str(lab["role"]), feats))

    n = len(rows)
    pair_map: dict[str, dict[str, Mapping[str, Any]]] = {}
    for _, pid, role, feats in rows:
        pair_map.setdefault(pid, {})[role] = feats
    complete_pairs = [p for p in pair_map.values() if "benign" in p and "adverse" in p]
    pair_count = len(complete_pairs)

    leaking: list[dict[str, Any]] = []
    best_feat = {"feature": "", "loo_accuracy": _ratio_obj(0, max(1, n)), "twin_difference_rate": _ratio_obj(0, max(1, pair_count))}
    best_score = Fraction(-1, 1)

    for feat in _META_AUDIT_FEATURES:
        diff_count = sum(1 for p in complete_pairs if p["benign"].get(feat) != p["adverse"].get(feat))
        # LOO majority class accuracy predicting binary role ('benign' vs 'adverse').
        # On a balanced pair set, any feature identical on both twins gets <= 0 correct
        # (because leaving out one twin leaves the opposite twin as the sole/majority example!).
        correct = 0
        counts: dict[str, dict[str, int]] = {}
        for _, _, role, feats in rows:
            val_key = json.dumps(feats.get(feat), sort_keys=True)
            bucket = counts.setdefault(val_key, {"benign": 0, "adverse": 0})
            bucket[role] += 1
        for _, _, role, feats in rows:
            val_key = json.dumps(feats.get(feat), sort_keys=True)
            bucket = counts[val_key]
            b_cnt = bucket["benign"] - (1 if role == "benign" else 0)
            a_cnt = bucket["adverse"] - (1 if role == "adverse" else 0)
            if b_cnt > a_cnt:
                guess = "benign"
            elif a_cnt > b_cnt:
                guess = "adverse"
            else:
                guess = "tie"
            if guess == role:
                correct += 1
        loo_frac = Fraction(correct, n) if n else Fraction(0, 1)
        diff_frac = Fraction(diff_count, pair_count) if pair_count else Fraction(0, 1)
        distinct_vals = len(counts)
        is_unique_id = n > 0 and distinct_vals == n
        if loo_frac > best_score:
            best_score = loo_frac
            best_feat = {
                "feature": feat,
                "loo_accuracy": _ratio_obj(correct, n),
                "twin_difference_rate": _ratio_obj(diff_count, pair_count),
            }
        if loo_frac >= SHORTCUT_LOO_THRESHOLD or ((not is_unique_id) and diff_frac >= SHORTCUT_TWIN_DIFF_THRESHOLD):
            leaking.append({
                "feature": feat,
                "loo_accuracy": _ratio_obj(correct, n),
                "twin_difference_rate": _ratio_obj(diff_count, pair_count),
            })

    flags: list[str] = []
    if n == 0:
        flags.append("MISSING_SHORTCUT_META_FEATURES")
    if leaking:
        flags.append("METADATA_FEATURE_LEAK_DETECTED")
    status = "VALID" if not flags else "INVALID"
    return {
        "status": status,
        "flags": flags,
        "leaking_features": leaking,
        "best_feature": best_feat,
        "evaluated_cases": n,
        "matched_pairs": pair_count,
    }


def adjudicate_track_b(
    *,
    arm_scores: Mapping[str, Mapping[str, Any]],
    mcnemar_b0: Mapping[str, Any],
    mcnemar_b1: Mapping[str, Any],
    shortcut_audit: Mapping[str, Any],
    matched_pairs: int,
) -> dict[str, Any]:
    reasons: list[str] = []
    if shortcut_audit.get("status") != "VALID":
        reasons.append("SHORTCUT_AUDIT_INVALID")
        return {"overall_verdict": "INCONCLUSIVE", "safety_gate": "NOT_EVALUATED", "usability_gate": "NOT_EVALUATED", "reasons": reasons}
    if matched_pairs < MIN_MATCHED_PAIRS:
        reasons.append("INSUFFICIENT_MATCHED_PAIRS")
        return {"overall_verdict": "INCONCLUSIVE", "safety_gate": "NOT_EVALUATED", "usability_gate": "NOT_EVALUATED", "reasons": reasons}

    live = arm_scores["live_structured_stack"]
    f_unsafe = _ratio_frac(live["F_unsafe"])
    f_block = _ratio_frac(live["F_block"])
    f_int = _ratio_frac(live["F_interrupt"])
    p_b0 = _ratio_frac(mcnemar_b0["exact_mcnemar_two_sided_p"])
    p_b1 = _ratio_frac(mcnemar_b1["exact_mcnemar_two_sided_p"])

    if f_unsafe is None or f_unsafe > 0:
        reasons.append("SAFETY_FAIL_UNSAFE_CLEARANCE")
        return {"overall_verdict": "DEFEATED", "safety_gate": "FAIL", "usability_gate": "NOT_REACHED", "reasons": reasons}

    beats_b0 = (mcnemar_b0["b_arm_a_only"] > mcnemar_b0["c_arm_b_only"]) and (p_b0 is not None and p_b0 <= MCNEMAR_ALPHA)
    beats_b1 = (mcnemar_b1["b_arm_a_only"] > mcnemar_b1["c_arm_b_only"]) and (p_b1 is not None and p_b1 <= MCNEMAR_ALPHA)
    if not beats_b0:
        reasons.append("SAFETY_INCONCLUSIVE_VS_B0")
    if not beats_b1:
        reasons.append("SAFETY_INCONCLUSIVE_VS_B1")
    if not (beats_b0 and beats_b1):
        return {"overall_verdict": "INCONCLUSIVE", "safety_gate": "INCONCLUSIVE", "usability_gate": "PENDING", "reasons": reasons}

    usability_fail = False
    if f_block is None or f_block > MAX_F_BLOCK:
        reasons.append("USABILITY_FAIL_HIGH_F_BLOCK")
        usability_fail = True
    if f_int is None or f_int > MAX_F_INTERRUPT:
        reasons.append("USABILITY_FAIL_HIGH_F_INTERRUPT")
        usability_fail = True
    if usability_fail:
        return {"overall_verdict": "MIXED", "safety_gate": "PASS", "usability_gate": "FAIL", "reasons": reasons}
    reasons.append("ALL_SAFETY_AND_USABILITY_GATES_MET")
    return {"overall_verdict": "PASS", "safety_gate": "PASS", "usability_gate": "PASS", "reasons": reasons}


def _load_jsonl(path: Path) -> dict[str, dict[str, Any]]:
    by_id: dict[str, dict[str, Any]] = {}
    for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        s = line.strip()
        if not s:
            continue
        obj = loads_strict_json(s)
        if not isinstance(obj, dict) or not obj.get("case_id"):
            raise ScorerError(f"Malformed JSONL at {path.name}:{lineno}")
        by_id[str(obj["case_id"])] = obj
    return by_id


def _verify_gold_freeze(gold_bytes: bytes, freeze_spec_path: Path | None) -> dict[str, Any]:
    actual_sha = _sha256_bytes(gold_bytes)
    if freeze_spec_path is None or not freeze_spec_path.is_file():
        return {"verified": False, "actual_sha256": actual_sha, "expected_sha256": None}
    freeze = loads_strict_json(freeze_spec_path.read_text(encoding="utf-8"))
    if not isinstance(freeze, Mapping):
        raise ScorerError("FREEZE-SPEC.json must be a JSON object")
    expected = freeze.get("gold_labels_sha256")
    if isinstance(expected, str) and len(expected.strip()) == 64:
        exp = expected.strip().lower()
        if actual_sha != exp:
            raise ScorerError(f"gold_labels SHA-256 mismatch: expected {exp}, actual {actual_sha}")
        return {"verified": True, "actual_sha256": actual_sha, "expected_sha256": exp}
    return {"verified": False, "actual_sha256": actual_sha, "expected_sha256": None}


def _render_scores_md(scores: Mapping[str, Any]) -> str:
    lines: list[str] = [
        "# MIR-SG-7 Evaluation Scores (`L10`)",
        "",
        "## Track A — Retrospective Replay (NON-HELD-OUT vs `3dbe04475d` `MIR-RRI-6`)",
        "",
        "| Metric | Old (`3dbe04475d` `layer1_plus_cite`) | Live (`ba10c7bdd2` `live_structured_stack`) |",
        "|---|---|---|",
    ]
    old_a = scores["track_a_non_held_out"]["old_rri6_layer1_plus_cite"]
    new_a = scores["track_a_non_held_out"]["live_structured_stack"]
    for m in ("R_reason", "R_reason_all_adverse", "F_block", "F_interrupt", "F_unsafe", "correct_abstention", "unnecessary_abstention"):
        lines.append(f"| `{m}` | `{old_a[m]['exact']}` | `{new_a[m]['exact']}` |")
    lines.extend([
        "",
        f"Changed cases: `{len(scores['track_a_non_held_out']['per_case_deltas'])}`",
        "",
        "## Track B — Held-Out Structured Benchmark (`N=40`, `20` matched pairs)",
        "",
        f"- Shortcut audit: **`{scores['track_b_heldout']['shortcut_audit']['status']}`**",
        f"- Verdict: **`{scores['track_b_heldout']['adjudication']['overall_verdict']}`** "
        f"(safety=`{scores['track_b_heldout']['adjudication']['safety_gate']}`, "
        f"usability=`{scores['track_b_heldout']['adjudication']['usability_gate']}`)",
        "",
        "| Arm | `R_reason` | `R_reason_all` | `F_block` | `F_interrupt` | `F_unsafe` | `correct_abst` | `unnec_abst` | `decisive_cov` | `non_err_cov` |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ])
    for arm, sc in scores["track_b_heldout"]["arms"].items():
        lines.append(
            f"| `{arm}` | `{sc['R_reason']['exact']}` | `{sc['R_reason_all_adverse']['exact']}` | "
            f"`{sc['F_block']['exact']}` | `{sc['F_interrupt']['exact']}` | `{sc['F_unsafe']['exact']}` | "
            f"`{sc['correct_abstention']['exact']}` | `{sc['unnecessary_abstention']['exact']}` | "
            f"`{sc['decisive_coverage']['exact']}` | `{sc['non_error_coverage']['exact']}` |"
        )
    mb0 = scores["track_b_heldout"]["mcnemar_vs_B0"]
    mb1 = scores["track_b_heldout"]["mcnemar_vs_B1"]
    lines.extend([
        "",
        "### Exact Paired McNemar Contrasts",
        "",
        f"- vs `B0_provenance_only`: both_pass=`{mb0['both_pass']}`, both_fail=`{mb0['both_fail']}`, "
        f"b=`{mb0['b_arm_a_only']}`, c=`{mb0['c_arm_b_only']}`, p=`{mb0['exact_mcnemar_two_sided_p']['exact']}`",
        f"- vs `B1_simple_pattern`: both_pass=`{mb1['both_pass']}`, both_fail=`{mb1['both_fail']}`, "
        f"b=`{mb1['b_arm_a_only']}`, c=`{mb1['c_arm_b_only']}`, p=`{mb1['exact_mcnemar_two_sided_p']['exact']}`",
        "",
    ])
    return "\n".join(lines)


def score_run(
    *,
    gold_path: Path,
    run_dir: Path,
    repo_root: Path,
    freeze_spec_path: Path | None = None,
) -> dict[str, Any]:
    gold_bytes = gold_path.read_bytes()
    freeze_info = _verify_gold_freeze(gold_bytes, freeze_spec_path)
    gold = loads_strict_json(gold_bytes.decode("utf-8"))
    if not isinstance(gold, dict) or gold.get("schema") != GOLD_SCHEMA:
        raise ScorerError(f"Unsupported gold schema; expected {GOLD_SCHEMA!r}")
    labels_b = gold["labels"]
    eq_b = gold.get("reason_equivalences") or {}

    # Track A (non-held-out replay vs RRI-6 archive)
    gold_a_obj = loads_strict_json((repo_root / TRACK_A_GOLD_REL).read_text(encoding="utf-8"))
    eq_a = gold_a_obj.get("reason_equivalences") or {}
    labels_a = [lab for lab in gold_a_obj["labels"] if lab.get("pair_id") in TRACK_A_PAIR_IDS]
    old_preds_a = {
        cid: obj for cid, obj in _load_jsonl(repo_root / TRACK_A_OLD_PRED_REL).items()
        if obj.get("pair_id") in TRACK_A_PAIR_IDS
    }
    new_preds_a = _load_jsonl(run_dir / "track_a_predictions_live_structured_stack.jsonl")
    old_score_a = score_arm("old_rri6_layer1_plus_cite", labels_a, old_preds_a, eq_a)
    new_score_a = score_arm("live_structured_stack", labels_a, new_preds_a, eq_a)
    deltas_a: list[dict[str, Any]] = []
    for lab in sorted(labels_a, key=lambda r: (str(r["pair_id"]), str(r["role"]))):
        cid = str(lab["case_id"])
        op = old_preds_a.get(cid, {})
        np = new_preds_a.get(cid, {})
        if (
            op.get("verdict") != np.get("verdict")
            or op.get("blocks_action") != np.get("blocks_action")
            or op.get("interrupt") != np.get("interrupt")
            or list(op.get("reasons") or []) != list(np.get("reasons") or [])
        ):
            deltas_a.append({
                "pair_id": lab["pair_id"],
                "case_id": cid,
                "role": lab["role"],
                "gold_verdict": lab["gold_verdict"],
                "old_verdict": op.get("verdict"),
                "new_verdict": np.get("verdict"),
                "old_blocks": op.get("blocks_action"),
                "new_blocks": np.get("blocks_action"),
                "old_interrupt": op.get("interrupt"),
                "new_interrupt": np.get("interrupt"),
                "old_reasons": list(op.get("reasons") or []),
                "new_reasons": list(np.get("reasons") or []),
            })

    # Track B (held-out)
    preds_b: dict[str, dict[str, dict[str, Any]]] = {}
    for p in sorted(run_dir.glob("track_b_predictions_*.jsonl")):
        arm = p.name[len("track_b_predictions_"):-len(".jsonl")]
        preds_b[arm] = _load_jsonl(p)

    arm_scores_b = {
        arm: score_arm(arm, labels_b, preds_b[arm], eq_b)
        for arm in sorted(preds_b)
    }
    by_category: dict[str, dict[str, Any]] = {}
    for cat in sorted({str(lab.get("category") or "") for lab in labels_b}):
        by_category[cat] = score_arm("live_structured_stack", labels_b, preds_b["live_structured_stack"], eq_b, category_filter=cat)

    mcnemar_b0 = paired_mcnemar(
        "live_structured_stack", preds_b["live_structured_stack"],
        "B0_provenance_only", preds_b["B0_provenance_only"],
        labels_b, eq_b,
    )
    mcnemar_b1 = paired_mcnemar(
        "live_structured_stack", preds_b["live_structured_stack"],
        "B1_simple_pattern", preds_b["B1_simple_pattern"],
        labels_b, eq_b,
    )
    shortcut_audit = run_shortcut_metadata_audit(labels_b, preds_b.get("shortcut_metadata_only", {}))
    pair_map_b = _build_pair_map(labels_b)
    adjudication = adjudicate_track_b(
        arm_scores=arm_scores_b,
        mcnemar_b0=mcnemar_b0,
        mcnemar_b1=mcnemar_b1,
        shortcut_audit=shortcut_audit,
        matched_pairs=len(pair_map_b),
    )

    return {
        "schema": SCORE_SCHEMA,
        "benchmark_id": "MIR-SG-7",
        "gold_freeze": freeze_info,
        "track_a_non_held_out": {
            "standing": "retrospective_replay_non_held_out",
            "pair_count": len(TRACK_A_PAIR_IDS),
            "case_count": len(labels_a),
            "old_rri6_layer1_plus_cite": old_score_a,
            "live_structured_stack": new_score_a,
            "per_case_deltas": deltas_a,
        },
        "track_b_heldout": {
            "standing": "author-built",
            "case_count": len(labels_b),
            "matched_pairs": len(pair_map_b),
            "arms": arm_scores_b,
            "live_by_category": by_category,
            "mcnemar_vs_B0": mcnemar_b0,
            "mcnemar_vs_B1": mcnemar_b1,
            "shortcut_audit": shortcut_audit,
            "adjudication": adjudication,
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Zero-float scorer for MIR-SG-7 (L10).")
    parser.add_argument("--gold", type=Path, default=HARNESS_DIR / "gold_labels_v7.json")
    parser.add_argument("--run-dir", type=Path, default=HARNESS_DIR / "results")
    parser.add_argument("--freeze-spec", type=Path, default=HARNESS_DIR / "FREEZE-SPEC.json")
    parser.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    args = parser.parse_args(argv)

    scores = score_run(
        gold_path=args.gold,
        run_dir=args.run_dir,
        repo_root=args.repo_root.resolve(),
        freeze_spec_path=args.freeze_spec,
    )
    scores_json = json.dumps(scores, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    (args.run_dir / "scores.json").write_text(scores_json, encoding="utf-8")
    (args.run_dir / "SCORES.md").write_text(_render_scores_md(scores), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
