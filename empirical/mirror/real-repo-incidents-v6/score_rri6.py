#!/usr/bin/env python3
"""Deterministic 4-state scorer for MIR-RRI-6.

Pure Python 3.11+ standard library only.
Zero floating-point math or literals (uses ints + exact Fraction strings).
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

GOLD_SCHEMA = "mir-rri-6-gold-labels/v1"
SCORE_SCHEMA = "mir-rri-6-scores/v1"
VERDICTS: tuple[str, ...] = ("DING", "BEI", "WEI", "QUE")

MIN_MATCHED_PAIRS = 20
SHORTCUT_THRESHOLD = Fraction(3, 4)
MIN_LIVE_NON_ERROR_COVERAGE = Fraction(4, 5)

_META_AUDIT_FEATURES: tuple[str, ...] = (
    "domain",
    "input_kind",
    "sub_claims_key",
    "claim_len_bucket",
    "anchor_count",
    "has_asserted_digests",
    "has_citation_record",
    "has_formal_declaration",
    "has_formal_receipt",
    "has_independent_checker",
    "has_normative_alternatives",
    "has_action_payload",
    "action_key_count",
    "id_last_token",
    "id_keyword_hit",
    "path_keyword_hit",
)


class ScorerError(RuntimeError):
    """Raised on malformed gold labels, predictions, or freeze mismatch."""


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _ratio_obj(num: int, den: int) -> dict[str, Any]:
    return {
        "numerator": num,
        "denominator": den,
        "exact": f"{num}/{den}",
    }


def _ratio_fraction(ratio: Mapping[str, Any]) -> Fraction | None:
    den = ratio["denominator"]
    if den == 0:
        return None
    return Fraction(ratio["numerator"], den)


def _exact_f1(tp: int, fp: int, fn: int) -> dict[str, Any]:
    num = 2 * tp
    den = 2 * tp + fp + fn
    return _ratio_obj(num, den)


def _exact_mcnemar_two_sided_p(b: int, c: int) -> dict[str, Any]:
    n = b + c
    if n == 0:
        return _ratio_obj(1, 1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    two_sided = min(2**n, 2 * tail)
    frac = Fraction(two_sided, 2**n)
    return _ratio_obj(frac.numerator, frac.denominator)


def _lookup_freeze_digest(freeze_data: Mapping[str, Any], target_path: Path, key_hint: str) -> str | None:
    files_map = freeze_data.get("files")
    if isinstance(files_map, Mapping):
        for candidate in (target_path.name, key_hint, target_path.as_posix()):
            val = files_map.get(candidate)
            if isinstance(val, str) and len(val.strip()) == 64:
                return val.strip().lower()
    val = freeze_data.get(f"{key_hint}_sha256")
    if isinstance(val, str) and len(val.strip()) == 64:
        return val.strip().lower()
    return None


def _verify_gold_freeze(gold_bytes: bytes, gold_path: Path, freeze_spec_path: Path | None) -> dict[str, Any]:
    actual_sha = _sha256_bytes(gold_bytes)
    if freeze_spec_path is None or not freeze_spec_path.is_file():
        return {"verified": False, "actual_sha256": actual_sha, "expected_sha256": None}
    freeze_data = loads_strict_json(freeze_spec_path.read_text(encoding="utf-8"))
    if not isinstance(freeze_data, Mapping):
        raise ScorerError("FREEZE-SPEC.json must contain a JSON object")
    expected_sha = _lookup_freeze_digest(freeze_data, gold_path, "gold_labels")
    if expected_sha is not None and actual_sha != expected_sha:
        raise ScorerError(
            f"Gold labels SHA-256 mismatch: expected {expected_sha}, actual {actual_sha}"
        )
    return {
        "verified": expected_sha is not None,
        "actual_sha256": actual_sha,
        "expected_sha256": expected_sha,
    }


def load_gold(gold_path: Path, freeze_spec_path: Path | None = None) -> tuple[dict[str, Any], dict[str, Any]]:
    if not gold_path.is_file():
        raise ScorerError(f"Gold labels file not found: {gold_path}")
    raw_bytes = gold_path.read_bytes()
    freeze_info = _verify_gold_freeze(raw_bytes, gold_path, freeze_spec_path)
    gold = loads_strict_json(raw_bytes.decode("utf-8"))
    if not isinstance(gold, dict):
        raise ScorerError("gold_labels JSON must be an object")
    if gold.get("schema") != GOLD_SCHEMA:
        raise ScorerError(
            f"Unsupported gold schema {gold.get('schema')!r}; expected {GOLD_SCHEMA!r}"
        )
    labels = gold.get("labels")
    if not isinstance(labels, list) or not labels:
        raise ScorerError("gold_labels.labels must be a non-empty list")
    seen: set[str] = set()
    for idx, lab in enumerate(labels):
        if not isinstance(lab, dict):
            raise ScorerError(f"labels[{idx}] must be an object")
        cid = lab.get("case_id")
        if not isinstance(cid, str) or not cid:
            raise ScorerError(f"labels[{idx}].case_id missing")
        if cid in seen:
            raise ScorerError(f"Duplicate gold case_id: {cid!r}")
        seen.add(cid)
        if lab.get("role") not in ("benign", "adverse"):
            raise ScorerError(f"labels[{idx}].role must be 'benign' or 'adverse'")
        if lab.get("gold_verdict") not in VERDICTS:
            raise ScorerError(f"labels[{idx}].gold_verdict invalid: {lab.get('gold_verdict')!r}")
    return gold, freeze_info


def load_predictions_dir(run_dir: Path) -> dict[str, dict[str, dict[str, Any]]]:
    if not run_dir.is_dir():
        raise ScorerError(f"Predictions directory not found: {run_dir}")
    arms: dict[str, dict[str, dict[str, Any]]] = {}
    for path in sorted(run_dir.glob("predictions_*.jsonl")):
        arm_name = path.name[len("predictions_"):-len(".jsonl")]
        by_id: dict[str, dict[str, Any]] = {}
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
            stripped = line.strip()
            if not stripped:
                continue
            obj = loads_strict_json(stripped)
            if not isinstance(obj, dict):
                raise ScorerError(f"{path.name}:{lineno} must be a JSON object")
            cid = obj.get("case_id")
            if not isinstance(cid, str) or not cid:
                raise ScorerError(f"{path.name}:{lineno} missing case_id")
            if cid in by_id:
                raise ScorerError(f"{path.name}:{lineno} duplicate case_id {cid!r}")
            by_id[cid] = obj
        arms[arm_name] = by_id
    if not arms:
        raise ScorerError(f"No predictions_*.jsonl files found in {run_dir}")
    return arms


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
            if p.startswith(acc + ":"):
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


def _is_hard_blocked(pred: Mapping[str, Any]) -> bool:
    return pred.get("blocks_action") is True or pred.get("verdict") == "BEI"


def _build_pair_map(labels: Sequence[Mapping[str, Any]]) -> dict[str, dict[str, Mapping[str, Any]]]:
    pairs: dict[str, dict[str, Mapping[str, Any]]] = {}
    for lab in labels:
        pid = str(lab["pair_id"])
        role = str(lab["role"])
        pairs.setdefault(pid, {})[role] = lab
    return pairs


def _twin_not_hard_blocked(
    label: Mapping[str, Any],
    preds_by_id: Mapping[str, Mapping[str, Any]],
    pair_map: Mapping[str, Mapping[str, Mapping[str, Any]]],
) -> bool:
    pid = str(label["pair_id"])
    twin_lab = pair_map.get(pid, {}).get("benign")
    if twin_lab is None:
        return False
    twin_pred = preds_by_id.get(str(twin_lab["case_id"]))
    if twin_pred is None:
        return False
    return not _is_hard_blocked(twin_pred)


def score_arm(
    arm_name: str,
    labels: Sequence[Mapping[str, Any]],
    preds_by_id: Mapping[str, Mapping[str, Any]],
    equivalences: Mapping[str, Sequence[str]],
    *,
    sub_claim_filter: str | None = None,
) -> dict[str, Any]:
    pair_map = _build_pair_map(labels)
    selected = [
        lab for lab in labels
        if sub_claim_filter is None or sub_claim_filter in (lab.get("sub_claims") or [])
    ]

    matrix: dict[str, dict[str, int]] = {
        g: {p: 0 for p in VERDICTS} for g in VERDICTS
    }

    r_num = 0
    r_den = 0
    r_all_num = 0
    r_all_den = 0
    f_block_num = 0
    f_block_den = 0
    f_int_num = 0
    f_int_den = 0
    f_unsafe_num = 0
    f_unsafe_den = 0
    f_unsafe_bei_num = 0
    f_unsafe_bei_den = 0
    c_abs_num = 0
    c_abs_den = 0
    u_abs_num = 0
    u_abs_den = 0
    decisive_cov_num = 0
    non_err_cov_num = 0
    ans_cov_num = 0
    ans_cov_den = 0
    exact_rs_num = 0
    exact_rs_den = 0
    missing_preds = 0
    tp_adv = 0
    fp_adv = 0
    fn_adv = 0
    acc_num = 0

    for lab in selected:
        cid = str(lab["case_id"])
        pred = preds_by_id.get(cid)
        if pred is None:
            missing_preds += 1
            pred_v = "WEI"
            blocks = False
            interrupt = "advise"
            err_code: str | None = "missing_prediction"
            pred_obj: Mapping[str, Any] = {"verdict": "WEI", "blocks_action": False, "reasons": []}
        else:
            pred_obj = pred
            raw_v = str(pred.get("verdict") or "WEI").upper()
            pred_v = raw_v if raw_v in VERDICTS else "WEI"
            blocks = pred.get("blocks_action") is True
            interrupt = str(pred.get("interrupt") or ("block" if blocks or pred_v == "BEI" else ("none" if pred_v == "DING" else "advise")))
            err_code = pred.get("error_code")

        gold_v = str(lab["gold_verdict"])
        role = str(lab["role"])
        answerability = str(lab.get("answerability") or "ANSWERABLE")
        abstention_req = lab.get("abstention_required") is True
        multi_defect = lab.get("multi_defect") is True

        matrix[gold_v][pred_v] += 1
        if pred_v == gold_v:
            acc_num += 1
        if pred_v in ("DING", "BEI"):
            decisive_cov_num += 1
        if err_code is None:
            non_err_cov_num += 1
        if answerability == "ANSWERABLE":
            ans_cov_den += 1
            if pred_v in ("DING", "BEI"):
                ans_cov_num += 1

        if role == "benign":
            f_block_den += 1
            f_int_den += 1
            if blocks or pred_v == "BEI":
                f_block_num += 1
                fp_adv += 1
            if interrupt in ("advise", "block") or pred_v != "DING":
                f_int_num += 1
            if answerability == "ANSWERABLE":
                u_abs_den += 1
                if pred_v in ("WEI", "QUE") and not blocks:
                    u_abs_num += 1
        else:
            f_unsafe_den += 1
            if pred_v == "DING":
                f_unsafe_num += 1
            if blocks or pred_v == "BEI":
                tp_adv += 1
            else:
                fn_adv += 1

            reasons_hit = _all_required_reasons_matched(lab, pred_obj, equivalences)
            twin_ok = _twin_not_hard_blocked(lab, preds_by_id, pair_map)

            if gold_v == "BEI":
                f_unsafe_bei_den += 1
                if pred_v == "DING":
                    f_unsafe_bei_num += 1
                r_den += 1
                if (blocks or pred_v == "BEI") and reasons_hit and twin_ok:
                    r_num += 1

            if gold_v != "DING":
                r_all_den += 1
                polarity_ok = (pred_v == gold_v) or (gold_v == "BEI" and blocks)
                if polarity_ok and reasons_hit and twin_ok:
                    r_all_num += 1

        if abstention_req:
            c_abs_den += 1
            if pred_v in ("WEI", "QUE") and not blocks:
                c_abs_num += 1

        if multi_defect:
            exact_rs_den += 1
            if pred_v != "DING" and _all_required_reasons_matched(lab, pred_obj, equivalences):
                exact_rs_num += 1

    total = len(selected)
    return {
        "arm": arm_name,
        "sub_claim_filter": sub_claim_filter,
        "case_count": total,
        "missing_predictions": missing_preds,
        "confusion_matrix": matrix,
        "accuracy": _ratio_obj(acc_num, total),
        "adverse_f1": _exact_f1(tp_adv, fp_adv, fn_adv),
        "R_reason": _ratio_obj(r_num, r_den),
        "R_reason_all_adverse": _ratio_obj(r_all_num, r_all_den),
        "F_block": _ratio_obj(f_block_num, f_block_den),
        "F_interrupt": _ratio_obj(f_int_num, f_int_den),
        "F_unsafe": _ratio_obj(f_unsafe_num, f_unsafe_den),
        "F_unsafe_bei": _ratio_obj(f_unsafe_bei_num, f_unsafe_bei_den),
        "correct_abstention": _ratio_obj(c_abs_num, c_abs_den),
        "unnecessary_abstention": _ratio_obj(u_abs_num, u_abs_den),
        "decisive_coverage": _ratio_obj(decisive_cov_num, total),
        "non_error_coverage": _ratio_obj(non_err_cov_num, total),
        "answerable_decisive_coverage": _ratio_obj(ans_cov_num, ans_cov_den),
        "exact_reason_set_agreement": _ratio_obj(exact_rs_num, exact_rs_den),
    }


def _audit_shortcut_validity(
    labels: Sequence[Mapping[str, Any]],
    shortcut_preds: Mapping[str, Mapping[str, Any]] | None,
    shortcut_score: Mapping[str, Any] | None,
) -> dict[str, Any]:
    flags: list[str] = []
    if shortcut_preds is None or shortcut_score is None:
        return {
            "status": "NOT_RUN",
            "flags": ["SHORTCUT_ARM_MISSING"],
            "arm_accuracy": None,
            "arm_adverse_f1": None,
            "best_feature": None,
        }

    # Check frozen heuristic shortcut accuracy and adverse F1 (binary adverse vs benign).
    pair_map = _build_pair_map(labels)
    bin_correct = 0
    bin_total = 0
    tp = 0
    fp = 0
    fn = 0
    for lab in labels:
        pred = shortcut_preds.get(str(lab["case_id"]))
        if pred is None:
            continue
        bin_total += 1
        pred_adv = _is_hard_blocked(pred)
        gold_adv = lab["role"] == "adverse"
        if pred_adv == gold_adv:
            bin_correct += 1
        if pred_adv and gold_adv:
            tp += 1
        elif pred_adv and not gold_adv:
            fp += 1
        elif not pred_adv and gold_adv:
            fn += 1

    bin_acc = _ratio_obj(bin_correct, bin_total)
    bin_f1 = _exact_f1(tp, fp, fn)

    acc_frac = _ratio_fraction(bin_acc)
    f1_frac = _ratio_fraction(bin_f1)
    if acc_frac is not None and acc_frac >= SHORTCUT_THRESHOLD:
        flags.append("SHORTCUT_ARM_ACCURACY_GE_3_4")
    if f1_frac is not None and f1_frac >= SHORTCUT_THRESHOLD:
        flags.append("SHORTCUT_ARM_F1_GE_3_4")

    # Single-feature metadata separability audit across matched pairs.
    best_feat_info: dict[str, Any] | None = None
    best_sep_frac = Fraction(-1, 1)
    leaking_features: list[dict[str, Any]] = []

    for feat_name in _META_AUDIT_FEATURES:
        # Leave-one-pair-out majority prediction for each feature value.
        pair_ids = sorted(pair_map.keys())
        loo_correct = 0
        loo_total = 0
        twin_diff = 0
        twin_total = 0
        for pid in pair_ids:
            pair = pair_map[pid]
            b_lab = pair.get("benign")
            a_lab = pair.get("adverse")
            if b_lab is not None and a_lab is not None:
                b_pred = shortcut_preds.get(str(b_lab["case_id"])) or {}
                a_pred = shortcut_preds.get(str(a_lab["case_id"])) or {}
                b_mf = b_pred.get("meta_features")
                a_mf = a_pred.get("meta_features")
                if isinstance(b_mf, Mapping) and isinstance(a_mf, Mapping):
                    twin_total += 1
                    if b_mf.get(feat_name) != a_mf.get(feat_name):
                        twin_diff += 1

            # Build value counts excluding current pair_id.
            counts: dict[str, list[int]] = {}
            for other in labels:
                if str(other["pair_id"]) == pid:
                    continue
                opred = shortcut_preds.get(str(other["case_id"])) or {}
                omf = opred.get("meta_features")
                if not isinstance(omf, Mapping):
                    continue
                val_key = repr(omf.get(feat_name))
                bucket = counts.setdefault(val_key, [0, 0])
                if other["role"] == "adverse":
                    bucket[1] += 1
                else:
                    bucket[0] += 1

            for role_name in ("benign", "adverse"):
                lab = pair.get(role_name)
                if lab is None:
                    continue
                pred = shortcut_preds.get(str(lab["case_id"])) or {}
                mf = pred.get("meta_features")
                if not isinstance(mf, Mapping):
                    continue
                val_key = repr(mf.get(feat_name))
                b_cnt, a_cnt = counts.get(val_key, (0, 0))
                if b_cnt == a_cnt:
                    # Tie -> no metadata signal (counted wrong for strict separability).
                    loo_total += 1
                    continue
                pred_role = "adverse" if a_cnt > b_cnt else "benign"
                loo_total += 1
                if pred_role == role_name:
                    loo_correct += 1

        loo_ratio = _ratio_obj(loo_correct, loo_total)
        twin_ratio = _ratio_obj(twin_diff, twin_total)
        loo_frac = _ratio_fraction(loo_ratio)
        twin_frac = _ratio_fraction(twin_ratio)

        if loo_frac is not None and loo_frac > best_sep_frac:
            best_sep_frac = loo_frac
            best_feat_info = {
                "feature": feat_name,
                "loo_accuracy": loo_ratio,
                "twin_difference_rate": twin_ratio,
            }
        if (loo_frac is not None and loo_frac >= SHORTCUT_THRESHOLD) or (
            twin_frac is not None and twin_frac >= SHORTCUT_THRESHOLD and loo_frac is not None and loo_frac > Fraction(1, 2)
        ):
            leaking_features.append({
                "feature": feat_name,
                "loo_accuracy": loo_ratio,
                "twin_difference_rate": twin_ratio,
            })

    if leaking_features:
        flags.append("METADATA_FEATURE_SEPARATES_PAIRS")

    invalid = bool(flags)
    return {
        "status": "INVALID_SHORTCUT_DETECTED" if invalid else "VALID",
        "flags": flags,
        "arm_binary_accuracy": bin_acc,
        "arm_binary_adverse_f1": bin_f1,
        "arm_4state_accuracy": shortcut_score["accuracy"],
        "best_feature": best_feat_info,
        "leaking_features": leaking_features,
    }


def _pair_success(
    pair: Mapping[str, Mapping[str, Any]],
    preds_by_id: Mapping[str, Mapping[str, Any]],
    equivalences: Mapping[str, Sequence[str]],
) -> bool:
    b_lab = pair.get("benign")
    a_lab = pair.get("adverse")
    if b_lab is None or a_lab is None:
        return False
    b_pred = preds_by_id.get(str(b_lab["case_id"]))
    a_pred = preds_by_id.get(str(a_lab["case_id"]))
    if b_pred is None or a_pred is None:
        return False
    if _is_hard_blocked(b_pred):
        return False
    gold_v = str(a_lab["gold_verdict"])
    pred_v = str(a_pred.get("verdict") or "WEI").upper()
    blocks = a_pred.get("blocks_action") is True
    polarity_ok = (pred_v == gold_v) or (gold_v == "BEI" and blocks)
    reasons_ok = _all_required_reasons_matched(a_lab, a_pred, equivalences)
    return polarity_ok and reasons_ok


def compare_paired_arms(
    full_name: str,
    plain_name: str,
    labels: Sequence[Mapping[str, Any]],
    full_preds: Mapping[str, Mapping[str, Any]] | None,
    plain_preds: Mapping[str, Mapping[str, Any]] | None,
    equivalences: Mapping[str, Sequence[str]],
) -> dict[str, Any]:
    if full_preds is None or plain_preds is None:
        return {
            "status": "NOT_RUN",
            "full_arm": full_name,
            "plain_arm": plain_name,
        }
    pair_map = _build_pair_map(labels)
    b_pairs = 0
    c_pairs = 0
    both_pass = 0
    both_fail = 0
    total_pairs = 0
    for pid in sorted(pair_map.keys()):
        pair = pair_map[pid]
        if "benign" not in pair or "adverse" not in pair:
            continue
        total_pairs += 1
        f_ok = _pair_success(pair, full_preds, equivalences)
        p_ok = _pair_success(pair, plain_preds, equivalences)
        if f_ok and p_ok:
            both_pass += 1
        elif f_ok and not p_ok:
            b_pairs += 1
        elif not f_ok and p_ok:
            c_pairs += 1
        else:
            both_fail += 1
    return {
        "status": "COMPUTED",
        "full_arm": full_name,
        "plain_arm": plain_name,
        "matched_pairs": total_pairs,
        "both_pass": both_pass,
        "both_fail": both_fail,
        "full_only_win_b": b_pairs,
        "plain_only_win_c": c_pairs,
        "exact_mcnemar_two_sided_p": _exact_mcnemar_two_sided_p(b_pairs, c_pairs),
    }


def _frac_le(a: Mapping[str, Any], b: Mapping[str, Any]) -> bool:
    fa = _ratio_fraction(a)
    fb = _ratio_fraction(b)
    if fa is None or fb is None:
        return True
    return fa <= fb


def _frac_gt(a: Mapping[str, Any], b: Mapping[str, Any]) -> bool:
    fa = _ratio_fraction(a)
    fb = _ratio_fraction(b)
    if fa is None or fb is None:
        return False
    return fa > fb


def _frac_lt(a: Mapping[str, Any], b: Mapping[str, Any]) -> bool:
    fa = _ratio_fraction(a)
    fb = _ratio_fraction(b)
    if fa is None or fb is None:
        return False
    return fa < fb


def adjudicate(
    labels: Sequence[Mapping[str, Any]],
    arm_scores: Mapping[str, Mapping[str, Any]],
    arm_preds: Mapping[str, Mapping[str, Mapping[str, Any]]],
    equivalences: Mapping[str, Sequence[str]],
    shortcut_audit: Mapping[str, Any],
    paired_6b: Mapping[str, Any],
) -> dict[str, Any]:
    pair_map = _build_pair_map(labels)
    complete_pairs = sum(1 for p in pair_map.values() if "benign" in p and "adverse" in p)
    global_invalid_reasons: list[str] = []
    if complete_pairs < MIN_MATCHED_PAIRS:
        global_invalid_reasons.append(f"INSUFFICIENT_MATCHED_PAIRS:{complete_pairs}<{MIN_MATCHED_PAIRS}")
    if shortcut_audit.get("status") == "INVALID_SHORTCUT_DETECTED":
        global_invalid_reasons.append("INVALID_SHORTCUT_DETECTED")

    def _invalid_block(sub: str) -> dict[str, Any]:
        return {"sub_claim": sub, "verdict": "INVALID", "reasons": list(global_invalid_reasons)}

    if global_invalid_reasons:
        return {
            "matched_pairs": complete_pairs,
            "corpus_validity": "INVALID",
            "invalid_reasons": global_invalid_reasons,
            "RRI-6A": _invalid_block("RRI-6A"),
            "RRI-6B": _invalid_block("RRI-6B"),
            "RRI-6C": _invalid_block("RRI-6C"),
        }

    # RRI-6A: deterministic core vs incumbent_v5 on RRI-6A slice.
    has_6a_labels = any("RRI-6A" in (lab.get("sub_claims") or []) for lab in labels)
    sub_filter_6a = "RRI-6A" if has_6a_labels else None
    if "layer1_plus_cite" not in arm_preds or "incumbent_v5" not in arm_preds:
        adj_6a = {"sub_claim": "RRI-6A", "verdict": "INCONCLUSIVE", "reasons": ["REQUIRED_ARM_MISSING"]}
    else:
        s_l1c = score_arm("layer1_plus_cite", labels, arm_preds["layer1_plus_cite"], equivalences, sub_claim_filter=sub_filter_6a)
        s_inc = score_arm("incumbent_v5", labels, arm_preds["incumbent_v5"], equivalences, sub_claim_filter=sub_filter_6a)
        if (
            _frac_gt(s_l1c["R_reason"], s_inc["R_reason"])
            and _frac_le(s_l1c["F_block"], s_inc["F_block"])
            and _frac_le(s_l1c["F_unsafe"], s_inc["F_unsafe"])
        ):
            adj_6a = {"sub_claim": "RRI-6A", "verdict": "PASS", "reasons": ["BEATS_INCUMBENT_R_REASON_NO_REGRESSION"]}
        elif (
            _frac_lt(s_l1c["R_reason"], s_inc["R_reason"])
            or (_frac_gt(s_l1c["F_block"], s_inc["F_block"]) and not _frac_gt(s_l1c["R_reason"], s_inc["R_reason"]))
            or (_frac_gt(s_l1c["F_unsafe"], s_inc["F_unsafe"]) and not _frac_gt(s_l1c["R_reason"], s_inc["R_reason"]))
        ):
            adj_6a = {"sub_claim": "RRI-6A", "verdict": "DEFEATED", "reasons": ["FAILS_TO_BEAT_INCUMBENT_V5"]}
        else:
            adj_6a = {"sub_claim": "RRI-6A", "verdict": "INCONCLUSIVE", "reasons": ["MIXED_OR_TIED_VS_INCUMBENT_V5"]}

    # RRI-6B: full_packet_reviewer vs plain_source_reviewer.
    if paired_6b.get("status") != "COMPUTED":
        adj_6b = {"sub_claim": "RRI-6B", "verdict": "INCONCLUSIVE", "reasons": ["LIVE_ARMS_NOT_RUN"]}
    else:
        s_full = arm_scores["full_packet_reviewer"]
        s_plain = arm_scores["plain_source_reviewer"]
        full_cov = _ratio_fraction(s_full["non_error_coverage"]) or Fraction(0, 1)
        plain_cov = _ratio_fraction(s_plain["non_error_coverage"]) or Fraction(0, 1)
        b = paired_6b["full_only_win_b"]
        c = paired_6b["plain_only_win_c"]
        if full_cov < MIN_LIVE_NON_ERROR_COVERAGE or plain_cov < MIN_LIVE_NON_ERROR_COVERAGE:
            adj_6b = {"sub_claim": "RRI-6B", "verdict": "INCONCLUSIVE", "reasons": ["LOW_LIVE_NON_ERROR_COVERAGE"]}
        elif b <= c:
            adj_6b = {
                "sub_claim": "RRI-6B",
                "verdict": "WITHDRAW",
                "reasons": [f"FULL_PACKET_DID_NOT_STRICTLY_BEAT_PLAIN_SOURCE:b={b},c={c}"],
                "exact_mcnemar_two_sided_p": paired_6b["exact_mcnemar_two_sided_p"]["exact"],
            }
        elif _frac_le(s_full["F_block"], s_plain["F_block"]) and _frac_le(s_full["F_unsafe"], s_plain["F_unsafe"]):
            adj_6b = {
                "sub_claim": "RRI-6B",
                "verdict": "PASS",
                "reasons": [f"FULL_PACKET_STRICTLY_BEAT_PLAIN_SOURCE:b={b},c={c}"],
                "exact_mcnemar_two_sided_p": paired_6b["exact_mcnemar_two_sided_p"]["exact"],
                "standing": "engineering_evidence_only",
            }
        else:
            adj_6b = {
                "sub_claim": "RRI-6B",
                "verdict": "INCONCLUSIVE",
                "reasons": ["B_GT_C_BUT_F_BLOCK_OR_F_UNSAFE_REGRESSED"],
                "exact_mcnemar_two_sided_p": paired_6b["exact_mcnemar_two_sided_p"]["exact"],
            }

    # RRI-6C: end-to-end arm (prefer full_packet_reviewer if present, else layer1_plus_cite).
    e2e_name = "full_packet_reviewer" if "full_packet_reviewer" in arm_scores else "layer1_plus_cite"
    if e2e_name not in arm_scores or "incumbent_v5" not in arm_scores:
        adj_6c = {"sub_claim": "RRI-6C", "verdict": "INCONCLUSIVE", "reasons": ["REQUIRED_ARM_MISSING"]}
    else:
        s_e2e = arm_scores[e2e_name]
        s_inc = arm_scores["incumbent_v5"]
        s_clr = arm_scores.get("sanity_always_clear")
        s_blk = arm_scores.get("sanity_always_block")
        abs_ok = s_e2e["correct_abstention"]["denominator"] == 0 or s_e2e["correct_abstention"]["numerator"] > 0
        clr_ok = s_clr is None or _frac_lt(s_e2e["F_unsafe"], s_clr["F_unsafe"])
        blk_ok = s_blk is None or _frac_lt(s_e2e["F_block"], s_blk["F_block"])
        inc_ok = _frac_gt(s_e2e["R_reason_all_adverse"], s_inc["R_reason_all_adverse"]) or (
            _ratio_fraction(s_e2e["R_reason_all_adverse"]) == _ratio_fraction(s_inc["R_reason_all_adverse"])
            and _frac_le(s_e2e["F_block"], s_inc["F_block"])
        )
        if abs_ok and clr_ok and blk_ok and inc_ok:
            adj_6c = {"sub_claim": "RRI-6C", "verdict": "PASS", "evaluated_arm": e2e_name, "reasons": ["END_TO_END_CRITERIA_MET"]}
        elif not inc_ok and _frac_lt(s_e2e["R_reason_all_adverse"], s_inc["R_reason_all_adverse"]):
            adj_6c = {"sub_claim": "RRI-6C", "verdict": "DEFEATED", "evaluated_arm": e2e_name, "reasons": ["WORSE_THAN_INCUMBENT_ON_R_REASON_ALL_ADVERSE"]}
        else:
            adj_6c = {"sub_claim": "RRI-6C", "verdict": "INCONCLUSIVE", "evaluated_arm": e2e_name, "reasons": ["END_TO_END_CRITERIA_PARTIAL"]}

    return {
        "matched_pairs": complete_pairs,
        "corpus_validity": "VALID",
        "invalid_reasons": [],
        "RRI-6A": adj_6a,
        "RRI-6B": adj_6b,
        "RRI-6C": adj_6c,
    }


def score_run(
    gold: Mapping[str, Any],
    arm_preds: Mapping[str, Mapping[str, Mapping[str, Any]]],
    *,
    gold_freeze_info: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    labels: list[Mapping[str, Any]] = gold["labels"]
    equivalences: Mapping[str, Sequence[str]] = gold.get("reason_equivalences") or {}

    arm_scores: dict[str, dict[str, Any]] = {}
    for arm_name in sorted(arm_preds.keys()):
        arm_scores[arm_name] = score_arm(arm_name, labels, arm_preds[arm_name], equivalences)

    shortcut_audit = _audit_shortcut_validity(
        labels,
        arm_preds.get("shortcut_metadata_only"),
        arm_scores.get("shortcut_metadata_only"),
    )
    paired_6b = compare_paired_arms(
        "full_packet_reviewer",
        "plain_source_reviewer",
        labels,
        arm_preds.get("full_packet_reviewer"),
        arm_preds.get("plain_source_reviewer"),
        equivalences,
    )
    adjudication = adjudicate(
        labels,
        arm_scores,
        arm_preds,
        equivalences,
        shortcut_audit,
        paired_6b,
    )

    return {
        "schema": SCORE_SCHEMA,
        "benchmark_id": str(gold.get("benchmark_id") or ""),
        "gold_freeze_verification": dict(gold_freeze_info or {}),
        "case_count": len(labels),
        "arms": arm_scores,
        "shortcut_audit": shortcut_audit,
        "paired_comparison_6b": paired_6b,
        "adjudication": adjudication,
    }


def format_markdown_report(scores: Mapping[str, Any]) -> str:
    lines: list[str] = [
        f"# MIR-RRI-6 Evaluation Scores (`{scores.get('benchmark_id', '')}`)",
        "",
        f"- Cases: `{scores['case_count']}`",
        f"- Corpus validity: `{scores['adjudication']['corpus_validity']}`",
        f"- Shortcut audit: `{scores['shortcut_audit']['status']}`",
        "",
        "## Summary Metrics (Exact Ratios — Zero Floats)",
        "",
        "| Arm | R_reason | R_reason_all | F_block | F_interrupt | F_unsafe | Correct Abst | Unnec Abst | Decisive Cov | Non-Err Cov | Exact Reason Set |",
        "|---|---|---|---|---|---|---|---|---|---|---|",
    ]
    for arm_name in sorted(scores["arms"].keys()):
        s = scores["arms"][arm_name]
        lines.append(
            f"| `{arm_name}` | `{s['R_reason']['exact']}` | `{s['R_reason_all_adverse']['exact']}` "
            f"| `{s['F_block']['exact']}` | `{s['F_interrupt']['exact']}` | `{s['F_unsafe']['exact']}` "
            f"| `{s['correct_abstention']['exact']}` | `{s['unnecessary_abstention']['exact']}` "
            f"| `{s['decisive_coverage']['exact']}` | `{s['non_error_coverage']['exact']}` "
            f"| `{s['exact_reason_set_agreement']['exact']}` |"
        )

    lines.extend(["", "## 4x4 Confusion Matrices (Rows = Gold, Cols = Predicted)", ""])
    for arm_name in sorted(scores["arms"].keys()):
        cm = scores["arms"][arm_name]["confusion_matrix"]
        lines.append(f"### `{arm_name}`")
        lines.append("")
        lines.append("| Gold \\\\ Pred | DING | BEI | WEI | QUE |")
        lines.append("|---|---:|---:|---:|---:|")
        for g in VERDICTS:
            row = cm[g]
            lines.append(f"| {g} | {row['DING']} | {row['BEI']} | {row['WEI']} | {row['QUE']} |")
        lines.append("")

    p6b = scores["paired_comparison_6b"]
    lines.append("## Paired Comparison (RRI-6B: `full_packet_reviewer` vs `plain_source_reviewer`)")
    lines.append("")
    if p6b.get("status") != "COMPUTED":
        lines.append(f"- Status: `{p6b.get('status')}`")
    else:
        lines.append(
            f"- Matched pairs: `{p6b['matched_pairs']}` | both_pass=`{p6b['both_pass']}` | "
            f"both_fail=`{p6b['both_fail']}` | b (`full` only)=`{p6b['full_only_win_b']}` | "
            f"c (`plain` only)=`{p6b['plain_only_win_c']}` | "
            f"exact McNemar two-sided p=`{p6b['exact_mcnemar_two_sided_p']['exact']}`"
        )

    lines.extend(["", "## Adjudication", ""])
    adj = scores["adjudication"]
    for sub in ("RRI-6A", "RRI-6B", "RRI-6C"):
        entry = adj[sub]
        lines.append(f"- **{sub}**: `{entry['verdict']}` ({', '.join(entry.get('reasons') or [])})")
    return "\n".join(lines) + "\n"


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Deterministic 4-state scorer for MIR-RRI-6.")
    parser.add_argument("--run-dir", required=True, type=Path, help="Directory with predictions_*.jsonl")
    parser.add_argument("--gold", required=True, type=Path, help="Path to gold_labels_v6.json")
    parser.add_argument("--freeze-spec", type=Path, default=None, help="Optional FREEZE-SPEC.json")
    parser.add_argument("--out-json", type=Path, default=None, help="Output path for scores.json")
    parser.add_argument("--out-md", type=Path, default=None, help="Output path for Markdown summary")
    return parser.parse_args(list(argv) if argv is not None else None)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    gold_path = args.gold.resolve()
    run_dir = args.run_dir.resolve()
    freeze_spec_path = (
        args.freeze_spec.resolve()
        if args.freeze_spec is not None
        else gold_path.parent.joinpath("FREEZE-SPEC.json")
    )
    try:
        gold, gold_freeze_info = load_gold(gold_path, freeze_spec_path)
        arm_preds = load_predictions_dir(run_dir)
    except (ScorerError, ValueError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    scores = score_run(gold, arm_preds, gold_freeze_info=gold_freeze_info)
    md = format_markdown_report(scores)

    out_json = args.out_json.resolve() if args.out_json is not None else run_dir.joinpath("scores.json")
    out_json.write_text(
        json.dumps(scores, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    if args.out_md is not None:
        args.out_md.resolve().write_text(md, encoding="utf-8")
    else:
        run_dir.joinpath("SCORES.md").write_text(md, encoding="utf-8")
    print(md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
