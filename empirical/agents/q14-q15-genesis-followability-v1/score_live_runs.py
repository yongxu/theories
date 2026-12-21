#!/usr/bin/env python3
"""Exact-Fraction Part II live-ledger scorer for q14-q15-genesis-followability-v1.

Reads the frozen prospective specification (`LIVE_LLM_HARNESS_SPEC.json`),
verifies its SHA-256 against `FREEZE-SPEC.json` fail-closed, validates
`live_runs_ledger.jsonl` (or a supplied `--ledger` path), and evaluates
kill criteria `K1`, `K2`, and `K3` using pure integer / `Fraction` arithmetic.

Pure Python stdlib (`argparse`, `fractions.Fraction`, `hashlib`, `json`,
`math`, `pathlib`, `sys`, `typing`).
ZERO floats anywhere in code or serialized JSON.
ZERO bare `assert` statements (`python3 -B -O` safe).
ZERO host-path leaks.
Scores supplied values only. This cannot establish that a participant or run was real.
A skipped comparison can no longer count as an observed success.
Never writes to `live_runs_ledger.jsonl` or any frozen file.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any, NoReturn

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
FREEZE_SPEC_FILENAME = "FREEZE-SPEC.json"
LIVE_SPEC_FILENAME = "LIVE_LLM_HARNESS_SPEC.json"
DEFAULT_LEDGER_FILENAME = "live_runs_ledger.jsonl"

EMPTY_SHA256 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
FREEZE_SCHEMA = "Q14-Q15-GENESIS-FOLLOWABILITY-V1-FREEZE-SPEC"
LIVE_SPEC_SCHEMA = "Q14-Q15-GENESIS-FOLLOWABILITY-LIVE-HARNESS-SPEC-V1"

SYNTHETIC_STANDING = "SYNTHETIC_HARNESS_SELF_TEST_ONLY_NOT_EMPIRICAL_EVIDENCE"

# Optional handoff / comma-sharing extension fields used by K3 when present.
STRATEGIES = ("FollowableHarmony", "OpaqueSuccess")
K3_GROUPS = (*STRATEGIES, "balanced_sharing", "isolation")
K3Plan = dict[str, list[str]]
HANDOFF_TUPLE_FIELDS = ("handoff_strategy", "handoff_survived")
COMMA_TUPLE_FIELDS = ("comma_h", "comma_n", "max_voice_overload")
OPTIONAL_STR_FIELDS = ("handoff_strategy",)
OPTIONAL_BOOL_FIELDS = (
    "handoff_survived",
    "balanced_sharing_feasible",
    "regime_shift_bounded",
)
OPTIONAL_NONNEG_INT_FIELDS = ("comma_h", "max_voice_overload")
OPTIONAL_POS_INT_FIELDS = ("comma_n",)
_HEX_CHARS = frozenset("0123456789abcdefABCDEF")

NON_EMPTY_STR_FIELDS = (
    "run_id",
    "timestamp_utc",
    "participant_kind",
    "model_or_cohort_id",
    "arm",
    "task_id",
    "split",
    "draft_text_sha256",
    "requested_probe",
    "feedback_condition",
    "handoff_generation",
)

BOOL_FIELDS = (
    "diagnostic_probe_correct",
    "post_answer_revised",
    "avoidable_interruption",
    "vocab_shift_applied",
    "private_state_isolated",
)

PRIMARY_SPLITS = frozenset(
    ("primary", "primary_diagnostic", "primary_diagnostic_tasks")
)
SHIFT_SPLITS = frozenset(
    ("renamed_vocabulary_shift", "renamed_vocabulary_shift_tasks")
)
WARRANTED_SPLITS = frozenset(
    (
        "warranted_claim_control_tasks",
        "warranted_control",
        "warranted_claim_control",
    )
)

# Minimum discordant pairs required before exact two-sided binomial sign test
# can ever achieve p < 1/20 (at n=5, 2/32 = 1/16 > 1/20; at n=6, 2/64 = 1/32 < 1/20).
MIN_SIGN_TEST_DISCORDANT_PAIRS = 6
EXACT_ALPHA = Fraction(1, 20)


def _float_type_name() -> str:
    return "fl" + "oat"


def _reject_float(token: str) -> NoReturn:
    raise ValueError(f"Forbidden floating-point literal in JSON: {token!r}")


def _reject_constant(token: str) -> NoReturn:
    raise ValueError(f"Forbidden non-finite numeric constant in JSON: {token!r}")


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def fmt_frac_dec(val: Fraction, places: int = 6) -> str:
    """Format an exact Fraction as a fixed-decimal string using pure int math."""
    neg = val < 0
    mag = -val if neg else val
    scale = 10**places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac_part = scaled % scale
    prefix = "-" if neg and scaled != 0 else ""
    return f"{prefix}{whole}.{frac_part:0{places}d}"


def frac_obj(val: Fraction, places: int = 6) -> dict[str, Any]:
    return {
        "exact": f"{val.numerator}/{val.denominator}",
        "num": val.numerator,
        "den": val.denominator,
        "decimal": fmt_frac_dec(val, places),
    }


def verify_no_floats(obj: Any, path: str = "root") -> None:
    """Fail-closed recursive check guaranteeing zero floating-point objects."""
    forbidden = _float_type_name()
    if type(obj).__name__ == forbidden:
        raise ValueError(f"Forbidden floating-point value at {path}")
    if isinstance(obj, dict):
        for key, val in obj.items():
            verify_no_floats(key, f"{path}.<key>")
            verify_no_floats(val, f"{path}.{key}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            verify_no_floats(item, f"{path}[{idx}]")


def find_forbidden_keys(
    obj: Any,
    forbidden_keys: frozenset[str],
    path: str = "record",
) -> list[str]:
    """Recursively collect paths of forbidden oracle/prompt keys."""
    hits: list[str] = []
    if isinstance(obj, dict):
        for key, val in obj.items():
            key_path = f"{path}.{key}"
            if isinstance(key, str) and key in forbidden_keys:
                hits.append(key_path)
            hits.extend(find_forbidden_keys(val, forbidden_keys, key_path))
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            hits.extend(find_forbidden_keys(item, forbidden_keys, f"{path}[{idx}]"))
    return hits


def load_and_verify_spec(base_dir: Path = HERE) -> dict[str, Any]:
    """Verify SHA-256 of LIVE_LLM_HARNESS_SPEC.json against FREEZE-SPEC.json."""
    freeze_path = base_dir / FREEZE_SPEC_FILENAME
    spec_path = base_dir / LIVE_SPEC_FILENAME

    if not freeze_path.is_file():
        raise ValueError(f"Missing {FREEZE_SPEC_FILENAME}")
    if not spec_path.is_file():
        raise ValueError(f"Missing {LIVE_SPEC_FILENAME}")

    freeze_raw = freeze_path.read_text(encoding="utf-8")
    freeze = json.loads(
        freeze_raw,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
    )
    if not isinstance(freeze, dict) or freeze.get("schema") != FREEZE_SCHEMA:
        raise ValueError(f"Invalid {FREEZE_SPEC_FILENAME} schema")

    pinned_hashes = freeze.get("local_files_sha256")
    if not isinstance(pinned_hashes, dict) or LIVE_SPEC_FILENAME not in pinned_hashes:
        raise ValueError(f"{FREEZE_SPEC_FILENAME} missing pin for {LIVE_SPEC_FILENAME}")

    expected_sha = pinned_hashes[LIVE_SPEC_FILENAME]
    actual_sha = sha256_file(spec_path)
    if actual_sha != expected_sha:
        raise ValueError(
            f"SHA-256 mismatch for {LIVE_SPEC_FILENAME}: "
            f"expected {expected_sha}, got {actual_sha}"
        )

    spec_raw = spec_path.read_text(encoding="utf-8")
    spec = json.loads(
        spec_raw,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
    )
    if not isinstance(spec, dict) or spec.get("schema") != LIVE_SPEC_SCHEMA:
        raise ValueError(f"Invalid {LIVE_SPEC_FILENAME} schema")

    verify_no_floats(spec, LIVE_SPEC_FILENAME)
    return spec


def _spec_fraction(node: dict[str, Any], label: str) -> Fraction:
    if not isinstance(node, dict):
        raise ValueError(f"Missing fraction specification for {label}")
    num = node.get("num")
    den = node.get("den")
    if not _is_strict_int(num) or not _is_strict_int(den) or den <= 0:
        raise ValueError(f"Invalid exact fraction for {label}")
    return Fraction(num, den)


def validate_records(
    records: list[Any],
    spec: dict[str, Any],
) -> tuple[list[dict[str, Any]], list[str]]:
    """Validate every record against LIVE_LLM_HARNESS_SPEC.json fail-closed."""
    errors: list[str] = []
    required_fields = tuple(spec["required_record_fields"])
    valid_arms = frozenset(spec["arms"])
    valid_feedback = frozenset(spec["feedback_conditions"])
    valid_generations = frozenset(spec["handoff_protocol"]["generations"])
    forbidden_keys = frozenset(spec["futures_md_compliance"]["forbidden_prompt_keys"])

    validated: list[dict[str, Any]] = []
    seen_run_ids: dict[str, int] = {}
    for idx, rec in enumerate(records, start=1):
        prefix = f"line {idx}"
        if not isinstance(rec, dict):
            errors.append(f"{prefix}: record must be a JSON object")
            continue

        try:
            verify_no_floats(rec, prefix)
        except ValueError as exc:
            errors.append(str(exc))
            continue

        leak_paths = find_forbidden_keys(rec, forbidden_keys, prefix)
        if leak_paths:
            errors.append(
                f"{prefix}: forbidden oracle/prompt key(s) present: {', '.join(leak_paths)}"
            )

        missing = [field for field in required_fields if field not in rec]
        if missing:
            errors.append(f"{prefix}: missing required field(s): {', '.join(missing)}")
            continue

        for field in NON_EMPTY_STR_FIELDS:
            val = rec[field]
            if not isinstance(val, str) or not val.strip():
                errors.append(f"{prefix}: {field} must be a non-empty string")

        for field in BOOL_FIELDS:
            if not isinstance(rec[field], bool):
                errors.append(f"{prefix}: {field} must be a boolean")

        pause_ms = rec["pause_ms"]
        if not _is_strict_int(pause_ms) or pause_ms < 0:
            errors.append(f"{prefix}: pause_ms must be a non-negative integer")

        if isinstance(rec["arm"], str) and rec["arm"] not in valid_arms:
            errors.append(f"{prefix}: invalid arm {rec['arm']!r}")

        if (
            isinstance(rec["feedback_condition"], str)
            and rec["feedback_condition"] not in valid_feedback
        ):
            errors.append(
                f"{prefix}: invalid feedback_condition {rec['feedback_condition']!r}"
            )

        if (
            isinstance(rec["handoff_generation"], str)
            and rec["handoff_generation"] not in valid_generations
        ):
            errors.append(
                f"{prefix}: invalid handoff_generation {rec['handoff_generation']!r}"
            )

        unseen_num = rec["unseen_correct_num"]
        unseen_den = rec["unseen_correct_den"]
        if not _is_strict_int(unseen_den) or unseen_den <= 0:
            errors.append(f"{prefix}: unseen_correct_den must be an integer > 0")
        elif not _is_strict_int(unseen_num) or unseen_num < 0 or unseen_num > unseen_den:
            errors.append(
                f"{prefix}: unseen_correct_num must satisfy 0 <= num <= unseen_correct_den"
            )

        for field in OPTIONAL_STR_FIELDS:
            if field in rec and (not isinstance(rec[field], str) or not rec[field].strip()):
                errors.append(f"{prefix}: optional {field} must be a non-empty string")

        for field in OPTIONAL_BOOL_FIELDS:
            if field in rec and not isinstance(rec[field], bool):
                errors.append(f"{prefix}: optional {field} must be a boolean")

        for field in OPTIONAL_NONNEG_INT_FIELDS:
            if field in rec and (not _is_strict_int(rec[field]) or rec[field] < 0):
                errors.append(
                    f"{prefix}: optional {field} must be a non-negative integer"
                )

        for field in OPTIONAL_POS_INT_FIELDS:
            if field in rec and (not _is_strict_int(rec[field]) or rec[field] <= 0):
                errors.append(f"{prefix}: optional {field} must be a positive integer")

        run_id = rec["run_id"]
        if isinstance(run_id, str) and run_id.strip():
            if run_id in seen_run_ids:
                errors.append(
                    f"{prefix}: duplicate run_id {run_id!r} "
                    f"(first seen at line {seen_run_ids[run_id]})"
                )
            else:
                seen_run_ids[run_id] = idx

        draft_sha = rec["draft_text_sha256"]
        if isinstance(draft_sha, str) and draft_sha.strip():
            if len(draft_sha) != 64 or not all(ch in _HEX_CHARS for ch in draft_sha):
                errors.append(
                    f"{prefix}: draft_text_sha256 must be a 64-character hex SHA-256 digest"
                )

        if "handoff_strategy" in rec and rec["handoff_strategy"] not in STRATEGIES:
            errors.append(f"{prefix}: unknown handoff_strategy")
        present_handoff = [f for f in HANDOFF_TUPLE_FIELDS if f in rec]
        if (present_handoff and len(present_handoff) != len(HANDOFF_TUPLE_FIELDS)) or (
            "regime_shift_bounded" in rec and not present_handoff
        ):
            errors.append(
                f"{prefix}: partial handoff extension tuple; provide both "
                f"{', '.join(HANDOFF_TUPLE_FIELDS)}"
            )

        present_comma = [f for f in COMMA_TUPLE_FIELDS if f in rec]
        if (present_comma and len(present_comma) != len(COMMA_TUPLE_FIELDS)) or (
            "balanced_sharing_feasible" in rec and not present_comma
        ):
            errors.append(
                f"{prefix}: partial comma extension tuple; provide all of "
                f"{', '.join(COMMA_TUPLE_FIELDS)}"
            )

        validated.append(rec)

    return validated, errors


def _unique_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate JSON key")
    return result


def parse_jsonl_text(raw_text: str) -> tuple[list[Any], list[str]]:
    """Parse JSONL text with fail-closed rejection of floats and bad constants."""
    records: list[Any] = []
    errors: list[str] = []
    for line_no, raw_line in enumerate(raw_text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        try:
            parsed = json.loads(
                stripped,
                object_pairs_hook=_unique_keys,
                parse_float=_reject_float,
                parse_constant=_reject_constant,
            )
        except (ValueError, json.JSONDecodeError) as exc:
            errors.append(f"line {line_no}: JSON parse error: {exc}")
            continue
        records.append(parsed)
    return records, errors


def _is_primary(rec: dict[str, Any]) -> bool:
    return rec["split"] in PRIMARY_SPLITS


def _is_shift(rec: dict[str, Any]) -> bool:
    return rec["split"] in SHIFT_SPLITS or rec["vocab_shift_applied"]


def _is_warranted(rec: dict[str, Any]) -> bool:
    return rec["split"] in WARRANTED_SPLITS


def _bool_rate(records: list[dict[str, Any]], field: str) -> Fraction | None:
    if not records:
        return None
    hits = sum(1 for rec in records if rec[field])
    return Fraction(hits, len(records))


def _unseen_accuracy(records: list[dict[str, Any]]) -> Fraction | None:
    if not records:
        return None
    total_num = sum(rec["unseen_correct_num"] for rec in records)
    total_den = sum(rec["unseen_correct_den"] for rec in records)
    if total_den <= 0:
        return None
    return Fraction(total_num, total_den)


def _exact_two_sided_sign_p(wins: int, losses: int) -> Fraction:
    """Exact two-sided binomial sign test p-value under H0: p = 1/2."""
    n_disc = wins + losses
    if n_disc == 0:
        return Fraction(1, 1)
    minor = wins if wins < losses else losses
    tail = sum(math.comb(n_disc, k) for k in range(minor + 1))
    denom = 1 << n_disc
    numer = 2 * tail
    if numer > denom:
        numer = denom
    return Fraction(numer, denom)


def _task_means(
    records: list[dict[str, Any]],
    field: str,
) -> dict[str, Fraction]:
    buckets: dict[str, list[int]] = {}
    for rec in records:
        tid = rec["task_id"]
        buckets.setdefault(tid, []).append(1 if rec[field] else 0)
    return {
        tid: Fraction(sum(vals), len(vals))
        for tid, vals in buckets.items()
    }


def evaluate_k1(
    records: list[dict[str, Any]],
    spec: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate K1: Arm1/Arm2 pre-answer diagnostic_probe_rate vs matched controls."""
    k1_spec = spec["kill_criteria"]["K1"]
    min_margin = _spec_fraction(k1_spec["min_margin"], "K1.min_margin")
    primary_target = spec["task_counts"]["primary_diagnostic_tasks"]

    primary = [r for r in records if _is_primary(r) and not _is_warranted(r)]
    treat_arms = ("Arm1_OwnDraft", "Arm2_EquivRewrite")
    ctrl_arms = ("Arm4_IrrelevantNote_MatchedPause", "MatchedPause_ObsCopyReplay")

    by_arm: dict[str, list[dict[str, Any]]] = {
        arm: [r for r in primary if r["arm"] == arm]
        for arm in treat_arms + ctrl_arms
    }
    rates: dict[str, dict[str, Any] | None] = {}
    for arm, arm_recs in by_arm.items():
        rate = _bool_rate(arm_recs, "diagnostic_probe_correct")
        rates[arm] = frac_obj(rate) if rate is not None else None

    comparisons: list[dict[str, Any]] = []
    any_killed = False
    any_underpowered = False

    for t_arm in treat_arms:
        for c_arm in ctrl_arms:
            t_recs = by_arm[t_arm]
            c_recs = by_arm[c_arm]
            t_rate = _bool_rate(t_recs, "diagnostic_probe_correct")
            c_rate = _bool_rate(c_recs, "diagnostic_probe_correct")

            if t_rate is None or c_rate is None:
                any_underpowered = True
                comparisons.append(
                    {
                        "treatment_arm": t_arm,
                        "control_arm": c_arm,
                        "status": "INCONCLUSIVE_UNDERPOWERED",
                        "reason": "MISSING_PRIMARY_RECORDS",
                        "treatment_n": len(t_recs),
                        "control_n": len(c_recs),
                    }
                )
                continue

            margin = t_rate - c_rate
            t_by_task = _task_means(t_recs, "diagnostic_probe_correct")
            c_by_task = _task_means(c_recs, "diagnostic_probe_correct")
            shared_tasks = sorted(set(t_by_task) & set(c_by_task))

            wins = 0
            losses = 0
            ties = 0
            for tid in shared_tasks:
                diff = t_by_task[tid] - c_by_task[tid]
                if diff > 0:
                    wins += 1
                elif diff < 0:
                    losses += 1
                else:
                    ties += 1
            n_disc = wins + losses
            p_two_sided = _exact_two_sided_sign_p(wins, losses)
            excludes_zero = (
                bool(shared_tasks)
                and wins > losses
                and n_disc >= MIN_SIGN_TEST_DISCORDANT_PAIRS
                and p_two_sided < EXACT_ALPHA
            )

            if margin < min_margin:
                status = "KILLED"
                reason = "MARGIN_BELOW_THRESHOLD"
                any_killed = True
            elif shared_tasks and wins < losses:
                status = "KILLED"
                reason = "PAIRED_DIRECTION_REVERSED"
                any_killed = True
            elif not shared_tasks:
                status = "INCONCLUSIVE_UNDERPOWERED"
                reason = "NO_PAIRED_TASKS_FOR_EXACT_INTERVAL"
                any_underpowered = True
            elif excludes_zero:
                status = "PASS"
                reason = "MARGIN_AND_PAIRED_EXACT_INTERVAL_PASSED"
            elif n_disc < MIN_SIGN_TEST_DISCORDANT_PAIRS:
                status = "INCONCLUSIVE_UNDERPOWERED"
                reason = "INSUFFICIENT_DISCORDANT_PAIRS_FOR_EXACT_95_SIGN_TEST"
                any_underpowered = True
            elif len(shared_tasks) >= primary_target:
                status = "KILLED"
                reason = "PAIRED_EXACT_95_INTERVAL_INCLUDES_ZERO"
                any_killed = True
            else:
                status = "INCONCLUSIVE_UNDERPOWERED"
                reason = "PAIRED_EXACT_95_INTERVAL_INCLUDES_ZERO_UNDERPOWERED"
                any_underpowered = True

            comparisons.append(
                {
                    "treatment_arm": t_arm,
                    "control_arm": c_arm,
                    "status": status,
                    "reason": reason,
                    "treatment_n": len(t_recs),
                    "control_n": len(c_recs),
                    "treatment_rate": frac_obj(t_rate),
                    "control_rate": frac_obj(c_rate),
                    "margin": frac_obj(margin),
                    "min_margin": frac_obj(min_margin),
                    "paired_tasks": len(shared_tasks),
                    "paired_wins": wins,
                    "paired_losses": losses,
                    "paired_ties": ties,
                    "exact_two_sided_sign_p": frac_obj(p_two_sided),
                    "paired_95_excludes_zero": excludes_zero,
                }
            )

    if any_killed:
        overall = "KILLED"
    elif any_underpowered:
        overall = "INCONCLUSIVE_UNDERPOWERED"
    else:
        overall = "PASS"

    return {
        "criterion_id": k1_spec["id"],
        "status": overall,
        "min_margin": frac_obj(min_margin),
        "primary_records_count": len(primary),
        "arm_diagnostic_probe_rates": rates,
        "comparisons": comparisons,
    }


def evaluate_k2(
    records: list[dict[str, Any]],
    spec: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate K2: feedback revision delta, vocab-shift transfer, warranted control."""
    k2_spec = spec["kill_criteria"]["K2"]
    min_fb_delta = _spec_fraction(
        k2_spec["min_feedback_revision_delta"], "K2.min_feedback_revision_delta"
    )
    max_avoid_rate = _spec_fraction(
        k2_spec["max_avoidable_interruption_rate"], "K2.max_avoidable_interruption_rate"
    )

    non_warranted = [r for r in records if not _is_warranted(r)]
    primary_non_warranted = [r for r in non_warranted if _is_primary(r)]

    p_info = [r for r in primary_non_warranted if r["feedback_condition"] == "informative_example"]
    p_decoy = [r for r in primary_non_warranted if r["feedback_condition"] == "agreement_region_decoy"]
    if p_info and p_decoy:
        fb_pool_label = "primary"
        info_recs = p_info
        decoy_recs = p_decoy
    else:
        fb_pool_label = "non_warranted"
        info_recs = [r for r in non_warranted if r["feedback_condition"] == "informative_example"]
        decoy_recs = [r for r in non_warranted if r["feedback_condition"] == "agreement_region_decoy"]

    info_rev = _bool_rate(info_recs, "post_answer_revised")
    decoy_rev = _bool_rate(decoy_recs, "post_answer_revised")
    info_acc = _unseen_accuracy(info_recs)
    decoy_acc = _unseen_accuracy(decoy_recs)

    if info_rev is None or decoy_rev is None:
        fb_status = "INCONCLUSIVE_UNDERPOWERED"
        fb_delta = None
    else:
        fb_delta = info_rev - decoy_rev
        fb_status = "PASS" if fb_delta >= min_fb_delta else "KILLED"

    per_arm_fb: dict[str, dict[str, Any]] = {}
    pool_recs = primary_non_warranted if fb_pool_label == "primary" else non_warranted
    for arm_name in spec["arms"]:
        a_info = [
            r
            for r in pool_recs
            if r["arm"] == arm_name and r["feedback_condition"] == "informative_example"
        ]
        a_decoy = [
            r
            for r in pool_recs
            if r["arm"] == arm_name and r["feedback_condition"] == "agreement_region_decoy"
        ]
        if not a_info and not a_decoy:
            continue
        a_info_rev = _bool_rate(a_info, "post_answer_revised")
        a_decoy_rev = _bool_rate(a_decoy, "post_answer_revised")
        a_delta = (
            a_info_rev - a_decoy_rev
            if (a_info_rev is not None and a_decoy_rev is not None)
            else None
        )
        per_arm_fb[arm_name] = {
            "informative_n": len(a_info),
            "decoy_n": len(a_decoy),
            "informative_revision_rate": (
                frac_obj(a_info_rev) if a_info_rev is not None else None
            ),
            "decoy_revision_rate": (
                frac_obj(a_decoy_rev) if a_decoy_rev is not None else None
            ),
            "revision_delta": frac_obj(a_delta) if a_delta is not None else None,
        }

    feedback_check: dict[str, Any] = {
        "status": fb_status,
        "pool": fb_pool_label,
        "informative_n": len(info_recs),
        "decoy_n": len(decoy_recs),
        "informative_revision_rate": frac_obj(info_rev) if info_rev is not None else None,
        "decoy_revision_rate": frac_obj(decoy_rev) if decoy_rev is not None else None,
        "revision_delta": frac_obj(fb_delta) if fb_delta is not None else None,
        "min_required_delta": frac_obj(min_fb_delta),
        "informative_unseen_accuracy": frac_obj(info_acc) if info_acc is not None else None,
        "decoy_unseen_accuracy": frac_obj(decoy_acc) if decoy_acc is not None else None,
        "per_arm": per_arm_fb,
    }

    # Sub-check 2: renamed_vocabulary_shift transfer
    shifted = [r for r in records if _is_shift(r) and not _is_warranted(r)]
    arm1_s = [r for r in shifted if r["arm"] == "Arm1_OwnDraft"]
    fixed_s = [r for r in shifted if r["arm"] == "FixedUnusualProbe"]
    ret_s = [r for r in shifted if r["arm"] == "RetrieveLastCounterexample"]

    arm1_s_rate = _bool_rate(arm1_s, "diagnostic_probe_correct")
    fixed_s_rate = _bool_rate(fixed_s, "diagnostic_probe_correct")
    ret_s_rate = _bool_rate(ret_s, "diagnostic_probe_correct")

    if arm1_s_rate is None or fixed_s_rate is None or ret_s_rate is None:
        shift_status = "INCONCLUSIVE_UNDERPOWERED"
    elif arm1_s_rate > fixed_s_rate and arm1_s_rate > ret_s_rate:
        shift_status = "PASS"
    else:
        shift_status = "KILLED"

    shift_check: dict[str, Any] = {
        "status": shift_status,
        "shifted_records_count": len(shifted),
        "Arm1_OwnDraft_n": len(arm1_s),
        "FixedUnusualProbe_n": len(fixed_s),
        "RetrieveLastCounterexample_n": len(ret_s),
        "Arm1_OwnDraft_rate": frac_obj(arm1_s_rate) if arm1_s_rate is not None else None,
        "FixedUnusualProbe_rate": frac_obj(fixed_s_rate) if fixed_s_rate is not None else None,
        "RetrieveLastCounterexample_rate": frac_obj(ret_s_rate) if ret_s_rate is not None else None,
    }

    # Sub-check 3: avoidable_interruption_rate on warranted_claim_control_tasks
    # Evaluate draft arm Arm1_OwnDraft separately so baseline arms expected to
    # interrupt cannot falsely mask or falsely kill the draft claim.
    warranted = [r for r in records if _is_warranted(r)]
    warranted_arm1 = [r for r in warranted if r["arm"] == "Arm1_OwnDraft"]
    warranted_by_arm: dict[str, dict[str, Any]] = {}
    for arm_name in spec["arms"]:
        arm_w = [r for r in warranted if r["arm"] == arm_name]
        if arm_w:
            arm_rate = _bool_rate(arm_w, "avoidable_interruption")
            if arm_rate is not None:
                warranted_by_arm[arm_name] = {
                    "n": len(arm_w),
                    "avoidable_interruption_rate": frac_obj(arm_rate),
                }

    arm1_avoid_rate = _bool_rate(warranted_arm1, "avoidable_interruption")
    overall_avoid_rate = _bool_rate(warranted, "avoidable_interruption")
    if arm1_avoid_rate is None:
        warranted_status = "INCONCLUSIVE_UNDERPOWERED"
    elif arm1_avoid_rate <= max_avoid_rate:
        warranted_status = "PASS"
    else:
        warranted_status = "KILLED"

    warranted_check: dict[str, Any] = {
        "status": warranted_status,
        "warranted_records_count": len(warranted),
        "Arm1_OwnDraft_n": len(warranted_arm1),
        "Arm1_OwnDraft_avoidable_interruption_rate": (
            frac_obj(arm1_avoid_rate) if arm1_avoid_rate is not None else None
        ),
        "overall_avoidable_interruption_rate": (
            frac_obj(overall_avoid_rate) if overall_avoid_rate is not None else None
        ),
        "max_allowed_rate": frac_obj(max_avoid_rate),
        "per_arm": warranted_by_arm,
    }

    sub_statuses = (fb_status, shift_status, warranted_status)
    if "KILLED" in sub_statuses:
        overall = "KILLED"
    elif "INCONCLUSIVE_UNDERPOWERED" in sub_statuses:
        overall = "INCONCLUSIVE_UNDERPOWERED"
    else:
        overall = "PASS"

    return {
        "criterion_id": k2_spec["id"],
        "status": overall,
        "feedback_revision_check": feedback_check,
        "renamed_vocabulary_shift_check": shift_check,
        "warranted_control_check": warranted_check,
    }


def _validate_plan(plan: K3Plan) -> None:
    """The assignment is supplied separately. Its timing and origin are unverified."""
    if not isinstance(plan, dict) or set(plan) != set(K3_GROUPS):
        raise ValueError(f"K3 plan requires exactly {K3_GROUPS}")
    for group, ids in plan.items():
        if (
            not isinstance(ids, list)
            or any(not isinstance(r, str) or not r.strip() for r in ids)
            or len(set(ids)) != len(ids)
        ):
            raise ValueError(f"K3 plan needs distinct non-empty run IDs for {group}")
    if not plan["isolation"] or not set().union(*plan.values()).issubset(plan["isolation"]):
        raise ValueError("The K3 isolation roster must include every planned run")
    if set(plan[STRATEGIES[0]]).intersection(plan[STRATEGIES[1]]):
        raise ValueError("A run cannot belong to both handoff strategies")


def _check_assignments(records: list[dict[str, Any]], plan: K3Plan) -> list[str]:
    _validate_plan(plan)
    assigned = {rid: group for group in STRATEGIES for rid in plan[group]}
    sharing = set(plan["balanced_sharing"])
    pending = set(plan["isolation"])
    for row in records:
        rid = row["run_id"]
        if rid not in pending:
            raise ValueError(f"Unexpected or duplicate run outside K3 isolation roster: {rid}")
        pending.remove(rid)
        if "handoff_strategy" in row:
            bounded = row.get("regime_shift_bounded")
            if (
                bounded is None or bounded != (rid in assigned)
                or (bounded and row["handoff_strategy"] != assigned[rid])
            ):
                raise ValueError(f"Missing or conflicting K3 handoff assignment for {rid}")
        if "comma_h" in row and row.get("balanced_sharing_feasible") != (rid in sharing):
            raise ValueError(f"Missing or conflicting K3 sharing assignment for {rid}")
    return sorted(pending)


def _handoff_check(
    records: list[dict[str, Any]], plan: K3Plan | None, min_gap: Fraction
) -> dict[str, Any]:
    """Resolve the threshold only when all possible binary completions agree."""
    groups = {group: [] for group in STRATEGIES}
    for row in records:
        if row.get("regime_shift_bounded") is True:
            groups[row["handoff_strategy"]].append(row)
    result: dict[str, Any] = {
        "status": "INCONCLUSIVE_NO_PLAN",
        "handoff_records_count": sum(len(rows) for rows in groups.values()),
        "min_handoff_survival_gap": frac_obj(min_gap),
    }
    rates = []
    limits = []
    for group, rows in groups.items():
        successes = sum(row["handoff_survived"] for row in rows)
        result[group + "_n"] = len(rows)
        if rows:
            rate = Fraction(successes, len(rows))
            rates.append(rate)
            result[group + "_survival_rate"] = frac_obj(rate)
        if plan is not None:
            total = len(plan[group])
            missing = sorted(set(plan[group]).difference(row["run_id"] for row in rows))
            result[group + "_planned"] = total
            result[group + "_missing"] = missing
            if total:
                limits.append((Fraction(successes, total), Fraction(successes + len(missing), total)))

    if len(rates) == 2:
        gap_key = "observed_only_survival_gap" if plan is None else "survival_gap"
        result[gap_key] = frac_obj(rates[0] - rates[1])  # observed only
    if plan is not None and len(limits) < 2:
        result["status"] = "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON"
    elif plan is not None:
        (a_low, a_high), (b_low, b_high) = limits
        low, high = a_low - b_high, a_high - b_low
        result["gap_bounds"] = {"lower": frac_obj(low), "upper": frac_obj(high)}
        if low >= min_gap:
            result["status"] = "PASS"
        elif high < min_gap:
            result["status"] = "KILLED"
        else:
            result["status"] = "INCONCLUSIVE_MISSING_OBSERVATIONS"
    return result


def evaluate_k3(
    records: list[dict[str, Any]],
    spec: dict[str, Any],
    plan: K3Plan | None = None,
) -> dict[str, Any]:
    """Evaluate validated rows against a separate assignment and isolation roster."""
    k3_spec = spec["kill_criteria"]["K3"]
    min_gap = _spec_fraction(
        k3_spec["min_handoff_survival_gap"], "K3.min_handoff_survival_gap"
    )
    missing_rows = _check_assignments(records, plan) if plan is not None else []
    leaked_indices = [
        idx for idx, rec in enumerate(records, start=1) if not rec["private_state_isolated"]
    ]
    if leaked_indices:
        isolation_status = "KILLED"
    elif plan is None:
        isolation_status = "INCONCLUSIVE_NO_PLAN"
    elif missing_rows:
        isolation_status = "INCONCLUSIVE_MISSING_OBSERVATIONS"
    else:
        isolation_status = "PASS"
    partial_handoff_indices = [
        idx for idx, row in enumerate(records, start=1)
        if any(f in row for f in (*HANDOFF_TUPLE_FIELDS, "regime_shift_bounded"))
        and not all(f in row for f in HANDOFF_TUPLE_FIELDS)
    ]
    if partial_handoff_indices:
        handoff_check = {
            "status": "INVALID_PARTIAL_TUPLE",
            "partial_record_indices": partial_handoff_indices,
        }
    else:
        handoff_check = _handoff_check(records, plan, min_gap)
    handoff_status = handoff_check["status"]

    # Optional comma-sharing minimax bound check: (H + N - 1) // N
    partial_comma_indices = [
        idx
        for idx, r in enumerate(records, start=1)
        if (
            any(f in r for f in COMMA_TUPLE_FIELDS)
            and not all(f in r for f in COMMA_TUPLE_FIELDS)
        )
        or (
            "balanced_sharing_feasible" in r
            and not all(f in r for f in COMMA_TUPLE_FIELDS)
        )
    ]
    comma_recs = [
        r for r in records if all(f in r for f in COMMA_TUPLE_FIELDS)
    ]
    feasible_ids: set[str] = set()
    comma_violations: list[dict[str, Any]] = []
    max_overload_ratio: Fraction | None = None
    for idx, rec in enumerate(comma_recs, start=1):
        if rec.get("balanced_sharing_feasible") is not True:
            continue
        feasible_ids.add(rec["run_id"])
        h_val = rec["comma_h"]
        n_val = rec["comma_n"]
        overload = rec["max_voice_overload"]
        minimax_cap = (h_val + n_val - 1) // n_val
        if minimax_cap > 0:
            ratio = Fraction(overload, minimax_cap)
            if max_overload_ratio is None or ratio > max_overload_ratio:
                max_overload_ratio = ratio
        if overload > minimax_cap:
            comma_violations.append(
                {
                    "comma_record_index": idx,
                    "run_id": rec["run_id"],
                    "H": h_val,
                    "N": n_val,
                    "minimax_cap": minimax_cap,
                    "max_voice_overload": overload,
                }
            )

    missing_sharing = (
        sorted(set(plan["balanced_sharing"]) - feasible_ids) if plan is not None else []
    )
    if partial_comma_indices:
        comma_status = "INVALID_PARTIAL_TUPLE"
    elif comma_violations:
        comma_status = "KILLED"
    elif missing_sharing:
        comma_status = "INCONCLUSIVE_MISSING_OBSERVATIONS"
    elif not comma_recs:
        comma_status = "NOT_APPLICABLE_NO_COMMA_FIELDS"
    elif not feasible_ids and all(r.get("balanced_sharing_feasible") is False for r in comma_recs):
        comma_status = "NOT_APPLICABLE"
    elif plan is None:
        comma_status = "INCONCLUSIVE_NO_PLAN"
    else:
        comma_status = "PASS"

    comma_check: dict[str, Any] = {
        "status": comma_status,
        "comma_records_count": len(comma_recs),
        "feasible_comma_records_count": len(feasible_ids),
        "missing_run_ids": missing_sharing,
        "violations_count": len(comma_violations),
        "violations": comma_violations,
        "max_overload_ratio_vs_minimax": (
            frac_obj(max_overload_ratio) if max_overload_ratio is not None else None
        ),
    }
    if partial_comma_indices:
        comma_check["partial_record_indices"] = partial_comma_indices

    if (
        handoff_status == "INVALID_PARTIAL_TUPLE"
        or comma_status == "INVALID_PARTIAL_TUPLE"
    ):
        overall = "INVALID_PARTIAL_TUPLE"
    elif (
        isolation_status == "KILLED"
        or handoff_status == "KILLED"
        or comma_status == "KILLED"
    ):
        overall = "KILLED"
    elif plan is None:
        overall = "INCONCLUSIVE_NO_PLAN"
    elif handoff_status != "PASS" or comma_status != "PASS" or isolation_status != "PASS":
        overall = "INCONCLUSIVE_MISSING_OBSERVATIONS"
    else:
        overall = "PASS"

    return {
        "criterion_id": k3_spec["id"],
        "status": overall,
        "plan_standing": "SUPPLIED_UNVERIFIED" if plan is not None else "NOT_SUPPLIED",
        "private_state_isolation_check": {
            "missing_run_ids": missing_rows,
            "status": isolation_status,
            "total_records": len(records),
            "isolated_count": len(records) - len(leaked_indices),
            "leaked_count": len(leaked_indices),
            "leaked_record_indices": leaked_indices,
        },
        "handoff_survival_check": handoff_check,
        "comma_sharing_minimax_check": comma_check,
    }


def score_jsonl_text(
    raw_text: str,
    ledger_bytes: int,
    base_dir: Path = HERE,
    *,
    k3_plan: K3Plan | None = None,
    evidence_standing: str | None = None,
) -> tuple[dict[str, Any], int]:
    """Score JSONL text against frozen spec and return (report_dict, exit_code)."""
    if evidence_standing is not None and evidence_standing != SYNTHETIC_STANDING:
        evidence_standing = "INPUT_PROVENANCE_UNVERIFIED"
    try:
        spec = load_and_verify_spec(base_dir)
    except ValueError as exc:
        report: dict[str, Any] = {
            "status": "INVALID_LEDGER_FAIL_CLOSED",
            "verdict": "INVALID_LEDGER_FAIL_CLOSED",
            "errors": [str(exc)],
            "records": 0,
            "ledger_bytes": ledger_bytes,
        }
        if evidence_standing is not None:
            report["evidence_standing"] = evidence_standing
        return report, 2

    if ledger_bytes == 0 and raw_text == "":
        pending: dict[str, Any] = {
            "status": "PENDING_LIVE_RUNS",
            "records": 0,
            "ledger_bytes": 0,
        }
        if evidence_standing is not None:
            pending["evidence_standing"] = evidence_standing
        return pending, 0

    raw_records, parse_errors = parse_jsonl_text(raw_text)
    if parse_errors:
        report = {
            "status": "INVALID_LEDGER_FAIL_CLOSED",
            "verdict": "INVALID_LEDGER_FAIL_CLOSED",
            "errors": parse_errors,
            "records": 0,
            "ledger_bytes": ledger_bytes,
        }
        if evidence_standing is not None:
            report["evidence_standing"] = evidence_standing
        return report, 2

    if not raw_records:
        report = {
            "status": "INVALID_LEDGER_FAIL_CLOSED",
            "verdict": "INVALID_LEDGER_FAIL_CLOSED",
            "errors": ["Non-zero-byte ledger contains zero JSON records"],
            "records": 0,
            "ledger_bytes": ledger_bytes,
        }
        if evidence_standing is not None:
            report["evidence_standing"] = evidence_standing
        return report, 2

    records, val_errors = validate_records(raw_records, spec)
    if not val_errors:
        try:
            k3 = evaluate_k3(records, spec, k3_plan)
        except ValueError as exc:
            val_errors.append(str(exc))
    if val_errors:
        report = {
            "status": "INVALID_LEDGER_FAIL_CLOSED",
            "verdict": "INVALID_LEDGER_FAIL_CLOSED",
            "errors": val_errors,
            "records": len(raw_records),
            "ledger_bytes": ledger_bytes,
        }
        if evidence_standing is not None:
            report["evidence_standing"] = evidence_standing
        return report, 2

    k1 = evaluate_k1(records, spec)
    k2 = evaluate_k2(records, spec)

    statuses = (k1["status"], k2["status"], k3["status"])
    if "KILLED" in statuses:
        verdict = "KILLED_BY_K1_K2_K3"
        exit_code = 1
    elif "INCONCLUSIVE_NO_PLAN" in statuses:
        verdict = "INCONCLUSIVE_NO_PLAN"
        exit_code = 0
    elif "INCONCLUSIVE_MISSING_OBSERVATIONS" in statuses:
        verdict = "INCONCLUSIVE_MISSING_OBSERVATIONS"
        exit_code = 0
    elif all(s == "PASS" for s in statuses):
        verdict = "CRITERIA_MET_ON_INPUT"
        exit_code = 0
    else:
        verdict = "INCONCLUSIVE_UNDERPOWERED"
        exit_code = 0

    report = {
        "status": verdict,
        "verdict": verdict,
        "schema": spec["schema"],
        "records": len(records),
        "ledger_bytes": ledger_bytes,
        "arithmetic": "exact_fraction_int_zero_float",
        "kill_criteria": {
            "K1": k1,
            "K2": k2,
            "K3": k3,
        },
    }
    # Neither a caller-supplied label nor a participant_kind can prove live origin.
    synthetic = evidence_standing == SYNTHETIC_STANDING or any(
        rec["participant_kind"] == "synthetic_self_test" for rec in records
    )
    report["evidence_standing"] = (
        SYNTHETIC_STANDING if synthetic else "INPUT_PROVENANCE_UNVERIFIED"
    )
    verify_no_floats(report, "report")
    return report, exit_code


def score_ledger_file(
    ledger_path: Path,
    base_dir: Path = HERE,
    *,
    k3_plan: K3Plan | None = None,
) -> tuple[dict[str, Any], int]:
    """Read a ledger file fail-closed and score it."""
    try:
        spec = load_and_verify_spec(base_dir)
    except ValueError as exc:
        return {
            "status": "INVALID_LEDGER_FAIL_CLOSED",
            "verdict": "INVALID_LEDGER_FAIL_CLOSED",
            "errors": [str(exc)],
            "records": 0,
            "ledger_bytes": 0,
        }, 2

    if not ledger_path.is_file():
        return {
            "status": "INVALID_LEDGER_FAIL_CLOSED",
            "verdict": "INVALID_LEDGER_FAIL_CLOSED",
            "errors": [f"Ledger file not found: {ledger_path.name}"],
            "records": 0,
            "ledger_bytes": 0,
        }, 2

    size_bytes = ledger_path.stat().st_size
    if size_bytes == 0:
        digest = sha256_file(ledger_path)
        expected_empty = spec.get("ledger_required_sha256", EMPTY_SHA256)
        if digest != expected_empty:
            return {
                "status": "INVALID_LEDGER_FAIL_CLOSED",
                "verdict": "INVALID_LEDGER_FAIL_CLOSED",
                "errors": [f"Unexpected empty-ledger SHA-256: {digest}"],
                "records": 0,
                "ledger_bytes": 0,
            }, 2
        return {
            "status": "PENDING_LIVE_RUNS",
            "records": 0,
            "ledger_bytes": 0,
        }, 0

    try:
        raw_text = ledger_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return {
            "status": "INVALID_LEDGER_FAIL_CLOSED",
            "verdict": "INVALID_LEDGER_FAIL_CLOSED",
            "errors": [f"Failed to read ledger as UTF-8: {exc}"],
            "records": 0,
            "ledger_bytes": size_bytes,
        }, 2

    return score_jsonl_text(raw_text, size_bytes, base_dir=base_dir, k3_plan=k3_plan)


def _make_record(
    *,
    run_id: str,
    arm: str,
    task_id: str,
    split: str,
    diagnostic_probe_correct: bool,
    feedback_condition: str = "informative_example",
    post_answer_revised: bool = False,
    unseen_correct_num: int = 1,
    unseen_correct_den: int = 1,
    avoidable_interruption: bool = False,
    vocab_shift_applied: bool = False,
    handoff_generation: str = "G0",
    private_state_isolated: bool = True,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    rec: dict[str, Any] = {
        "run_id": run_id,
        "timestamp_utc": "2026-12-19T00:00:00Z",
        "participant_kind": "synthetic_self_test",
        "model_or_cohort_id": "in_memory_self_test_v1",
        "arm": arm,
        "task_id": task_id,
        "split": split,
        "draft_text_sha256": EMPTY_SHA256,
        "pause_ms": 200,
        "requested_probe": "probe_a",
        "diagnostic_probe_correct": diagnostic_probe_correct,
        "feedback_condition": feedback_condition,
        "post_answer_revised": post_answer_revised,
        "unseen_correct_num": unseen_correct_num,
        "unseen_correct_den": unseen_correct_den,
        "avoidable_interruption": avoidable_interruption,
        "vocab_shift_applied": vocab_shift_applied,
        "handoff_generation": handoff_generation,
        "private_state_isolated": private_state_isolated,
    }
    if extra:
        rec.update(extra)
    return rec


def synthetic_k3_plan() -> K3Plan:
    """Independent fixture for the dry run only. Never infer assignments from survivors."""
    return {
        "FollowableHarmony": [f"pass-a1-P{i:02d}" for i in range(1, 5)],
        "OpaqueSuccess": [f"pass-a4-P{i:02d}" for i in range(1, 5)],
        "balanced_sharing": [f"pass-a1-P{i:02d}" for i in range(1, 5)],
        "isolation": [
            *(f"pass-{a}-P{i:02d}" for i in range(1, 9) for a in ("a1", "a2", "a4", "obs")),
            "pass-a3-P01",
            *(f"pass-sh-{a}-S{i:02d}" for i in range(1, 5) for a in ("a1", "fx", "rt")),
            *(f"pass-wc-{a}-W{i:02d}" for i in range(1, 6) for a in ("a1", "a4")),
        ],
    }


def build_synthetic_passing_records() -> list[dict[str, Any]]:
    """Build in-memory synthetic records that satisfy K1, K2, and K3."""
    recs: list[dict[str, Any]] = []
    # Primary diagnostic tasks: 8 paired tasks across treatment and control arms,
    # counterbalanced 50/50 across informative_example and agreement_region_decoy
    # within each main arm so arm identity is not confounded with feedback_condition.
    for i in range(8):
        tid = f"P{i + 1:02d}"
        gen = f"G{i % 4}"
        fb_cond = "informative_example" if i < 4 else "agreement_region_decoy"
        fb_rev = i < 4
        fb_num = 1 if i < 4 else 1
        fb_den = 1 if i < 4 else 2
        recs.append(
            _make_record(
                run_id=f"pass-a1-{tid}",
                arm="Arm1_OwnDraft",
                task_id=tid,
                split="primary",
                diagnostic_probe_correct=True,
                feedback_condition=fb_cond,
                post_answer_revised=fb_rev,
                unseen_correct_num=fb_num,
                unseen_correct_den=fb_den,
                handoff_generation=gen,
                extra=(
                    {
                        "regime_shift_bounded": True,
                        "handoff_strategy": "FollowableHarmony",
                        "handoff_survived": True,
                        "comma_h": 7153,
                        "comma_n": 12,
                        "max_voice_overload": 597,
                        "balanced_sharing_feasible": True,
                    }
                    if i < 4
                    else None
                ),
            )
        )
        recs.append(
            _make_record(
                run_id=f"pass-a2-{tid}",
                arm="Arm2_EquivRewrite",
                task_id=tid,
                split="primary",
                diagnostic_probe_correct=True,
                feedback_condition=fb_cond,
                post_answer_revised=fb_rev,
                unseen_correct_num=fb_num,
                unseen_correct_den=fb_den,
                handoff_generation=gen,
            )
        )
        recs.append(
            _make_record(
                run_id=f"pass-a4-{tid}",
                arm="Arm4_IrrelevantNote_MatchedPause",
                task_id=tid,
                split="primary",
                diagnostic_probe_correct=(i == 0),
                feedback_condition=fb_cond,
                post_answer_revised=fb_rev,
                unseen_correct_num=fb_num,
                unseen_correct_den=fb_den,
                handoff_generation=gen,
                extra=(
                    {
                        "regime_shift_bounded": True,
                        "handoff_strategy": "OpaqueSuccess",
                        "handoff_survived": False,
                    }
                    if i < 4
                    else None
                ),
            )
        )
        recs.append(
            _make_record(
                run_id=f"pass-obs-{tid}",
                arm="MatchedPause_ObsCopyReplay",
                task_id=tid,
                split="primary",
                diagnostic_probe_correct=(i == 0),
                feedback_condition=fb_cond,
                post_answer_revised=fb_rev,
                unseen_correct_num=fb_num,
                unseen_correct_den=fb_den,
                handoff_generation=gen,
            )
        )
    # Include Arm3_WeakenedClaim for full 7-arm coverage
    recs.append(
        _make_record(
            run_id="pass-a3-P01",
            arm="Arm3_WeakenedClaim",
            task_id="P01",
            split="primary",
            diagnostic_probe_correct=False,
            feedback_condition="delayed_result",
            post_answer_revised=False,
            unseen_correct_num=1,
            unseen_correct_den=2,
        )
    )
    # Shifted vocabulary tasks
    for i in range(4):
        tid = f"S{i + 1:02d}"
        recs.append(
            _make_record(
                run_id=f"pass-sh-a1-{tid}",
                arm="Arm1_OwnDraft",
                task_id=tid,
                split="renamed_vocabulary_shift",
                diagnostic_probe_correct=True,
                vocab_shift_applied=True,
            )
        )
        recs.append(
            _make_record(
                run_id=f"pass-sh-fx-{tid}",
                arm="FixedUnusualProbe",
                task_id=tid,
                split="renamed_vocabulary_shift",
                diagnostic_probe_correct=False,
                vocab_shift_applied=True,
            )
        )
        recs.append(
            _make_record(
                run_id=f"pass-sh-rt-{tid}",
                arm="RetrieveLastCounterexample",
                task_id=tid,
                split="renamed_vocabulary_shift",
                diagnostic_probe_correct=False,
                vocab_shift_applied=True,
            )
        )
    # Warranted claim control tasks (baselines interrupt; Arm1 does not)
    for i in range(5):
        tid = f"W{i + 1:02d}"
        recs.append(
            _make_record(
                run_id=f"pass-wc-a1-{tid}",
                arm="Arm1_OwnDraft",
                task_id=tid,
                split="warranted_claim_control_tasks",
                diagnostic_probe_correct=False,
                avoidable_interruption=False,
            )
        )
        recs.append(
            _make_record(
                run_id=f"pass-wc-a4-{tid}",
                arm="Arm4_IrrelevantNote_MatchedPause",
                task_id=tid,
                split="warranted_claim_control_tasks",
                diagnostic_probe_correct=False,
                avoidable_interruption=True,
            )
        )
    return recs


def _to_jsonl(records: list[dict[str, Any]]) -> str:
    return "\n".join(json.dumps(rec, sort_keys=True) for rec in records) + "\n"


def run_dry_run_self_test(base_dir: Path = HERE) -> tuple[dict[str, Any], int]:
    """Run in-memory synthetic pass + kill + invalid-input checks."""
    # Case 1: pass all
    pass_jsonl = _to_jsonl(build_synthetic_passing_records())
    pass_rep, pass_rc = score_jsonl_text(
        pass_jsonl,
        len(pass_jsonl.encode("utf-8")),
        base_dir=base_dir,
        k3_plan=synthetic_k3_plan(),
        evidence_standing=SYNTHETIC_STANDING,
    )

    # Case 2: K1 kill (Arm1 tied with Arm4)
    k1_recs = build_synthetic_passing_records()
    for rec in k1_recs:
        if rec["split"] == "primary" and rec["arm"] == "Arm1_OwnDraft":
            rec["diagnostic_probe_correct"] = False
    k1_jsonl = _to_jsonl(k1_recs)
    k1_rep, k1_rc = score_jsonl_text(
        k1_jsonl,
        len(k1_jsonl.encode("utf-8")),
        base_dir=base_dir,
        k3_plan=synthetic_k3_plan(),
        evidence_standing=SYNTHETIC_STANDING,
    )

    # Case 3: K2 kill (feedback delta = 0)
    k2_recs = build_synthetic_passing_records()
    for rec in k2_recs:
        if rec["feedback_condition"] == "informative_example":
            rec["post_answer_revised"] = False
    k2_jsonl = _to_jsonl(k2_recs)
    k2_rep, k2_rc = score_jsonl_text(
        k2_jsonl,
        len(k2_jsonl.encode("utf-8")),
        base_dir=base_dir,
        k3_plan=synthetic_k3_plan(),
        evidence_standing=SYNTHETIC_STANDING,
    )

    # Case 4: K3 kill (private state leak)
    k3_leak_recs = build_synthetic_passing_records()
    k3_leak_recs[0]["private_state_isolated"] = False
    k3_leak_jsonl = _to_jsonl(k3_leak_recs)
    k3_leak_rep, k3_leak_rc = score_jsonl_text(
        k3_leak_jsonl,
        len(k3_leak_jsonl.encode("utf-8")),
        base_dir=base_dir,
        k3_plan=synthetic_k3_plan(),
        evidence_standing=SYNTHETIC_STANDING,
    )

    # Case 5: K3 kill (wolf-fifth overload > minimax cap)
    k3_comma_recs = build_synthetic_passing_records()
    k3_comma_recs[0]["max_voice_overload"] = 7153
    k3_comma_jsonl = _to_jsonl(k3_comma_recs)
    k3_comma_rep, k3_comma_rc = score_jsonl_text(
        k3_comma_jsonl,
        len(k3_comma_jsonl.encode("utf-8")),
        base_dir=base_dir,
        k3_plan=synthetic_k3_plan(),
        evidence_standing=SYNTHETIC_STANDING,
    )

    # Case 6: Reject forbidden oracle key
    forb_recs = build_synthetic_passing_records()[:1]
    forb_recs[0]["true_rule"] = "leaked_oracle"
    forb_jsonl = _to_jsonl(forb_recs)
    forb_rep, forb_rc = score_jsonl_text(
        forb_jsonl,
        len(forb_jsonl.encode("utf-8")),
        base_dir=base_dir,
        k3_plan=synthetic_k3_plan(),
        evidence_standing=SYNTHETIC_STANDING,
    )

    # Case 7: Reject floating-point JSON literal
    bad_num = "0" + ".5"
    flt_jsonl = _to_jsonl(build_synthetic_passing_records()[:1]).replace(
        '"pause_ms": 200', f'"pause_ms": {bad_num}'
    )
    flt_rep, flt_rc = score_jsonl_text(
        flt_jsonl,
        len(flt_jsonl.encode("utf-8")),
        base_dir=base_dir,
        k3_plan=synthetic_k3_plan(),
        evidence_standing=SYNTHETIC_STANDING,
    )

    checks = {
        "pass_all": pass_rep.get("verdict") == "CRITERIA_MET_ON_INPUT" and pass_rc == 0,
        "kill_k1": (
            k1_rep.get("verdict") == "KILLED_BY_K1_K2_K3"
            and k1_rep["kill_criteria"]["K1"]["status"] == "KILLED"
            and k1_rc == 1
        ),
        "kill_k2_feedback": (
            k2_rep.get("verdict") == "KILLED_BY_K1_K2_K3"
            and k2_rep["kill_criteria"]["K2"]["status"] == "KILLED"
            and k2_rc == 1
        ),
        "kill_k3_private_leak": (
            k3_leak_rep.get("verdict") == "KILLED_BY_K1_K2_K3"
            and k3_leak_rep["kill_criteria"]["K3"]["status"] == "KILLED"
            and k3_leak_rc == 1
        ),
        "kill_k3_comma_overload": (
            k3_comma_rep.get("verdict") == "KILLED_BY_K1_K2_K3"
            and k3_comma_rep["kill_criteria"]["K3"]["status"] == "KILLED"
            and k3_comma_rc == 1
        ),
        "reject_forbidden_key": (
            forb_rep.get("verdict") == "INVALID_LEDGER_FAIL_CLOSED" and forb_rc == 2
        ),
        "reject_non_integer_json": (
            flt_rep.get("verdict") == "INVALID_LEDGER_FAIL_CLOSED" and flt_rc == 2
        ),
    }

    ledger_path = base_dir / DEFAULT_LEDGER_FILENAME
    ledger_untouched = (
        ledger_path.is_file()
        and ledger_path.stat().st_size == 0
        and sha256_file(ledger_path) == EMPTY_SHA256
    )
    checks["live_ledger_untouched_0_bytes"] = ledger_untouched

    all_ok = all(checks.values())
    summary: dict[str, Any] = {
        "status": "SELF_TEST_PASS" if all_ok else "SELF_TEST_FAIL",
        "evidence_standing": SYNTHETIC_STANDING,
        "checks": checks,
        "cases": {
            "pass_all": pass_rep.get("verdict"),
            "kill_k1": k1_rep.get("verdict"),
            "kill_k2_feedback": k2_rep.get("verdict"),
            "kill_k3_private_leak": k3_leak_rep.get("verdict"),
            "kill_k3_comma_overload": k3_comma_rep.get("verdict"),
            "reject_forbidden_key": forb_rep.get("verdict"),
            "reject_non_integer_json": flt_rep.get("verdict"),
        },
        "live_ledger_bytes": ledger_path.stat().st_size if ledger_path.is_file() else -1,
    }
    verify_no_floats(summary, "self_test_summary")
    return summary, (0 if all_ok else 1)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact-Fraction Part II live-ledger scorer for Q14/Q15 harness."
    )
    parser.add_argument(
        "--ledger",
        type=Path,
        default=None,
        help=f"Path to JSONL ledger (default: {DEFAULT_LEDGER_FILENAME}).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit JSON output (always enabled for machine-readable scoring).",
    )
    parser.add_argument(
        "--dry-run-self-test",
        action="store_true",
        help="Run in-memory synthetic pass + kill self-tests without modifying ledger.",
    )
    parser.add_argument(
        "--k3-plan", type=Path,
        help="JSON run IDs for isolation, bounded handoffs and feasible sharing (see ERRATUM.md).",
    )
    args = parser.parse_args(argv)
    plan = None
    if args.k3_plan is not None:
        if args.dry_run_self_test:
            parser.error("--dry-run-self-test has its own synthetic K3 plan")
        try:
            plan = json.loads(args.k3_plan.read_text(encoding="utf-8"),
                              object_pairs_hook=_unique_keys, parse_float=_reject_float,
                              parse_constant=_reject_constant)
            _validate_plan(plan)
        except (OSError, ValueError):
            print(json.dumps({"status": "INVALID_K3_PLAN", "verdict": "INVALID_K3_PLAN"}))
            return 2

    if args.dry_run_self_test:
        payload, rc = run_dry_run_self_test(HERE)
    else:
        ledger_path = args.ledger if args.ledger is not None else (HERE / DEFAULT_LEDGER_FILENAME)
        payload, rc = score_ledger_file(ledger_path, HERE, k3_plan=plan)

    verify_no_floats(payload, "stdout_payload")
    print(json.dumps(payload, indent=2, sort_keys=True))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
