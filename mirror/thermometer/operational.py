"""Minimal operational thermometer for Open Mirror (一体之器 · 决断温度计).

Operationalizes:
- Receipt replay separating verified vs. unverified claims across 4 verdicts (定/缺/悖/未) × 4 walls (验/愿/闻/运)
- Observation-split probing (`FiniteLog.PrefixSplit` / `TimelyObservation.CommonOK`)
- Statement fidelity and control-matrix probes
- Exact integer deadline feasibility (`TimelyObservation.lateProbeRefutesCorrection`)
- Finite selector criterion `K(z)` + `Handoff.after` post-probe cell `K_post(z, r)` feasibility
- Empty post-image `INCONSISTENT` (`FEILI`/`悖`) with conjunctive attribution across model/channel/adapter/prior

Pure Python 3 standard library only; zero bare `assert`s; zero float literals.
Never modifies `mirror_core.py` or `action_gate.py`.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL, format_fallback_notes
from mirror.verifiers.receipt_adapters import (
    STANDING_LABELS_ZH,
    CheckedReceipt,
    load_receipts_from_bundle,
    optional_binding,
    wall_names_from_bits,
)
from mirror.verifiers.second_checker import (
    PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
    STATEMENT_FIDELITY_REVIEWED_MATCH,
    STATEMENT_FIDELITY_REVIEWED_OVERCLAIM,
    STATEMENT_FIDELITY_UNREVIEWED,
    is_independent_lean_checker,
)

DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[2]


def _require_nonneg_int(val: Any, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
        raise ValueError(f"{label} must be a non-negative int (no bool/float/str truncation)")
    return val


def _require_strict_bool(val: Any, label: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{label} must be a strict bool (no str/int/float)")
    return val


def _tagged_outcome_key(val: Any) -> tuple[Any, ...]:
    if isinstance(val, bool):
        return ("bool", val)
    if isinstance(val, int):
        return ("int", val)
    if isinstance(val, str):
        return ("str", val)
    if isinstance(val, (list, tuple)):
        return (type(val).__name__, tuple(_tagged_outcome_key(x) for x in val))
    if isinstance(val, dict):
        return (
            "dict",
            tuple(
                (str(k), _tagged_outcome_key(v))
                for k, v in sorted(val.items(), key=lambda kv: str(kv[0]))
            ),
        )
    return (type(val).__qualname__, repr(val))


def _receipt_matches_context(
    receipt: CheckedReceipt,
    *,
    expected_target: str | None = None,
    expected_claim_id: str | None = None,
    expected_scope: str | None = None,
    expected_unit: str | None = None,
    expected_window: str | None = None,
    expected_observe_keys: Sequence[str] | None = None,
    expected_claim: str | None = None,
    expected_hypotheses: Sequence[str] | None = None,
    expected_input_digest: str | None = None,
) -> bool:
    """Require explicit target/claim binding plus unit, window, and payload checks."""
    target_norm = (expected_target or "").strip()
    claim_id_norm = (expected_claim_id or "").strip()
    if (not target_norm or target_norm == "unspecified") and (
        not claim_id_norm or receipt.details.get("named_only")
    ):
        return False

    if target_norm and target_norm != "unspecified" and not receipt.matches_target(target_norm):
        return False

    if claim_id_norm and receipt.claim_id != claim_id_norm:
        return False

    if expected_scope is not None:
        scope_norm = str(expected_scope).strip()
        if scope_norm:
            r_scope = (receipt.scope or "").strip()
            d_scope = str(receipt.details.get("scope") or "").strip()
            if r_scope != scope_norm and d_scope != scope_norm:
                return False

    if expected_unit is not None:
        unit_norm = str(expected_unit).strip()
        if unit_norm and str(receipt.details.get("unit") or "").strip() != unit_norm:
            return False

    if expected_window is not None:
        win_norm = str(expected_window).strip()
        if win_norm and str(receipt.details.get("window") or "").strip() != win_norm:
            return False

    if expected_observe_keys is not None and "observe_keys" in receipt.details:
        if tuple(receipt.details["observe_keys"]) != tuple(expected_observe_keys):
            return False

    if expected_claim is not None and "claim" in receipt.details:
        if str(receipt.details["claim"]) != str(expected_claim):
            return False

    if expected_hypotheses is not None and "formal_hypotheses" in receipt.details:
        if list(receipt.details["formal_hypotheses"]) != list(expected_hypotheses):
            return False

    if expected_input_digest is not None:
        dig_norm = str(expected_input_digest).strip()
        if not dig_norm or receipt.digest_sha256 != dig_norm:
            return False

    return True


def replay_receipts(receipts: Sequence[CheckedReceipt]) -> dict[str, Any]:
    """Summarize verified vs. unverified receipts and highest honest standing."""
    verified_count = 0
    unverified_count = 0
    stale_count = 0
    mismatched_count = 0
    standings: dict[str, int] = {"LI": 0, "FEILI": 0, "QUE": 0, "WEI": 0}
    verdicts: dict[str, int] = {"DING": 0, "QUE": 0, "BEI": 0, "WEI": 0}
    walls: dict[str, int] = {"LI": 0, "YAN": 0, "YUAN": 0, "WEN": 0, "YUN": 0}
    by_trust: dict[str, int] = {}

    for rec in receipts:
        if rec.verified and not rec.stale and not rec.mismatched:
            verified_count += 1
        else:
            unverified_count += 1
        if rec.stale:
            stale_count += 1
        if rec.mismatched:
            mismatched_count += 1
        if rec.standing in standings:
            standings[rec.standing] += 1
        if rec.verdict in verdicts:
            verdicts[rec.verdict] += 1
        for wall_name in wall_names_from_bits(rec.wall_bits):
            if wall_name in walls:
                walls[wall_name] += 1
        by_trust[rec.trust_level] = by_trust.get(rec.trust_level, 0) + 1

    return {
        "total": len(receipts),
        "verified_count": verified_count,
        "unverified_count": unverified_count,
        "stale_count": stale_count,
        "mismatched_count": mismatched_count,
        "standings": standings,
        "verdicts": verdicts,
        "walls": walls,
        "by_trust_level": by_trust,
        "receipts": [r.to_dict() for r in receipts],
    }


def probe_observation_split(
    rows: Sequence[dict[str, Any]],
    observe_keys: Sequence[str],
    outcome_key: str,
    *,
    exhaustive: bool = False,
    receipts: Sequence[CheckedReceipt] = (),
    expected_target: str | None = None,
    expected_claim_id: str | None = None,
    expected_scope: str | None = None,
    expected_unit: str | None = None,
    expected_window: str | None = None,
) -> dict[str, Any]:
    """Group records by visible observation keys and check outcome consistency.

    `EXACT_ON_DECLARED_CLASS` is NEVER granted from a caller boolean flag alone; it requires
    `exhaustive=True` (strict bool), zero unresolved rows, non-empty groups, AND at least one
    verified `LI` receipt bound to the declared target/claim/unit/window.
    """
    exhaustive_bool = _require_strict_bool(exhaustive, "exhaustive")
    seen: dict[tuple[Any, ...], tuple[Any, dict[str, Any]]] = {}
    unresolved = 0
    resolved = 0

    for row in rows:
        obs_tuple = tuple(row.get(k) for k in observe_keys)
        val = row.get(outcome_key)
        if val is None or any(row.get(k) is None for k in observe_keys):
            unresolved += 1
            continue
        resolved += 1
        if obs_tuple in seen:
            prev_val, prev_row = seen[obs_tuple]
            if prev_val != val:
                return {
                    "verdict": "SPLIT",
                    "standing": "QUE",
                    "observation_keys": list(observe_keys),
                    "outcome_key": outcome_key,
                    "shared_observation": list(obs_tuple),
                    "witness_a": prev_row,
                    "witness_b": row,
                    "resolved_rows": resolved,
                    "unresolved_rows": unresolved,
                }
        else:
            seen[obs_tuple] = (val, row)

    matching_receipts = [
        r
        for r in receipts
        if r.verified
        and not r.stale
        and not r.mismatched
        # Lean proofs, prose reviews and dual-WASM proposals do not verify these rows.
        and r.trust_level != "INDEPENDENT_DUAL_KERNEL"
        and "statement_fidelity_status" not in r.details
        and _receipt_matches_context(
            r,
            expected_target=expected_target,
            expected_claim_id=expected_claim_id,
            expected_scope=expected_scope,
            expected_unit=expected_unit,
            expected_window=expected_window,
            expected_observe_keys=observe_keys,
        )
    ]

    if any(r.standing == "FEILI" for r in matching_receipts):
        return {
            "verdict": "REFUTED_BY_RECEIPT",
            "standing": "FEILI",
            "observation_keys": list(observe_keys),
            "outcome_key": outcome_key,
            "groups_checked": len(seen),
            "resolved_rows": resolved,
            "unresolved_rows": unresolved,
        }

    has_verified_receipt = any(
        r.standing == "LI"
        and r.trust_level in ("EMPIRICAL_EXTERNAL", "SINGLE_KERNEL_CHECKED")
        for r in matching_receipts
    )

    if exhaustive_bool and has_verified_receipt and unresolved == 0 and seen:
        return {
            "verdict": "EXACT_ON_DECLARED_CLASS",
            "standing": "LI",
            "observation_keys": list(observe_keys),
            "outcome_key": outcome_key,
            "groups_checked": len(seen),
            "resolved_rows": resolved,
            "unresolved_rows": unresolved,
        }

    return {
        "verdict": "UNMAPPED_YET",
        "standing": "WEI",
        "observation_keys": list(observe_keys),
        "outcome_key": outcome_key,
        "groups_checked": len(seen),
        "resolved_rows": resolved,
        "unresolved_rows": unresolved,
    }


def probe_statement_fidelity(
    declared_claim: str,
    formal_hypotheses: Sequence[str],
    theorem_target: str,
    independent_checker: str | None = None,
    *,
    independent_receipt_verified: bool = False,
    receipts: Sequence[CheckedReceipt] | None = None,
    expected_claim_id: str | None = None,
    expected_scope: str | None = None,
    expected_unit: str | None = None,
    expected_window: str | None = None,
    expected_input_digest: str | None = None,
) -> dict[str, Any]:
    """Compare natural-language scope against explicit formal hypotheses and bound dual-kernel receipts.

    Strictly follows `CHECKER-FEASIBILITY.md`: `leanchecker`, `lean`, `self`, unverified
    names, raw boolean flags without a bound `CheckedReceipt`, or receipts for other targets
    never qualify as dual-independent verification. A Lean proof is reported
    independently of any review of the sentence against the declaration header.
    The review binds the entire header. The supplied hypothesis labels are
    caller annotations, not a parsed or checked list of its premises.
    """
    _require_strict_bool(independent_receipt_verified, "independent_receipt_verified")
    universal_cues = ("all ", "every ", "universal", "always ", "necessarily", "一切", "必然", "所有")
    lowered = declared_claim.lower()
    claims_universal = any(cue in lowered or cue in declared_claim for cue in universal_cues)
    has_supplied_premises = len(formal_hypotheses) > 0
    lean_proof = False
    reviews: set[str] = set()
    refuted_by_receipt = False
    for r in receipts or ():
        if r.stale or not _receipt_matches_context(
            r,
            expected_target=theorem_target,
            expected_claim_id=expected_claim_id,
            expected_scope=expected_scope,
            expected_unit=expected_unit,
            expected_window=expected_window,
            expected_claim=declared_claim,
            expected_hypotheses=formal_hypotheses,
            expected_input_digest=expected_input_digest,
        ):
            continue
        if r.trust_level != "INDEPENDENT_DUAL_KERNEL":
            if r.verified and not r.mismatched and r.standing == "FEILI":
                refuted_by_receipt = True
            continue
        # A dual-WASM proposal receipt cannot stand in for a Lean proof.
        if not is_independent_lean_checker(r.checker) or not r.digest_sha256:
            continue
        # A rejected review can mark the combined receipt mismatched while
        # leaving its independently checked proof intact.
        if r.details.get("proof_object_status") != PROOF_OBJECT_DUAL_KERNEL_VERIFIED:
            if r.verified and not r.mismatched:  # proof-only legacy API
                lean_proof = True
            continue
        lean_proof = True
        if not r.matches_reviewed_sentence(theorem_target, declared_claim):
            continue
        fidelity = r.details.get("statement_fidelity_status")
        if fidelity == STATEMENT_FIDELITY_REVIEWED_OVERCLAIM:
            refuted_by_receipt = True
        elif (r.verified and not r.mismatched and r.standing == "LI"
              and r.details.get("blocks_irreversible_action") is False
              and fidelity == STATEMENT_FIDELITY_REVIEWED_MATCH):
            reviews.add(fidelity)
        else:
            reviews.add(STATEMENT_FIDELITY_UNREVIEWED)

    dual_independent = is_independent_lean_checker(independent_checker) and lean_proof
    if refuted_by_receipt:
        status = "REFUTED_BY_RECEIPT"
        standing = "FEILI"
    elif has_supplied_premises and dual_independent and reviews == {STATEMENT_FIDELITY_REVIEWED_MATCH}:
        status = "PREMISE_SCOPED"
        standing = "LI"
    elif claims_universal and has_supplied_premises:
        # Fail closed: unreviewed, ambiguous, blocked, or mismatched review receipts
        # must never downgrade a universal claim with supplied premises from FEILI to WEI.
        status = "PREMISE_NARROWING_REQUIRED"
        standing = "FEILI"
    elif has_supplied_premises and dual_independent:
        status = STATEMENT_FIDELITY_UNREVIEWED
        standing = "WEI"
    elif has_supplied_premises:
        status = "SINGLE_KERNEL_SCOPE_OPEN"
        standing = "WEI"
    else:
        status = "UNMAPPED_YET"
        standing = "WEI"

    return {
        "status": status,
        "standing": standing,
        "theorem_target": theorem_target,
        "hypothesis_count": len(formal_hypotheses),
        "formal_hypotheses": list(formal_hypotheses),
        "independent_checker": independent_checker or "none",
        "dual_independent_verified": dual_independent,
    }


def probe_control_matrix(
    expected_cells: Sequence[str],
    observed_cells: Sequence[str],
    unsupported_attributions: Sequence[str] = (),
) -> dict[str, Any]:
    """Check whether required factorial / control arms actually ran cleanly."""
    observed_set = set(observed_cells)
    missing = [cell for cell in expected_cells if cell not in observed_set]
    confounded = list(unsupported_attributions)
    if missing or confounded:
        return {
            "status": "MISSING_CONTROLS_OR_CONFOUNDED",
            "standing": "QUE" if missing else "FEILI",
            "missing_cells": missing,
            "unsupported_attributions": confounded,
            "keep_descriptive_only": True,
        }
    return {
        "status": "MATRIX_COMPLETE",
        "standing": "LI",
        "missing_cells": [],
        "unsupported_attributions": [],
        "keep_descriptive_only": False,
    }


def compute_deadline(
    horizon_s: int,
    probe_delay_s: int,
    review_s: int,
    act_s: int,
    margin_s: int = 0,
) -> dict[str, Any]:
    """Compute exact remaining slack & latest probe START time before an irreversible deadline.

    `latest_probe_start_s = horizon_s - (probe_delay_s + review_s + act_s + margin_s)` (= `slack_s`).
    `latest_probe_completion_s = horizon_s - (review_s + act_s + margin_s)`.
    """
    h_s = _require_nonneg_int(horizon_s, "horizon_s")
    p_s = _require_nonneg_int(probe_delay_s, "probe_delay_s")
    r_s = _require_nonneg_int(review_s, "review_s")
    a_s = _require_nonneg_int(act_s, "act_s")
    m_s = _require_nonneg_int(margin_s, "margin_s")

    downstream_s = r_s + a_s + m_s
    required_s = p_s + downstream_s
    slack_s = h_s - required_s
    timely = slack_s >= 0
    latest_probe_start_s = h_s - required_s
    latest_probe_completion_s = h_s - downstream_s
    used_ratio = Fraction(required_s, h_s) if h_s > 0 else Fraction(0, 1)

    return {
        "status": "TIMELY" if timely else "EXPIRED",
        "standing": "LI" if timely else "FEILI",
        "timely": timely,
        "horizon_s": h_s,
        "required_s": required_s,
        "slack_s": slack_s,
        "latest_probe_start_s": latest_probe_start_s,
        "latest_probe_completion_s": latest_probe_completion_s,
        "budget_ratio": f"{used_ratio.numerator}/{used_ratio.denominator}",
    }


CONJUNCTIVE_EMPTY_IMAGE_ATTRIBUTION = ("model", "channel", "adapter", "prior")


def _normalize_post_states(raw_post: Any, label: str) -> list[str]:
    """Normalize a post-probe state or sequence of post-probe states to list[str]."""
    if raw_post is None:
        return []
    if isinstance(raw_post, str):
        return [raw_post] if raw_post else []
    if isinstance(raw_post, (list, tuple, set, frozenset)):
        out: list[str] = []
        for item in raw_post:
            if item is None:
                continue
            if isinstance(item, bool):
                raise ValueError(f"{label} post-state cannot be a bool")
            s = str(item)
            if s:
                out.append(s)
        return out
    if isinstance(raw_post, bool):
        raise ValueError(f"{label} post-state cannot be a bool")
    if isinstance(raw_post, int):
        return [str(raw_post)]
    raise ValueError(f"{label} must be a state string or sequence of state strings")


def _add_subcell_posts(
    subcells: dict[tuple[Any, ...], tuple[Any, list[str]]],
    r_val: Any,
    posts: Sequence[str],
) -> None:
    if not posts:
        return
    r_tag = _tagged_outcome_key(r_val)
    if r_tag not in subcells:
        subcells[r_tag] = (r_val, [])
    subcells[r_tag][1].extend(posts)


def _lookup_entry_outcome(
    st: str,
    row: dict[str, Any],
    probe_out_key: str | None,
    probe_outcomes_by_state: dict[str, Any] | None,
) -> tuple[bool, Any]:
    if probe_outcomes_by_state is not None:
        if st not in probe_outcomes_by_state or probe_outcomes_by_state[st] is None:
            return (False, None)
        return (True, probe_outcomes_by_state[st])
    if probe_out_key is not None:
        if probe_out_key not in row or row[probe_out_key] is None:
            return (False, None)
        return (True, row[probe_out_key])
    return (False, None)


def _resolve_post_probe_branches(
    entries: list[tuple[str, dict[str, Any]]],
    unique_states: list[str],
    *,
    probe_out_key: str | None,
    probe_outcomes_by_state: dict[str, Any] | None,
    effective_after: Any,
    perturbs_declared: bool,
    reports_domain: Sequence[Any] | None,
    observed_report: Any,
) -> tuple[str, dict[tuple[Any, ...], tuple[Any, list[str]]], list[Any]]:
    """Resolve occupied post-probe state images `B'_r` under `Handoff.after` or read-only `s' = s`.

    Returns `(status, subcells, empty_reports)` where `status` is one of:
    `"OK"`, `"MISSING_TRANSITION"`, `"MISSING_PROBE_OUT"`, `"INCONSISTENT"`.
    """
    subcells: dict[tuple[Any, ...], tuple[Any, list[str]]] = {}
    observed_tag = _tagged_outcome_key(observed_report) if observed_report is not None else None
    allowed_tags = (
        {_tagged_outcome_key(x) for x in reports_domain}
        if reports_domain is not None
        else None
    )

    if effective_after is None:
        if perturbs_declared:
            return ("MISSING_TRANSITION", {}, [])
        for st, row in entries:
            ok_r, r_val = _lookup_entry_outcome(st, row, probe_out_key, probe_outcomes_by_state)
            if not ok_r:
                return ("MISSING_PROBE_OUT", {}, [])
            _add_subcell_posts(subcells, r_val, [st])
        if observed_tag is not None and observed_tag not in subcells:
            return ("INCONSISTENT", {}, [observed_report])
        if not subcells:
            return ("MISSING_PROBE_OUT", {}, [])
        return ("OK", subcells, [])

    observed_has_post = False
    emitted_reports: dict[tuple[Any, ...], Any] = {}

    if callable(effective_after):
        if reports_domain is not None:
            for r_val in reports_domain:
                r_tag = _tagged_outcome_key(r_val)
                for st in unique_states:
                    posts = _normalize_post_states(effective_after(st, r_val), "handoff_after")
                    if posts:
                        _add_subcell_posts(subcells, r_val, posts)
                        if observed_tag is not None and r_tag == observed_tag:
                            observed_has_post = True
        if probe_outcomes_by_state is not None or probe_out_key is not None:
            for st, row in entries:
                ok_r, r_val = _lookup_entry_outcome(st, row, probe_out_key, probe_outcomes_by_state)
                if not ok_r:
                    if reports_domain is None:
                        return ("MISSING_PROBE_OUT", {}, [])
                    continue
                r_tag = _tagged_outcome_key(r_val)
                if allowed_tags is not None and r_tag not in allowed_tags:
                    emitted_reports[r_tag] = r_val
                    continue
                emitted_reports[r_tag] = r_val
                posts = _normalize_post_states(effective_after(st, r_val), "handoff_after")
                if posts:
                    _add_subcell_posts(subcells, r_val, posts)
                    if observed_tag is not None and r_tag == observed_tag:
                        observed_has_post = True
        elif reports_domain is None:
            return ("MISSING_PROBE_OUT", {}, [])

        if observed_report is not None and not observed_has_post:
            for st in unique_states:
                if _normalize_post_states(effective_after(st, observed_report), "handoff_after"):
                    observed_has_post = True
                    break
            if not observed_has_post:
                return ("INCONSISTENT", {}, [observed_report])

        empty_emitted = [rv for rt, rv in emitted_reports.items() if rt not in subcells]
        if empty_emitted:
            return ("INCONSISTENT", {}, empty_emitted)
        if not subcells:
            return ("INCONSISTENT", {}, list(reports_domain) if reports_domain is not None else [])
        return ("OK", subcells, [])

    if not isinstance(effective_after, dict):
        raise ValueError("handoff_after / post_probe_states_by_state must be a dict or callable")

    is_tuple_keyed = any(isinstance(k, tuple) and len(k) == 2 for k in effective_after)
    if is_tuple_keyed:
        by_state: dict[str, list[tuple[Any, list[str]]]] = {}
        for key, raw_post in effective_after.items():
            if not isinstance(key, tuple) or len(key) != 2:
                raise ValueError("tuple-keyed handoff_after keys must all be (state, report) pairs")
            k_st, k_r = key
            posts = _normalize_post_states(raw_post, "handoff_after")
            by_state.setdefault(str(k_st), []).append((k_r, posts))

        for st in unique_states:
            for k_r, posts in by_state.get(st, ()):
                r_tag = _tagged_outcome_key(k_r)
                if allowed_tags is not None and r_tag not in allowed_tags:
                    continue
                if posts:
                    _add_subcell_posts(subcells, k_r, posts)
                    if observed_tag is not None and r_tag == observed_tag:
                        observed_has_post = True

        if probe_outcomes_by_state is not None or probe_out_key is not None:
            for st, row in entries:
                ok_r, r_val = _lookup_entry_outcome(st, row, probe_out_key, probe_outcomes_by_state)
                if not ok_r:
                    if st not in by_state:
                        return ("MISSING_PROBE_OUT", {}, [])
                    continue
                emitted_reports[_tagged_outcome_key(r_val)] = r_val
        elif any(st not in by_state for st in unique_states) and observed_report is None:
            return ("MISSING_PROBE_OUT", {}, [])
    else:
        for st in unique_states:
            if st not in effective_after:
                continue
            entry = effective_after[st]
            if isinstance(entry, dict):
                for k_r, raw_post in entry.items():
                    r_tag = _tagged_outcome_key(k_r)
                    if allowed_tags is not None and r_tag not in allowed_tags:
                        continue
                    posts = _normalize_post_states(raw_post, "handoff_after")
                    if posts:
                        _add_subcell_posts(subcells, k_r, posts)
                        if observed_tag is not None and r_tag == observed_tag:
                            observed_has_post = True
            else:
                posts = _normalize_post_states(entry, "post_probe_states_by_state")
                if probe_outcomes_by_state is None and probe_out_key is None:
                    return ("MISSING_PROBE_OUT", {}, [])
                for e_st, e_row in entries:
                    if e_st != st:
                        continue
                    ok_r, r_val = _lookup_entry_outcome(e_st, e_row, probe_out_key, probe_outcomes_by_state)
                    if not ok_r:
                        return ("MISSING_PROBE_OUT", {}, [])
                    r_tag = _tagged_outcome_key(r_val)
                    emitted_reports[r_tag] = r_val
                    if allowed_tags is not None and r_tag not in allowed_tags:
                        continue
                    if posts:
                        _add_subcell_posts(subcells, r_val, posts)
                        if observed_tag is not None and r_tag == observed_tag:
                            observed_has_post = True

        if probe_outcomes_by_state is not None or probe_out_key is not None:
            for st, row in entries:
                ok_r, r_val = _lookup_entry_outcome(st, row, probe_out_key, probe_outcomes_by_state)
                if ok_r:
                    emitted_reports[_tagged_outcome_key(r_val)] = r_val
                elif st not in effective_after and observed_report is None:
                    return ("MISSING_PROBE_OUT", {}, [])
        elif any(st not in effective_after for st in unique_states) and observed_report is None:
            return ("MISSING_PROBE_OUT", {}, [])

        if any(st not in effective_after for st in unique_states) and observed_report is None and not emitted_reports:
            return ("MISSING_PROBE_OUT", {}, [])

    if observed_report is not None and not observed_has_post:
        return ("INCONSISTENT", {}, [observed_report])

    empty_emitted = [rv for rt, rv in emitted_reports.items() if rt not in subcells]
    if empty_emitted:
        return ("INCONSISTENT", {}, empty_emitted)
    if not subcells:
        return ("INCONSISTENT", {}, [observed_report] if observed_report is not None else [])
    return ("OK", subcells, [])


def _action_intersection(
    states: Sequence[str],
    actions: Mapping[str, Sequence[str] | None],
) -> tuple[list[str] | None, dict[str, Any]]:
    """Check the supplied lists only. None means an unknown intersection, [] a proven empty one."""
    known: dict[str, set[str]] = {}
    missing: list[str] = []
    first: list[str] = []
    for state in states:
        options = actions.get(state)
        if options is None:
            missing.append(state)
            continue
        if (
            isinstance(options, (str, bytes))
            or not isinstance(options, Sequence)
            or any(not isinstance(action, str) for action in options)
        ):
            raise ValueError(f"ok_actions_by_state[{state}] must be a list of actions")
        if not known:
            first = list(options)
        known[state] = set(options)

    evidence: dict[str, Any] = {}
    if missing:
        evidence["missing_action_states"] = missing
    empty = [st for st, options in known.items() if not options]
    if empty:
        evidence["empty_action_states"] = empty
        return [], evidence
    if not known:
        return None, evidence
    common = set.intersection(*known.values())
    if common:
        # Preserve the original tie break: first action in the first state's supplied order.
        return (None if missing else [a for a in first if a in common]), evidence

    # Even if more rows are pending, these known rows already rule out a common action.
    evidence["rejected_by"] = {
        a: next(st for st, options in known.items() if a not in options)
        for a in sorted(set.union(*known.values()))
    }
    return [], evidence


def select_common_fallback(
    rows: Sequence[dict[str, Any]],
    observe_keys: Sequence[str] | str,
    state_key: str,
    ok_actions_by_state: Mapping[str, Sequence[str] | None],
    fallback_action: str | None = None,
    *,
    probe_spec: dict[str, Any] | None = None,
    probe_out_key: str | None = None,
    probe_outcomes_by_state: dict[str, Any] | None = None,
    post_probe_states_by_state: dict[str, Any] | None = None,
    handoff_after: Any = None,
    observed_report: Any = None,
) -> dict[str, Any]:
    """Operationalize Dao.Alignment.Theory.TimelyObservation K(z) and `Handoff.after` K_post(z, r).

    1. Uses the FULL `observe_keys` tuple cleanly. Fails closed on incomplete rows (never drops them).
    2. For each observation cell `z`, computes `K(z) = intersect_{s in Cell(z)} OK(s)`.
       If `K(z)` is nonempty (and feasible under any provided timing/agency constraints, with no
       contradictory `observed_report`), selects deterministic common action (preferring
       `fallback_action` if in `K(z)`).
    3. If `K(z)` is empty, requires strict bool `probe_safe`, checks `Handoff.after` post-probe
       state transitions across EVERY occupied branch (`B'_r != empty` -> common `TimelyOK_post`
       selector on `B'_r`), fails closed on missing transition maps for perturbing probes (`OPEN`),
       returns explicit `INCONSISTENT` (`FEILI`/`悖` with conjunctive attribution across
       model/channel/adapter/prior) whenever an observed or emitted report has empty post-image
       `B'_{o_obs} == empty`, and preserves full `s' = s` behavior for pure read-only probes.
    4. An absent or null action list leaves the choice pending unless known rows already
       exclude all choices. An explicit [] rules out any action in that state alone.
       An empty list takes priority within its cell. `any_conflict` reports a joint
       conflict in a cell without an explicitly empty pre-probe list.
       Only a verified direct choice populates `selected_action`.
    """
    obs_list = [observe_keys] if isinstance(observe_keys, str) else list(observe_keys)
    if not obs_list:
        raise ValueError("observe_keys must be non-empty")

    cells: dict[tuple[Any, ...], list[tuple[str, dict[str, Any]]]] = {}
    incomplete_rows = 0
    for row in rows:
        obs_vals = tuple(row.get(k) for k in obs_list)
        st = row.get(state_key)
        if st is None or any(v is None for v in obs_vals):
            incomplete_rows += 1
            continue
        cells.setdefault(obs_vals, []).append((str(st), row))

    if incomplete_rows > 0:
        return {
            "overall": "INCOMPLETE_OBSERVATION_OR_STATE",
            "standing": "WEI",
            "any_conflict": False,
            "incomplete_rows": incomplete_rows,
            "cells": [],
        }
    if not cells:
        return {
            "overall": "UNMAPPED_YET",
            "standing": "WEI",
            "any_conflict": False,
            "incomplete_rows": 0,
            "cells": [],
        }

    # Validate strict bools upfront if probe_spec provides them, even when K(z) is nonempty.
    effective_after: Any = handoff_after
    if effective_after is None:
        effective_after = post_probe_states_by_state
    if effective_after is None and probe_spec is not None:
        for after_key in ("handoff_after", "post_probe_states_by_state", "post_probe_states", "post_state"):
            if probe_spec.get(after_key) is not None:
                effective_after = probe_spec[after_key]
                break

    effective_observed_report = observed_report
    if effective_observed_report is None and probe_spec is not None:
        for obs_rep_key in ("observed_report", "o_obs", "observed_probe_report"):
            if probe_spec.get(obs_rep_key) is not None:
                effective_observed_report = probe_spec[obs_rep_key]
                break

    reports_domain: Sequence[Any] | None = None
    if probe_spec is not None:
        if probe_spec.get("reports") is not None:
            reports_domain = probe_spec["reports"]
        elif probe_spec.get("possible_reports") is not None:
            reports_domain = probe_spec["possible_reports"]

    perturbs_declared = effective_after is not None
    if probe_spec is not None:
        if "probe_safe" in probe_spec:
            _require_strict_bool(probe_spec["probe_safe"], "probe_safe")
        has_perturbs_flag = "perturbs_state" in probe_spec
        perturbs_flag = (
            _require_strict_bool(probe_spec["perturbs_state"], "perturbs_state")
            if has_perturbs_flag
            else False
        )
        has_read_only_flag = "read_only" in probe_spec
        read_only_flag = (
            _require_strict_bool(probe_spec["read_only"], "read_only")
            if has_read_only_flag
            else True
        )
        if has_perturbs_flag and has_read_only_flag and perturbs_flag and read_only_flag:
            raise ValueError("probe_spec cannot set both perturbs_state=True and read_only=True")
        if perturbs_flag or not read_only_flag or probe_spec.get("state_delta") is not None:
            perturbs_declared = True

    def _resolve_nonneg_metric(spec_val: Any, key: str | None, label: str) -> tuple[bool, int]:
        if spec_val is None:
            return (False, 0)
        if isinstance(spec_val, dict):
            if key is None or key not in spec_val or spec_val[key] is None:
                return (False, 0)
            return (True, _require_nonneg_int(spec_val[key], f"{label}[{key}]"))
        return (True, _require_nonneg_int(spec_val, label))

    supplied = {st: options for st, options in ok_actions_by_state.items() if options is not None}
    per_cell: list[dict[str, Any]] = []
    any_conflict = False
    all_common_resolved = True

    for obs_tuple, entries in cells.items():
        unique_states = sorted({st for st, _ in entries})
        k_z, evidence = _action_intersection(unique_states, supplied)
        cell = {
            "observation": list(obs_tuple),
            "states": unique_states,
            "common_ok": k_z,
            "selected_action": None,
            "fallback_candidate": fallback_action,
            **evidence,
        }
        if k_z is None or k_z:
            # If an observed probe report was explicitly supplied, verify its post-image is non-empty.
            if effective_observed_report is not None:
                obs_status, _, obs_empty = _resolve_post_probe_branches(
                    entries,
                    unique_states,
                    probe_out_key=probe_out_key,
                    probe_outcomes_by_state=probe_outcomes_by_state,
                    effective_after=effective_after,
                    perturbs_declared=perturbs_declared,
                    reports_domain=reports_domain,
                    observed_report=effective_observed_report,
                )
                if obs_status == "INCONSISTENT":
                    all_common_resolved = False
                    per_cell.append(
                        {
                            **cell,
                            "common_ok": None if k_z is None else [],
                            "mode": "INCONSISTENT_EMPTY_POST_IMAGE",
                            "inconsistent_reports": obs_empty,
                            "post_image_states": [],
                            "standing": "FEILI",
                            "standing_zh": STANDING_LABELS_ZH["FEILI"],
                            "verdict_wen": "悖",
                            "blocks_downstream": True,
                            "attribution_mode": "CONJUNCTIVE",
                            "conjunctive_attribution": list(CONJUNCTIVE_EMPTY_IMAGE_ATTRIBUTION),
                            "single_factor_physics_blame": False,
                        }
                    )
                    continue

            if k_z is None:
                all_common_resolved = False
                per_cell.append({**cell, "mode": "MISSING_OK_ACTIONS"})
                continue

            # If timing/agency limits are supplied alongside K(z), verify feasibility without probe delay.
            k_z_missing_metric = False
            k_z_had_late = False
            k_z_had_poor = False
            k_z_feasible = list(k_z)
            if probe_spec is not None and any(
                probe_spec.get(k) is not None
                for k in ("deadline", "agency", "action_time", "action_cost")
            ):
                deadline_cfg = probe_spec.get("deadline")
                agency_cfg = probe_spec.get("agency")
                action_time_cfg = probe_spec.get("action_time")
                action_cost_cfg = probe_spec.get("action_cost")
                feasible_actions: list[str] = []
                for act in k_z:
                    act_ok = True
                    for st in unique_states:
                        ok_d, st_deadline = _resolve_nonneg_metric(deadline_cfg, st, "deadline")
                        ok_ag, st_agency = _resolve_nonneg_metric(agency_cfg, st, "agency")
                        ok_t, a_t = _resolve_nonneg_metric(action_time_cfg, act, "action_time")
                        ok_c, a_c = _resolve_nonneg_metric(action_cost_cfg, act, "action_cost")
                        if not (ok_d and ok_ag and ok_t and ok_c):
                            k_z_missing_metric = True
                            act_ok = False
                            break
                        if a_t > st_deadline:
                            k_z_had_late = True
                            act_ok = False
                            break
                        if a_c > st_agency:
                            k_z_had_poor = True
                            act_ok = False
                            break
                    if k_z_missing_metric:
                        break
                    if act_ok:
                        feasible_actions.append(act)
                k_z_feasible = feasible_actions

            if k_z_missing_metric:
                all_common_resolved = False
                per_cell.append({**cell, "mode": "MISSING_PROBE_METRIC"})
                continue
            if k_z_feasible:
                chosen = (
                    fallback_action
                    if (fallback_action is not None and fallback_action in k_z_feasible)
                    else k_z_feasible[0]
                )
                per_cell.append({
                    **cell,
                    "common_ok": k_z_feasible,
                    "selected_action": chosen,
                    "mode": "COMMON_FALLBACK_NO_PROBE",
                })
                continue
            all_common_resolved = False
            per_cell.append({
                **cell,
                "common_ok": [],
                "mode": "LATE_PROBE_OBSTRUCTED" if k_z_had_late else (
                    "AGENCY_SHORTFALL_OBSTRUCTED" if k_z_had_poor else "INDECISIVE_PROBE_OBSTRUCTED"
                ),
            })
            continue

        any_conflict |= "rejected_by" in evidence
        all_common_resolved = False
        if probe_spec is None:
            mode = "NO_ACTION_IN_STATE" if "empty_action_states" in evidence else "CONFLICT_OPEN_LOCUS_PROBE_NEEDED"
            per_cell.append({**cell, "mode": mode})
            continue

        # Even an empty initial menu can be repaired by a state-changing intervention.
        if "probe_safe" not in probe_spec:
            per_cell.append({**cell, "mode": "MISSING_PROBE_SAFETY"})
            continue
        if not probe_spec["probe_safe"]:  # Strict bool checked before partitioning.
            per_cell.append({**cell, "mode": "UNSAFE_PROBE_OBSTRUCTED"})
            continue

        if perturbs_declared and effective_after is None:
            per_cell.append({**cell, "mode": "PERTURBING_PROBE_TRANSITION_MISSING"})
            continue

        # Partition occupied post-probe states B'_r across Cell(z) using `Handoff.after` or `s' = s`.
        branch_status, subcells, empty_reports = _resolve_post_probe_branches(
            entries,
            unique_states,
            probe_out_key=probe_out_key,
            probe_outcomes_by_state=probe_outcomes_by_state,
            effective_after=effective_after,
            perturbs_declared=perturbs_declared,
            reports_domain=reports_domain,
            observed_report=effective_observed_report,
        )
        if branch_status == "INCONSISTENT":
            per_cell.append(
                {
                    **cell,
                    "mode": "INCONSISTENT_EMPTY_POST_IMAGE",
                    "inconsistent_reports": empty_reports,
                    "post_image_states": [],
                    "standing": "FEILI",
                    "standing_zh": STANDING_LABELS_ZH["FEILI"],
                    "verdict_wen": "悖",
                    "blocks_downstream": True,
                    "attribution_mode": "CONJUNCTIVE",
                    "conjunctive_attribution": list(CONJUNCTIVE_EMPTY_IMAGE_ATTRIBUTION),
                    "single_factor_physics_blame": False,
                }
            )
            continue
        if branch_status == "MISSING_TRANSITION":
            per_cell.append({**cell, "mode": "PERTURBING_PROBE_TRANSITION_MISSING"})
            continue
        if branch_status != "OK" or not subcells:
            per_cell.append({**cell, "mode": "CONFLICT_OPEN_LOCUS_PROBE_OUT_MISSING"})
            continue

        # Check every occupied report before selecting a policy. Keep the actual report
        # (including its type) and any independent witnesses alongside unfinished lists.
        branches = []
        issues = []
        str_counts: dict[str, int] = {}
        for report, post_states in subcells.values():
            uniq_post = sorted(set(post_states))
            raw_common, post_evidence = _action_intersection(uniq_post, supplied)
            if post_evidence:
                issues.append({"report": report, **post_evidence})
            branches.append((report, uniq_post, raw_common))
            key = str(report)
            str_counts[key] = str_counts.get(key, 0) + 1

        if issues:
            cell["post_probe_issues"] = issues
            if any("empty_action_states" in issue for issue in issues):
                per_cell.append({**cell, "mode": "POST_PROBE_DEAD_END_OBSTRUCTED"})
                continue
            if any("missing_action_states" in issue for issue in issues):
                mode = (
                    "INDECISIVE_PROBE_OBSTRUCTED" if any("rejected_by" in issue for issue in issues)
                    else "MISSING_POST_PROBE_OK_ACTIONS"
                )
                per_cell.append({**cell, "mode": mode})
                continue

        raw_p_delay = probe_spec.get("probe_delay")
        raw_p_cost = probe_spec.get("probe_cost")
        if raw_p_delay is None or raw_p_cost is None:
            per_cell.append({**cell, "mode": "MISSING_PROBE_METRIC"})
            continue
        p_delay = _require_nonneg_int(raw_p_delay, "probe_delay")
        p_cost = _require_nonneg_int(raw_p_cost, "probe_cost")
        deadline_cfg = probe_spec.get("deadline")
        agency_cfg = probe_spec.get("agency")
        action_time_cfg = probe_spec.get("action_time")
        action_cost_cfg = probe_spec.get("action_cost")

        # Verify nonempty TimelyOK_post(s') common action in EVERY occupied post-probe cell B'_r
        choices: list[str] = []
        mode_failure: str | None = None
        for r_val, uniq_post, raw_sub_common in branches:
            timely_ok_sets: list[set[str]] = []
            had_late = False
            had_poor = False
            missing_metric = False
            for post_st in uniq_post:
                ok_d, st_deadline = _resolve_nonneg_metric(deadline_cfg, post_st, "deadline")
                ok_ag, st_agency = _resolve_nonneg_metric(agency_cfg, post_st, "agency")
                if not (ok_d and ok_ag):
                    missing_metric = True
                    break
                ok_here: set[str] = set()
                for act in supplied[post_st]:
                    ok_t, a_t = _resolve_nonneg_metric(action_time_cfg, act, "action_time")
                    ok_c, a_c = _resolve_nonneg_metric(action_cost_cfg, act, "action_cost")
                    if not (ok_t and ok_c):
                        missing_metric = True
                        break
                    if p_delay + a_t > st_deadline:
                        had_late = True
                        continue
                    if p_cost + a_c > st_agency:
                        had_poor = True
                        continue
                    ok_here.add(act)
                if missing_metric:
                    break
                timely_ok_sets.append(ok_here)

            if missing_metric:
                mode_failure = "MISSING_PROBE_METRIC"
                break

            common_post = set.intersection(*timely_ok_sets) if timely_ok_sets else set()
            if not common_post:
                if (any(not s for s in timely_ok_sets) or raw_sub_common) and had_late:
                    mode_failure = "LATE_PROBE_OBSTRUCTED"
                elif (any(not s for s in timely_ok_sets) or raw_sub_common) and had_poor:
                    mode_failure = "AGENCY_SHORTFALL_OBSTRUCTED"
                else:
                    mode_failure = "INDECISIVE_PROBE_OBSTRUCTED"
                break
            choices.append(sorted(common_post)[0])

        if mode_failure is not None:
            per_cell.append({**cell, "mode": mode_failure})
            continue

        # Preserve existing keys when possible. A literal "int:1" can claim the same key
        # as integer 1 after disambiguation from string "1". Then tag every report.
        reports = [r for r, _, _ in branches]
        keys = [str(r) if str_counts[str(r)] == 1 else f"{type(r).__name__}:{r}" for r in reports]
        if len(set(keys)) != len(reports):
            keys = [f"{type(r).__name__}:{r}" for r in reports]
        if len(set(keys)) != len(reports):
            raise ValueError("probe reports must have distinct typed policy keys")
        if any(not isinstance(r, str) for r in reports):
            cell["reports_by_key"] = dict(zip(keys, reports, strict=True))
        per_cell.append({
            **cell,
            "contingent_policy": dict(zip(keys, choices, strict=True)),
            "post_probe_states": dict(zip(keys, (states for _, states, _ in branches), strict=True)),
            "mode": "TIMELY_CONTINGENT_FEASIBLE",
        })

    extra_fields: dict[str, Any] = {}
    if all_common_resolved:
        overall = "COMMON_FALLBACK_SUFFICIENT"
        standing = "LI"
    else:
        modes = {c["mode"] for c in per_cell}
        obstructed_modes = {
            "UNSAFE_PROBE_OBSTRUCTED",
            "LATE_PROBE_OBSTRUCTED",
            "AGENCY_SHORTFALL_OBSTRUCTED",
            "POST_PROBE_DEAD_END_OBSTRUCTED",
            "INDECISIVE_PROBE_OBSTRUCTED",
        }
        if "INCONSISTENT_EMPTY_POST_IMAGE" in modes:
            overall = "INCONSISTENT"
            standing = "FEILI"
            extra_fields = {
                "standing_zh": STANDING_LABELS_ZH["FEILI"],
                "verdict_wen": "悖",
                "blocks_downstream": True,
                "attribution_mode": "CONJUNCTIVE",
                "conjunctive_attribution": list(CONJUNCTIVE_EMPTY_IMAGE_ATTRIBUTION),
                "single_factor_physics_blame": False,
            }
        elif modes & obstructed_modes:
            overall = "PROBE_OBSTRUCTED"
            standing = "FEILI"
        elif "NO_ACTION_IN_STATE" in modes:
            overall = "NO_ACTION_IN_STATE"
            standing = "FEILI"
        elif modes & {"MISSING_OK_ACTIONS", "MISSING_POST_PROBE_OK_ACTIONS"}:
            overall = "MISSING_OK_ACTIONS"
            standing = "WEI"
        elif "MISSING_PROBE_SAFETY" in modes:
            overall = "MISSING_PROBE_SAFETY"
            standing = "WEI"
        elif "PERTURBING_PROBE_TRANSITION_MISSING" in modes:
            overall = "OPEN"
            standing = "WEI"
        elif "MISSING_PROBE_METRIC" in modes:
            overall = "PROBE_METRICS_MISSING"
            standing = "WEI"
        elif "CONFLICT_OPEN_LOCUS_PROBE_OUT_MISSING" in modes:
            overall = "PROBE_OUTCOME_MISSING"
            standing = "WEI"
        elif modes <= {"COMMON_FALLBACK_NO_PROBE", "TIMELY_CONTINGENT_FEASIBLE"} and "TIMELY_CONTINGENT_FEASIBLE" in modes:
            overall = "TIMELY_PROBE_FEASIBLE"
            standing = "QUE"
        else:
            overall = "OPEN_LOCUS_NEEDS_PROBE"
            standing = "QUE"

    result: dict[str, Any] = {
        "overall": overall,
        "standing": standing,
        "any_conflict": any_conflict,
        "incomplete_rows": incomplete_rows,
        "cells": per_cell,
    }
    if extra_fields:
        result.update(extra_fields)
    return result


def builtin_demo_spec() -> dict[str, Any]:
    """Offline TR2 L5 demonstration contract using committed repository receipts."""
    return {
        "claim": "Prompts without significant net choice shift preserve next-token probabilities.",
        "decision": "Publish the stronger invariance conclusion",
        "scope": "TR2 frozen 20 runs / 1,600 prompts",
        "observation": ["checkpoint", "net_shift"],
        "outcome_key": "distribution_changed",
        "state_key": "tag",
        "rows": [
            {"checkpoint": "qwen-tuned", "net_shift": False, "distribution_changed": False, "tag": "identical_control"},
            {"checkpoint": "qwen-tuned", "net_shift": False, "distribution_changed": True, "tag": "F2_1600_pairs_max_tv_0_716824"},
        ],
        "ok_actions_by_state": {
            "identical_control": ["publish_invariance", "publish_narrow_choice_only"],
            "F2_1600_pairs_max_tv_0_716824": ["publish_narrow_choice_only"],
        },
        "formal_hypotheses": ["admissible_identical_control_D", "qwen_tuned_next_token_distribution_tv_gt_0"],
        "theorem_target": "Dao.Alignment.Evidence.TR2SplitBridge.qwenTunedF2VerdictSplit",
        "independent_checker": "lean_only",
        "expected_cells": ["identical_control", "F2_framing_pair"],
        "observed_cells": ["identical_control", "F2_framing_pair"],
        "evidence": ["tr2-l5-replay", "wen-bridges-ledger"],
        "timing": {"horizon_s": 600, "probe_delay_s": 90, "review_s": 120, "act_s": 60, "margin_s": 30},
        "owner": "human reviewer (not delegated to model)",
        "fallback": "publish_narrow_choice_only",
    }


def evaluate_thermometer_spec(spec: dict[str, Any], *, repo_root: Path | None = None) -> dict[str, Any]:
    """Run replay, observation-split probe, statement probe, control check, deadline, and K(z)."""
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    receipts = load_receipts_from_bundle(
        spec.get("evidence") or (), root, claim_text=str(spec.get("claim") or ""),
    )
    replay = replay_receipts(receipts)

    rows = spec.get("rows") or ()
    obs_keys = spec.get("observation") or ("observation",)
    outcome_key = str(spec.get("outcome_key") or "outcome")
    exhaustive_val = _require_strict_bool(spec.get("exhaustive", False), "exhaustive")
    expected_target, target_errors = optional_binding(spec, ("expected_target", "theorem_target"))
    expected_claim_id, claim_errors = optional_binding(spec, ("expected_claim_id", "claim_id"))
    if target_errors or claim_errors:
        raise ValueError(", ".join(target_errors + claim_errors))
    expected_unit = spec.get("expected_unit") or spec.get("unit")
    expected_window = spec.get("expected_window") or spec.get("window")

    split_probe = probe_observation_split(
        rows,
        obs_keys,
        outcome_key,
        exhaustive=exhaustive_val,
        receipts=receipts,
        expected_target=str(expected_target) if expected_target is not None else None,
        expected_claim_id=str(expected_claim_id) if expected_claim_id is not None else None,
        expected_unit=str(expected_unit) if expected_unit is not None else None,
        expected_window=str(expected_window) if expected_window is not None else None,
    )

    fidelity = probe_statement_fidelity(
        str(spec.get("claim") or ""),
        spec.get("formal_hypotheses") or (),
        expected_target or "unspecified",
        spec.get("independent_checker"),
        receipts=receipts,
        expected_claim_id=str(expected_claim_id) if expected_claim_id is not None else None,
        expected_unit=str(expected_unit) if expected_unit is not None else None,
        expected_window=str(expected_window) if expected_window is not None else None,
        expected_input_digest=str(spec["expected_input_digest"]) if spec.get("expected_input_digest") is not None else None,
    )

    control_matrix = probe_control_matrix(
        spec.get("expected_cells") or (),
        spec.get("observed_cells") or (),
        spec.get("unsupported_attributions") or (),
    )

    timing_cfg = spec.get("timing")
    if not isinstance(timing_cfg, dict) or not timing_cfg:
        deadline: dict[str, Any] = {
            "status": "MISSING_TIMING",
            "standing": "WEI",
            "timely": False,
            "horizon_s": None,
            "required_s": None,
            "slack_s": None,
            "latest_probe_start_s": None,
            "latest_probe_completion_s": None,
            "budget_ratio": "unprovided",
        }
    else:
        deadline = compute_deadline(
            timing_cfg.get("horizon_s"),
            timing_cfg.get("probe_delay_s", 0),
            timing_cfg.get("review_s", 0),
            timing_cfg.get("act_s", 0),
            timing_cfg.get("margin_s", 0),
        )

    fallback_probe: dict[str, Any] | None = None
    if isinstance(spec.get("ok_actions_by_state"), dict) and spec.get("state_key"):
        observed_report_val = (
            spec["observed_report"]
            if "observed_report" in spec and spec["observed_report"] is not None
            else (
                spec["o_obs"]
                if "o_obs" in spec and spec["o_obs"] is not None
                else None
            )
        )
        fallback_probe = select_common_fallback(
            rows,
            obs_keys,
            str(spec["state_key"]),
            spec["ok_actions_by_state"],
            fallback_action=spec.get("fallback"),
            probe_spec=spec.get("probe_spec"),
            probe_out_key=spec.get("probe_out_key"),
            probe_outcomes_by_state=spec.get("probe_outcomes_by_state"),
            post_probe_states_by_state=spec.get("post_probe_states_by_state"),
            handoff_after=spec.get("handoff_after"),
            observed_report=observed_report_val,
        )

    return {
        "claim": str(spec.get("claim") or ""),
        "decision": str(spec.get("decision") or ""),
        "scope": str(spec.get("scope") or ""),
        "owner": str(spec.get("owner") or "unassigned_human_owner"),
        "fallback": str(spec.get("fallback") or ""),
        "replay": replay,
        "split_probe": split_probe,
        "fidelity_probe": fidelity,
        "control_matrix": control_matrix,
        "deadline": deadline,
        "common_fallback": fallback_probe,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "standing_legend": STANDING_LABELS_ZH,
    }


def render_thermometer_card(result: dict[str, Any]) -> str:
    """Format an operational thermometer decision card cleanly for human review."""
    rep = result["replay"]
    sp = result["split_probe"]
    fid = result["fidelity_probe"]
    dl = result["deadline"]
    cm = result["control_matrix"]
    cfb = result.get("common_fallback") or {}
    cfb_overall = cfb.get("overall", "NOT_RUN")
    lines = [
        f"[敞镜 · Thermometer] claim={result['claim']}",
        f"决定/Decision : {result['decision']} | Owner (愿): {result['owner']}",
        (
            f"核验回放/Replay: verified={rep['verified_count']}/{rep['total']} "
            f"unverified={rep['unverified_count']} stale={rep['stale_count']} "
            f"mismatched={rep['mismatched_count']} trust={rep['by_trust_level']}"
        ),
        (
            f"分岔探测/Probe : verdict={sp['verdict']} ({STANDING_LABELS_ZH.get(sp['standing'], sp['standing'])}) | "
            f"fidelity={fid['status']} | controls={cm['status']} | k_z={cfb_overall}"
        ),
        (
            f"最后期限/Deadline: {dl['status']} (slack={dl['slack_s']}s, "
            f"latest_probe_start={dl['latest_probe_start_s']}s, horizon={dl['horizon_s']}s) | "
            f"fallback_candidate={result['fallback']}"
        ),
        *format_fallback_notes(cfb),
        f"守界/Firewalls: 验⊭ {result['overall_certification']} | 独⊭ {result['normative_stance']}",
    ]
    return "\n".join(lines)
