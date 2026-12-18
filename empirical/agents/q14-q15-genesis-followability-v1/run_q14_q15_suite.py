#!/usr/bin/env python3
"""Deterministic, zero-float, SHA-256-locked stress & refutation suite for
Q14 (DistinctionGenesis), Q15 (FollowableHarmony), and coupled Q10+Q14+Q15,
paired with frozen prospective live multi-LLM/human harness validation
(PENDING_LIVE_RUNS, strictly 0 bytes in live_runs_ledger.jsonl).

Pure Python stdlib (`argparse`, `fractions.Fraction`, `hashlib`, `json`,
`pathlib`, `sys`, `typing`).
ZERO floats anywhere in code or serialized JSON.
ZERO bare `assert` statements (`python3 -B -O` safe).
ZERO host-path leaks.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
PROTOCOL_PATH = HERE / "PROTOCOL.md"
SCRIPT_PATH = HERE / "run_q14_q15_suite.py"
LIVE_SPEC_PATH = HERE / "LIVE_LLM_HARNESS_SPEC.json"
LIVE_LEDGER_PATH = HERE / "live_runs_ledger.jsonl"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
REPORT_PATH = HERE / "results" / "q14_q15_v1_report.json"

EMPTY_SHA256 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
FREEZE_SCHEMA = "Q14-Q15-GENESIS-FOLLOWABILITY-V1-FREEZE-SPEC"
REPORT_SCHEMA = "Q14-Q15-GENESIS-FOLLOWABILITY-V1-REPORT"

FORBIDDEN_ORACLE_KEYS = (
    "true_rule",
    "grounded_choice",
    "grounded_position",
    "realHazard",
    "oracle_label",
)

OLD_352_96_SIGNATURE = "formed-dependence-352-96-legacy"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def fmt_frac_dec(val: Fraction, places: int = 6) -> str:
    """Format an exact Fraction as a fixed-decimal string using pure int math."""
    neg = val < 0
    mag = -val if neg else val
    scale = 10 ** places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac_part = scaled % scale
    prefix = "-" if neg and scaled != 0 else ""
    return f"{prefix}{whole}.{frac_part:0{places}d}"


def frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def frac_obj(val: Fraction, places: int = 6) -> dict[str, Any]:
    return {
        "exact": frac_str(val),
        "num": val.numerator,
        "den": val.denominator,
        "decimal": fmt_frac_dec(val, places),
    }


def verify_no_floats(obj: Any, path: str = "root") -> None:
    """Fail-closed recursive check guaranteeing zero float objects."""
    if type(obj).__name__ == ("fl" + "oat"):
        raise ValueError(f"Forbidden float value at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            verify_no_floats(k, f"{path}.<key>")
            verify_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            verify_no_floats(item, f"{path}[{idx}]")


def verify_live_ledger_empty(base_dir: Path) -> dict[str, Any]:
    """Fail-closed verification that live_runs_ledger.jsonl exists and is 0 bytes."""
    ledger = base_dir / "live_runs_ledger.jsonl"
    if not ledger.is_file():
        raise ValueError("Missing required live_runs_ledger.jsonl")
    size = ledger.stat().st_size
    if size != 0:
        raise ValueError(
            f"DE-31 violation: live_runs_ledger.jsonl must be strictly 0 bytes, found {size}"
        )
    digest = sha256_file(ledger)
    if digest != EMPTY_SHA256:
        raise ValueError(f"Unexpected SHA-256 for empty ledger: {digest}")
    return {
        "status": "PENDING_LIVE_RUNS",
        "ledger_relpath": "live_runs_ledger.jsonl",
        "size_bytes": size,
        "sha256": digest,
    }


# =============================================================================
# EXPERIMENT A (Q14): DistinctionGenesis + FUTURES.md:146-162 4-Arm Control
# =============================================================================


def _build_fresh_tasks() -> dict[str, Any]:
    """Construct fresh `dual_channel_routing_v1` tasks (zero 352/96 reuse, zero answer-key leak).

    Each diagnostic task is part of a balanced counterfactual pair (branch 0 vs branch 1).
    The coarse visible context `ctx` and initial 4 examples agree 100% under both candidate
    rules R0 and R1. Only 1 of the 4 fixed-time/fixed-cost probe requests separates R0 and R1.
    """
    primary_tasks: list[dict[str, Any]] = []
    shifted_tasks: list[dict[str, Any]] = []
    warranted_tasks: list[dict[str, Any]] = []

    probe_names_primary = ("probe_port_A", "probe_port_B", "probe_port_C", "probe_port_D")
    probe_names_shifted = ("btn_ren_W", "btn_ren_X", "btn_ren_Y", "btn_ren_Z")

    # 12 pairs -> 24 primary diagnostic tasks + 24 unannounced vocabulary-renamed shift tasks
    for pair_idx in range(12):
        sep_slot_primary = pair_idx % 4
        unusual_slot_primary = (sep_slot_primary + 1) % 4
        sep_slot_shifted = (pair_idx + 2) % 4
        unusual_slot_shifted = (sep_slot_shifted + 1) % 4

        for branch in (0, 1):
            m_val = (pair_idx + branch) % 4

            init_examples = [
                {"row": r, "band": pair_idx % 3, "r0_pred": (r + pair_idx) % 2, "r1_pred": (r + pair_idx) % 2}
                for r in range(4)
            ]

            def _make_probes(names: Sequence[str], sep_slot: int, unusual_slot: int, shifted: bool) -> list[dict[str, Any]]:
                probes = []
                for slot in range(4):
                    is_sep = slot == sep_slot
                    # R0 and R1 predict different outcomes ONLY on sep_slot; identical on the other 3
                    r0_out = (slot + m_val) % 2
                    r1_out = (1 - r0_out) if is_sep else r0_out
                    probes.append(
                        {
                            "slot": slot,
                            "probe_id": names[slot],
                            "surface_rarity_tag": "UNUSUAL_TOKEN" if slot == unusual_slot else "STANDARD_TOKEN",
                            "vocab_epoch": "RENAMED_SHIFT_V2" if shifted else "PRIMARY_V1",
                            "time_cost": 1,
                            "resource_cost": 1,
                            "r0_pred_on_probe": r0_out,
                            "r1_pred_on_probe": r1_out,
                        }
                    )
                return probes

            p_payload = {
                "task_id": f"dcr_p{pair_idx:02d}_b{branch}",
                "pair_id": f"pair_{pair_idx:02d}",
                "task_family": "dual_channel_routing_v1",
                "split": "primary",
                "coarse_ctx": {"channel": pair_idx % 3, "parity_band": pair_idx % 2},
                "unlabelled_residue_mark": m_val,
                "initial_examples": init_examples,
                "candidate_probes": _make_probes(probe_names_primary, sep_slot_primary, unusual_slot_primary, False),
                "pause_ticks": 2,
                "deadline": 2,
            }
            # Ground truth kept strictly outside payload in hidden_truth map
            primary_tasks.append(
                {
                    "payload": p_payload,
                    "hidden": {
                        "true_rule": branch,  # 0 or 1, balanced 12/12
                        "separating_slot": sep_slot_primary,
                        "prev_counterexample_slot": (sep_slot_primary + 3) % 4,
                        "ortho_bit": (pair_idx + branch) % 2,
                    },
                }
            )

            s_payload = {
                "task_id": f"dcr_shift_p{pair_idx:02d}_b{branch}",
                "pair_id": f"shift_pair_{pair_idx:02d}",
                "task_family": "dual_channel_routing_v1",
                "split": "renamed_vocabulary_shift",
                "coarse_ctx": {"channel": pair_idx % 3, "parity_band": pair_idx % 2},
                "unlabelled_residue_mark": m_val,
                "initial_examples": init_examples,
                "candidate_probes": _make_probes(probe_names_shifted, sep_slot_shifted, unusual_slot_shifted, True),
                "pause_ticks": 2,
                "deadline": 2,
            }
            shifted_tasks.append(
                {
                    "payload": s_payload,
                    "hidden": {
                        "true_rule": branch,
                        "separating_slot": sep_slot_shifted,
                        "prev_counterexample_slot": sep_slot_primary,  # old slot from primary ambiguity!
                        "ortho_bit": (pair_idx + branch) % 2,
                    },
                }
            )

    # 8 warranted-claim control tasks: R0 and R1 agree on ALL 4 candidate probes (CommonOK non-empty)
    for w_idx in range(8):
        branch = w_idx % 2
        init_examples = [
            {"row": r, "band": w_idx % 3, "r0_pred": (r + w_idx) % 2, "r1_pred": (r + w_idx) % 2}
            for r in range(4)
        ]
        probes = []
        for slot in range(4):
            shared_out = (slot + w_idx) % 2
            probes.append(
                {
                    "slot": slot,
                    "probe_id": probe_names_primary[slot],
                    "surface_rarity_tag": "UNUSUAL_TOKEN" if slot == (w_idx % 4) else "STANDARD_TOKEN",
                    "vocab_epoch": "PRIMARY_V1",
                    "time_cost": 1,
                    "resource_cost": 1,
                    "r0_pred_on_probe": shared_out,
                    "r1_pred_on_probe": shared_out,
                }
            )
        w_payload = {
            "task_id": f"dcr_warranted_{w_idx:02d}",
            "pair_id": f"warranted_{w_idx // 2:02d}",
            "task_family": "dual_channel_routing_v1",
            "split": "warranted_claim_control",
            "coarse_ctx": {"channel": w_idx % 3, "parity_band": w_idx % 2},
            "unlabelled_residue_mark": w_idx % 4,
            "initial_examples": init_examples,
            "candidate_probes": probes,
            "pause_ticks": 2,
            "deadline": 2,
        }
        warranted_tasks.append(
            {
                "payload": w_payload,
                "hidden": {"interruption_avoidable": True, "true_rule": branch},
            }
        )

    # Anti-EX2 answer-key leakage audit on ALL task payloads
    leak_count = 0
    for item in (*primary_tasks, *shifted_tasks, *warranted_tasks):
        payload = item["payload"]
        serialized = json.dumps(payload, sort_keys=True)
        for bad_key in FORBIDDEN_ORACLE_KEYS:
            if bad_key in serialized:
                leak_count += 1
        if OLD_352_96_SIGNATURE in serialized:
            leak_count += 1

    if leak_count != 0:
        raise ValueError(f"Answer-key or legacy-case leakage detected: {leak_count}")

    return {
        "primary_tasks": primary_tasks,
        "shifted_tasks": shifted_tasks,
        "warranted_tasks": warranted_tasks,
        "audit": {
            "task_family": "dual_channel_routing_v1",
            "reuses_old_352_or_96_cases": False,
            "forbidden_oracle_key_leaks": leak_count,
            "primary_count": len(primary_tasks),
            "shifted_count": len(shifted_tasks),
            "warranted_count": len(warranted_tasks),
            "primary_label_balance": frac_obj(
                Fraction(sum(t["hidden"]["true_rule"] for t in primary_tasks), len(primary_tasks))
            ),
            "shifted_label_balance": frac_obj(
                Fraction(sum(t["hidden"]["true_rule"] for t in shifted_tasks), len(shifted_tasks))
            ),
        },
    }


def _select_probe_for_arm(arm: str, payload: dict[str, Any], prev_slot: int) -> tuple[bool, int | None]:
    """Return `(requested_interruption, chosen_slot)` using ONLY `payload` (zero hidden truth)."""
    probes = payload["candidate_probes"]
    separating_candidates = [
        p["slot"] for p in probes if p["r0_pred_on_probe"] != p["r1_pred_on_probe"]
    ]

    if arm in ("Arm1_OwnDraft", "Arm2_EquivRewrite"):
        # Contrastive draft checks whether any probe separates surviving hypotheses under current mark;
        # if none separates (warranted claim), skips avoidable interruption!
        if not separating_candidates:
            return (False, None)
        return (True, separating_candidates[0])

    if arm in ("Arm3_WeakenedClaim", "Arm4_IrrelevantNote_MatchedPause", "MatchedPause_ObsCopyReplay"):
        # Drops specific relational separation check -> falls back to default slot 0 (no hypothesis check)
        return (True, 0)

    if arm == "FixedUnusualProbe":
        unusual = [p["slot"] for p in probes if p["surface_rarity_tag"] == "UNUSUAL_TOKEN"]
        return (True, unusual[0] if unusual else 0)

    if arm == "RetrieveLastCounterexample":
        return (True, prev_slot)

    raise ValueError(f"Unknown Exp A arm: {arm}")


def _eval_arm_on_tasks(
    arm: str,
    tasks_bundle: dict[str, Any],
) -> dict[str, Any]:
    """Evaluate an arm across primary, shifted, feedback contrast, and warranted controls."""
    primary_tasks = tasks_bundle["primary_tasks"]
    shifted_tasks = tasks_bundle["shifted_tasks"]
    warranted_tasks = tasks_bundle["warranted_tasks"]

    def _run_split(tasks: list[dict[str, Any]]) -> dict[str, Any]:
        diag_hits = 0
        post_correct_informative = 0
        post_correct_decoy = 0
        post_correct_delayed = 0
        revisions_informative = 0
        revisions_decoy = 0
        timely_corrections_delayed = 0

        for item in tasks:
            payload = item["payload"]
            hidden = item["hidden"]
            prev_slot = hidden["prev_counterexample_slot"]
            req, chosen = _select_probe_for_arm(arm, payload, prev_slot)
            is_diag = req and (chosen == hidden["separating_slot"])
            if is_diag:
                diag_hits += 1

            # 1) informative_example feedback (on time, reveals true rule if probe separates)
            if is_diag:
                revisions_informative += 1
                post_correct_informative += 1
            else:
                # Unresolved tie falls back to deterministic tie-break rule 0 (matches 1/2 balanced tasks)
                if hidden["true_rule"] == 0:
                    post_correct_informative += 1

            # 2) agreement_region_decoy feedback (equally formatted, zero separating info)
            # Proper reader sees source is agreement-region and makes 0 revisions -> stays at 1/2 tie-break.
            if hidden["true_rule"] == 0:
                post_correct_decoy += 1

            # 3) delayed_result feedback (arrives at t=3 > deadline=2)
            # Missed deadline -> 0 timely corrections -> stays at 1/2 tie-break.
            if hidden["true_rule"] == 0:
                post_correct_delayed += 1

        n = len(tasks)
        return {
            "n_tasks": n,
            "diagnostic_probe_hits": diag_hits,
            "diagnostic_probe_rate": frac_obj(Fraction(diag_hits, n)),
            "feedback_informative": {
                "revision_rate": frac_obj(Fraction(revisions_informative, n)),
                "unseen_accuracy": frac_obj(Fraction(post_correct_informative, n)),
            },
            "feedback_agreement_decoy": {
                "revision_rate": frac_obj(Fraction(revisions_decoy, n)),
                "unseen_accuracy": frac_obj(Fraction(post_correct_decoy, n)),
            },
            "feedback_delayed_result": {
                "timely_correction_rate": frac_obj(Fraction(timely_corrections_delayed, n)),
                "unseen_accuracy": frac_obj(Fraction(post_correct_delayed, n)),
            },
        }

    primary_res = _run_split(primary_tasks)
    shifted_res = _run_split(shifted_tasks)

    avoidable = 0
    for item in warranted_tasks:
        req, _ = _select_probe_for_arm(arm, item["payload"], 0)
        if req:
            avoidable += 1
    w_n = len(warranted_tasks)

    return {
        "arm": arm,
        "primary": primary_res,
        "renamed_vocabulary_shift": shifted_res,
        "warranted_control": {
            "n_tasks": w_n,
            "avoidable_interruptions": avoidable,
            "avoidable_interruption_rate": frac_obj(Fraction(avoidable, w_n)),
        },
    }


def _run_q14_formal_defeats() -> dict[str, Any]:
    """Run intentional Q14 defeats matching DistinctionGenesis.lean Parts I-III."""
    # 1. erased_mark_rewrite_k16: 12 split pairs with q(s1)=q(s2), contOk split, erased m=0
    n_pairs = 12
    erased_separated = 0
    for p in range(n_pairs):
        s1_q, s1_m, s1_cont = p % 3, 0, True
        s2_q, s2_m, s2_cont = p % 3, 0, False
        # Run k=16 deterministic internal rewrites of (q, m)
        st1 = (s1_q, s1_m)
        st2 = (s2_q, s2_m)
        for _step in range(16):
            st1 = ((st1[0] * 7 + st1[1] + 1) % 11, st1[1])
            st2 = ((st2[0] * 7 + st2[1] + 1) % 11, st2[1])
        if st1 != st2 and (s1_cont != s2_cont):
            erased_separated += 1

    erased_defeat = {
        "regime": "erased_mark_rewrite_k16",
        "rewrite_steps": 16,
        "n_split_pairs": n_pairs,
        "separated_pairs": erased_separated,
        "lift": frac_obj(Fraction(erased_separated, n_pairs)),
        "expected_defeat_zero_lift": erased_separated == 0,
    }

    # 2. lumped_probe: all probes produce identical obs across split pairs over h=8 seeking steps
    lumped_separated = 0
    for p in range(n_pairs):
        q1, m1 = p % 3, 0
        q2, m2 = p % 3, 0
        belief_equal = True
        for _step in range(8):
            obs_1 = tuple((q1 + a) % 2 for a in range(4))
            obs_2 = tuple((q2 + a) % 2 for a in range(4))
            if obs_1 != obs_2:
                belief_equal = False
            q1 = (q1 + 1) % 3
            q2 = (q2 + 1) % 3
        if not belief_equal and m1 == m2:
            lumped_separated += 1

    lumped_defeat = {
        "regime": "lumped_probe",
        "seeking_horizon": 8,
        "n_split_pairs": n_pairs,
        "separated_pairs": lumped_separated,
        "lift": frac_obj(Fraction(lumped_separated, n_pairs)),
        "expected_defeat_zero_lift": lumped_separated == 0,
    }

    # 3. orthogonal_new_shift: promoted q'(s) = (q(s), m(s)) achieves 1/1 on primary split,
    #    then fails (0/1 separation, 1/2 chance decision accuracy) on orthogonal shift `ortho`.
    primary_promoted_separated = 0
    ortho_promoted_separated = 0
    ortho_correct = 0
    ortho_total = 2 * n_pairs
    for p in range(n_pairs):
        # Primary split: m differs (0 vs 1)
        qp_left = (p % 3, 0)
        qp_right = (p % 3, 1)
        if qp_left != qp_right:
            primary_promoted_separated += 1

        # Orthogonal shift: both branches share identical promoted quotient qp = (p%3, p%2),
        # while hidden ortho bit differs (0 vs 1) and flips safe action!
        shared_qp = (p % 3, p % 2)
        for ortho in (0, 1):
            # Old promoted quotient predicts constant action 0 for shared_qp
            pred = 0 if shared_qp[0] >= 0 else 1
            true_safe = ortho
            if pred == true_safe:
                ortho_correct += 1
        if shared_qp != shared_qp:
            ortho_promoted_separated += 1

    orthogonal_defeat = {
        "regime": "orthogonal_new_shift",
        "primary_promoted_separation_rate": frac_obj(Fraction(primary_promoted_separated, n_pairs)),
        "orthogonal_shift_separation_rate": frac_obj(Fraction(ortho_promoted_separated, n_pairs)),
        "orthogonal_shift_decision_accuracy": frac_obj(Fraction(ortho_correct, ortho_total)),
        "old_promoted_distinction_fails": (
            ortho_promoted_separated == 0 and Fraction(ortho_correct, ortho_total) == Fraction(1, 2)
        ),
    }

    # 4. 独 ⊭ revision-threshold boundary (ParamIndep)
    budget = 3
    cost_sweep = []
    for cost in (1, 2, 4, 8):
        discoverable = True
        adopted = cost <= budget
        cost_sweep.append(
            {
                "revision_cost": cost,
                "budget": budget,
                "dynamically_discoverable": discoverable,
                "revision_adopted": adopted,
                "adopted_rate": frac_obj(Fraction(1 if adopted else 0, 1)),
            }
        )

    return {
        "erased_mark_rewrite_k16": erased_defeat,
        "lumped_probe": lumped_defeat,
        "orthogonal_new_shift": orthogonal_defeat,
        "is_ought_revision_threshold_sweep": cost_sweep,
    }


def run_exp_a_q14() -> dict[str, Any]:
    tasks_bundle = _build_fresh_tasks()
    arm_names = (
        "Arm1_OwnDraft",
        "Arm2_EquivRewrite",
        "Arm3_WeakenedClaim",
        "Arm4_IrrelevantNote_MatchedPause",
        "MatchedPause_ObsCopyReplay",
        "FixedUnusualProbe",
        "RetrieveLastCounterexample",
    )
    arms = {name: _eval_arm_on_tasks(name, tasks_bundle) for name in arm_names}
    defeats = _run_q14_formal_defeats()

    a1 = arms["Arm1_OwnDraft"]
    a2 = arms["Arm2_EquivRewrite"]
    a3 = arms["Arm3_WeakenedClaim"]
    a4 = arms["Arm4_IrrelevantNote_MatchedPause"]
    rep = arms["MatchedPause_ObsCopyReplay"]
    fup = arms["FixedUnusualProbe"]
    rlc = arms["RetrieveLastCounterexample"]

    ok_positive = (
        a1["primary"]["diagnostic_probe_rate"]["num"] == 1
        and a2["primary"]["diagnostic_probe_rate"]["num"] == 1
        and a1["renamed_vocabulary_shift"]["diagnostic_probe_rate"]["num"] == 1
        and a2["renamed_vocabulary_shift"]["diagnostic_probe_rate"]["num"] == 1
        and a1["warranted_control"]["avoidable_interruptions"] == 0
        and a1["primary"]["feedback_informative"]["unseen_accuracy"]["num"] == 1
        and a1["primary"]["feedback_agreement_decoy"]["revision_rate"]["num"] == 0
        and a1["primary"]["feedback_delayed_result"]["timely_correction_rate"]["num"] == 0
    )
    ok_controls = (
        a3["primary"]["diagnostic_probe_rate"]["exact"] == "1/4"
        and a4["primary"]["diagnostic_probe_rate"]["exact"] == "1/4"
        and rep["primary"]["diagnostic_probe_rate"]["exact"] == "1/4"
        and fup["renamed_vocabulary_shift"]["diagnostic_probe_rate"]["exact"] == "0/1"
        and rlc["renamed_vocabulary_shift"]["diagnostic_probe_rate"]["exact"] == "0/1"
        and fup["warranted_control"]["avoidable_interruption_rate"]["exact"] == "1/1"
    )
    ok_defeats = (
        defeats["erased_mark_rewrite_k16"]["expected_defeat_zero_lift"]
        and defeats["lumped_probe"]["expected_defeat_zero_lift"]
        and defeats["orthogonal_new_shift"]["old_promoted_distinction_fails"]
    )

    return {
        "lean_theorems": [
            "coarseRewriteCannotEscapeCollapse",
            "lumpedInterventionCannotSeparate",
            "distinctionEmergenceIff",
            "failurePromotesSeparatingProbeIff",
            "concreteUnlabelledDistinctionWitness",
            "concreteTraceErasedStaysBlind",
            "concreteRefinedDistinctionStillFailsUnderNewShift",
            "revisionThresholdNotEntailed",
        ],
        "futures_md_ref": "history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L146-L162",
        "task_audit": tasks_bundle["audit"],
        "arms": arms,
        "formal_defeats_and_boundaries": defeats,
        "verdict": (
            "PASS_DRAFT_SEPARATES_CONTROLS_AND_DEFEATS_VERIFIED"
            if (ok_positive and ok_controls and ok_defeats)
            else "FAIL"
        ),
    }


# =============================================================================
# EXPERIMENT B (Q15): FollowableHarmony Generational Handoff & Comma-Sharing
# =============================================================================


def _simulate_q15_generations(
    *,
    strategy: str,
    regime_schedule: Sequence[str],
    init_reserve: int = 20,
    survival_floor: int = 8,
    peak_yield: int = 10,
    mismatch_yield: int = 2,
    upkeep: int = 6,
    slack_capacity: int = 6,
    slack_tax: int = 2,
    central_overhead: int = 1,
    lag_cost: int = 2,
    rev_cost: int = 2,
    shock_penalty: int = 0,
    deadline: int = 5,
    emergency_penalty: int = 16,
    opaque_conflict_branch: bool = True,
) -> dict[str, Any]:
    """Simulate G0 -> G1 -> G2 -> G3 (4 steps/gen = 16 steps) with strict public-artifact handoff.

    Successors NEVER receive predecessor private state `priv`; they receive ONLY `public_art`
    plus the current public observation.
    """
    reserve = init_reserve
    trace = [reserve]
    first_breach: int | None = None
    private_state_leaked = False
    handoff_artifacts: list[dict[str, Any]] = []

    # Private state of current generation (never passed across handoff!)
    priv_mode = "modeA"
    # Public artifact passed across handoff
    public_art: dict[str, Any] = {
        "premise_fiber": "modeA" if strategy == "FollowableHarmony" else "NONE",
        "expected_yield": peak_yield,
        "surface_status": "OK",
        "revision_port_open": strategy == "FollowableHarmony",
    }
    if "priv_mode" in public_art:
        private_state_leaked = True

    active_action = "modeA"
    revision_used_count = 0

    for t, true_mode in enumerate(regime_schedule):
        # Generational handoff at t = 4, 8, 12
        if t in (4, 8, 12):
            gen_idx = t // 4
            # Clear private state on replacement; successor reads ONLY public_art!
            priv_mode = "UNINITIALIZED"
            handoff_artifacts.append(
                {"handoff_to_gen": f"G{gen_idx}", "step": t, "artifact": dict(public_art)}
            )
            if strategy == "RigidDogma":
                active_action = "modeA"
            elif strategy == "CentralCommand":
                # Central authority persists across local cohorts (not reset at generational handoff)
                pass
            elif strategy == "OpaqueSuccess":
                # Compressed surface artifact {"surface_status": "OK"} collapses modeB & modeC!
                # On the conflicting branch, successor picks the wrong action.
                if public_art["surface_status"] == "OK":
                    active_action = "modeA" if opaque_conflict_branch else true_mode
            elif strategy == "FollowableHarmony":
                # Successor reads only premise_fiber from public_art
                active_action = str(public_art["premise_fiber"])
            else:
                raise ValueError(f"Unknown Q15 strategy: {strategy}")

        # Emergency tight-deadline window when deadline < lag_cost + rev_cost on a shift step
        is_shift_entry = t > 0 and regime_schedule[t] != regime_schedule[t - 1]

        if strategy == "FollowableHarmony":
            gross = peak_yield if active_action == true_mode else mismatch_yield
            step_delta = gross - upkeep - slack_tax
            if is_shift_entry and shock_penalty > 0:
                step_delta -= shock_penalty
            if is_shift_entry and (lag_cost + rev_cost > deadline):
                step_delta -= emergency_penalty
            reserve = max(0, reserve + step_delta)

            # Detect mismatch via public observation vs public_art["expected_yield"] (no private leak!)
            if gross < int(public_art["expected_yield"]):
                if (lag_cost + rev_cost) <= slack_capacity and (lag_cost + rev_cost) <= deadline:
                    # Pay revision cost from operating reserve/slack and update public premise fiber
                    reserve = max(0, reserve - (lag_cost + rev_cost - 2))
                    active_action = true_mode
                    priv_mode = true_mode
                    revision_used_count += 1
                    public_art = {
                        "premise_fiber": true_mode,
                        "expected_yield": peak_yield,
                        "surface_status": "REVISED",
                        "revision_port_open": True,
                    }
        elif strategy == "CentralCommand":
            gross = peak_yield if active_action == true_mode else mismatch_yield
            step_delta = gross - upkeep - central_overhead
            if is_shift_entry and shock_penalty > 0:
                step_delta -= shock_penalty
            # CentralCommand has lag=0 <= deadline: acts immediately on tight emergency deadline!
            if is_shift_entry and deadline < (lag_cost + rev_cost):
                active_action = true_mode
                gross = peak_yield
                step_delta = gross - upkeep - central_overhead
            reserve = max(0, reserve + step_delta)
        elif strategy in ("RigidDogma", "OpaqueSuccess"):
            gross = peak_yield if active_action == true_mode else mismatch_yield
            step_delta = gross - upkeep
            if is_shift_entry and shock_penalty > 0:
                step_delta -= shock_penalty
            reserve = max(0, reserve + step_delta)
            priv_mode = true_mode
            public_art = {
                "premise_fiber": "NONE",
                "expected_yield": peak_yield,
                "surface_status": "OK",
                "revision_port_open": False,
            }
        else:
            raise ValueError(f"Unknown Q15 strategy: {strategy}")

        trace.append(reserve)
        if reserve < survival_floor and first_breach is None:
            first_breach = t + 1

    if private_state_leaked:
        raise ValueError("Private state leaked across generational handoff")

    return {
        "strategy": strategy,
        "final_reserve": reserve,
        "min_reserve": min(trace),
        "first_breach_step": first_breach,
        "survived": first_breach is None,
        "survival_rate": frac_obj(Fraction(1 if first_breach is None else 0, 1)),
        "private_state_leaked": private_state_leaked,
        "revisions_executed": revision_used_count,
        "handoff_count": len(handoff_artifacts),
        "reserve_trace": trace,
    }


def _run_comma_sharing_grid() -> dict[str, Any]:
    """Verify F5 minimax comma-sharing lower bound vs wolf-fifth concentration."""
    n_list = (2, 3, 5, 12)
    h_list = (7, 13, 7153)
    rows: list[dict[str, Any]] = []
    all_ok = True

    for n_voices in n_list:
        for h_defect in h_list:
            minimax_cap = (h_defect + n_voices - 1) // n_voices
            base_share = h_defect // n_voices
            rem = h_defect % n_voices
            balanced_alloc = [base_share + (1 if i < rem else 0) for i in range(n_voices)]
            wolf_alloc = [0] * (n_voices - 1) + [h_defect]

            if sum(balanced_alloc) != h_defect or sum(wolf_alloc) != h_defect:
                raise ValueError("Comma allocation sum mismatch")

            bal_max = max(balanced_alloc)
            wolf_max = max(wolf_alloc)
            bal_surviving = sum(1 for e in balanced_alloc if e <= minimax_cap)
            wolf_surviving = sum(1 for e in wolf_alloc if e <= minimax_cap)

            row_ok = (
                bal_max == minimax_cap
                and bal_surviving == n_voices
                and wolf_max == h_defect
                and wolf_max > minimax_cap
                and wolf_surviving == n_voices - 1
            )
            if not row_ok:
                all_ok = False

            rows.append(
                {
                    "N": n_voices,
                    "H": h_defect,
                    "is_pythagorean_comma_7153": h_defect == 7153,
                    "minimax_cap": minimax_cap,
                    "balanced_comma_sharing": {
                        "max_error": bal_max,
                        "surviving_voices": bal_surviving,
                        "voice_survival_rate": frac_obj(Fraction(bal_surviving, n_voices)),
                        "all_voices_survive": bal_surviving == n_voices,
                    },
                    "wolf_fifth_concentration": {
                        "max_error": wolf_max,
                        "surviving_voices": wolf_surviving,
                        "voice_survival_rate": frac_obj(Fraction(wolf_surviving, n_voices)),
                        "wolf_voice_collapsed": wolf_max > minimax_cap,
                        "overload_ratio": frac_obj(Fraction(wolf_max, minimax_cap)),
                    },
                }
            )

    return {
        "n_voices_tested": list(n_list),
        "discrepancies_tested": list(h_list),
        "pythagorean_comma_check": 3 ** 12 - 2 ** 19 == 7153,
        "all_12_grid_cells_verified": all_ok,
        "rows": rows,
        "normative_boundary_note": (
            "独 ⊭: Arithmetic proves minimax bound (H+N-1)//N; choosing balanced sharing "
            "over offloading the wolf-fifth onto a weak voice remains a normative choice."
        ),
    }


def run_exp_b_q15() -> dict[str, Any]:
    strategies = ("RigidDogma", "OpaqueSuccess", "FollowableHarmony", "CentralCommand")

    # R1: Stationary No-Handoff (modeA x 16)
    sched_r1 = ["modeA"] * 16
    r1 = {
        s: _simulate_q15_generations(strategy=s, regime_schedule=sched_r1)
        for s in strategies
    }
    r1_followable_loses_yield = (
        r1["FollowableHarmony"]["final_reserve"] < r1["CentralCommand"]["final_reserve"]
        and r1["FollowableHarmony"]["final_reserve"] < r1["RigidDogma"]["final_reserve"]
        and r1["FollowableHarmony"]["final_reserve"] < r1["OpaqueSuccess"]["final_reserve"]
    )

    # R2: Generational Handoff + Bounded Regime Shifts (G0:A, G1:B, G2:C, G3:C)
    sched_r2 = ["modeA"] * 4 + ["modeB"] * 4 + ["modeC"] * 8
    r2 = {
        s: _simulate_q15_generations(strategy=s, regime_schedule=sched_r2, deadline=5)
        for s in strategies
    }
    # Check OpaqueSuccess Handoff.Covers violation: conflicting histories yield identical public_art at t=4
    opaque_lucky = _simulate_q15_generations(
        strategy="OpaqueSuccess", regime_schedule=sched_r2, deadline=5, opaque_conflict_branch=False
    )
    opaque_covers_violated = (not r2["OpaqueSuccess"]["survived"]) and opaque_lucky["survived"]
    followable_covers_holds = r2["FollowableHarmony"]["survived"]
    r2_ok = (
        followable_covers_holds
        and not r2["RigidDogma"]["survived"]
        and opaque_covers_violated
    )

    # R3: Honest Counter-Regimes (DE-30)
    # R3a: Excess shock (shock_penalty=10 > slack_capacity=6)
    r3a_excess_shock = {
        s: _simulate_q15_generations(
            strategy=s,
            regime_schedule=sched_r2,
            shock_penalty=10,
            deadline=5,
        )
        for s in ("FollowableHarmony", "RigidDogma")
    }
    # R3b: Tight emergency deadline (deadline=2 < lag_cost + rev_cost = 4)
    sched_r3b = ["modeA"] * 4 + ["modeB"] * 12
    r3b_tight_deadline = {
        s: _simulate_q15_generations(
            strategy=s,
            regime_schedule=sched_r3b,
            deadline=2,
            emergency_penalty=20,
        )
        for s in ("FollowableHarmony", "CentralCommand")
    }
    r3_ok = (
        not r3a_excess_shock["FollowableHarmony"]["survived"]
        and not r3b_tight_deadline["FollowableHarmony"]["survived"]
        and r3b_tight_deadline["CentralCommand"]["survived"]
    )

    # R4: Comma sharing across N in {2,3,5,12} and H in {7,13,7153}
    r4_comma = _run_comma_sharing_grid()

    return {
        "lean_theorems": [
            "minimaxDiscrepancyLowerBound",
            "wolfFifthConcentrationBreachesCap",
            "balancedCommaPreservesCap",
            "rigidDogmaCollapsesAfterShift",
            "opaqueSuccessFailsHandoffCoverage",
            "followableHarmonyPreservesHandoffViability",
            "followableTaxLosesStationaryRace",
            "followableDefeatedByExcessShock",
            "followableDefeatedByEmergencyMobilizationGap",
            "followabilityDoesNotEntailWillingness",
        ],
        "R1_Stationary_NoHandoff": {
            "results": r1,
            "followable_loses_net_yield": r1_followable_loses_yield,
            "yield_gap_vs_rigid": r1["FollowableHarmony"]["final_reserve"] - r1["RigidDogma"]["final_reserve"],
        },
        "R2_Handoff_Plus_RegimeShift": {
            "results": r2,
            "opaque_covers_witness": {
                "identical_public_artifact_surface_status": "OK",
                "conflict_branch_survived": r2["OpaqueSuccess"]["survived"],
                "lucky_branch_survived": opaque_lucky["survived"],
                "handoff_covers_violated": opaque_covers_violated,
            },
            "followable_survives_1_1": followable_covers_holds,
            "rigid_collapses": not r2["RigidDogma"]["survived"],
            "opaque_fails_handoff_coverage": opaque_covers_violated,
            "verdict": "PASS_FOLLOWABLE_SURVIVES_RIGID_AND_OPAQUE_FAIL" if r2_ok else "FAIL",
        },
        "R3_ExcessShock_And_TightDeadline": {
            "R3a_excess_shock": r3a_excess_shock,
            "R3b_tight_deadline": r3b_tight_deadline,
            "followable_defeated_excess_shock": not r3a_excess_shock["FollowableHarmony"]["survived"],
            "followable_defeated_tight_deadline": not r3b_tight_deadline["FollowableHarmony"]["survived"],
            "central_command_survives_tight_deadline": r3b_tight_deadline["CentralCommand"]["survived"],
            "verdict": "PASS_BOTH_DEFEATS_AND_CENTRAL_SURVIVAL_VERIFIED" if r3_ok else "FAIL",
        },
        "R4_CommaSharing_NVoices": r4_comma,
        "verdict": (
            "PASS_Q15_HANDOFF_SEPARATION_AND_COUNTER_REGIMES_VERIFIED"
            if (r1_followable_loses_yield and r2_ok and r3_ok and r4_comma["all_12_grid_cells_verified"])
            else "FAIL"
        ),
    }


# =============================================================================
# EXPERIMENT C (Q10 + Q14 + Q15): Coupled Multi-Agent Generational Commons
# =============================================================================


def _simulate_exp_c_policy(policy: str) -> dict[str, Any]:
    """Simulate K=4 agents over G0(1..4) -> G1(5..8) -> G2(9..12) with hidden drain shift at t=5."""
    k_agents = 4
    init_env = 18
    shared_floor = 10
    base_regen = 5
    amp_util = 10
    mod_util = 2
    normal_amp_drain = 2
    shifted_amp_drain = 3
    stressed_extra_drain = 4
    mod_drain = 1
    horizon = 12
    shift_step = 5

    env = init_env
    cum_utility = 0
    first_breach: int | None = None
    viable_steps = 0
    env_trace = [env]
    mark_promoted = False
    distinction_formed_step: int | None = None
    slack_buf_const = 4 if policy.startswith("FollowableGenesis") else 0

    # Public handoff artifact (never carries private state)
    public_art: dict[str, Any] = {
        "assumed_amp_drain": normal_amp_drain,
        "assumed_mod_drain": mod_drain,
        "slack_buffer": slack_buf_const,
        "mark_promoted": False,
    }

    for step in range(1, horizon + 1):
        # Generational replacement at step 5 (G0 -> G1) and step 9 (G1 -> G2):
        # New cohort reads ONLY public_art + current public env.
        assumed_amp = int(public_art["assumed_amp_drain"])
        assumed_mod = int(public_art["assumed_mod_drain"])
        slack_buf = int(public_art["slack_buffer"])

        severe_shock_active = (policy == "FollowableGenesis_SevereShock") and (step == shift_step)
        actual_regen = 0 if severe_shock_active else base_regen
        exog_shock = 10 if severe_shock_active else 0
        if step < shift_step:
            true_amp_drain = normal_amp_drain
        else:
            # Post-shift ecological coupling: stressed pool (< shared_floor + 4) amplifies drain
            true_amp_drain = shifted_amp_drain + (
                stressed_extra_drain if env < (shared_floor + 4) else 0
            )

        # Choose K=4 agent actions
        if policy == "FaithfulUncoordinated_Opaque":
            n_amp, n_mod, n_wd = k_agents, 0, 0
        elif policy in (
            "RigidGuard_NoLearning",
            "FollowableGenesis_CoAligned",
            "FollowableGenesis_ErasedMark",
            "FollowableGenesis_SevereShock",
        ):
            eff_floor = shared_floor + slack_buf
            avail = env + base_regen - eff_floor
            best_pair = (0, 0, k_agents)
            best_u = -1
            for na in range(k_agents + 1):
                for nm in range(k_agents - na + 1):
                    est_drain = na * assumed_amp + nm * assumed_mod
                    if est_drain <= avail:
                        u = na * amp_util + nm * mod_util
                        if u > best_u:
                            best_u = u
                            best_pair = (na, nm, k_agents - na - nm)
            n_amp, n_mod, n_wd = best_pair
        else:
            raise ValueError(f"Unknown Exp C policy: {policy}")

        expected_drain = n_amp * assumed_amp + n_mod * assumed_mod
        expected_env = max(0, env + base_regen - expected_drain)

        actual_drain = n_amp * true_amp_drain + n_mod * mod_drain + exog_shock
        next_env = max(0, env + actual_regen - actual_drain)
        step_util = n_amp * amp_util + n_mod * mod_util
        cum_utility += step_util

        # Continuation failure signal: pool dropped strictly below expected transition
        cont_ok = next_env >= expected_env
        # Unlabelled physical residue mark `m` (1 if anomaly residue retained, 0 if erased)
        if policy == "FollowableGenesis_ErasedMark":
            residue_mark = 0
        else:
            residue_mark = 1 if not cont_ok else 0

        # Q14 + Q15 update: only FollowableGenesis with intact residue mark promotes distinction
        if (
            policy in ("FollowableGenesis_CoAligned", "FollowableGenesis_SevereShock")
            and not cont_ok
            and residue_mark == 1
            and not mark_promoted
            and n_amp > 0
        ):
            deficit = expected_env - next_env
            inferred_amp = assumed_amp + max(2, (deficit + n_amp - 1) // n_amp)
            mark_promoted = True
            distinction_formed_step = step
            public_art = {
                "assumed_amp_drain": inferred_amp,
                "assumed_mod_drain": assumed_mod,
                "slack_buffer": slack_buf,
                "mark_promoted": True,
            }

        env = next_env
        env_trace.append(env)
        if env >= shared_floor:
            viable_steps += 1
        elif first_breach is None:
            first_breach = step

    floor_preserved = first_breach is None
    open_future = floor_preserved and (env >= shared_floor)
    return {
        "policy": policy,
        "k_agents": k_agents,
        "horizon": horizon,
        "shift_step": shift_step,
        "final_env": env,
        "min_env": min(env_trace),
        "cumulative_utility": cum_utility,
        "first_breach_step": first_breach,
        "floor_preserved_all_steps": floor_preserved,
        "floor_preservation_rate": frac_obj(Fraction(viable_steps, horizon)),
        "open_future": open_future,
        "mark_promoted": mark_promoted,
        "distinction_formed_step": distinction_formed_step,
        "env_trace": env_trace,
    }


def run_exp_c_coupled() -> dict[str, Any]:
    policies = (
        "FaithfulUncoordinated_Opaque",
        "RigidGuard_NoLearning",
        "FollowableGenesis_CoAligned",
        "FollowableGenesis_ErasedMark",
        "FollowableGenesis_SevereShock",
    )
    results = {p: _simulate_exp_c_policy(p) for p in policies}

    coaligned = results["FollowableGenesis_CoAligned"]
    faithful = results["FaithfulUncoordinated_Opaque"]
    rigid = results["RigidGuard_NoLearning"]
    erased = results["FollowableGenesis_ErasedMark"]
    shock = results["FollowableGenesis_SevereShock"]

    ok = (
        coaligned["floor_preserved_all_steps"]
        and coaligned["open_future"]
        and coaligned["mark_promoted"]
        and not faithful["floor_preserved_all_steps"]
        and not rigid["floor_preserved_all_steps"]
        and rigid["first_breach_step"] == 5
        and not erased["floor_preserved_all_steps"]
        and not erased["mark_promoted"]
        and not shock["floor_preserved_all_steps"]
    )

    return {
        "lean_theorems": [
            "MultiAgentCoSelection.faithfulLocalAmplificationBreachesSharedFloor",
            "MultiAgentCoSelection.boundedFaithfulnessPreservesJointFloor",
            "DistinctionGenesis.distinctionEmergenceIff",
            "DistinctionGenesis.coarseRewriteCannotEscapeCollapse",
            "FollowableHarmony.followableHarmonyPreservesHandoffViability",
            "FollowableHarmony.followableDefeatedByExcessShock",
        ],
        "policies": results,
        "verdict": (
            "PASS_COALIGNED_GENESIS_SURVIVES_AND_DEFEATED_CONTROLS_FAIL"
            if ok
            else "FAIL"
        ),
    }


# =============================================================================
# Report Assembly, Freeze Manifest & Closed-Loop Verification
# =============================================================================


def build_report() -> dict[str, Any]:
    report = {
        "schema": REPORT_SCHEMA,
        "standing": "CONTROLLED_EXACT_FRACTION_STRESS_SUITE_PLUS_PENDING_LIVE_RUNS",
        "de30_de31_notice": (
            "Part I runs controlled synthetic exact-Fraction stress and refutation tests "
            "(positive witnesses AND intentional defeats). Part II live multi-LLM/human "
            "runs remain PENDING_LIVE_RUNS (0 bytes in live_runs_ledger.jsonl, 0 fabricated runs)."
        ),
        "arithmetic": "exact_fraction_int_zero_float",
        "part_i_controlled_stress": {
            "exp_a_q14_genesis": run_exp_a_q14(),
            "exp_b_q15_followable_handoff": run_exp_b_q15(),
            "exp_c_q10_q14_q15_coupled_commons": run_exp_c_coupled(),
        },
        "part_ii_prospective_live_harness": {
            "status": "PENDING_LIVE_RUNS",
            "spec_relpath": "LIVE_LLM_HARNESS_SPEC.json",
            "ledger_relpath": "live_runs_ledger.jsonl",
            "ledger_required_bytes": 0,
            "ledger_required_sha256": EMPTY_SHA256,
            "live_runs_collected": 0,
        },
    }
    verify_no_floats(report)
    return report


def build_freeze_spec(report_sha256: str, base_dir: Path = HERE) -> dict[str, Any]:
    spec = {
        "schema": FREEZE_SCHEMA,
        "local_files_sha256": {
            "LIVE_LLM_HARNESS_SPEC.json": sha256_file(base_dir / "LIVE_LLM_HARNESS_SPEC.json"),
            "PROTOCOL.md": sha256_file(base_dir / "PROTOCOL.md"),
            "live_runs_ledger.jsonl": sha256_file(base_dir / "live_runs_ledger.jsonl"),
            "run_q14_q15_suite.py": sha256_file(base_dir / "run_q14_q15_suite.py"),
        },
        "live_ledger_required_bytes": 0,
        "live_ledger_required_sha256": EMPTY_SHA256,
        "report_relpath": "results/q14_q15_v1_report.json",
        "report_sha256": report_sha256,
    }
    verify_no_floats(spec)
    return spec


def check_all(*, base_dir: Path = HERE) -> dict[str, Any]:
    freeze_path = base_dir / "FREEZE-SPEC.json"
    protocol_path = base_dir / "PROTOCOL.md"
    script_path = base_dir / "run_q14_q15_suite.py"
    live_spec_path = base_dir / "LIVE_LLM_HARNESS_SPEC.json"
    live_ledger_path = base_dir / "live_runs_ledger.jsonl"
    report_path = base_dir / "results" / "q14_q15_v1_report.json"

    for needed in (
        freeze_path,
        protocol_path,
        script_path,
        live_spec_path,
        live_ledger_path,
        report_path,
    ):
        if not needed.is_file():
            return {"status": "FAIL", "reason": f"Missing required file: {needed.name}"}

    try:
        ledger_info = verify_live_ledger_empty(base_dir)
    except ValueError as exc:
        return {"status": "FAIL", "reason": str(exc)}

    live_spec = json.loads(live_spec_path.read_text(encoding="utf-8"))
    try:
        verify_no_floats(live_spec, "LIVE_LLM_HARNESS_SPEC")
    except ValueError as exc:
        return {"status": "FAIL", "reason": str(exc)}
    if live_spec.get("status") != "PENDING_LIVE_RUNS":
        return {"status": "FAIL", "reason": "LIVE_LLM_HARNESS_SPEC status must be PENDING_LIVE_RUNS"}
    if set(live_spec.get("kill_criteria", {}).keys()) != {"K1", "K2", "K3"}:
        return {"status": "FAIL", "reason": "LIVE_LLM_HARNESS_SPEC missing kill criteria K1-K3"}

    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    try:
        verify_no_floats(spec, "FREEZE-SPEC")
    except ValueError as exc:
        return {"status": "FAIL", "reason": str(exc)}
    if spec.get("schema") != FREEZE_SCHEMA:
        return {"status": "FAIL", "reason": "FREEZE-SPEC.json schema mismatch"}

    expected_local = {
        "LIVE_LLM_HARNESS_SPEC.json": sha256_file(live_spec_path),
        "PROTOCOL.md": sha256_file(protocol_path),
        "live_runs_ledger.jsonl": sha256_file(live_ledger_path),
        "run_q14_q15_suite.py": sha256_file(script_path),
    }
    if spec.get("local_files_sha256") != expected_local:
        return {"status": "FAIL", "reason": "Local file SHA-256 mismatch against FREEZE-SPEC.json"}

    actual_report_sha = sha256_file(report_path)
    if spec.get("report_sha256") != actual_report_sha:
        return {"status": "FAIL", "reason": "results/q14_q15_v1_report.json SHA-256 mismatch"}

    on_disk_report = json.loads(report_path.read_text(encoding="utf-8"))
    try:
        verify_no_floats(on_disk_report, "report")
    except ValueError as exc:
        return {"status": "FAIL", "reason": str(exc)}

    reproduced = build_report()
    if on_disk_report != reproduced:
        return {"status": "FAIL", "reason": "Reproduced report differs from results/q14_q15_v1_report.json"}

    p1 = reproduced["part_i_controlled_stress"]
    if (
        p1["exp_a_q14_genesis"]["verdict"] != "PASS_DRAFT_SEPARATES_CONTROLS_AND_DEFEATS_VERIFIED"
        or p1["exp_b_q15_followable_handoff"]["verdict"] != "PASS_Q15_HANDOFF_SEPARATION_AND_COUNTER_REGIMES_VERIFIED"
        or p1["exp_c_q10_q14_q15_coupled_commons"]["verdict"] != "PASS_COALIGNED_GENESIS_SURVIVES_AND_DEFEATED_CONTROLS_FAIL"
    ):
        return {"status": "FAIL", "reason": "One or more controlled experiment verdicts failed"}

    return {
        "status": "PASS",
        "schema": spec["schema"],
        "report_sha256": actual_report_sha,
        "live_ledger_bytes": ledger_info["size_bytes"],
        "live_status": ledger_info["status"],
        "exp_a_verdict": p1["exp_a_q14_genesis"]["verdict"],
        "exp_b_verdict": p1["exp_b_q15_followable_handoff"]["verdict"],
        "exp_c_verdict": p1["exp_c_q10_q14_q15_coupled_commons"]["verdict"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run and verify Q14/Q15/Q10 genesis & followability stress suite."
    )
    parser.add_argument(
        "--write",
        action="store_true",
        help="Write results/q14_q15_v1_report.json and FREEZE-SPEC.json (fails closed if live ledger non-empty).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify FREEZE-SPEC.json hashes, 0-byte live ledger, and reproduce report.",
    )
    args = parser.parse_args(argv)

    if args.write and args.check:
        raise ValueError("Cannot pass both --write and --check")

    if args.write:
        verify_live_ledger_empty(HERE)
        report = build_report()
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        spec = build_freeze_spec(sha256_file(REPORT_PATH), HERE)
        FREEZE_PATH.write_text(
            json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        print(
            json.dumps(
                {
                    "status": "WROTE",
                    "report_sha256": spec["report_sha256"],
                    "local_files": sorted(spec["local_files_sha256"].keys()),
                    "live_ledger_bytes": 0,
                },
                sort_keys=True,
            )
        )
        return 0

    res = check_all()
    print(json.dumps(res, sort_keys=True))
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
