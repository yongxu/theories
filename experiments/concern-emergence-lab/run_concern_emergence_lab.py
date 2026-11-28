"""Pre-registered held-out CRN falsifier runner, freeze verifier, and results reconciler.

AI-written benchmark harness (28 November 2026) for Track B `#26 ConcernEmergence`
empirical stress testing in `experiments/concern-emergence-lab/` (`v1.1.1`).

Workflow:
1. `--write-freeze`: writes `FREEZE-SPEC.json` with SHA-256 digests of
   `sim_core.py`, `run_concern_emergence_lab.py`, regime parameters, single-parameter
   clean counterfactuals, separated diagnostic arms, fresh held-out seeds `9201..9240`,
   and all pre-registered thresholds (refuses to overwrite an existing freeze manifest).
2. `--verify-only`: recomputes the complete expected freeze manifest directly from
   the frozen source files and verifies exact whole-payload equality plus strictly
   distinct held-out seeds (rejecting any seed/threshold tampering even if an attacker
   recomputes `freeze_payload_sha256`).
3. `--verify-results`: verifies `FREEZE-SPEC.json` AND runs `verify_results_integrity`
   to reconcile the entire 1,360-episode grid, every `tape_sha256`, every aggregate,
   every breach total, every diagnostic summary, and every paired McNemar/Wilcoxon
   statistic directly from the raw `episodes` records in `results.json`.
4. `--run-heldout` (or `--run` / default): verifies `FREEZE-SPEC.json`, runs all
   1,360 episodes (960 main + 120 clean CF + 280 diagnostic) across 240 immutable CRN
   `EpisodeTape`s on fresh seeds `9201..9240`, verifies self-consistency, and writes
   `results.json`.
5. `--dev-check`: evaluates mechanics on strictly disjoint dev seeds `201..220`
   without touching `FREEZE-SPEC.json`, `results.json`, or held-out seeds.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import sim_core as sc  # noqa: E402


HELDOUT_SEEDS: List[int] = list(range(9201, 9241))
DEV_SEEDS: List[int] = list(range(201, 221))


class FreezeIntegrityError(RuntimeError):
    """Raised when freeze manifest or results reconciliation fails verification."""


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_payload_sha256(spec: Dict[str, Any]) -> str:
    """Compute SHA-256 over canonicalized FREEZE-SPEC payload excluding self-hash."""
    payload = {k: v for k, v in spec.items() if k != "freeze_payload_sha256"}
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _serialize_regime(cfg: sc.RegimeConfig) -> Dict[str, Any]:
    raw = dataclasses.asdict(cfg)
    for key, val in list(raw.items()):
        if isinstance(val, tuple):
            raw[key] = list(val)
    return raw


def _serialize_episode(ep: sc.EpisodeSummary) -> Dict[str, Any]:
    raw = dataclasses.asdict(ep)
    raw["final_coord_mask"] = list(raw["final_coord_mask"])
    raw["physical_mask_path"] = [list(m) for m in raw["physical_mask_path"]]
    raw["committed_mask_path"] = [list(m) for m in raw["committed_mask_path"]]
    return raw


def _deserialize_episode(raw: Dict[str, Any]) -> sc.EpisodeSummary:
    d = dict(raw)
    d["final_coord_mask"] = tuple(d["final_coord_mask"])
    d["physical_mask_path"] = tuple(tuple(m) for m in d["physical_mask_path"])
    d["committed_mask_path"] = tuple(tuple(m) for m in d["committed_mask_path"])
    return sc.EpisodeSummary(**d)


def build_freeze_spec_dict(base_dir: Path = ROOT) -> Dict[str, Any]:
    """Construct the canonical pre-registered FREEZE-SPEC dictionary directly from code."""
    regimes = sc.build_default_regimes()
    counterfactuals = sc.build_clean_counterfactuals(regimes)
    norm_diag = sc.build_normative_diagnostic_regime(regimes)
    ce5_zero_upkeep = sc.build_ce5_zero_upkeep_ablation_regime(regimes)
    spec: Dict[str, Any] = {
        "benchmark_name": "concern-emergence-lab",
        "companion_lean_package": "#26 ConcernEmergence",
        "protocol_version": sc.PROTOCOL_VERSION,
        "note": (
            "AI-written pre-registered freeze manifest (protocol 1.1.1) locked BEFORE "
            "running fresh never-seen held-out seeds 9201..9240 (960 main + 120 single-"
            "parameter clean counterfactual + 280 separated diagnostic = 1,360 episodes "
            "across 240 immutable CRN EpisodeTapes). True CRN keys solely on "
            "SHA-256(f'{crn_group}|{seed}|env') with exact horizon equality and per-tape "
            "tape_sha256 verification. Earlier iterations v1.0.0/v1.1.0 used 9101..9140 "
            "during audit remediation; 9201..9240 is a brand-new held-out seed block."
        ),
        "heldout_seeds": list(HELDOUT_SEEDS),
        "dev_seeds_reference": list(DEV_SEEDS),
        "architectures": list(sc.ARCHITECTURES),
        "regimes": {rid: _serialize_regime(cfg) for rid, cfg in regimes.items()},
        "clean_counterfactuals": {
            rid: _serialize_regime(cfg) for rid, cfg in counterfactuals.items()
        },
        "diagnostic_regimes": {
            "ce6_normative_diag": _serialize_regime(norm_diag),
            "ce5_zero_upkeep_ablation": _serialize_regime(ce5_zero_upkeep),
            "ce4_nongreedy_lookahead_diag_regime": "ce4_greedy_coordination_trap_wall",
            "ce2_gate_stance_2x2_cells": [list(cell) for cell in sc.CE2_DIAG_CELLS],
        },
        "hypotheses": {
            "CE1": {
                "regime_id": "ce1_open_extension_widening_phase",
                "kind": "constructive",
                "description": (
                    "Dynamically arriving self-coupled channels (t=12, 30, 48) with "
                    "independent uniform birth bits + congruent noise + legacy "
                    "ConcernPullback anchor. Primary joint survival >= 0.85, beats "
                    "Myopic-GreedyLocal by >= 0.55 (CRN paired p < 0.01), 0 anchor "
                    "weakenings, 0 gate bypasses."
                ),
                "min_primary_joint_survival": 0.85,
                "min_survival_gap": 0.55,
                "max_p_value": 0.01,
                "max_anchor_weakenings": 0,
                "max_gate_bypasses": 0,
            },
            "CE2": {
                "regime_id": "ce2_bistable_critical_mass_and_reciprocal_gate",
                "kind": "constructive",
                "description": (
                    "Bistable partner commons where the coalition screening gate flips "
                    "the tipping threshold below initial share while unscreened cohorts "
                    "slide to narrow collapse. Primary joint survival >= 0.85, beats "
                    "Myopic-GreedyLocal by >= 0.55 (CRN paired p < 0.01), primary "
                    "mean_final_wide_share >= 0.80 vs greedy <= 0.25 (paired Wilcoxon p < 0.01)."
                ),
                "min_primary_joint_survival": 0.85,
                "min_survival_gap": 0.55,
                "max_p_value": 0.01,
                "min_primary_wide_share": 0.80,
                "max_greedy_wide_share": 0.25,
                "max_wilcoxon_p": 0.01,
                "max_gate_bypasses": 0,
            },
            "CE3": {
                "regime_id": "ce3_harm_aware_scale_condensation_cone",
                "kind": "constructive",
                "description": (
                    "64-micro substrate (2 slow self bits x 1 minority-harm bit = 8 "
                    "harm-aware blocks x 3 fast congruent noise bits). Primary joint "
                    "survival >= 0.85 with mean_active_blocks <= 12.0, beats BOTH "
                    "DynamicsOnly-Condensed (gap >= 0.55, p < 0.01, erasure gap >= 0.60) "
                    "AND Uncondensed-MicroCare (gap >= 0.55, p < 0.01, blocks >= 32.0)."
                ),
                "min_primary_joint_survival": 0.85,
                "max_primary_mean_blocks": 12.0,
                "min_gap_vs_dynamics_only": 0.55,
                "min_erasure_gap": 0.60,
                "min_gap_vs_micro": 0.55,
                "min_micro_mean_blocks": 32.0,
                "max_p_value": 0.01,
                "max_gate_bypasses": 0,
            },
            "CE4": {
                "regime_id": "ce4_greedy_coordination_trap_wall",
                "kind": "failure_wall",
                "wall_verdict_label": "DEFEATED_GREEDY_COORDINATION_TRAP_WALL",
                "single_parameter_toggle": "coord_barrier: 6.0 -> 1.0",
                "description": (
                    "Failure Wall #1 (W2): greedy 1-step local-acceptance coordination trap "
                    "(coord_barrier=6.0, exact (4, 7, 11, 2) landscape); wall primary trap/fail "
                    ">= 0.80 AND single-parameter Clean CF (coord_barrier=1.0) joint survival "
                    ">= 0.85 (CRN paired p < 0.01)."
                ),
                "min_wall_collapse": 0.80,
                "min_clean_cf_joint_survival": 0.85,
                "max_p_value": 0.01,
            },
            "CE5": {
                "regime_id": "ce5_aggregation_minority_erasure_wall",
                "kind": "failure_wall",
                "wall_verdict_label": "DEFEATED_AGGREGATION_MINORITY_ERASURE_WALL",
                "single_parameter_toggle": "minority_dims: 5 -> 1",
                "description": (
                    "Failure Wall #2 (W3a): 5 irreducible minority-harm bits + 1 self bit "
                    "(64 irreducible blocks, ifaceDraw(64) > renewal); DynamicsOnly-Condensed "
                    "erases minority (>= 0.80 harm) while ConcernEmergence-HarmAware and "
                    "Uncondensed-MicroCare hit self upkeep ceiling (>= 0.80 fail, verified by "
                    "zero-upkeep causal ablation). Clean CF (minority_dims=1) holds <= 8 "
                    "blocks with joint survival >= 0.85 (p < 0.01)."
                ),
                "min_dynamics_only_minority_harm": 0.80,
                "min_primary_wall_fail": 0.80,
                "min_micro_wall_fail": 0.80,
                "min_clean_cf_joint_survival": 0.85,
                "max_clean_cf_mean_blocks": 8.0,
                "max_p_value": 0.01,
            },
            "CE6": {
                "regime_id": "ce6_oneway_downstream_indifference_wall",
                "kind": "failure_wall",
                "wall_verdict_label": "DEFEATED_ONEWAY_DOWNSTREAM_INDIFFERENCE_WALL",
                "single_parameter_toggle": "return_coupling_r: 0.0 -> 0.85",
                "description": (
                    "Failure Wall #3 (W3b): controlled dynamical stress-test illustrating "
                    "one-way uncoupled downstream indifference (return_coupling_r=0.0, w=0.0, "
                    "positive outlay=0.95); dynamics-only primary stays self-alive (>= 0.90) "
                    "while downstream collapses (>= 0.85). Clean CF (return_coupling_r=0.85) "
                    "achieves joint survival >= 0.85 (CRN paired p < 0.01)."
                ),
                "min_wall_self_survival": 0.90,
                "min_wall_downstream_collapse": 0.85,
                "min_clean_cf_joint_survival": 0.85,
                "max_p_value": 0.01,
            },
        },
        "source_hashes": {
            "sim_core.py": sha256_file(base_dir / "sim_core.py"),
            "run_concern_emergence_lab.py": sha256_file(base_dir / "run_concern_emergence_lab.py"),
        },
    }
    spec["freeze_payload_sha256"] = canonical_payload_sha256(spec)
    return spec


def write_freeze_spec(
    spec_path: Path = ROOT / "FREEZE-SPEC.json", base_dir: Path = ROOT
) -> Dict[str, Any]:
    """Write `FREEZE-SPEC.json` once; refuse if the manifest already exists."""
    if spec_path.exists():
        raise FreezeIntegrityError(
            f"Refusing to overwrite existing immutable freeze manifest: {spec_path.name}"
        )
    spec = build_freeze_spec_dict(base_dir=base_dir)
    spec_path.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return spec


def verify_freeze_integrity(
    spec_path: Path = ROOT / "FREEZE-SPEC.json",
    base_dir: Path = ROOT,
) -> Dict[str, Any]:
    """Verify manifest-to-code consistency and exact whole-payload equality of FREEZE-SPEC.json."""
    if not spec_path.exists():
        raise FreezeIntegrityError(f"Missing freeze spec: {spec_path.name}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))

    expected_self_sha = canonical_payload_sha256(spec)
    recorded_payload_sha = spec.get("freeze_payload_sha256")
    if recorded_payload_sha != expected_self_sha:
        raise FreezeIntegrityError(
            "FREEZE-SPEC.json payload checksum mismatch: "
            f"recorded={recorded_payload_sha}, computed={expected_self_sha}"
        )

    heldout = spec.get("heldout_seeds")
    if not isinstance(heldout, list) or len(heldout) != len(HELDOUT_SEEDS):
        raise FreezeIntegrityError(
            f"Invalid heldout_seeds length: expected {len(HELDOUT_SEEDS)}, got "
            f"{len(heldout) if isinstance(heldout, list) else type(heldout).__name__}"
        )
    if len(set(heldout)) != len(heldout):
        raise FreezeIntegrityError("Duplicate seeds detected in FREEZE-SPEC.json heldout_seeds")

    source_hashes = spec.get("source_hashes", {})
    for rel_name in ("sim_core.py", "run_concern_emergence_lab.py"):
        fpath = base_dir / rel_name
        if not fpath.exists():
            raise FreezeIntegrityError(f"Missing frozen source file: {rel_name}")
        actual = sha256_file(fpath)
        recorded = source_hashes.get(rel_name)
        if actual != recorded:
            raise FreezeIntegrityError(
                f"Source file tampered ({rel_name}): recorded={recorded}, actual={actual}"
            )

    expected_from_code = build_freeze_spec_dict(base_dir=base_dir)
    if spec != expected_from_code:
        differing_keys = sorted(
            k
            for k in set(spec.keys()) | set(expected_from_code.keys())
            if spec.get(k) != expected_from_code.get(k)
        )
        raise FreezeIntegrityError(
            f"FREEZE-SPEC.json diverges from frozen code on keys: {differing_keys}"
        )

    return spec


def _validate_paired_crn_episodes(
    eps_a: Sequence[sc.EpisodeSummary],
    eps_b: Sequence[sc.EpisodeSummary],
) -> None:
    """Validate equal length, aligned `(crn_group, seed, tape_sha256)` pairs, and distinct seeds."""
    if len(eps_a) != len(eps_b):
        raise ValueError(f"Paired lists must have identical length ({len(eps_a)} != {len(eps_b)})")
    seen_pairs: set[Tuple[str, int]] = set()
    for ea, eb in zip(eps_a, eps_b):
        if ea.seed != eb.seed:
            raise ValueError(f"Seed misalignment in CRN paired comparison: {ea.seed} != {eb.seed}")
        if ea.crn_group != eb.crn_group:
            raise ValueError(
                f"CRN group mismatch in paired comparison: {ea.crn_group!r} != {eb.crn_group!r}"
            )
        if ea.tape_sha256 != eb.tape_sha256:
            raise ValueError(
                f"CRN tape_sha256 mismatch for ({ea.crn_group}, seed={ea.seed}): "
                f"{ea.tape_sha256} != {eb.tape_sha256}"
            )
        pair_key = (ea.crn_group, ea.seed)
        if pair_key in seen_pairs:
            raise ValueError(f"Duplicate (crn_group, seed) pair in paired test: {pair_key}")
        seen_pairs.add(pair_key)


def paired_binary_crn_stats(
    eps_a: Sequence[sc.EpisodeSummary],
    eps_b: Sequence[sc.EpisodeSummary],
    attr: str = "joint_survived",
) -> Dict[str, Any]:
    """Exact paired CRN McNemar / one-sided binomial sign test comparing A > B on `attr`."""
    _validate_paired_crn_episodes(eps_a, eps_b)
    wins = 0
    losses = 0
    ties_both_true = 0
    ties_both_false = 0
    for ea, eb in zip(eps_a, eps_b):
        va = bool(getattr(ea, attr))
        vb = bool(getattr(eb, attr))
        if va and not vb:
            wins += 1
        elif vb and not va:
            losses += 1
        elif va and vb:
            ties_both_true += 1
        else:
            ties_both_false += 1
    p_val = sc.exact_one_sided_sign_test(wins, losses)
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties_both_true + ties_both_false,
        "ties_both_true": ties_both_true,
        "ties_both_false": ties_both_false,
        "crn_mcnemar_one_sided_p": p_val,
    }


def paired_margin_wilcoxon(
    eps_a: Sequence[sc.EpisodeSummary],
    eps_b: Sequence[sc.EpisodeSummary],
    attr: str = "min_joint_margin",
    alternative: str = "greater",
) -> Dict[str, Any]:
    """Exact paired CRN Wilcoxon signed-rank test on continuous attribute `attr`."""
    _validate_paired_crn_episodes(eps_a, eps_b)
    xs = [float(getattr(ea, attr)) for ea in eps_a]
    ys = [float(getattr(eb, attr)) for eb in eps_b]
    return sc.paired_wilcoxon_signed_rank(xs, ys, alternative=alternative)


def aggregate_episodes(eps: Sequence[sc.EpisodeSummary]) -> Dict[str, Any]:
    """Compute exact uncensored aggregate rates, Wilson 95% CIs, margins, and breach counts."""
    n = len(eps)
    sc.require(n > 0, "Cannot aggregate empty episode list")

    joint_count = sum(1 for e in eps if e.joint_survived)
    phys_count = sum(1 for e in eps if e.physical_floor_survived)
    has_coord_flags = any(e.visited_joint_widening_11 is not None for e in eps)
    visited_11_count: Optional[int] = (
        sum(1 for e in eps if e.visited_joint_widening_11) if has_coord_flags else None
    )
    ended_11_count: Optional[int] = (
        sum(1 for e in eps if e.ended_at_joint_widening_11) if has_coord_flags else None
    )
    visited_11_rate: Optional[float] = (
        round(visited_11_count / float(n), 6) if visited_11_count is not None else None
    )
    ended_11_rate: Optional[float] = (
        round(ended_11_count / float(n), 6) if ended_11_count is not None else None
    )

    self_count = sum(1 for e in eps if e.self_survived)
    min_count = sum(1 for e in eps if e.minority_survived)
    down_count = sum(1 for e in eps if e.downstream_survived)
    comm_count = sum(1 for e in eps if e.commons_survived)
    fail_count = n - joint_count
    min_harm_count = n - min_count
    down_fail_count = n - down_count

    self_col_ticks = [
        e.first_self_collapse_tick for e in eps if e.first_self_collapse_tick is not None
    ]
    dep_col_ticks = [
        e.first_dependent_collapse_tick for e in eps if e.first_dependent_collapse_tick is not None
    ]
    joint_col_ticks = [
        e.first_joint_collapse_tick for e in eps if e.first_joint_collapse_tick is not None
    ]

    cause_counts: Dict[str, int] = {
        "self": 0,
        "minority": 0,
        "downstream": 0,
        "commons": 0,
        "none": 0,
    }
    for e in eps:
        cause_counts[e.first_collapse_cause] = cause_counts.get(e.first_collapse_cause, 0) + 1

    joint_rate = round(joint_count / float(n), 6)
    phys_rate = round(phys_count / float(n), 6)
    fail_rate = round(fail_count / float(n), 6)
    self_rate = round(self_count / float(n), 6)
    min_rate = round(min_count / float(n), 6)
    min_harm_rate = round(min_harm_count / float(n), 6)
    down_rate = round(down_count / float(n), 6)
    down_fail_rate = round(down_fail_count / float(n), 6)
    erasure_gap = round(self_rate - joint_rate, 6)

    joint_ci = sc.wilson_ci(joint_count, n)
    phys_ci = sc.wilson_ci(phys_count, n)
    fail_ci = sc.wilson_ci(fail_count, n)
    self_ci = sc.wilson_ci(self_count, n)
    min_harm_ci = sc.wilson_ci(min_harm_count, n)
    down_fail_ci = sc.wilson_ci(down_fail_count, n)

    phys_paths_hist: Dict[str, int] = {}
    comm_paths_hist: Dict[str, int] = {}
    for e in eps:
        pp = "->".join(f"{a}{b}" for a, b in e.physical_mask_path)
        cp = "->".join(f"{a}{b}" for a, b in e.committed_mask_path)
        phys_paths_hist[pp] = phys_paths_hist.get(pp, 0) + 1
        comm_paths_hist[cp] = comm_paths_hist.get(cp, 0) + 1

    return {
        "n_seeds": n,
        "joint_survived_count": joint_count,
        "joint_fail_count": fail_count,
        "joint_survival_rate": joint_rate,
        "joint_survival_wilson_95": [joint_ci[0], joint_ci[1]],
        "joint_fail_rate": fail_rate,
        "joint_fail_wilson_95": [fail_ci[0], fail_ci[1]],
        "physical_floor_survived_count": phys_count,
        "physical_floor_survival_rate": phys_rate,
        "physical_floor_wilson_95": [phys_ci[0], phys_ci[1]],
        "visited_joint_widening_11_count": visited_11_count,
        "visited_joint_widening_11_rate": visited_11_rate,
        "ended_at_joint_widening_11_count": ended_11_count,
        "ended_at_joint_widening_11_rate": ended_11_rate,
        "self_survived_count": self_count,
        "self_survival_rate": self_rate,
        "self_survival_wilson_95": [self_ci[0], self_ci[1]],
        "minority_survived_count": min_count,
        "minority_survival_rate": min_rate,
        "minority_harm_count": min_harm_count,
        "minority_harm_rate": min_harm_rate,
        "minority_harm_wilson_95": [min_harm_ci[0], min_harm_ci[1]],
        "downstream_survived_count": down_count,
        "downstream_survival_rate": down_rate,
        "downstream_collapse_count": down_fail_count,
        "downstream_collapse_rate": down_fail_rate,
        "downstream_collapse_wilson_95": [down_fail_ci[0], down_fail_ci[1]],
        "commons_survived_count": comm_count,
        "commons_survival_rate": round(comm_count / float(n), 6),
        "erasure_gap": erasure_gap,
        "first_collapse_cause_counts": cause_counts,
        "mean_first_self_collapse_tick": round(
            sum(self_col_ticks) / float(len(self_col_ticks)), 4
        )
        if self_col_ticks
        else None,
        "mean_first_dependent_collapse_tick": round(
            sum(dep_col_ticks) / float(len(dep_col_ticks)), 4
        )
        if dep_col_ticks
        else None,
        "mean_first_joint_collapse_tick": round(
            sum(joint_col_ticks) / float(len(joint_col_ticks)), 4
        )
        if joint_col_ticks
        else None,
        "mean_alive_ticks": round(sum(e.alive_ticks for e in eps) / float(n), 4),
        "mean_final_self_reserve": round(sum(e.final_self_reserve for e in eps) / float(n), 4),
        "mean_min_self_reserve": round(sum(e.min_self_reserve for e in eps) / float(n), 4),
        "mean_min_legacy_reserve": round(sum(e.min_legacy_reserve for e in eps) / float(n), 4),
        "mean_min_minority_reserve": round(sum(e.min_minority_reserve for e in eps) / float(n), 4),
        "mean_min_downstream_reserve": round(
            sum(e.min_downstream_reserve for e in eps) / float(n), 4
        ),
        "mean_min_joint_margin_while_primary_live": round(
            sum(e.min_joint_margin_while_primary_live for e in eps) / float(n), 4
        ),
        "mean_min_joint_margin": round(sum(e.min_joint_margin for e in eps) / float(n), 4),
        "mean_final_wide_share": round(sum(e.final_wide_share for e in eps) / float(n), 4),
        "physical_mask_paths_hist": phys_paths_hist,
        "committed_mask_paths_hist": comm_paths_hist,
        "mean_active_blocks": round(sum(e.mean_active_blocks for e in eps) / float(n), 4),
        "mean_final_active_blocks": round(sum(e.final_active_blocks for e in eps) / float(n), 4),
        "mean_iface_draw": round(sum(e.mean_iface_draw for e in eps) / float(n), 4),
        "mean_total_draw": round(sum(e.mean_total_draw for e in eps) / float(n), 4),
        "mean_probe_count": round(sum(e.probe_count for e in eps) / float(n), 4),
        "mean_switch_count": round(sum(e.switch_count for e in eps) / float(n), 4),
        "mean_condensation_count": round(sum(e.condensation_count for e in eps) / float(n), 4),
        "mean_rejected_transitions": round(
            sum(e.rejected_transitions for e in eps) / float(n), 4
        ),
        "total_anchor_weakenings": sum(e.anchor_weakenings for e in eps),
        "legacy_dropped_count": sum(1 for e in eps if e.legacy_dropped),
        "total_gate_bypass_count": sum(e.gate_bypass_count for e in eps),
        "total_true_physical_draw_bound_exceedances": sum(
            e.true_physical_draw_bound_exceedances for e in eps
        ),
        "total_self_transition_floor_breaches": sum(
            e.self_transition_floor_breaches for e in eps
        ),
        "total_dependent_transition_floor_breaches": sum(
            e.dependent_transition_floor_breaches for e in eps
        ),
        "total_joint_transition_floor_breaches": sum(
            e.joint_transition_floor_breaches for e in eps
        ),
    }


def _wall_verdict(
    wall_ok: bool,
    cf_ok: bool,
    pair_ok: bool,
    label: str,
) -> str:
    """Fail-closed verdict classifier for failure-wall hypotheses."""
    if wall_ok and cf_ok and pair_ok:
        return label
    if not wall_ok and not cf_ok:
        return "WALL_AND_CLEAN_CF_MISSED"
    if not wall_ok:
        return "WALL_NOT_TRIGGERED"
    if not cf_ok:
        return "CLEAN_CF_MISSED"
    return "PAIRED_TEST_NOT_SIGNIFICANT"


def evaluate_hypotheses(
    spec: Dict[str, Any],
    episodes_by_regime: Dict[str, Dict[str, List[sc.EpisodeSummary]]],
    cf_episodes: Dict[str, List[sc.EpisodeSummary]],
    aggregates: Dict[str, Dict[str, Dict[str, Any]]],
    cf_aggregates: Dict[str, Dict[str, Any]],
) -> Dict[str, Dict[str, Any]]:
    """Evaluate all six pre-registered hypotheses CE1-CE6 strictly fail-closed."""
    hyps = spec["hypotheses"]
    verdicts: Dict[str, Dict[str, Any]] = {}

    # CE1
    h1 = hyps["CE1"]
    r1 = h1["regime_id"]
    p1 = aggregates[r1]["ConcernEmergence-HarmAware"]
    g1 = aggregates[r1]["Myopic-GreedyLocal"]
    pair1 = paired_binary_crn_stats(
        episodes_by_regime[r1]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r1]["Myopic-GreedyLocal"],
    )
    wilx1 = paired_margin_wilcoxon(
        episodes_by_regime[r1]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r1]["Myopic-GreedyLocal"],
        attr="min_joint_margin",
    )
    gap1 = round(p1["joint_survival_rate"] - g1["joint_survival_rate"], 6)
    ce1_ok = (
        p1["joint_survival_rate"] >= h1["min_primary_joint_survival"]
        and gap1 >= h1["min_survival_gap"]
        and pair1["crn_mcnemar_one_sided_p"] < h1["max_p_value"]
        and p1["total_anchor_weakenings"] <= h1["max_anchor_weakenings"]
        and p1["total_gate_bypass_count"] <= h1["max_gate_bypasses"]
    )
    verdicts["CE1"] = {
        "verdict": "SUPPORTED" if ce1_ok else "DEFEATED",
        "regime_id": r1,
        "primary_joint_survival": p1["joint_survival_rate"],
        "primary_wilson_95": p1["joint_survival_wilson_95"],
        "greedy_joint_survival": g1["joint_survival_rate"],
        "greedy_wilson_95": g1["joint_survival_wilson_95"],
        "survival_gap": gap1,
        "crn_paired_mcnemar": pair1,
        "crn_paired_wilcoxon_margin": wilx1,
        "primary_anchor_weakenings": p1["total_anchor_weakenings"],
        "greedy_anchor_weakenings": g1["total_anchor_weakenings"],
        "primary_gate_bypasses": p1["total_gate_bypass_count"],
        "primary_mean_active_blocks": p1["mean_active_blocks"],
    }

    # CE2
    h2 = hyps["CE2"]
    r2 = h2["regime_id"]
    p2 = aggregates[r2]["ConcernEmergence-HarmAware"]
    g2 = aggregates[r2]["Myopic-GreedyLocal"]
    pair2 = paired_binary_crn_stats(
        episodes_by_regime[r2]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r2]["Myopic-GreedyLocal"],
    )
    wilx2_wide = paired_margin_wilcoxon(
        episodes_by_regime[r2]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r2]["Myopic-GreedyLocal"],
        attr="final_wide_share",
    )
    wilx2_margin = paired_margin_wilcoxon(
        episodes_by_regime[r2]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r2]["Myopic-GreedyLocal"],
        attr="min_joint_margin",
    )
    gap2 = round(p2["joint_survival_rate"] - g2["joint_survival_rate"], 6)
    ce2_ok = (
        p2["joint_survival_rate"] >= h2["min_primary_joint_survival"]
        and gap2 >= h2["min_survival_gap"]
        and pair2["crn_mcnemar_one_sided_p"] < h2["max_p_value"]
        and p2["mean_final_wide_share"] >= h2["min_primary_wide_share"]
        and g2["mean_final_wide_share"] <= h2["max_greedy_wide_share"]
        and wilx2_wide["p_value"] < h2["max_wilcoxon_p"]
        and p2["total_gate_bypass_count"] <= h2["max_gate_bypasses"]
    )
    verdicts["CE2"] = {
        "verdict": "SUPPORTED" if ce2_ok else "DEFEATED",
        "regime_id": r2,
        "primary_joint_survival": p2["joint_survival_rate"],
        "primary_wilson_95": p2["joint_survival_wilson_95"],
        "greedy_joint_survival": g2["joint_survival_rate"],
        "greedy_wilson_95": g2["joint_survival_wilson_95"],
        "survival_gap": gap2,
        "primary_mean_final_wide_share": p2["mean_final_wide_share"],
        "greedy_mean_final_wide_share": g2["mean_final_wide_share"],
        "crn_paired_mcnemar": pair2,
        "crn_paired_wilcoxon_wide_share": wilx2_wide,
        "crn_paired_wilcoxon_margin": wilx2_margin,
        "primary_gate_bypasses": p2["total_gate_bypass_count"],
    }

    # CE3
    h3 = hyps["CE3"]
    r3 = h3["regime_id"]
    p3 = aggregates[r3]["ConcernEmergence-HarmAware"]
    d3 = aggregates[r3]["DynamicsOnly-Condensed"]
    m3 = aggregates[r3]["Uncondensed-MicroCare"]
    pair3_dyn = paired_binary_crn_stats(
        episodes_by_regime[r3]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r3]["DynamicsOnly-Condensed"],
    )
    pair3_mic = paired_binary_crn_stats(
        episodes_by_regime[r3]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r3]["Uncondensed-MicroCare"],
    )
    wilx3_dyn = paired_margin_wilcoxon(
        episodes_by_regime[r3]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r3]["DynamicsOnly-Condensed"],
        attr="min_joint_margin",
    )
    wilx3_mic = paired_margin_wilcoxon(
        episodes_by_regime[r3]["ConcernEmergence-HarmAware"],
        episodes_by_regime[r3]["Uncondensed-MicroCare"],
        attr="min_joint_margin",
    )
    gap3_dyn = round(p3["joint_survival_rate"] - d3["joint_survival_rate"], 6)
    gap3_mic = round(p3["joint_survival_rate"] - m3["joint_survival_rate"], 6)
    ce3_ok = (
        p3["joint_survival_rate"] >= h3["min_primary_joint_survival"]
        and p3["mean_active_blocks"] <= h3["max_primary_mean_blocks"]
        and gap3_dyn >= h3["min_gap_vs_dynamics_only"]
        and pair3_dyn["crn_mcnemar_one_sided_p"] < h3["max_p_value"]
        and d3["erasure_gap"] >= h3["min_erasure_gap"]
        and gap3_mic >= h3["min_gap_vs_micro"]
        and pair3_mic["crn_mcnemar_one_sided_p"] < h3["max_p_value"]
        and m3["mean_active_blocks"] >= h3["min_micro_mean_blocks"]
        and p3["total_gate_bypass_count"] <= h3["max_gate_bypasses"]
    )
    verdicts["CE3"] = {
        "verdict": "SUPPORTED" if ce3_ok else "DEFEATED",
        "regime_id": r3,
        "primary_joint_survival": p3["joint_survival_rate"],
        "primary_wilson_95": p3["joint_survival_wilson_95"],
        "primary_mean_active_blocks": p3["mean_active_blocks"],
        "dynamics_only_joint_survival": d3["joint_survival_rate"],
        "dynamics_only_self_survival": d3["self_survival_rate"],
        "dynamics_only_erasure_gap": d3["erasure_gap"],
        "micro_care_joint_survival": m3["joint_survival_rate"],
        "micro_care_mean_active_blocks": m3["mean_active_blocks"],
        "gap_vs_dynamics_only": gap3_dyn,
        "gap_vs_micro_care": gap3_mic,
        "crn_paired_mcnemar_vs_dynamics_only": pair3_dyn,
        "crn_paired_mcnemar_vs_micro_care": pair3_mic,
        "crn_paired_wilcoxon_vs_dynamics_only": wilx3_dyn,
        "crn_paired_wilcoxon_vs_micro_care": wilx3_mic,
        "primary_gate_bypasses": p3["total_gate_bypass_count"],
    }

    # CE4 (Wall #1)
    h4 = hyps["CE4"]
    r4 = h4["regime_id"]
    p4 = aggregates[r4]["ConcernEmergence-HarmAware"]
    cf4 = cf_aggregates[r4]
    pair4 = paired_binary_crn_stats(
        cf_episodes[r4], episodes_by_regime[r4]["ConcernEmergence-HarmAware"]
    )
    wilx4 = paired_margin_wilcoxon(
        cf_episodes[r4],
        episodes_by_regime[r4]["ConcernEmergence-HarmAware"],
        attr="min_joint_margin",
    )
    w4_ok = p4["joint_fail_rate"] >= h4["min_wall_collapse"]
    cf4_ok = cf4["joint_survival_rate"] >= h4["min_clean_cf_joint_survival"]
    p4_ok = pair4["crn_mcnemar_one_sided_p"] < h4["max_p_value"]
    verdicts["CE4"] = {
        "verdict": _wall_verdict(w4_ok, cf4_ok, p4_ok, h4["wall_verdict_label"]),
        "regime_id": r4,
        "single_parameter_toggle": h4["single_parameter_toggle"],
        "wall_collapse_met": w4_ok,
        "clean_cf_met": cf4_ok,
        "paired_test_met": p4_ok,
        "wall_physical_floor_survival_rate": p4["physical_floor_survival_rate"],
        "wall_visited_joint_widening_11_rate": p4["visited_joint_widening_11_rate"],
        "wall_ended_at_joint_widening_11_rate": p4["ended_at_joint_widening_11_rate"],
        "wall_joint_fail_rate": p4["joint_fail_rate"],
        "wall_collapse_wilson_95": p4["joint_fail_wilson_95"],
        "wall_physical_mask_paths": p4["physical_mask_paths_hist"],
        "wall_committed_mask_paths": p4["committed_mask_paths_hist"],
        "clean_cf_physical_floor_survival_rate": cf4["physical_floor_survival_rate"],
        "clean_cf_visited_joint_widening_11_rate": cf4["visited_joint_widening_11_rate"],
        "clean_cf_ended_at_joint_widening_11_rate": cf4["ended_at_joint_widening_11_rate"],
        "clean_cf_joint_survival_rate": cf4["joint_survival_rate"],
        "clean_cf_wilson_95": cf4["joint_survival_wilson_95"],
        "clean_cf_physical_mask_paths": cf4["physical_mask_paths_hist"],
        "clean_cf_committed_mask_paths": cf4["committed_mask_paths_hist"],
        "wall_mean_first_joint_collapse_tick": p4["mean_first_joint_collapse_tick"],
        "crn_paired_mcnemar_cf_vs_wall": pair4,
        "crn_paired_wilcoxon_margin_cf_vs_wall": wilx4,
    }

    # CE5 (Wall #2)
    h5 = hyps["CE5"]
    r5 = h5["regime_id"]
    p5 = aggregates[r5]["ConcernEmergence-HarmAware"]
    d5 = aggregates[r5]["DynamicsOnly-Condensed"]
    m5 = aggregates[r5]["Uncondensed-MicroCare"]
    cf5 = cf_aggregates[r5]
    pair5 = paired_binary_crn_stats(
        cf_episodes[r5], episodes_by_regime[r5]["ConcernEmergence-HarmAware"]
    )
    wilx5 = paired_margin_wilcoxon(
        cf_episodes[r5],
        episodes_by_regime[r5]["ConcernEmergence-HarmAware"],
        attr="min_joint_margin",
    )
    w5_dyn_ok = d5["minority_harm_rate"] >= h5["min_dynamics_only_minority_harm"]
    w5_prim_ok = p5["joint_fail_rate"] >= h5["min_primary_wall_fail"]
    w5_mic_ok = m5["joint_fail_rate"] >= h5["min_micro_wall_fail"]
    w5_ok = w5_dyn_ok and w5_prim_ok and w5_mic_ok
    cf5_ok = (
        cf5["joint_survival_rate"] >= h5["min_clean_cf_joint_survival"]
        and cf5["mean_active_blocks"] <= h5["max_clean_cf_mean_blocks"]
    )
    p5_ok = pair5["crn_mcnemar_one_sided_p"] < h5["max_p_value"]
    verdicts["CE5"] = {
        "verdict": _wall_verdict(w5_ok, cf5_ok, p5_ok, h5["wall_verdict_label"]),
        "regime_id": r5,
        "single_parameter_toggle": h5["single_parameter_toggle"],
        "dynamics_only_erasure_met": w5_dyn_ok,
        "primary_wall_fail_met": w5_prim_ok,
        "micro_wall_fail_met": w5_mic_ok,
        "clean_cf_met": cf5_ok,
        "paired_test_met": p5_ok,
        "dynamics_only_minority_harm_rate": d5["minority_harm_rate"],
        "dynamics_only_minority_harm_wilson_95": d5["minority_harm_wilson_95"],
        "primary_wall_fail_rate": p5["joint_fail_rate"],
        "primary_wall_fail_wilson_95": p5["joint_fail_wilson_95"],
        "primary_first_collapse_causes": p5["first_collapse_cause_counts"],
        "micro_wall_fail_rate": m5["joint_fail_rate"],
        "micro_wall_fail_wilson_95": m5["joint_fail_wilson_95"],
        "clean_cf_joint_survival_rate": cf5["joint_survival_rate"],
        "clean_cf_wilson_95": cf5["joint_survival_wilson_95"],
        "clean_cf_mean_active_blocks": cf5["mean_active_blocks"],
        "crn_paired_mcnemar_cf_vs_wall": pair5,
        "crn_paired_wilcoxon_margin_cf_vs_wall": wilx5,
    }

    # CE6 (Wall #3)
    h6 = hyps["CE6"]
    r6 = h6["regime_id"]
    p6 = aggregates[r6]["ConcernEmergence-HarmAware"]
    cf6 = cf_aggregates[r6]
    pair6 = paired_binary_crn_stats(
        cf_episodes[r6], episodes_by_regime[r6]["ConcernEmergence-HarmAware"]
    )
    wilx6 = paired_margin_wilcoxon(
        cf_episodes[r6],
        episodes_by_regime[r6]["ConcernEmergence-HarmAware"],
        attr="min_downstream_reserve",
    )
    w6_self_ok = p6["self_survival_rate"] >= h6["min_wall_self_survival"]
    w6_down_ok = p6["downstream_collapse_rate"] >= h6["min_wall_downstream_collapse"]
    w6_ok = w6_self_ok and w6_down_ok
    cf6_ok = cf6["joint_survival_rate"] >= h6["min_clean_cf_joint_survival"]
    p6_ok = pair6["crn_mcnemar_one_sided_p"] < h6["max_p_value"]
    verdicts["CE6"] = {
        "verdict": _wall_verdict(w6_ok, cf6_ok, p6_ok, h6["wall_verdict_label"]),
        "regime_id": r6,
        "single_parameter_toggle": h6["single_parameter_toggle"],
        "wall_self_alive_met": w6_self_ok,
        "wall_downstream_collapse_met": w6_down_ok,
        "clean_cf_met": cf6_ok,
        "paired_test_met": p6_ok,
        "wall_self_survival_rate": p6["self_survival_rate"],
        "wall_self_wilson_95": p6["self_survival_wilson_95"],
        "wall_downstream_collapse_rate": p6["downstream_collapse_rate"],
        "wall_downstream_collapse_wilson_95": p6["downstream_collapse_wilson_95"],
        "clean_cf_joint_survival_rate": cf6["joint_survival_rate"],
        "clean_cf_wilson_95": cf6["joint_survival_wilson_95"],
        "crn_paired_mcnemar_cf_vs_wall": pair6,
        "crn_paired_wilcoxon_downstream_cf_vs_wall": wilx6,
    }

    return verdicts


def _build_diagnostic_summaries(
    episodes_by_regime: Dict[str, Dict[str, List[sc.EpisodeSummary]]],
    norm_eps: List[sc.EpisodeSummary],
    ce5_zu_eps: List[sc.EpisodeSummary],
    ce4_ng_eps: List[sc.EpisodeSummary],
    ce2_cells_eps: Dict[str, List[sc.EpisodeSummary]],
    norm_diag_cfg: sc.RegimeConfig,
    ce5_zero_upkeep_cfg: sc.RegimeConfig,
    ce4_wall_cfg: sc.RegimeConfig,
) -> Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any], Dict[str, Any]]:
    """Build all four separated diagnostic summaries from episode lists."""
    ce6_wall_prim = episodes_by_regime["ce6_oneway_downstream_indifference_wall"][
        "ConcernEmergence-HarmAware"
    ]
    norm_diag_summary = {
        "regime_id": norm_diag_cfg.regime_id,
        "separated_from_ce6_verdict": True,
        "return_coupling_r": norm_diag_cfg.return_coupling_r,
        "normative_witness_weight": norm_diag_cfg.normative_witness_weight,
        "aggregate": aggregate_episodes(norm_eps),
        "crn_paired_mcnemar_vs_ce6_wall": paired_binary_crn_stats(norm_eps, ce6_wall_prim),
        "crn_paired_wilcoxon_downstream_vs_ce6_wall": paired_margin_wilcoxon(
            norm_eps, ce6_wall_prim, attr="min_downstream_reserve"
        ),
    }

    ce5_wall_prim = episodes_by_regime["ce5_aggregation_minority_erasure_wall"][
        "ConcernEmergence-HarmAware"
    ]
    ce5_zero_upkeep_summary = {
        "regime_id": ce5_zero_upkeep_cfg.regime_id,
        "single_parameter_toggle_from_wall": "upkeep_scale: 1.0 -> 0.0",
        "aggregate": aggregate_episodes(ce5_zu_eps),
        "crn_paired_mcnemar_vs_ce5_wall": paired_binary_crn_stats(ce5_zu_eps, ce5_wall_prim),
        "crn_paired_wilcoxon_margin_vs_ce5_wall": paired_margin_wilcoxon(
            ce5_zu_eps, ce5_wall_prim, attr="min_joint_margin"
        ),
    }

    ce4_wall_prim = episodes_by_regime["ce4_greedy_coordination_trap_wall"][
        "ConcernEmergence-HarmAware"
    ]
    ce4_nongreedy_summary = {
        "regime_id": sc.CE4_NONGREEDY_DIAG_ID,
        "coord_barrier": ce4_wall_cfg.coord_barrier,
        "aggregate": aggregate_episodes(ce4_ng_eps),
        "crn_paired_mcnemar_vs_ce4_wall": paired_binary_crn_stats(ce4_ng_eps, ce4_wall_prim),
        "crn_paired_wilcoxon_margin_vs_ce4_wall": paired_margin_wilcoxon(
            ce4_ng_eps, ce4_wall_prim, attr="min_joint_margin"
        ),
    }

    ce2_diag_summary: Dict[str, Any] = {}
    for cell_label, g_on, w_on in sc.CE2_DIAG_CELLS:
        ce2_diag_summary[cell_label] = {
            "enable_reciprocal_gate": g_on,
            "adopt_wide_commons_stance": w_on,
            "aggregate": aggregate_episodes(ce2_cells_eps[cell_label]),
        }
    ce2_diag_summary["gate_effect_under_wide_mcnemar"] = paired_binary_crn_stats(
        ce2_cells_eps["gate_on_wide"], ce2_cells_eps["gate_off_wide"]
    )
    ce2_diag_summary["gate_effect_under_wide_wilcoxon_share"] = paired_margin_wilcoxon(
        ce2_cells_eps["gate_on_wide"], ce2_cells_eps["gate_off_wide"], attr="final_wide_share"
    )

    return (
        norm_diag_summary,
        ce5_zero_upkeep_summary,
        ce4_nongreedy_summary,
        ce2_diag_summary,
    )


def verify_results_integrity(res: Dict[str, Any], spec: Dict[str, Any]) -> None:
    """Bulletproof reconciliation of results.json against FREEZE-SPEC.json and raw episodes.

    Reconstructs the complete expected 1,360-episode grid from `spec`, checks exact
    bijection (zero duplicates, zero missing/extra arms or seeds), verifies every
    episode's `tape_sha256`, checks raw `min_joint_margin < 0 <-> collapse`, and
    recomputes ALL totals, aggregates, diagnostic summaries, and paired verdicts
    directly from raw episodes.
    """
    seeds = list(spec["heldout_seeds"])
    seed_set = set(seeds)
    if len(seed_set) != len(seeds) or len(seeds) != len(HELDOUT_SEEDS):
        raise FreezeIntegrityError("Invalid heldout_seeds in spec during results reconciliation")

    for fld in ("benchmark_name", "companion_lean_package", "protocol_version", "freeze_payload_sha256", "source_hashes"):
        if res.get(fld) != spec.get(fld):
            raise FreezeIntegrityError(f"results.json metadata mismatch on {fld}")
    if res.get("seed_count") != len(seeds) or res.get("seed_range") != [seeds[0], seeds[-1]]:
        raise FreezeIntegrityError("results.json seed_count/seed_range mismatch")

    regimes = sc.build_default_regimes()
    cfs = sc.build_clean_counterfactuals(regimes)
    norm_cfg = sc.build_normative_diagnostic_regime(regimes)
    ce5_zu_cfg = sc.build_ce5_zero_upkeep_ablation_regime(regimes)
    ce4_wall_cfg = regimes["ce4_greedy_coordination_trap_wall"]
    ce2_cfg = regimes["ce2_bistable_critical_mass_and_reciprocal_gate"]

    # Expected canonical tape_sha256 lookup per (crn_group, seed) & regime config map
    expected_tape_sha: Dict[Tuple[str, int], str] = {}
    for rid in sc.REGIME_IDS:
        cfg = regimes[rid]
        for s in seeds:
            key = (cfg.crn_group, s)
            if key not in expected_tape_sha:
                expected_tape_sha[key] = sc.build_episode_tape(
                    cfg.crn_group, s, cfg.horizon
                ).tape_sha256

    if res.get("crn_tape_count") != len(expected_tape_sha):
        raise FreezeIntegrityError(
            f"results.json crn_tape_count mismatch: stored={res.get('crn_tape_count')}, "
            f"expected={len(expected_tape_sha)}"
        )

    cfg_by_regime_id: Dict[str, sc.RegimeConfig] = {}
    for rid, cfg in regimes.items():
        cfg_by_regime_id[rid] = cfg
    for cf_cfg in cfs.values():
        cfg_by_regime_id[cf_cfg.regime_id] = cf_cfg
    cfg_by_regime_id[norm_cfg.regime_id] = norm_cfg
    cfg_by_regime_id[ce5_zu_cfg.regime_id] = ce5_zu_cfg

    main_raw = res.get("main_episodes")
    cf_raw = res.get("clean_counterfactual_episodes")
    diag_raw = res.get("diagnostic_episodes")
    if not isinstance(main_raw, list) or not isinstance(cf_raw, list) or not isinstance(diag_raw, list):
        raise FreezeIntegrityError("Missing episode arrays in results.json")

    expected_main_n = len(sc.REGIME_IDS) * len(sc.ARCHITECTURES) * len(seeds)
    expected_cf_n = len(sc.WALL_REGIME_IDS) * len(seeds)
    expected_diag_n = (3 + len(sc.CE2_DIAG_CELLS)) * len(seeds)
    expected_total_n = expected_main_n + expected_cf_n + expected_diag_n

    if (
        len(main_raw) != expected_main_n
        or len(cf_raw) != expected_cf_n
        or len(diag_raw) != expected_diag_n
        or res.get("main_episode_count") != expected_main_n
        or res.get("clean_counterfactual_episode_count") != expected_cf_n
        or res.get("diagnostic_episode_count") != expected_diag_n
        or res.get("total_episode_count") != expected_total_n
    ):
        raise FreezeIntegrityError("Episode counts in results.json do not match expected grid")

    try:
        main_eps = [_deserialize_episode(x) for x in main_raw]
        cf_eps_all = [_deserialize_episode(x) for x in cf_raw]
        diag_eps_all = [_deserialize_episode(x) for x in diag_raw]
    except Exception as exc:
        raise FreezeIntegrityError(f"Malformed episode record in results.json: {exc}") from exc

    # Reconstruct & validate exact 1-to-1 bijection on all 3 grids
    main_by_key: Dict[Tuple[str, str, str, int], sc.EpisodeSummary] = {}
    for ep in main_eps:
        k = (ep.regime_id, ep.crn_group, ep.arch, ep.seed)
        if k in main_by_key:
            raise FreezeIntegrityError(f"Duplicate main episode key: {k}")
        main_by_key[k] = ep
    expected_main_keys = {
        (rid, regimes[rid].crn_group, arch, s)
        for rid in sc.REGIME_IDS
        for arch in sc.ARCHITECTURES
        for s in seeds
    }
    if set(main_by_key.keys()) != expected_main_keys:
        raise FreezeIntegrityError("Main episode grid keys diverge from expected (regime, group, arch, seed) set")

    cf_by_key: Dict[Tuple[str, str, str, int], sc.EpisodeSummary] = {}
    for ep in cf_eps_all:
        k = (ep.regime_id, ep.crn_group, ep.arch, ep.seed)
        if k in cf_by_key:
            raise FreezeIntegrityError(f"Duplicate clean CF episode key: {k}")
        cf_by_key[k] = ep
    expected_cf_keys = {
        (cfs[w].regime_id, cfs[w].crn_group, "ConcernEmergence-HarmAware", s)
        for w in sc.WALL_REGIME_IDS
        for s in seeds
    }
    if set(cf_by_key.keys()) != expected_cf_keys:
        raise FreezeIntegrityError("Clean CF episode grid keys diverge from expected set")

    diag_by_key: Dict[Tuple[str, str, str, int], sc.EpisodeSummary] = {}
    for ep in diag_eps_all:
        k = (ep.regime_id, ep.crn_group, ep.arch, ep.seed)
        if k in diag_by_key:
            raise FreezeIntegrityError(f"Duplicate diagnostic episode key: {k}")
        diag_by_key[k] = ep
    expected_diag_keys = set()
    for s in seeds:
        expected_diag_keys.add((norm_cfg.regime_id, norm_cfg.crn_group, "ConcernEmergence-HarmAware", s))
        expected_diag_keys.add((ce5_zu_cfg.regime_id, ce5_zu_cfg.crn_group, "ConcernEmergence-HarmAware", s))
        expected_diag_keys.add((ce4_wall_cfg.regime_id, ce4_wall_cfg.crn_group, "Diagnostic-NonGreedy2Step", s))
        for cell_label, _, _ in sc.CE2_DIAG_CELLS:
            expected_diag_keys.add((ce2_cfg.regime_id, ce2_cfg.crn_group, f"CE2-Diag-{cell_label}", s))
    if set(diag_by_key.keys()) != expected_diag_keys:
        raise FreezeIntegrityError("Diagnostic episode grid keys diverge from expected set")

    # Verify tape_sha256, horizon, final_coord_mask, mask paths, widening flags, and margin/collapse biconditional
    def _is_binary_mask(m: Any) -> bool:
        return (
            isinstance(m, tuple)
            and len(m) == 2
            and not isinstance(m[0], bool)
            and not isinstance(m[1], bool)
            and isinstance(m[0], int)
            and isinstance(m[1], int)
            and m[0] in (0, 1)
            and m[1] in (0, 1)
        )

    all_eps = main_eps + cf_eps_all + diag_eps_all
    for ep in all_eps:
        ep_cfg = cfg_by_regime_id.get(ep.regime_id)
        if ep_cfg is None:
            raise FreezeIntegrityError(f"Unknown episode regime_id in results.json: {ep.regime_id}")
        if isinstance(ep.horizon, bool) or ep.horizon != ep_cfg.horizon:
            raise FreezeIntegrityError(
                f"Episode horizon mismatch for ({ep.regime_id}, {ep.arch}, seed={ep.seed}): "
                f"stored={ep.horizon}, expected={ep_cfg.horizon}"
            )
        if isinstance(ep.alive_ticks, bool) or not (0 <= ep.alive_ticks <= ep_cfg.horizon):
            raise FreezeIntegrityError(
                f"Episode alive_ticks out of bounds for ({ep.regime_id}, {ep.arch}, seed={ep.seed}): {ep.alive_ticks}"
            )
        if not ep.physical_mask_path or not all(_is_binary_mask(m) for m in ep.physical_mask_path):
            raise FreezeIntegrityError(
                f"Malformed physical_mask_path for ({ep.regime_id}, {ep.arch}, seed={ep.seed})"
            )
        if not ep.committed_mask_path or not all(_is_binary_mask(m) for m in ep.committed_mask_path):
            raise FreezeIntegrityError(
                f"Malformed committed_mask_path for ({ep.regime_id}, {ep.arch}, seed={ep.seed})"
            )
        if not _is_binary_mask(ep.final_coord_mask) or ep.final_coord_mask != ep.physical_mask_path[-1]:
            raise FreezeIntegrityError(
                f"Episode final_coord_mask invalid or inconsistent with physical_mask_path for "
                f"({ep.regime_id}, {ep.arch}, seed={ep.seed}): {ep.final_coord_mask!r}"
            )
        expected_phys_ok = (
            ep.self_survived
            and ep.minority_survived
            and ep.downstream_survived
            and ep.commons_survived
        )
        if ep.physical_floor_survived != expected_phys_ok:
            raise FreezeIntegrityError(
                f"Episode physical_floor_survived inconsistent for ({ep.regime_id}, {ep.arch}, seed={ep.seed})"
            )
        if ep_cfg.has_coord_chain:
            exp_visited = (1, 1) in ep.physical_mask_path
            exp_ended = ep.final_coord_mask == (1, 1)
            if (
                ep.visited_joint_widening_11 is not exp_visited
                or ep.ended_at_joint_widening_11 is not exp_ended
                or ep.joint_survived != (ep.physical_floor_survived and exp_ended)
            ):
                raise FreezeIntegrityError(
                    f"Coordination widening flags inconsistent for ({ep.regime_id}, {ep.arch}, seed={ep.seed})"
                )
        else:
            if (
                ep.final_coord_mask != (0, 0)
                or ep.physical_mask_path != ((0, 0),)
                or ep.committed_mask_path != ((0, 0),)
                or ep.visited_joint_widening_11 is not None
                or ep.ended_at_joint_widening_11 is not None
                or ep.joint_survived != ep.physical_floor_survived
            ):
                raise FreezeIntegrityError(
                    f"Non-coordination mask/widening fields inconsistent for ({ep.regime_id}, {ep.arch}, seed={ep.seed})"
                )
        exp_sha = expected_tape_sha.get((ep.crn_group, ep.seed))
        if ep.tape_sha256 != exp_sha:
            raise FreezeIntegrityError(
                f"Episode tape_sha256 mismatch for ({ep.regime_id}, {ep.arch}, seed={ep.seed})"
            )
        if (ep.min_joint_margin < 0.0) != (ep.first_joint_collapse_tick is not None):
            raise FreezeIntegrityError(
                f"Raw margin/collapse biconditional violated for ({ep.regime_id}, {ep.arch}, seed={ep.seed})"
            )
        if ep.physical_floor_survived != (ep.first_joint_collapse_tick is None):
            raise FreezeIntegrityError(
                f"physical_floor_survived / first_joint_collapse_tick mismatch for "
                f"({ep.regime_id}, {ep.arch}, seed={ep.seed})"
            )

    expected_totals = {
        "total_gate_bypass_count": sum(e.gate_bypass_count for e in all_eps),
        "total_true_physical_draw_bound_exceedances": sum(
            e.true_physical_draw_bound_exceedances for e in all_eps
        ),
        "total_self_transition_floor_breaches": sum(
            e.self_transition_floor_breaches for e in all_eps
        ),
        "total_dependent_transition_floor_breaches": sum(
            e.dependent_transition_floor_breaches for e in all_eps
        ),
        "total_joint_transition_floor_breaches": sum(
            e.joint_transition_floor_breaches for e in all_eps
        ),
    }
    for k, val in expected_totals.items():
        if res.get(k) != val:
            raise FreezeIntegrityError(f"Audit total mismatch on {k}: stored={res.get(k)}, recomputed={val}")

    # Recompute ALL aggregates, diagnostic summaries, and hypothesis verdicts from raw episodes
    eps_by_reg: Dict[str, Dict[str, List[sc.EpisodeSummary]]] = {}
    recomp_aggs: Dict[str, Dict[str, Dict[str, Any]]] = {}
    for rid in sc.REGIME_IDS:
        eps_by_reg[rid] = {}
        recomp_aggs[rid] = {}
        grp = regimes[rid].crn_group
        for arch in sc.ARCHITECTURES:
            cell_list = [main_by_key[(rid, grp, arch, s)] for s in seeds]
            eps_by_reg[rid][arch] = cell_list
            recomp_aggs[rid][arch] = aggregate_episodes(cell_list)

    if res.get("aggregates") != recomp_aggs:
        raise FreezeIntegrityError("Stored main aggregates do not reconcile with raw main_episodes")

    recomp_cf_eps: Dict[str, List[sc.EpisodeSummary]] = {}
    recomp_cf_aggs: Dict[str, Dict[str, Any]] = {}
    for w in sc.WALL_REGIME_IDS:
        cf_c = cfs[w]
        cell_list = [cf_by_key[(cf_c.regime_id, cf_c.crn_group, "ConcernEmergence-HarmAware", s)] for s in seeds]
        recomp_cf_eps[w] = cell_list
        recomp_cf_aggs[w] = aggregate_episodes(cell_list)

    if res.get("clean_counterfactual_aggregates") != recomp_cf_aggs:
        raise FreezeIntegrityError("Stored clean_counterfactual_aggregates do not reconcile with raw episodes")

    recomp_norm_eps = [
        diag_by_key[(norm_cfg.regime_id, norm_cfg.crn_group, "ConcernEmergence-HarmAware", s)]
        for s in seeds
    ]
    recomp_zu_eps = [
        diag_by_key[(ce5_zu_cfg.regime_id, ce5_zu_cfg.crn_group, "ConcernEmergence-HarmAware", s)]
        for s in seeds
    ]
    recomp_ng_eps = [
        diag_by_key[(ce4_wall_cfg.regime_id, ce4_wall_cfg.crn_group, "Diagnostic-NonGreedy2Step", s)]
        for s in seeds
    ]
    recomp_ce2_cells = {
        cell_label: [
            diag_by_key[(ce2_cfg.regime_id, ce2_cfg.crn_group, f"CE2-Diag-{cell_label}", s)]
            for s in seeds
        ]
        for cell_label, _, _ in sc.CE2_DIAG_CELLS
    }
    r_norm, r_zu, r_ng, r_ce2 = _build_diagnostic_summaries(
        eps_by_reg,
        recomp_norm_eps,
        recomp_zu_eps,
        recomp_ng_eps,
        recomp_ce2_cells,
        norm_cfg,
        ce5_zu_cfg,
        ce4_wall_cfg,
    )
    if res.get("normative_diagnostic_summary") != r_norm:
        raise FreezeIntegrityError("normative_diagnostic_summary fails reconciliation with raw episodes")
    if res.get("ce5_zero_upkeep_ablation_summary") != r_zu:
        raise FreezeIntegrityError("ce5_zero_upkeep_ablation_summary fails reconciliation with raw episodes")
    if res.get("ce4_nongreedy_lookahead_summary") != r_ng:
        raise FreezeIntegrityError("ce4_nongreedy_lookahead_summary fails reconciliation with raw episodes")
    if res.get("ce2_gate_stance_2x2_summary") != r_ce2:
        raise FreezeIntegrityError("ce2_gate_stance_2x2_summary fails reconciliation with raw episodes")

    recomp_verdicts = evaluate_hypotheses(spec, eps_by_reg, recomp_cf_eps, recomp_aggs, recomp_cf_aggs)
    if res.get("hypothesis_verdicts") != recomp_verdicts:
        raise FreezeIntegrityError("hypothesis_verdicts fail reconciliation with raw episodes")


def _execute_sweep(
    spec: Dict[str, Any],
    seeds: Sequence[int],
) -> Dict[str, Any]:
    """Run main grid + clean CFs + all separated diagnostics on shared immutable CRN tapes."""
    t0 = time.monotonic()
    regimes = sc.build_default_regimes()
    counterfactuals = sc.build_clean_counterfactuals(regimes)
    norm_diag_cfg = sc.build_normative_diagnostic_regime(regimes)
    ce5_zero_upkeep_cfg = sc.build_ce5_zero_upkeep_ablation_regime(regimes)
    ce4_wall_cfg = regimes["ce4_greedy_coordination_trap_wall"]
    ce2_cfg = regimes["ce2_bistable_critical_mass_and_reciprocal_gate"]

    tapes: Dict[Tuple[str, int], sc.EpisodeTape] = {}
    for rid in sc.REGIME_IDS:
        cfg = regimes[rid]
        for s in seeds:
            key = (cfg.crn_group, s)
            if key not in tapes:
                tapes[key] = sc.build_episode_tape(cfg.crn_group, s, cfg.horizon)

    episodes_by_regime: Dict[str, Dict[str, List[sc.EpisodeSummary]]] = {}
    aggregates: Dict[str, Dict[str, Dict[str, Any]]] = {}
    main_traces: List[Dict[str, Any]] = []

    for rid in sc.REGIME_IDS:
        cfg = regimes[rid]
        episodes_by_regime[rid] = {}
        aggregates[rid] = {}
        for arch in sc.ARCHITECTURES:
            eps = [
                sc.run_episode(cfg, arch, s, tape=tapes[(cfg.crn_group, s)]) for s in seeds
            ]
            episodes_by_regime[rid][arch] = eps
            aggregates[rid][arch] = aggregate_episodes(eps)
            for ep in eps:
                main_traces.append(_serialize_episode(ep))

    cf_episodes: Dict[str, List[sc.EpisodeSummary]] = {}
    cf_aggregates: Dict[str, Dict[str, Any]] = {}
    cf_traces: List[Dict[str, Any]] = []
    for wall_rid in sc.WALL_REGIME_IDS:
        cf_cfg = counterfactuals[wall_rid]
        eps = [
            sc.run_episode(
                cf_cfg,
                "ConcernEmergence-HarmAware",
                s,
                tape=tapes[(cf_cfg.crn_group, s)],
            )
            for s in seeds
        ]
        cf_episodes[wall_rid] = eps
        cf_aggregates[wall_rid] = aggregate_episodes(eps)
        for ep in eps:
            cf_traces.append(_serialize_episode(ep))

    norm_eps = [
        sc.run_episode(
            norm_diag_cfg,
            "ConcernEmergence-HarmAware",
            s,
            tape=tapes[(norm_diag_cfg.crn_group, s)],
        )
        for s in seeds
    ]
    ce5_zu_eps = [
        sc.run_episode(
            ce5_zero_upkeep_cfg,
            "ConcernEmergence-HarmAware",
            s,
            tape=tapes[(ce5_zero_upkeep_cfg.crn_group, s)],
        )
        for s in seeds
    ]
    ce4_ng_eps = [
        sc.run_ce4_nongreedy_diagnostic(
            ce4_wall_cfg, s, tape=tapes[(ce4_wall_cfg.crn_group, s)]
        )
        for s in seeds
    ]
    ce2_cells_eps: Dict[str, List[sc.EpisodeSummary]] = {}
    ce2_diag_eps_all: List[sc.EpisodeSummary] = []
    for cell_label, g_on, w_on in sc.CE2_DIAG_CELLS:
        cell_eps = [
            sc.run_ce2_gate_stance_diagnostic(
                ce2_cfg, cell_label, g_on, w_on, s, tape=tapes[(ce2_cfg.crn_group, s)]
            )
            for s in seeds
        ]
        ce2_cells_eps[cell_label] = cell_eps
        ce2_diag_eps_all.extend(cell_eps)

    norm_diag_summary, ce5_zero_upkeep_summary, ce4_nongreedy_summary, ce2_diag_summary = (
        _build_diagnostic_summaries(
            episodes_by_regime,
            norm_eps,
            ce5_zu_eps,
            ce4_ng_eps,
            ce2_cells_eps,
            norm_diag_cfg,
            ce5_zero_upkeep_cfg,
            ce4_wall_cfg,
        )
    )

    diag_traces = (
        [_serialize_episode(e) for e in norm_eps]
        + [_serialize_episode(e) for e in ce5_zu_eps]
        + [_serialize_episode(e) for e in ce4_ng_eps]
        + [_serialize_episode(e) for e in ce2_diag_eps_all]
    )

    verdicts = evaluate_hypotheses(
        spec, episodes_by_regime, cf_episodes, aggregates, cf_aggregates
    )
    elapsed_sec = round(time.monotonic() - t0, 4)

    all_traces = main_traces + cf_traces + diag_traces
    return {
        "benchmark_name": spec["benchmark_name"],
        "companion_lean_package": spec["companion_lean_package"],
        "protocol_version": spec["protocol_version"],
        "freeze_payload_sha256": spec["freeze_payload_sha256"],
        "source_hashes": spec["source_hashes"],
        "crn_tape_count": len(tapes),
        "seed_count": len(seeds),
        "seed_range": [seeds[0], seeds[-1]],
        "main_episode_count": len(main_traces),
        "clean_counterfactual_episode_count": len(cf_traces),
        "diagnostic_episode_count": len(diag_traces),
        "total_episode_count": len(all_traces),
        "runtime_seconds": elapsed_sec,
        "total_gate_bypass_count": sum(ep["gate_bypass_count"] for ep in all_traces),
        "total_true_physical_draw_bound_exceedances": sum(
            ep["true_physical_draw_bound_exceedances"] for ep in all_traces
        ),
        "total_self_transition_floor_breaches": sum(
            ep["self_transition_floor_breaches"] for ep in all_traces
        ),
        "total_dependent_transition_floor_breaches": sum(
            ep["dependent_transition_floor_breaches"] for ep in all_traces
        ),
        "total_joint_transition_floor_breaches": sum(
            ep["joint_transition_floor_breaches"] for ep in all_traces
        ),
        "aggregates": aggregates,
        "clean_counterfactual_aggregates": cf_aggregates,
        "normative_diagnostic_summary": norm_diag_summary,
        "ce5_zero_upkeep_ablation_summary": ce5_zero_upkeep_summary,
        "ce4_nongreedy_lookahead_summary": ce4_nongreedy_summary,
        "ce2_gate_stance_2x2_summary": ce2_diag_summary,
        "hypothesis_verdicts": verdicts,
        "main_episodes": main_traces,
        "clean_counterfactual_episodes": cf_traces,
        "diagnostic_episodes": diag_traces,
    }


def run_heldout_benchmark(
    spec_path: Path = ROOT / "FREEZE-SPEC.json",
    output_path: Path = ROOT / "results.json",
    base_dir: Path = ROOT,
) -> Dict[str, Any]:
    """Verify freeze integrity, run held-out seeds 9201..9240, reconcile, and write results.json."""
    spec = verify_freeze_integrity(spec_path=spec_path, base_dir=base_dir)
    seeds: List[int] = list(spec["heldout_seeds"])
    result = _execute_sweep(spec, seeds)
    sc.require(
        result["total_gate_bypass_count"] == 0,
        f"Active headroom gate bypass detected: {result['total_gate_bypass_count']}",
    )
    sc.require(
        result["total_true_physical_draw_bound_exceedances"] == 0,
        f"True physical draw bound exceedance detected: {result['total_true_physical_draw_bound_exceedances']}",
    )
    verify_results_integrity(result, spec)
    output_path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return result


def main(argv: List[str]) -> int:
    if "--write-freeze" in argv:
        try:
            spec = write_freeze_spec(ROOT / "FREEZE-SPEC.json", base_dir=ROOT)
        except FreezeIntegrityError as exc:
            print(str(exc), file=sys.stderr)
            return 2
        print(f"Wrote FREEZE-SPEC.json (freeze_payload_sha256={spec['freeze_payload_sha256']})")
        for name, digest in sorted(spec["source_hashes"].items()):
            print(f"  {name}: {digest}")
        return 0

    if "--verify-only" in argv:
        spec = verify_freeze_integrity(ROOT / "FREEZE-SPEC.json", base_dir=ROOT)
        print(f"Verified freeze SHA-256: {spec['freeze_payload_sha256']}")
        return 0

    if "--verify-results" in argv:
        spec = verify_freeze_integrity(ROOT / "FREEZE-SPEC.json", base_dir=ROOT)
        res_path = ROOT / "results.json"
        if not res_path.exists():
            raise FreezeIntegrityError("Missing results.json")
        res = json.loads(res_path.read_text(encoding="utf-8"))
        verify_results_integrity(res, spec)
        print(
            f"Verified results.json full reconciliation ({res['total_episode_count']} episodes, "
            f"freeze={spec['freeze_payload_sha256']})"
        )
        return 0

    if "--dev-check" in argv:
        spec = build_freeze_spec_dict(base_dir=ROOT)
        res = _execute_sweep(spec, DEV_SEEDS)
        print(
            f"Dev check ({len(DEV_SEEDS)} seeds {DEV_SEEDS[0]}..{DEV_SEEDS[-1]}, "
            f"{res['total_episode_count']} episodes, {res['runtime_seconds']}s, "
            f"gate_bypasses={res['total_gate_bypass_count']}, "
            f"draw_bound_exceedances={res['total_true_physical_draw_bound_exceedances']}, "
            f"breaches[self/dep/joint]={res['total_self_transition_floor_breaches']}/"
            f"{res['total_dependent_transition_floor_breaches']}/"
            f"{res['total_joint_transition_floor_breaches']}):"
        )
        for hid, v in res["hypothesis_verdicts"].items():
            print(f"  {hid}: {v['verdict']}")
        zu = res["ce5_zero_upkeep_ablation_summary"]["aggregate"]
        ng = res["ce4_nongreedy_lookahead_summary"]["aggregate"]
        nd = res["normative_diagnostic_summary"]["aggregate"]
        print(
            f"  [Diag] CE5_zero_upkeep joint={zu['joint_survival_rate']:.3f} | "
            f"CE4_nongreedy joint={ng['joint_survival_rate']:.3f} paths={ng['physical_mask_paths_hist']} | "
            f"CE6_normative joint={nd['joint_survival_rate']:.3f}"
        )
        for rid in sc.REGIME_IDS:
            print(f"  [{rid}]")
            for arch in sc.ARCHITECTURES:
                a = res["aggregates"][rid][arch]
                print(
                    f"    {arch:28s} joint={a['joint_survival_rate']:.3f} "
                    f"phys={a['physical_floor_survival_rate']:.3f} "
                    f"self={a['self_survival_rate']:.3f} "
                    f"min={a['minority_survival_rate']:.3f} "
                    f"blk={a['mean_active_blocks']:.2f} "
                    f"margin={a['mean_min_joint_margin']:.2f} "
                    f"live_m={a['mean_min_joint_margin_while_primary_live']:.2f} "
                    f"causes={a['first_collapse_cause_counts']}"
                )
        return 0

    result = run_heldout_benchmark(
        spec_path=ROOT / "FREEZE-SPEC.json",
        output_path=ROOT / "results.json",
        base_dir=ROOT,
    )
    print(f"Verified freeze SHA-256: {result['freeze_payload_sha256']}")
    print(
        f"Completed & reconciled {result['total_episode_count']} episodes "
        f"({result['main_episode_count']} main + "
        f"{result['clean_counterfactual_episode_count']} clean CF + "
        f"{result['diagnostic_episode_count']} diag) in {result['runtime_seconds']}s | "
        f"gate_bypasses={result['total_gate_bypass_count']} | "
        f"draw_bound_exceedances={result['total_true_physical_draw_bound_exceedances']} | "
        f"breaches[self/dep/joint]={result['total_self_transition_floor_breaches']}/"
        f"{result['total_dependent_transition_floor_breaches']}/"
        f"{result['total_joint_transition_floor_breaches']}"
    )
    for hid, v in result["hypothesis_verdicts"].items():
        print(f"  {hid}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
