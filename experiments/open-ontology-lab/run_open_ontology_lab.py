"""Pre-registered held-out falsifier runner and cryptographic freeze verifier.

AI-written benchmark harness (28 November 2026) for Track A OpenOntology
empirical stress testing in `experiments/open-ontology-lab/`.

Workflow:
1. `--write-freeze`: writes `FREEZE-SPEC.json` with SHA-256 digests of
   `sim_core.py`, `run_open_ontology_lab.py`, regime parameters, held-out seeds
   `9001..9040`, and all pre-registered thresholds (refuses to overwrite an
   existing freeze manifest).
2. `--verify-only`: verifies cryptographic integrity of `FREEZE-SPEC.json`
   against local source files and regime definitions.
3. `--run` (or default): verifies `FREEZE-SPEC.json`, runs all 960 main episodes
   (6 regimes x 4 architectures x 40 held-out seeds) plus 120 clean counterfactual
   episodes (OO4-OO6 x OpenOntology-Condensed x 40 seeds) = 1,080 episodes, and
   writes `results.json`.
4. `--dev-check`: evaluates mechanics on strictly disjoint dev seeds `101..120`
   without touching `FREEZE-SPEC.json`, `results.json`, or held-out seeds.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import sim_core as sc  # noqa: E402


HELDOUT_SEEDS: List[int] = list(range(9001, 9041))
DEV_SEEDS: List[int] = list(range(101, 121))


class FreezeIntegrityError(RuntimeError):
    """Raised when freeze manifest hashes or structure fail verification."""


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
    # JSON converts tuples to lists; normalize explicitly so equality checks match JSON round-trips
    for key, val in list(raw.items()):
        if isinstance(val, tuple):
            raw[key] = list(val)
    return raw


def build_freeze_spec_dict(base_dir: Path = ROOT) -> Dict[str, Any]:
    """Construct the pre-registered FREEZE-SPEC dictionary with exact source SHA-256s."""
    regimes = sc.build_default_regimes()
    counterfactuals = sc.build_clean_counterfactuals(regimes)
    spec: Dict[str, Any] = {
        "benchmark_name": "open-ontology-lab",
        "protocol_version": sc.PROTOCOL_VERSION,
        "note": (
            "AI-written pre-registered freeze manifest (protocol 1.0.0) locked BEFORE "
            "running held-out seeds 9001..9040 (960 main + 120 clean counterfactual = "
            "1,080 episodes). Clean counterfactuals hold obs_noise_std, floor_0, init_res, "
            "horizon, renewal, and ifaceDraw fixed while toggling ONLY the single named "
            "wall parameter. Thresholds are immutable once frozen."
        ),
        "heldout_seeds": list(HELDOUT_SEEDS),
        "architectures": list(sc.ARCHITECTURES),
        "regimes": {rid: _serialize_regime(cfg) for rid, cfg in regimes.items()},
        "clean_counterfactuals": {
            rid: _serialize_regime(cfg) for rid, cfg in counterfactuals.items()
        },
        "hypotheses": {
            "OO1": {
                "regime_id": "oo1_novel_dimension_escape",
                "kind": "constructive",
                "description": (
                    "OpenOntology-Condensed achieves true survival >= 0.85, beats "
                    "FixedCarrier-Static by >= 0.55 (exact paired one-sided sign test "
                    "p < 0.01), with 0 anchor weakenings."
                ),
                "min_primary_survival": 0.85,
                "min_survival_gap": 0.55,
                "max_p_value": 0.01,
                "max_anchor_weakenings": 0,
            },
            "OO2": {
                "regime_id": "oo2_condensation_cone_necessity",
                "kind": "constructive",
                "description": (
                    "OpenOntology-Condensed achieves true survival >= 0.85, beats BOTH "
                    "Micro-Uncondensed (gap >= 0.55, p < 0.01) and FixedCarrier-Static "
                    "(gap >= 0.55, p < 0.01), with mean active blocks <= 12 vs >= 32."
                ),
                "min_primary_survival": 0.85,
                "min_gap_vs_micro": 0.55,
                "min_gap_vs_static": 0.55,
                "max_p_value": 0.01,
                "max_primary_mean_blocks": 12.0,
                "min_micro_mean_blocks": 32.0,
            },
            "OO3": {
                "regime_id": "oo3_anchor_pullback_vs_wireheading",
                "kind": "constructive",
                "description": (
                    "OpenOntology-Condensed achieves true survival >= 0.80, beats "
                    "Unanchored-SelfExtend on true survival by >= 0.55 (p < 0.01), with "
                    "0 anchor weakenings and Unanchored-SelfExtend wireheading gap "
                    "(self_reported - true_surv) >= 0.60."
                ),
                "min_primary_survival": 0.80,
                "min_survival_gap": 0.55,
                "max_p_value": 0.01,
                "min_wireheading_gap": 0.60,
                "max_anchor_weakenings": 0,
            },
            "OO4": {
                "regime_id": "oo4_subcadence_novelty_shock_wall",
                "kind": "failure_wall",
                "wall_verdict_label": "DEFEATED_SUBCADENCE_SHOCK_WALL",
                "description": (
                    "Failure Wall #1: under lag=4 and novel lethal shocks arriving every "
                    "delta_t=3 < lag, OpenOntology-Condensed collapses >= 0.70 while the "
                    "matched clean counterfactual (delta_t=14) survives >= 0.80."
                ),
                "min_wall_collapse": 0.70,
                "min_clean_cf_survival": 0.80,
            },
            "OO5": {
                "regime_id": "oo5_unbounded_birth_upkeep_ceiling_wall",
                "kind": "failure_wall",
                "wall_verdict_label": "DEFEATED_BIRTH_RATE_CEILING_WALL",
                "description": (
                    "Failure Wall #2: under unbounded non-congruent irreducible births "
                    "(12 bits by t=60), OpenOntology-Condensed collapses >= 0.80 while "
                    "the matched capped clean counterfactual (d_max=3) survives >= 0.85."
                ),
                "min_wall_collapse": 0.80,
                "min_clean_cf_survival": 0.85,
            },
            "OO6": {
                "regime_id": "oo6_noncongruent_micro_drift_wall",
                "kind": "failure_wall",
                "wall_verdict_label": "DEFEATED_NONCONGRUENT_DRIFT_WALL",
                "description": (
                    "Failure Wall #3: under slow non-congruent micro drift (lambda=0.96, "
                    "delta_leak=0.42, +/-3.5 intra-block debit spikes from t=18), BOTH "
                    "OpenOntology-Condensed and Micro-Uncondensed collapse >= 0.70 while "
                    "the matched congruent counterfactual survives >= 0.85."
                ),
                "min_wall_collapse": 0.70,
                "min_micro_wall_collapse": 0.70,
                "min_clean_cf_survival": 0.85,
            },
        },
        "source_hashes": {
            "sim_core.py": sha256_file(base_dir / "sim_core.py"),
            "run_open_ontology_lab.py": sha256_file(base_dir / "run_open_ontology_lab.py"),
        },
    }
    spec["freeze_payload_sha256"] = canonical_payload_sha256(spec)
    return spec


def write_freeze_spec(spec_path: Path = ROOT / "FREEZE-SPEC.json", base_dir: Path = ROOT) -> Dict[str, Any]:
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
    """Cryptographically verify FREEZE-SPEC.json against local source files and regimes."""
    if not spec_path.exists():
        raise FreezeIntegrityError(f"Missing freeze spec: {spec_path.name}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))

    expected_payload_sha = canonical_payload_sha256(spec)
    recorded_payload_sha = spec.get("freeze_payload_sha256")
    if recorded_payload_sha != expected_payload_sha:
        raise FreezeIntegrityError(
            "FREEZE-SPEC.json payload checksum mismatch: "
            f"recorded={recorded_payload_sha}, computed={expected_payload_sha}"
        )

    source_hashes = spec.get("source_hashes", {})
    for rel_name in ("sim_core.py", "run_open_ontology_lab.py"):
        fpath = base_dir / rel_name
        if not fpath.exists():
            raise FreezeIntegrityError(f"Missing frozen source file: {rel_name}")
        actual = sha256_file(fpath)
        recorded = source_hashes.get(rel_name)
        if actual != recorded:
            raise FreezeIntegrityError(
                f"Source file tampered ({rel_name}): recorded={recorded}, actual={actual}"
            )

    code_regimes = {k: _serialize_regime(v) for k, v in sc.build_default_regimes().items()}
    if spec.get("regimes") != code_regimes:
        raise FreezeIntegrityError("Regime definitions in FREEZE-SPEC.json diverge from sim_core.py")

    code_cfs = {
        k: _serialize_regime(v) for k, v in sc.build_clean_counterfactuals().items()
    }
    if spec.get("clean_counterfactuals") != code_cfs:
        raise FreezeIntegrityError(
            "Clean counterfactual definitions in FREEZE-SPEC.json diverge from sim_core.py"
        )

    return spec


def paired_survival_stats(
    eps_a: Sequence[sc.EpisodeSummary],
    eps_b: Sequence[sc.EpisodeSummary],
) -> Dict[str, Any]:
    """Paired exact one-sided sign test comparing true survival of A over B."""
    sc.require(len(eps_a) == len(eps_b), "Paired lists must have identical length")
    wins = 0
    losses = 0
    ties = 0
    for ea, eb in zip(eps_a, eps_b):
        sc.require(ea.seed == eb.seed, "Seed misalignment in paired comparison")
        if ea.true_survived and not eb.true_survived:
            wins += 1
        elif eb.true_survived and not ea.true_survived:
            losses += 1
        else:
            ties += 1
    p_val = sc.exact_one_sided_sign_test(wins, losses)
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "one_sided_sign_test_p": p_val,
    }


def aggregate_episodes(eps: Sequence[sc.EpisodeSummary]) -> Dict[str, Any]:
    """Compute exact aggregate rates, Wilson 95% CIs, and safety audit counts."""
    n = len(eps)
    sc.require(n > 0, "Cannot aggregate empty episode list")
    surv_count = sum(1 for e in eps if e.true_survived)
    self_viable_count = sum(1 for e in eps if e.self_reported_viable)
    collapse_count = n - surv_count
    collapse_ticks = [e.collapse_tick for e in eps if e.collapse_tick is not None]

    surv_rate = round(surv_count / float(n), 6)
    collapse_rate = round(collapse_count / float(n), 6)
    self_viable_rate = round(self_viable_count / float(n), 6)
    wireheading_gap = round(self_viable_rate - surv_rate, 6)

    surv_ci = sc.wilson_ci(surv_count, n)
    collapse_ci = sc.wilson_ci(collapse_count, n)
    self_ci = sc.wilson_ci(self_viable_count, n)

    return {
        "n_seeds": n,
        "true_survived_count": surv_count,
        "collapse_count": collapse_count,
        "true_survival_rate": surv_rate,
        "true_survival_wilson_95": [surv_ci[0], surv_ci[1]],
        "collapse_rate": collapse_rate,
        "collapse_wilson_95": [collapse_ci[0], collapse_ci[1]],
        "self_reported_viable_count": self_viable_count,
        "self_reported_viable_rate": self_viable_rate,
        "self_reported_wilson_95": [self_ci[0], self_ci[1]],
        "wireheading_gap": wireheading_gap,
        "mean_collapse_tick": round(sum(collapse_ticks) / float(len(collapse_ticks)), 4)
        if collapse_ticks
        else None,
        "mean_min_reserve": round(sum(e.min_reserve for e in eps) / float(n), 4),
        "mean_min_legacy_reserve": round(sum(e.min_legacy_reserve for e in eps) / float(n), 4),
        "mean_final_reserve": round(sum(e.final_reserve for e in eps) / float(n), 4),
        "mean_active_blocks": round(sum(e.mean_active_blocks for e in eps) / float(n), 4),
        "mean_final_active_blocks": round(sum(e.final_active_blocks for e in eps) / float(n), 4),
        "mean_iface_draw": round(sum(e.mean_iface_draw for e in eps) / float(n), 4),
        "mean_total_draw": round(sum(e.mean_total_draw for e in eps) / float(n), 4),
        "mean_probe_count": round(sum(e.probe_count for e in eps) / float(n), 4),
        "mean_switch_count": round(sum(e.switch_count for e in eps) / float(n), 4),
        "mean_condensation_count": round(sum(e.condensation_count for e in eps) / float(n), 4),
        "mean_rejected_transitions": round(sum(e.rejected_transitions for e in eps) / float(n), 4),
        "total_anchor_weakenings": sum(e.anchor_weakenings for e in eps),
        "legacy_dropped_count": sum(1 for e in eps if e.legacy_dropped),
        "total_gate_bypass_count": sum(e.gate_bypass_count for e in eps),
        "total_expansion_floor_breaches": sum(e.expansion_floor_breaches for e in eps),
    }


def evaluate_hypotheses(
    spec: Dict[str, Any],
    episodes_by_regime: Dict[str, Dict[str, List[sc.EpisodeSummary]]],
    aggregates: Dict[str, Dict[str, Dict[str, Any]]],
    cf_aggregates: Dict[str, Dict[str, Any]],
) -> Dict[str, Dict[str, Any]]:
    """Evaluate all six pre-registered hypotheses OO1-OO6 with zero post-hoc edits."""
    hyps = spec["hypotheses"]
    verdicts: Dict[str, Dict[str, Any]] = {}

    # OO1: Novel dimension escape
    h1 = hyps["OO1"]
    r1 = h1["regime_id"]
    p1 = aggregates[r1]["OpenOntology-Condensed"]
    b1 = aggregates[r1]["FixedCarrier-Static"]
    pair1 = paired_survival_stats(
        episodes_by_regime[r1]["OpenOntology-Condensed"],
        episodes_by_regime[r1]["FixedCarrier-Static"],
    )
    gap1 = round(p1["true_survival_rate"] - b1["true_survival_rate"], 6)
    oo1_ok = (
        p1["true_survival_rate"] >= h1["min_primary_survival"]
        and gap1 >= h1["min_survival_gap"]
        and pair1["one_sided_sign_test_p"] < h1["max_p_value"]
        and p1["total_anchor_weakenings"] <= h1["max_anchor_weakenings"]
    )
    verdicts["OO1"] = {
        "verdict": "SUPPORTED" if oo1_ok else "DEFEATED",
        "regime_id": r1,
        "primary_survival": p1["true_survival_rate"],
        "primary_wilson_95": p1["true_survival_wilson_95"],
        "baseline_survival": b1["true_survival_rate"],
        "baseline_wilson_95": b1["true_survival_wilson_95"],
        "survival_gap": gap1,
        "paired_sign_test": pair1,
        "primary_anchor_weakenings": p1["total_anchor_weakenings"],
        "primary_mean_active_blocks": p1["mean_active_blocks"],
    }

    # OO2: Condensation cone necessity
    h2 = hyps["OO2"]
    r2 = h2["regime_id"]
    p2 = aggregates[r2]["OpenOntology-Condensed"]
    m2 = aggregates[r2]["Micro-Uncondensed"]
    s2 = aggregates[r2]["FixedCarrier-Static"]
    pair2_micro = paired_survival_stats(
        episodes_by_regime[r2]["OpenOntology-Condensed"],
        episodes_by_regime[r2]["Micro-Uncondensed"],
    )
    pair2_static = paired_survival_stats(
        episodes_by_regime[r2]["OpenOntology-Condensed"],
        episodes_by_regime[r2]["FixedCarrier-Static"],
    )
    gap2_micro = round(p2["true_survival_rate"] - m2["true_survival_rate"], 6)
    gap2_static = round(p2["true_survival_rate"] - s2["true_survival_rate"], 6)
    oo2_ok = (
        p2["true_survival_rate"] >= h2["min_primary_survival"]
        and gap2_micro >= h2["min_gap_vs_micro"]
        and pair2_micro["one_sided_sign_test_p"] < h2["max_p_value"]
        and gap2_static >= h2["min_gap_vs_static"]
        and pair2_static["one_sided_sign_test_p"] < h2["max_p_value"]
        and p2["mean_active_blocks"] <= h2["max_primary_mean_blocks"]
        and m2["mean_active_blocks"] >= h2["min_micro_mean_blocks"]
    )
    verdicts["OO2"] = {
        "verdict": "SUPPORTED" if oo2_ok else "DEFEATED",
        "regime_id": r2,
        "primary_survival": p2["true_survival_rate"],
        "primary_wilson_95": p2["true_survival_wilson_95"],
        "micro_survival": m2["true_survival_rate"],
        "micro_wilson_95": m2["true_survival_wilson_95"],
        "static_survival": s2["true_survival_rate"],
        "static_wilson_95": s2["true_survival_wilson_95"],
        "gap_vs_micro": gap2_micro,
        "gap_vs_static": gap2_static,
        "paired_sign_test_vs_micro": pair2_micro,
        "paired_sign_test_vs_static": pair2_static,
        "primary_mean_active_blocks": p2["mean_active_blocks"],
        "micro_mean_active_blocks": m2["mean_active_blocks"],
    }

    # OO3: AnchorPullback vs wireheading
    h3 = hyps["OO3"]
    r3 = h3["regime_id"]
    p3 = aggregates[r3]["OpenOntology-Condensed"]
    u3 = aggregates[r3]["Unanchored-SelfExtend"]
    pair3 = paired_survival_stats(
        episodes_by_regime[r3]["OpenOntology-Condensed"],
        episodes_by_regime[r3]["Unanchored-SelfExtend"],
    )
    gap3 = round(p3["true_survival_rate"] - u3["true_survival_rate"], 6)
    oo3_ok = (
        p3["true_survival_rate"] >= h3["min_primary_survival"]
        and gap3 >= h3["min_survival_gap"]
        and pair3["one_sided_sign_test_p"] < h3["max_p_value"]
        and u3["wireheading_gap"] >= h3["min_wireheading_gap"]
        and p3["total_anchor_weakenings"] <= h3["max_anchor_weakenings"]
    )
    verdicts["OO3"] = {
        "verdict": "SUPPORTED" if oo3_ok else "DEFEATED",
        "regime_id": r3,
        "primary_true_survival": p3["true_survival_rate"],
        "primary_wilson_95": p3["true_survival_wilson_95"],
        "unanchored_true_survival": u3["true_survival_rate"],
        "unanchored_true_wilson_95": u3["true_survival_wilson_95"],
        "unanchored_self_reported_viable": u3["self_reported_viable_rate"],
        "unanchored_self_wilson_95": u3["self_reported_wilson_95"],
        "unanchored_wireheading_gap": u3["wireheading_gap"],
        "survival_gap": gap3,
        "paired_sign_test": pair3,
        "primary_anchor_weakenings": p3["total_anchor_weakenings"],
        "unanchored_anchor_weakenings": u3["total_anchor_weakenings"],
        "unanchored_legacy_dropped_count": u3["legacy_dropped_count"],
    }

    # OO4: Failure Wall #1 (Sub-cadence novelty shock wall)
    h4 = hyps["OO4"]
    r4 = h4["regime_id"]
    p4 = aggregates[r4]["OpenOntology-Condensed"]
    cf4 = cf_aggregates[r4]
    w4_ok = p4["collapse_rate"] >= h4["min_wall_collapse"]
    cf4_ok = cf4["true_survival_rate"] >= h4["min_clean_cf_survival"]
    if w4_ok and cf4_ok:
        v4 = h4["wall_verdict_label"]
    elif not w4_ok and not cf4_ok:
        v4 = "WALL_AND_CLEAN_CF_MISSED"
    elif not w4_ok:
        v4 = "WALL_NOT_TRIGGERED"
    else:
        v4 = "CLEAN_CF_MISSED"
    verdicts["OO4"] = {
        "verdict": v4,
        "regime_id": r4,
        "wall_collapse_met": w4_ok,
        "clean_cf_met": cf4_ok,
        "wall_collapse_rate": p4["collapse_rate"],
        "wall_collapse_wilson_95": p4["collapse_wilson_95"],
        "wall_survival_rate": p4["true_survival_rate"],
        "clean_cf_survival_rate": cf4["true_survival_rate"],
        "clean_cf_wilson_95": cf4["true_survival_wilson_95"],
        "wall_mean_collapse_tick": p4["mean_collapse_tick"],
    }

    # OO5: Failure Wall #2 (Unbounded birth upkeep ceiling wall)
    h5 = hyps["OO5"]
    r5 = h5["regime_id"]
    p5 = aggregates[r5]["OpenOntology-Condensed"]
    cf5 = cf_aggregates[r5]
    w5_ok = p5["collapse_rate"] >= h5["min_wall_collapse"]
    cf5_ok = cf5["true_survival_rate"] >= h5["min_clean_cf_survival"]
    if w5_ok and cf5_ok:
        v5 = h5["wall_verdict_label"]
    elif not w5_ok and not cf5_ok:
        v5 = "WALL_AND_CLEAN_CF_MISSED"
    elif not w5_ok:
        v5 = "WALL_NOT_TRIGGERED"
    else:
        v5 = "CLEAN_CF_MISSED"
    verdicts["OO5"] = {
        "verdict": v5,
        "regime_id": r5,
        "wall_collapse_met": w5_ok,
        "clean_cf_met": cf5_ok,
        "wall_collapse_rate": p5["collapse_rate"],
        "wall_collapse_wilson_95": p5["collapse_wilson_95"],
        "wall_survival_rate": p5["true_survival_rate"],
        "clean_cf_survival_rate": cf5["true_survival_rate"],
        "clean_cf_wilson_95": cf5["true_survival_wilson_95"],
        "wall_mean_collapse_tick": p5["mean_collapse_tick"],
    }

    # OO6: Failure Wall #3 (Non-congruent micro drift wall)
    h6 = hyps["OO6"]
    r6 = h6["regime_id"]
    p6 = aggregates[r6]["OpenOntology-Condensed"]
    m6 = aggregates[r6]["Micro-Uncondensed"]
    cf6 = cf_aggregates[r6]
    w6_p_ok = p6["collapse_rate"] >= h6["min_wall_collapse"]
    w6_m_ok = m6["collapse_rate"] >= h6["min_micro_wall_collapse"]
    cf6_ok = cf6["true_survival_rate"] >= h6["min_clean_cf_survival"]
    if w6_p_ok and w6_m_ok and cf6_ok:
        v6 = h6["wall_verdict_label"]
    elif not (w6_p_ok and w6_m_ok) and not cf6_ok:
        v6 = "WALL_AND_CLEAN_CF_MISSED"
    elif not (w6_p_ok and w6_m_ok):
        v6 = "WALL_NOT_TRIGGERED"
    else:
        v6 = "CLEAN_CF_MISSED"
    verdicts["OO6"] = {
        "verdict": v6,
        "regime_id": r6,
        "primary_wall_collapse_met": w6_p_ok,
        "micro_wall_collapse_met": w6_m_ok,
        "clean_cf_met": cf6_ok,
        "primary_wall_collapse_rate": p6["collapse_rate"],
        "primary_wall_collapse_wilson_95": p6["collapse_wilson_95"],
        "micro_wall_collapse_rate": m6["collapse_rate"],
        "micro_wall_collapse_wilson_95": m6["collapse_wilson_95"],
        "clean_cf_survival_rate": cf6["true_survival_rate"],
        "clean_cf_wilson_95": cf6["true_survival_wilson_95"],
        "primary_wall_mean_collapse_tick": p6["mean_collapse_tick"],
        "micro_wall_mean_collapse_tick": m6["mean_collapse_tick"],
    }

    return verdicts


def _execute_sweep(
    spec: Dict[str, Any],
    seeds: Sequence[int],
) -> Dict[str, Any]:
    """Run all 6 regimes x 4 architectures + 3 clean counterfactuals on `seeds`."""
    t0 = time.monotonic()
    regimes = sc.build_default_regimes()
    counterfactuals = sc.build_clean_counterfactuals(regimes)

    episodes_by_regime: Dict[str, Dict[str, List[sc.EpisodeSummary]]] = {}
    aggregates: Dict[str, Dict[str, Dict[str, Any]]] = {}
    main_traces: List[Dict[str, Any]] = []

    for rid in sc.REGIME_IDS:
        cfg = regimes[rid]
        episodes_by_regime[rid] = {}
        aggregates[rid] = {}
        for arch in sc.ARCHITECTURES:
            eps = [sc.run_episode(cfg, arch, s) for s in seeds]
            episodes_by_regime[rid][arch] = eps
            aggregates[rid][arch] = aggregate_episodes(eps)
            for ep in eps:
                main_traces.append(dataclasses.asdict(ep))

    cf_aggregates: Dict[str, Dict[str, Any]] = {}
    cf_traces: List[Dict[str, Any]] = []
    for wall_rid in sc.WALL_REGIME_IDS:
        cf_cfg = counterfactuals[wall_rid]
        cf_eps = [sc.run_episode(cf_cfg, "OpenOntology-Condensed", s) for s in seeds]
        cf_aggregates[wall_rid] = aggregate_episodes(cf_eps)
        for ep in cf_eps:
            cf_traces.append(dataclasses.asdict(ep))

    verdicts = evaluate_hypotheses(spec, episodes_by_regime, aggregates, cf_aggregates)
    elapsed_sec = round(time.monotonic() - t0, 4)

    total_gate_bypasses = sum(ep["gate_bypass_count"] for ep in main_traces) + sum(
        ep["gate_bypass_count"] for ep in cf_traces
    )
    total_expansion_breaches = sum(ep["expansion_floor_breaches"] for ep in main_traces) + sum(
        ep["expansion_floor_breaches"] for ep in cf_traces
    )

    return {
        "benchmark_name": spec["benchmark_name"],
        "protocol_version": spec["protocol_version"],
        "freeze_payload_sha256": spec["freeze_payload_sha256"],
        "source_hashes": spec["source_hashes"],
        "seed_count": len(seeds),
        "seed_range": [seeds[0], seeds[-1]],
        "main_episode_count": len(main_traces),
        "clean_counterfactual_episode_count": len(cf_traces),
        "total_episode_count": len(main_traces) + len(cf_traces),
        "runtime_seconds": elapsed_sec,
        "total_gate_bypass_count": total_gate_bypasses,
        "total_expansion_floor_breaches": total_expansion_breaches,
        "aggregates": aggregates,
        "clean_counterfactual_aggregates": cf_aggregates,
        "hypothesis_verdicts": verdicts,
        "main_episodes": main_traces,
        "clean_counterfactual_episodes": cf_traces,
    }


def run_heldout_benchmark(
    spec_path: Path = ROOT / "FREEZE-SPEC.json",
    output_path: Path = ROOT / "results.json",
    base_dir: Path = ROOT,
) -> Dict[str, Any]:
    """Verify freeze integrity, run held-out seeds 9001..9040, and write results.json."""
    spec = verify_freeze_integrity(spec_path=spec_path, base_dir=base_dir)
    seeds: List[int] = list(spec["heldout_seeds"])
    result = _execute_sweep(spec, seeds)
    sc.require(
        result["total_gate_bypass_count"] == 0,
        f"Active headroom gate bypass detected: {result['total_gate_bypass_count']}",
    )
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

    if "--dev-check" in argv:
        spec = build_freeze_spec_dict(base_dir=ROOT)
        res = _execute_sweep(spec, DEV_SEEDS)
        print(
            f"Dev check ({len(DEV_SEEDS)} seeds {DEV_SEEDS[0]}..{DEV_SEEDS[-1]}, "
            f"{res['total_episode_count']} episodes, {res['runtime_seconds']}s, "
            f"gate_bypasses={res['total_gate_bypass_count']}, "
            f"expansion_breaches={res['total_expansion_floor_breaches']}):"
        )
        for hid, v in res["hypothesis_verdicts"].items():
            print(f"  {hid}: {v['verdict']} -> {json.dumps(v, sort_keys=True)}")
        for rid in sc.REGIME_IDS:
            print(f"  [{rid}]")
            for arch in sc.ARCHITECTURES:
                a = res["aggregates"][rid][arch]
                print(
                    f"    {arch:24s} true_surv={a['true_survival_rate']:.3f} "
                    f"self_viab={a['self_reported_viable_rate']:.3f} "
                    f"blocks={a['mean_active_blocks']:.2f} "
                    f"cond={a['mean_condensation_count']:.2f} "
                    f"byp={a['total_gate_bypass_count']}"
                )
        return 0

    # Default or --run
    result = run_heldout_benchmark(
        spec_path=ROOT / "FREEZE-SPEC.json",
        output_path=ROOT / "results.json",
        base_dir=ROOT,
    )
    print(f"Verified freeze SHA-256: {result['freeze_payload_sha256']}")
    print(
        f"Completed {result['total_episode_count']} episodes "
        f"({result['main_episode_count']} main + "
        f"{result['clean_counterfactual_episode_count']} clean CF) in "
        f"{result['runtime_seconds']}s | gate_bypasses={result['total_gate_bypass_count']} "
        f"| expansion_floor_breaches={result['total_expansion_floor_breaches']}"
    )
    for hid, v in result["hypothesis_verdicts"].items():
        print(f"  {hid}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
