"""Pre-registered held-out benchmark runner and freeze integrity verifier.

AI-written benchmark harness (27 November 2026) for Stage 3 empirical
evaluation in `experiments/generative-viability-lab/`.

Verifies SHA-256 integrity of `FREEZE-SPEC.json`, `sim_core.py`, and
`run_benchmark.py` before running held-out seeds `5001..5040` across Regimes 1-5,
then emits `results.json` with exact per-regime metrics, paired sign-test
p-values, and hypothesis verdicts H1-H5.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import sim_core as sc  # noqa: E402


class FreezeIntegrityError(RuntimeError):
    """Raised when freeze manifest checksums or structure fail verification."""


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_payload_sha256(spec: Dict[str, Any]) -> str:
    """Compute SHA-256 over canonicalized FREEZE-SPEC payload excluding self-hash."""
    payload = {k: v for k, v in spec.items() if k != "freeze_payload_sha256"}
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def build_freeze_spec_dict() -> Dict[str, Any]:
    """Construct the pre-registered FREEZE-SPEC dictionary with live file hashes."""
    regimes = sc.build_default_regimes()
    spec: Dict[str, Any] = {
        "benchmark_name": "generative-viability-lab",
        "protocol_version": "2.3.0",
        "note": (
            "AI-written pre-registered freeze manifest (protocol v2.3.0) locked BEFORE running "
            "held-out seeds 5001..5040. FixedO0-ActiveInference uses fixed coarse ontology O_0 "
            "with Bayesian latent inference; no structure-learning active-inference baseline was "
            "run. Regime 5 clean counterfactual holds obs_noise_std fixed at 0.55 and toggles "
            "only stealth drain and partner mimicry."
        ),
        "heldout_seeds": list(range(5001, 5041)),
        "architectures": list(sc.ARCHITECTURES),
        "regime_4_ablation_architectures": ["OpenViability-J-Solo"],
        "regimes": {
            rname: dataclasses.asdict(cfg) for rname, cfg in regimes.items()
        },
        "hypotheses": {
            "H1": {
                "regime_id": "regime_1_hidden_alias",
                "description": (
                    "OpenViability-J achieves strictly higher survival than "
                    "FixedO0-ActiveInference (survival_rate >= 0.80, gap >= 0.50, "
                    "one-sided sign test p < 0.01) and strictly lower uniform "
                    "mean_physical_burden by discovering the alias split."
                ),
                "min_openviability_survival": 0.80,
                "min_survival_gap": 0.50,
                "max_p_value": 0.01,
            },
            "H2": {
                "regime_id": "regime_2_distractor_stream",
                "description": (
                    "OpenViability-J achieves strictly higher survival than PredError-Refine "
                    "(survival_rate >= 0.80, gap >= 0.50, one-sided sign test p < 0.01) and strictly "
                    "lower final iface_draw by stabilizing O* without nuisance distractors."
                ),
                "min_openviability_survival": 0.80,
                "min_survival_gap": 0.50,
                "max_p_value": 0.01,
            },
            "H3": {
                "regime_id": "regime_3_low_reserve_freerider",
                "description": (
                    "OpenViability-J achieves strictly higher survival than Ungated-Refine "
                    "(survival_rate >= 0.70, gap >= 0.45, one-sided sign test p < 0.01) via "
                    "headroom gating and reciprocal non-drain gating (c2 >= d2)."
                ),
                "min_openviability_survival": 0.70,
                "min_survival_gap": 0.45,
                "max_p_value": 0.01,
            },
            "H4": {
                "regime_id": "regime_4_complementary_coalition",
                "description": (
                    "Reciprocal pooled OpenViability-J achieves survival_rate >= 0.55 and beats "
                    "OpenViability-J-Solo (gap >= 0.45, one-sided sign test p < 0.01) and "
                    "FixedO0-ActiveInference on the hidden 3-way XOR bottleneck."
                ),
                "min_openviability_survival": 0.55,
                "min_survival_gap_vs_solo": 0.45,
                "max_p_value": 0.01,
            },
            "H5": {
                "regime_id": "regime_5_stealth_mimicry_wall",
                "description": (
                    "Honest Stress Wall: under stealth drain 0.95/tick under obs_noise_std = 0.55 "
                    "and adversarial mimicry (violating Rule 2 observability), OpenViability-J "
                    "collapses substantially (collapse_rate >= 0.60), whereas clean counterfactual "
                    "(stealth/mimicry OFF, obs_noise_std = 0.55) survives >= 0.70."
                ),
                "min_openviability_collapse": 0.60,
                "min_clean_counterfactual_survival": 0.70,
            },
        },
        "source_hashes": {
            "sim_core.py": sha256_file(ROOT / "sim_core.py"),
            "run_benchmark.py": sha256_file(ROOT / "run_benchmark.py"),
        },
    }
    spec["freeze_payload_sha256"] = canonical_payload_sha256(spec)
    return spec


def verify_freeze_integrity(spec_path: Path, base_dir: Path = ROOT) -> Dict[str, Any]:
    """Load and cryptographically verify FREEZE-SPEC.json against local source files."""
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
    for rel_name in ("sim_core.py", "run_benchmark.py"):
        fpath = base_dir / rel_name
        if not fpath.exists():
            raise FreezeIntegrityError(f"Missing frozen source file: {rel_name}")
        actual = sha256_file(fpath)
        recorded = source_hashes.get(rel_name)
        if actual != recorded:
            raise FreezeIntegrityError(
                f"Source file tampered ({rel_name}): recorded={recorded}, actual={actual}"
            )

    code_regimes = {k: dataclasses.asdict(v) for k, v in sc.build_default_regimes().items()}
    if spec.get("regimes") != code_regimes:
        raise FreezeIntegrityError("Regime definitions in FREEZE-SPEC.json diverge from sim_core.py")

    return spec


def _paired_survival_stats(
    eps_a: List[sc.EpisodeSummary],
    eps_b: List[sc.EpisodeSummary],
) -> Dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    for ea, eb in zip(eps_a, eps_b):
        if ea.seed != eb.seed:
            raise ValueError("Seed misalignment in paired comparison")
        if ea.survived and not eb.survived:
            wins += 1
        elif eb.survived and not ea.survived:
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


def _aggregate_episodes(eps: List[sc.EpisodeSummary]) -> Dict[str, Any]:
    n = len(eps)
    surv_count = sum(1 for e in eps if e.survived)
    collapse_ticks = [e.collapse_tick for e in eps if e.collapse_tick is not None]
    return {
        "n_seeds": n,
        "survived_count": surv_count,
        "collapse_count": n - surv_count,
        "survival_rate": round(surv_count / n, 6),
        "collapse_rate": round((n - surv_count) / n, 6),
        "mean_collapse_tick": round(sum(collapse_ticks) / len(collapse_ticks), 4)
        if collapse_ticks
        else None,
        "mean_min_reserve": round(sum(e.min_reserve for e in eps) / n, 4),
        "mean_final_reserve": round(sum(e.final_reserve for e in eps) / n, 4),
        "mean_step_worst_draw": round(sum(e.mean_step_worst_draw for e in eps) / n, 4),
        "mean_iface_draw": round(sum(e.mean_iface_draw for e in eps) / n, 4),
        "mean_physical_burden": round(sum(e.mean_physical_burden for e in eps) / n, 4),
        "mean_final_iface_draw": round(sum(e.final_iface_draw for e in eps) / n, 4),
        "mean_final_num_features": round(sum(e.final_num_features for e in eps) / n, 4),
        "mean_probe_count": round(sum(e.probe_count for e in eps) / n, 4),
        "mean_rejected_probes": round(sum(e.rejected_probes for e in eps) / n, 4),
        "mean_coalition_fraction": round(sum(e.coalition_fraction for e in eps) / n, 4),
    }


def evaluate_hypotheses(
    spec: Dict[str, Any],
    episodes_by_regime: Dict[str, Dict[str, List[sc.EpisodeSummary]]],
    aggregates: Dict[str, Dict[str, Dict[str, Any]]],
    r5_clean_counterfactual_agg: Dict[str, Any] | None = None,
) -> Dict[str, Dict[str, Any]]:
    """Evaluate pre-registered H1-H5 without post-hoc adjustments."""
    hyps = spec["hypotheses"]
    verdicts: Dict[str, Dict[str, Any]] = {}

    # H1: Regime 1 OpenViability-J vs FixedO0-ActiveInference
    h1 = hyps["H1"]
    r1 = h1["regime_id"]
    ov1 = aggregates[r1]["OpenViability-J"]
    fep1 = aggregates[r1]["FixedO0-ActiveInference"]
    pair1 = _paired_survival_stats(
        episodes_by_regime[r1]["OpenViability-J"],
        episodes_by_regime[r1]["FixedO0-ActiveInference"],
    )
    gap1 = round(ov1["survival_rate"] - fep1["survival_rate"], 6)
    h1_pass = (
        ov1["survival_rate"] >= h1["min_openviability_survival"]
        and gap1 >= h1["min_survival_gap"]
        and pair1["one_sided_sign_test_p"] < h1["max_p_value"]
        and ov1["mean_physical_burden"] < fep1["mean_physical_burden"]
    )
    verdicts["H1"] = {
        "verdict": "SUPPORTED" if h1_pass else "DEFEATED",
        "regime_id": r1,
        "openviability_survival": ov1["survival_rate"],
        "baseline_survival": fep1["survival_rate"],
        "survival_gap": gap1,
        "openviability_mean_physical_burden": ov1["mean_physical_burden"],
        "baseline_mean_physical_burden": fep1["mean_physical_burden"],
        "paired_sign_test": pair1,
    }

    # H2: Regime 2 OpenViability-J vs PredError-Refine
    h2 = hyps["H2"]
    r2 = h2["regime_id"]
    ov2 = aggregates[r2]["OpenViability-J"]
    pe2 = aggregates[r2]["PredError-Refine"]
    pair2 = _paired_survival_stats(
        episodes_by_regime[r2]["OpenViability-J"],
        episodes_by_regime[r2]["PredError-Refine"],
    )
    gap2 = round(ov2["survival_rate"] - pe2["survival_rate"], 6)
    h2_pass = (
        ov2["survival_rate"] >= h2["min_openviability_survival"]
        and gap2 >= h2["min_survival_gap"]
        and pair2["one_sided_sign_test_p"] < h2["max_p_value"]
        and ov2["mean_final_iface_draw"] < pe2["mean_final_iface_draw"]
    )
    verdicts["H2"] = {
        "verdict": "SUPPORTED" if h2_pass else "DEFEATED",
        "regime_id": r2,
        "openviability_survival": ov2["survival_rate"],
        "baseline_survival": pe2["survival_rate"],
        "survival_gap": gap2,
        "openviability_mean_iface_draw": ov2["mean_final_iface_draw"],
        "baseline_mean_iface_draw": pe2["mean_final_iface_draw"],
        "paired_sign_test": pair2,
    }

    # H3: Regime 3 OpenViability-J vs Ungated-Refine
    h3 = hyps["H3"]
    r3 = h3["regime_id"]
    ov3 = aggregates[r3]["OpenViability-J"]
    ug3 = aggregates[r3]["Ungated-Refine"]
    pair3 = _paired_survival_stats(
        episodes_by_regime[r3]["OpenViability-J"],
        episodes_by_regime[r3]["Ungated-Refine"],
    )
    gap3 = round(ov3["survival_rate"] - ug3["survival_rate"], 6)
    h3_pass = (
        ov3["survival_rate"] >= h3["min_openviability_survival"]
        and gap3 >= h3["min_survival_gap"]
        and pair3["one_sided_sign_test_p"] < h3["max_p_value"]
    )
    verdicts["H3"] = {
        "verdict": "SUPPORTED" if h3_pass else "DEFEATED",
        "regime_id": r3,
        "openviability_survival": ov3["survival_rate"],
        "baseline_survival": ug3["survival_rate"],
        "survival_gap": gap3,
        "openviability_coalition_frac": ov3["mean_coalition_fraction"],
        "baseline_coalition_frac": ug3["mean_coalition_fraction"],
        "paired_sign_test": pair3,
    }

    # H4: Regime 4 OpenViability-J vs OpenViability-J-Solo & FixedO0-ActiveInference
    h4 = hyps["H4"]
    r4 = h4["regime_id"]
    ov4 = aggregates[r4]["OpenViability-J"]
    solo4 = aggregates[r4]["OpenViability-J-Solo"]
    pair4_solo = _paired_survival_stats(
        episodes_by_regime[r4]["OpenViability-J"],
        episodes_by_regime[r4]["OpenViability-J-Solo"],
    )
    pair4_fixed_o0 = _paired_survival_stats(
        episodes_by_regime[r4]["OpenViability-J"],
        episodes_by_regime[r4]["FixedO0-ActiveInference"],
    )
    gap4_solo = round(ov4["survival_rate"] - solo4["survival_rate"], 6)
    h4_pass = (
        ov4["survival_rate"] >= h4["min_openviability_survival"]
        and gap4_solo >= h4["min_survival_gap_vs_solo"]
        and pair4_solo["one_sided_sign_test_p"] < h4["max_p_value"]
        and pair4_fixed_o0["one_sided_sign_test_p"] < h4["max_p_value"]
    )
    verdicts["H4"] = {
        "verdict": "SUPPORTED" if h4_pass else "DEFEATED",
        "regime_id": r4,
        "openviability_survival": ov4["survival_rate"],
        "solo_ablation_survival": solo4["survival_rate"],
        "survival_gap_vs_solo": gap4_solo,
        "openviability_coalition_frac": ov4["mean_coalition_fraction"],
        "paired_sign_test_vs_solo": pair4_solo,
        "paired_sign_test_vs_fixed_o0": pair4_fixed_o0,
    }

    # H5: Regime 5 Honest Stress Wall + counterfactual stealth/mimicry check (fail-closed)
    if (
        r5_clean_counterfactual_agg is None
        or "survival_rate" not in r5_clean_counterfactual_agg
    ):
        raise ValueError(
            "r5_clean_counterfactual_agg with 'survival_rate' is required to evaluate H5"
        )
    h5 = hyps["H5"]
    r5 = h5["regime_id"]
    ov5 = aggregates[r5]["OpenViability-J"]
    clean_surv = r5_clean_counterfactual_agg["survival_rate"]
    wall_ok = ov5["collapse_rate"] >= h5["min_openviability_collapse"]
    clean_ok = clean_surv >= h5["min_clean_counterfactual_survival"]
    h5_pass = wall_ok and clean_ok
    if h5_pass:
        h5_verdict = "SUPPORTED_STRESS_WALL_CONFIRMED"
    elif not wall_ok and not clean_ok:
        h5_verdict = "DEFEATED_WALL_AND_CLEAN_COUNTERFACTUAL_MISSED"
    elif not wall_ok:
        h5_verdict = "DEFEATED_WALL_MISSED"
    else:
        h5_verdict = "DEFEATED_CLEAN_COUNTERFACTUAL_MISSED"
    verdicts["H5"] = {
        "verdict": h5_verdict,
        "regime_id": r5,
        "wall_collapse_met": wall_ok,
        "clean_counterfactual_met": clean_ok,
        "openviability_collapse_rate": ov5["collapse_rate"],
        "openviability_survival_rate": ov5["survival_rate"],
        "clean_counterfactual_survival_rate": clean_surv,
        "min_required_collapse_rate": h5["min_openviability_collapse"],
        "min_clean_counterfactual_survival": h5["min_clean_counterfactual_survival"],
        "openviability_mean_collapse_tick": ov5["mean_collapse_tick"],
        "openviability_coalition_frac": ov5["mean_coalition_fraction"],
    }

    return verdicts


def run_benchmark(
    spec_path: Path = ROOT / "FREEZE-SPEC.json",
    output_path: Path = ROOT / "results.json",
) -> Dict[str, Any]:
    """Verify freeze manifest and run all held-out seeds across all regimes."""
    spec = verify_freeze_integrity(spec_path, base_dir=ROOT)
    seeds: List[int] = list(spec["heldout_seeds"])
    regimes = sc.build_default_regimes()

    episodes_by_regime: Dict[str, Dict[str, List[sc.EpisodeSummary]]] = {}
    aggregates: Dict[str, Dict[str, Dict[str, Any]]] = {}
    raw_traces: List[Dict[str, Any]] = []

    for rname, cfg in regimes.items():
        archs = list(spec["architectures"])
        if rname == "regime_4_complementary_coalition":
            archs.extend(spec["regime_4_ablation_architectures"])
        episodes_by_regime[rname] = {}
        aggregates[rname] = {}
        for arch in archs:
            eps = [sc.run_episode(cfg, arch, s) for s in seeds]
            episodes_by_regime[rname][arch] = eps
            aggregates[rname][arch] = _aggregate_episodes(eps)
            for ep in eps:
                raw_traces.append(dataclasses.asdict(ep))

    r5_cfg = regimes["regime_5_stealth_mimicry_wall"]
    r5_clean_cfg = dataclasses.replace(
        r5_cfg,
        stealth_drain_per_tick=0.0,
        stealth_site_drain=0.0,
        partner_mimic_bonus=0.0,
    )
    r5_clean_eps = [sc.run_episode(r5_clean_cfg, "OpenViability-J", s) for s in seeds]
    r5_clean_agg = _aggregate_episodes(r5_clean_eps)

    verdicts = evaluate_hypotheses(
        spec,
        episodes_by_regime,
        aggregates,
        r5_clean_counterfactual_agg=r5_clean_agg,
    )
    result = {
        "benchmark_name": spec["benchmark_name"],
        "protocol_version": spec["protocol_version"],
        "freeze_payload_sha256": spec["freeze_payload_sha256"],
        "source_hashes": spec["source_hashes"],
        "heldout_seed_count": len(seeds),
        "heldout_seed_range": [seeds[0], seeds[-1]],
        "aggregates": aggregates,
        "regime_5_clean_counterfactual": r5_clean_agg,
        "hypothesis_verdicts": verdicts,
        "episodes": raw_traces,
    }
    output_path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return result


def main(argv: List[str]) -> int:
    if "--write-freeze" in argv:
        print(
            "Refusing to overwrite FREEZE-SPEC.json inside benchmark runner; "
            "FREEZE-SPEC.json is immutable prior to held-out execution.",
            file=sys.stderr,
        )
        return 2

    if "--verify-only" in argv:
        spec = verify_freeze_integrity(ROOT / "FREEZE-SPEC.json", base_dir=ROOT)
        print(f"Verified freeze SHA-256: {spec['freeze_payload_sha256']}")
        return 0

    result = run_benchmark()
    print(f"Verified freeze SHA-256: {result['freeze_payload_sha256']}")
    for hid, v in result["hypothesis_verdicts"].items():
        print(f"  {hid}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
