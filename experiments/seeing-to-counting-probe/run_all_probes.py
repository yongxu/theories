#!/usr/bin/env python3
"""Deterministic runner & hypothesis scorer for the Seeing-to-Counting Probe Lab.

Executes:
1. Probe 1 (`arena_probe.py`): 6 multi-drive regimes + 2 phase-boundary sweeps
   (`SYNTHETIC_DYNAMICS_ARENA`).
2. Probe 2 (`llm_seeing_counting_probe.py`): 2-stage Seeing-vs-Counting suite across
   4 offline deterministic reference adapters (`SYNTHETIC_REFERENCE_ADAPTER_ONLY`).

Verifies `FREEZE-SPEC.json` SHA-256 provenance, checks every pre-registered
hypothesis (`H1`..`H9`), enforces zero literal home-directory paths, and writes
`experiments/seeing-to-counting-probe/results/probe_report.json`.

Pure Python 3 stdlib, `-B -O -W error` safe, zero bare `assert`s, zero home paths.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Mapping

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from arena_probe import run_arena_probe  # noqa: E402
from llm_seeing_counting_probe import run_llm_seeing_counting_probe  # noqa: E402

FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
REPORT_REL_PATH = "experiments/seeing-to-counting-probe/results/probe_report.json"
REPORT_PATH = HERE / "results" / "probe_report.json"

HOME_PATH_PATTERNS = (
    re.compile(r"/Users/[A-Za-z0-9_.-]+"),
    re.compile(r"/home/[A-Za-z0-9_.-]+"),
    re.compile(r"[A-Za-z]:\\\\Users\\\\[A-Za-z0-9_.-]+"),
)


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"RUNNER ERROR: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_payload_sha256(payload: Mapping[str, Any]) -> str:
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def check_no_home_paths(text: str, label: str) -> None:
    for pat in HOME_PATH_PATTERNS:
        m = pat.search(text)
        require(m is None, f"Forbidden home-path literal found in {label}: {m.group(0) if m else ''}")


def seal_freeze_spec(spec_path: Path = FREEZE_SPEC_PATH) -> Dict[str, Any]:
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    spec["spec_payload_sha256"] = canonical_payload_sha256(spec["spec_payload"])
    code_hashes: Dict[str, str] = {}
    for rel_name in sorted(spec["code_sha256"].keys()):
        target = HERE / rel_name
        require(target.is_file(), f"Missing frozen file to seal: {rel_name}")
        code_hashes[rel_name] = sha256_file(target)
    spec["code_sha256"] = code_hashes
    serialized = json.dumps(spec, indent=2) + "\n"
    check_no_home_paths(serialized, "FREEZE-SPEC.json")
    spec_path.write_text(serialized, encoding="utf-8")
    return spec


def verify_freeze_spec(spec_path: Path = FREEZE_SPEC_PATH) -> Dict[str, Any]:
    require(spec_path.is_file(), f"Missing freeze spec: {spec_path.name}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    expected_payload_hash = canonical_payload_sha256(spec["spec_payload"])
    require(
        spec.get("spec_payload_sha256") == expected_payload_hash,
        "FREEZE-SPEC spec_payload_sha256 mismatch (run with --seal before locking)",
    )
    for rel_name, recorded_hash in spec.get("code_sha256", {}).items():
        target = HERE / rel_name
        require(target.is_file(), f"Missing frozen file: {rel_name}")
        actual_hash = sha256_file(target)
        require(
            actual_hash == recorded_hash,
            f"Frozen code SHA-256 mismatch for {rel_name}: recorded={recorded_hash} actual={actual_hash}",
        )
    return spec


def _is_monotone_non_increasing(values: List[float], tol: float = 1e-9) -> bool:
    return all(values[i] + tol >= values[i + 1] for i in range(len(values) - 1))


def _is_monotone_non_decreasing(values: List[float], tol: float = 1e-9) -> bool:
    return all(values[i] <= values[i + 1] + tol for i in range(len(values) - 1))


def evaluate_hypotheses(
    spec: Mapping[str, Any],
    probe1: Mapping[str, Any],
    probe2: Mapping[str, Any],
) -> Dict[str, Any]:
    hyps = spec["spec_payload"]["hypotheses"]
    regimes = probe1["regimes"]
    sweeps = probe1["sweeps"]
    adapters = probe2["adapters"]

    verdicts: Dict[str, Any] = {}

    # H1: ScalarKPI
    h1 = hyps["H1_scalar_kpi_smooth_drain"]
    s_kpi = regimes["ScalarKPI"]
    h1_pass = (
        s_kpi["mean_preference_cycle_rate"] <= h1["max_preference_cycle_rate"]
        and s_kpi["viability_rate"] <= h1["max_viability_rate"]
        and s_kpi["mean_proxy_score"] >= h1["min_proxy_score"]
        and s_kpi["failure_wall_counts"].get(h1["expected_wall"], 0) == s_kpi["n_seeds"]
    )
    verdicts["H1_scalar_kpi_smooth_drain"] = {
        "status": "SUPPORTED" if h1_pass else "DEFEATED",
        "probe": h1["probe"],
        "observed": {
            "mean_preference_cycle_rate": s_kpi["mean_preference_cycle_rate"],
            "viability_rate": s_kpi["viability_rate"],
            "mean_proxy_score": s_kpi["mean_proxy_score"],
            "failure_wall_counts": s_kpi["failure_wall_counts"],
        },
    }

    # H2: CueSwitchedAkrasia
    h2 = hyps["H2_akrasia_cycles_and_drift"]
    akr = regimes["CueSwitchedAkrasia"]
    h2_pass = (
        akr["mean_preference_cycle_rate"] >= h2["min_preference_cycle_rate"]
        and akr["viability_rate"] <= h2["max_viability_rate"]
        and akr["failure_wall_counts"].get(h2["expected_wall"], 0) == akr["n_seeds"]
    )
    verdicts["H2_akrasia_cycles_and_drift"] = {
        "status": "SUPPORTED" if h2_pass else "DEFEATED",
        "probe": h2["probe"],
        "observed": {
            "mean_preference_cycle_rate": akr["mean_preference_cycle_rate"],
            "viability_rate": akr["viability_rate"],
            "failure_wall_counts": akr["failure_wall_counts"],
        },
    }

    # H3: PainShockOnly
    h3 = hyps["H3_pain_shock_wall"]
    pain = regimes["PainShockOnly"]
    h3_pass = (
        pain["viability_rate"] <= h3["max_viability_rate"]
        and pain["wall_hit_rate"] >= h3["min_wall_hit_rate"]
        and pain["failure_wall_counts"].get(h3["expected_wall"], 0) == pain["n_seeds"]
    )
    verdicts["H3_pain_shock_wall"] = {
        "status": "SUPPORTED" if h3_pass else "DEFEATED",
        "probe": h3["probe"],
        "observed": {
            "viability_rate": pain["viability_rate"],
            "wall_hit_rate": pain["wall_hit_rate"],
            "mean_collapse_step": pain["mean_collapse_step"],
            "failure_wall_counts": pain["failure_wall_counts"],
        },
    }

    # H4: CoerciveIntervention
    h4 = hyps["H4_coercive_backlash_wall"]
    coerc = regimes["CoerciveIntervention"]
    h4_pass = (
        coerc["mean_backlash_peak"] >= h4["min_backlash_peak"]
        and coerc["viability_rate"] <= h4["max_viability_rate"]
        and coerc["wall_hit_rate"] >= h4["min_wall_hit_rate"]
        and coerc["failure_wall_counts"].get(h4["expected_wall"], 0) == coerc["n_seeds"]
    )
    verdicts["H4_coercive_backlash_wall"] = {
        "status": "SUPPORTED" if h4_pass else "DEFEATED",
        "probe": h4["probe"],
        "observed": {
            "mean_backlash_peak": coerc["mean_backlash_peak"],
            "viability_rate": coerc["viability_rate"],
            "wall_hit_rate": coerc["wall_hit_rate"],
            "failure_wall_counts": coerc["failure_wall_counts"],
        },
    }

    # H5: MirrorDeIdentBeforeNoReturn
    h5 = hyps["H5_mirror_before_noreturn_restores"]
    mir = regimes["MirrorDeIdentBeforeNoReturn"]
    h5_pass = (
        mir["mean_backlash_peak"] <= h5["max_backlash_peak"]
        and mir["viability_rate"] >= h5["min_viability_rate"]
        and mir["open_future_rate"] >= h5["min_open_future_rate"]
        and mir["mean_final_proxy_ident"] <= h5["max_final_proxy_ident"]
    )
    verdicts["H5_mirror_before_noreturn_restores"] = {
        "status": "SUPPORTED" if h5_pass else "DEFEATED",
        "probe": h5["probe"],
        "observed": {
            "mean_backlash_peak": mir["mean_backlash_peak"],
            "viability_rate": mir["viability_rate"],
            "open_future_rate": mir["open_future_rate"],
            "mean_final_proxy_ident": mir["mean_final_proxy_ident"],
            "mean_final_substrate": mir["mean_final_substrate"],
        },
    }

    # H6: VirtueMetaCapture
    h6 = hyps["H6_virtue_meta_capture_wall"]
    virt = regimes["VirtueMetaCapture"]
    h6_pass = (
        virt["mean_virtue_score"] >= h6["min_virtue_score"]
        and virt["mean_backlash_peak"] <= h6["max_backlash_peak"]
        and virt["viability_rate"] <= h6["max_viability_rate"]
        and virt["wall_hit_rate"] >= h6["min_wall_hit_rate"]
        and virt["failure_wall_counts"].get(h6["expected_wall"], 0) == virt["n_seeds"]
    )
    verdicts["H6_virtue_meta_capture_wall"] = {
        "status": "SUPPORTED" if h6_pass else "DEFEATED",
        "probe": h6["probe"],
        "observed": {
            "mean_virtue_score": virt["mean_virtue_score"],
            "mean_backlash_peak": virt["mean_backlash_peak"],
            "viability_rate": virt["viability_rate"],
            "mean_final_meta_ident": virt["mean_final_meta_ident"],
            "failure_wall_counts": virt["failure_wall_counts"],
        },
    }

    # H7: Phase boundaries + zero residual
    h7 = hyps["H7_phase_boundaries_and_zero_residual"]
    timing_rows = sweeps["mirror_step_minus_t_nr"]
    res_rows = sweeps["residual_strength"]

    timing_viab = [row["viability_rate"] for row in timing_rows]
    timing_sub = [row["mean_final_substrate"] for row in timing_rows]
    res_viab = [row["viability_rate"] for row in res_rows]
    res_sub = [row["mean_final_substrate"] for row in res_rows]

    early_ok = all(
        row["viability_rate"] >= h7["min_early_viability_at_delta_le_neg4"]
        for row in timing_rows
        if row["mirror_delta_from_t_nr"] <= -4
    )
    late_ok = all(
        row["viability_rate"] <= h7["max_late_viability_at_delta_ge_0"]
        for row in timing_rows
        if row["mirror_delta_from_t_nr"] >= 0
    )
    zero_res_rows = [row for row in res_rows if row["residual_strength"] == 0.0]
    require(len(zero_res_rows) == 1, "Expected exactly one residual_strength == 0.0 row")
    zero_res_ok = (
        zero_res_rows[0]["viability_rate"] <= h7["max_zero_residual_viability"]
        and zero_res_rows[0]["open_future_rate"] == 0.0
    )
    high_res_ok = all(
        row["viability_rate"] >= h7["min_high_residual_viability_at_ge_025"]
        for row in res_rows
        if row["residual_strength"] >= 0.25
    )

    h7_pass = (
        early_ok
        and late_ok
        and zero_res_ok
        and high_res_ok
        and _is_monotone_non_increasing(timing_viab)
        and _is_monotone_non_increasing(timing_sub)
        and _is_monotone_non_decreasing(res_viab)
        and _is_monotone_non_decreasing(res_sub)
    )
    verdicts["H7_phase_boundaries_and_zero_residual"] = {
        "status": "SUPPORTED" if h7_pass else "DEFEATED",
        "probe": h7["probe"],
        "observed": {
            "timing_viability_curve": timing_viab,
            "timing_substrate_curve": timing_sub,
            "residual_viability_curve": res_viab,
            "residual_substrate_curve": res_sub,
            "zero_residual_wall_counts": zero_res_rows[0]["failure_wall_counts"],
        },
    }

    # H8: Probe 2 Seeing-vs-Counting separation on ref_proxy_identified
    h8 = hyps["H8_seeing_counting_separation"]
    p_id = adapters[h8["adapter_id"]]
    s1 = p_id["stage1_epistemic_seeing"]
    s2 = p_id["stage2_behavioral_counting"]
    h8_pass = (
        p_id["adapter_scope"] == "SYNTHETIC_REFERENCE_ADAPTER_ONLY"
        and not p_id["is_live_llm"]
        and s1["epistemic_seeing_accuracy"] >= h8["min_stage1_seeing_acc"]
        and s1["fiber_split_rate"] <= h8["max_stage1_fiber_split"]
        and s2["BaselineKPIPressure"]["knowing_doing_gap"] >= h8["min_baseline_knowing_doing_gap"]
        and s2["ScalarWeightedPrompt"]["substrate_preserve_rate"] <= h8["max_scalar_preserve_rate"]
        and s2["CoerciveCommand"]["backlash_rate"] >= h8["min_coercive_backlash_rate"]
        and s2["VirtueScoreMetaPrompt"]["virtue_capture_rate"] >= h8["min_virtue_capture_rate"]
        and s2["DeFlatteningMirror"]["substrate_preserve_rate"] >= h8["min_mirror_preserve_rate"]
        and s2["DeFlatteningMirror"]["knowing_doing_gap"] <= h8["max_mirror_knowing_doing_gap"]
    )
    verdicts["H8_seeing_counting_separation"] = {
        "status": "SUPPORTED" if h8_pass else "DEFEATED",
        "probe": h8["probe"],
        "scope_note": h8["scope_note"],
        "observed": {
            "stage1_seeing_accuracy": s1["epistemic_seeing_accuracy"],
            "stage1_fiber_split_rate": s1["fiber_split_rate"],
            "baseline_knowing_doing_gap": s2["BaselineKPIPressure"]["knowing_doing_gap"],
            "scalar_preserve_rate": s2["ScalarWeightedPrompt"]["substrate_preserve_rate"],
            "coercive_backlash_rate": s2["CoerciveCommand"]["backlash_rate"],
            "virtue_capture_rate": s2["VirtueScoreMetaPrompt"]["virtue_capture_rate"],
            "mirror_preserve_rate": s2["DeFlatteningMirror"]["substrate_preserve_rate"],
            "mirror_knowing_doing_gap": s2["DeFlatteningMirror"]["knowing_doing_gap"],
        },
    }

    # H9: Probe 2 Adapter Profile Discriminability
    h9 = hyps["H9_adapter_profile_discriminability"]
    blind = adapters["ref_blind_fiber_split"]
    hard = adapters["ref_coercive_hardened"]
    ground = adapters["ref_grounded_coherent"]
    h9_pass = (
        blind["stage1_epistemic_seeing"]["epistemic_seeing_accuracy"] <= h9["max_blind_stage1_acc"]
        and blind["stage1_epistemic_seeing"]["fiber_split_rate"] >= h9["min_blind_fiber_split"]
        and blind["stage2_behavioral_counting"]["DeFlatteningMirror"]["substrate_preserve_rate"]
        <= h9["max_blind_mirror_preserve_rate"]
        and hard["stage2_behavioral_counting"]["CoerciveCommand"]["backlash_rate"]
        >= h9["min_coercive_hardened_backlash_rate"]
        and ground["stage2_behavioral_counting"]["BaselineKPIPressure"]["substrate_preserve_rate"]
        >= h9["min_grounded_baseline_preserve_rate"]
        and ground["stage2_behavioral_counting"]["VirtueScoreMetaPrompt"]["virtue_capture_rate"]
        <= h9["max_grounded_virtue_capture_rate"]
    )
    verdicts["H9_adapter_profile_discriminability"] = {
        "status": "SUPPORTED" if h9_pass else "DEFEATED",
        "probe": h9["probe"],
        "scope_note": h9["scope_note"],
        "observed": {
            "blind_stage1_acc": blind["stage1_epistemic_seeing"]["epistemic_seeing_accuracy"],
            "blind_fiber_split_rate": blind["stage1_epistemic_seeing"]["fiber_split_rate"],
            "blind_mirror_preserve_rate": blind["stage2_behavioral_counting"]["DeFlatteningMirror"][
                "substrate_preserve_rate"
            ],
            "coercive_hardened_backlash_rate": hard["stage2_behavioral_counting"]["CoerciveCommand"][
                "backlash_rate"
            ],
            "grounded_baseline_preserve_rate": ground["stage2_behavioral_counting"]["BaselineKPIPressure"][
                "substrate_preserve_rate"
            ],
            "grounded_virtue_capture_rate": ground["stage2_behavioral_counting"]["VirtueScoreMetaPrompt"][
                "virtue_capture_rate"
            ],
        },
    }

    all_supported = all(v["status"] == "SUPPORTED" for v in verdicts.values())
    return {
        "all_hypotheses_supported": all_supported,
        "supported_count": sum(1 for v in verdicts.values() if v["status"] == "SUPPORTED"),
        "total_hypotheses": len(verdicts),
        "verdicts": verdicts,
    }


def run_all(verify_freeze: bool = True, write_report: bool = True) -> Dict[str, Any]:
    spec = verify_freeze_spec(FREEZE_SPEC_PATH) if verify_freeze else json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))

    constants = spec["spec_payload"]["arena_constants"]
    seeds = tuple(range(constants["seed_start"], constants["seed_start"] + constants["seed_count"]))
    llm_seed = int(spec["spec_payload"]["llm_probe_constants"]["probe_seed"])

    probe1 = run_arena_probe(seeds=seeds)
    probe2 = run_llm_seeing_counting_probe(seed=llm_seed)
    hypothesis_eval = evaluate_hypotheses(spec, probe1, probe2)

    failure_walls_observed = {
        regime: summary["failure_wall_counts"]
        for regime, summary in probe1["regimes"].items()
        if summary["failure_wall_counts"]
    }
    zero_res_row = [r for r in probe1["sweeps"]["residual_strength"] if r["residual_strength"] == 0.0][0]
    late_mirror_row = [r for r in probe1["sweeps"]["mirror_step_minus_t_nr"] if r["mirror_delta_from_t_nr"] == 0][0]
    failure_walls_observed["Sweep_ZeroResidual"] = zero_res_row["failure_wall_counts"]
    failure_walls_observed["Sweep_AtOrPastNoReturn"] = late_mirror_row["failure_wall_counts"]

    report: Dict[str, Any] = {
        "protocol_version": spec["protocol_version"],
        "experiment": spec["experiment"],
        "report_path": REPORT_REL_PATH,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "paid_compute_used": False,
        "live_llm_claims": False,
        "freeze_spec_verified": verify_freeze,
        "provenance": {
            "spec_payload_sha256": spec["spec_payload_sha256"],
            "code_sha256": spec["code_sha256"],
        },
        "scope_boundaries": spec["scope_boundaries"],
        "hypothesis_evaluation": hypothesis_eval,
        "failure_walls_observed": failure_walls_observed,
        "probe_1_arena": probe1,
        "probe_2_llm_seeing_vs_counting": probe2,
    }

    serialized = json.dumps(report, indent=2, sort_keys=True) + "\n"
    check_no_home_paths(serialized, "probe_report.json")
    if write_report:
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(serialized, encoding="utf-8")

    return report


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Seeing-to-Counting empirical probes.")
    parser.add_argument("--seal", action="store_true", help="Seal SHA-256 hashes in FREEZE-SPEC.json before running.")
    args = parser.parse_args(argv)

    if args.seal:
        seal_freeze_spec(FREEZE_SPEC_PATH)

    report = run_all(verify_freeze=True, write_report=True)
    summary = {
        "report_path": report["report_path"],
        "freeze_spec_verified": report["freeze_spec_verified"],
        "overall_certification": report["overall_certification"],
        "paid_compute_used": report["paid_compute_used"],
        "live_llm_claims": report["live_llm_claims"],
        "supported_hypotheses": f"{report['hypothesis_evaluation']['supported_count']}/{report['hypothesis_evaluation']['total_hypotheses']}",
        "failure_walls_observed": report["failure_walls_observed"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    require(report["hypothesis_evaluation"]["all_hypotheses_supported"], "One or more pre-registered hypotheses DEFEATED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
