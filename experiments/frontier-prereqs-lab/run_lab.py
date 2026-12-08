#!/usr/bin/env python3
"""Pre-registration & Execution Orchestrator for Frontier Prerequisites Lab (FP1).

Pure Python 3 standard library only, `-B -O -W error` safe (zero bare `assert`,
zero local home-path literals, `sys.dont_write_bytecode = True`).

Modes:
  calibrate   Run calibration seeds (101..105) prior to freezing.
  freeze      Write FREEZE-SPEC.json locking SHA-256 digests of protocol & lab scripts.
  run         Verify FREEZE-SPEC.json SHA-256 digests, run held-out seeds (5001..5005),
              check all pre-registered H1..H6 gates, and write RESULTS.json.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform
import sys
import time
from typing import Any, Dict, Sequence

sys.dont_write_bytecode = True

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import haar_polar_rg_holonomy_lab as q_lab  # noqa: E402
import pnp_seam_and_wall1b2_lab as p_lab  # noqa: E402

NEVER_CERTIFIED_BY_FINITE_LOGS = (
    "Finite pre-registered CPU checks verify finite-scale formulas and refute overclaims, "
    "but NEVER certify P != NP, NEXP not-in TC^0, 4D continuum Yang-Mills existence, "
    "general Type III Tomita-Takesaki, or any evaluative target (Rule 2 / 验 ⊭ / 独 ⊭)."
)

FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"
RESULTS_PATH: Path = HERE / "RESULTS.json"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "pnp_seam_and_wall1b2_lab.py",
    "haar_polar_rg_holonomy_lab.py",
    "run_lab.py",
)

CALIBRATION_SEEDS: tuple[int, ...] = (101, 102, 103, 104, 105)
HELDOUT_SEEDS: tuple[int, ...] = (5001, 5002, 5003, 5004, 5005)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_freeze_spec() -> Dict[str, Any]:
    hashes: Dict[str, str] = {}
    for rel in FROZEN_FILES:
        fpath = HERE / rel
        require(fpath.is_file(), f"Missing frozen file: {rel}")
        hashes[rel] = sha256_file(fpath)
    spec: Dict[str, Any] = {
        "schema_version": 1,
        "study_id": "frontier-prereqs-fp1-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "created_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "calibration_seeds": list(CALIBRATION_SEEDS),
        "heldout_seeds": list(HELDOUT_SEEDS),
        "frozen_file_sha256": hashes,
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze_spec() -> tuple[Dict[str, Any], str]:
    require(FREEZE_PATH.is_file(), f"Missing freeze manifest: {FREEZE_PATH.name}")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "FREEZE-SPEC.json missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    hashes = spec.get("frozen_file_sha256") or {}
    require(set(hashes.keys()) == set(FROZEN_FILES), "Frozen file set mismatch")
    for rel, expected in hashes.items():
        actual = sha256_file(HERE / rel)
        require(
            actual == expected,
            f"Pre-registration SHA-256 mismatch on {rel}: expected {expected}, got {actual}",
        )
    return spec, sha256_file(FREEZE_PATH)


def evaluate_hypotheses(part_a: Dict[str, Any], part_b: Dict[str, Any]) -> Dict[str, Any]:
    """Evaluate pre-registered H1..H6 criteria verbatim without post-hoc adjustment."""
    p1_by_case = {r["case"]: r for r in part_a["part1_fourier_vs_wall1b2"]["cases"]}
    p2_by_case = {r["case"]: r for r in part_a["part2_depth3_is_collapse"]["cases"]}
    p3_rows = part_a["part3_joint_pnp2_pnp3"]["cook_levin_rows"]
    p3_ledger = part_a["part3_joint_pnp2_pnp3"]["kraft_soi_gap2"]

    # H1: Fourier/CF gains vs Wall 1B-2 & non-regular failures
    g_lr = p1_by_case["gain_low_rank_regular"]
    g_s4 = p1_by_case["gain_sylvester_orthogonal_s4"]
    g_s8 = p1_by_case["gain_sylvester_orthogonal_s8"]
    f_nr = p1_by_case["fail_non_regular_superinc"]
    f_w8 = p1_by_case["fail_wall_1b2_dense_expander_s8"]
    f_w12 = p1_by_case["fail_wall_1b2_dense_expander_s12"]

    h1_pass = (
        g_lr["multidim_mean_err"] is not None
        and g_lr["multidim_mean_err"] <= 0.05
        and g_lr["multidim_mean_speedup"] > 2.0
        and g_s4["orthogonal_cf_dp_mean_err"] <= 0.05
        and g_s4["orthogonal_cf_dp_mean_speedup"] > 5.0
        and g_s8["orthogonal_cf_dp_mean_err"] <= 0.05
        and g_s8["orthogonal_cf_dp_mean_speedup"] > 5.0
        and f_nr["orthogonal_cf_dp_mean_err"] > 0.05
        and "WALL_1B2_FOURIER_GRID_EXCEEDS_2N" in f_w8["multidim_statuses"]
        and "WALL_1B2_FOURIER_GRID_EXCEEDS_2N" in f_w12["multidim_statuses"]
        and f_w8["orthogonal_cf_dp_mean_err"] > 0.05
        and f_w12["orthogonal_cf_dp_mean_err"] > 0.05
    )

    # H2: Depth-3 IS-Collapse for s_2 >= 3 + Wall 1B-2 control
    d3_pass = True
    for key in ("sparse_d3_n18_s1_19_s2_3", "sparse_d3_n18_s1_19_s2_4", "sparse_d3_n18_s1_19_s2_5"):
        row = p2_by_case[key]
        if not (
            row["exact_max_err"] == 0.0
            and row["exact_mean_speedup"] > 1.25
            and row["quantile_hoeffding_max_err"] is not None
            and row["quantile_hoeffding_max_err"] <= row["quantile_hoeffding_bound"]
            and row["quantile_hoeffding_mean_speedup"] > 1.25
        ):
            d3_pass = False
    d3_wall = p2_by_case["wall1b2_dense_d3_n16_s1_8_s2_3"]
    h2_pass = d3_pass and ("WALL_1B2_EXCEEDS_2N" in d3_wall["statuses"])

    # H3: Joint PNP2 x PNP3 (D_{x,E} Wall 1C vs pK^t compressible witness)
    m12_rows = {(r["family"], r["fault_mode"]): r for r in p3_rows if r["m"] == 12}
    h3_pass = (
        m12_rows[("A_structured_tc0", "row_defect")]["split_half_gf2_rank"] <= 4
        and m12_rows[("A_structured_tc0", "row_defect")]["bilinear_speedup"] >= 10.0
        and m12_rows[("B_sparse_local", "row_defect")]["split_half_gf2_rank"] <= 4
        and m12_rows[("B_sparse_local", "row_defect")]["bilinear_speedup"] >= 10.0
        and m12_rows[("C_spn_incompressible_wall1c", "row_defect")]["split_half_gf2_rank"] >= 60
        and m12_rows[("C_spn_incompressible_wall1c", "row_defect")]["pkt_status"] == "WALL_1C_INCOMPRESSIBLE"
        and m12_rows[("D_spn_low_pkt_witness", "row_defect")]["split_half_gf2_rank"] >= 60
        and m12_rows[("D_spn_low_pkt_witness", "row_defect")]["bilinear_status"] == "WALL_1C_FULL_RANK_BLOCKED"
        and m12_rows[("D_spn_low_pkt_witness", "row_defect")]["pkt_status"] == "PKT_DEOBFUSCATED_FAST"
        and m12_rows[("D_spn_low_pkt_witness", "row_defect")]["pkt_speedup_vs_bb"] >= 5.0
        and p3_ledger["kraft_bound_satisfied"]
        and p3_ledger["pkt_restored_soi_defect_bits"] < p3_ledger["det_kt_soi_defect_bits"]
    )

    # H4: Haar orthogonality & block-spin RG
    haar = part_b["haar_orthogonality"]
    rg = part_b["block_spin_rg"]
    h4_pass = (
        haar["u1_quadrature_max_err"] < 1e-11
        and haar["su2_radial_quadrature_max_err"] < 1e-11
        and haar["su2_mc_2000_mean_err"] < haar["su2_mc_200_mean_err"]
        and haar["su2_peter_weyl_conv_mean_err"] < 0.05
        and haar["non_haar_biased_orthogonality_violation"] > 0.05
        and rg["stable_rg_regime"]["all_steps_positive"]
        and rg["stable_rg_regime"]["final_certified_gap_lb"] > 0.1
        and not rg["excessive_defect_countermodel"]["all_steps_positive"]
    )

    # H5: AF/UHF modular flow + polar decomposition
    polar = part_b["af_uhf_modular_polar"]
    h5_pass = (
        polar["polar_decomp_max_err"] < 1e-12
        and polar["s0_involution_max_err"] < 1e-12
        and polar["j_involution_max_err"] < 1e-12
        and polar["kms_identity_max_err"] < 1e-12
        and polar["inductive_limit_compat_max_err"] < 1e-12
        and polar["connes_cocycle_max_err"] < 1e-12
        and polar["connes_intertwining_max_err"] < 1e-12
        and polar["non_faithful_control_min_eig"] == 0.0
    )

    # H6: Dynamic plaquette holonomy walk (KRW5 Door 1)
    hol = part_b["krw5_dynamic_plaquette_holonomy"]
    h6_pass = (
        hol["parity3_plaquettes"] == 6
        and hol["xor2_plaquettes"] == 1
        and hol["zero_holonomy_coherent"]["max_log_hol"] < 1e-12
        and hol["zero_holonomy_coherent"]["broken_twist_total"] == 0
        and hol["bounded_oplax_rg_walk"]["within_oplax_envelope"]
        and hol["bounded_oplax_rg_walk"]["broken_twist_total"] == 0
        and hol["krw5_door1_adversarial_twist"]["peak_log_hol"] > 0.5
        and hol["krw5_door1_adversarial_twist"]["broken_twist_events"] >= 1
    )

    statuses = {
        "H1_FourierCFCAPP_Gain_vs_Wall1B2": "SUPPORTED" if h1_pass else "DEFEATED",
        "H2_Depth3_ISCollapse_s2_ge_3": "SUPPORTED" if h2_pass else "DEFEATED",
        "H3_Joint_PNP2_x_PNP3_Wall1C_vs_pKt": "SUPPORTED" if h3_pass else "DEFEATED",
        "H4_Haar_Orthogonality_and_BlockSpin_RG": "SUPPORTED" if h4_pass else "DEFEATED",
        "H5_AF_UHF_ModularFlow_and_Polar": "SUPPORTED" if h5_pass else "DEFEATED",
        "H6_Dynamic_Plaquette_Holonomy_KRW5_Door1": "SUPPORTED" if h6_pass else "DEFEATED",
    }
    return {
        "all_supported": all(v == "SUPPORTED" for v in statuses.values()),
        "statuses": statuses,
    }


def run_suite(mode: str, seeds: Sequence[int], freeze_sha: str | None) -> Dict[str, Any]:
    t0 = time.monotonic()
    part_a = p_lab.run_all(seeds)
    part_b = q_lab.run_all(seeds)
    elapsed = round(time.monotonic() - t0, 4)
    hyp = evaluate_hypotheses(part_a, part_b)
    return {
        "schema_version": 1,
        "study_id": "frontier-prereqs-fp1-v1",
        "mode": mode,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "epistemic_note": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "freeze_spec_sha256": freeze_sha,
        "python_version": platform.python_version(),
        "seeds": list(seeds),
        "wall_seconds": elapsed,
        "hypotheses": hyp,
        "part_a_complexity": part_a,
        "part_b_physics_oplax_rg": part_b,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="FP1 Frontier Prerequisites Lab runner.")
    parser.add_argument("mode", choices=("calibrate", "freeze", "run"))
    args = parser.parse_args(argv)

    if args.mode == "calibrate":
        payload = run_suite("calibrate", CALIBRATION_SEEDS, freeze_sha=None)
        print(json.dumps(payload["hypotheses"], indent=2))
        print(f"wall_seconds={payload['wall_seconds']} certification={payload['overall_certification']}")
        return 0

    if args.mode == "freeze":
        spec = write_freeze_spec()
        print(f"Wrote {FREEZE_PATH.name} ({len(spec['frozen_file_sha256'])} files locked)")
        return 0

    spec, freeze_sha = verify_freeze_spec()
    payload = run_suite("heldout", tuple(spec["heldout_seeds"]), freeze_sha=freeze_sha)
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Verified FREEZE-SPEC.json ({freeze_sha[:12]}...) and wrote {RESULTS_PATH.name}")
    print(json.dumps(payload["hypotheses"], indent=2))
    print(f"wall_seconds={payload['wall_seconds']} certification={payload['overall_certification']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
