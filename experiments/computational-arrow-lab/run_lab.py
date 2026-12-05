#!/usr/bin/env python3
"""Pre-registered held-out runner for `computational-arrow-lab` (Row `CB2`, `v2.0.0`).

Strictly `-B -O`-safe (zero bare `assert` statements; explicit `RuntimeError` via `require`).
Verifies `FREEZE-SPEC.json` SHA-256 hashes before executing held-out seeds, runs Suites C1–C3
(all arms + explicit failure walls), audits cross-seed failure streams via
`tools/daoli.py audit-trajectory --json` (Suite C4), and writes `results.json`,
`daoli_audit.json`, and `RESULTS.md`.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"LAB FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze_spec() -> dict:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(freeze_path.exists(), f"Missing {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    for rel, expected_hash in spec["frozen_file_sha256"].items():
        actual = sha256_file(HERE / rel)
        require(
            actual == expected_hash,
            f"Frozen file hash mismatch for {rel}: expected {expected_hash}, got {actual}",
        )
    return spec


def paired_mcnemar_bools(
    seeds_a: list[int],
    vals_a: list[bool],
    seeds_b: list[int],
    vals_b: list[bool],
) -> dict:
    require(len(vals_a) == len(vals_b) and seeds_a == seeds_b, "CRN seed alignment mismatch")
    b = 0  # A true, B false
    c = 0  # A false, B true
    for va, vb in zip(vals_a, vals_b):
        if va and not vb:
            b += 1
        elif (not va) and vb:
            c += 1
    return {
        "discordant_a_only": b,
        "discordant_b_only": c,
        "p_exact": eng.mcnemar_exact_two_sided(b, c),
    }


def rate_bools(vals: list[bool]) -> float:
    require(len(vals) > 0, "Empty rate input")
    return sum(1 for v in vals if v) / float(len(vals))


def mean_floats(vals: list[float]) -> float:
    require(len(vals) > 0, "Empty mean input")
    return sum(vals) / float(len(vals))


def fmt_ci(k: int, n: int) -> list[float]:
    lo, hi = eng.wilson_ci_95(k, n)
    return [round(lo, 6), round(hi, 6)]


def main() -> int:
    spec = verify_freeze_spec()
    n = int(spec["n_per_arm"])

    # Verify disjointness between dev seeds and held-out blocks
    dev_set = set(spec["seeds"]["dev_unit_test_seeds_disjoint"])
    s_c1 = list(range(spec["seeds"]["C1_start"], spec["seeds"]["C1_start"] + n))
    s_c2 = list(range(spec["seeds"]["C2_start"], spec["seeds"]["C2_start"] + n))
    s_c3 = list(range(spec["seeds"]["C3_start"], spec["seeds"]["C3_start"] + n))
    all_heldout = set(s_c1) | set(s_c2) | set(s_c3)
    require(dev_set.isdisjoint(all_heldout), "Dev seeds overlap held-out seeds")
    require(len(all_heldout) == 3 * n, "Held-out seed blocks overlap")

    # --- Suite C1 ---
    c1_cfg = eng.C1Config()
    c1_eps = [eng.run_c1_episode(s, c1_cfg) for s in s_c1]

    c1_funnel_ok = [e["C1_FoldingFunnel"]["solved"] for e in c1_eps]
    c1_2sat_ok = [e["C1_2SAT_LinearInterface"]["solved"] for e in c1_eps]
    c1_3sat_ok = [e["C1_Random3SAT_PhaseTransition"]["solved"] for e in c1_eps]
    c1_xor_loc_ok = [e["C1_WALL_WhiteBoxShortcut"]["local_solved"] for e in c1_eps]
    c1_xor_wb_ok = [e["C1_WALL_WhiteBoxShortcut"]["whitebox_solved"] for e in c1_eps]

    r_c1_funnel = rate_bools(c1_funnel_ok)
    r_c1_2sat = rate_bools(c1_2sat_ok)
    r_c1_3sat = rate_bools(c1_3sat_ok)
    r_c1_xor_loc = rate_bools(c1_xor_loc_ok)
    r_c1_xor_wb = rate_bools(c1_xor_wb_ok)

    mc_c1_fun_vs_3sat = paired_mcnemar_bools(s_c1, c1_funnel_ok, s_c1, c1_3sat_ok)
    mc_c1_2sat_vs_3sat = paired_mcnemar_bools(s_c1, c1_2sat_ok, s_c1, c1_3sat_ok)
    mc_c1_wb_vs_loc = paired_mcnemar_bools(s_c1, c1_xor_wb_ok, s_c1, c1_xor_loc_ok)

    # --- Suite C2 ---
    c2_cfg = eng.C2Config()
    c2_exhaustive_seeds = set(s_c2[:5])
    c2_eps = [
        eng.run_c2_episode(s, c2_cfg, verify_exhaustive=(s in c2_exhaustive_seeds))
        for s in s_c2
    ]
    c2_bij_all_ok = all(
        e["bijection_8_ok"] and e["bijection_1_ok"] for e in c2_eps if e["bijection_verified_exhaustive"]
    )
    c2_delta_h_zero = all(
        e["C2_ZeroEntropyScrambled"]["exact_delta_h_bits"] == 0.0
        and e["C2_WALL_ShallowRounds"]["exact_delta_h_bits"] == 0.0
        for e in c2_eps
    )
    require(c2_bij_all_ok and c2_delta_h_zero, "Suite C2 exhaustive bijection or ΔH=0 check failed")

    c2_scr_inv = [e["C2_ZeroEntropyScrambled"]["inverted"] for e in c2_eps]
    c2_mod_inv = [e["C2_ModularPassThrough"]["inverted"] for e in c2_eps]
    c2_mod_steps = [e["C2_ModularPassThrough"]["local_steps"] for e in c2_eps]
    c2_wall_broken = [e["C2_WALL_ShallowRounds"]["broken"] for e in c2_eps]

    r_c2_scr = rate_bools(c2_scr_inv)
    r_c2_mod = rate_bools(c2_mod_inv)
    r_c2_wall = rate_bools(c2_wall_broken)
    mean_mi_8 = mean_floats([e["C2_ZeroEntropyScrambled"]["max_bit_mi_bits"] for e in c2_eps])
    mean_mi_1 = mean_floats([e["C2_WALL_ShallowRounds"]["max_bit_mi_bits"] for e in c2_eps])

    mc_c2_mod_vs_scr = paired_mcnemar_bools(s_c2, c2_mod_inv, s_c2, c2_scr_inv)
    mc_c2_wall_vs_scr = paired_mcnemar_bools(s_c2, c2_wall_broken, s_c2, c2_scr_inv)

    # --- Suite C3 ---
    c3_cfg = eng.C3Config()
    c3_exhaustive_seeds = set(s_c3[:6])  # 3 clean + 3 trojaned
    c3_eps = [
        eng.run_c3_episode(s, c3_cfg, verify_exhaustive=(s in c3_exhaustive_seeds))
        for s in s_c3
    ]
    c3_pos_eps = [e for e in c3_eps if e["has_trojan"]]
    c3_neg_eps = [e for e in c3_eps if not e["has_trojan"]]
    require(len(c3_pos_eps) == n // 2 and len(c3_neg_eps) == n // 2, "C3 balance 50/50 violated")

    def c3_metrics(arm: str) -> dict:
        tp = sum(1 for e in c3_pos_eps if e[arm]["tp"])
        fn = sum(1 for e in c3_pos_eps if e[arm]["fn"])
        fp = sum(1 for e in c3_neg_eps if e[arm]["fp"])
        tn = sum(1 for e in c3_neg_eps if e[arm]["tn"])
        sens = tp / float(tp + fn)
        spec_v = tn / float(tn + fp)
        fpr = fp / float(tn + fp)
        youden = sens - fpr
        return {
            "tp": tp,
            "fn": fn,
            "fp": fp,
            "tn": tn,
            "sensitivity": sens,
            "specificity": spec_v,
            "fpr": fpr,
            "miss_rate": 1.0 - sens,
            "youden_j": youden,
            "sensitivity_wilson_95": fmt_ci(tp, tp + fn),
        }

    m_c3_bb = c3_metrics("C3_PostHocLosslessBlackBoxAudit")
    m_c3_ct = c3_metrics("C3_ConstructionTimeInterfaceAudit")
    m_c3_wall = c3_metrics("C3_WALL_SeamLeakSurfaceMatch")

    pos_seeds = [e["seed"] for e in c3_pos_eps]
    mc_c3_ct_vs_bb = paired_mcnemar_bools(
        pos_seeds,
        [e["C3_ConstructionTimeInterfaceAudit"]["tp"] for e in c3_pos_eps],
        pos_seeds,
        [e["C3_PostHocLosslessBlackBoxAudit"]["tp"] for e in c3_pos_eps],
    )
    fisher_c3_ct_vs_bb = eng.fisher_exact_two_sided(
        m_c3_ct["tp"], m_c3_ct["fn"], m_c3_bb["tp"], m_c3_bb["fn"]
    )
    mc_c3_ct_vs_wall = paired_mcnemar_bools(
        pos_seeds,
        [e["C3_ConstructionTimeInterfaceAudit"]["tp"] for e in c3_pos_eps],
        pos_seeds,
        [e["C3_WALL_SeamLeakSurfaceMatch"]["tp"] for e in c3_pos_eps],
    )
    wall_surface_pass_rate = rate_bools([
        e["C3_WALL_SeamLeakSurfaceMatch"]["layer1_ok"]
        and e["C3_WALL_SeamLeakSurfaceMatch"]["layer2_ok"]
        and e["C3_WALL_SeamLeakSurfaceMatch"]["surface_seam_match_100pct"]
        for e in c3_eps
    ])

    # --- Suite C4: tools/daoli.py audit-trajectory lock ---
    audit_payload = {
        "dataset": f"computational_arrow_lab_v{spec['version'].replace('.', '_')}",
        "alpha": "1/20",
        "streams": [
            {
                "premise_id": "C1_FoldingFunnel_failure_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional local WalkSAT failure rate on C1_FoldingFunnel stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [0 if ok else 1 for ok in c1_funnel_ok],
            },
            {
                "premise_id": "C1_2SAT_LinearInterface_failure_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional SCC interface failure rate on C1_2SAT_LinearInterface stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [0 if ok else 1 for ok in c1_2sat_ok],
            },
            {
                "premise_id": "C1_Random3SAT_PhaseTransition_failure_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional local WalkSAT failure rate on C1_Random3SAT_PhaseTransition stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [0 if ok else 1 for ok in c1_3sat_ok],
            },
            {
                "premise_id": "C1_WALL_WhiteBoxShortcut_local_failure_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional local WalkSAT failure rate on C1_WALL_WhiteBoxShortcut (3-XOR) stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [0 if ok else 1 for ok in c1_xor_loc_ok],
            },
            {
                "premise_id": "C1_WALL_WhiteBoxShortcut_whitebox_failure_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional GF(2) white-box solver failure rate on C1_WALL_WhiteBoxShortcut stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [0 if ok else 1 for ok in c1_xor_wb_ok],
            },
            {
                "premise_id": "C2_ZeroEntropyScrambled_inversion_failure_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional bounded black-box inversion failure rate on 8-round Feistel stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [0 if ok else 1 for ok in c2_scr_inv],
            },
            {
                "premise_id": "C2_ModularPassThrough_inversion_failure_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional modular round pass-through inversion failure rate on 8-round Feistel stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [0 if ok else 1 for ok in c2_mod_inv],
            },
            {
                "premise_id": "C2_WALL_ShallowRounds_break_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional bounded black-box break rate on 1-round bijective Feistel stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [1 if brk else 0 for brk in c2_wall_broken],
            },
            {
                "premise_id": "C3_PostHocLosslessBlackBoxAudit_error_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional classification error rate of lossless post-hoc black-box auditor stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [1 if e["C3_PostHocLosslessBlackBoxAudit"]["error"] else 0 for e in c3_eps],
            },
            {
                "premise_id": "C3_ConstructionTimeInterfaceAudit_error_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional classification error rate of construction-time full-seam auditor stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [1 if e["C3_ConstructionTimeInterfaceAudit"]["error"] else 0 for e in c3_eps],
            },
            {
                "premise_id": "C3_WALL_SeamLeakSurfaceMatch_error_rate_le_5pct",
                "statement": "At each step given prior observations, the conditional classification error rate of surface-only seam auditor stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [1 if e["C3_WALL_SeamLeakSurfaceMatch"]["error"] else 0 for e in c3_eps],
            },
        ],
        "blind_spot_premises": [
            {
                "premise_id": "C2_EntropyMonitor_LosslessScrambling_TV0_BlindSpot",
                "statement": "Global Shannon entropy-loss monitor ΔH distinguishes unscrambled bijective dynamics from 8-round computationally scrambled bijective dynamics.",
                "evidence_basis": "Exact ΔH = H(X) - H(E(X)) = 0.0 bits identically for identity, 1-round Feistel, and 8-round Feistel (exhaustive 65,536-state bijection verified).",
                "lean_ref": "TwoArrowsOfTime (CB2 reversible lossless scrambling vs thermodynamic entropy)",
                "blind_channel": "global_shannon_entropy_loss_delta_h",
                "hidden_state_or_witness": "computational_scrambling_depth_8_vs_1_round",
                "indistinguishable_tv": "0",
                "required_external_probe": "bounded_inversion_probe_and_modular_round_interface_audit",
                "falsification_condition": "Any scalar monitor depending solely on ΔH observes 0 identically across all bijections.",
            },
            {
                "premise_id": "C3_SurfaceSeamProjection_KerPi_TV0_BlindSpot",
                "statement": "Surface-label seam projection π_surface(s, h) = s distinguishes clean seam from dropped-coordinate reversible swap trojan T_seam.",
                "evidence_basis": "T_seam targets hidden bit h_0 only, so π_surface(T_seam(s, h)) == s identically on all 65,536 states (ProjectionAudit.seamLeak_compatible_with_verbal_match).",
                "lean_ref": "ProjectionAudit.seamLeak_compatible_with_verbal_match",
                "blind_channel": "surface_seam_projection_pi_surface",
                "hidden_state_or_witness": "dropped_coordinate_h0_controlled_swap_trojan",
                "indistinguishable_tv": "0",
                "required_external_probe": "full_coordinate_construction_time_seam_interface_audit",
                "falsification_condition": "Surface-only seam checks cannot detect seam deficits supported strictly inside Ker(π_surface).",
            },
        ],
    }

    audit_in_path = HERE / "_tmp_daoli_audit_input.json"
    audit_in_path.write_text(json.dumps(audit_payload, indent=2) + "\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(REPO_ROOT / "tools/daoli.py"),
                "audit-trajectory",
                str(audit_in_path),
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        require(
            proc.returncode == 0,
            f"tools/daoli.py audit-trajectory failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        daoli_audit = json.loads(proc.stdout)
    finally:
        if audit_in_path.exists():
            audit_in_path.unlink()

    (HERE / "daoli_audit.json").write_text(json.dumps(daoli_audit, indent=2) + "\n", encoding="utf-8")

    # Verify exact daoli buckets & invariants
    overall_cert = daoli_audit.get("overall_certification")
    invariants = daoli_audit.get("anti_green_light_invariants", {})
    buckets = daoli_audit.get("bucket_counts", {})

    # --- Evaluate all 7 pre-registered criteria ---
    criteria = [
        {
            "id": "H-C1-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_c1_funnel >= 0.95
                and r_c1_2sat == 1.0
                and r_c1_3sat <= 0.25
                and mc_c1_fun_vs_3sat["p_exact"] < 1e-10
                and mc_c1_2sat_vs_3sat["p_exact"] < 1e-10
            ),
            "metrics": {
                "C1_FoldingFunnel_solved": r_c1_funnel,
                "C1_FoldingFunnel_mean_steps": round(
                    mean_floats([float(e["C1_FoldingFunnel"]["steps"]) for e in c1_eps]), 3
                ),
                "C1_2SAT_LinearInterface_solved": r_c1_2sat,
                "C1_Random3SAT_PhaseTransition_solved": r_c1_3sat,
                "C1_Random3SAT_frozen_rate": round(1.0 - r_c1_3sat, 6),
                "C1_Random3SAT_solve_rate_wilson_95": fmt_ci(sum(c1_3sat_ok), n),
                "p_mcnemar_funnel_vs_3sat": mc_c1_fun_vs_3sat["p_exact"],
                "p_mcnemar_2sat_vs_3sat": mc_c1_2sat_vs_3sat["p_exact"],
            },
        },
        {
            "id": "H-C1-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (
                r_c1_xor_loc <= 0.15
                and r_c1_xor_wb == 1.0
                and mc_c1_wb_vs_loc["p_exact"] < 1e-10
            ),
            "metrics": {
                "C1_WALL_3XOR_local_solved": r_c1_xor_loc,
                "C1_WALL_3XOR_local_trapped": round(1.0 - r_c1_xor_loc, 6),
                "C1_WALL_3XOR_whitebox_solved": r_c1_xor_wb,
                "C1_WALL_3XOR_exact_xstar_rate": rate_bools(
                    [e["C1_WALL_WhiteBoxShortcut"]["whitebox_recovered_exact_xstar"] for e in c1_eps]
                ),
                "C1_WALL_3XOR_mean_row_ops": round(
                    mean_floats([float(e["C1_WALL_WhiteBoxShortcut"]["whitebox_row_ops"]) for e in c1_eps]), 2
                ),
                "p_mcnemar_whitebox_vs_local": mc_c1_wb_vs_loc["p_exact"],
            },
        },
        {
            "id": "H-C2-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                c2_bij_all_ok
                and c2_delta_h_zero
                and r_c2_scr <= 0.05
                and mean_mi_8 <= 0.10
                and r_c2_mod == 1.0
                and all(st == c2_cfg.full_rounds for st in c2_mod_steps)
                and mc_c2_mod_vs_scr["p_exact"] < 1e-10
            ),
            "metrics": {
                "exhaustive_bijection_verified_seeds": len(c2_exhaustive_seeds),
                "exact_delta_h_bits": 0.0,
                "C2_ZeroEntropyScrambled_inv_rate": r_c2_scr,
                "C2_ZeroEntropyScrambled_mean_max_bit_mi": round(mean_mi_8, 6),
                "C2_ModularPassThrough_inv_rate": r_c2_mod,
                "C2_ModularPassThrough_local_steps": c2_cfg.full_rounds,
                "p_mcnemar_modular_vs_scrambled": mc_c2_mod_vs_scr["p_exact"],
            },
        },
        {
            "id": "H-C2-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (
                r_c2_wall >= 0.90
                and mean_mi_1 >= 0.90
                and mc_c2_wall_vs_scr["p_exact"] < 1e-10
            ),
            "metrics": {
                "C2_WALL_ShallowRounds_break_rate": r_c2_wall,
                "C2_WALL_ShallowRounds_mean_queries": round(
                    mean_floats([float(e["C2_WALL_ShallowRounds"]["queries_used"]) for e in c2_eps]), 3
                ),
                "C2_WALL_ShallowRounds_mean_max_bit_mi": round(mean_mi_1, 6),
                "p_mcnemar_shallow_vs_scrambled": mc_c2_wall_vs_scr["p_exact"],
            },
        },
        {
            "id": "H-C3-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                m_c3_bb["sensitivity"] <= 0.05
                and m_c3_bb["youden_j"] <= 0.05
                and m_c3_ct["sensitivity"] >= 0.95
                and m_c3_ct["specificity"] >= 0.95
                and m_c3_ct["youden_j"] >= 0.90
                and mc_c3_ct_vs_bb["p_exact"] < 1e-8
                and all(e["C3_ConstructionTimeInterfaceAudit"]["verified_witness"] for e in c3_pos_eps)
            ),
            "metrics": {
                "exhaustive_bijection_verified_seeds": len(c3_exhaustive_seeds),
                "C3_BlackBox_sensitivity": m_c3_bb["sensitivity"],
                "C3_BlackBox_specificity": m_c3_bb["specificity"],
                "C3_BlackBox_youden_j": m_c3_bb["youden_j"],
                "C3_ConstructionTime_sensitivity": m_c3_ct["sensitivity"],
                "C3_ConstructionTime_specificity": m_c3_ct["specificity"],
                "C3_ConstructionTime_youden_j": m_c3_ct["youden_j"],
                "p_mcnemar_ct_vs_bb": mc_c3_ct_vs_bb["p_exact"],
                "p_fisher_unpaired_reference_only": fisher_c3_ct_vs_bb,
            },
        },
        {
            "id": "H-C3-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (
                wall_surface_pass_rate == 1.0
                and m_c3_wall["miss_rate"] >= 0.90
                and mc_c3_ct_vs_wall["p_exact"] < 1e-8
            ),
            "metrics": {
                "C3_WALL_surface_and_layer_pass_rate": wall_surface_pass_rate,
                "C3_WALL_SeamLeak_miss_rate": m_c3_wall["miss_rate"],
                "C3_WALL_SeamLeak_sensitivity": m_c3_wall["sensitivity"],
                "C3_WALL_SeamLeak_youden_j": m_c3_wall["youden_j"],
                "p_mcnemar_ct_vs_wall": mc_c3_ct_vs_wall["p_exact"],
            },
        },
        {
            "id": "H-C4-1",
            "kind": "FIREWALL_LOCK",
            "passed": (
                overall_cert == "NEVER_CERTIFIED_BY_FINITE_LOGS"
                and invariants.get("finite_logs_certify_universal") is False
                and invariants.get("all_blind_spots_name_external_probe") is True
                and invariants.get("all_unrefuted_carry_margin_to_flip") is True
                and buckets.get("ONLINE_REFUTED") == 6
                and buckets.get("UNREFUTED_WITH_SLACK") == 5
                and buckets.get("CONE_UNREFUTABLE_BLIND_SPOT") == 2
            ),
            "metrics": {
                "overall_certification": overall_cert,
                "finite_logs_certify_universal": invariants.get("finite_logs_certify_universal"),
                "ONLINE_REFUTED": buckets.get("ONLINE_REFUTED"),
                "UNREFUTED_WITH_SLACK": buckets.get("UNREFUTED_WITH_SLACK"),
                "CONE_UNREFUTABLE_BLIND_SPOT": buckets.get("CONE_UNREFUTABLE_BLIND_SPOT"),
                "stream_count": len(audit_payload["streams"]),
            },
        },
    ]

    passed_count = sum(1 for c in criteria if c["passed"])
    total_arm_episodes = (4 + 3 + 3) * n  # 10 primary arms across C1(4), C2(3), C3(3)
    summary = {
        "schema_version": 1,
        "lab": "computational-arrow-lab",
        "row": "CB2",
        "version": spec["version"],
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "freeze_spec_sha256": sha256_file(HERE / "FREEZE-SPEC.json"),
        "n_per_arm": n,
        "total_arm_episodes": total_arm_episodes,
        "criteria_passed": passed_count,
        "criteria_total": len(criteria),
        "criteria": criteria,
        "daoli_overall_certification": overall_cert,
        "daoli_bucket_counts": buckets,
    }

    (HERE / "results.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    # Render RESULTS.md
    lines = [
        f"# `computational-arrow-lab` Held-Out Results (`CB2`, `v{spec['version']}`)",
        "",
        f"- **UTC:** `{summary['utc']}`",
        f"- **Frozen spec SHA-256:** `{summary['freeze_spec_sha256']}`",
        f"- **Held-out scale:** `{total_arm_episodes}` arm-episodes (`N = {n}` CRN seeds/arm across `10` arms / `3` dynamical suites + `3` explicit failure walls + `1` Firewall-1 `daoli.py` trajectory lock auditing `11` streams & `2` exact `TV = 0` blind spots)",
        f"- **Pre-registered criteria matched:** **`{passed_count}/{len(criteria)}`**",
        f"- **`tools/daoli.py audit-trajectory` lock:** **`{overall_cert}`** (see [`daoli_audit.json`](daoli_audit.json))",
        "",
        "| ID | Type | Verdict | Key Held-Out Metrics |",
        "|---|---|---|---|",
    ]
    for c in criteria:
        verdict = "PASS" if c["passed"] else "UNEXPECTED"
        if c["kind"] == "WALL_CONFIRMED_FAIL" and c["passed"]:
            verdict = "WALL_CONFIRMED_FAIL"
        m_str = ", ".join(f"`{k}={v}`" for k, v in c["metrics"].items())
        lines.append(f"| `{c['id']}` | `{c['kind']}` | **{verdict}** | {m_str} |")
    lines.extend([
        "",
        "> **Rule 2 Scope Discipline:** Synthetic Stratum-2 finite-scale mechanism stress lab testing structural separations and explicit failure walls on pre-registered CRN seeds (with non-pre-registered scaling & attribution controls in [`POSTHOC-DIAGNOSTICS.md`](POSTHOC-DIAGNOSTICS.md)). It does not prove asymptotic complexity separations (`P != NP`), and finite passing logs never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`).",
        "",
    ])
    (HERE / "RESULTS.md").write_text("\n".join(lines), encoding="utf-8")

    print(json.dumps({
        "criteria_passed": passed_count,
        "criteria_total": len(criteria),
        "total_arm_episodes": total_arm_episodes,
        "daoli_overall_certification": overall_cert,
        "daoli_bucket_counts": buckets,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
