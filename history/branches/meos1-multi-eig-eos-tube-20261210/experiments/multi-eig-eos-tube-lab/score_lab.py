#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe freeze verifier, hypothesis scorer, and daoli ledger builder
for `experiments/multi-eig-eos-tube-lab`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any

sys.dont_write_bytecode = True
HERE: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HERE.parents[1]
RESULTS_DIR: Path = HERE / "results"
FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"
HELDOUT_PATH: Path = RESULTS_DIR / "heldout_results.json"
DAOLI_CLI: Path = REPO_ROOT / "tools" / "daoli.py"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "models.py",
    "run_lab.py",
    "score_lab.py",
)

ALPHA_BONF: float = 0.05 / 7.0


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def exact_one_sided_sign_test_p(wins: int, n_non_ties: int) -> float:
    if n_non_ties <= 0 or wins <= 0:
        return 1.0
    if wins > n_non_ties:
        return 0.0
    total = sum(math.comb(n_non_ties, k) for k in range(wins, n_non_ties + 1))
    return total / float(1 << n_non_ties)


def paired_sign_contrast(pairs: list[tuple[float, float]], higher_better: bool = True, tol: float = 1e-12) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    for a, b in pairs:
        if abs(a - b) <= tol:
            ties += 1
        elif (a > b) if higher_better else (a < b):
            wins += 1
        else:
            losses += 1
    p_val = exact_one_sided_sign_test_p(wins, wins + losses)
    return {"wins": wins, "losses": losses, "ties": ties, "p_sign": round(p_val, 12)}


def mean_val(xs: list[float]) -> float:
    return (sum(xs) / float(len(xs))) if xs else 0.0


def verify_freeze_spec(freeze_path: Path = FREEZE_PATH, base_dir: Path = HERE) -> dict[str, Any]:
    _require(freeze_path.is_file(), f"Missing freeze spec: {freeze_path}")
    raw = freeze_path.read_bytes()
    spec = json.loads(raw.decode("utf-8"))
    _require(spec.get("protocol_id") == "MEOS1-MULTI-EIG-EOS-TUBE-v1", "Unexpected protocol_id")
    hashes = spec.get("sha256", {})
    _require(set(hashes.keys()) == set(FROZEN_FILES), "FROZEN_FILES mismatch in FREEZE-SPEC.json")
    for rel in FROZEN_FILES:
        actual = sha256_file(base_dir / rel)
        _require(actual == hashes[rel], f"Hash mismatch for frozen file {rel}: {actual} != {hashes[rel]}")
    return {
        "verified": True,
        "freeze_spec_sha256": hashlib.sha256(raw).hexdigest(),
        "files": hashes,
    }


def build_freeze_spec(freeze_path: Path = FREEZE_PATH, base_dir: Path = HERE) -> dict[str, Any]:
    hashes = {rel: sha256_file(base_dir / rel) for rel in FROZEN_FILES}
    spec = {
        "protocol_id": "MEOS1-MULTI-EIG-EOS-TUBE-v1",
        "heldout_seeds": list(range(50001, 50013)),
        "alpha_bonf": ALPHA_BONF,
        "sha256": hashes,
    }
    raw = (json.dumps(spec, indent=2) + "\n").encode("utf-8")
    freeze_path.write_bytes(raw)
    return {
        "freeze_spec_sha256": hashlib.sha256(raw).hexdigest(),
        "spec": spec,
    }


def score_trials(trials: list[dict[str, Any]]) -> dict[str, Any]:
    _require(len(trials) == 12, f"Expected 12 heldout trials, got {len(trials)}")
    ta = [tr["track_a"] for tr in trials]

    # A1: LCP + cone projection + suppressed extinction
    a1_pass_flags = [
        (r["a1_lcp_res"] <= 1e-9 and r["a1_dual_neg"] <= 1e-9 and r["a1_proj_viol"] <= 1e-9 and r["a1_suppressed_max_ratio"] < 1e-6)
        for r in ta
    ]
    a1_passed = sum(a1_pass_flags) == len(ta)

    # A2: Q = 0 energy growth
    a2_pass_flags = [(r["a2_max_id_err"] <= 1e-11 and r["a2_min_dv"] > 0.0) for r in ta]
    a2_passed = sum(a2_pass_flags) == len(ta)

    # A3: Q > 0 contraction + ISS invariance
    a3_pass_flags = [
        (bool(r["a3_mono_contract_ok"]) and r["a3_contraction_ratio"] < 1e-6 and bool(r["a3_iss_u_ok"]) and r["a3_iss_max_W"] <= r["a3_R"])
        for r in ta
    ]
    a3_passed = sum(a3_pass_flags) == len(ta)

    # A4: Cross-mode indefinite wall
    a4_pass_flags = [
        (r["a4_slice1d_ratio"] < 1e-4 and bool(r["a4_mono_grow_in_tube"]) and 0 < r["a4_esc_step"] <= 2000)
        for r in ta
    ]
    a4_passed = sum(a4_pass_flags) == len(ta)

    # Track B PyTorch MLPs
    tb = [tr["track_b"] for tr in trials]
    _require(all(b is not None for b in tb), "Missing Track B PyTorch measurements")
    tanh_list = [b["variants"]["tanh"] for b in tb]  # type: ignore[index]
    gelu_list = [b["variants"]["gelu"] for b in tb]  # type: ignore[index]

    lam2_tanh = [v["top_evals"][1] for v in tanh_list]
    eos_k2_count = sum(1 for val in lam2_tanh if val >= 1.44)
    cone_contrast = paired_sign_contrast(
        [(v["cone_viol_lcp"], v["cone_viol_1cf"]) for v in tanh_list],
        higher_better=False,
    )
    b1_passed = (mean_val(lam2_tanh) >= 1.44 and eos_k2_count >= 9 and cone_contrast["p_sign"] < ALPHA_BONF)

    q2_tanh = [v["q2_min_eig"] for v in tanh_list]
    q2_gelu = [v["q2_min_eig"] for v in gelu_list]
    q2_contrast = paired_sign_contrast(list(zip(q2_tanh, q2_gelu)), higher_better=True)
    b2_passed = (mean_val(q2_tanh) > 0.0 and q2_contrast["p_sign"] < ALPHA_BONF)

    drift_vs_d = paired_sign_contrast(
        [(v["drift_err_lcp"], v["drift_err_d"]) for v in tanh_list],
        higher_better=False,
    )
    drift_vs_1cf = paired_sign_contrast(
        [(v["drift_err_lcp"], v["drift_err_1cf"]) for v in tanh_list],
        higher_better=False,
    )
    b3_passed = (drift_vs_d["p_sign"] < ALPHA_BONF and drift_vs_1cf["p_sign"] < ALPHA_BONF)

    hypotheses = {
        "A1": {
            "verdict": "VERIFIED" if a1_passed else "DEFEATED",
            "pass_count": sum(a1_pass_flags),
            "n": len(ta),
            "mean_lcp_res": round(mean_val([r["a1_lcp_res"] for r in ta]), 12),
            "mean_proj_viol": round(mean_val([r["a1_proj_viol"] for r in ta]), 12),
            "mean_suppressed_ratio": round(mean_val([r["a1_suppressed_max_ratio"] for r in ta]), 12),
        },
        "A2": {
            "verdict": "VERIFIED" if a2_passed else "DEFEATED",
            "pass_count": sum(a2_pass_flags),
            "n": len(ta),
            "max_id_err": round(max(r["a2_max_id_err"] for r in ta), 14),
            "min_dv": round(min(r["a2_min_dv"] for r in ta), 12),
        },
        "A3": {
            "verdict": "VERIFIED" if a3_passed else "DEFEATED",
            "pass_count": sum(a3_pass_flags),
            "n": len(ta),
            "mean_contraction_ratio": round(mean_val([r["a3_contraction_ratio"] for r in ta]), 12),
            "max_iss_W": round(max(r["a3_iss_max_W"] for r in ta), 8),
        },
        "A4": {
            "verdict": "VERIFIED" if a4_passed else "DEFEATED",
            "pass_count": sum(a4_pass_flags),
            "n": len(ta),
            "mean_slice1d_ratio": round(mean_val([r["a4_slice1d_ratio"] for r in ta]), 12),
            "mean_esc_step": round(mean_val([float(r["a4_esc_step"]) for r in ta]), 2),
        },
        "B1": {
            "verdict": "VERIFIED" if b1_passed else "DEFEATED",
            "eos_k2_count": eos_k2_count,
            "n": len(tanh_list),
            "mean_lam1_tanh": round(mean_val([v["top_evals"][0] for v in tanh_list]), 5),
            "mean_lam2_tanh": round(mean_val(lam2_tanh), 5),
            "mean_lam3_tanh": round(mean_val([v["top_evals"][2] for v in tanh_list]), 5),
            "mean_cone_viol_lcp": round(mean_val([v["cone_viol_lcp"] for v in tanh_list]), 8),
            "mean_cone_viol_1cf": round(mean_val([v["cone_viol_1cf"] for v in tanh_list]), 8),
            "cone_contrast": cone_contrast,
        },
        "B2": {
            "verdict": "VERIFIED" if b2_passed else "DEFEATED",
            "mean_q2_min_tanh": round(mean_val(q2_tanh), 5),
            "mean_q2_min_gelu": round(mean_val(q2_gelu), 5),
            "mean_q3_min_tanh": round(mean_val([v["q3_min_eig"] for v in tanh_list]), 5),
            "mean_q3_min_gelu": round(mean_val([v["q3_min_eig"] for v in gelu_list]), 5),
            "contrast": q2_contrast,
        },
        "B3": {
            "verdict": "VERIFIED" if b3_passed else "DEFEATED",
            "mean_drift_err_lcp": round(mean_val([v["drift_err_lcp"] for v in tanh_list]), 6),
            "mean_drift_err_1cf": round(mean_val([v["drift_err_1cf"] for v in tanh_list]), 6),
            "mean_drift_err_d": round(mean_val([v["drift_err_d"] for v in tanh_list]), 6),
            "contrast_vs_d": drift_vs_d,
            "contrast_vs_1cf": drift_vs_1cf,
        },
    }
    n_verified = sum(1 for h in hypotheses.values() if h["verdict"] == "VERIFIED")
    n_defeated = len(hypotheses) - n_verified
    return {
        "alpha_bonf": ALPHA_BONF,
        "summary": f"{n_verified} / {len(hypotheses)} VERIFIED, {n_defeated} / {len(hypotheses)} DEFEATED",
        "n_verified": n_verified,
        "n_defeated": n_defeated,
        "hypotheses": hypotheses,
    }


def build_daoli_trajectory_spec(trials: list[dict[str, Any]], freeze_sha: str) -> dict[str, Any]:
    ta = [tr["track_a"] for tr in trials]
    tb = [tr["track_b"] for tr in trials]
    tanh_list = [b["variants"]["tanh"] for b in tb]  # type: ignore[index]
    gelu_list = [b["variants"]["gelu"] for b in tb]  # type: ignore[index]
    n = len(trials)

    streams = [
        {
            "premise_id": "P_TA1_LCP_SUPPRESSED_EXTINCTION",
            "statement": "Multi-mode LCP cone projection drives strictly suppressed modes (slack > 0) below 1e-6 ratio",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if r["a1_suppressed_max_ratio"] >= 1e-6 else 0 for r in ta],
            "headrooms": [round(max(0.0, 1e-6 - r["a1_suppressed_max_ratio"]), 8) for r in ta],
            "collapsed_flags": [r["a1_suppressed_max_ratio"] >= 1e-6 for r in ta],
            "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_suppressed_mode_extinction",
            "notes": f"Track A1 LCP suppressed-mode extinction stream (n={n}).",
        },
        {
            "premise_id": "P_TA2_PURE_CUBIC_Q0_STABILITY",
            "statement": "Pure cubic Q=0 multi-mode discrete GD contracts Hamiltonian V_{t+1} <= V_t",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if r["a2_min_dv"] > 0.0 else 0 for r in ta],
            "headrooms": [0.0 for _ in ta],
            "collapsed_flags": [r["a2_min_dv"] > 0.0 for r in ta],
            "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_pure_cubic_energy_identity",
            "notes": f"Track A2 Q=0 anti-symplectic energy growth refutation stream (n={n}).",
        },
        {
            "premise_id": "P_TA3_ISS_HYPOCOERCIVE_TUBE",
            "statement": "Positive softening Q > 0 ISS tube keeps W_gamma <= R and u in [uMin, uMax] under bounded remainders",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [0 if (r["a3_iss_u_ok"] and r["a3_iss_max_W"] <= r["a3_R"]) else 1 for r in ta],
            "headrooms": [round(max(0.0, r["a3_R"] - r["a3_iss_max_W"]), 6) for r in ta],
            "collapsed_flags": [not (r["a3_iss_u_ok"] and r["a3_iss_max_W"] <= r["a3_R"]) for r in ta],
            "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_iss_stability_tube_viability",
            "notes": f"Track A3 hypocoercive ISS stability tube invariance stream (n={n}).",
        },
        {
            "premise_id": "P_TA4_CROSS_MODE_ESCAPE_DESPITE_1D_SLICES",
            "statement": "Off-diagonal cross-coupling 0 < q < c preserves Viability.Kernel despite positive 1D slices q > 0",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if (0 < r["a4_esc_step"] <= 2000) else 0 for r in ta],
            "headrooms": [0.0 for _ in ta],
            "collapsed_flags": [0 < r["a4_esc_step"] <= 2000 for r in ta],
            "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_cross_mode_hardening_escape_wall",
            "notes": f"Track A4 cross-mode finite-time escape refutation stream (n={n}).",
        },
        {
            "premise_id": "P_TB_TANH_SOFTENING_Q2_POSITIVE",
            "statement": "PyTorch tanh 3-output MLPs maintain positive active-subspace softening lam_min(Q_{:2,:2}) > 0 at k>=2 EoS",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if v["q2_min_eig"] <= 0.0 else 0 for v in tanh_list],
            "headrooms": [round(max(0.0, v["q2_min_eig"]), 6) for v in tanh_list],
            "collapsed_flags": [v["q2_min_eig"] <= 0.0 for v in tanh_list],
            "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_discrete_hypocoercive_contraction",
            "notes": f"Track B tanh active Q_2 positive softening stream (n={n}).",
        },
        {
            "premise_id": "P_TB_GELU_SOFTENING_INDEFINITE",
            "statement": "PyTorch GELU 3-output MLPs preserve positive softening lam_min(Q_{:2,:2}) > 0 under EoS",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if v["q2_min_eig"] <= 0.0 else 0 for v in gelu_list],
            "headrooms": [round(max(0.0, v["q2_min_eig"]), 6) for v in gelu_list],
            "collapsed_flags": [v["q2_min_eig"] <= 0.0 for v in gelu_list],
            "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_cross_mode_hardening_escape_wall",
            "notes": f"Track B GELU Q_2 softening check stream (n={n}).",
        },
    ]

    return {
        "dataset": "multi_eig_eos_tube_lab_v1",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_MEOS1_SHA256_FREEZE",
                "statement": "Held-out seeds 50001..50012 ran post-freeze under CPU Track A exact valleys and Track B PyTorch 2-thread MLPs; dynamical stability laws never entail normative stance (ParamIndep)",
                "evidence_basis": f"FREEZE-SPEC.json verified (freeze_spec_sha256={freeze_sha[:16]}...)",
                "mechanism": "Pre-run SHA-256 verification gate + FinitePrefixFirewall + ParamIndep",
                "scope_condition": "Coupled k-mode valleys (k=2,3,4) and depth-3 PyTorch smooth MLPs on local CPU ($0.00)",
                "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_dynamics_not_entails_normative",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_1D_SLICE_SOFTENING",
                "statement": "Checking 1D single-mode quartic softening e_i^T Q e_i > 0 individually detects multi-mode cross-coupling escape 0 < q < c",
                "evidence_basis": "Track A4 + multiEos_cross_mode_hardening_escape_wall prove both 1D slices satisfy q > 0 while diagonal (1,1)^T Q (1,1) = 2(q-c) < 0 escapes every bounded tube",
                "blind_channel": "marginal_1d_eigenmode_softening_only",
                "hidden_state_or_witness": "coupled_diagonal_manifold_2d_witness",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "full_k_by_k_symmetrized_quartic_matrix_lambda_min_probe",
                "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_cross_mode_hardening_escape_wall",
            },
            {
                "premise_id": "P_BLIND_FINITE_EOS_PREFIX",
                "statement": "Observed T-step EoS sharpness confinement <= 2/eta certifies eternal forward invariance beyond T",
                "evidence_basis": "multiEos_finite_prefix_never_certifies shows twin prefix traces agree identically up to step T and diverge afterward",
                "blind_channel": "finite_prefix_sharpness_log_only",
                "hidden_state_or_witness": "step_T_plus_1_post_prefix_spike_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "structural_Lyapunov_tube_plus_ongoing_online_audit",
                "lean_ref": "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_finite_prefix_never_certifies",
            },
        ],
    }


def emit_daoli_ledger(trials: list[dict[str, Any]], freeze_sha: str) -> dict[str, Any]:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    spec = build_daoli_trajectory_spec(trials, freeze_sha)
    spec_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), "audit-trajectory", "--json", str(spec_path)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(proc.returncode == 0, f"daoli.py audit-trajectory failed: {proc.stderr or proc.stdout}")
    ledger = json.loads(proc.stdout)
    _require(
        ledger.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Ledger missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    ledger_path = RESULTS_DIR / "daoli_trajectory_ledger.json"
    ledger_path.write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")
    return ledger


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score multi-eig-eos-tube-lab outputs.")
    parser.add_argument("--freeze", action="store_true", help="Write FREEZE-SPEC.json.")
    parser.add_argument("--verify-freeze", action="store_true", help="Verify FREEZE-SPEC.json hashes.")
    parser.add_argument("--input", type=Path, default=HELDOUT_PATH)
    parser.add_argument("--emit-ledger", action="store_true")
    args = parser.parse_args(argv)

    out: dict[str, Any] = {}
    if args.freeze:
        out["frozen"] = build_freeze_spec(FREEZE_PATH, HERE)
    if args.verify_freeze:
        out["freeze"] = verify_freeze_spec(FREEZE_PATH, HERE)
    if args.input.is_file():
        payload = json.loads(args.input.read_text(encoding="utf-8"))
        out["scored"] = score_trials(payload["trials"])
        if args.emit_ledger:
            freeze_sha = str(payload.get("freeze_spec_sha256", "calibration"))
            ledger = emit_daoli_ledger(payload["trials"], freeze_sha)
            out["daoli_bucket_counts"] = ledger.get("bucket_counts")
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
