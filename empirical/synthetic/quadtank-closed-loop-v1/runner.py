"""Runner for the Johansson (2000) Quadruple-Tank Gate 1-2 empirical harness.

Usage:
  python3 -B runner.py --mode dev
  python3 -B runner.py --mode heldout  # fail-closed on FREEZE-SPEC.json SHA-256
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent.parent.parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import arms as ar
import physics as ph
import stats as st


def verify_freeze_fail_closed(spec_path: Path | None = None, repo_root: Path | None = None) -> dict[str, Any]:
    """Fail-closed FREEZE-SPEC.json verification using `mirror.freeze_locks`."""
    from mirror.freeze_locks import audit_freeze_specs_no_live_code, verify_freeze_spec

    sp = spec_path if spec_path is not None else (THIS_DIR / "FREEZE-SPEC.json")
    root = repo_root if repo_root is not None else REPO_ROOT
    if not sp.is_file():
        return {
            "ok": False,
            "error": f"missing_freeze_spec:{sp}",
            "spec_path": str(sp),
            "live_code_violations": [],
        }
    report = verify_freeze_spec(sp, repo_root=root)
    violations = audit_freeze_specs_no_live_code(repo_root=root)
    # Scope check to this experiment spec too
    own_rel = str(sp.resolve().relative_to(root.resolve())) if sp.resolve().is_relative_to(root.resolve()) else str(sp)
    own_violations = [v for v in violations if v.get("spec_path") == own_rel]
    ok = bool(report.ok and not own_violations and not violations)
    return {
        "ok": ok,
        "spec_path": own_rel,
        "spec_sha256": report.spec_sha256,
        "total_verified": report.total_verified,
        "mismatched": [e.to_dict() for e in report.mismatched],
        "missing_required": [e.to_dict() for e in report.missing_required],
        "malformed": [e.to_dict() for e in report.malformed],
        "unsupported_layout": list(report.unsupported_layout),
        "live_code_violations": own_violations,
        "repo_live_code_violations_count": len(violations),
    }


def _first_divergent_step(
    actions_a: list[list[float]],
    actions_b: list[list[float]],
    tol: float = 1e-12,
) -> int | None:
    """Return first step `t` where `||u_a(t) - u_b(t)||_inf > tol`, else None."""
    n = min(len(actions_a), len(actions_b))
    for t in range(n):
        if abs(actions_a[t][0] - actions_b[t][0]) > tol or abs(actions_a[t][1] - actions_b[t][1]) > tol:
            return t
    return None


def _summarize_arm(records: list[dict[str, Any]]) -> dict[str, Any]:
    by_stratum: dict[str, dict[str, Any]] = {}
    for s in ph.STRATA:
        sub = [r for r in records if r["stratum"] == s]
        by_stratum[s] = {
            "n": len(sub),
            "survived": sum(1 for r in sub if r["survived"]),
            "survival_rate": float(np.mean([1.0 if r["survived"] else 0.0 for r in sub])) if sub else 0.0,
            "m_viab_mean": float(np.mean([r["m_viab"] for r in sub])) if sub else 0.0,
            "trip_step_mean": float(np.mean([r["trip_step"] for r in sub])) if sub else 0.0,
            "mse_h_mean": float(np.mean([r["mse_h"] for r in sub])) if sub else 0.0,
            "action_energy_mean": float(np.mean([r["action_energy"] for r in sub])) if sub else 0.0,
        }
    nonstat = [r for r in records if r["stratum"] in ph.NONSTATIONARY_STRATA]
    stat = [r for r in records if r["stratum"] == "stationary"]
    return {
        "n_total": len(records),
        "n_nonstationary": len(nonstat),
        "nonstat_survival_rate": float(np.mean([1.0 if r["survived"] else 0.0 for r in nonstat])) if nonstat else 0.0,
        "nonstat_m_viab_mean": float(np.mean([r["m_viab"] for r in nonstat])) if nonstat else 0.0,
        "nonstat_mse_h_mean": float(np.mean([r["mse_h"] for r in nonstat])) if nonstat else 0.0,
        "nonstat_action_energy_mean": float(np.mean([r["action_energy"] for r in nonstat])) if nonstat else 0.0,
        "stat_survival_rate": float(np.mean([1.0 if r["survived"] else 0.0 for r in stat])) if stat else 0.0,
        "stat_m_viab_mean": float(np.mean([r["m_viab"] for r in stat])) if stat else 0.0,
        "by_stratum": by_stratum,
    }


def run_benchmark(
    mode: str,
    *,
    arm_params: dict[str, dict[str, Any]] | None = None,
    verify_freeze: bool = True,
    freeze_spec_path: Path | None = None,
) -> dict[str, Any]:
    """Execute all 12 arms across `mode` (`dev` or `heldout`) with exact parity."""
    freeze_report: dict[str, Any] | None = None
    if mode == "heldout" and verify_freeze:
        freeze_report = verify_freeze_fail_closed(spec_path=freeze_spec_path)
        if not freeze_report["ok"]:
            raise RuntimeError(
                f"FAIL-CLOSED: FREEZE-SPEC.json verification failed: {json.dumps(freeze_report)}"
            )

    specs = ph.generate_episode_specs(mode)
    partner_map = ph.build_partner_map(specs)
    p = ph.QuadTankParams()
    t0 = time.perf_counter()

    # Pass 1: run M_Loop with full trace recording so yoked partners & t* are ready
    results_by_arm: dict[str, list[dict[str, Any]]] = {arm: [] for arm in ar.ALL_ARMS}
    mloop_by_id: dict[str, dict[str, Any]] = {}
    for sp in specs:
        ctrl = ar.make_controller("M_Loop", arm_params=arm_params)
        rec = ph.run_episode(ctrl, sp, p, record_trace=True)
        mloop_by_id[sp.episode_id] = rec
        # Strip heavy per-step trace when storing summary record
        results_by_arm["M_Loop"].append({k: v for k, v in rec.items() if k not in ("trace", "actions")})

    # Pass 2: run R1-R6 and causal controls
    c2_divergence_logs: list[dict[str, Any]] = []
    for sp in specs:
        partner_sp = partner_map[sp.episode_id]
        partner_trace = mloop_by_id[partner_sp.episode_id]["trace"]
        own_t_star = mloop_by_id[sp.episode_id]["first_meta_step"]

        for arm_name in ar.STRONG_RIVALS:
            ctrl = ar.make_controller(arm_name, arm_params=arm_params)
            rec = ph.run_episode(ctrl, sp, p, record_trace=False)
            results_by_arm[arm_name].append(rec)

        for arm_name in ("C1a_MetaYoked", "C1b_StructYoked", "C2c_SelfMonitorOff"):
            ctrl = ar.make_controller(arm_name, yoked_trace=partner_trace, arm_params=arm_params)
            rec = ph.run_episode(ctrl, sp, p, record_trace=False)
            results_by_arm[arm_name].append(rec)

        # C2a_MetaWriteBlock vs C2b_MetaRestore with identical pre-t* state
        c2a = ar.make_controller("C2a_MetaWriteBlock", write_block_at=own_t_star, arm_params=arm_params)
        c2b = ar.make_controller("C2b_MetaRestore", write_block_at=own_t_star, arm_params=arm_params)
        rec_a = ph.run_episode(c2a, sp, p, record_trace=True)
        rec_b = ph.run_episode(c2b, sp, p, record_trace=True)
        t_div = _first_divergent_step(rec_a["actions"], rec_b["actions"])
        c2_divergence_logs.append(
            {
                "episode_id": sp.episode_id,
                "stratum": sp.stratum,
                "t_star": own_t_star,
                "first_divergent_step": t_div,
                "post_t_star": (t_div > own_t_star) if (t_div is not None and own_t_star is not None) else None,
                "c2a_survived": rec_a["survived"],
                "c2b_survived": rec_b["survived"],
            }
        )
        results_by_arm["C2a_MetaWriteBlock"].append({k: v for k, v in rec_a.items() if k not in ("trace", "actions")})
        results_by_arm["C2b_MetaRestore"].append({k: v for k, v in rec_b.items() if k not in ("trace", "actions")})

    elapsed_s = time.perf_counter() - t0

    # Summaries per arm
    summaries = {arm: _summarize_arm(results_by_arm[arm]) for arm in ar.ALL_ARMS}

    # Co-primary pairwise statistics on non-stationary episodes (M_Loop vs each rival/control)
    nonstat_ids = [sp.episode_id for sp in specs if sp.stratum in ph.NONSTATIONARY_STRATA]
    nonstat_clusters = [sp.stratum for sp in specs if sp.stratum in ph.NONSTATIONARY_STRATA]
    m_map = {r["episode_id"]: r for r in results_by_arm["M_Loop"]}
    m_surv = [bool(m_map[eid]["survived"]) for eid in nonstat_ids]
    m_mviab = [float(m_map[eid]["m_viab"]) for eid in nonstat_ids]

    pairwise: dict[str, dict[str, Any]] = {}
    for arm_name in ar.ALL_ARMS:
        if arm_name == "M_Loop":
            continue
        o_map = {r["episode_id"]: r for r in results_by_arm[arm_name]}
        o_surv = [bool(o_map[eid]["survived"]) for eid in nonstat_ids]
        o_mviab = [float(o_map[eid]["m_viab"]) for eid in nonstat_ids]
        diffs = [mv - ov for mv, ov in zip(m_mviab, o_mviab)]
        pairwise[arm_name] = {
            "mcnemar_v_surv": st.mcnemar_exact_greater(m_surv, o_surv),
            "wilcoxon_m_viab": st.paired_wilcoxon_greater(m_mviab, o_mviab),
            "cluster_bootstrap_m_viab": st.cluster_block_bootstrap(diffs, nonstat_clusters, n_boot=2000, seed=2026),
        }

    # C2b (restore) vs C2a (write-block) DE-17 2x2 table
    c2a_map = {r["episode_id"]: r for r in results_by_arm["C2a_MetaWriteBlock"]}
    c2b_map = {r["episode_id"]: r for r in results_by_arm["C2b_MetaRestore"]}
    c2_restore_vs_block = st.mcnemar_exact_greater(
        [bool(c2b_map[eid]["survived"]) for eid in nonstat_ids],
        [bool(c2a_map[eid]["survived"]) for eid in nonstat_ids],
    )

    # Stationary G5 non-degradation & OOD/reversal sanity
    stat_m = summaries["M_Loop"]["stat_survival_rate"]
    stat_best_rival = max(summaries[r]["stat_survival_rate"] for r in ar.STRONG_RIVALS)
    stationary_g5_ok = bool(stat_m >= min(0.95, stat_best_rival - 0.05))
    ood_ok = bool(
        summaries["M_Loop"]["by_stratum"]["pc1_reversal"]["survival_rate"] >= 0.40
        and summaries["M_Loop"]["by_stratum"]["de19_reencode"]["survival_rate"] >= 0.40
    )
    verdict = st.classify_verdict(
        pairwise,
        stationary_g5_ok=stationary_g5_ok,
        ood_ok=ood_ok,
        freeze_ok=(True if freeze_report is None else bool(freeze_report["ok"])),
        strong_rivals=ar.STRONG_RIVALS,
        causal_controls=ar.CAUSAL_CONTROLS,
    )

    return {
        "schema": "quadtank-closed-loop-results/v1",
        "de31_tag": ph.DE31_TAG,
        "mode": mode,
        "n_episodes": len(specs),
        "n_nonstationary": len(nonstat_ids),
        "elapsed_s": round(elapsed_s, 3),
        "freeze_verification": freeze_report,
        "summaries": summaries,
        "pairwise_vs_m_loop": pairwise,
        "c2_restore_vs_block": c2_restore_vs_block,
        "c2_divergence_logs": c2_divergence_logs,
        "stationary_g5_ok": stationary_g5_ok,
        "ood_ok": ood_ok,
        "verdict": verdict,
        "arm_params": arm_params or {},
        "episodes": results_by_arm,
    }


def format_summary_table(report: dict[str, Any]) -> str:
    lines = [
        f"=== Quadruple-Tank ({report['de31_tag']}) | mode={report['mode']} | N={report['n_episodes']} | {report['elapsed_s']:.2f}s ===",
        f"{'Arm':<24} {'NonStat%':>8} {'Drift%':>7} {'PC1%':>6} {'DE19%':>6} {'Stat%':>6} {'M_viab':>7} {'MSE_h':>7} {'p_McN':>8} {'p_Wilc':>8}",
        "-" * 102,
    ]
    pw = report["pairwise_vs_m_loop"]
    for arm in ar.ALL_ARMS:
        s = report["summaries"][arm]
        bs = s["by_stratum"]
        p_mcn = "-" if arm == "M_Loop" else f"{pw[arm]['mcnemar_v_surv']['p_value']:.4f}"
        p_w = "-" if arm == "M_Loop" else f"{pw[arm]['wilcoxon_m_viab']['p_value']:.4f}"
        lines.append(
            f"{arm:<24} "
            f"{100.0 * s['nonstat_survival_rate']:>7.1f}% "
            f"{100.0 * bs['drift']['survival_rate']:>6.1f}% "
            f"{100.0 * bs['pc1_reversal']['survival_rate']:>5.1f}% "
            f"{100.0 * bs['de19_reencode']['survival_rate']:>5.1f}% "
            f"{100.0 * s['stat_survival_rate']:>5.1f}% "
            f"{s['nonstat_m_viab_mean']:>7.4f} "
            f"{s['nonstat_mse_h_mean']:>7.3f} "
            f"{p_mcn:>8} "
            f"{p_w:>8}"
        )
    lines.append("-" * 102)
    c2t = report["c2_restore_vs_block"]["de17_2x2"]
    n_div = sum(1 for x in report["c2_divergence_logs"] if x["first_divergent_step"] is not None)
    cb0 = next(iter(pw.values()))["cluster_bootstrap_m_viab"]
    lines.append(
        f"Cluster: N_clusters={cb0['n_clusters']} N_eff={cb0['n_eff']:.2f} ICC={cb0['icc']:.3f} | "
        f"C2b vs C2a DE-17={c2t} divergent_eps={n_div}/{len(report['c2_divergence_logs'])}"
    )
    lines.append(f"Verdict: {report['verdict']['verdict']} | Reasons: {report['verdict']['reasons']}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Quadruple-Tank closed-loop empirical harness")
    parser.add_argument("--mode", choices=("dev", "heldout"), required=True)
    parser.add_argument("--output", type=Path, default=None)
    parser.add_argument("--params-json", type=Path, default=None)
    args = parser.parse_args(argv)

    arm_params = None
    if args.params_json is not None and args.params_json.is_file():
        arm_params = json.loads(args.params_json.read_text(encoding="utf-8"))

    report = run_benchmark(args.mode, arm_params=arm_params, verify_freeze=(args.mode == "heldout"))
    print(format_summary_table(report))

    out_path = args.output
    if out_path is None:
        out_path = THIS_DIR / f"{args.mode}_results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Saved results to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
