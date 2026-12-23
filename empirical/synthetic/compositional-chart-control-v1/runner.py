"""CLI runner for compositional-chart-control-v1 (dev and fail-closed heldout)."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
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


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze_spec_fail_closed() -> dict[str, Any]:
    """Fail-closed SHA-256 check via authoritative mirror.freeze_locks."""
    from mirror.freeze_locks import verify_freeze_spec

    spec_path = THIS_DIR / "FREEZE-SPEC.json"
    if not spec_path.is_file():
        raise RuntimeError(f"Missing FREEZE-SPEC.json at {spec_path}")
    report = verify_freeze_spec(spec_path, repo_root=REPO_ROOT)
    if not report.ok:
        raise RuntimeError(f"FREEZE-SPEC verification failed: {report.counts}")
    return report.to_dict()


def run_benchmark(mode: str, out_json: Path | None = None) -> dict[str, Any]:
    if mode == "heldout":
        verify_freeze_spec_fail_closed()

    params = ph.CSTRParams()
    specs = ph.generate_episode_specs(mode)
    partner_map = ph.build_partner_map(specs)
    sanity = ph.cstr_causal_sanity_check(params)

    # First pass: run M_CompLoop on every episode recording trace for C1a/C1b yoking
    records: dict[str, dict[str, dict[str, Any]]] = {arm: {} for arm in ar.ARM_ORDER}
    partner_traces: dict[str, list[dict[str, Any]]] = {}

    for sp in specs:
        rec = ph.run_episode(ar.make_controller("M_CompLoop"), sp, params, record_trace=True)
        partner_traces[sp.episode_id] = rec.pop("trace")
        rec.pop("actions", None)
        records["M_CompLoop"][sp.episode_id] = rec

    for arm_name in ar.ARM_ORDER:
        if arm_name == "M_CompLoop":
            continue
        for sp in specs:
            if arm_name in ("C1a_MetaYoked", "C1b_StructYoked"):
                partner = partner_map[sp.episode_id]
                yoked = partner_traces[partner.episode_id]
                ctrl = ar.make_controller(arm_name, yoked_trace=yoked)
            else:
                ctrl = ar.make_controller(arm_name)
            rec = ph.run_episode(ctrl, sp, params, record_trace=False)
            records[arm_name][sp.episode_id] = rec

    # Summary tables by stratum & arm
    summary: dict[str, dict[str, dict[str, Any]]] = {}
    for stratum in ph.STRATA:
        ep_ids = [sp.episode_id for sp in specs if sp.stratum == stratum]
        summary[stratum] = {}
        for arm_name in ar.ARM_ORDER:
            rows = [records[arm_name][eid] for eid in ep_ids]
            n = max(1, len(rows))
            p3_rows = [r for r in rows if r["phase3_reached"]]
            summary[stratum][arm_name] = {
                "n": len(rows),
                "v_surv": float(sum(r["v_surv"] for r in rows) / n),
                "m_viab": float(sum(r["m_viab"] for r in rows) / n),
                "mean_trip_step": float(sum(r["trip_step"] for r in rows) / n),
                "phase3_reached_rate": float(len(p3_rows) / n),
                "phase3_surv_cond": (
                    float(sum(1 for r in p3_rows if r["phase3_survived"]) / len(p3_rows))
                    if p3_rows
                    else 0.0
                ),
                "meta_event_mean": float(sum(r["meta_event_count"] for r in rows) / n),
                "atlas_hits_mean": float(sum(r["atlas_hits"] for r in rows) / n),
                "atlas_zero_shot_mean": float(sum(r["atlas_zero_shot_hits"] for r in rows) / n),
                "coalesce_mean": float(sum(r["coalesce_count"] for r in rows) / n),
                "truncation_total": int(sum(r["truncation_count"] for r in rows)),
                "action_energy": float(sum(r["action_energy"] for r in rows) / n),
                "pred_mse": float(sum(r["pred_mse"] for r in rows) / n),
            }

    # Paired comparisons: M_CompLoop vs each rival within every fixed stratum
    comparisons: dict[str, dict[str, dict[str, Any]]] = {}
    for stratum in ph.ACTIVE_NONSTATIONARY_STRATA:
        ep_specs = [sp for sp in specs if sp.stratum == stratum]
        comparisons[stratum] = {}
        for rival in ar.CORE_RIVALS:
            a_surv = [records["M_CompLoop"][sp.episode_id]["survived"] for sp in ep_specs]
            b_surv = [records[rival][sp.episode_id]["survived"] for sp in ep_specs]
            a_viab = [records["M_CompLoop"][sp.episode_id]["m_viab"] for sp in ep_specs]
            b_viab = [records[rival][sp.episode_id]["m_viab"] for sp in ep_specs]
            mcn = st.mcnemar_exact_greater(a_surv, b_surv)
            wilc = st.paired_wilcoxon_greater(a_viab, b_viab)
            diffs_v = [float(a) - float(b) for a, b in zip(a_surv, b_surv)]
            diffs_m = [a - b for a, b in zip(a_viab, b_viab)]
            # Each episode realization is an independent exchangeable plant block!
            blocks = [sp.stratum_idx for sp in ep_specs]
            boot_v = st.exchangeable_block_bootstrap(diffs_v, blocks, seed=20261223)
            boot_m = st.exchangeable_block_bootstrap(diffs_m, blocks, seed=20261224)
            comparisons[stratum][rival] = {
                "mcnemar_v_surv": mcn,
                "wilcoxon_m_viab": wilc,
                "bootstrap_v_surv": boot_v,
                "bootstrap_m_viab": boot_m,
            }

    # Holm correction across the 3 active non-stationary strata per rival
    holm_by_rival: dict[str, dict[str, dict[str, float]]] = {}
    for rival in ar.CORE_RIVALS:
        pv = {s: comparisons[s][rival]["mcnemar_v_surv"]["p_value"] for s in ph.ACTIVE_NONSTATIONARY_STRATA}
        pm = {s: comparisons[s][rival]["wilcoxon_m_viab"]["p_value"] for s in ph.ACTIVE_NONSTATIONARY_STRATA}
        holm_by_rival[rival] = {
            "mcnemar_v_surv_holm": st.holm_adjust(pv),
            "wilcoxon_m_viab_holm": st.holm_adjust(pm),
        }

    # Pooled exchangeable plant-realization bootstrap across all 3 active strata (N_clusters = 3*n)
    pooled_boot: dict[str, dict[str, Any]] = {}
    active_specs = [sp for sp in specs if sp.stratum in ph.ACTIVE_NONSTATIONARY_STRATA]
    for rival in ar.CORE_RIVALS:
        diffs_m = [
            records["M_CompLoop"][sp.episode_id]["m_viab"] - records[rival][sp.episode_id]["m_viab"]
            for sp in active_specs
        ]
        # Distinct block id per (stratum, stratum_idx) plant realization
        s_to_i = {s: i for i, s in enumerate(ph.ACTIVE_NONSTATIONARY_STRATA)}
        b_ids = [s_to_i[sp.stratum] * 1000 + sp.stratum_idx for sp in active_specs]
        pooled_boot[rival] = st.exchangeable_block_bootstrap(diffs_m, b_ids, seed=20261225)

    total_trunc = sum(
        summary[s][arm]["truncation_total"]
        for s in ph.STRATA
        for arm in ("C1a_MetaYoked", "C1b_StructYoked")
    )
    verdict = st.evaluate_verdict(
        stationary_m_surv=summary["stationary"]["M_CompLoop"]["v_surv"],
        total_truncations=total_trunc,
        zsc_comparisons=comparisons["zero_shot_composition"],
        required_rivals=ar.CORE_RIVALS,
    )

    payload: dict[str, Any] = {
        "schema": "compositional-chart-control-v1/results",
        "mode": mode,
        "n_episodes": len(specs),
        "de31_tag": "external-standard-physics-sim",
        "sanity": sanity,
        "summary": summary,
        "comparisons": comparisons,
        "holm_by_rival": holm_by_rival,
        "pooled_bootstrap_m_viab": pooled_boot,
        "total_yoked_truncations": total_trunc,
        "verdict": verdict,
    }
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return payload


def _print_table(payload: dict[str, Any]) -> None:
    print(f"=== compositional-chart-control-v1 ({payload['mode']}, N={payload['n_episodes']}) ===")
    s = payload["sanity"]
    print(
        f"CSTR sanity: eig|Ad|={[round(v,4) for v in s['eig_abs_Ad']]}, "
        f"cond(B)={s['cond_B']:.2f}, sylv_smin(a=1)={s['sylv_smin_alpha_1']:.4f}, "
        f"sylv_smin(a=5)={s['sylv_smin_alpha_5']:.4f}, rho_cl_nom={s['rho_cl_nom']:.4f}"
    )
    for stratum in ph.STRATA:
        print(f"\n--- {stratum} ---")
        hdr = f"{'arm':23s} {'V_surv':>7s} {'M_viab':>7s} {'trip':>6s} {'p3_r':>6s} {'p3_s':>6s} {'meta':>5s} {'ah':>5s} {'zs':>5s} {'coal':>5s} {'tr':>3s}"
        print(hdr)
        for arm in ar.ARM_ORDER:
            r = payload["summary"][stratum][arm]
            print(
                f"{arm:23s} {r['v_surv']:7.3f} {r['m_viab']:7.3f} {r['mean_trip_step']:6.1f} "
                f"{r['phase3_reached_rate']:6.3f} {r['phase3_surv_cond']:6.3f} "
                f"{r['meta_event_mean']:5.2f} {r['atlas_hits_mean']:5.2f} "
                f"{r['atlas_zero_shot_mean']:5.2f} {r['coalesce_mean']:5.2f} {r['truncation_total']:3d}"
            )
    print("\n--- zero_shot_composition paired tests (M_CompLoop vs core rivals) ---")
    for rival in ar.CORE_RIVALS:
        c = payload["comparisons"]["zero_shot_composition"][rival]
        m = c["mcnemar_v_surv"]
        w = c["wilcoxon_m_viab"]
        print(
            f"vs {rival:23s}: dV={m['delta_rate']:+.3f} (2x2={m['de17_2x2']}, pM={m['p_value']:.4g}) | "
            f"dM={w['mean_diff']:+.4f} (pW={w['p_value']:.4g})"
        )
    print(f"\nVerdict: {payload['verdict']}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("dev", "heldout"), required=True)
    parser.add_argument("--out-json", type=Path, default=None)
    args = parser.parse_args()
    out = args.out_json
    if out is None:
        out = THIS_DIR / ("DEV_RESULTS.json" if args.mode == "dev" else "RESULTS.json")
    payload = run_benchmark(args.mode, out_json=out)
    _print_table(payload)


if __name__ == "__main__":
    main()
