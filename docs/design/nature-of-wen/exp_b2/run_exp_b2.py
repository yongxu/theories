"""End-to-end runner for Exp B2 (Lean-native symmetric parity & STOP-2 evaluation).

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from pathlib import Path
import sys

EXP_B2_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_B2_DIR.parent.parent.parent.parent
if str(EXP_B2_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B2_DIR))

from common import FORMAL_DIR, PHI_EXPORT_REL, sha256_file  # noqa: E402
from cost_counter import (  # noqa: E402
    audit_ast_hygiene,
    compute_stop2_metrics,
    format_fraction,
)
from targets import (  # noqa: E402
    ModuleBundleCache,
    build_ledger_tb1,
    build_ledger_tb2,
    build_ledger_tb3,
    build_phi_tb1,
    build_phi_tb2,
    build_phi_tb3,
    run_all_cases,
)


FROZEN_EXP_B_COST_SHA = "5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd"
FROZEN_EXP_B_LEDGER_SHA = "fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3"


def main() -> int:
    core_files = (
        EXP_B2_DIR / "common.py",
        EXP_B2_DIR / "d_ledger.py",
        EXP_B2_DIR / "d_phi.py",
        EXP_B2_DIR / "targets.py",
        EXP_B2_DIR / "cost_counter.py",
        EXP_B2_DIR / "run_exp_b2.py",
    )
    print("=== 1. AST & Style Hygiene Audit ===")
    hygiene_ok = True
    for rep in audit_ast_hygiene(core_files):
        print(
            f"  {rep.path}: asserts={rep.bare_asserts}, floats={rep.float_literals}, "
            f"semis={rep.semicolons}, bad_imports={len(rep.forbidden_imports)}, "
            f"long_lines={list(rep.long_lines)}"
        )
        if (
            rep.bare_asserts != 0
            or rep.float_literals != 0
            or rep.semicolons != 0
            or rep.forbidden_imports
            or rep.long_lines
        ):
            hygiene_ok = False

    print("\n=== 2. Frozen exp_b Integrity Check ===")
    exp_b_dir = EXP_B2_DIR.parent / "exp_b"
    cost_sha = sha256_file(exp_b_dir / "cost_counter.py")
    ledger_sha = sha256_file(exp_b_dir / "d_ledger.py")
    frozen_ok = (cost_sha == FROZEN_EXP_B_COST_SHA) and (ledger_sha == FROZEN_EXP_B_LEDGER_SHA)
    print(
        f"  exp_b/cost_counter.py SHA256={cost_sha} match={cost_sha == FROZEN_EXP_B_COST_SHA}"
    )
    print(
        f"  exp_b/d_ledger.py     SHA256={ledger_sha} "
        f"match={ledger_sha == FROZEN_EXP_B_LEDGER_SHA}"
    )

    print("\n=== 3. Real Lean Modules & Well-Typed --file Mutation Matrix ===")
    cache = ModuleBundleCache()
    results = run_all_cases(cache)
    all_matched = True
    elab_policy_ok = True
    unique_captures: list[str] = []
    parity_catches: list[str] = []
    for res in results:
        tag = "OK" if res.matched else "FAIL"
        if not res.matched:
            all_matched = False
        if res.case_id != "FILE-neg-ill-typed-parity" and not res.elaborated:
            elab_policy_ok = False
        if (
            res.case_id.startswith("FILE-")
            and res.case_id not in ("FILE-neg-ill-typed-parity", "FILE-neg-custom-axiom-parity")
            and res.axioms != ()
        ):
            elab_policy_ok = False
        if res.ledger_passed and not res.phi_passed:
            unique_captures.append(res.case_id)
        elif not res.ledger_passed and not res.phi_passed:
            parity_catches.append(res.case_id)
        print(
            f"  [{tag}] {res.case_id} ({res.category}): elab={res.elaborated} "
            f"axioms={list(res.axioms)} | D-Ledger={res.ledger_verdict} | "
            f"D-Phi={res.phi_state} | reasons={list(res.phi_reasons[:3])}"
        )

    print("\n=== 4. Symmetric STOP-2 Cost Measurement (Python + Lean) ===")
    ledger_specs = {
        "T-B1": build_ledger_tb1(cache),
        "T-B2": build_ledger_tb2(cache),
        "T-B3": build_ledger_tb3(cache),
    }
    phi_specs = {
        "T-B1": build_phi_tb1(cache),
        "T-B2": build_phi_tb2(cache),
        "T-B3": build_phi_tb3(cache),
    }
    phi_lean_path = FORMAL_DIR / PHI_EXPORT_REL
    metrics = compute_stop2_metrics(EXP_B2_DIR, phi_lean_path, ledger_specs, phi_specs)
    cmn = metrics["common"]
    eng = metrics["engine"]
    tot = metrics["totals"]
    print(
        f"  Shared common.py: M_LOC={cmn['m_loc']}, ast_nodes={cmn['ast_nodes']}, "
        f"rule_units={cmn['rule_units']}"
    )
    print(
        f"  Shared/worst PhiExport.lean: M_LOC={eng['phi_export_lean_m_loc']}, "
        f"rule_units={eng['phi_export_lean_rule_units']}"
    )
    print(
        f"  D-Ledger engine (d_ledger.py): M_LOC={eng['d_ledger_py_m_loc']}, "
        f"ast_nodes={eng['d_ledger_ast_nodes']}, rule_units={eng['d_ledger_rule_units']}"
    )
    print(
        f"  ΔΦ additive engine (d_phi.py): M_LOC={eng['d_phi_py_m_loc']}, "
        f"ast_nodes={eng['d_phi_py_ast_nodes']}, rule_units={eng['d_phi_py_rule_units']}"
    )
    print(
        f"  targets.py total M_LOC={eng['targets_py_total_m_loc']} "
        f"(builders: ledger={eng['targets_ledger_m_loc']}, "
        f"phi_inc={eng['targets_phi_inc_m_loc']}, phi_tot={eng['targets_phi_tot_m_loc']})"
    )
    for tid, td in metrics["per_target"].items():
        print(
            f"  {tid}: M_LOC {td['m_loc_ledger']}->{td['m_loc_phi']} "
            f"(+{td['m_loc_phi_inc']}, R_LOC={format_fraction(td['r_loc'])}), "
            f"M_SPEC {td['m_spec_ledger']}->{td['m_spec_phi']} "
            f"(R_SPEC={format_fraction(td['r_spec'])})"
        )
    print("  --- View A (27 §3 Additive Rubric: shared common + PhiExport in both arms) ---")
    print(
        f"    R_LOC  = {tot['m_loc_phi_view_a']}/{tot['m_loc_ledger_view_a']} = "
        f"{format_fraction(tot['r_loc_view_a'])}"
    )
    print(
        f"    R_SPEC = {tot['m_spec_phi_view_a']}/{tot['m_spec_ledger_view_a']} = "
        f"{format_fraction(tot['r_spec_view_a'])}"
    )
    print(
        f"    two_metrics>3x={tot['s2b_view_a_two_over_3x']} | "
        f"R_AUDIT ceiling={format_fraction(tot['algebraic_r_audit_ceiling_view_a'])}"
    )
    print("  --- View B (Strict Worst-Case: 100% PhiExport charged solely to D-Phi) ---")
    print(
        f"    R_LOC  = {tot['m_loc_phi_view_b']}/{tot['m_loc_ledger_view_b']} = "
        f"{format_fraction(tot['r_loc_view_b'])}"
    )
    print(
        f"    R_SPEC = {tot['m_spec_phi_view_b']}/{tot['m_spec_ledger_view_b']} = "
        f"{format_fraction(tot['r_spec_view_b'])}"
    )
    print(
        f"    two_metrics>3x={tot['s2b_view_b_two_over_3x']} | "
        f"R_AUDIT ceiling={format_fraction(tot['algebraic_r_audit_ceiling_view_b'])}"
    )
    print("  --- Incremental / Engine-Only Views ---")
    print(
        f"    Engine worst (d_ledger+d_phi+PhiExport)/d_ledger: "
        f"R_LOC={format_fraction(tot['r_loc_engine_worst'])}, "
        f"R_SPEC={format_fraction(tot['r_spec_engine_worst'])}"
    )
    print(
        f"    Marginal ΔΦ (d_phi/d_ledger):                     "
        f"R_LOC={format_fraction(tot['r_loc_delta_phi'])}, "
        f"R_SPEC={format_fraction(tot['r_spec_delta_phi'])}"
    )
    print(f"  M_AUDIT / R_AUDIT: {tot['r_audit']} | R_comp={tot['r_comp']}")

    print("\n=== 5. Exp B2 Summary & STOP-2 Gate Verdict ===")
    pos_cases = [r.case_id for r in results if r.ledger_passed and r.phi_passed]
    orig_parity = [
        r.case_id for r in results
        if not r.ledger_passed and not r.phi_passed
        and r.category in ("parity_both_catch", "lean_file_parity_both_catch")
    ]
    grp_b_abs = [
        r.case_id for r in results
        if not r.ledger_passed and not r.phi_passed and r.category == "lean_file_base4_absorbed"
    ]
    grp_c_abs = [
        r.case_id for r in results
        if not r.ledger_passed and not r.phi_passed and r.category == "base4_m34_absorbed"
    ]
    dom_caps = [
        r.case_id for r in results
        if r.ledger_passed and not r.phi_passed and r.category == "phi_unique_domain"
    ]
    con_caps = [
        r.case_id for r in results
        if r.ledger_passed and not r.phi_passed and r.category == "phi_unique_contract"
    ]
    s2a_ok = len(unique_captures) >= 1
    s2b_triggered = tot["stop2_s2b_triggered"]
    print(f"  Cases matched: {sum(1 for r in results if r.matched)}/{len(results)}")
    print(f"  Well-typed #[] elaboration policy ok: {elab_policy_ok}")
    print(f"  Positives passed by BOTH ({len(pos_cases)}): {pos_cases}")
    print(
        f"  Base-4 symmetric catches by BOTH ({len(parity_catches)} = "
        f"{len(orig_parity)} orig + {len(grp_b_abs)} Group B + {len(grp_c_abs)} Group C):"
    )
    print(f"    - Original parity ({len(orig_parity)}): {orig_parity}")
    print(f"    - Group B absorbed into M1 ({len(grp_b_abs)}): {grp_b_abs}")
    print(f"    - Group C.1-C.3 absorbed into M3/M4 ({len(grp_c_abs)}): {grp_c_abs}")
    print(f"  Residual ΔΦ_min captures D-Phi \\ D-Ledger total ({len(unique_captures)}):")
    print(f"    - Shared-input domain rules ({len(dom_caps)}): {dom_caps}")
    print(f"    - Anchor-swap / TAINT_EFF discharge ({len(con_caps)}): {con_caps}")
    print(f"  STOP-2 S2-A (unique_captures >= 1): {'CLEARED' if s2a_ok else 'TRIGGERED'}")
    s2b_lbl = "TRIGGERED" if s2b_triggered else "NOT_TRIGGERED_YET (PENDING_R_AUDIT)"
    print(f"  STOP-2 S2-B (3x cost gate):         {s2b_lbl}")

    overall_ok = hygiene_ok and frozen_ok and all_matched and elab_policy_ok
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
