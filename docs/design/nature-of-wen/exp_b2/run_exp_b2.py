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
        f"  D-Ledger engine (d_ledger.py): M_LOC={eng['d_ledger_py_m_loc']}, "
        f"ast_nodes={eng['d_ledger_ast_nodes']}, rule_units={eng['d_ledger_rule_units']}"
    )
    print(
        f"  D-Phi engine (d_phi.py + PhiExport.lean): "
        f"d_phi.py={eng['d_phi_py_m_loc']} + PhiExport.lean={eng['phi_export_lean_m_loc']} "
        f"= {eng['d_phi_engine_m_loc']} M_LOC | "
        f"rule_units={eng['d_phi_py_rule_units']}+{eng['phi_export_lean_rule_units']}"
        f"={eng['d_phi_engine_rule_units']}"
    )
    for tid, td in metrics["per_target"].items():
        print(
            f"  {tid}: M_LOC {td['m_loc_ledger']}->{td['m_loc_phi']} "
            f"(R_LOC={format_fraction(td['r_loc'])}), "
            f"M_SPEC {td['m_spec_ledger']}->{td['m_spec_phi']} "
            f"(R_SPEC={format_fraction(td['r_spec'])})"
        )
    print(
        f"  R_LOC (engine only: (d_phi+PhiExport)/d_ledger): "
        f"{format_fraction(tot['r_loc_engine'])}"
    )
    print(
        f"  R_LOC (with shared common.py):                   "
        f"{format_fraction(tot['r_loc_with_common'])}"
    )
    print(
        f"  R_LOC (full with targets + common.py):           "
        f"{format_fraction(tot['r_loc_full'])}"
    )
    print(
        f"  R_SPEC (engine only):                            "
        f"{format_fraction(tot['r_spec_engine'])}"
    )
    print(
        f"  R_SPEC (targets only):                           "
        f"{format_fraction(tot['r_spec_targets'])}"
    )
    print(
        f"  R_SPEC (engine + targets combined):              "
        f"{format_fraction(tot['r_spec_combined'])}"
    )
    print(
        f"  R_SPEC (with shared common.py):                  "
        f"{format_fraction(tot['r_spec_with_common'])}"
    )
    print(f"  M_AUDIT / R_AUDIT:                               {tot['r_audit']}")
    print(
        f"  Algebraic R_AUDIT ceiling (engine/combined):     "
        f"{format_fraction(tot['algebraic_r_audit_ceiling_for_3x'])}"
    )

    print("\n=== 5. Exp B2 Summary & STOP-2 Gate Verdict ===")
    s2a_ok = len(unique_captures) >= 1
    s2b_triggered = tot["stop2_s2b_triggered"]
    print(f"  Cases matched: {sum(1 for r in results if r.matched)}/{len(results)}")
    print(f"  Well-typed #[] elaboration policy ok: {elab_policy_ok}")
    print(f"  Parity negatives caught by BOTH ({len(parity_catches)}): {parity_catches}")
    print(f"  Unique captures D-Phi \\ D-Ledger ({len(unique_captures)}): {unique_captures}")
    print(f"  STOP-2 S2-A (unique_captures >= 1): {'CLEARED' if s2a_ok else 'TRIGGERED'}")
    s2b_lbl = "TRIGGERED" if s2b_triggered else "NOT_TRIGGERED_YET (PENDING_R_AUDIT)"
    print(f"  STOP-2 S2-B (3x cost gate):         {s2b_lbl}")

    overall_ok = hygiene_ok and frozen_ok and all_matched and elab_policy_ok
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
