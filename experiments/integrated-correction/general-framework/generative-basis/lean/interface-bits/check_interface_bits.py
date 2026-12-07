#!/usr/bin/env python3
"""Check the Mathlib periphery module `InterfaceBits` (`Becoming.RelSpan` + `C_7^n`, supports --with-tampers).

AI-written (Wave 4 Track B4, 25 November 2026).

`InterfaceBits` depends on Mathlib and core `Becoming.RelSpan` (under Lean 4.30.0-rc2,
`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`). Every declaration must depend only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorryAx`, `private`, unnamed `instance`s, `lemma`, `class`, `native_decide`, or forbidden market
words in declaration names."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'InterfaceBits'
RECEIPT = HERE / 'interface-bits-verification.json'
RETAINED = HERE / 'interface-bits-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'On InterfaceBits over Mathlib and Becoming.RelSpan: (1) symmetric reflexive confusability graphs Conf, strongProd, strongPow (including n = 0), independent sets IsIndepSet, cliques IsClique, proper colorings IsColoring, confusable-component-size-2 partitions IsCC2Partition, triangle-free partitions IsK3FreePartition, and minColors invariants; (2) strong-product laws indep_strongProd, clique_strongProd, coloring_strongProd, indep_times_triangleFree, k3free_strongProd, strongProd_indep_times_degLeOne, indep_strongProd_K2, cc2_is_two_colorable, and cc_sandwich (chiCC2 <= chi <= 2*chiCC2 with 0..1/n log-rate gap for n > 0); (3) cyclic translate double counting yielding C_7 (alpha=3, chi=3, chiCC2<=2, chiK3Free=1), C_7^2 (alpha=10, chi=5, chiCC2<=4, chiK3Free=3 via small reflected kernel decide certificates without native_decide; 3-class UNSAT external), C_7^3 (30<=alpha<=35, chiK3Free=5; published alpha=33/chi>=11 external), and log2 rate <= (1/2)log2 5 + log2 3 / n (n > 0); and (4) c2_collapse_clique, c2PhaseConf, and interface-symbol lower bounds (c2_collapse_indep_lower_bound, c2_collapse_k3Free_lower_bound, c2_collapse_degLeOne_lower_bound) joining Becoming.OplaxHistory.C2RelativeLossWitness.c2_n_step_collapse (in Becoming/RelSpan.lean) on finite 2^n-element K_2 strong-power representatives.'

REQUIRED_DECLARATIONS = (
    'Becoming.InterfaceBits.Conf',
    'Becoming.InterfaceBits.strongProd',
    'Becoming.InterfaceBits.strongPow',
    'Becoming.InterfaceBits.IsIndepSet',
    'Becoming.InterfaceBits.IsClique',
    'Becoming.InterfaceBits.IsColoring',
    'Becoming.InterfaceBits.IsCC2Partition',
    'Becoming.InterfaceBits.IsK3FreePartition',
    'Becoming.InterfaceBits.indep_strongProd',
    'Becoming.InterfaceBits.clique_strongProd',
    'Becoming.InterfaceBits.coloring_strongProd',
    'Becoming.InterfaceBits.indep_times_triangleFree',
    'Becoming.InterfaceBits.k3free_strongProd',
    'Becoming.InterfaceBits.strongProd_indep_times_degLeOne',
    'Becoming.InterfaceBits.cc2_is_two_colorable',
    'Becoming.InterfaceBits.cc_sandwich',
    'Becoming.InterfaceBits.cc_pow_log_gap',
    'Becoming.InterfaceBits.indep_strongProd_K2',
    'Becoming.InterfaceBits.c7_indepNum_eq',
    'Becoming.InterfaceBits.c7_chi_eq',
    'Becoming.InterfaceBits.c7_chiCC2_le',
    'Becoming.InterfaceBits.c7_chiK3Free_eq',
    'Becoming.InterfaceBits.c7Sq_indepNum_eq',
    'Becoming.InterfaceBits.c7Sq_chi_eq',
    'Becoming.InterfaceBits.c7Sq_chiCC2_le',
    'Becoming.InterfaceBits.c7Sq_chiK3Free_eq',
    'Becoming.InterfaceBits.c7Cube_indepNum_bounds',
    'Becoming.InterfaceBits.c7Cube_chiK3Free_eq',
    'Becoming.InterfaceBits.c7Pow_chi_le',
    'Becoming.InterfaceBits.c7Pow_log_rate_le',
    'Becoming.InterfaceBits.c2_collapse_clique',
    'Becoming.InterfaceBits.c2PhaseConf',
    'Becoming.InterfaceBits.c2_collapse_indep_lower_bound',
    'Becoming.InterfaceBits.c2_collapse_k3Free_lower_bound',
    'Becoming.InterfaceBits.c2_collapse_degLeOne_lower_bound',
)


def strict_scan(source: str) -> list[dict[str, str]]:
    return mc.strict_scan(source, target=TARGET)


def normalized_legacy_scan(src_text: str) -> dict:
    return mc.normalized_legacy_scan(src_text)


def audit_environment(env_output: str, registry: list[dict[str, str]]) -> dict:
    return mc.audit_environment(env_output, registry, target=TARGET, allowed_axioms=mc.STANDARD_AXIOMS)


def regression_self_test() -> None:
    mc.regression_self_test(target=TARGET)


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='L2-continuous',
        package='BecomingMath',
        required_declarations=REQUIRED_DECLARATIONS,
        strict_env_audit=True,
        tampers_file=HERE / 'tampers.json',
    )


if __name__ == "__main__":
    main()
