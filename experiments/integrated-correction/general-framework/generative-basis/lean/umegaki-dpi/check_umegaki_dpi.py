#!/usr/bin/env python3
"""UmegakiDPI wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks finite-dimensional Umegaki relative entropy DPI, Klein inequality, Pinsker,
and Firewall 2 under standard Mathlib axioms. Outside the formalism: infinite-dim C* correspondence.
"""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))

import module_checker as mc  # noqa: E402

SCOPE = (
    "Finite-dimensional matrix Umegaki quantum relative entropy DPI (D(Phi(rho) || Phi(sigma)) "
    "<= D(rho || sigma) for KrausChannel under SupportLe and IsPosDef) plus Klein's inequality, "
    "definiteness, unitary/Petz recovery invariance, joint convexity, Quantum Pinsker + "
    "OperationalSpace.Models.QuantumL3 baseDist bridge, exact classical klDiv recovery, "
    "strict-contraction & support-necessity countermodel witnesses, and Firewall 2 (standard axioms). "
    "Not proved: infinite-dimensional or physical laboratory correspondence outside this formalism."
)

SUBMODULES = ["UmegakiDPI.Core", "UmegakiDPI.Corollaries"]

ISOLATION_RULES = {
    "frozen_importers": ("Becoming", "OperationalSpace", "QuantumOperatorLayer"),
    "package_forbidden_prefixes": ("UniversalKernel", "ResourceSpectrum"),
    "forbidden_mathlib_prefixes": tuple(
        p for p in mc.FORBIDDEN_UNBUILT_MATHLIB if p != "Mathlib.Analysis.Matrix.Spectrum"
    ),
}

REQUIRED_DECLARATIONS = {
    "UmegakiDPI.Core": (
        "UmegakiDPI.matFunc", "UmegakiDPI.matLog", "UmegakiDPI.umegakiRelEntMat",
        "UmegakiDPI.umegakiRelEnt", "UmegakiDPI.umegakiRelEntMat_spectral",
        "UmegakiDPI.SupportLe", "UmegakiDPI.supportLe_of_posDef", "UmegakiDPI.supportLe_kraus_apply",
        "UmegakiDPI.resolventForm", "UmegakiDPI.variationalObj",
        "UmegakiDPI.variationalObj_le_resolventForm", "UmegakiDPI.exists_variationalObj_eq_resolventForm",
        "UmegakiDPI.resolventForm_dpi_kraus", "UmegakiDPI.antiderivG",
        "UmegakiDPI.hasDerivAt_antiderivG", "UmegakiDPI.tendsto_antiderivG_atTop",
        "UmegakiDPI.umegakiRelEntMat_dpi_kraus", "UmegakiDPI.umegakiRelEnt_dpi_kraus",
        "UmegakiDPI.umegakiRelEnt_dpi_kraus_of_posDef",
    ),
    "UmegakiDPI.Corollaries": (
        "UmegakiDPI.umegakiRelEntMat_ge_trace_sub", "UmegakiDPI.umegakiRelEnt_nonneg",
        "UmegakiDPI.umegakiRelEnt_eq_zero_iff", "UmegakiDPI.umegakiRelEnt_invariant_of_reversible",
        "UmegakiDPI.umegakiRelEnt_unitary_invariant", "UmegakiDPI.umegakiRelEnt_eq_of_petz_exact_recovery",
        "UmegakiDPI.umegakiRelEnt_joint_convex", "UmegakiDPI.umegakiRelEnt_joint_convex_two",
        "UmegakiDPI.umegakiRelEnt_diagState_eq_klDiv", "UmegakiDPI.umegakiRelEnt_diagEmbed_eq_klDiv",
        "UmegakiDPI.two_mul_traceDist_sq_le_umegakiRelEnt",
        "UmegakiDPI.two_mul_baseDist_sq_le_umegakiRelEnt",
        "UmegakiDPI.umegakiRelEnt_dpi_kraus_comp", "UmegakiDPI.umegaki_noncommuting_qubit_pos",
        "UmegakiDPI.umegaki_strict_contraction_witness", "UmegakiDPI.supportLe_necessary_countermodel",
        "UmegakiDPI.umegaki_dpi_firewall",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="UmegakiDPI",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        isolation_rules=ISOLATION_RULES,
        required_declarations=REQUIRED_DECLARATIONS,
        layer="L3-operator",
        package="BecomingQuantum",
        argv=argv,
    )


if __name__ == "__main__":
    main()
