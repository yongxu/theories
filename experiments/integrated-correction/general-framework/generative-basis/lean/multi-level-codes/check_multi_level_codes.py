#!/usr/bin/env python3
"""MultiLevelCodes wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks MultiLevelCodes (Rows MC1, MC2, MC4) 0-axiom Core/Learning and L2 Dynamics.
Does not establish empirical channel parameters or linguistic correspondence outside the formalism.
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
    "MultiLevelCodes (Rows MC1 + MC2 + MC4, L1/L2 join): MultiLevelCodes.Core & Learning "
    "(0-axiom Init L1: minimal canonical quotient, exponential capacity wall vs. CompEncoder, "
    "semantic decoupling, cheap-talk collapse, zero-shot & bottleneck persistence), Dynamics "
    "(Mathlib L2: continuous decoupling rate, Crawford-Sobel partition ceiling & probed bounds), "
    "and import-only root MultiLevelCodes. Outside the proof: empirical agent utilities, priors, "
    "and linguistic grounding (Rule 2 walls and countermodels sit external to Lean checking)."
)

SUBMODULES = [
    "MultiLevelCodes.CoreTheory",
    "MultiLevelCodes.CoreWitnesses",
    "MultiLevelCodes.Core",
    "MultiLevelCodes.Learning",
    "MultiLevelCodes.DynamicsTheory",
    "MultiLevelCodes.DynamicsWitnesses",
    "MultiLevelCodes.Dynamics",
]

ZERO_AXIOM_MODULES = frozenset({
    "MultiLevelCodes.CoreTheory",
    "MultiLevelCodes.CoreWitnesses",
    "MultiLevelCodes.Core",
    "MultiLevelCodes.Learning",
})

BARREL_MODULES = frozenset({
    "MultiLevelCodes.Core",
    "MultiLevelCodes.Dynamics",
})

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Mathlib", "OperationalSpace", "ObservationalFidelity", "FreeEnergyReals",
        "ExpectedFreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel",
        "ConstructiveSynthesis.APSSelfGeneration", "ConstructiveSynthesis.PartialObsSynthesis",
        "ConstructiveSynthesis.VilleSupermartingale", "ConstructiveSynthesis.ExponentialBarrierCrossing",
        "ConstructiveSynthesis.WaldChernoffDetection", "ConstructiveSynthesis.NonStationarySGDTracking",
        "ConstructiveSynthesis.StochasticDissipativity", "ConstructiveSynthesis.ControlBridge",
        "ConstructiveSynthesis.GfpBridge", "OpenOntology.ScaleCondensation",
        "OpenOntology.ContinuousCondensation", "OpenOntology.OperatorTower",
        "OpenOntology.CrossLayerCondensation", "ScaleIrreducibility.ContinuousMargin",
        "MultiLevelCodes.DynamicsTheory", "MultiLevelCodes.DynamicsWitnesses",
        "MultiLevelCodes.Dynamics",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="MultiLevelCodes",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        zero_axiom_modules=ZERO_AXIOM_MODULES,
        isolation_rules=ISOLATION_RULES,
        barrel_modules=BARREL_MODULES,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        argv=argv,
    )


if __name__ == "__main__":
    main()
