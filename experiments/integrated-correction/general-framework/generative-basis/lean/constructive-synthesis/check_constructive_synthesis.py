#!/usr/bin/env python3
"""ConstructiveSynthesis wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks the 7 flagship constructive synthesis pillars + 3 kernel-join modules + root umbrella,
enforcing strict 0-axiom isolation on ReflectiveCaptureAndOpenFuture. Outside this scope: empirical training runs.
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
    "ConstructiveSynthesis (7-module flagship constructive synthesis package, 3 kernel-join modules + root umbrella): "
    "PartialObsSynthesis, APSSelfGeneration, GeneralFolkTheorem (Fudenberg-Maskin n-player Folk theorem), "
    "ReflectiveCaptureAndOpenFuture (0-axiom Init + Becoming.* L1), "
    "VilleSupermartingale, ExponentialBarrierCrossing, WaldChernoffDetection, NonStationarySGDTracking, "
    "StochasticDissipativity, ControlBridge, GfpBridge, and import-only root. Outside the proof: empirical correspondence, "
    "unmodeled non-convex/adaptive settings, and normative commitments (Firewall 2 not_entails & sharpness walls)."
)

SUBMODULES = [
    "ConstructiveSynthesis.PartialObsSynthesisTheory",
    "ConstructiveSynthesis.PartialObsSynthesisCoupling",
    "ConstructiveSynthesis.PartialObsSynthesisWitnesses",
    "ConstructiveSynthesis.PartialObsSynthesis",
    "ConstructiveSynthesis.APSSelfGenerationTheory",
    "ConstructiveSynthesis.APSSelfGenerationWitnesses",
    "ConstructiveSynthesis.APSSelfGeneration",
    "ConstructiveSynthesis.GeneralFolkTheorem",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureClocks",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureWitnesses",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ConstructiveSynthesis.VilleSupermartingale",
    "ConstructiveSynthesis.ExponentialBarrierCrossing",
    "ConstructiveSynthesis.WaldChernoffDetectionTheory",
    "ConstructiveSynthesis.WaldChernoffDetectionWitnesses",
    "ConstructiveSynthesis.WaldChernoffDetection",
    "ConstructiveSynthesis.NonStationarySGDTrackingTheory",
    "ConstructiveSynthesis.NonStationarySGDTrackingWitnesses",
    "ConstructiveSynthesis.NonStationarySGDTracking",
    "ConstructiveSynthesis.StochasticDissipativity",
    "ConstructiveSynthesis.ControlBridge",
    "ConstructiveSynthesis.GfpBridge",
    "ConstructiveSynthesis.ContinualWeightFlowBridge",
    "ConstructiveSynthesis.PassThroughWaldBridge",
]

ZERO_AXIOM_MODULES = frozenset({
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureClocks",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureWitnesses",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
})

BARREL_MODULES = frozenset({
    "ConstructiveSynthesis.PartialObsSynthesis",
    "ConstructiveSynthesis.APSSelfGeneration",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ConstructiveSynthesis.WaldChernoffDetection",
    "ConstructiveSynthesis.NonStationarySGDTracking",
})

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Mathlib", "OperationalSpace", "ProbabilityCore", "ObservationalChannels", "RealDynamics",
        "FreeEnergyReals", "QuantumOperatorLayer", "UniversalKernel", "GenerativeViability", "ScaleIrreducibility",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="ConstructiveSynthesis",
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
