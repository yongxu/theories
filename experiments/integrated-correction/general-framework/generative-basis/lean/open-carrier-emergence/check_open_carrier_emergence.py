#!/usr/bin/env python3
"""OpenCarrierEmergence verifier (Frontier G1, strictly 0-axiom Init-only L1 package).

Calls `module_checker.run_package_check` with `mathlib=False`, `allowed_axioms=ZERO_AXIOMS`,
all submodules + root in `zero_axiom_modules`, strict Mathlib/Std/L2/L3 isolation,
`strict_env_audit=True`, `foundation_freeze_check=True`, and `--with-tampers` support.
Zero bare `assert` statements (-O-safe).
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
    "OpenCarrierEmergence (Frontier G1, strictly 0-axiom Init-only L1 package): "
    "CarrierDynamics (time-varying open carriers, birth/split/merge, split-allocation conservation, "
    "conservative OpenWidens recovering Becoming.Growth), MultiAgentHistory (structural bounded-window "
    "HistoryPolicy, universal lag-<d lockstep wall, lineage score emergence, ProbeHeadroomCert Modal.Gfp, "
    "split dilution vs joint pooling respecting DissipativeOpen.Network.pooled_le), RenewalRichness "
    "(subtraction-free OpenFloorSafe, cross-added surplus, relRichness, relabeling invariance without "
    "funext, injective monotonicity, turnover vs churn, mixed (2,1) vs (1,2) incompleteness), "
    "Firewall (Type 0 run codes, one-way newborn dependent wall, ParamIndep.cannot_entail_dep & "
    "ScopeDynamics.scopeLaw_cannot_entail_unrestricted, mixed trade-off non-entailment), Witnesses "
    "(Type 0 master witness + 4 sharp countermodel walls), and import-only root OpenCarrierEmergence. "
    "Outside the formalism: empirical correspondence, finite-prefix-to-eternal certification (Rule 2), "
    "and normative standing claims (Firewall 2 preserved)."
)

SUBMODULES = [
    "OpenCarrierEmergence.CarrierDynamics",
    "OpenCarrierEmergence.MultiAgentHistory",
    "OpenCarrierEmergence.RenewalRichness",
    "OpenCarrierEmergence.Firewall",
    "OpenCarrierEmergence.Witnesses",
]

ZERO_AXIOM_MODULES = frozenset({
    *SUBMODULES,
    "OpenCarrierEmergence",
})

REQUIRED_DECLARATIONS = {
    "OpenCarrierEmergence.CarrierDynamics": (
        "OpenCarrierEmergence.OpenCarrierWeb",
        "OpenCarrierEmergence.OpenWidens",
        "OpenCarrierEmergence.openWidens_fixedWeb_iff",
        "OpenCarrierEmergence.openWidens_grownWeb_iff",
        "OpenCarrierEmergence.merge_collapses_earlier_openWidens",
        "OpenCarrierEmergence.openWidens_conservative_splitMerge_and_D6",
    ),
    "OpenCarrierEmergence.MultiAgentHistory": (
        "OpenCarrierEmergence.HistoryPolicy",
        "OpenCarrierEmergence.Markov1Policy",
        "OpenCarrierEmergence.MultiAgentOpenSystem",
        "OpenCarrierEmergence.delay2_lockstep_wall",
        "OpenCarrierEmergence.delay3Policy_succeeds",
        "OpenCarrierEmergence.posAt",
        "OpenCarrierEmergence.liveScopeAt",
        "OpenCarrierEmergence.liveScope_increasingInOwn_strict",
        "OpenCarrierEmergence.ProbeHeadroomCert",
        "OpenCarrierEmergence.split_dilution_vs_joint_pooling",
        "OpenCarrierEmergence.nonMarkov_open_scope_emergence_and_obstructions",
    ),
    "OpenCarrierEmergence.RenewalRichness": (
        "OpenCarrierEmergence.RenewalWeb",
        "OpenCarrierEmergence.RenewalWeb.OpenFloorSafe",
        "OpenCarrierEmergence.RenewalWeb.relRichness",
        "OpenCarrierEmergence.RenewalWeb.activeRenewingCount",
        "OpenCarrierEmergence.StructuralRenewalDominates",
        "OpenCarrierEmergence.StrictStructuralRenewalDominates",
        "OpenCarrierEmergence.RenewalWebIso.invariants_eq",
        "OpenCarrierEmergence.structuralRenewal_mono_of_inj_openWidens",
        "OpenCarrierEmergence.turnover_separates_and_churn_rejected",
        "OpenCarrierEmergence.mixed_profiles_incomparable_and_reversed",
        "OpenCarrierEmergence.structuralRenewal_coherence_invariance_and_mixed_separation",
    ),
    "OpenCarrierEmergence.Firewall": (
        "OpenCarrierEmergence.OpenRunCode",
        "OpenCarrierEmergence.OpenUnrestricted",
        "OpenCarrierEmergence.OneWayNewbornLineage",
        "OpenCarrierEmergence.oneWay_newborn_dependent_zero_forever",
        "OpenCarrierEmergence.returning_vs_oneWay_newborn_split",
        "OpenCarrierEmergence.mixed_tradeoff_resolution_unentailed",
        "OpenCarrierEmergence.open_carrier_emergence_non_entailment",
    ),
    "OpenCarrierEmergence.Witnesses": (
        "OpenCarrierEmergence.WitnessTag",
        "OpenCarrierEmergence.witnessOpenWeb",
        "OpenCarrierEmergence.witnessRunCode",
        "OpenCarrierEmergence.witness_nonMarkov_emergence_instantiation",
        "OpenCarrierEmergence.master_open_carrier_witness",
        "OpenCarrierEmergence.wall1_fixed_carrier_projection_blindness",
        "OpenCarrierEmergence.wall2_delayed_return_d2_trap",
        "OpenCarrierEmergence.wall3_split_dilution_vs_joint_pooling",
        "OpenCarrierEmergence.wall4_one_way_newborn_dependent_vs_returning",
    ),
}

ISOLATION_RULES = {
    "zero_axiom_forbidden_prefixes": (
        "Mathlib",
        "Std",
        "Lean",
        "OperationalSpace",
        "ProbabilityCore",
        "ObservationalChannels",
        "RealDynamics",
        "FreeEnergyReals",
        "ExpectedFreeEnergyReals",
        "QuantumOperatorLayer",
        "UniversalKernel",
        "ResourceSpectrum",
        "PassThrough",
        "OverlappingBoundaries",
        "OpenConcern",
        "OpenOntology",
        "OpenFrontier",
        "ScaleIrreducibility",
        "ConstructiveSynthesis",
        "GenerativeViability",
        "UmegakiDPI",
        "QuantumMultiBody",
    ),
    "ban_metaprogramming": True,
    "allow_private": False,
    "allow_unscoped_notation": False,
    "check_kernel_imports": True,
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="OpenCarrierEmergence",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=False,
        allowed_axioms=mc.ZERO_AXIOMS,
        zero_axiom_modules=ZERO_AXIOM_MODULES,
        isolation_rules=ISOLATION_RULES,
        required_declarations=REQUIRED_DECLARATIONS,
        strict_env_audit=True,
        expect_empty_root_barrel=True,
        foundation_freeze_check=True,
        layer="L1-L3-constructive",
        package="OpenCarrierEmergence",
        argv=argv,
    )


if __name__ == "__main__":
    main()
