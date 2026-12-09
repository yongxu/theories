#!/usr/bin/env python3
"""RobustInternalModelStability verification wrapper (`module_checker.run_package_check`, `-O`-safe).

Machine-checks the 5 submodules + import-only root umbrella of Frontier F2
(`RobustInternalModelStability`), supporting `--with-tampers` against `tampers.json`.
Zero bare `assert` statements; all checks enforce `-O`-safe `require(...)`.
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
    "RobustInternalModelStability (Frontier F2, 5 Mathlib submodules + import-only root barrel): "
    "DiscreteStability (ContinuousLoop, Prod sup-norm pertMargin, strictly coercive ContractingMetric, "
    "exponential_convergence_to_regulated_course, discrete_lyapunov_certifies_viability_kernel via "
    "OperationalSpace.Willems.RelDissipative + Becoming.Viability.Kernel), "
    "PerturbationRobustness (discrete_francis_wonham_perturbation_robustness via Banach Neumann series, "
    "continuous_francis_wonham_perturbation_robustness via OperationalSpace.ContinuousDissipative Gronwall, "
    "continuous_step_nonresonant_of_hurwitz, and continuous_constant_disturbance_francis_wonham combining "
    "Hurwitz stability explicitly with CarriesInternalModel F G 0), "
    "NonlinearISSTracking (iss_small_gain_tracking_and_viability via smallGainWeight2, strict gamma1*gamma2 < 1, "
    "output coercivity, eternal Viability.Kernel with continuing admissible runs, boundedness + non-vacuous "
    "asymptotic tracking bound), "
    "SynthesisAndWalls (oscillator_stabilizing_synthesis_witness with certified margin 1/24 plus four sharp "
    "countermodel walls), and "
    "StatisticalRoboticsBridge (Gap 5 CBF viability kernel & saturation wall, KL-control/MPPI via "
    "ProbabilityCore.DonskerVaradhan & dual temperature walls, POMDP sensor aliasing FiberSplit & "
    "action chunking H-step delay wall, non-smooth contact gradient blindness, plus FinitePrefixFirewall "
    "and ParamIndep boundaries). Outside the proof: empirical plant identification and correspondence (Rule 2)."
)

SUBMODULES = [
    "RobustInternalModelStability.DiscreteStability",
    "RobustInternalModelStability.PerturbationRobustness",
    "RobustInternalModelStability.NonlinearISSTracking",
    "RobustInternalModelStability.SynthesisAndWalls",
    "RobustInternalModelStability.StatisticalRoboticsBridge",
]

REQUIRED_DECLARATIONS = {
    "RobustInternalModelStability.DiscreteStability": (
        "RobustInternalModelStability.ContinuousLoop",
        "RobustInternalModelStability.ContinuousLoop.loopStepCLM",
        "RobustInternalModelStability.ContinuousLoop.perturb",
        "RobustInternalModelStability.ContinuousLoop.pertMargin",
        "RobustInternalModelStability.ContractingMetric",
        "RobustInternalModelStability.exponential_convergence_to_regulated_course",
        "RobustInternalModelStability.discrete_lyapunov_certifies_viability_kernel",
    ),
    "RobustInternalModelStability.PerturbationRobustness": (
        "RobustInternalModelStability.neumannSylvester",
        "RobustInternalModelStability.discrete_francis_wonham_perturbation_robustness",
        "RobustInternalModelStability.IsContinuousRun",
        "RobustInternalModelStability.InnerLyapunov",
        "RobustInternalModelStability.continuous_francis_wonham_perturbation_robustness",
        "RobustInternalModelStability.continuous_step_nonresonant_of_hurwitz",
        "RobustInternalModelStability.continuous_constant_disturbance_francis_wonham",
    ),
    "RobustInternalModelStability.NonlinearISSTracking": (
        "RobustInternalModelStability.QuadISSSubsystem",
        "RobustInternalModelStability.issTotalStorage",
        "RobustInternalModelStability.issCoupledProcess",
        "RobustInternalModelStability.iss_one_step_contraction",
        "RobustInternalModelStability.iss_small_gain_tracking_and_viability",
    ),
    "RobustInternalModelStability.SynthesisAndWalls": (
        "RobustInternalModelStability.oscExoStep",
        "RobustInternalModelStability.oscLoop",
        "RobustInternalModelStability.oscillatorLyapMetric",
        "RobustInternalModelStability.oscillator_stabilizing_synthesis_witness",
        "RobustInternalModelStability.integrator_and_unstable_loop_wall",
        "RobustInternalModelStability.small_gain_and_perturbation_escape_wall",
        "RobustInternalModelStability.missing_internal_model_error_floor_wall",
        "RobustInternalModelStability.continuous_margin_sharpness_wall",
    ),
    "RobustInternalModelStability.StatisticalRoboticsBridge": (
        "RobustInternalModelStability.DiscreteCBFSystem",
        "RobustInternalModelStability.cbfProcess",
        "RobustInternalModelStability.cbf_certifies_viability_kernel",
        "RobustInternalModelStability.cbf_actuator_saturation_wall",
        "RobustInternalModelStability.klControlObjective",
        "RobustInternalModelStability.mppiOptimalLaw",
        "RobustInternalModelStability.klControlValue",
        "RobustInternalModelStability.kl_control_mppi_gibbs_optimality",
        "RobustInternalModelStability.kl_control_dual_temperature_walls",
        "RobustInternalModelStability.pomdp_sensor_aliasing_fiberSplit",
        "RobustInternalModelStability.action_chunking_open_loop_delay_wall",
        "RobustInternalModelStability.nonsmooth_contact_gradient_blindness_wall",
        "RobustInternalModelStability.robotics_finite_prefix_never_certifies",
        "RobustInternalModelStability.robotics_dynamics_not_entails_normative",
    ),
}

ISOLATION_RULES = {
    "package_forbidden_prefixes": ("QuantumOperatorLayer", "UniversalKernel"),
    "ban_metaprogramming": True,
    "allow_private": False,
    "allow_unscoped_notation": False,
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="RobustInternalModelStability",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        isolation_rules=ISOLATION_RULES,
        required_declarations=REQUIRED_DECLARATIONS,
        strict_env_audit=True,
        expect_empty_root_barrel=True,
        layer="bridges-domain",
        package="RobustInternalModelStability",
        argv=argv,
    )


if __name__ == "__main__":
    main()
