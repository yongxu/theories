import RobustInternalModelStability.DiscreteStability
import RobustInternalModelStability.PerturbationRobustness
import RobustInternalModelStability.NonlinearISSTracking
import RobustInternalModelStability.SynthesisAndWalls
import RobustInternalModelStability.StatisticalRoboticsBridge

/-!
# Robust Internal Model Stability (`RobustInternalModelStability`)

Import-only root umbrella re-exporting all five submodules of Frontier F2:

- `RobustInternalModelStability.DiscreteStability`: bounded real-linear feedback loops
  (`ContinuousLoop`), operator-norm perturbation margins under Mathlib's `Prod` sup norm,
  strictly coercive `ContractingMetric`, Pillar A1 exponential convergence to regulated courses
  (`exponential_convergence_to_regulated_course`), and Pillar A2 discrete Lyapunov Willems
  dissipativity & eternal `Becoming.Viability.Kernel` certification with continuing admissible
  runs (`discrete_lyapunov_certifies_viability_kernel`).
- `RobustInternalModelStability.PerturbationRobustness`: Pillar B1 discrete Francis–Wonham
  perturbation robustness via Banach-space Neumann series (`discrete_francis_wonham_perturbation_robustness`),
  Pillar B2 continuous-time Grönwall perturbation robustness via inner-product Lyapunov maps
  (`continuous_francis_wonham_perturbation_robustness`), finite-dimensional Hurwitz nonresonance
  at `S = 0` (`continuous_step_nonresonant_of_hurwitz`), and automatic constant-disturbance
  regulation combining Hurwitz stability explicitly with `CarriesInternalModel F G 0`
  (`continuous_constant_disturbance_francis_wonham`).
- `RobustInternalModelStability.NonlinearISSTracking`: Pillar C nonlinear quadratic-ISS
  small-gain tracking & eternal `Becoming.Viability.Kernel` certification under strict
  `γ₁ * γ₂ < 1` and explicit output coercivity (`iss_small_gain_tracking_and_viability`).
- `RobustInternalModelStability.SynthesisAndWalls`: Pillar D stabilizing oscillator synthesis
  witness (`oscillator_stabilizing_synthesis_witness`, certified margin `1 / 24`) together with
  four sharp countermodel walls (`integrator_and_unstable_loop_wall`,
  `small_gain_and_perturbation_escape_wall`, `missing_internal_model_error_floor_wall`,
  `continuous_margin_sharpness_wall`).
- `RobustInternalModelStability.StatisticalRoboticsBridge`: Gap 5 Statistical Robotics & Embodied
  Continuous Control Bridge — discrete CBF ↔ `Becoming.Viability.Kernel` & saturation escape
  (`cbf_certifies_viability_kernel`, `cbf_actuator_saturation_wall`), KL-control / MPPI ↔
  `ProbabilityCore.DonskerVaradhan` & dual temperature walls (`kl_control_mppi_gibbs_optimality`,
  `kl_control_dual_temperature_walls`), POMDP sensor aliasing `FiberSplit` & `H`-step action
  chunking delay wall (`pomdp_sensor_aliasing_fiberSplit`, `action_chunking_open_loop_delay_wall`),
  non-smooth contact switching blindness (`nonsmooth_contact_gradient_blindness_wall`), and the
  dual boundaries `robotics_finite_prefix_never_certifies` (`验 ⊭`) and
  `robotics_dynamics_not_entails_normative` (`独 ⊭`).
-/
