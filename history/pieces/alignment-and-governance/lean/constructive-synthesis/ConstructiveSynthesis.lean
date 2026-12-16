import ConstructiveSynthesis.PartialObsSynthesis
import ConstructiveSynthesis.APSSelfGeneration
import ConstructiveSynthesis.GeneralFolkTheorem
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.ExponentialBarrierCrossing
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.NonStationarySGDTracking
import ConstructiveSynthesis.ContinualWeightFlowBridge
import ConstructiveSynthesis.PassThroughWaldBridge
import ConstructiveSynthesis.StochasticDissipativity
import ConstructiveSynthesis.ControlBridge
import ConstructiveSynthesis.GfpBridge

/-!
# Constructive Synthesis Flagship Package (`ConstructiveSynthesis`)

Wave 3A/3B Packaging, 28 November 2026. Umbrella module uniting the seven flagship
constructive synthesis, strategic self-generation, reflective capture, anytime-valid monitoring,
exponential barrier-crossing bound, active sequential detection, and non-stationary online tracking modules:

1. `ConstructiveSynthesis.PartialObsSynthesis` (`ConstructiveSynthesis.PartialObs`):
   Knaster–Tarski belief-game synthesis (`winningBelief_iff_exists_safe_obs_policy`), computable
   finite-state stabilization in `≤ 2 ^ |X|` steps (`finite_exec_synthesis`), sharp physical probe
   resolution–reserve threshold (`probe_resolution_reserve_iff`), and safety-active coupled-bus
   viability separation (`coupledBus_ignoring_coupling_fails`).
2. `ConstructiveSynthesis.APSSelfGeneration` (`ConstructiveSynthesis.APS`) &
   `ConstructiveSynthesis.GeneralFolkTheorem` (`ConstructiveSynthesis.Folk`):
   Abreu–Pearce–Stacchetti repeated-game self-generation (`mem_selfGenSet_iff_ppe`), exact
   Guarded-Commons `(δ, γ)` cooperation phase transition (`aps_phase_transition_and_coexistence`),
   coexistence preservation of the `not_entails` firewall (`coexistence_preserves_not_entails`),
   Fudenberg–Maskin `n`-player full-dimensionality stick-and-carrot Folk theorem
   (`folk_fudenberg_maskin_self_generating`, `folk_fudenberg_maskin_ppe`), and 2-player
   Prisoner's Dilemma low-discount impossibility wall (`folk_low_discount_impossible_wall`).
3. `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` (`ConstructiveSynthesis.ReflectiveCapture`):
   Pure `0`-axiom (`Init` + `Becoming.*`) reflective capture laws: active self-blinding rewrite
   (`active_self_blinding_rewrite_witness`), Lawvere reflective blind-spot impossibility
   (`lawvere_reflective_blind_spot`), sharp reflective competing-clocks iff
   (`reflective_competing_clocks_iff`), `AG EF` open-future revocable handoff preservation
   (`openFuture_preserved_under_revocable_handoff`), strict separation from static safety &
   irreversible coupling (`openFuture_strictly_stronger_than_safety`,
   `openFuture_lost_under_irreversible_coupling`), and Firewall 2 (`openFuture_firewall_concrete_witness`).
4. `ConstructiveSynthesis.VilleSupermartingale` (`ConstructiveSynthesis.Ville`):
   Anytime-valid finite-tree Ville maximal inequality (`anytime_ville_inequality`), exact
   sharpness witness (`anytime_ville_inequality_sharp`), and composite-null Krichevsky–Trofimov /
   Jeffreys e-process certification (`kt_jeffreys_eprocess_anytime_valid`).
5. `ConstructiveSynthesis.ExponentialBarrierCrossing` (`ConstructiveSynthesis.BarrierCrossing`):
   exponential-supermartingale bound on crossing a barrier within every horizon from the
   variational Donsker–Varadhan premise (`crossing_le_exp_of_dvObjective`), the additive-slack
   finite-horizon bound (`crossing_le_of_additive_slack`), and a ±1 walk drifting away from the
   barrier at the Cramér tilt (`biasedWalk_crossing_le_ratio_pow`); no exit-time asymptotics.
6. `ConstructiveSynthesis.WaldChernoffDetection` (`ConstructiveSynthesis.WaldChernoff`):
   Adaptive KL chain rule & Wald–Chernoff expected sample-time lower bound
   (`wald_chernoff_lower_bound`), passive blindness vs. active probe sharp separation
   (`passive_blindness_vs_active_probe_separation`), and stochastic competing-clocks impossibility
   (`stochastic_competing_clocks_impossibility`).
7. `ConstructiveSynthesis.NonStationarySGDTracking` (`ConstructiveSynthesis.SGDTracking`):
   Moving-target SGD eternal `Becoming.Viability.Kernel` certificate
   (`moving_target_asymptotic_radius_certifies_kernel`), stochastic RMS ball invariance
   (`stochastic_rms_ball_invariant`), sharp overshoot instability wall `η > 2 / L`
   (`sgd_overshoot_diverges_wall`), and drift-ceiling escape wall
   (`drift_exceeds_tracking_ball_wall`).

Three joins to the kernel are imported beside the seven and are not flagship modules:
`ConstructiveSynthesis.StochasticDissipativity` (a storage that does not rise in expectation leaves
a sublevel with probability at most its start over the threshold, by `ville_inequality_live`; the
sure case is the kernel's `neutral_pair_invariant`) and `ConstructiveSynthesis.ControlBridge` (the
winning region of module 1 is the core control kernel `Becoming.ControlKernel.CtrlKernel` of the
belief process), and `ConstructiveSynthesis.GfpBridge` (the library's greatest fixed point of a
monotone map on sets is `Becoming.Kernel.Modal.Gfp` on predicates, with the self-generating set of
module 2 and the winning region of module 1 as cases).
-/
