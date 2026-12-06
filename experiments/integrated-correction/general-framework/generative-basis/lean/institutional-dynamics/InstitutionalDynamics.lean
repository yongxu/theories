import InstitutionalDynamics.ExitVsVoiceFeedback
import InstitutionalDynamics.GenerationalRateRace

/-!
# Institutional Dynamics (`InstitutionalDynamics`, Row `FM2`, Phase 1 `EXACT_LEAN=0`)

Unified Phase-1 Lean 4 barrel re-exporting both `0`-axiom `Init`-only `L1` modules formalizing
Row `FM1`'s highest-leverage `unproved-dynamics` mechanisms:
- `InstitutionalDynamics.ExitVsVoiceFeedback` (`0`-axiom `Init`-only L1): Hirschman exit-vs-voice
  feedback (`s-cybernetics-sty-fork-without-amnesia`), proving internal voice blindness under coarse
  equivalence (`Becoming.Kernel.Modal.merged_reads_alike`), inductive partition invariance, finite-step
  reserve drain below correction threshold under credible external exit (`credible_exit_triggers_finite_step_correction`
  and `credible_exit_reaches_drain_threshold`), eternal unchecked capture under blocked exit (`exitCap = 0`),
  and standalone `验 ⊭` / `独 ⊭` non-entailments.
- `InstitutionalDynamics.GenerationalRateRace` (`0`-axiom `Init`-only L1): Ibn Khaldun generational
  solidarity erosion (`s-abrahamic-khaldun-dynasty`) and Hong Liangji demographic-vs-carrying-capacity
  rate race (`s-chinese-hong-mouths-and-fields`), proving headroom stability invariance (`Modal.Closed`,
  `Modal.Gfp`, `DiscreteDissipative`), exact constructive exhaustion step bound
  `ceilSteps (r0 - floor) (drain - inflow)`, sharp overshoot wall, Khaldun onset-shift exhaustion,
  Hong Liangji crossover and post-crossover buffer depletion, and standalone `验 ⊭` / `独 ⊭`.

**Phase-1 Status (`EXACT_LEAN=0`):** Authored statically under `EXACT_LEAN=0` while `cfp7-phase2`
holds the solo `-j 1` Lean build slot; kernel compilation and `.olean` axiom-audit receipt generation
await Phase 2 (`lakefile.toml` / `periphery-manifest.json` / `lean-architecture.json` untouched).

## Limitations & Failure Walls
What is not proved: (1) formal discrete `Nat` theorems hold inside the stated models and do not
establish empirical correspondence to real political economies, communities, or AI ecosystems
(Rule 2 empirical correspondence boundary); (2) finite quiet prefixes or stable early horizons never
certify eternal viability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), and in the companion boundary
lab (`experiments/institutional-dynamics-lab/`) failure walls confirm `WALL_ID1_excess_friction`
(exit lag exceeding reserve headroom), `WALL_ID2_aliased_voice_and_exit` (aliased probe + blocked
exit silent capture), and `WALL_ID3_late_detection_overshoot` (post-alarm mitigation lag exceeding
headroom); and (3) dynamical laws never entail normative commitments (`独 ⊭`).
-/
