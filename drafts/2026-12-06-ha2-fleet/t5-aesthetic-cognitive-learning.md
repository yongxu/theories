# HA2-T5 — one theorem, two carriers: aesthetics and learning

*Draft memo, 6 December 2026. Track 5 of the HA2 fleet. Lean:
`experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-cognition-mirror/AestheticCognitionMirror/AestheticCognitiveLearningBridge.lean`
(namespace `AestheticCognitionMirrorDynamics`, Mathlib L2). Lab:
`experiments/aesthetic-cognition-mirror-lab/t5_cognitive_learning/`.*

**The question.** HA1 (`HarmonyAesthetics`, #107) proved structural facts about harmony and art;
`NeuralCognitiveDynamics` (#108) proved the fast–slow plasticity tube, its walls, and the
over-precision lock. They sat side by side. Are they two theories, or one theory read on two
carriers? This track answers by *calling* the HA1 theorems and the learning theorems inside single
statements — no copies — and by training real tiny networks against the same boundaries.

**The finding, in one line each.**
1. A memoryless reader of the final loss is the same quotient as a memoryless reader of the final
   chord: it cannot tell an `Aha!` acquisition from a plateau. Compression progress can.
2. Negative space (`空/止`) and plasticity headroom are one sandwich: no slack → `同` (frozen,
   blind to every drift), too much gain → `乱` (runaway, forgetting), calibrated slack → `和` (tube).
3. A sealed illusion (`幻`) and closed synthetic self-training are one port-closed drift; no finite
   prefix of internal loss refutes it.
4. Rhythmic entrainment across a bistable barrier is interleaved consolidation under a per-step cap.

---

## Proved (Lean; uncompiled at the time of writing — Phase 2 builds all tracks in one slot)

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`/`axiom`; no
`QuantumOperatorLayer` import. Gates 2, 3a, 3b and 3c were run on the file with the functions of
`tools/research/tests/test_anti_drift_gates.py` (all clean), and the Limitations docstring matches
Gate 4's limitation pattern; package admission (manifest, lakefile) is Phase 2's.

| Theorem | Statement (premises explicit) | Calls |
|---|---|---|
| `final_loss_certifier_misses_acquisition` | no certifier closed under equal final loss is sound and complete for `GenuineAcquisition` | `Kernel.Modal.agree_refutes_closed_cert` |
| `memoryless_loss_confuses_flat_start_and_compression_progress` | for every `lossScore : ℕ → V` and `chordScore : ChordState → V`: equal scores on `flatPlateau`/`conceptAcquisition` and on `flatStart`/`resolvedCadence`; compression progress `0` vs `8`; depth `1 ≠ 3`; the certifier result | `Kernel.Modal.merged_reads_alike`, `HarmonyAesthetics.memoryless_quotient_confuses_resolved_cadence_and_flat_start` |
| `plasticity_gain_sharp_sandwich` | for `e_{t+1} = (1 - g) e_t`: `g = 0` frozen; `0 < g < 2` ⇒ `|1 - g| < 1` and `|e_t| ≤ |e₀|`; `g > 2`, `e₀ ≠ 0` ⇒ escapes every `R` | `pow_unbounded_of_one_lt` |
| `plasticity_slack_sandwich_vs_collapse_and_forgetting` | zero slack breaks under every load `δ > 0` and frozen slow weights (`λ = 1, ε = 0`) leave every radius under drift `Δ > 0`; loop gain `> 1` escapes every storage cap; slack absorbs loads within it and the weighted fast–slow tube is an eternal kernel under its contraction premises | `HarmonyAesthetics.negative_space_slack_and_co_creation_port`, `dualTimescale_frozen_plasticity_wall`, `dualTimescale_runaway_escape_wall`, `dualTimescale_moving_target_tracking_tube` |
| `synthetic_prefix_monitor_passes_closed_echo` | grounded and closed echoes share every internal-loss prefix; only the grounded one tracks; every sound prefix refuter passes the closed one | `FinitePrefixFirewall.sound_prefix_monitor_passes_bad` (`验 ⊭`) |
| `closed_synthetic_recursion_drifts_into_huan_illusion` | HA1's sealed illusion (same internal readouts, not grounded) + the echo result + over-precision lock: belief stays within its start distance of the prior while the world error leaves every radius | `closed_illusion_meets_internal_four_yet_fails_truth`, `over_precision_delusion_lock_wall` |
| `rhythmic_interleaved_consolidation_beats_single_shot_update` | from `1/6`, barrier `1/3`, cap `1/10`: a single crossing push exceeds the cap; a capped single push then free consolidation stays in the low basin and decays to `0`; two capped interleaved pulses cross and converge to `1`; the cap is a contracting gain of the sandwich | `rhythmic_entrainment_escapes_bistable_trust_with_lower_peak_cost`, `synergyOrbit_two_basins_at_tippingPoint`, `plasticity_gain_sharp_sandwich` |
| `learning_persistence_leaves_value_open` | the acquisition law is independent of an evaluative parameter, holds at `conceptAcquisition`, and does not entail the value target (`独 ⊭`) | `EvaluativeIndependence.independent_of_dynamics`, `Independent.not_entails_dep` |
| `aesthetic_cognitive_master_synthesis` | conjunction of the above, assembled by named `have`s | — |

What the proofs do **not** say: that any network, brain or practice meets these premises; how often
the blindness occurs (the §1 and §3 traces are finite witnesses); anything nonlinear or noisy about
the plasticity threshold (the sandwich is scalar and linear beside the cited 2-D tube); that a
learning plateau *is* HA1's replicator barrier (a reading); that learning, compression or harmony
is good (`独 ⊭` is instantiated, not removed).

## Empirical (tiny-MLP lab; held-out seeds 75501–75580, N = 80 per arm)

Thresholds and parameters set on calibration seeds 1001–1020, then frozen; held-out run once.
Real 1→H→1 tanh MLPs, stdlib Python. `13` unit tests, all pass under `python3 -B -O` (0.6 s).

* **H-T5-1 SUPPORTED.** Final MSE AUC_sym 0.55 (both arms at the noise floor); compression-progress
  AUC 0.9995; progress ratio 10.1.
* **H-T5-2 SUPPORTED.** Frozen: B-loss unchanged on every seed (0.437 median). Excessive lr 1.5:
  diverged 80/80. Calibrated anchor: best A+B on 82.4% of the 68 real shifts; retains A better than
  unanchored on 82.5%. Over all seeds 77.5%: small shifts make rigidity cheap.
* **H-T5-3 SUPPORTED.** Closed true error ×3.56 over eight generations, internal loss ×0.96;
  closed worse than open at the end on 98.75%. The internal loss of the closed loop is *lower* than
  the open port's (0.121 vs 0.146): the drifting loop looks healthier to itself.
* **H-T5-4 SUPPORTED.** Cap 0.1: interleaved replay succeeds on 83.75%; blocked 2.5% (forgets A,
  median 1.40); single capped step misses (B 0.236); single uncapped step diverges.
* Thin margins kept in view: H2-b 0.824, H2-d 0.825, H4-a 0.8375 against 0.80; H3-f 0.78 against
  ≤ 0.80.

## Failure walls (kept, not removed)

* **WALL-T5 — `ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`.** The same calibrated learner
  that stays inside the tube under gentle drift (98.75%) leaves it on 100% of seeds when correlated
  +0.8 jumps arrive at stages 5–7 (median online error 0.77–0.80 against radius 0.25), after a clean
  five-stage prefix on 98.75%. The online monitor refutes; the clean log never certified. It
  recovers once the jumps stop: the wall is drift faster than the tube admits.
* **Proof-side walls.** `dualTimescale_frozen_plasticity_wall` and `dualTimescale_runaway_escape_wall`
  are conjuncts of the sandwich, not footnotes; the `验 ⊭` instance (`synthetic_prefix_monitor_passes_closed_echo`)
  and the `独 ⊭` instance (`learning_persistence_leaves_value_open`) are stated and proved, not assumed away.
* **Uncompiled.** No `lean`/`lake` ran in this track (EXACT_LEAN=0). Residual elaboration risks
  for Phase 2 to watch: `rfl` for the echo-prefix equality, `decide` through `show` on
  `GenuineAcquisition`, and `.2` projections through `let`-typed HA1/NCD statements (the pattern
  HA1's own master theorem already uses).

## For whoever joins this next

The neighbours not yet called here: `RobustInternalModelStability.NonlinearISSTracking` (a
nonlinear ISS version of the sandwich would replace the scalar `plasticityErrorOrbit`) and
`GenerativeViability` (reserve-coupled reading could give the `幻` drain a reserve form). Only
their declaration outlines were read; neither is imported, which keeps this module's build small.
