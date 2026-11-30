# MP4 imp2 · Internal-model sufficiency

From a start matching the sensor and modelled world, the two step equations on the reached frozen orbit suffice for holding and world decoding from step zero. For a detecting blanket with decidable regulator equality and both parts listed over the finite window, holding from one is equivalent to matching the sensor and world at one and satisfying those equations along the orbit from one. Two detecting blankets with equal regulator step functions, equal initial regulator parts and sensors, and courses holding the same value share each frozen return in both worlds at every further offset. Universal total decoding of held, detecting blankets with decidable regulator equality is equivalent to universal extension of single-valued orbit readings on decidable-equality state types, and each principle gives LPO and LLPO. On `Option Nat` states, Boolean-valued readings alone suffice for LLPO, and `Nat` readings suffice for full LPO.

## Theorems

Names are relative to `Becoming.InternalModelSufficiency`. Unqualified local calls refer to rows in this table.

| Theorem | Statement | Proof calls |
|---|---|---|
| `holds_of_model_along` | Given the two initial matches and both equations on the frozen orbit, the sensor holds and the world decodes at every step from zero. | `InternalModel.step_agentParts`, `Blanket.congr3`, induction |
| `holds_of_model` | The same conclusion holds when both equations are supplied for all regulator parts. | `holds_of_model_along` |
| `follower_holds_and_decodes` | The aligned Follower holds false, with world true at three and false at four. | `holds_of_model`, `InternalModel.Follower.xorB_self`, computation |
| `Walls.sensor_equation_needed` | With a matching start, constant true model, and identity world step, the model commutes everywhere and the sensor leaves false at one, refuting `HeldAt`. | Computation, `Bool.noConfusion` |
| `Walls.world_equation_needed` | With a matching start, constant false model, and flipping world, the model keeps the sensor equation everywhere but fails to commute at the start. The actual sensor leaves false at two, refuting `HeldAt`. | Computation, `Bool.noConfusion` |
| `Walls.initial_matches_needed` | Both equations hold everywhere for the false model on the latch. Changing either initial match alone makes the sensor true at one. | Computation |
| `holds_of_model_from_one` | For every blanket, a sensor and world match at one and both equations on the frozen orbit imply holding and decoding by that same model at every step from one. | `holds_of_model_along`, `InternalModel.course_one_add`, `Law.orbit_add` |
| `held_iff_model_from_one` | With detection, decidable equality of the two regulator parts, and their listing on the window, holding is equivalent to matching the sensor and modelled world at one and satisfying both equations along the frozen orbit from one. | `InternalModel.listed_model_decodes`, `held_runs_frozen`, `course_one_add`, `Blanket.congr3`, `holds_of_model_from_one` |
| `frozen_eq_of_regulator_steps` | Equal internal and active step functions give equal frozen maps at the same sensor value, even across different world types. | Unfolding and equality substitution |
| `same_parts_at_one` | With those step functions equal, equal regulator parts and sensors at zero give equal regulator parts at one. | `InternalModel.step_agentParts`, `frozen_eq_of_regulator_steps` |
| `both_worlds_return` | If both blankets detect, both courses hold the same value, regulator steps agree, and parts agree at one, a frozen return from iterate `i` after `k` steps gives the same return in both worlds at every further offset. | `InternalModel.world_returns` twice, `frozen_eq_of_regulator_steps` |
| `both_worlds_return_from_common_start` | For two detecting blankets with equal regulator steps, equal initial regulator parts and sensors, and courses holding the same value, each frozen return gives that return in both worlds at every further offset. | `same_parts_at_one`, `both_worlds_return` |
| `orbitDecoder_reads` | With decidable state equality, orbit membership decided as data, and a single-valued reading, the search decoder agrees at every iterate. | `Onward.search` and its returned witness |
| `Hit.counter_spec` | At time `n` the counter is either `some n` or has stopped at `none` with evidence of a true bit. | Induction and Boolean case analysis |
| `Hit.visits_none_iff` | Starting at `some 0`, the counter reaches `none` exactly when the tested sequence contains a true bit. | `Hit.counter_spec` |
| `Hit.stopped_label` | Given extension at `Option Nat` and a fixed world type, an index labelling and a default value, some world value agrees with the label of the searched hit whenever the sequence has a true bit. | `Hit.visits_none_iff`, `Onward.search`, `Subtype.ext` |
| `llpo_of_bool_orbit_extension` | Extension at `Option Nat` states and `Bool` worlds implies LLPO. | `Hit.stopped_label`, `Onward.search`, `Pulse.even_even`, `Pulse.even_odd`, `Clear.false_of_not` |
| `lpo_of_nat_orbit_extension` | Extension at `Option Nat` states and `Nat` worlds implies full LPO. | `Hit.stopped_label`, `Onward.search`, `Clear.cases`, `Clear.false_of_not`, `Clear.not_both` |
| `lpo_of_orbit_extension` | Universal extension of single-valued orbit readings with decidable state equality implies LPO. | `membershipOfDecoder`, `Hit.visits_none_iff`, `Clear.false_of_not`, `Subtype.ext` |
| `OrbitBlanket.detects` | For any orbit on a type with decidable equality, equal blanket histories in its visited-state construction imply equal initial worlds, for every pair of configurations. | `RequisiteVariety.detects_of_apart`, `mark_apart`, `Subtype.ext` |
| `OrbitBlanket.course_at` | At step `1 + k` from the constructed start, the sensor is `none`, the active part is iterate `k`, and the world is that iterate with its visit proof. | `RequisiteVariety.mark_self`, induction |
| `OrbitBlanket.held` | The constructed course holds `none` from step one. | `InternalModel.course_one_add`, `OrbitBlanket.course_at` |
| `OrbitBlanket.frozen_reading_iff` | MP2’s frozen reading relates `((), a)` to `e` exactly when some iterate equals `a` and its visited-state reading equals `e`. | `InternalModel.held_runs_frozen`, `OrbitBlanket.held`, `OrbitBlanket.course_at` |
| `held_extension_iff_orbit_extension` | Total decoding for every held, detecting blanket with decidable regulator equality is equivalent to total extension for every single-valued orbit reading with decidable state equality. | `OrbitBlanket.detects`, `held`, `frozen_reading_iff`, `membershipOfDecoder`, `orbitDecoder_reads`, `InternalModel.world_of_frozen` |
| `lpo_of_held_extension` | Universal total decoding under those blanket premises implies LPO. | `held_extension_iff_orbit_extension`, `lpo_of_orbit_extension` |
| `llpo_of_orbit_extension` | Universal extension of single-valued orbit readings on decidable-equality state types gives LLPO. | `lpo_of_orbit_extension`, `LLPO.of_lpo` |
| `llpo_of_held_extension` | Universal total decoding of held, detecting blankets with decidable regulator equality gives LLPO. | `lpo_of_held_extension`, `LLPO.of_lpo` |

## Last guarded build

**Passed** with exit 0, `unclean: []`, `with_axioms: {}`, 27 theorems, 41 audited declarations, and empty stderr. [Build verdict](build.json)

Module SHA-256: `5555ffcfd1be2bd1f8b0a071fcfd94cd65f923267b996a17f71bc4cc55093529`. [Lean module](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/InternalModelSufficiency.lean)

## Frozen targets

1. **Proved.** Both the reached-orbit and all-states forms give the conclusions from step zero. The named Follower theorem applies sufficiency and checks that the world is true at step three and false at step four.
2. **Proved.** Separate witnesses isolate each step equation and each initial match. Both step-equation walls explicitly refute `HeldAt`. The noncommuting witness keeps the sensor at one and leaves at two.
3. **Proved for any detecting blanket with a listed regulator and decidable regulator equality.** The lists cover the actual course at steps `1 + n` for `n ≤ is.length * as.length`. Forward, the listed decoder at successive iterates gives the world equation even when the world step depends on sensing and action. Reverse, for every blanket, matching the sensor and world at one and satisfying both orbit equations gives holding and later decoding by the supplied model.
4. **Proved from a common start.** `both_worlds_return_from_common_start` derives equality of regulator parts at one from equality of the initial regulator parts and sensor. Given identical regulator steps, detection in both blankets, and holding of the same value in both courses, a return from frozen iterate `i` after `k` steps is a return in both worlds after `k` steps from every course time `1 + (i + n)`.
5. **Proved for full LPO and strengthened to fixed world types.** The original universal proof uses world values carrying a visit proof. For the plain type `Nat`, a reached stop records an index where the bit is true. Testing the bit at the index returned by the total decoder decides whether a hit occurred. A Boolean world also suffices for LLPO: with at most one hit, the bit at the stop fixes its parity whenever a hit exists.
6. **Proved and pushed further.** The construction realizes the visited-state reading of *every* decidable-equality orbit as MP2’s `FrozenReading` on a held, detecting blanket. This gives the equivalence of the two universal extension principles.
7. **Proved.** Given a membership decision for each state, the decoder searches for a visiting step on a positive decision and uses the step-zero reading elsewhere. Single-valuedness makes the result independent of which visit the search finds.

## Existing stock

`InternalModel` supplied frozen runs under holding, world returns under detection, and the listed decoder. `RequisiteVariety` supplied the sensor comparison with injective columns and the resulting detection criterion. `Change` supplied `Becoming.LPO`, `Likeness.lean` supplied `Becoming.LLPO` and `LLPO.of_lpo`, and `Flow` supplied the two parity computations. `Onward.search` supplied axiom-free search for a visiting step or a true bit with a known existence proof.

## What stays open

Whether propositional LPO implies universal total extension is neither proved nor refuted here. The search decoder takes a membership decision in `Type`. The proof for Boolean worlds alone establishes LLPO and leaves open whether that restriction implies full LPO. The regulation equivalence concerns exact deterministic steps. Robustness under perturbations and Francis and Wonham’s linear, structurally stable theorem remain outside the result.
