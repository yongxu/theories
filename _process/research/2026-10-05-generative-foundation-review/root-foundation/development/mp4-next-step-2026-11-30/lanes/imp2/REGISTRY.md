# MP4 imp2 registry text

## Package table row

```markdown
| L1 | [`Becoming.InternalModelSufficiency`](Becoming/InternalModelSufficiency.lean) | holding by a model on the frozen orbit (L1 through `Becoming.InternalModel`, `Becoming.Change`, `Becoming.Onward` and `Becoming.Likeness`): from a matching sensor and world, a model that commutes with the world step and keeps the next sensor at the target along the reached frozen orbit gives holding and world decoding from zero (`holds_of_model_along`). From step one the same hypotheses suffice for every blanket (`holds_of_model_from_one`). Conversely, if the blanket detects the world, both regulator parts have decidable equality and their lists cover every step `1 + n` with `n ≤ is.length * as.length`, holding from one gives a matching sensor and modelled world at one and both orbit equations (`held_iff_model_from_one`). If two detecting blankets have equal regulator steps, the initial regulator parts and sensors agree, and both courses hold the same value, every frozen return recurs in both worlds at every further offset (`both_worlds_return_from_common_start`). Total decoding for every held, detecting blanket with decidable regulator equality is equivalent to total extension of each single-valued orbit reading on every decidable-equality state type for every world type (`held_extension_iff_orbit_extension`), and each principle implies LPO. On `Option Nat` states, extension for `Bool` readings gives LLPO and for `Nat` readings gives LPO (`llpo_of_bool_orbit_extension`, `lpo_of_nat_orbit_extension`). With decidable state equality and orbit membership decided as data at each state, search extends any single-valued reading (`orbitDecoder_reads`). Walls isolate both step equations and both initial matches (`Walls.sensor_equation_needed`, `Walls.world_equation_needed`, `Walls.initial_matches_needed`). The converse from propositional LPO, robustness under perturbations and the linear, structurally stable theorem remain open here |
```

## Region note

From a matching sensor and world, a model that commutes with the world step and keeps the next sensor fixed on the reached frozen orbit gives holding and decodes the world from step zero (row MP4 imp2, 03)

## Mathlib checker scope

This lane contains one core module and has no Mathlib-side file.

## Stale module text

### experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/InternalModel.lean

Old

```text
**Not proved here.** The sufficiency half of the principle; robustness under perturbation of the
law; a model as a function on the regulator's states where the regulator is not listed (the
relation is single-valued on the reached orbit; where the regulator is listed and equality is
decided, `listedModel` is a function with no choice; for an unlisted regulator the module
constructs no function in general, since a search needs a bound on the step at which each state is
first reached, which listing supplies, though for a particular law one may be given by hand, as
`Ramp`'s internal part is); linear systems.
```

New

```text
This module derives the frozen run from holding. Under holding and detection, with decidable
regulator equality and the two parts listed on the required window, its listed decoder gives
the world at every step from one. For a matching sensor and world at the start, `Becoming.InternalModelSufficiency` derives holding
and decoding from the world and sensory equations on the reached frozen orbit. With detection,
decidable equality of both regulator parts and lists covering steps `1 + n` for
`n ≤ is.length * as.length`, holding from one is equivalent to matching the sensor and
modelled world at one and satisfying both equations along the frozen orbit from one.
With decidable state equality, an orbit-membership decision as data at each state also
suffices to extend any single-valued orbit reading by search. Asking for a total decoder
for every held, detecting blanket with decidable regulator equality implies LPO.
Robustness under perturbations and the linear theorem remain outside these orbit results.
```

### experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RequisiteVariety.lean

Old

```text
Sufficiency, robustness and linear systems are not proved
there either.
```

New

```text
Those results derive consequences of holding. In `Becoming.InternalModelSufficiency`,
a model matching the initial world, with the sensor initially at the target, gives holding
and world decoding if the model commutes with the world step and keeps the next sensor at
the target along the reached frozen orbit. Robust regulation under perturbations and the
linear theorem remain outside these results.
```
