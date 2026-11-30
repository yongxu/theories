# Row MP10: how a system comes to carry the internal model

You are the implementer of one Lean lane (Lean 4 with Mathlib). An independent reader will read your statements afterwards. Work only in `/Users/ren/theories/tmp/mp10-2026-12-01/`, writing the new file `lane/LearnedInternalModel.lean` (namespace `Becoming.LearnedInternalModel`).

## What we are doing

This repository proves its claims in Lean; a telling says only what is proved, with its premises. Two modules come before yours (read both; importable as `import RobustInternalModel`, which imports `LinearInternalModel`):
- `base/LinearInternalModel.lean` (namespace `Becoming.LinearInternalModel`): `Generates`, `cyclicSpan`, `ObservableOnOrbit`, `signalShift` (the shift on `ℕ → U`), `signalShift_pow_apply`, `signalShift_generates_at`, `Generates.polynomial_output`, `mem_cyclicSpan_iff`, `aeval_cyclic_restrict_eq_zero_iff`, `not_observable_iff_shift_witness`.
- `base/RobustInternalModel.lean` (namespace `Becoming.RobustInternalModel`): a loop `Loop`, `Regulates`, `Nonresonant`, `CarriesInternalModel F G S` (`σ ∘ₗ S = F ∘ₗ σ + G ∘ₗ N` forces `N = 0`), `regulates_all_iff_carries`, `CarriesInternalModel.pullback`, `companionStep`, `companionInput`, `companion_carries`, `monic_aeval_apply`.

That work proved that regulation under every way the world enters is the same as the controller *carrying the model*, and stopped at how a system comes to carry it. The owner of the project asked for that to be advanced. Your lane proves two answers in the form in reach: the model can be **grown** (a part that copies the world's motion, driven by the system's own error, added to whatever else it has), and the copy can be **learned** from a finite record of what is met, provided there is a bound on how large the world's motion is; and a wall shows that without a bound no finite record certifies anything.

## The mathematics (argued on paper; you check it in Lean)

Write `σ := signalShift 𝕜 U` and, for `o : ℕ → U` and `p : 𝕜[X]`, `p ⋆ o := aeval σ p o`, so `(p ⋆ o) t = ∑ i, p.coeff i • o (t + i)`.

**(a) Growing the model.** Let `(M, N₀)` on `Z` carry the model of `S` (`CarriesInternalModel M N₀ S`) and `(F, G)` on `V` be any controller. For any linear `H : Z →ₗ[𝕜] V`, the augmented controller on `Z × V` with step `(z, v) ↦ (M z, F v + H z)` and input `y ↦ (N₀ y, G y)` carries the model: apply `CarriesInternalModel.pullback` with `τ := LinearMap.fst`. In particular with `(M, N₀)` the companion copy of a monic `b` of positive degree with `aeval S b = 0` (`companion_carries`). The output map of the augmented controller is arbitrary (carrying does not involve it).

**(b) A finite check certifies an annihilator, within a bound.** Suppose some monic `a` with `a.natDegree ≤ d` has `a ⋆ o = 0`.
- *Zero start.* If `a` is monic of degree `k`, `a ⋆ r = 0`, and `r t = 0` for all `t < k`, then `r = 0` (strong induction: `r (t + k) = -∑ i < k, a.coeff i • r (t + i)`).
- *The check.* For a monic `b` with `b.natDegree ≤ d`: if `(b ⋆ o) t = 0` for every `t < d`, then `b ⋆ o = 0`. (`r := b ⋆ o` has `a ⋆ r = b ⋆ (a ⋆ o) = 0`, since polynomials in `σ` commute, and `r t = 0` for `t < k ≤ d`.)
- *The check reads only the first `2d` samples.* If `o t = o' t` for all `t < 2 * d` and `b.natDegree ≤ d`, then `(b ⋆ o) t = (b ⋆ o') t` for all `t < d`.
- *Existence.* Under the same premise `a` itself passes the check. (Optional, if cheap: a monic passing the check of least degree exists, by `Nat.find`.)

**(c) The wall: without a bound, no finite record certifies.** For every monic `b` and every `N`, the sequence `o : ℕ → 𝕜` that is `1` at `N + b.natDegree` and `0` elsewhere has `(b ⋆ o) t = 0` for all `t < N` and `b ⋆ o ≠ 0`. So for every `N`, passing the check on the first `N + natDegree b` samples does not give `b ⋆ o = 0`.

**(d) From the signal to the world.** Let `o t := Γ ((S ^ t) w)`.
- For every `p`: `p ⋆ o = fun t => Γ ((S ^ t) (aeval S p w))` (this is `signalShift_generates_at` with `Generates.polynomial_output`, as in `signalController_aeval_start`).
- If `ObservableOnOrbit S Γ w`: `p ⋆ o = 0 ↔ aeval S p w = 0`.
- If moreover `cyclicSpan S w = ⊤` (the world shows all of itself from its start): `p ⋆ o = 0 ↔ aeval S p = 0` (from `aeval_cyclic_restrict_eq_zero_iff` or directly: `p(S)` kills every `S^t w`, hence the span).
- If `W` is finite-dimensional with `Module.finrank 𝕜 W ≤ d`, the minimal polynomial of `S` is monic of degree `≤ d` and kills `o`, which supplies the bound of (b).

**(e) Learned from a finite record.** Put (b) and (d) together, then (a): if the excited span is observable and is all of `W`, some monic of degree `≤ d` kills `o` (for instance `finrank W ≤ d`), and a monic `b` with `0 < b.natDegree ≤ d` passes the check on the first `2d` samples of `o`, then `aeval S b = 0`, so the companion copy of `b` carries the model of `S`, and so does any controller augmented by it as in (a). With a loop that is nonresonant with `S`, such a controller regulates every coupling (`regulates_all_iff_carries`). State the chain as one theorem in the form you find cleanest, and the regulation corollary separately.

**(f) Optional: the copy that the record determines is the least one.** If `b₀` is monic of least degree with `b₀ ⋆ o = 0`, then every `p` with `p ⋆ o = 0` is a multiple of `b₀` (`b₀` generates the annihilator ideal of `o`, a principal ideal of `𝕜[X]`). Drop if it costs more than about half an hour.

## Targets

- **G1** (a): the augmentation as definitions (`augmentStep`, `augmentInput` or a better name) and `augment_carries`; the companion corollary.
- **G2** (b): the zero-start lemma, the check theorem, the `2d`-samples lemma, existence; optional least degree.
- **G3** (c): the wall, as one theorem.
- **G4** (d): the four statements.
- **G5** (e): the chain theorem and the regulation corollary.
- **G6** optional: (f).

A module header (`/-! … -/`) that says what the file proves and what it does not: it does not prove that a system finds the bound `d`, that the loop with the augmented controller is nonresonant (no synthesis), anything about noise or stability, or anything in continuous time. Each declaration gets a docstring in plain English saying what it proves and under which premises; no "we"; no sentence stronger than its statement.

## Rules

- No `sorry`, no `axiom`, no `native_decide`, no `set_option` that weakens checking, no `private` declarations. Only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Warnings are errors. Import `RobustInternalModel` and specific `Mathlib.…` modules if needed (not `import Mathlib`). Lines at most 100 characters.
- If a statement above is false or needs a further premise, prove the nearest true statement and report exactly what changed and why; never weaken silently.

## How to build (this machine is shared and loaded)

- Edit only under `/Users/ren/theories/tmp/mp10-2026-12-01/lane/`. Scratch files go there too; delete them when done.
- `./build.sh l` compiles `lane/LearnedInternalModel.lean` (it finds the two earlier modules in `base/`); `./build.sh l Scratch.lean` a scratch file; `./build.sh l --audit` at the end prints the module's axioms. One build at a time.
- Never run `lake` in any form, and do not run `lean` except through `build.sh`. Do not touch anything outside this folder. Do not use git.
- Mathlib sources, read-only: `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/.lake/packages/mathlib/Mathlib/`.

## Hand back

Write `lane/REPORT.md` and give the same as your final answer: each declaration with its full statement and one line on its proof; G1–G6 each as proved as stated / proved differently (exactly how) / not proved (where it stopped and why); the output of the last `./build.sh l --audit` and the declaration count; doubts.
