# Row MP9, lane U: settle the universe clause of the observability equivalences in Lean

You are the implementer of one small Lean lane (Lean 4 with Mathlib). An independent reader will read your statements afterwards. Work only in `/Users/ren/theories/tmp/mp9-2026-12-01/`, on `lane-u/LinearInternalModel.lean`.

## What we are doing

This repository proves its claims in Lean; a telling says only what is proved, with its premises, and where a sentence is only argued the preferred repair is to prove it. `LinearInternalModel.lean` (read all of it first, about 640 lines) proves that observability on the excited span is exactly the premise the transfer of annihilators needs:

- `observable_iff_annihilators_transfer`, `observable_iff_finite_annihilators_transfer`, `observable_iff_finite_minpoly_annihilates`: with the controller's space `V` ranging over the universe of the output space `U`;
- `observable_iff_coordinate_annihilators_transfer`, `observable_iff_coordinate_minpoly_annihilates`: with the controller on `Fin n → 𝕜`, no universe clause;
- `generates_conj_iff`, `aeval_conj_apply`: transport along a linear equivalence.

Two things about universes are so far only argued on paper. The user has asked that they be proved.

## The mathematics (argued; you check it in Lean)

**A. The general-space forms fail for a controller space in a universe too small for the field.** For a nonzero vector `z` of a vector space over a field `𝕜`, the map `a ↦ a • z` is injective. So if `𝕜` is not `Small.{u}`, every `𝕜`-vector space `V : Type u` is a subsingleton. On a subsingleton `V` every controller's output is `0`. The exosystem of `observation_wall` (step `1 × 0` on `𝕜 × 𝕜`, readout the first coordinate, start `(1, 1)`) has the constant signal `1 ≠ 0` and is not observable, over every field. So for such a field no controller on a space in `Type u` generates that signal, the transfer condition "for every `V : Type u` …" holds vacuously, and observability fails: the equivalence is false at `Type u`. Fields that are not `Small.{u}` exist in `Type (u+1)`: for instance the field of fractions of a polynomial ring over `ℚ` in indeterminates indexed by a type that is not `Small.{u}` (Mathlib has `Ordinal.{u} : Type (u+1)` and `Cardinal.{u}` with lemmas that they are not small; search `not_small`), since the indeterminates embed in the field.

**B. They hold for every universe large enough to contain the field.** For `𝕜 : Type u𝕜` and any universe `v`, let `V` range over `Type (max u𝕜 v)`. The direction from observability holds for any `V`. For the other direction the coordinate form supplies, for the failing case, a controller on `Fin n → 𝕜`; `ULift.{v} (Fin n → 𝕜)` lives in `Type (max u𝕜 v)` and is linearly equivalent to it (`ULift.moduleEquiv`), and `generates_conj_iff`, `aeval_conj_apply` carry generation and annihilation across.

## Targets

Names are suggestions. The quantifiers and premises are the point.

- **U1** `subsingleton_of_not_small`: for a field `𝕜` with `¬ Small.{u} 𝕜` and `V : Type u` with `[AddCommGroup V] [Module 𝕜 V]`: `Subsingleton V`.
- **U2** `exists_field_not_small`: `∃ (𝕜 : Type (u+1)) (_ : Field 𝕜), ¬ Small.{u} 𝕜`. Any construction is fine; say which you used.
- **U3** the wall, for any field with `¬ Small.{u} 𝕜`, in the style of `observation_wall` (same `S`, `Γ`, `w`): `¬ ObservableOnOrbit S Γ w` and
  `∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V) (p : 𝕜[X]), Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0`.
  So the right-hand side of `observable_iff_annihilators_transfer` with `Type u` in place of the output space's universe holds while the left-hand side fails. Also state the same wall for the finite-dimensional form (add `[FiniteDimensional 𝕜 V]`); it follows from the first. And one closed statement with no hypothesis left open: `∃ (𝕜 : Type (u+1)) (_ : Field 𝕜), …` the wall for that field (from U2 and U3).
- **U4** the forms that hold, for `𝕜 : Type u𝕜` and an arbitrary universe `v`, `U` and `W` in any universes:
  - `ObservableOnOrbit S Γ w ↔ ∀ (V : Type (max u𝕜 v)) [AddCommGroup V] [Module 𝕜 V] (F) (K : V →ₗ[𝕜] U) (z) (p), Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0`;
  - the same with `[FiniteDimensional 𝕜 V]`;
  - the minimal-polynomial form with `[FiniteDimensional 𝕜 V]`.
  If Lean's universe unification makes `Type (max u𝕜 v)` awkward to state or to use, say exactly what you stated instead and why; do not silently state something weaker.
- Bring the prose to what is proved: the docstrings of the three `Type u` forms and of the coordinate forms may each gain one clause pointing to the wall and to U4; the header's first paragraph may gain one sentence. Do not write a sentence stronger than the statement beside it.

## Rules

- Every existing declaration of `base/LinearInternalModel.lean` keeps its statement byte for byte (name, binders, type, up to `:=`). Check: `python3 -B stmts.py < base/LinearInternalModel.lean > olean-u/a.txt; python3 -B stmts.py < lane-u/LinearInternalModel.lean > olean-u/b.txt; diff olean-u/a.txt olean-u/b.txt` may show only additions.
- No `sorry`, no `axiom`, no `native_decide`, no `set_option` that weakens checking, no `private` declarations. Only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Warnings are errors. You may add `import Mathlib.…` lines for specific modules (not `import Mathlib`). Lines at most 100 characters.
- Place the new material after the coordinate forms, before `not_finiteDimensional_signalSpace`, or in a section of its own at that place.

## How to build (this machine is shared and heavily loaded)

- Edit only under `/Users/ren/theories/tmp/mp9-2026-12-01/lane-u/`. Scratch files go in `lane-u/` too; delete them when done.
- `./build.sh u` compiles the main file (about 20 seconds); `./build.sh u Scratch.lean` a scratch file; `./build.sh u --audit` at the end prints the module's axioms.
- Another implementer shares the build lock (lane r). If `build.sh` says another build is running, wait a few seconds and call again.
- Never run `lake` in any form, and do not run `lean` except through `build.sh`. Do not touch anything under `experiments/`, `.lake/`, or outside this folder. Do not use git.
- Mathlib sources, read-only, for finding lemma names: `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/.lake/packages/mathlib/Mathlib/`. Likely places: `Mathlib/Logic/Small/` (`Small`, `small_of_injective`), `Mathlib/SetTheory/Ordinal/Basic.lean` or `Mathlib/SetTheory/Cardinal/` (`not_small_ordinal`, `Cardinal.not_small…`, `not_small_type`), `Mathlib/Algebra/MvPolynomial/` (`MvPolynomial.X_injective`), `Mathlib/RingTheory/Localization/FractionRing.lean` (`FractionRing`, `IsFractionRing.injective`), `Mathlib/Algebra/Module/ULift.lean` (`ULift.moduleEquiv`).

## What to hand back

Write `lane-u/REPORT.md` and give the same as your final answer:
1. Each new declaration with its full statement and one line on its proof.
2. For each of U1–U4: proved as stated / proved in a different form (exactly how) / not proved (where it stopped and why).
3. The outputs of the last `./build.sh u --audit` and of the statement diff.
4. Docstrings and header sentences changed, old and new.
5. Doubts: anything in the paper argument that turned out wrong, any premise added, any place where prose might say more than its statement.
