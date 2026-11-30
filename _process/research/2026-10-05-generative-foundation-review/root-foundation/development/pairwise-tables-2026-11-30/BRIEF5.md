# Row SX, round 4: the quantum positive semidefinite cone

Read `BRIEF.md` in this folder for what the project is doing and the lane rules. They all hold here
with ONE change: you are a Codex lane, so you may read anything, but you write ONLY inside
`/Users/ren/theories/tmp/simplex-compat-2026-11-30/Q-quantum/` and the object files named below in
`/Users/ren/theories/tmp/simplex-compat-2026-11-30/lib/`. Do not touch git, `.lake`, or any file
outside those. Compile ONLY with `/Users/ren/theories/tmp/simplex-compat-2026-11-30/leanc.sh`, one run at a time,
in the foreground (a run may take minutes; the machine is shared and loaded). Never `lake build`,
never a test suite, gate or checker. If the wrapper says the Mathlib package is missing, stop and
report.

## What exists

Lean root L = `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`.

- Round 3 (object files in `lib/LayerJoins/`, final sources in `final3/LayerJoins/`):
  `DualClosed.lean` defines `PosFunctional`, `DualClosed`, `BoundedStates`, `IsAtom`, `AllPairs`;
  `ClosedCones.lean` proves the headline
  `all_pairs_joint_iff_classical_of_dualClosed [FiniteDimensional ℝ V] {B : BaseNormSpace V}
   (hdc : DualClosed B) (hbs : BoundedStates B) : AllPairs B ↔ ∃ (m : ℕ) (φ : V ≃ₗ[ℝ] (Fin m → ℝ)), …`
  and `exists_incompatible_pair_of_not_finitelyGenerated`. `DiscCone.lean` is a worked example of
  checking the two premises on a concrete space (`disc_dualClosed`, `disc_boundedStates`).
- The quantum model: `L/operational-space/OperationalSpace/Models/QuantumL3.lean`: `HermMat n :=
  selfAdjoint (Matrix n n ℂ)`, `quantumUnit`, `quantumBaseNormSpace n` (Pos = `IsPosSemidef X.1`,
  unit = real part of trace), `rieszHerm` (every real functional on `HermMat n` is `X ↦ re tr(A X)`
  for a Hermitian `A`: see `rieszHerm_eval`, `rieszHerm_psd_of_nonneg`, `rieszHerm_quantumUnit`).
- Row LJ, on main: `L/layer-joins/LayerJoins/ClassicalFamilies.lean` proves
  `all_pairs_joint_iff_subsingleton : (∀ e f : Effect (quantumBaseNormSpace n), JointEffectCompatible
   (quantumBaseNormSpace n) e f) ↔ Subsingleton n`.
  Its object file is not in `lib/`. If no built `LayerJoins/ClassicalFamilies.olean` is readable by
  the wrapper (look under L's `.lake` and `L/layer-joins/.lake`), write one with
  `leanc.sh -R L/layer-joins L/layer-joins/LayerJoins/ClassicalFamilies.lean -o
   /Users/ren/theories/tmp/simplex-compat-2026-11-30/lib/LayerJoins/ClassicalFamilies.olean`
  (and likewise for any `LayerJoins` module it imports that is missing from `lib/`).

## The lane: `Q-quantum/LayerJoins/QuantumCone.lean`

Imports: `LayerJoins.ClosedCones`, `LayerJoins.ClassicalFamilies` (and Mathlib as needed).
Namespace `LayerJoins`. `n` a `Fintype` with `DecidableEq`.

Targets:
1. `quantum_finiteDimensional : FiniteDimensional ℝ (HermMat n)` (an instance theorem is fine if
   Mathlib does not already give it; if it does, say which and skip).
2. `quantum_dualClosed : DualClosed (quantumBaseNormSpace n)`. Route: for each vector `v : n → ℂ`,
   `X ↦ re (star v ⬝ᵥ X.1 *ᵥ v)` is a real-linear positive functional; nonnegative at `w` for every
   `v` means `w.1` is positive semidefinite (Mathlib's `Matrix.PosSemidef` characterisation; `w` is
   already Hermitian).
3. `quantum_boundedStates : BoundedStates (quantumBaseNormSpace n)`. Route of your choice; one:
   write `φ X = re tr(A X)` with `A := rieszHerm φ` Hermitian, take `t` with `t • 1 - A` positive
   semidefinite (e.g. `t` ≥ every eigenvalue of `A`, or the sum of absolute values of its entries),
   and use `re tr(P ρ) ≥ 0` for positive semidefinite `P`, `ρ`.
4. Headline `quantum_classical_equiv_iff_subsingleton : (∃ (m : ℕ) (φ : HermMat n ≃ₗ[ℝ] (Fin m → ℝ)),
     (∀ v, (quantumBaseNormSpace n).Pos v ↔ (classicalBaseNormSpace (Fin m)).Pos (φ v)) ∧
     (∀ v, (quantumBaseNormSpace n).unit v = (classicalBaseNormSpace (Fin m)).unit (φ v))) ↔
     Subsingleton n`
   (copy the exact right-hand side shape from the round-3 headline): a CALL of the round-3 headline
   with 1–3 and of `all_pairs_joint_iff_subsingleton`.
5. If it is short, `quantum_has_incompatible_pair_of_nontrivial [Nontrivial n] : ∃ e f, ¬
   JointEffectCompatible …` is ALREADY a consequence of row LJ's theorem: do not add it.
   Optional, only if it comes cheaply (say so if you skip it): `quantum_not_finitelyGenerated
   [Nontrivial n] : ¬ FinitelyGenerated (quantumBaseNormSpace n)`. Do not force it.

Fails if: 2 or 3 needs a premise on `n` beyond `Fintype`/`DecidableEq`; or 4 cannot be a call.

House style as in BRIEF.md (strict scan): named, non-private declarations; no `lemma`, `sorry`,
`axiom`, `native_decide`, `opaque`, unnamed `instance`; doc comments say what is proved and its
premises; no line of a doc comment begins with the word "theorem"; end with `#print axioms` for 2,
3, 4. Report as plain text: file path, exact final statements, the last compiler output with the
`#print axioms` lines, which targets hold as written, anything that stops or contradicts this
brief, and which existing theorems each statement calls. When the file compiles, also write its
object file: `leanc.sh -R …/Q-quantum …/Q-quantum/LayerJoins/QuantumCone.lean -o
…/lib/LayerJoins/QuantumCone.olean`.
