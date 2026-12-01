# Row LJ, further round: pairwise compatibility and the diagonal effects

Read `BRIEF.md` in this folder first for what the project is doing, why row LJ exists, and the rules
every lane follows (write only in your lane folder; compile only your own files with the wrapper,
one run at a time; never build, never touch git or `.lake`; house style; prefer a CALL to a second
proof; report exact statements, `#print axioms`, and where anything stops). Those rules hold here.

Ren's word for this round: "Yes, prove it", to the offer "the next join: all pairs of effects are
compatible exactly where a model is classical". What is in reach is the form inside the operator
model, relative to the computational basis. The general statement on a base-norm space (all pairs
compatible exactly where the state space is a simplex) is NOT attempted; do not claim it.

## What exists (read these files; they are the landed-on-branch versions)

- `B-sharp/LayerJoins/SharpCompatibility.lean`: `sharp_effect_joint_iff_commute_all` (a Hermitian
  idempotent `P` and ANY `e : Effect (quantumBaseNormSpace n)` have a joint table iff
  `P * rieszHerm e.form = rieszHerm e.form * P`), `sharp_effect_joint_iff_commute`,
  `sharp_isPosSemidef`, `sharp_one_sub_isPosSemidef`, `effect_eq_effectOfMatrix`,
  `rieszHerm_effect_isPosSemidef`, `one_sub_rieszHerm_effect_isPosSemidef`, `traceForm`.
- `D-diagonal/LayerJoins/DiagonalImage.lean`: `basisProj i`, `diagonal_iff_classical`,
  `commutes_with_diagonals_iff_classical` (for a `DensityState`).
- Landed: `OperationalSpace.JointEffectCompatible`, `jointEffectCompatible_symm`, `effectOfMatrix`,
  `rieszHerm` and lemmas (`operational-space/OperationalSpace/Models/QuantumL3.lean`),
  `IsPosSemidef.diagonal` and the rest of the stock in
  `quantum-operator-layer/QuantumOperatorLayer/QuantumOperatorBase.lean`, the Pauli projectors
  `projZ0`, `projXPlus` and matrices `pauliX`, `pauliZ` (find where they are defined).

## Your folder and how to compile

Lane folder: `tmp/layer-joins-2026-11-30/E-families/LayerJoins/`. It already holds a COPY of
`DiagonalImage.lean` for you to edit (target 0) and you create `ClassicalFamilies.lean` there.
Wrapper: `/Users/ren/theories/tmp/layer-joins-2026-11-30/leanc.sh FILE [args]` (pinned toolchain,
shared queue, and the round's scratch library `lib/` on the search path; `lib/` already holds
`LayerJoins/SharpCompatibility.olean`).

- After editing `DiagonalImage.lean`, compile it INTO the scratch library so your new file can
  import it:
  `leanc.sh -R /Users/ren/theories/tmp/layer-joins-2026-11-30/E-families /Users/ren/theories/tmp/layer-joins-2026-11-30/E-families/LayerJoins/DiagonalImage.lean -o /Users/ren/theories/tmp/layer-joins-2026-11-30/lib/LayerJoins/DiagonalImage.olean`
- Then compile the new file plainly:
  `leanc.sh /Users/ren/theories/tmp/layer-joins-2026-11-30/E-families/LayerJoins/ClassicalFamilies.lean`

Do not edit the files under `B-sharp/` or `D-diagonal/`.

## Targets

0. In your copy of `DiagonalImage.lean` (rule 9 of the board: generalize below, not beside): add the
   matrix-level lemma `commute_basisProj_iff_offDiag_zero`: for any `M : Matrix U U ℂ`,
   `(∀ i, M * basisProj i = basisProj i * M) ↔ ∀ i j, i ≠ j → M i j = 0`; and make
   `commutes_with_diagonals_iff_classical` a call of it (its statement unchanged). No other
   statement of that file changes.

In `ClassicalFamilies.lean` (imports `LayerJoins.SharpCompatibility`, `LayerJoins.DiagonalImage`):

1. `basisEffect i : Effect (quantumBaseNormSpace n)`: the effect of `basisProj i` (a Hermitian
   idempotent; use `sharp_isPosSemidef` / `sharp_one_sub_isPosSemidef`).
2. `IsDiagonalEffect e`: `∀ i j, i ≠ j → rieszHerm e.form i j = 0`.
3. `diagonal_effects_joint`: any two effects `e f` with `IsDiagonalEffect e` and `IsDiagonalEffect f`
   have a joint table. (Table: the four diagonal matrices with entries `e_i f_i`, `e_i (1 - f_i)`,
   `(1 - e_i) f_i`, `(1 - e_i)(1 - f_i)` where `e_i`, `f_i` are the real diagonal entries, each in
   `[0, 1]`; positivity by `IsPosSemidef.diagonal` or the form it has. Say how you got `0 ≤ e_i ≤ 1`.)
4. `joint_with_basis_iff_diagonal` (headline): for every effect `e`,
   `(∀ i, JointEffectCompatible (quantumBaseNormSpace n) (basisEffect i) e) ↔ IsDiagonalEffect e`.
   Its proof must go through `sharp_effect_joint_iff_commute_all` and target 0's lemma.
5. `family_with_basis_pairwise_iff_diagonal` (headline): for a family
   `F : Set (Effect (quantumBaseNormSpace n))` with every `basisEffect i ∈ F`:
   `(∀ e ∈ F, ∀ f ∈ F, JointEffectCompatible (quantumBaseNormSpace n) e f) ↔ ∀ e ∈ F, IsDiagonalEffect e`.
   (`basisEffect i` itself must be shown diagonal, or the statement handled so it is consistent.)
6. `all_pairs_joint_iff_subsingleton` (headline): for a finite index type `n`,
   `(∀ e f : Effect (quantumBaseNormSpace n), JointEffectCompatible (quantumBaseNormSpace n) e f) ↔ Subsingleton n`.
   Forward: with two distinct indices `i ≠ j`, exhibit a Hermitian idempotent that does not commute
   with `basisProj i` (for example the projector onto `(e_i + e_j)/√2`, entries `1/2` on the
   `{i, j}` block), and use `sharp_joint_iff_commute`. Backward: in a subsingleton index type every
   effect is diagonal; use 3.
7. `unsharp_joint_without_commuting` (sharpness of the sharpness premise): on `Fin 2`, two explicit
   effect matrices `E = (1/2)(1 + a X)`, `F = (1/2)(1 + a Z)` with `a = 1/2` (or another `a` with
   `0 < a` and `2 a² ≤ 1`) that have a joint table — `G(±,±) = (1/4)(1 ± a X ± a Z)`, each positive
   semidefinite — while `E * F ≠ F * E`. State it as an existence of two effects with
   `JointEffectCompatible` and non-commuting representing matrices.

Fails if: 4 needs more than `sharp_effect_joint_iff_commute_all` gives; or 7's table is not positive
(then report the largest `a` for which you could prove it, or that you could not).

What must NOT be claimed in any doc comment: that a base-norm space with all pairs compatible is
classical; that pairwise compatible families are commuting in general (7 refutes it); anything
about bases other than the computational one.

Report as in `BRIEF.md`: final statements copied from the files, last compiler output with
`#print axioms` for each headline (0, 3, 4, 5, 6, 7), which existing theorems each proof calls,
what holds narrower, where anything stops.
