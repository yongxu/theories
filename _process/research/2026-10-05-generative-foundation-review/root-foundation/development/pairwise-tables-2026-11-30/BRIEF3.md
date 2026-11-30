# Row SX, further round: exposedness from irredundancy, and the presentation-free theorem

Read `BRIEF.md` in this folder first: what the project is doing, why row SX exists, and the rules
every lane follows (write only in your lane folder; compile only with the wrapper `leanc.sh`, one
run at a time; never build, never call `lake` yourself, never touch git or `.lake`; namespace
`LayerJoins`; house style; a doc comment says what is proved and its premises; an unfolding is
called "a recognition"; no theorem that only conjoins earlier ones; prefer a CALL to a second
proof; report exact statements, `#print axioms`, where anything stops). Those rules hold here.

Round 1 of the row is built, read and handed to a train: `PairwiseTables.lean` (the finite
statement) and `GeneratedCones.lean` (the bridge), final sources in
`/Users/ren/theories/tmp/simplex-compat-2026-11-30/final/LayerJoins/`, object files in `lib/`.
Read both before writing; do not edit them. Their theorem has a premise `ExposedAt x` that had to
be supplied. Ren said: "Yes, derive it" — remove that premise by deriving exposedness from
irredundant generating points. That derivation is Farkas' lemma for finitely generated cones.
Mathlib (this revision) has Farkas only for closed cones in topological vector spaces
(`ProperCone.hyperplane_separation_point`) and does not prove that finitely generated cones are
dual-closed (`Mathlib/Geometry/Convex/Cone/DualFinite.lean` states the notion only). So it is
proved here directly, for finite families, by induction on the number of points, with no topology.

Do not claim anything about cones that are not finitely generated or about infinite dimension.

## Lane F — `F-separation/LayerJoins/FiniteSeparation.lean`

Imports: `LayerJoins.PairwiseTables` (for `PosAt`, `ExposedAt`) and Mathlib.
Setting: `V` a real vector space, `ι` a type (finite where stated), `x : ι → V`.

Definitions (exact names; lane G imports them):
- `InCone x b : Prop := ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • x i` (needs `[Fintype ι]`).
- `Irredundant x : Prop := ∀ k, ¬ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ c k = 0 ∧ x k = ∑ i, c i • x i`
  (no point is a nonnegative combination of the others).

Targets:
1. `finite_farkas [Fintype ι] (x : ι → V) (b : V) :
   InCone x b ∨ ∃ ψ : V →ₗ[ℝ] ℝ, (∀ i, 0 ≤ ψ (x i)) ∧ ψ b < 0` (headline).
   The mathematics, by induction on the number of points (prove it for families indexed by
   `Fin n` for every `n`, or for every `Finset`, then transfer; choose what keeps it simplest):
   - No points: the cone is `{0}`. If `b = 0` it is in the cone; otherwise some functional is
     nonzero at `b` (over a field the dual separates points: look up the Mathlib name, e.g.
     `Module.forall_dual_apply_eq_zero_iff` or `LinearMap.exists_extend` on the span of `b`), and
     it or its negative is negative at `b`.
   - Step: given points `y_1 … y_n, z` and `b`. By induction on `y_1 … y_n` and `b`: either `b` is
     in their cone (done), or there is `ψ` with `ψ (y_i) ≥ 0` and `ψ b < 0`. If `ψ z ≥ 0`, `ψ`
     works. Otherwise `ψ z < 0`. Put `λ_i := -ψ (y_i) / ψ z ≥ 0`, `y_i' := y_i + λ_i • z` (so
     `ψ (y_i') = 0`), `μ := ψ b / ψ z > 0`, `b' := b - μ • z` (so `ψ b' = 0`). By induction on the
     `y_i'` and `b'`: either `b' = Σ c_i • y_i'` with `c ≥ 0`, and then
     `b = Σ c_i • y_i + (μ + Σ c_i λ_i) • z` is in the cone of all the points; or there is `φ`
     with `φ (y_i') ≥ 0` and `φ b' < 0`, and then `ψ' := φ - (φ z / ψ z) • ψ` has `ψ' z = 0`,
     `ψ' (y_i) = φ (y_i') ≥ 0` and `ψ' b = φ b' < 0`.
   Note the induction hypothesis is used twice at the same number of points with DIFFERENT
   families (`y` and `y'`) and targets (`b` and `b'`): state it for all families and all targets.
2. `not_inCone_of_separated [Fintype ι]`: the two alternatives exclude each other (if `ψ` is
   nonnegative at the points and negative at `b` then `¬ InCone x b`).
3. `exposedAt_of_irredundant [Fintype ι] (u : V →ₗ[ℝ] ℝ) (hu : ∀ i, u (x i) = 1)
   (hirr : Irredundant x) : ExposedAt x`. For each `k`, apply `finite_farkas` to the family of the
   other points (indexed by `{j // j ≠ k}` or a `Finset.erase`) and the target `x k`; the
   separating `ψ` gives the exposing functional `ψ - ψ (x k) • u`.
4. `irredundant_of_exposedAt [Fintype ι] (u) (hu) (hexp : ExposedAt x) : Irredundant x`, and
   `exposedAt_iff_irredundant [Fintype ι] (u) (hu) : ExposedAt x ↔ Irredundant x`.
5. Pruning: `exists_irredundant_subfamily [Fintype ι] (x : ι → V) (u) (hu : ∀ i, u (x i) = 1) :
   ∃ s : Finset ι, Irredundant (fun i : s => x i) ∧ ∀ b, InCone x b ↔ InCone (fun i : s => x i) b`.
   (Remove a redundant point; the cone is unchanged; induct on the number of points. A point equal
   to another is redundant, and removing one of two equal points can make the other irredundant,
   so remove one point at a time.)
Fails if: 1 needs any premise; or 3 needs more than `hu` and `hirr`.

When the file compiles, write its object file for lane G with exactly:
`/Users/ren/theories/tmp/simplex-compat-2026-11-30/leanc.sh -R /Users/ren/theories/tmp/simplex-compat-2026-11-30/F-separation /Users/ren/theories/tmp/simplex-compat-2026-11-30/F-separation/LayerJoins/FiniteSeparation.lean -o /Users/ren/theories/tmp/simplex-compat-2026-11-30/lib/LayerJoins/FiniteSeparation.olean`

## Lane G — `G-finitely-generated/LayerJoins/FinitelyGeneratedCones.lean`

Imports: `LayerJoins.GeneratedCones` (object file in `lib/`), `LayerJoins.FiniteSeparation`
(lane F; its object file appears in `lib/` when lane F is done — until then write against the
definitions and statements above, which are fixed, using a scratch file with local copies in
another namespace for whatever you can compile, as lane B did; the final file has no local copies).
Known: `GeneratedBy`, `all_pairs_joint_iff_linearIndependent`, `exists_classical_equiv`,
`all_pairs_joint_of_classical_equiv`, `generatedBaseNormSpace`, the square (`GeneratedCones.lean`);
`BaseNormSpace`, `Effect`, `JointEffectCompatible`, `classicalBaseNormSpace`; the repository's own
strict positivity premise as it appears in `strict_pos_not_implies_separated`
(`operational-space/OperationalSpace/Base.lean:539`): `∀ v, B.Pos v → v ≠ 0 → 0 < B.unit v`.

Definitions:
- `FinitelyGenerated (B : BaseNormSpace V) : Prop := ∃ (n : ℕ) (v : Fin n → V),
  ∀ w, B.Pos w ↔ ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ w = ∑ i, c i • v i`.
- `StrictUnit (B : BaseNormSpace V) : Prop := ∀ w, B.Pos w → w ≠ 0 → 0 < B.unit w`.

Targets:
1. `exists_exposed_presentation (hfg : FinitelyGenerated B) (hsu : StrictUnit B) :
   ∃ (m : ℕ) (x : Fin m → V), GeneratedBy B x ∧ ExposedAt x`. (Drop the zero generating vectors,
   divide each of the others by its unit, prune with lane F's `exists_irredundant_subfamily`,
   reindex by `Fin m`, and get exposedness from `exposedAt_of_irredundant` with `u := B.unit`.)
2. `all_pairs_joint_iff_classical_of_finitelyGenerated` (headline): for `hfg : FinitelyGenerated B`
   and `hsu : StrictUnit B`:
   `(∀ e f : Effect B, JointEffectCompatible B e f) ↔ ∃ (m : ℕ) (φ : V ≃ₗ[ℝ] (Fin m → ℝ)),
     (∀ v, B.Pos v ↔ (classicalBaseNormSpace (Fin m)).Pos (φ v)) ∧
     (∀ v, B.unit v = (classicalBaseNormSpace (Fin m)).unit (φ v))`.
   Forward: 1, then `all_pairs_joint_iff_linearIndependent` and `exists_classical_equiv`.
   Backward: `all_pairs_joint_of_classical_equiv` (which needs neither premise).
3. Sharpness of `StrictUnit`: a base-norm space on `ℝ × ℝ` (or `Fin 2 → ℝ`) whose cone is the
   closed quadrant and whose unit is the first coordinate: it is `FinitelyGenerated`, every pair of
   its effects has a joint table (its effects vanish on the second axis), and it is NOT carried
   onto any finite classical model by a linear equivalence preserving cone and unit
   (`strictUnit_needed`, one witness statement). If any part is false as stated, report what is
   true; do not force it.
4. The square again, now with nothing supplied: `squareBaseNormSpace` is `FinitelyGenerated` with
   `StrictUnit`, so by 2 it is carried onto no finite classical model
   (`square_not_classical_equiv`), a call of 2 and the landed-on-branch
   `square_has_incompatible_pair`.
5. The classical model satisfies both premises (`classical_finitelyGenerated`,
   `classical_strictUnit`) for `Fin n`, so 2 applies to it.
Fails if: 1 needs a premise beyond `hfg` and `hsu`; or 2's forward direction cannot be made
presentation-free.
