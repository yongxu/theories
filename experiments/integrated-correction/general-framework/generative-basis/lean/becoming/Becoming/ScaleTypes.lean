import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.UnreadStandings
import Becoming.ScoreRepresentation

/-!
# Scale types: which statements about numbers say something of what is measured (`Becoming.ScaleTypes`)

AI-written (row MP, lane measurement, 30 November 2026). `Init` and the core's own modules only,
with no axiom in any declaration.

**The question.** A number assigned to a thing is read with respect to a scale. Which statements
about the assigned numbers say something about the thing, and which only about the choice of
numbers? Measurement theory answers: a statement is meaningful when every admissible change of the
numbers keeps its truth, and the admissible changes form the scale's type (ordinal, interval,
ratio). Here the values are whole numbers, so each family of admissible changes is a family of maps
`Nat → Nat`. Each of the three families holds the identity and is closed under composition
(`OrdinalMove.id`/`comp`, `IntervalMove.id`/`comp`, `RatioMove.id`/`comp`): a monoid of maps, with
the two fields of row SY's `MapFamily`. None is a group. An ordinal move is undone at a value by
some ordinal move exactly where it fixes that value (`OrdinalMove.undone_iff`), so the only ordinal
move with an ordinal inverse is the identity (`OrdinalMove.inverse_iff`); interval and ratio moves
are ordinal moves, so the same holds of them. The successor is undone nowhere, in particular not at
`0` (`successor_not_undone`). Stevens's groups need values that can be moved back, such as the
rationals; they are not built here.

**What is proved.**
* The ladder. `RatioMove g → IntervalMove g → OrdinalMove g` (`RatioMove.interval`,
  `IntervalMove.ordinal`), so a statement meaningful at a wider family is meaningful at a narrower
  one (`Meaningful.of_wider`). Each inclusion is strict (`ladder_strict`): a comparison of
  differences is meaningful at the interval rung and not at the ordinal rung; a comparison of ratios
  is meaningful at the ratio rung and not at the interval rung; a value equation is not meaningful
  even at the ratio rung. The ordinal moves are exactly the strictly increasing maps
  (`ordinalMove_of_step`, `OrdinalMove.step`). The interval and ratio invariances use
  `UnreadStandings.le_scaled`; the ordinal ones use `UnreadStandings.lt_relabelled`.
* The firewall. A representation `φ` of an order `le` is a score with `le a b ↔ φ a ≤ φ b`.
  Ordinal moves keep representations (`represents_rescale`, stated as `Kernel.Modal.Closed`) and
  reflect them (`Represents.of_rescale`). Hence no premise about the order entails a statement that
  some ordinal move of a representation falsifies (`rescaled_not_entails`, by
  `Kernel.Modal.Closed.cannot_entail`). The same firewall is also a case of Firewall 2: with the
  ordinal move as the parameter, the law "`φ` moved by `g` represents `le s`" does not vary with `g`
  (`rescaled_paramIndep`, a `Kernel.Modal.ParamIndep` law), and the dynamics-indexed form
  `rescaled_not_entails_dep` is `Kernel.Modal.ParamIndep.cannot_entail_dep` at that law. Firewall 2
  is itself a case of `Kernel.Modal.Closed` (`paramIndep_iff_closed`). Whether every `ParamIndep`
  case is a measurement case is not settled here: its parameter is any type, while the moves are
  maps of the whole numbers.
* Meaningfulness is order-dependence (`meaningful_iff_order_closed`). On a listed carrier, a
  pointwise-extensional statement about scores is invariant under every ordinal move exactly when its
  truth is fixed by the order the score induces. The hard direction builds, for two scores `φ`, `ψ`
  inducing one order, the ordinal move `x ↦ x + max {ψ b : φ b ≤ x}` that takes `φ` to `φ + ψ`.
  So two representations of one order agree on every meaningful statement
  (`meaningful_fixed_by_order`). The listing and the extensionality premise are constructive
  bookkeeping (no `funext`, no choice of a supremum), not mathematical walls.
* The interval analogue fails. A statement fixed by the comparisons of differences is meaningful at
  the interval rung (`difference_closed_meaningful`), but not conversely, even on a listed carrier:
  "one difference is three times another" is interval-meaningful and extensional, holds at
  `(0, 1, 3)` and fails at `(0, 1, 4)`, which agree on every comparison of differences
  (`interval_meaningful_not_difference_closed`). Ratios of differences say more than their
  comparisons.
* Finite representation. A decidable total preorder on a listed carrier is represented by counting
  what lies at or below (`listed_represented`, on `Kernel.Enriched.TotalPreorder`), and a decidable
  relation on a listed carrier has a whole-number representation exactly when it is a total preorder
  (`represented_iff_total_preorder`; the forward direction holds of every representation,
  `Represents.total_preorder`). With the kernel's anti-ranking law
  `Kernel.Enriched.total_safe_iff_nested` (its forward direction is called here), a single
  whole-number score that never loses liveness in any context when moving up exists exactly where the
  liveness profiles are nested (`nat_score_safe_iff_nested`).
* The listing is needed (`listing_needed`). The lexical order of `Becoming.ScoreRepresentation`
  (protection above any number of gains, order type `ω + 1`) is a decidable total preorder on the
  whole numbers with no whole-number representation; the proof calls
  `ScoreRepresentation.no_nat_score_represents`, which is the stronger statement (it asks only C and
  that gains never outrank protection). Its bounded fraction score (`ScoreRepresentation.ratio_agrees`)
  still represents it. Above an endless strict ascent no representation exists
  (`no_representation_above_ascent`, the first user of
  `Kernel.Enriched.BoundedRankChain.strict_ascent_length_le`). An endless strict descent has none
  either: that is `Becoming.Amounts.no_whole_reading`, which is stronger and is not restated here.
  The countable case into the rationals is Mathlib's `Order.embedding_from_countable_to_dense`.
* Finite difference data need not fix an interval scale, and sometimes do. The scores
  `(0, 1, 3)` and `(0, 1, 4)` on three points agree on every comparison of values and of
  differences, and no interval move (whole-number slope and intercept) takes either to the other
  (`finite_difference_not_interval_unique`). The same holds for affine maps with rational
  coefficients, since two points fix such a map; that is argued, not built. On the equally spaced
  scores `(0, 1, 2)` the comparisons of differences do fix the scale: a score agrees with them on
  every such comparison exactly when it is a whole-number interval move of them
  (`equally_spaced_interval_unique`). That what separates the two is whether the data contain
  equal differences tying each value to the others is argued from these two cases, not proved;
  which finite data fix an interval scale in general is not characterized here.

The ordinal rung fixing `0` is the freedom `World.stillAt_relabel_agree` names in still worlds
(`OrdinalMove.sign_iff_zero` turns its premises into the ladder's terms), and the ratio rung is the
unit freedom `World.atFinerUnit_agree`; both are cited, not restated. Additive and difference
representation existence under cancellation conditions needs a theorem of the alternative and is not
attempted.
-/

namespace Becoming

namespace ScaleTypes

universe u v

/-! ## 1. Three families of moves of whole-number values -/

/-- An ordinal move keeps the order of every two values. -/
def OrdinalMove (g : Nat → Nat) : Prop :=
  ∀ a b, g a ≤ g b ↔ a ≤ b

/-- An interval move is a positive affine map `x ↦ k * x + c` with `0 < k`. -/
def IntervalMove (g : Nat → Nat) : Prop :=
  ∃ k c, 0 < k ∧ ∀ x, g x = k * x + c

/-- A ratio move is a positive similarity `x ↦ k * x` with `0 < k`. -/
def RatioMove (g : Nat → Nat) : Prop :=
  ∃ k, 0 < k ∧ ∀ x, g x = k * x

/-- The identity is an ordinal move. -/
theorem OrdinalMove.id : OrdinalMove fun x => x :=
  fun _ _ => Iff.rfl

/-- Ordinal moves compose. -/
theorem OrdinalMove.comp {f g : Nat → Nat} (hf : OrdinalMove f) (hg : OrdinalMove g) :
    OrdinalMove fun x => g (f x) :=
  fun a b => (hg (f a) (f b)).trans (hf a b)

/-- An ordinal move rises at every step (through `UnreadStandings.lt_relabelled`). -/
theorem OrdinalMove.step {g : Nat → Nat} (move : OrdinalMove g) (n : Nat) : g n < g (n + 1) :=
  (UnreadStandings.lt_relabelled move n (n + 1)).mpr (Nat.lt_succ_self n)

/-- A map rising at every step does not fall over any distance. -/
theorem step_mono {g : Nat → Nat} (step : ∀ n, g n < g (n + 1)) (a : Nat) :
    ∀ d, g a ≤ g (a + d)
  | 0 => Nat.le_refl (g a)
  | d + 1 => Nat.le_trans (step_mono step a d) (Nat.le_of_lt (step (a + d)))

/-- A map rising at every step rises over every positive distance. -/
theorem step_strict {g : Nat → Nat} (step : ∀ n, g n < g (n + 1)) (a : Nat) :
    ∀ d, g a < g (a + 1 + d)
  | 0 => step a
  | d + 1 => Nat.lt_trans (step_strict step a d) (step (a + 1 + d))

/-- **The ordinal moves are the strictly increasing maps**: a map rising at every step keeps the
order of every two values (the converse is `OrdinalMove.step`). -/
theorem ordinalMove_of_step {g : Nat → Nat} (step : ∀ n, g n < g (n + 1)) : OrdinalMove g :=
  fun a b =>
    ⟨fun le => match Nat.lt_or_ge b a with
      | .inl lt => match le_dest (lt : b + 1 ≤ a) with
        | ⟨m, eq⟩ => absurd le (Nat.not_le_of_gt
            (Eq.subst (motive := fun x => g b < g x) eq.symm (step_strict step b m)))
      | .inr ge => ge,
     fun le => match le_dest le with
      | ⟨m, eq⟩ => Eq.subst (motive := fun x => g a ≤ g x) eq.symm (step_mono step a m)⟩

/-- An ordinal move of the whole numbers never moves a value down. -/
theorem OrdinalMove.le_self {g : Nat → Nat} (move : OrdinalMove g) : ∀ x, x ≤ g x
  | 0 => Nat.zero_le (g 0)
  | x + 1 => Nat.lt_of_le_of_lt (OrdinalMove.le_self move x) (move.step x)

/-- **An ordinal move is undone at a value exactly where it fixes it.** Some ordinal move brings
`g x` back to `x` exactly when `g x = x`: every ordinal move of the whole numbers moves values up or
leaves them. Pointwise, this is the right side of row SY's `MapFamily.reaches_symm_iff`: in the
ordinal family, reach runs from `g x` back to `x` only where `g x = x`. -/
theorem OrdinalMove.undone_iff {g : Nat → Nat} (move : OrdinalMove g) (x : Nat) :
    (∃ h : Nat → Nat, OrdinalMove h ∧ h (g x) = x) ↔ g x = x :=
  ⟨fun ⟨_, back_move, back⟩ =>
     Nat.le_antisymm (Nat.le_trans (back_move.le_self (g x)) (Nat.le_of_eq back)) (move.le_self x),
   fun fixed => ⟨fun y => y, OrdinalMove.id, fixed⟩⟩

/-- **The only ordinal move with an ordinal inverse is the identity**: the unit group of the monoid
of ordinal moves is trivial. -/
theorem OrdinalMove.inverse_iff {g : Nat → Nat} (move : OrdinalMove g) :
    (∃ h : Nat → Nat, OrdinalMove h ∧ ∀ x, h (g x) = x) ↔ ∀ x, g x = x :=
  ⟨fun ⟨h, back_move, back⟩ x => (move.undone_iff x).mp ⟨h, back_move, back x⟩,
   fun fixed => ⟨fun y => y, OrdinalMove.id, fixed⟩⟩

/-- An ordinal move fixes `0` exactly when it keeps the sign of every value: the premises of
`World.stillAt_relabel_agree` in the ladder's terms. -/
theorem OrdinalMove.sign_iff_zero {g : Nat → Nat} (move : OrdinalMove g) :
    g 0 = 0 ↔ ∀ a, 0 < g a ↔ 0 < a :=
  ⟨fun zero a => Eq.subst (motive := fun x => x < g a ↔ 0 < a) zero
      (UnreadStandings.lt_relabelled move 0 a),
   fun sign => Nat.eq_zero_of_le_zero
      (Nat.ge_of_not_lt fun pos => Nat.lt_irrefl 0 ((sign 0).mp pos))⟩

/-- Every ratio move is an interval move. -/
theorem RatioMove.interval {g : Nat → Nat} : RatioMove g → IntervalMove g
  | ⟨k, pos, eq⟩ => ⟨k, 0, pos, eq⟩

/-- Every interval move is an ordinal move (through `UnreadStandings.le_scaled`). -/
theorem IntervalMove.ordinal {g : Nat → Nat} : IntervalMove g → OrdinalMove g
  | ⟨k, c, pos, eq⟩ => fun a b => by
    rw [eq a, eq b]
    exact ⟨fun le => (UnreadStandings.le_scaled pos a b).mp (le_of_add_le_add_right c le),
      fun le => Nat.add_le_add_right ((UnreadStandings.le_scaled pos a b).mpr le) c⟩

/-- The identity is an interval move. -/
theorem IntervalMove.id : IntervalMove fun x => x :=
  ⟨1, 0, Nat.zero_lt_one, fun x => (Nat.one_mul x).symm⟩

/-- Interval moves compose: `k₂ (k₁ x + c₁) + c₂ = (k₂ k₁) x + (k₂ c₁ + c₂)`, through the core's
`mul_assoc_nat`. -/
theorem IntervalMove.comp {f g : Nat → Nat} (hf : IntervalMove f) (hg : IntervalMove g) :
    IntervalMove fun x => g (f x) :=
  match hf, hg with
  | ⟨k₁, c₁, pos₁, e₁⟩, ⟨k₂, c₂, pos₂, e₂⟩ =>
    ⟨k₂ * k₁, k₂ * c₁ + c₂, Nat.mul_pos pos₂ pos₁, fun x =>
      (e₂ (f x)).trans
        ((congrArg (fun y => k₂ * y + c₂) (e₁ x)).trans
          ((congrArg (· + c₂) (Nat.left_distrib k₂ (k₁ * x) c₁)).trans
            ((congrArg (fun y => y + k₂ * c₁ + c₂) (mul_assoc_nat k₂ k₁ x).symm).trans
              (Nat.add_assoc (k₂ * k₁ * x) (k₂ * c₁) c₂))))⟩

/-- The identity is a ratio move. -/
theorem RatioMove.id : RatioMove fun x => x :=
  ⟨1, Nat.zero_lt_one, fun x => (Nat.one_mul x).symm⟩

/-- Ratio moves compose. -/
theorem RatioMove.comp {f g : Nat → Nat} (hf : RatioMove f) (hg : RatioMove g) :
    RatioMove fun x => g (f x) :=
  match hf, hg with
  | ⟨k₁, pos₁, e₁⟩, ⟨k₂, pos₂, e₂⟩ =>
    ⟨k₂ * k₁, Nat.mul_pos pos₂ pos₁, fun x =>
      (e₂ (f x)).trans ((congrArg (k₂ * ·) (e₁ x)).trans (mul_assoc_nat k₂ k₁ x).symm)⟩

/-- **The successor is an ordinal move that no ordinal move undoes at `0`**, the case `g = succ`,
`x = 0` of `OrdinalMove.undone_iff`. It is the failure at that point of the right side of row SY's
`MapFamily.reaches_symm_iff`. -/
theorem successor_not_undone :
    OrdinalMove (· + 1) ∧ ¬ ∃ h : Nat → Nat, OrdinalMove h ∧ h (0 + 1) = 0 :=
  have succ_move : OrdinalMove (· + 1) := ordinalMove_of_step fun n => Nat.lt_succ_self (n + 1)
  ⟨succ_move, fun undone => Naturals.succ_ne_zero 0 ((succ_move.undone_iff 0).mp undone)⟩

/-! ## 2. Meaningful statements and the strict ladder -/

/-- A score moved by a map of values. -/
def rescale {A : Type u} (g : Nat → Nat) (φ : A → Nat) : A → Nat :=
  fun a => g (φ a)

/-- `ψ` is `φ` moved by a map of the family, pointwise. -/
def Rescaled {A : Type u} (moves : (Nat → Nat) → Prop) (φ ψ : A → Nat) : Prop :=
  ∃ g, moves g ∧ ∀ a, ψ a = g (φ a)

/-- A statement about scores is meaningful for a family of moves when every move of the family
keeps its truth. -/
def Meaningful {A : Type u} (moves : (Nat → Nat) → Prop) (T : (A → Nat) → Prop) : Prop :=
  ∀ g, moves g → ∀ φ, T (rescale g φ) ↔ T φ

/-- A statement meaningful for a family is meaningful for every narrower family. -/
theorem Meaningful.of_wider {A : Type u} {moves moves' : (Nat → Nat) → Prop}
    (sub : ∀ g, moves' g → moves g) {T : (A → Nat) → Prop} (mean : Meaningful moves T) :
    Meaningful moves' T :=
  fun g mv φ => mean g (sub g mv) φ

/-- Ordinal meaningfulness gives interval meaningfulness. -/
theorem Meaningful.interval_of_ordinal {A : Type u} {T : (A → Nat) → Prop}
    (mean : Meaningful OrdinalMove T) : Meaningful IntervalMove T :=
  Meaningful.of_wider (fun _ => IntervalMove.ordinal) mean

/-- Interval meaningfulness gives ratio meaningfulness. -/
theorem Meaningful.ratio_of_interval {A : Type u} {T : (A → Nat) → Prop}
    (mean : Meaningful IntervalMove T) : Meaningful RatioMove T :=
  Meaningful.of_wider (fun _ => RatioMove.interval) mean

/-- `a + b + (c + d) = a + c + (b + d)`, by associativity and commutativity of addition only. -/
theorem add_swap_middle (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) :=
  (Nat.add_assoc a b (c + d)).trans
    ((congrArg (a + ·) ((Nat.add_assoc b c d).symm.trans
      ((congrArg (· + d) (Nat.add_comm b c)).trans (Nat.add_assoc c b d)))).trans
    (Nat.add_assoc a c (b + d)).symm)

/-- Two values under one positive affine map, added. -/
theorem affine_pair (k c x y : Nat) : k * x + c + (k * y + c) = k * (x + y) + (c + c) :=
  (add_swap_middle (k * x) c (k * y) c).trans
    (congrArg (· + (c + c)) (Nat.left_distrib k x y).symm)

/-- A positive affine map keeps a comparison of two sums. -/
theorem affine_le {k : Nat} (pos : 0 < k) (c x y z w : Nat) :
    k * x + c + (k * y + c) ≤ k * z + c + (k * w + c) ↔ x + y ≤ z + w := by
  rw [affine_pair k c x y, affine_pair k c z w]
  exact ⟨fun le => (UnreadStandings.le_scaled pos _ _).mp (le_of_add_le_add_right (c + c) le),
    fun le => Nat.add_le_add_right ((UnreadStandings.le_scaled pos _ _).mpr le) (c + c)⟩

/-- `φ 1 - φ 0 ≤ φ 2 - φ 1`, stated without subtraction: a comparison of differences. -/
def diffT (φ : Nat → Nat) : Prop := φ 1 + φ 1 ≤ φ 2 + φ 0

/-- `φ 1` is at least twice `φ 0`: a comparison of ratios. -/
def ratioT (φ : Nat → Nat) : Prop := φ 0 + φ 0 ≤ φ 1

/-- `φ 0` is one: a value. -/
def valueT (φ : Nat → Nat) : Prop := φ 0 = 1

/-- The ordinal move `0 ↦ 0`, `n + 1 ↦ n + 5`. -/
def lift : Nat → Nat
  | 0 => 0
  | n + 1 => n + 5

theorem lift_ordinal : OrdinalMove lift :=
  ordinalMove_of_step fun n => match n with
    | 0 => by decide
    | n + 1 => Nat.add_lt_add_right (Nat.lt_succ_self n) 5

/-- **The ladder is strict at each rung.** A comparison of differences is meaningful at the interval
rung and not at the ordinal rung (`lift` breaks it at the identity score); a comparison of ratios
is meaningful at the ratio rung and not at the interval rung (`x ↦ x + 1` breaks it at the zero
score); a value equation is not meaningful at the ratio rung (`x ↦ 2 * x` breaks it at the constant
score `1`). -/
theorem ladder_strict :
    (Meaningful IntervalMove diffT ∧ ¬ Meaningful OrdinalMove diffT) ∧
    (Meaningful RatioMove ratioT ∧ ¬ Meaningful IntervalMove ratioT) ∧
    ¬ Meaningful RatioMove valueT :=
  ⟨⟨fun g ⟨k, c, pos, eq⟩ φ => by
      show g (φ 1) + g (φ 1) ≤ g (φ 2) + g (φ 0) ↔ φ 1 + φ 1 ≤ φ 2 + φ 0
      rw [eq (φ 1), eq (φ 2), eq (φ 0)]
      exact affine_le pos c _ _ _ _,
    fun mean => absurd ((mean lift lift_ordinal fun n => n).mpr (Nat.le_refl 2))
      (by show ¬ (lift 1 + lift 1 ≤ lift 2 + lift 0); decide)⟩,
   ⟨fun g ⟨k, pos, eq⟩ φ => by
      show g (φ 0) + g (φ 0) ≤ g (φ 1) ↔ φ 0 + φ 0 ≤ φ 1
      rw [eq (φ 0), eq (φ 1), ← Nat.left_distrib]
      exact UnreadStandings.le_scaled pos _ _,
    fun mean => absurd ((mean (· + 1)
        ⟨1, 1, Nat.zero_lt_one, fun x => congrArg (· + 1) (Nat.one_mul x).symm⟩
        fun _ => 0).mpr (Nat.le_refl 0))
      (by show ¬ ((0 + 1) + (0 + 1) ≤ 0 + 1); decide)⟩,
   fun mean => absurd ((mean (2 * ·) ⟨2, by decide, fun _ => rfl⟩ fun _ => 1).mpr rfl)
      (by show ¬ (2 * 1 = 1); decide)⟩

/-! ## 3. Representations, the firewall, and meaningfulness as order-dependence -/

/-- `φ` represents the order `le`: `le a b` holds exactly when `φ a ≤ φ b`. -/
def Represents {A : Type u} (le : A → A → Prop) (φ : A → Nat) : Prop :=
  ∀ a b, le a b ↔ φ a ≤ φ b

/-- What a representation forces: the order it represents is a total preorder. -/
theorem Represents.total_preorder {A : Type u} {le : A → A → Prop} {φ : A → Nat}
    (rep : Represents le φ) :
    (∀ a, le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧ (∀ a b, le a b ∨ le b a) :=
  ⟨fun a => (rep a a).mpr (Nat.le_refl _),
   fun a b c ab bc => (rep a c).mpr (Nat.le_trans ((rep a b).mp ab) ((rep b c).mp bc)),
   fun a b => match Nat.lt_or_ge (φ a) (φ b) with
     | .inl lt => .inl ((rep a b).mpr (Nat.le_of_lt lt))
     | .inr ge => .inr ((rep b a).mpr ge)⟩

/-- Two scores induce the same order. -/
def SameOrder {A : Type u} (φ ψ : A → Nat) : Prop :=
  ∀ a b, φ a ≤ φ b ↔ ψ a ≤ ψ b

/-- A statement about scores that does not tell pointwise-equal scores apart. -/
def Extensional {A : Type u} (T : (A → Nat) → Prop) : Prop :=
  ∀ φ ψ, (∀ a, φ a = ψ a) → (T φ ↔ T ψ)

/-- **Representations are closed under ordinal moves**, as `Kernel.Modal.Closed`. -/
theorem represents_rescale {A : Type u} {le : A → A → Prop} :
    Kernel.Modal.Closed (Rescaled OrdinalMove) (Represents le) :=
  fun φ rep ψ ⟨g, move, eq⟩ a b => by
    rw [eq a, eq b]
    exact (rep a b).trans (move (φ a) (φ b)).symm

/-- **Ordinal moves reflect representations**: if `φ` moved by an ordinal move represents `le`,
so does `φ`. -/
theorem Represents.of_rescale {A : Type u} {le : A → A → Prop} {φ : A → Nat} {g : Nat → Nat}
    (move : OrdinalMove g) (rep : Represents le (rescale g φ)) : Represents le φ :=
  fun a b => (rep a b).trans (move (φ a) (φ b))

/-- **The measurement firewall.** Where `φ` represents `le` and an ordinal move of `φ` falsifies
`T`, the order does not entail `T` of its representations: `T` is about the choice of numbers,
not about the order. By `Kernel.Modal.Closed.cannot_entail` at `represents_rescale`. -/
theorem rescaled_not_entails {A : Type u} {le : A → A → Prop} {φ : A → Nat}
    (rep : Represents le φ) {T : (A → Nat) → Prop} {g : Nat → Nat} (move : OrdinalMove g)
    (moved : ¬ T (rescale g φ)) : ¬ ∀ ψ, Represents le ψ → T ψ :=
  Kernel.Modal.Closed.cannot_entail represents_rescale rep ⟨g, move, fun _ => rfl⟩ moved

/-- **With the ordinal move as the parameter, representing is a parameter-independent law.** Read
"`law s` and `φ` moved by `g` represents `le s`" as a law of `(s, φ)` with the parameter `g`, an
ordinal move. It does not vary with `g` (`Kernel.Modal.ParamIndep`), because ordinal moves keep
(`represents_rescale`) and reflect (`Represents.of_rescale`) representations. -/
theorem rescaled_paramIndep {A : Type u} {S : Type v} (law : S → Prop) (le : S → A → A → Prop) :
    Kernel.Modal.ParamIndep (fun (p : S × (A → Nat)) (g : {g : Nat → Nat // OrdinalMove g}) =>
      law p.1 ∧ Represents (le p.1) (rescale g.1 p.2)) :=
  fun p g g' ⟨holds, rep⟩ =>
    ⟨holds, represents_rescale p.2 (Represents.of_rescale g.2 rep) (rescale g'.1 p.2)
      ⟨g'.1, g'.2, fun _ => rfl⟩⟩

/-- **The measurement firewall as a case of Firewall 2.** A satisfiable law over `S` does not
entail, of the representations of `le s'`, a statement that an ordinal move falsifies at one
representation. The proof is `Kernel.Modal.ParamIndep.cannot_entail_dep` at the law
`rescaled_paramIndep`, whose parameter is the ordinal move: the identity at the witness, the
falsifying move as the rival. The conclusion is no stronger than `rescaled_not_entails`, from which
it follows at once by taking `s' := s`; what the join adds is `rescaled_paramIndep`, that
representing does not vary with the ordinal move. -/
theorem rescaled_not_entails_dep {A : Type u} {S : Type v} {law : S → Prop} {s : S}
    (holds : law s) {le : S → A → A → Prop} {φ : A → Nat} (rep : Represents (le s) φ)
    {T : (A → Nat) → Prop} {g : Nat → Nat} (move : OrdinalMove g) (moved : ¬ T (rescale g φ)) :
    ¬ ∀ s' ψ, law s' → Represents (le s') ψ → T ψ :=
  fun entails =>
    Kernel.Modal.ParamIndep.cannot_entail_dep (rescaled_paramIndep law le)
      (Target := fun p g' => T (rescale g'.1 p.2)) (d := (s, φ))
      (v := ⟨fun x => x, OrdinalMove.id⟩) ⟨holds, rep⟩ (v₀ := ⟨g, move⟩) moved
      (fun p g' h => entails p.1 (rescale g'.1 p.2) h.1 h.2)

/-- The largest `ψ b` over listed `b` with `φ b ≤ x`, or `0`. -/
def topBelow {A : Type u} (φ ψ : A → Nat) : List A → Nat → Nat
  | [], _ => 0
  | b :: l, x => if φ b ≤ x then CoreHelpers.natMax (ψ b) (topBelow φ ψ l x) else topBelow φ ψ l x

theorem topBelow_cons_pos {A : Type u} (φ ψ : A → Nat) {b : A} {l : List A} {x : Nat}
    (h : φ b ≤ x) : topBelow φ ψ (b :: l) x = CoreHelpers.natMax (ψ b) (topBelow φ ψ l x) :=
  if_pos h

theorem topBelow_cons_neg {A : Type u} (φ ψ : A → Nat) {b : A} {l : List A} {x : Nat}
    (h : ¬ φ b ≤ x) : topBelow φ ψ (b :: l) x = topBelow φ ψ l x :=
  if_neg h

theorem topBelow_mono {A : Type u} (φ ψ : A → Nat) {x y : Nat} (le : x ≤ y) :
    ∀ l : List A, topBelow φ ψ l x ≤ topBelow φ ψ l y
  | [] => Nat.le_refl 0
  | b :: l =>
    have ih := topBelow_mono φ ψ le l
    match Nat.decLe (φ b) x, Nat.decLe (φ b) y with
    | isTrue hx, isTrue hy =>
      Nat.le_trans (Nat.le_of_eq (topBelow_cons_pos φ ψ hx))
        (Nat.le_trans
          (CoreHelpers.natMax_le (CoreHelpers.le_natMax_left _ _)
            (Nat.le_trans ih (CoreHelpers.le_natMax_right _ _)))
          (Nat.le_of_eq (topBelow_cons_pos φ ψ hy).symm))
    | isTrue hx, isFalse hy => absurd (Nat.le_trans hx le) hy
    | isFalse hx, isTrue hy =>
      Nat.le_trans (Nat.le_of_eq (topBelow_cons_neg φ ψ hx))
        (Nat.le_trans (Nat.le_trans ih (CoreHelpers.le_natMax_right _ _))
          (Nat.le_of_eq (topBelow_cons_pos φ ψ hy).symm))
    | isFalse hx, isFalse hy =>
      Nat.le_trans (Nat.le_of_eq (topBelow_cons_neg φ ψ hx))
        (Nat.le_trans ih (Nat.le_of_eq (topBelow_cons_neg φ ψ hy).symm))

theorem topBelow_le {A : Type u} (φ ψ : A → Nat) {x v : Nat} :
    ∀ l : List A, (∀ b, b ∈ l → φ b ≤ x → ψ b ≤ v) → topBelow φ ψ l x ≤ v
  | [], _ => Nat.zero_le v
  | b :: l, bound =>
    have ih := topBelow_le φ ψ l fun c m h => bound c (.tail b m) h
    match Nat.decLe (φ b) x with
    | isTrue hx => Nat.le_trans (Nat.le_of_eq (topBelow_cons_pos φ ψ hx))
        (CoreHelpers.natMax_le (bound b (.head l) hx) ih)
    | isFalse hx => Nat.le_trans (Nat.le_of_eq (topBelow_cons_neg φ ψ hx)) ih

theorem le_topBelow {A : Type u} (φ ψ : A → Nat) {x : Nat} {a : A} (hx : φ a ≤ x) :
    ∀ {l : List A}, a ∈ l → ψ a ≤ topBelow φ ψ l x
  | [], m => nomatch m
  | b :: _, m => match mem_cons_cases m with
    | .inl eq =>
      have hb : φ b ≤ x := Eq.subst (motive := fun y => φ y ≤ x) eq hx
      Nat.le_trans (Nat.le_of_eq (congrArg ψ eq))
        (Nat.le_trans (CoreHelpers.le_natMax_left _ _)
          (Nat.le_of_eq (topBelow_cons_pos φ ψ hb).symm))
    | .inr m' =>
      have ih := le_topBelow φ ψ hx m'
      match Nat.decLe (φ b) x with
      | isTrue hb => Nat.le_trans ih (Nat.le_trans (CoreHelpers.le_natMax_right _ _)
          (Nat.le_of_eq (topBelow_cons_pos φ ψ hb).symm))
      | isFalse hb => Nat.le_trans ih (Nat.le_of_eq (topBelow_cons_neg φ ψ hb).symm)

/-- Where `φ` and `ψ` induce one order on a listed carrier, `topBelow φ ψ` reads `ψ` off `φ`. -/
theorem topBelow_at {A : Type u} {φ ψ : A → Nat} (same : SameOrder φ ψ) {l : List A}
    (all : ∀ a, a ∈ l) (a : A) : topBelow φ ψ l (φ a) = ψ a :=
  Nat.le_antisymm (topBelow_le φ ψ l fun b _ hb => (same b a).mp hb)
    (le_topBelow φ ψ (Nat.le_refl _) (all a))

/-- The move `x ↦ x + topBelow φ ψ l x`. -/
def matching {A : Type u} (φ ψ : A → Nat) (l : List A) (x : Nat) : Nat :=
  x + topBelow φ ψ l x

theorem matching_ordinal {A : Type u} (φ ψ : A → Nat) (l : List A) :
    OrdinalMove (matching φ ψ l) :=
  ordinalMove_of_step fun n => Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right (Nat.lt_succ_self n) _)
    (Nat.add_le_add_left (topBelow_mono φ ψ (Nat.le_succ n) l) _)

/-- **Meaningful at the ordinal rung exactly when fixed by the induced order.** On a listed
carrier, a statement about scores that does not tell pointwise-equal scores apart is invariant under
every ordinal move exactly when it is closed under "induces the same order". The forward direction
moves `φ` to `φ + ψ` and `ψ` to `ψ + φ` by `matching`; the reverse needs neither premise. -/
theorem meaningful_iff_order_closed {A : Type u} {l : List A} (all : ∀ a, a ∈ l)
    {T : (A → Nat) → Prop} (ext : Extensional T) :
    Meaningful OrdinalMove T ↔ Kernel.Modal.Closed SameOrder T :=
  ⟨fun mean φ hφ ψ same =>
     have same' : SameOrder ψ φ := fun a b => (same a b).symm
     have up : T (fun a => φ a + ψ a) :=
       (ext (rescale (matching φ ψ l) φ) (fun a => φ a + ψ a)
          fun a => congrArg (φ a + ·) (topBelow_at same all a)).mp
         ((mean _ (matching_ordinal φ ψ l) φ).mpr hφ)
     have turned : T (fun a => ψ a + φ a) :=
       (ext (fun a => φ a + ψ a) (fun a => ψ a + φ a) fun a => Nat.add_comm (φ a) (ψ a)).mp up
     (mean _ (matching_ordinal ψ φ l) ψ).mp
       ((ext (rescale (matching ψ φ l) ψ) (fun a => ψ a + φ a)
          fun a => congrArg (ψ a + ·) (topBelow_at same' all a)).mpr turned),
   fun closed _ move φ =>
     ⟨fun h => closed _ h φ fun a b => move (φ a) (φ b),
      fun h => closed φ h _ fun a b => (move (φ a) (φ b)).symm⟩⟩

/-- **Two representations of one order agree on every ordinal-meaningful statement.** -/
theorem meaningful_fixed_by_order {A : Type u} {l : List A} (all : ∀ a, a ∈ l)
    {T : (A → Nat) → Prop} (ext : Extensional T) (mean : Meaningful OrdinalMove T)
    {le : A → A → Prop} {φ ψ : A → Nat} (rep : Represents le φ) (rep' : Represents le ψ) :
    T φ ↔ T ψ :=
  have same : SameOrder φ ψ := fun a b => (rep a b).symm.trans (rep' a b)
  have closed := (meaningful_iff_order_closed all ext).mp mean
  ⟨fun h => closed φ h ψ same, fun h => closed ψ h φ fun a b => (same a b).symm⟩

/-! ## 4. Finite representation, and where it stops -/

/-- How many listed elements lie at or below `a`. -/
def below {A : Type u} (le : A → A → Prop) [∀ a b, Decidable (le a b)] : List A → A → Nat
  | [], _ => 0
  | b :: l, a => (if le b a then 1 else 0) + below le l a

theorem indicator_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then 1 else 0 : Nat) ≤ (if q then 1 else 0) :=
  if hp : p then Nat.le_trans (Nat.le_of_eq (if_pos hp)) (Nat.le_of_eq (if_pos (h hp)).symm)
  else Nat.le_trans (Nat.le_of_eq (if_neg hp)) (Nat.zero_le _)

theorem below_mono {A : Type u} {le : A → A → Prop} [∀ a b, Decidable (le a b)] {a b : A}
    (pt : ∀ c, le c a → le c b) : ∀ l : List A, below le l a ≤ below le l b
  | [] => Nat.le_refl 0
  | c :: l => Nat.add_le_add (indicator_le (pt c)) (below_mono pt l)

theorem below_lt {A : Type u} {le : A → A → Prop} [∀ a b, Decidable (le a b)] {a b x : A}
    (pt : ∀ c, le c b → le c a) (xa : le x a) (xb : ¬ le x b) :
    ∀ {l : List A}, x ∈ l → below le l b < below le l a
  | [], m => nomatch m
  | c :: l, m => match mem_cons_cases m with
    | .inl eq =>
      have ca : le c a := Eq.subst (motive := fun y => le y a) eq xa
      have cb : ¬ le c b := fun h => xb (Eq.subst (motive := fun y => le y b) eq.symm h)
      by
        show (if le c b then 1 else 0) + below le l b < (if le c a then 1 else 0) + below le l a
        rw [if_neg cb, if_pos ca]
        exact Nat.add_lt_add_of_lt_of_le Nat.zero_lt_one (below_mono pt l)
    | .inr m' => Nat.add_lt_add_of_le_of_lt (indicator_le (pt c)) (below_lt pt xa xb m')

/-- **Finite ordinal representation.** A decidable total preorder on a listed carrier is represented
by the count of listed elements at or below. Ties are allowed. -/
theorem listed_represented {A : Type u} (P : Kernel.Enriched.TotalPreorder A)
    [∀ a b, Decidable (P.le a b)] {l : List A} (all : ∀ a, a ∈ l) :
    Represents P.le (below P.le l) :=
  fun a b =>
    ⟨fun ab => below_mono (fun _ ca => P.trans ca ab) l,
     fun le => match (inferInstance : Decidable (P.le a b)) with
      | isTrue ab => ab
      | isFalse nab =>
        have ba : P.le b a := match P.total a b with
          | .inl ab => absurd ab nab
          | .inr ba => ba
        absurd le (Nat.not_le_of_gt
          (below_lt (le := P.le) (fun _ cb => P.trans cb ba) (P.refl a) nab (all a)))⟩

/-- **An order on a listed carrier has a whole-number representation exactly when it is a total
preorder** (decidable). The forward direction is `Represents.total_preorder`. -/
theorem represented_iff_total_preorder {A : Type u} {le : A → A → Prop}
    [dec : ∀ a b, Decidable (le a b)] {l : List A} (all : ∀ a, a ∈ l) :
    (∃ φ : A → Nat, Represents le φ) ↔
      (∀ a, le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧ (∀ a b, le a b ∨ le b a) :=
  ⟨fun ⟨_, rep⟩ => rep.total_preorder,
   fun ⟨refl, trans, total⟩ =>
     ⟨_, @listed_represented A ⟨le, refl, fun ab bc => trans _ _ _ ab bc, total⟩ dec l all⟩⟩

/-- The total preorder a whole-number score induces. -/
@[reducible] def natPre {A : Type u} (φ : A → Nat) : Kernel.Enriched.TotalPreorder A where
  le a b := φ a ≤ φ b
  refl a := Nat.le_refl (φ a)
  trans := fun h1 h2 => Nat.le_trans h1 h2
  total a b := match Nat.lt_or_ge (φ a) (φ b) with
    | .inl lt => .inl (Nat.le_of_lt lt)
    | .inr ge => .inr ge

theorem natPre_represents {A : Type u} (φ : A → Nat) : Represents (natPre φ).le φ :=
  fun _ _ => Iff.rfl

/-- Contextual dominance as a total preorder, where the profiles are nested. -/
def dominancePre {C : Type u} {S : Type v} (live : C → S → Prop)
    (nest : Kernel.Enriched.NestedProfiles live) : Kernel.Enriched.TotalPreorder S where
  le := Kernel.Modal.ContextDominates live
  refl := fun _ _ h => h
  trans := fun h1 h2 c hc => h2 c (h1 c hc)
  total := nest

/-- **A whole-number score safe in every context exists exactly where the profiles are nested.**
On a listed carrier with decidable contextual dominance: some `φ : S → Nat` never loses liveness in
any context when moving up exactly when the liveness profiles are nested. The forward direction
calls `Kernel.Enriched.total_safe_iff_nested` at the total preorder `φ` induces; the reverse
direction counts by `listed_represented` at contextual dominance. -/
theorem nat_score_safe_iff_nested {C : Type u} {S : Type v} (live : C → S → Prop) {l : List S}
    (all : ∀ s, s ∈ l) [dec : ∀ s t, Decidable (Kernel.Modal.ContextDominates live s t)] :
    (∃ φ : S → Nat, Kernel.Enriched.SafeOrder live fun x y => φ x ≤ φ y) ↔
      Kernel.Enriched.NestedProfiles live :=
  ⟨fun ⟨φ, safe⟩ => (Kernel.Enriched.total_safe_iff_nested live).mp ⟨natPre φ, safe⟩,
   fun nest => ⟨@below S (Kernel.Modal.ContextDominates live) dec l,
     fun x y le => (@listed_represented S (dominancePre live nest) dec l all x y).mpr le⟩⟩

/-- **No representation above an endless strict ascent.** If `f` ascends strictly at every step and
stays at or below `x`, no score represents the order. The scores along `f` form a
`Kernel.Enriched.BoundedRankChain` bounded by the score of `x`, and
`BoundedRankChain.strict_ascent_length_le` bounds its strict ascents. -/
theorem no_representation_above_ascent {A : Type u} {le : A → A → Prop} {φ : A → Nat}
    (rep : Represents le φ) {f : Nat → A} {x : A} (ascends : ∀ n, ¬ le (f (n + 1)) (f n))
    (bounded : ∀ n, le (f n) x) : False :=
  have rises : ∀ n, φ (f n) < φ (f (n + 1)) :=
    fun n => Nat.gt_of_not_le fun h => ascends n ((rep _ _).mpr h)
  Nat.not_succ_le_self (φ x)
    (Kernel.Enriched.BoundedRankChain.strict_ascent_length_le (N := φ x)
      (C := ⟨fun n => φ (f n), fun n => Nat.le_of_lt (rises n), fun n => (rep _ _).mp (bounded n)⟩)
      (L := φ x + 1) fun k _ => rises k)

/-- The lexical order's weak part in whole-number terms: `a` is not above `b` exactly when `b` is the
protected alternative, or neither is and `a` has at most as many gains. -/
theorem notAbove_iff : ∀ a b : Nat,
    ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain a b ↔
      b = 0 ∨ (a ≠ 0 ∧ a ≤ b)
  | a, 0 => ⟨fun _ => .inl rfl, fun _ above =>
      match (ScoreRepresentation.above_iff a 0).mp above with
      | .inl ⟨_, h⟩ => h rfl
      | .inr ⟨h, _⟩ => h rfl⟩
  | 0, k + 1 => ⟨fun n => absurd ((ScoreRepresentation.above_iff 0 (k + 1)).mpr
        (.inl ⟨rfl, Naturals.succ_ne_zero k⟩)) n,
      fun h => match h with
        | .inl h => absurd h (Naturals.succ_ne_zero k)
        | .inr ⟨h, _⟩ => absurd rfl h⟩
  | m + 1, k + 1 => ⟨fun n => .inr ⟨Naturals.succ_ne_zero m, match Nat.lt_or_ge (k + 1) (m + 1) with
        | .inl lt => absurd ((ScoreRepresentation.above_iff (m + 1) (k + 1)).mpr
            (.inr ⟨Naturals.succ_ne_zero k, lt⟩)) n
        | .inr ge => ge⟩,
      fun r above => match (ScoreRepresentation.above_iff (m + 1) (k + 1)).mp above, r with
        | .inl ⟨h, _⟩, _ => Naturals.succ_ne_zero m h
        | .inr _, .inl h => Naturals.succ_ne_zero k h
        | .inr ⟨_, lt⟩, .inr ⟨_, le⟩ => Nat.not_le_of_gt lt le⟩

/-- The lexical order's weak part is decidable. -/
def notAbove_decidable (a b : Nat) :
    Decidable (¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain a b) :=
  decidable_of_iff _ (notAbove_iff a b).symm

theorem rank_total : ∀ a b : Nat, (b = 0 ∨ (a ≠ 0 ∧ a ≤ b)) ∨ (a = 0 ∨ (b ≠ 0 ∧ b ≤ a))
  | _, 0 => .inl (.inl rfl)
  | 0, _ + 1 => .inr (.inl rfl)
  | m + 1, k + 1 => match Nat.lt_or_ge (m + 1) (k + 1) with
    | .inl lt => .inl (.inr ⟨Naturals.succ_ne_zero m, Nat.le_of_lt lt⟩)
    | .inr ge => .inr (.inr ⟨Naturals.succ_ne_zero k, ge⟩)

theorem rank_trans {a b c : Nat} (ab : b = 0 ∨ (a ≠ 0 ∧ a ≤ b)) (bc : c = 0 ∨ (b ≠ 0 ∧ b ≤ c)) :
    c = 0 ∨ (a ≠ 0 ∧ a ≤ c) :=
  match bc with
  | .inl c0 => .inl c0
  | .inr ⟨b0, bc⟩ => match ab with
    | .inl b0' => absurd b0' b0
    | .inr ⟨a0, ab⟩ => .inr ⟨a0, Nat.le_trans ab bc⟩

/-- **The listing is needed.** The lexical order of `Becoming.ScoreRepresentation` (protection
above any number of gains) is reflexive, total and transitive in its weak part, and decidable
(`notAbove_decidable`), on the whole numbers, which are not listed; and no whole-number score
represents it. The last part calls `ScoreRepresentation.no_nat_score_represents`: a representation
would meet both of its hypotheses (C, through `above_satisfies_comparison`, and that gains never
outrank protection, through `never_outranked`). -/
theorem listing_needed :
    (∀ a : Nat, ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain a a) ∧
    (∀ a b : Nat, ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain a b ∨
      ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain b a) ∧
    (∀ a b c : Nat, ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain a b →
      ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain b c →
      ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain a c) ∧
    ¬ ∃ φ : Nat → Nat, Represents
      (fun a b => ¬ Lexical.Above ScoreRepresentation.protect ScoreRepresentation.gain a b) φ :=
  ⟨fun a => Lexical.Above.irrefl a,
   fun a b => match rank_total a b with
     | .inl h => .inl ((notAbove_iff a b).mpr h)
     | .inr h => .inr ((notAbove_iff b a).mpr h),
   fun a b c ab bc => (notAbove_iff a c).mpr
     (rank_trans ((notAbove_iff a b).mp ab) ((notAbove_iff b c).mp bc)),
   fun ⟨φ, rep⟩ => ScoreRepresentation.no_nat_score_represents
     ⟨φ, fun s t ext => Nat.gt_of_not_le fun le =>
          (rep t s).mpr le (ScoreRepresentation.above_satisfies_comparison s t ext),
      fun k pos => (rep k 0).mp (ScoreRepresentation.never_outranked k pos)⟩⟩

/-! ## 5. Where finite difference data fix an interval scale, and where not -/

/-- Three points. -/
inductive Point where
  | a
  | b
  | c

/-- Two scores agree on every comparison of differences `φ y - φ x ≤ φ w - φ z`. -/
def DiffAgree {A : Type u} (φ ψ : A → Nat) : Prop :=
  ∀ x y z w, φ y + φ z ≤ φ w + φ x ↔ ψ y + ψ z ≤ ψ w + ψ x

/-- The score `(0, 1, 3)`. -/
def low : Point → Nat
  | .a => 0
  | .b => 1
  | .c => 3

/-- The score `(0, 1, 4)`. -/
def high : Point → Nat
  | .a => 0
  | .b => 1
  | .c => 4

/-- An affine map fixing `0` and `1` is the identity. -/
theorem fit_forces {k c : Nat} (h0 : 0 = k * 0 + c) (h1 : 1 = k * 1 + c) : k = 1 ∧ c = 0 :=
  have hc : c = 0 :=
    ((Nat.zero_add c).symm.trans (congrArg (· + c) (Nat.mul_zero k).symm)).trans h0.symm
  ⟨(Nat.mul_one k).symm.trans (Eq.subst (motive := fun x => k * 1 + x = 1) hc h1.symm), hc⟩

/-- **Finite difference data need not fix an interval scale.** The scores `(0, 1, 3)` and
`(0, 1, 4)` agree on every comparison of values and of differences, and no interval move
(whole-number slope and intercept) takes either to the other. On other finite data the comparisons
do fix the scale (`equally_spaced_interval_unique`). -/
theorem finite_difference_not_interval_unique :
    DiffAgree low high ∧ (∀ p q, low p ≤ low q ↔ high p ≤ high q) ∧
    (¬ ∃ g, IntervalMove g ∧ ∀ p, high p = g (low p)) ∧
    (¬ ∃ g, IntervalMove g ∧ ∀ p, low p = g (high p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z w
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  · intro p q
    cases p <;> cases q <;> decide
  · intro ⟨g, ⟨k, c, _, eq⟩, same⟩
    have h0 : 0 = k * 0 + c := (same .a).trans (eq 0)
    have h1 : 1 = k * 1 + c := (same .b).trans (eq 1)
    have h3 : 4 = k * 3 + c := (same .c).trans (eq 3)
    obtain ⟨hk, hc⟩ := fit_forces h0 h1
    subst hk
    subst hc
    exact absurd h3 (by decide)
  · intro ⟨g, ⟨k, c, _, eq⟩, same⟩
    have h0 : 0 = k * 0 + c := (same .a).trans (eq 0)
    have h1 : 1 = k * 1 + c := (same .b).trans (eq 1)
    have h4 : 3 = k * 4 + c := (same .c).trans (eq 4)
    obtain ⟨hk, hc⟩ := fit_forces h0 h1
    subst hk
    subst hc
    exact absurd h4 (by decide)

/-- An interval move keeps every comparison of differences (through `affine_le`). -/
theorem IntervalMove.diffAgree {A : Type u} {g : Nat → Nat} (move : IntervalMove g)
    (φ : A → Nat) : DiffAgree (rescale g φ) φ :=
  fun x y z w => match move with
    | ⟨k, c, pos, eq⟩ => by
      show g (φ y) + g (φ z) ≤ g (φ w) + g (φ x) ↔ φ y + φ z ≤ φ w + φ x
      rw [eq (φ y), eq (φ z), eq (φ w), eq (φ x)]
      exact affine_le pos c _ _ _ _

/-- The equally spaced score `(0, 1, 2)`. -/
def spaced : Point → Nat
  | .a => 0
  | .b => 1
  | .c => 2

/-- Three values with `u < v` and `w + u = v + v` are `u`, `k + u` and `2k + u` for a positive
`k`. -/
theorem spaced_fit {u v w : Nat} (lt : u < v) (mid : w + u = v + v) :
    ∃ k, 0 < k ∧ u = k * 0 + u ∧ v = k * 1 + u ∧ w = k * 2 + u :=
  match le_dest (lt : u + 1 ≤ v) with
  | ⟨m, hv⟩ =>
    have hvk : v = (m + 1) + u :=
      hv.trans ((Nat.add_assoc u 1 m).trans ((congrArg (u + ·) (Nat.add_comm 1 m)).trans
        (Nat.add_comm u (m + 1))))
    have two : (m + 1) * 2 + u + u = v + v :=
      (congrArg (· + u + u) ((Nat.mul_comm (m + 1) 2).trans (Naturals.two_mul (m + 1)))).trans
        ((Nat.add_assoc (m + 1 + (m + 1)) u u).trans
          ((add_swap_middle (m + 1) u (m + 1) u).symm.trans
            (Naturals.add_congr hvk.symm hvk.symm)))
    ⟨m + 1, Nat.succ_pos m,
     (Nat.zero_add u).symm.trans (congrArg (· + u) (Nat.mul_zero (m + 1)).symm),
     hvk.trans (congrArg (· + u) (Nat.mul_one (m + 1)).symm),
     add_right_cancel u (mid.trans two.symm)⟩

/-- **On equally spaced data, the comparisons of differences fix the scale up to interval
moves.** A score on three points agrees with `(0, 1, 2)` on every comparison of differences exactly
when it is a whole-number interval move of `(0, 1, 2)`. Two comparisons force the middle value to
lie halfway, and one forces the first below the middle. Beside `finite_difference_not_interval_unique`
this says where finite difference data do and do not fix an interval scale. -/
theorem equally_spaced_interval_unique (ψ : Point → Nat) :
    DiffAgree spaced ψ ↔ ∃ g, IntervalMove g ∧ ∀ p, ψ p = g (spaced p) :=
  ⟨fun agree =>
    have up : ψ .b + ψ .b ≤ ψ .c + ψ .a := (agree .a .b .b .c).mp (by decide)
    have down : ψ .c + ψ .a ≤ ψ .b + ψ .b := (agree .b .c .a .b).mp (by decide)
    have lt : ψ .a < ψ .b := match Nat.lt_or_ge (ψ .a) (ψ .b) with
      | .inl lt => lt
      | .inr ge => absurd ((agree .a .b .a .a).mpr (Nat.add_le_add_right ge (ψ .a))) (by decide)
    match spaced_fit lt (Nat.le_antisymm down up) with
    | ⟨k, pos, ha, hb, hc⟩ =>
      ⟨fun x => k * x + ψ .a, ⟨k, ψ .a, pos, fun _ => rfl⟩, fun
        | .a => ha
        | .b => hb
        | .c => hc⟩,
   fun ⟨_, move, same⟩ x y z w => by
     rw [same y, same z, same w, same x]
     exact (move.diffAgree spaced x y z w).symm⟩

/-- **A statement fixed by the comparisons of differences is meaningful at the interval rung.** -/
theorem difference_closed_meaningful {A : Type u} {T : (A → Nat) → Prop}
    (closed : Kernel.Modal.Closed DiffAgree T) : Meaningful IntervalMove T :=
  fun _ move φ =>
    have agree := move.diffAgree φ
    ⟨fun h => closed _ h φ agree, fun h => closed φ h _ fun x y z w => (agree x y z w).symm⟩

/-- Three positive affine images, added. -/
theorem affine_triple (k c x y z : Nat) :
    k * x + c + (k * y + c) + (k * z + c) = k * (x + y + z) + (c + c + c) :=
  (congrArg (· + (k * z + c)) (affine_pair k c x y)).trans
    ((add_swap_middle (k * (x + y)) (c + c) (k * z) c).trans
      (congrArg (· + (c + c + c)) (Nat.left_distrib k (x + y) z).symm))

/-- A positive affine map keeps an equation of two sums of three. -/
theorem affine_eq3 {k : Nat} (pos : 0 < k) (c x y z x' y' z' : Nat) :
    k * x + c + (k * y + c) + (k * z + c) = k * x' + c + (k * y' + c) + (k * z' + c) ↔
      x + y + z = x' + y' + z' := by
  rw [affine_triple k c x y z, affine_triple k c x' y' z']
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left pos (add_right_cancel (c + c + c) h),
    fun h => congrArg (fun s => k * s + (c + c + c)) h⟩

/-- `x < y` and `z - x = 3 · (y - x)`, stated without subtraction. -/
abbrev ratioThreeAt (x y z : Nat) : Prop :=
  x < y ∧ z + x + x = y + y + y

/-- On three points: the difference from `a` to `c` is three times the difference from `a` to `b`.
-/
abbrev ratioThree (φ : Point → Nat) : Prop :=
  ratioThreeAt (φ .a) (φ .b) (φ .c)

theorem ratioThree_interval : Meaningful IntervalMove ratioThree :=
  fun g move φ => match move with
    | ⟨k, c, pos, eq⟩ => by
      show g (φ .a) < g (φ .b) ∧ g (φ .c) + g (φ .a) + g (φ .a) = g (φ .b) + g (φ .b) + g (φ .b) ↔
        φ .a < φ .b ∧ φ .c + φ .a + φ .a = φ .b + φ .b + φ .b
      exact and_congr
        (UnreadStandings.lt_relabelled (IntervalMove.ordinal (g := g) ⟨k, c, pos, eq⟩) _ _)
        (by rw [eq (φ .a), eq (φ .b), eq (φ .c)]; exact affine_eq3 pos c _ _ _ _ _ _)

theorem ratioThree_extensional : Extensional ratioThree :=
  fun φ ψ same => Iff.of_eq
    ((congrArg (fun x => ratioThreeAt x (φ .b) (φ .c)) (same .a)).trans
      ((congrArg (fun y => ratioThreeAt (ψ .a) y (φ .c)) (same .b)).trans
        (congrArg (fun z => ratioThreeAt (ψ .a) (ψ .b) z) (same .c))))

/-- **The interval analogue of `meaningful_iff_order_closed` fails.** "One difference is three
times another" is meaningful at the interval rung and extensional, holds at `(0, 1, 3)` and fails at
`(0, 1, 4)`; these agree on every comparison of differences
(`finite_difference_not_interval_unique`), so the statement is not fixed by those comparisons, on a
carrier of three listed points. The converse direction holds (`difference_closed_meaningful`). -/
theorem interval_meaningful_not_difference_closed :
    Meaningful IntervalMove ratioThree ∧ Extensional ratioThree ∧ ratioThree low ∧
      ¬ ratioThree high ∧ ¬ Kernel.Modal.Closed DiffAgree ratioThree :=
  have holds : ratioThree low := by decide
  have fails : ¬ ratioThree high := by decide
  ⟨ratioThree_interval, ratioThree_extensional, holds, fails,
   fun closed => fails (closed low holds high finite_difference_not_interval_unique.1)⟩

end ScaleTypes

end Becoming
