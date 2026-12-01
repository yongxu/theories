import Becoming.DescriptionComplexity
import Becoming.Kernel.Diagonal

/-!
# Halting as a diagonal gap

With a universal member and diagonal precomposition, one member halts exactly
where the input halts on itself. Its complement is the halting set of no member
in any family: `halts_gap` applies `Kernel.Diagonal.claims_gap` to halting.

If a particular member's zero set is a halting set, it cannot be that complement.
A zero gate for every member gives this obstruction for all zero sets. With
persistent outputs the gate rules out a binary decision of diagonal halting.
Universality and diagonal precomposition then rule out a decision of halting
for the universal member.

Suppose outputs persist, a member U reproduces each member's outputs on paired
inputs, and g gives y+1 on x whenever U gives y on the pair of x with itself.
Then U diverges on the pair of g with itself, and no total table selects an
output on every paired input. Two counterexamples show why the zero gate and
the successor-after member matter in their respective results.
-/

namespace Becoming.HaltingGap

open DescriptionComplexity

/-- The member computes some output on this input at some finite fuel. -/
def Halts (run : Family) (e x : Nat) : Prop := ∃ y, Computes run e x y

/-- For each member, some member halts precisely on the inputs where the first returns zero. -/
def ZeroGate (run : Family) : Prop :=
  ∀ d, ∃ g, ∀ x, Halts run g x ↔ Computes run d x 0

/-- The member gives zero or one on every input and gives one exactly where the predicate
holds. With persistent outputs (`FuelMonotone`), uniqueness makes this a function to
`{0, 1}`. All uses as a binary decider below assume or establish persistence. -/
def Decides (run : Family) (d : Nat) (P : Nat → Prop) : Prop :=
  ∀ x, (Computes run d x 0 ∨ Computes run d x 1) ∧ (Computes run d x 1 ↔ P x)

/-- Each member can be precomposed with the map pairing each input with itself, preserving its
full output relation. -/
def DiagonalPrecomp (run : Family) (pair : Nat → Nat → Nat) : Prop :=
  ∀ d, ∃ d', ∀ x y, Computes run d' x y ↔ Computes run d (pair x x) y

/-- For any family, no member halts exactly where the diagonal fails to halt. This is
`Kernel.Diagonal.claims_gap` at `ψ := Halts run`. It uses no property of halting:
the predicate gap holds for every relation of type `Nat → Nat → Prop`. -/
theorem halts_gap (run : Family) :
    ¬ ∃ g, ∀ x, Halts run g x ↔ ¬ Halts run x x :=
  Kernel.Diagonal.claims_gap (Halts run)

variable {run : Family} {U g : Nat} {pair : Nat → Nat → Nat}

/-- If U is universal under the pairing and g precomposes U with the diagonal word,
g halts on x exactly when x halts on itself. -/
theorem halts_diagonal_precomp_iff (univ : Universal run U pair)
    (pre : ∀ x y, Computes run g x y ↔ Computes run U (pair x x) y) (x : Nat) :
    Halts run g x ↔ Halts run x x :=
  ⟨fun ⟨y, h⟩ => ⟨y, (univ x x y).mp ((pre x y).mp h)⟩,
   fun ⟨y, h⟩ => ⟨y, (pre x y).mpr ((univ x x y).mpr h)⟩⟩

/-- Under universality and diagonal precomposition, a member realizes diagonal halting. -/
theorem diagonal_halting_is_halting_set (univ : Universal run U pair)
    (diag : DiagonalPrecomp run pair) : ∃ g, ∀ x, Halts run g x ↔ Halts run x x := by
  obtain ⟨g, pre⟩ := diag U
  exact ⟨g, halts_diagonal_precomp_iff univ pre⟩

/-- Under universality and diagonal precomposition, diagonal halting is a halting set
and its complement is the halting set of no member. -/
theorem diagonal_halting_boundary (univ : Universal run U pair) (diag : DiagonalPrecomp run pair) :
    (∃ g, ∀ x, Halts run g x ↔ Halts run x x) ∧
    ¬ ∃ g, ∀ x, Halts run g x ↔ ¬ Halts run x x :=
  ⟨diagonal_halting_is_halting_set univ diag, halts_gap run⟩

/-- If this member's zero set is a halting set, its zero set cannot be the complement
of diagonal halting. -/
theorem no_zero_set_of_unhalted_at {d : Nat}
    (gate : ∃ g, ∀ x, Halts run g x ↔ Computes run d x 0) :
    ¬ ∀ x, Computes run d x 0 ↔ ¬ Halts run x x := by
  obtain ⟨g, hg⟩ := gate
  exact fun hd => halts_gap run ⟨g, fun x => (hg x).trans (hd x)⟩

/-- If each member’s zero set is a member’s halting set, no member gives zero exactly where the
diagonal fails to halt. -/
theorem no_zero_set_of_unhalted (gate : ZeroGate run) :
    ¬ ∃ d, ∀ x, Computes run d x 0 ↔ ¬ Halts run x x :=
  fun ⟨d, hd⟩ => no_zero_set_of_unhalted_at (gate d) hd

/-- If every member’s zero set is a halting set and outputs persist with fuel, no member decides
diagonal halting. Persistence gives uniqueness here. Its necessity is not established. -/
theorem no_halting_decider (mono : FuelMonotone run) (gate : ZeroGate run) :
    ¬ ∃ d, Decides run d (fun x => Halts run x x) := by
  intro ⟨d, hd⟩
  apply no_zero_set_of_unhalted gate
  refine ⟨d, fun x => ⟨?_, ?_⟩⟩
  · intro h₀ hx
    exact Nat.zero_ne_one (computes_unique mono h₀ ((hd x).2.mpr hx))
  · intro hx
    exact (hd x).1.elim id (fun h₁ => absurd ((hd x).2.mp h₁) hx)

/-- Under fuel monotonicity, the zero gate, universality of `U` under `pair`, and closure under
precomposition with `x ↦ pair x x`, no member decides halting of `U`. -/
theorem no_universal_halting_decider (mono : FuelMonotone run) (gate : ZeroGate run)
    (univ : Universal run U pair) (diag : DiagonalPrecomp run pair) :
    ¬ ∃ d, Decides run d (Halts run U) := by
  intro ⟨d, hd⟩
  obtain ⟨a, ha⟩ := diag d
  apply no_halting_decider mono gate
  refine ⟨a, fun x => ⟨(hd (pair x x)).1.imp (ha x 0).mpr (ha x 1).mpr, ?_⟩⟩
  apply ((ha x 1).trans (hd (pair x x)).2).trans
  exact ⟨fun ⟨y, h⟩ => ⟨y, (univ x x y).mp h⟩,
    fun ⟨y, h⟩ => ⟨y, (univ x x y).mpr h⟩⟩

/-- Every natural differs from its successor. -/
theorem succ_moves : Kernel.Diagonal.Moves Eq Nat.succ :=
  fun n h => Naturals.succ_ne_self n h.symm

/-- Suppose outputs persist, `U` reproduces each member’s outputs on paired inputs, and `g(x)`
gives `y+1` whenever `U(pair x x)` gives `y`. No total table selects an output of U on
every paired input. This also follows from `universal_diverges_at` under the same premises:
a table entry at `g,g` would witness a halt there. The proof here retains the direct case of
`Kernel.Diagonal.gap_unsaid`. No wall establishes the necessity of persistence or the lift. -/
theorem universal_no_total_table (mono : FuelMonotone run)
    (lift : ∀ e w y, Computes run e w y → Computes run U (pair e w) y)
    (after : ∀ x y, Computes run U (pair x x) y → Computes run g x (y + 1)) :
    ¬ ∃ T : Nat → Nat → Nat, ∀ e x, Computes run U (pair e x) (T e x) := by
  intro ⟨T, table⟩
  exact Kernel.Diagonal.gap_unsaid succ_moves T ⟨g, fun x =>
    computes_unique mono (table g x) (lift g x _ (after x _ (table x x)))⟩

/-- With persistent outputs, a lift of each member's outputs to paired inputs of
`U`, and a member `g` that succeeds every diagonal output of `U`, the kernel's
`Moves Eq Nat.succ` applies at one point through `succ_moves`. This is constructively
stronger than the table obstruction. It refutes even pointwise existence of outputs
on all words. Assembling such witnesses into a table requires choice in general
(a reading, not proved here). -/
theorem universal_diverges_at (mono : FuelMonotone run)
    (lift : ∀ e w y, Computes run e w y → Computes run U (pair e w) y)
    (after : ∀ x y, Computes run U (pair x x) y → Computes run g x (y + 1)) :
    ¬ Halts run U (pair g g) :=
  fun ⟨y, h⟩ => succ_moves y (computes_unique mono h (lift g g _ (after g y h)))

/-- The family returning its index is fuel-monotone and every diagonal halts. Member 1
decides diagonal halting and its empty zero set equals the complement of diagonal halting.
The gate fails, exhibiting the need for its premise in `no_halting_decider` (even with
persistent outputs) and `no_zero_set_of_unhalted`. -/
theorem gate_needed :
    let r : Family := fun e _ _ => some e
    FuelMonotone r ∧ (∃ d, Decides r d (fun x => Halts r x x)) ∧
      (∀ x, Computes r 1 x 0 ↔ ¬ Halts r x x) ∧ ¬ ZeroGate r := by
  dsimp only
  refine ⟨fun _ _ _ _ h => h, ⟨1, fun x => ⟨Or.inr ⟨0, rfl⟩,
    ⟨fun _ => ⟨x, 0, rfl⟩, fun _ => ⟨0, rfl⟩⟩⟩⟩, ?_, ?_⟩
  · intro x
    exact ⟨fun ⟨_, h⟩ => fun _ => Nat.noConfusion (Option.some.inj h : 1 = 0),
      fun misses => (misses ⟨x, 0, rfl⟩).elim⟩
  · intro gate
    obtain ⟨g, hg⟩ := gate 1
    obtain ⟨_, h⟩ := (hg 0).mp ⟨g, 0, rfl⟩
    exact Nat.noConfusion (Option.some.inj h : 1 = 0)

/-- The constant-zero family is fuel-monotone. Under every pairing, member 0 is universal, has a
total table and halts everywhere. This exhibits the need for the successor-after member g
in `universal_no_total_table` and `universal_diverges_at`, even with persistence and full
universality. -/
theorem succ_after_needed (pair : Nat → Nat → Nat) :
    let r : Family := fun _ _ _ => some 0
    FuelMonotone r ∧ Universal r 0 pair ∧
      (∃ T : Nat → Nat → Nat, ∀ e x, Computes r 0 (pair e x) (T e x)) ∧
      (∀ v, Halts r 0 v) ∧
      ¬ ∃ g, ∀ x y, Computes r 0 (pair x x) y → Computes r g x (y + 1) := by
  dsimp only
  refine ⟨fun _ _ _ _ h => h, fun _ _ _ => Iff.rfl,
    ⟨fun _ _ => 0, fun _ _ => ⟨0, rfl⟩⟩, fun _ => ⟨0, 0, rfl⟩, ?_⟩
  intro ⟨g, after⟩
  obtain ⟨_, h⟩ := after 0 0 ⟨0, rfl⟩
  exact Nat.zero_ne_one (Option.some.inj h)

end Becoming.HaltingGap
