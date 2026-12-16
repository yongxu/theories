import EvenIfTheyKeepTrying

/-! A complete run with choices made by each participating place. No next choice can read the previous hit, except insofar as a record of it now exists. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

variable {a b : Lot G}

def session (R : Rule G) (reset : Call G → Bool) (x y z : G)
    (b : Lot G) : List (Bool × Slot) → Lot G
  | [] => b
  | (d,r)::times =>
    let c := pick d r (view b x y z)
    session R reset x y z (carry R reset x y z b c) times

theorem fromChoices (on : AtTwo a.stock x y z) (e : confined x y z a b)
    (times : List (Bool × Slot)) (R : Rule G) (reset : Call G → Bool) :
    let A := real R reset a.stock x y z
    session R reset x y z b times = perform R reset x y z b
      (chosen A (view b x y z) times) := by
  induction times generalizing b with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨d,r⟩
    let c := pick d r (view b x y z)
    obtain ⟨still,same⟩ := closeBy on e c R reset
    have step := ih still
    dsimp only at step
    rw [same] at step
    exact step

theorem completeRun (on : AtTwo a.stock x y z)
    (times : List (Bool × Slot)) (R : Rule G) (reset : Call G → Bool) :
    let t := session R reset x y z a times
    confined x y z a t ∧
      view t x y z = finalView (real R reset a.stock x y z) (view a x y z) times := by
  have self : confined x y z a a :=
    ⟨on.start.1,fun _ _ _ => Iff.rfl,fun _ _ _ _ => rfl⟩
  dsimp only
  rw [fromChoices on self]
  exact projected on self _ _ _

omit [Group G] in
theorem present_iff {μ : Field G} :
    (present t μ x).isSome = true ↔ x ∈ t := by
  by_cases h : x ∈ t <;> simp [present,h]

omit [Group G] in
theorem saw {μ : Field G} (yes : x ∈ t) : present t μ x = some (μ x) := if_pos yes

omit [Group G] in
theorem viewSuffices {c : Lot G} (h : confined x y z a b) (h' : confined x y z a c)
    (yIn : y ∈ b.stock) (zIn : z ∈ b.stock)
    (same : view b x y z = view c x y z) : b = c := by
  have l := congrArg Trio.left same
  have r : present b.stock b.marks y = present c.stock c.marks y := congrArg Trio.near same
  have k : present b.stock b.marks z = present c.stock c.marks z := congrArg Trio.far same
  have yIn' := (present_iff (μ := c.marks)).mp (r ▸ (present_iff (μ := b.marks)).mpr yIn)
  have zIn' := (present_iff (μ := c.marks)).mp (k ▸ (present_iff (μ := b.marks)).mpr zIn)
  rw [saw yIn,saw yIn'] at r
  rw [saw zIn,saw zIn'] at k
  have sameStock : b.stock = c.stock := by
    ext i
    by_cases ne : i = y
    · subst i; exact iff_of_true yIn yIn'
    by_cases nz : i = z
    · subst i; exact iff_of_true zIn zIn'
    exact (h.rest i ne nz).trans (h'.rest i ne nz).symm
  have sameField : b.marks = c.marks := by
    funext i
    by_cases a0 : i = x
    · subst i; exact l
    by_cases b0 : i = y
    · subst i; exact Option.some.inj r
    by_cases c0 : i = z
    · subst i; exact Option.some.inj k
    exact (h.history i a0 b0 c0).trans (h'.history i a0 b0 c0).symm
  cases b; cases c; simp_all only

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
