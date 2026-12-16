import Front
import When

/-! Three ways in which the conditions can fail. -/
set_option autoImplicit false
namespace Limits
open Change When Dao.Core.Unfolding

def forget (x : Bool) (n : Nat) := if n = 0 then x else false
def lo (x : Bool) : Nat := if x then 2 else 0
def hi (x : Bool) : Nat := if x then 2 else 1

/-- The earlier exit prevents a collision that would occur if both
histories continued. Equal current reports do not imply equal pasts. -/
theorem memory :
    ¬ Recall forget ∧ Serves forget (fun x n => lo x ≤ n ∧ n ≤ hi x) ∧
    ¬ (∀ x y, forget x (hi x) = forget y (hi x) → lo y ≤ hi x) := by
  refine ⟨fun h => Bool.false_ne_true (h false true 1 rfl 0 (by decide)),?_,
    fun h => (by decide : ¬ lo true ≤ hi false) (h false true rfl)⟩
  refine ⟨fun n b => if n = 0 then b else decide (n = 1),?_⟩
  intro x
  cases x with
  | false => exact ⟨0,⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩,by decide⟩
  | true =>
    refine ⟨2,⟨rfl,?_⟩,by decide⟩
    intro k lt
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl

def blind (_ : Fin 3) (_ : Nat) := ()
def window (x : Fin 3) (n : Nat) := n < 3 ∧ x.val ≠ n

/-- Each pair shares an admissible time. No single reader serves all. -/
theorem holes :
    (∀ x y, ∃ k : Fin 3, window x k.val ∧ window y k.val) ∧
    ¬ Serves blind window := by
  constructor
  · unfold window
    decide
  · intro h
    obtain ⟨n,all⟩ := (anyTimes blind (fun _ _ _ _ _ _ => rfl) window).mp h 0
    exact (all ⟨n,(all 0 rfl).1⟩ rfl).2 rfl

/-- An action chooses a finite lower bound. Outcomes at or above it
are possible. No largest natural number, no largest guarantee. -/
def P : Process (Option Nat) Nat :=
  ⟨fun s a t => s = none ∧ ∃ m, t = some m ∧ a ≤ m⟩
def bound (i : Nat) (s : Option Nat) := ∃ m, s = some m ∧ i ≤ m

theorem stable (i : Nat) : Invariant P (bound i) := by
  rintro _ a t ⟨rfl,_⟩ ⟨m,e,_⟩
  cases e

theorem protectsIff (i a : Nat) : protects P bound 0 none i a ↔ i ≤ a := by
  constructor
  · intro h
    obtain ⟨m,e,ok⟩ := h.2 (some a) ⟨rfl,a,rfl,Nat.le_refl _⟩
    exact (Option.some.inj e).symm ▸ ok
  · intro le
    refine ⟨⟨some a,rfl,a,rfl,Nat.le_refl _⟩,?_⟩
    rintro t ⟨_,m,e,am⟩
    exact ⟨m,e,Nat.le_trans le am⟩

theorem infiniteGap : Gap P bound 1 none ∧ ¬ Cross P bound 0 none := by
  constructor
  · constructor
    · exact fun i => (next _ _ _ 0).mpr
        (.inr ⟨i,(protectsIff i i).mpr (Nat.le_refl _)⟩)
    · intro h
      rcases (next _ _ _ 0).mp h with now | ⟨a,_,all⟩
      · obtain ⟨m,e,_⟩ := now 0
        cases e
      · have both : Together bound (some a) := all _ ⟨rfl,a,rfl,Nat.le_refl _⟩
        obtain ⟨m,e,hm⟩ := both (a+1)
        have := Option.some.inj e
        omega
  · rintro ⟨a,b,i,j,ai,bi,bj,aj⟩
    simp only [protectsIff] at *
    omega

theorem everyPair : RefinesPairs P 1 none := by
  apply (pairsIff _ _ _).mpr
  have cutoff (p : Option Nat → Prop) (inv : Invariant P p) (w : Win P p 1 none) :
      ∃ a : Nat, ∀ b, a ≤ b → p (some b) := by
    rcases (next _ _ _ 0).mp w with now | ⟨a,_,all⟩
    · exact ⟨0,fun b le => inv none 0 (some b) ⟨rfl,b,rfl,le⟩ now⟩
    · exact ⟨a,fun b le => all (some b) ⟨rfl,b,rfl,le⟩⟩
  intro p q hp hq wp wq
  obtain ⟨a,pa⟩ := cutoff p hp wp
  obtain ⟨b,qb⟩ := cutoff q hq wq
  let m := max a b
  refine (next _ _ _ 0).mpr (.inr ⟨m,⟨some m,rfl,m,rfl,Nat.le_refl _⟩,?_⟩)
  rintro t ⟨_,k,rfl,le⟩
  exact ⟨pa k (Nat.le_trans (Nat.le_max_left _ _) le),
    qb k (Nat.le_trans (Nat.le_max_right _ _) le)⟩

end Limits
