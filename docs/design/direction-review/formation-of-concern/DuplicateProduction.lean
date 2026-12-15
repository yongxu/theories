import SkippingActions
import Catalysis

/-! Keep the law of first production, vary what happens on a duplicate.
A full observed run constrains exactly its exercised duplicate classes. -/
set_option autoImplicit false
namespace Concern.Arrangements
open Composite Finset
variable {G : Type*} [Group G] [DecidableEq G]

abbrev Rule (G : Type*) := State G → Call G → Bool

def applyRule (law : Rule G) (s : State G) (p : Call G) : State G :=
  if enabled s p.1 p.2 ∧ p.1*p.2 ∈ s ∧ law s p then s
  else step s p.1 p.2

def old : Rule G := fun _ _ => false

theorem original (s : State G) (l : Script G) : follow (applyRule old) s l = run s l := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    rw [follow, ih, run]
    simp [applyRule, old]

theorem production (law : Rule G) :
    Production (fun s p => enabled s p.1 p.2) (fun p : Call G => p.1*p.2) (applyRule law) := by
  constructor
  · intro s p z created absent
    unfold applyRule at created
    split at created
    · exact (absent created).elim
    unfold step at created
    split at created
    · rename_i h
      refine ⟨h, ?_⟩
      by_contra ne
      exact absent ((other s ne).mp created)
    · exact (absent created).elim
  · intro s p h no
    simp only at h no
    simp [applyRule, step, h, no, Composite.flip]

/-- For a known initial stock and a positive material demand, even a
law unknown to the constructor does not increase the shortest budget.
It may depend on the entire current stock and the ordered pair. -/
theorem acrossLaws (s want : State G) (n : ℕ) :
    (∃ law : Rule G, ∃ l : Script G, l.length ≤ n ∧ want ⊆ follow (applyRule law) s l) ↔
    (∃ k : Script G, k.length ≤ n ∧ ∀ law : Rule G, want ⊆ follow (applyRule law) s k) := by
  constructor
  · rintro ⟨law, works⟩
    refine sameBudget (production law) ?_ production (fun t => want ⊆ t)
      (fun _ _ h w => Subset.trans w h) s n works
    exact fun _ _ sub _ h => ⟨sub h.1, sub h.2.1, h.2.2⟩
  · rintro ⟨k, cost, h⟩
    exact ⟨old, k, cost, h old⟩

/-- Stocks after every attempted step. The fixed script and initial stock
are known. This much observation already fixes every hit and miss. -/
def film (law : Rule G) (s : State G) : Script G → List (State G)
  | [] => []
  | p::l => let t := applyRule law s p; t :: film law t l

def repeats (s : State G) (p : Call G) : Prop :=
  enabled s p.1 p.2 ∧ p.1*p.2 ∈ s

theorem sameStep (law : Rule G) (s : State G) (p : Call G) :
    applyRule law s p = step s p.1 p.2 ↔ (repeats s p → law s p = false) := by
  unfold applyRule repeats
  split
  · rename_i h
    have ne : step s p.1 p.2 ≠ s := ((forced h.1).mp rfl).1
    exact iff_of_false (Ne.symm ne)
      (fun k => Bool.noConfusion (h.2.2.symm.trans (k ⟨h.1,h.2.1⟩)))
  · rename_i h
    refine iff_of_true rfl (fun r => ?_)
    cases eq : law s p with
    | false => rfl
    | true => exact (h ⟨r.1,r.2,eq⟩).elim

variable {C : Type*}

def seen (label : State G → Call G → C) (s : State G) : Script G → C → Prop
  | [], _ => False
  | p::l, c => (repeats s p ∧ label s p = c) ∨ seen label (step s p.1 p.2) l c

def table (label : State G → Call G → C) (rule : C → Bool) : Rule G :=
  fun s p => rule (label s p)

theorem sameFilm (label : State G → Call G → C) (rule : C → Bool)
    (s : State G) (l : Script G) :
    film (table label rule) s l = film old s l ↔
      ∀ c, seen label s l c → rule c = false := by
  induction l generalizing s with
  | nil => simp [film, seen]
  | cons p l ih =>
    have base : applyRule old s p = step s p.1 p.2 := by simp [applyRule,old]
    rw [film, film, base, List.cons.injEq]
    constructor
    · rintro ⟨first, rest⟩ c h
      rw [first] at rest
      rcases h with ⟨r,rfl⟩ | late
      · exact (sameStep _ _ _).mp first r
      · exact (ih _).mp rest _ late
    · intro h
      have first : applyRule (table label rule) s p = step s p.1 p.2 :=
        (sameStep _ _ _).mpr (fun r => h _ (Or.inl ⟨r,rfl⟩))
      rw [first]
      exact ⟨rfl, (ih _).mpr (fun c late => h c (Or.inr late))⟩

/-- Even with the complete stock after every step of every admitted
script, a repeated production has a determined answer exactly when
its class was previously tried on a product already present. -/
theorem identified_iff [DecidableEq C] (label : State G → Call G → C)
    (src : State G) (data : Script G → Prop)
    (t : State G) (p : Call G) (dup : repeats t p) :
    (∀ rule : C → Bool, (∀ l, data l → film (table label rule) src l = film old src l) →
       applyRule (table label rule) t p = step t p.1 p.2) ↔
      ∃ l, data l ∧ seen label src l (label t p) := by
  constructor
  · intro use
    by_contra untested
    let rival := fun c : C => decide (c = label t p)
    have same := use rival (fun l h => (sameFilm _ _ _ _).mpr (fun c recorded =>
      decide_eq_false (fun eq => untested ⟨l,h,eq ▸ recorded⟩)))
    have h := (sameStep _ _ _).mp same dup
    simp [table,rival] at h
  · rintro ⟨l,d,tried⟩ rule ok
    exact (sameStep _ _ _).mpr (fun _ => (sameFilm _ _ _ _).mp (ok l d) _ tried)

end Concern.Arrangements
