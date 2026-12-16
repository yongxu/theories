import OneChangeSuffices
import DuplicateProduction

/-! Specialize the test to the actual duplicate laws. Exhibit a
positive deadline question where it fails once a material inhibits
production, and where the very same inhibition becomes harmless. -/
set_option autoImplicit false
namespace Concern.Arrangements.Optional
open Composite Finset
variable {G : Type*} [Group G] [DecidableEq G]

/-- The original laws are a special case of optional effects. -/
theorem atStock (r : State G → Call G → Bool) :
    use (applyRule (fun _ _ => true)) (applyRule old) r =
      applyRule (fun s a => !r s a) := by
  funext s p
  cases e : r s p <;> simp [use,applyRule,old,e]

theorem ordinaryPasses :
    oneChange (applyRule (fun _ _ => true)) (applyRule old)
      (fun s t : State G => s ⊆ t) := by
  apply (uniform_iff _ _ (fun _ => Subset.refl _) (fun _ _ _ h k => Subset.trans h k)).mp
  · intro s r l
    rw [atStock]
    obtain ⟨k,cost,ok⟩ :=
      (acrossLaws s _ l.length).mp
        ⟨fun s a => !r s a, l, le_rfl, Subset.refl _⟩
    exact ⟨k,cost,fun t => by rw [atStock]; exact ok _⟩
  · intro s p diff
    by_cases yes : repeats s p
    · simp [applyRule, yes.1, yes.2]
    · exact (diff ((sameStep _ _ _).mpr (fun h => (yes h).elim) |>.trans
        ((sameStep _ _ _).mpr (fun h => (yes h).elim)).symm)).elim

namespace Inhibitor

/-- The requested item may be produced only without the inhibitor.
The inhibitor can itself always be produced. -/
def may (s : Finset Bool) (a : Bool) := a = false ∨ false ∉ s
def grow (s : Finset Bool) (a : Bool) :=
  if a = false ∨ false ∉ s then insert a s else s
def clear (s : Finset Bool) (a : Bool) :=
  if a = false ∧ false ∈ s then s.erase false else grow s a

theorem legal :
    Production may id grow ∧ Production may id clear ∧
    (∀ s a, clear s a ≠ grow s a → grow s a = s) := by
  have base : Production may id grow := by
    constructor
    · intro s a x hx missing
      unfold grow at hx
      split at hx
      · rename_i ok
        exact ⟨ok,(mem_insert.mp hx).resolve_right missing⟩
      · exact (missing hx).elim
    · intro s a h _
      exact if_pos h
  refine ⟨base,⟨?_,?_⟩,?_⟩
  · intro s a x hx missing
    unfold clear at hx
    split at hx
    · exact (missing (mem_of_mem_erase hx)).elim
    · exact base.source s a x hx missing
  · intro s a h no
    have ne : ¬(a = false ∧ false ∈ s) := by rintro ⟨rfl,m⟩; exact no m
    rw [clear,if_neg ne,base.fresh s a h no]
  · intro s a h
    by_cases test : a = false ∧ false ∈ s
    · obtain ⟨rfl,here⟩ := test
      simp [grow,here]
    · exact (h (if_neg test)).elim

theorem stuck (l : List Bool) :
    follow grow {false} l = {false} := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have eq : grow {false} a = {false} := by cases a <;> decide
    rw [follow,eq,ih]

theorem obstruction :
    true ∈ follow clear {false} [false,true] ∧
    (∀ l, true ∉ follow grow {false} l) ∧
    ¬ uniform grow clear (fun s t => s ⊆ t) := by
  have success : true ∈ follow clear {false} [false,true] := by decide
  have fail (l) : true ∉ follow grow {false} l := by simp [stuck]
  refine ⟨success,fail,fun all => ?_⟩
  obtain ⟨k,_,good⟩ := all {false} (fun _ _ => true) [false,true]
  exact fail k (good (fun _ _ => false) success)

/-- A second way of making the same item. The first way still fails
with more material. Every law leaves the second way intact. -/
def withOther (f : Finset Bool → Bool → Finset Bool)
    (s : Finset Bool) (p : Bool × Bool) :=
  if p.2 then insert p.1 s else f s p.1

theorem choiceOfMeans :
    withOther grow ∅ (true,false) = {true} ∧
    withOther grow {false} (true,false) = {false} ∧
    uniform (withOther grow) (withOther clear) (fun s t => s ⊆ t) := by
  refine ⟨by decide,by decide,?_⟩
  intro s r l
  let backup := fun p : Bool × Bool => (p.1,true)
  refine ⟨l.map backup,by simp,fun t => ?_⟩
  have step (s u : Finset Bool) (h : s ⊆ u) (p : Bool × Bool) :
      use (withOther grow) (withOther clear) r s p ⊆
      use (withOther grow) (withOther clear) t u (backup p) := by
    have sub : s ⊆ insert p.1 u := Subset.trans h (subset_insert _ _)
    have sub' := insert_subset_insert p.1 h
    have a : grow s p.1 ⊆ insert p.1 u := by
      unfold grow
      split <;> assumption
    have b : clear s p.1 ⊆ insert p.1 u := by
      unfold clear
      split
      · exact Subset.trans (erase_subset _ _) sub
      · exact a
    simp only [use,withOther,backup,if_true,ite_self]
    split <;> split <;> assumption
  suffices ∀ u, s ⊆ u →
      follow (use (withOther grow) (withOther clear) r) s l ⊆
        follow (use (withOther grow) (withOther clear) t) u (l.map backup) from
    this s (Subset.refl _)
  induction l generalizing s with
  | nil => exact fun _ h => h
  | cons p l ih =>
    intro u h
    rw [List.map_cons,follow,follow]
    exact ih _ _ (step s u h p)

end Inhibitor
end Concern.Arrangements.Optional
