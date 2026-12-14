import Change
import Mathlib.Data.Fintype.Prod

open Finset Intrinsic
namespace Alternatives
open scoped Classical

/-- Under growth, a conflict cannot dissolve while both fixed alternatives
remain live. To undo it one must change more than the order of additions. -/
theorem persists_on_growth {α : Type*} [DecidableEq α] {F : Family α}
    {s t : F.State} (r : F.system.Reach s t) {a b : α} (c : F.Conflict s.val a b)
    (p : F.Allows t.val a) (q : F.Allows t.val b) : F.Conflict t.val a b :=
  ⟨p,q,fun u => c.2.2 (F.down (insert_subset_insert b
    (insert_subset_insert a ((F.reaches _ _).mp r))) u)⟩

/-- The alternatives of the five-element instance are initially isolated
even allowing paths through other states. -/
theorem initially {s t : five.State} (one : five.system.step five.system.root s)
    (ne : s ≠ t) : ¬∃ n, Family.Walk five.system s t n := by
  apply five.no_path ne
  obtain ⟨a,_,e⟩ := one
  intro i
  rw [e]
  exact realized.1 i a

theorem failure : ¬five.Augments := realized.2.not_augments

/-- If, in addition to growth, one permits swapping along an unmatched
corner, repeated opening and closing is possible. No scheduler is forced. -/
theorem exchange_path {α : Type*} [DecidableEq α] {F : Family α}
    {s : Finset α} {a b p q : α} (z : Change F s a b p q) :
    ∃ path : Nat → F.State, ∀ n,
      F.system.Neighbor (path n) (path (n+1)) ∧
      (F.Conflict (path n).val a b ↔ n % 2 = 0) ∧
      (n % 2 ≠ 0 → F.Can (path n).val [a,b]) := by
  obtain ⟨u,v,⟨_,m⟩,⟨_,l⟩,h⟩ := (F.intrinsic _ _ _).mp z.rivalry
  refine ⟨fun n => if n % 2 = 0 then u else v, fun n => ?_⟩
  dsimp only
  by_cases e : n % 2 = 0
  · rw [if_pos e,if_neg (by omega),m]
    exact ⟨h,⟨fun _ => e,fun _ => z.afterP⟩,fun ne => (ne e).elim⟩
  · rw [if_neg e,if_pos (by omega),l]
    exact ⟨h.symm,iff_of_false (fun c => c.2.2 z.afterQ.2.1.2) e,fun _ => z.afterQ⟩

noncomputable section
local instance finiteState {α : Type*} [Fintype α] (F : Family α) : Fintype F.State := by
  unfold Family.State
  infer_instance

theorem switched :
    ∃ u v u' v' : five.State,
      five.AddsFrom {4} 0 u ∧ five.AddsFrom {4} 1 v ∧
      five.AddsFrom {2,4} 0 u' ∧ five.AddsFrom {2,4} 1 v' ∧
      five.system.step u u' ∧ five.system.step v v' ∧
      (∀ n, five.system.pulse v n u = 0) ∧ 0 < five.system.pulse v' 1 u' :=
  realized.2.signal

/-- At every positive size, exhibit a single finite process that supports
both an arbitrarily long first delay and a nonzero fixed signed pattern.
Attaining the entire fixed top layer requires that exact initial layer. -/
theorem every_size (k : Nat) :
    let F := capacity (Fin (k+1) × Bool) k
    ∃ a b : F.State, ∃ v : F.State → ℤ,
      (∀ n < k+1, F.system.pulse b n a = 0) ∧
      0 < F.system.pulse b (k+1) a ∧ v a = 1 ∧ F.system.evolve v = v ∧
      ∀ (u : F.State → ℤ) (n : Nat),
        (∀ s : F.State, s.val.card = k+1 → (F.system.evolve^[n]) u s = v s) →
        ∀ s : F.State, s.val.card = k+1 → u s = v s := by
  intro F
  let p : Pattern.Pairs (Fin (k+1)) (Fin (k+1) × Bool) := Function.Embedding.refl _
  have r : Fintype.card (Fin (k+1)) = k+1 := Fintype.card_fin _
  have fixed := Pattern.persists p r
  refine ⟨Pattern.point p r (fun _ => false),Pattern.point p r (fun _ => true),
    Pattern.mode p r,(Pattern.delay p r).1,(Pattern.delay p r).2,Pattern.visible p r,
    fixed,?_⟩
  exact fun u n => Capacity.last.rigid fixed u n

end
end Alternatives
