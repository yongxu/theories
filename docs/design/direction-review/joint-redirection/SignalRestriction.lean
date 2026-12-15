import ConservedMenu

/-! When waiting ports cannot pass any mark, forgetting those ports and unmarked calls exactly preserves motion and material outcomes. Observations need not agree. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Restricted
variable {b : Marks H}

def project (s : Scene H) (b : Marks H) : Scene H := {s with calls := b, later := ∅}

def Closed (s : Scene H) (b : Marks H) :=
  b ⊆ s.calls ∧ NoFurtherOffers (project s b) ∧
    ∀ f ∈ b, ∀ t ∈ s.later, ¬touches t.1 f ∧ place t.2.1 (child f) t.2.2 ∉ s.cuts ∪ b

instance (s : Scene H) (b : Marks H) : Decidable (Closed s b) := by
  unfold Closed; infer_instance

theorem isReady (a : Closed s b) : Ready (project s b) e ↔ Lit s b e :=
  liveMarks a.1

theorem atStep (a : Closed s b) (h : Lit s b e) :
    project (act s e) (respond s b e) = act (project s b) e ∧
      (act s e).later ⊆ s.later ∧ respond s b e ⊆ (act s e).calls := by
  have c : joins s e = ∅ := a.2.1.noJoin h.2
  have q : raw s (child e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t y
    obtain ⟨m,_,_,k⟩ := mem_filter.mp y
    exact (a.2.2 e h.2 t m).2 (mem_union_left _ k)
  have n : s.later.filter (fun t => touches t.1 e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t y
    obtain ⟨m,k⟩ := mem_filter.mp y
    exact (a.2.2 e h.2 t m).1 k
  rw [respond,dispatch,if_pos h.1.2,act,if_pos h.1.2,act,if_pos ((isReady a).mpr h).2]
  by_cases m : child e ∈ s.here
  · have k : child e ∈ (project s b).here := m
    rw [if_pos m,if_pos m,if_pos k]
    have y : joins (project s b) e = ∅ := c
    have z : relay s ∅ = ∅ := by simp [relay]
    simp only [cut,remove,c,y,filter_empty,image_empty,union_empty,ite_self,kinLoss,kinPorts,kin,q,z]
    exact ⟨by simp [project],filter_subset _ _,fun _ p =>
      mem_filter.mpr ⟨a.1 (mem_filter.mp p).1,(mem_filter.mp p).2⟩⟩
  · have k : child e ∉ (project s b).here := m
    rw [if_neg m,if_neg m,if_neg k]
    simp only [born,n,project,filter_empty,image_empty,union_empty,ite_self]
    exact ⟨trivial,filter_subset _ _,erase_subset_erase _ a.1⟩

theorem persists (a : Closed s b) (h : Lit s b e) :
    Closed (act s e) (respond s b e) := by
  obtain ⟨v,u,k⟩ := atStep a h
  have r := (isReady a).mpr h
  have c := a.2.1.afterOne r
  rw [← v] at c
  have smaller : respond s b e ⊆ b := c.2.1
  have old : (act s e).cuts ⊆ insert e s.cuts := c.2.2.2
  refine ⟨k,by rw [v];exact a.2.1.next r,?_⟩
  intro g n t p
  have d := a.2.2 g (smaller n) t (u p)
  refine ⟨d.1,fun z => d.2 ?_⟩
  rcases mem_union.mp z with j|j
  · exact (mem_insert.mp (old j)).elim
      (fun eq => mem_union_right _ (eq.symm ▸ h.2)) (mem_union_left _)
  exact mem_union_right _ (smaller j)

theorem samePaths (a : Closed s b) :
    Responding s b l ↔ Local (project s b) l := by
  induction l generalizing s b with
  | nil => rfl
  | cons e l ih =>
    rw [Responding,Local,isReady a]
    exact and_congr_right fun h => by rw [ih (persists a h),(atStep a h).1]

theorem sameResult (a : Closed s b) (r : Responding s b l) :
    project (sceneAfter s l) (kinAfter s b l) = sceneAfter (project s b) l := by
  induction l generalizing s b with
  | nil => rfl
  | cons e l ih =>
    rw [sceneAfter,kinAfter,sceneAfter,ih (persists a r.1) r.2,(atStep a r.1).1]

end Restricted

end Composite.Ties.Returns
