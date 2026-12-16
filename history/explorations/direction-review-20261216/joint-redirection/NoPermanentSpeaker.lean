import FreshFromBothSides
import WhenTheCallerLeaves

/-! Remove the current speaker. A different pair can then start a new formation from the remaining material. All local state is carried forward. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

variable {μ : Field M} {t : State M} {n : Fin 8}

def effect (μ : Field M) (n : Fin 8) := settled μ (startPair n).1 (startPair n).2 (key n)

theorem differentPlaces (n : Fin 8) :
    (startPair n).1 ≠ key n * (startPair n).2 ∧
    (startPair n).2 ≠ (startPair n).1 * key n ∧
    (startPair n).1 ≠ (startPair n).2 ∧
    (startPair n).1 ≠ key n ∧ (startPair n).2 ≠ key n := by
  revert n
  decide

theorem outsideKey (n : Fin 8) : key n ∉ stock ∧ key n ∉ options goal :=
  ⟨fun m => (goodKey n).1 (mem_union_left _ m),fun m => (goodKey n).1
    (mem_union_right _ ((by decide : options goal ⊆ costlyGoals) m))⟩

theorem quiet.next (hq : quiet μ) (n : Fin 8) : quiet (effect μ n) := by
  have ne : ∀ x ∈ stock, x ≠ key n := fun _ m e => (outsideKey n).1 (e ▸ m)
  have f := facts n
  refine ⟨?_,?_,?_⟩
  · intro x m
    rw [effect,settled,if_neg (ne _ m)]
    split
    · exact hq.1 _ f.1.1
    split
    · exact (by decide : (3 : Fin 4) ≠ 2)
    split
    · decide
    exact hq.1 _ m
  · intro i
    rcases hq.2.1 i with first|second
    · left
      rw [effect,settled,if_neg (f.2.1 i).1,if_neg (f.2.1 i).2,
        if_neg (ne _ (oldPair i).1.1)]
      split
      · rfl
      exact first
    right
    have none : ¬ ((pairOf i).2 = key n*(startPair n).2 ∨
        (pairOf i).2 = (startPair n).1*key n) :=
      fun h => h.elim (f.2.2 i).1 (f.2.2 i).2
    rw [effect,settled,if_neg (ne _ (oldPair i).1.2.1),if_neg none]
    split
    next he => exact he ▸ second
    split
    · rfl
    exact second
  intro z hz
  have off := apartGoals hz
  have a : z ≠ (startPair n).1 := fun e => off (e.symm ▸ f.1.1)
  have b : z ≠ (startPair n).2 := fun e => off (e.symm ▸ f.1.2.1)
  have k : z ≠ key n := fun e => (outsideKey n).2 (e ▸ hz)
  rw [effect,settled,if_neg a,if_neg b,if_neg k]
  split
  · rfl
  exact hq.2.2 _ hz

theorem newSpeaker (base : free t μ) (n : Fin 8) (o : Fin 6) :
    Live t (prep n o) ∧ run t (prep n o) = insert (key n) t ∧
    stays n (run t (prep n o)) (written t μ (prep n o)) := by
  have out : key n ∉ t := fun h =>
    (mem_union.mp (base.1.2 h)).elim (outsideKey n).1 (outsideKey n).2
  obtain ⟨l,r,xy,xk,yk⟩ := differentPlaces n
  obtain ⟨all,done⟩ : Live t (prep n o) ∧ run t (prep n o) = insert (key n) t :=
    firstTwo (enabledMore base.1.1 (facts n).1) out l r o
  have field : written t μ (prep n o) = effect μ n := by
    rw [allHit _ all]
    exact wholeChange μ rfl (facts n).1.2.2 l r o
  refine ⟨all,done,?_⟩
  rw [field,done]
  have fit : fits (key n) (insert (key n) t) := by
    refine ⟨by rw [← allKeys];exact mem_image_of_mem _ (mem_univ n),?_,mem_insert_self ..⟩
    rw [erase_insert out]
    exact base.1
  refine ⟨fit,base.2.next n,?_,?_⟩
  · rw [effect,settled,if_neg xk.symm,if_neg yk.symm,if_pos rfl]
  rw [effect,settled,if_neg xy.symm,if_pos rfl]

theorem canReplace (old : stays n t μ) (m : Fin 8) (o : Fin 6) :
    let seq := startPair n :: prep m o
    Live t seq ∧ run t seq = insert (key m) (t.erase (key n)) ∧
    stays m (run t seq) (written t μ seq) := by
  obtain ⟨e,empty⟩ := unmade old
  obtain ⟨all,endAt,works⟩ := newSpeaker empty m o
  have ok := enabledMore (oldWithin old.1) (facts n).1
  exact ⟨⟨ok,all⟩,endAt.trans (congrArg (insert (key m)) e),works⟩

end JointDecision.Attempts.Futures.Handoff.Shared
