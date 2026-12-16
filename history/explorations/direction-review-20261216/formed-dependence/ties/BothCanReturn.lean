import ShareOneChance
import WhoCanComeBack

/-! A controlled alternative. Keep only waiting ports at which
another already marked call is queued. Both first answers are
unchanged down to their inventories, issued calls and marks. -/
namespace Composite.Ties
variable {H : Type*} [Group H] [DecidableEq H]

theorem share_append (s : Scene H) (b : Marks H) (l r : Script H) :
    shareAfter s b (l ++ r) = shareAfter (shareAfter s b l).1 (shareAfter s b l).2 r := by
  induction l generalizing s b with
  | nil => rfl
  | cons f l ih => exact ih _ _

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def retained (u : Bool) : Site :=
  {leftAfter u with later := {(M,true,P),(M,true,A),(M,false,T),delayed u}}

def together : Site :=
  {afterTwo true with calls := (afterTwo true).calls ∪ (afterTwo false).calls}

theorem before_both :
    shareAfter root ∅ (past ++ supplement ++ [(T,X)]) = (twoOpen,twoOpen.calls) := by
  rw [share_append,same_prefix actual_competition.1.2,actual_competition.2]
  have k : respond expanded ∅ (T,X) = twoOpen.calls := two_replies.2.2.2.2.2.2.1
  simp only [shareAfter,k]
  have a : sharing expanded ∅ (T,X) = Ties.act expanded (T,X) := by simp [sharing]
  rw [a,two_replies.2.1]

theorem retained_only (u : Bool) :
    sharing twoOpen twoOpen.calls (firstAction u) = retained u ∧
    respond twoOpen twoOpen.calls (firstAction u) = (retained u).calls ∧
    Ready (retained u) (secondAction u) ∧ Visible (retained u) (secondAction u) ∧
    sharing (retained u) (retained u).calls (secondAction u) = together ∧
    respond (retained u) (retained u).calls (secondAction u) = together.calls := by
  have q := (actual_first u).1
  rw [kin_all q,(actual_first u).2.1]
  cases u <;> simp only [scene_eq] <;> decide

theorem joint (u : Bool) :
    SharedRun twoOpen twoOpen.calls (replies u) ∧
    shareAfter twoOpen twoOpen.calls (replies u) = (together,together.calls) := by
  have a : replies u = [firstAction u,secondAction u] := by cases u <;> rfl
  obtain ⟨x,y,k,_,v,g⟩ := retained_only u
  have b := (actual_first u).1
  rw [a,SharedRun,shareAfter,x,y,SharedRun,shareAfter,v,g,SharedRun,shareAfter]
  exact ⟨⟨⟨b,b.1⟩,⟨k,k.1⟩,trivial⟩,rfl⟩

set_option maxRecDepth 2500 in
theorem beyond_both :
    Settling together ∧ harvest together = finalSet true ∪ finalSet false ∧
    C ∈ harvest together ∧ Y ∈ harvest together ∧
    10 + (harvest together).card = weight together := by decide

theorem joint_outcome :
    (∀ l, SharedRun together together.calls l ↔ Ties.Local together l) ∧
    (∀ l, Ties.Local together l →
      shareAfter together together.calls l =
        (sceneAfter together l,(sceneAfter together l).calls)) ∧
    Finishes together 10 (finalSet true ∪ finalSet false) := by
  obtain ⟨a,b,_,_,v⟩ := beyond_both
  exact ⟨a.share_runs,fun _ => a.share_end,b ▸ a.finishes v⟩

def twiceMore : Script G := [(U,P),(T,D)]
def withC : Site := born together (U,P)

theorem both_can_return :
    SharedRun together together.calls twiceMore ∧ VisiblePath together twiceMore ∧
    C ∈ (shareAfter together together.calls twiceMore).1.here ∧
    Y ∈ (shareAfter together together.calls twiceMore).1.here := by
  have k : Ties.act together (U,P) = withC := by rw [Ties.act,if_pos (by decide),if_neg (by decide)]; rfl
  have h : Ties.Local together twiceMore := by
    rw [twiceMore,Ties.Local,k,Ties.Local,Ties.Local]; decide
  refine ⟨(joint_outcome.1 _).mpr h,?_⟩
  rw [joint_outcome.2.1 _ h]
  simp only [twiceMore,VisiblePath,sceneAfter,k,matter]
  decide

end Composite.Possibility.Four.Echo.Linked.Crossing
