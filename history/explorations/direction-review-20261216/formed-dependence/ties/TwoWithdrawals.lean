import ControllerAtTheFork

/-! Realize both disappearances by enabled contacts, one participant
in common. The participants of the later call have no access to that
contact outside their incident view and the arriving messages. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {e : Call H} {s : Scene H}

def Withdrawal (s : Scene H) (e : Call H) :=
  enabled s.here e.1 e.2 ∧ child e ∈ s.here ∧ Visible s e

instance (s : Scene H) (e : Call H) : Decidable (Withdrawal s e) := by
  unfold Withdrawal; infer_instance

theorem at_withdrawal (a : Withdrawal s e) :
    (act s e).here = (remove s (child e)).here ∧
    forward s ∅ e = selective s (child e) ∧ conduct s ∅ e = sever s ∅ (child e) := by
  simp only [act,forward,conduct,dispatch,if_pos a.1,if_pos a.2.1,notMem_empty,if_false,empty_union]
  exact ⟨rfl,by simp [onLoss],trivial⟩

/-- A fired mark certifies a genuine immediate birth even when the
loss was caused by an interaction instead of an external deletion. -/
theorem upon_action {r : Call H} (a : Withdrawal s e)
    (h : Lit (act s e) (forward s ∅ e) r) :
    Visible (act s e) r ∧ (act (act s e) r).here = s.here := by
  obtain ⟨b,c,_⟩ := at_withdrawal a
  obtain ⟨r₁,r₂⟩ := h
  rw [c] at r₂
  have x := (pass_exact.mp r₂).2
  have n : child r ∉ (act s e).here := by rw [b,x]; simp [remove]
  refine ⟨fun _ m => (n m).elim,?_⟩
  rw [matter,step,if_pos r₁.2,flip]
  unfold child at n
  rw [if_neg n]
  change insert (child r) (act s e).here = _
  rw [x,b]
  exact insert_erase a.2.1

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Generative.Learning Finset

def struck (e : Call G) := Ties.act shared e
def incomingAt (e : Call G) : Delivery := (struck e,routes shared (child e))
def chooseNow (e : Call G) (go : Bool) : Site :=
  if go then Ties.act (struck e) (J,M) else struck e

theorem two_causes :
    Withdrawal shared (T,X) ∧ Withdrawal shared (T,W) ∧
    child (T,X) = U ∧ child (T,W) = B ∧
    joins shared (T,X) = ∅ ∧ joins shared (T,W) = ∅ ∧
    options (struck (T,X)) = {(J,M)} ∧ options (struck (T,W)) = {(J,M)} := by
  decide

theorem physical_read :
    reading (incomingAt (T,X)) = pooled shared U ∧
    reading (incomingAt (T,W)) = pooled shared B := by
  have v : view (struck (T,X)) {J,M} = view (remove shared U) {J,M} := by
    simp only [scene_eq]; decide
  have w : view (struck (T,W)) {J,M} = view (remove shared B) {J,M} := by
    simp only [scene_eq]; decide
  simp only [reading,incomingAt,pooled,v,w,two_causes.2.2.1,two_causes.2.2.2.1,and_self]

theorem same_outcomes (g : Bool) :
    (chooseNow (T,X) g).here = (afterChoice U g).here ∧
    (chooseNow (T,W) g).here = (afterChoice B g).here := by
  obtain ⟨a,b,x,y,_⟩ := two_causes
  have u : (struck (T,X)).here = (remove shared U).here := (at_withdrawal a).1.trans (by rw [x])
  have v : (struck (T,W)).here = (remove shared B).here := (at_withdrawal b).1.trans (by rw [y])
  cases g
  · exact ⟨u,v⟩
  · simp [chooseNow,afterChoice,matter,u,v]

theorem decision (policy : Controller Memory Bool Reading) (m : Memory) :
    let react := fun f => policy.choose (policy.revise m (reading (incomingAt f)))
    ¬ (U ∈ (chooseNow (T,X) (react (T,X))).here ∧
       U ∈ (chooseNow (T,W) (react (T,W))).here) := by
  dsimp only
  rw [physical_read.1,physical_read.2,(same_outcomes _).1,(same_outcomes _).2]
  exact one_will_lose policy m

theorem by_contact :
    forward shared ∅ (T,X) = {(J,M)} ∧ forward shared ∅ (T,W) = ∅ ∧
    conduct shared ∅ (T,X) = {(J,M)} ∧ conduct shared ∅ (T,W) = {(J,M)} ∧
    marksAfter root ∅ (past ++ additions) = ∅ := by
  obtain ⟨a,b,u,v,_⟩ := two_causes
  obtain ⟨_,k,q⟩ := at_withdrawal a
  obtain ⟨_,n,g⟩ := at_withdrawal b
  rw [k,q,n,g,u,v]
  exact ⟨preserved.1,preserved.2.1,indistinguishable.2.2.2.1,
    indistinguishable.2.2.2.2.1,dormant before_loss.1.2⟩

theorem response :
    Lit (struck (T,X)) (forward shared ∅ (T,X)) (J,M) ∧
    (∀ l, Fires (struck (T,W)) (forward shared ∅ (T,W)) l → l = []) ∧
    Visible (struck (T,X)) (J,M) ∧ (chooseNow (T,X) true).here = shared.here ∧
    U ∈ (struck (T,W)).here ∧ B ∉ (struck (T,W)).here ∧
    U ∉ (chooseNow (T,W) true).here := by
  have a : Lit (struck (T,X)) (forward shared ∅ (T,X)) (J,M) := by
    rw [by_contact.1]
    exact ⟨ready_iff.mpr (by rw [two_causes.2.2.2.2.2.2.1]; exact mem_singleton_self _),
      mem_singleton_self _⟩
  obtain ⟨k,t⟩ := upon_action two_causes.1 a
  refine ⟨a,?_,k,t,?_⟩
  · rintro (_|⟨e,l⟩) h
    · rfl
    · have i := h.1.2
      rw [by_contact.2.1] at i
      exact (notMem_empty _ i).elim
  · rw [(same_outcomes true).2]
    exact ⟨by decide,by decide,actual_choice.2.2.2.2⟩

end Composite.Possibility.Four.Echo.Linked.Crossing
