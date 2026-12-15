import OneEventOrTwo
import BareRecords
import AllFourWays

/-! The exact state and actual reports after adjacent responses. An extra visible withdrawal leaves the pair marked and the same reader then branches the wrong way. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def pairedNet (u : Bool) := (keptNet u).advance (secondAction u)

theorem afterPair (u : Bool) :
    (keptNet u).running [secondAction u] ∧
    (pairedNet u).site = together ∧ (pairedNet u).lit = (selected u).calls ∧
    (pairedNet u).silent = ∅ := by
  obtain ⟨a,b,c⟩ := atFirst u
  have h : Lit (keptNet u).site (keptNet u).lit (secondAction u) := by
    rw [a,b]
    have s := (retained_only u).2.2.1
    exact ⟨s,s.1⟩
  have step := (Net.onward (openPart u).1 h).2
  rw [(openPart u).2] at step
  have r : Ties.act (selectiveAt u) (secondAction u) = selected u := by
    rw [Ties.act,if_pos (by cases u <;> decide),if_neg (by cases u <;> decide),(waiting u).2]
  rw [r] at step
  have k : (pairedNet u).site = together := by
    change sharing (keptNet u).site (keptNet u).lit (secondAction u) = together
    rw [a,b,(retained_only u).2.2.2.2.1]
  refine ⟨⟨h,trivial⟩,k,congrArg Scene.calls step,?_⟩
  have y := (Net.material (openPart u).1 h).2
  rw [← (Net.material (openPart u).1 h).1] at y
  change (pairedNet u).silent = _
  change (pairedNet u).silent = (keptNet u).silent ∩ (pairedNet u).site.later at y
  rw [y,k,show together.later = ∅ by decide,inter_empty]

theorem assemble (u : Bool) :
    (Net.blank root).execute ∅ (incoming ++ [firstAction u,secondAction u]) =
      (pairedNet u,onHand) := by
  have h := Net.executeAsRead (sameReader u _ (afterPair u).1)
  have now : Ties.act (retained u) (secondAction u) = together := by
    have a := (Net.material (openPart u).1 (afterPair u).1.1).1
    rw [(atFirst u).1] at a
    exact a.symm.trans (afterPair u).2.1
  have pre : (Net.blank root).after incoming = openNet := fromRoot
  rw [h,Net.afterAppend,pre,traceNotes,traceNotes,now,(atBothReplies u).1]
  rfl

def unseen := (L,T)
def lost := Ties.act together unseen

theorem outsider :
    Withdrawal together unseen ∧ unseen ∉ together.calls ∧
    Ready lost (U,K) ∧ X ∉ lost.here ∧
    readPair (revise onHand together unseen lost) (U,K) ∧ child (U,K) = X ∧
    ¬ readPair onHand unseen ∧ X ∉ one together (U,K) := by decide

theorem brokenReader {z : Net G} (k : z.site = together) (h : (U,K) ∈ z.lit) :
    let t := z.byReport onHand unseen
    let b := Net.track z.site onHand unseen t.site
    t = z.advance unseen ∧ t.site = lost ∧ Lit t.site t.lit (U,K) ∧
    X ∉ (t.byReport b (U,K)).site.here ∧ X ∈ (t.advance (U,K)).site.here := by
  obtain ⟨w,_,r,gone,note,prod,_⟩ := outsider
  have v : Withdrawal z.site unseen := k.symm ▸ w
  have ok : Net.accurate z.site onHand unseen :=
    fun _ => iff_of_true (Or.inl (v.2.2 v.1 v.2.1)) v.2.1
  have eq := Net.sameStep ok
  have q : (z.byReport onHand unseen).site = lost := by rw [withdrawStep v,k];rfl
  have active : (U,K) ∈ (z.byReport onHand unseen).lit := by
    rw [eq]
    change (U,K) ∈ z.send unseen
    rw [Net.send,if_pos v.2.1,k]
    exact stillMarked w.1 ⟨by decide,h⟩ (by decide) r
  dsimp only
  refine ⟨eq,q,⟨q.symm ▸ r,active⟩,?_,?_⟩
  · rw [Net.track,if_pos v.1,k,q,Net.byReport,q,if_pos r.2,
      if_pos (show Net.recognized lost (revise onHand together unseen lost) (U,K) from Or.inr note)]
    change X ∉ ((z.byReport onHand unseen).site.here.erase (child (U,K)))
    rw [q,prod];exact notMem_erase _ _
  change X ∈ (sharing (z.byReport onHand unseen).site _ _).here
  rw [(same_this_time _ _ _).1,q,matter,Composite.step,if_pos r.2,← prod]
  have g : child (U,K) ∉ lost.here := by rw [prod];exact gone
  exact (target _ _).mpr g

theorem afterTheExtra (u : Bool) :
    let z := pairedNet u
    let t := z.byReport onHand unseen
    let b := Net.track z.site onHand unseen t.site
    t = z.advance unseen ∧ t.site = lost ∧ Lit t.site t.lit (U,K) ∧
    X ∉ (t.byReport b (U,K)).site.here ∧ X ∈ (t.advance (U,K)).site.here := by
  apply brokenReader (afterPair u).2.1
  rw [(afterPair u).2.2.1]
  cases u <;> decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
