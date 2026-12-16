import BeyondTheirOwnActions
import EarlierNews

/-! A cut can be repeated by partners who can read their own product. The next pair may still be unable to tell whether anything happened. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

theorem whereItWasImposed :
    X ∉ layer priorCut (U,K) 3 ∧
    (∀ f ∈ causes priorCut X, ¬ Visible priorCut f) := by decide

def backAfterLoss := Ties.act (disturbed true) (L,T)

theorem otherSource :
    Withdrawal (selected false) (T,J) ∧ X ∉ (disturbed true).here ∧
    enabled (disturbed true).here L T ∧ Visible (disturbed true) (L,T) ∧
    child (L,T) = X ∧ (L,T) ∈ backAfterLoss.parents ∧ X ∈ backAfterLoss.here ∧
    Ready backAfterLoss (U,K) ∧ X ∉ layer backAfterLoss (U,K) 2 ∧
    (T,J) ∈ backAfterLoss.cuts ∧ (T,J) ∈ causes backAfterLoss X ∧
    J ∈ one backAfterLoss (U,K) ∧ T ∉ one backAfterLoss (U,K) ∧
    Withdrawal backAfterLoss (T,J) := by decide

theorem twoRealChanges :
    let s := backAfterLoss
    let t := Ties.act s (T,J)
    let v := Ties.act s (T,L)
    Ready t (U,K) ∧ Ready v (U,K) ∧ X ∉ t.here ∧ X ∈ v.here ∧
    enabled s.here T L ∧ Visible s (T,L) ∧
    ¬participating (U,K) (T,J) = true ∧ ¬participating (U,K) (T,L) = true ∧
    lookTwice t = lookTwice s ∧ lookTwice v = lookTwice s := by
  dsimp only
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_⟩ <;>
    simp only [lookTwice,Prod.mk.injEq,scene_eq] <;> decide

def withoutUndo (f : Call G) := decide (Visible backAfterLoss f ∧ f ∉ backAfterLoss.parents)

theorem onlyReplay :
    X ∈ layer backAfterLoss (U,K) 3 ∧
    (∀ f ∈ causes backAfterLoss X, withoutUndo f = true →
       incidentTo (layer backAfterLoss (U,K) 1) f) ∧
    withoutUndo (T,J) = true ∧ withoutUndo (T,L) = true ∧
    (L,T) ∈ causes backAfterLoss X ∧ Visible backAfterLoss (L,T) ∧
    ¬incidentTo (layer backAfterLoss (U,K) 1) (L,T) := by decide

theorem whatJCanTell :
    let s := backAfterLoss
    (¬∃ rule : Option G → Reports G 1 → Bool,
      answersWithNotice withoutUndo (participating (U,K)) rule s (U,K) X) ∧
    (∃ rule : Option G → Reports G 1 → Bool,
      answersWithNotice withoutUndo (asking s (U,K) 1) rule s (U,K) X) ∧
    (¬∃ rule : Option G → Reports G 1 → Bool,
      answersWithNotice (fun f => decide (Visible s f)) (asking s (U,K) 1) rule s (U,K) X) := by
  have a : Sound (selected false) := by simp only [Sound,Has];decide
  have sound : Sound backAfterLoss := live_act (live_act a _) _
  obtain ⟨_,_,_,_,_,_,live,r,far,old,c,_⟩ := otherSource
  obtain ⟨_,hits,yes,_,other,v,miss⟩ := onlyReplay
  refine ⟨?_,(participantsAnswer sound r live far).mpr hits,?_⟩
  · intro works
    have k := (thoseTheyMiss sound r live far).mp works
    exact (k (T,J) c (by decide)).2 old
  · intro works
    exact miss ((participantsAnswer sound r live far).mp works (L,T) other (decide_eq_true v))

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
