import OneEpisode

/- Does the two-price contradiction require power to commit the later
   decision? No. What it uses is the *same ranking* at both moments.
   If one only requires first-moment maximization, the contradiction
   disappears. -/
set_option autoImplicit false
namespace Concern.Account

variable {I X : Type}

def byReplies (can : I → X → Prop) (r : X → X → Prop) (x : X) :=
  ∃ (reply : I → X) (i : I), reply i = x ∧
    (∀ j, can j (reply j) ∧ ∀ y, can j y → r (reply j) y) ∧
    (∀ j, r (reply i) (reply j))

theorem entails {can : I → X → Prop} {r : X → X → Prop} {x : X}
    (h : byReplies can r x) : consistent can r x := by
  obtain ⟨reply,i,rfl,laterChoice,early⟩ := h
  exact ⟨⟨i,laterChoice i⟩,fun j =>
    ⟨reply j,(laterChoice j).1,early j,(laterChoice j).2⟩⟩

namespace Episode

theorem onlyCompareReplies (r : End → End → Prop) (law : OrderLaw r)
    (money : ¬ r (paid 11) (paid 12))
    (first : byReplies (can costly) r (played costly)) :
    ¬ byReplies (can cheap) r (played cheap) :=
  fun second => ruledOut r law money (entails first) (entails second)

/-- These replies are endogenous to the archived rule. If the later
    decision is taken as given, cash really does explain the first. -/
theorem firstAlone :
    (∀ m, (learned costly false m).cash ≤ (played costly).cash ∧
      (learned cheap false m).cash ≤ (played cheap).cash) ∧
    can costly .shared unfiltered ∧
    (learned costly false .shared).cash < unfiltered.cash := by
  refine ⟨?_,missed.1,by decide⟩
  intro m; cases m <;> decide

#print axioms onlyCompareReplies
#print axioms firstAlone
end Episode
end Concern.Account
