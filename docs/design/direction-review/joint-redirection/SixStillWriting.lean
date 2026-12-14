import WhoWasLeftOutside

/-! Keep all six positions active. The omission of outside voters
from a decision is an extra restriction on whose objection counts;
it does not change what the three descendants actually observe. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division JointDecision.Raw.Four AtTheReceiver
open Division.Return.CommonField
noncomputable section

private theorem onlyInside (f : Entire → ℤ)
    (outside : ∀ j, j ≠ middle → f (some (some j)) = 0) :
    ∑ j, f j = ∑ j : Places, f (place middle j) := by
  have rest : (∑ j : J, f (some (some j))) = f (some (some middle)) := by
    rw [Finset.sum_eq_single middle (fun j _ ne => outside j ne) (by simp)]
  rw [Fintype.sum_option,Fintype.sum_option,rest]
  simp [Fintype.sum_option,place]

theorem withOthers (way : Bool) (u v : Shares) (i : Places) :
    Division.Return.CommonField.next (whole way u).rows v (place middle i) =
    Division.Return.CommonField.next (family (lastStock way) middle u).rows (v ∘ place middle) i := by
  rw [sampled,sampled]
  refine congrArg (fun x => v (place middle i) + x)
    (onlyInside (fun j => v j * gain ((whole way u).rows j) ((whole way u).rows (place middle i))) ?_)
  intro j jm
  have e : gain ((whole way u).rows (place middle i)) ((whole way u).rows (some (some j))) = 0 :=
    isolated (goneAtD way) j jm i
  dsimp only
  rw [swap,e,mul_zero]

theorem restriction (way : Bool) (u : Shares) (τ : Entire → ℕ) (z : Shares) (n : ℕ) :
    Division.Return.CommonField.run (whole way u).rows u τ z n ∘ place middle =
    Division.Return.CommonField.run (family (lastStock way) middle u).rows
      (u ∘ place middle) (τ ∘ place middle) (z ∘ place middle) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [Function.comp_apply,Division.Return.CommonField.run]
    rw [withOthers,ih];rfl

theorem sixWrite (way : Bool) (u : Shares) (τ : Entire → ℕ)
    (n : ℕ) (votes : Entire → Bool) (i : Places) :
    localView (whole way u) τ n votes (place middle i) =
    localView (family (lastStock way) middle u) (τ ∘ place middle) n (votes ∘ place middle) i := by
  apply Prod.ext
  · rfl
  funext k
  exact congrFun (restriction way u τ (notes votes) k.val) i

open JointDecision.Attempts Composite JointDecision.Field

/-- The electorate and the potential actors are the three descendants
only. All six still write. Outside actors have no issuing slot. -/
theorem descendantsAct {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q h : Past}
    {n : ℕ} {f : Rule Places G n} {allowed : (Places → Prop) → Prop}
    {τ : Entire → ℕ} (ok : anySurvivors d p q (τ ∘ place middle) allowed f)
    {way : Bool} (past : h = p ∨ h = q) {w : H → ℤ}
    {v : Values (Option J)} {u : Shares} (x : inherits (lastValues d p q h way w) middle v)
    (y : inherits v none u) (votes : Entire → Bool) {l : Places → Prop} (loss : allowed l) :
    Missing.served (valid d h (votes ∘ place middle)) l
      (fun i => f i (localView (whole way u) τ n votes (place middle i))) := by
  simp only [sixWrite]
  exact ok way h past w v u x y _ _ loss

end
end InTime.SharedDecision
