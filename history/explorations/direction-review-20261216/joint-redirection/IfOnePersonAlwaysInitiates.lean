import AChoiceOfWhomToExpose

/-! Even allowing an arbitrary surplus at the end need not help when the same participant must always be on the left. This comparison erases duplicates at every larger size. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

variable {N : ℕ}

/-- At exactly N, allow retention of an involution when the
left input is an involution and the right input is not. -/
def exactSize (N : ℕ) : Rule G := fun s p =>
  decide (s.card = N ∧ p.1*p.1 = 1 ∧ p.2*p.2 ≠ 1 ∧
    p.1*p.2*(p.1*p.2) = 1)

def hiddenFrom (P : State G) (x z : G) := z*z = 1 ∧ x*z ∈ P

def agreeFor (P : State G) (x : G) (s t : State G) :=
  ∀ z, ¬hiddenFrom P x z → (z ∈ s ↔ z ∈ t)

theorem stillHere (R : Rule G) (l : x ∈ s) (y : G) :
    x ∈ applyRule R s (x,y) := by
  by_cases on : enabled s x y
  · exact ((stillEnabled R _ _ _).mpr on).1
  simpa only [applyRule,on,false_and,if_false,step] using l

theorem newHidden (room : N ≤ P.card + 1) (inside : P ⊆ t) (can : enabled t x y)
    (found : x*y ∈ t) (out : x*y ∉ P) (retained : exactSize N t (x,y)) :
    hiddenFrom P x (x*y) := by
  simp only [exactSize,decide_eq_true_eq] at retained
  have sub : insert (x*y) P ⊆ t := insert_subset found inside
  have equal : insert (x*y) P = t := by
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem out,retained.1]
    exact room
  have there := can.2.1
  rw [← equal] at there
  have yIn := (mem_insert.mp there).resolve_left (different can.2.2).2
  exact ⟨retained.2.2.2,by rw [← mul_assoc,retained.2.1,one_mul]; exact yIn⟩

theorem cannotVisit (room : N ≤ P.card + 1)
    (matchUp : agreeFor P x s t) (l : x ∈ s) (r : x ∈ t)
    (inside : P ⊆ s) (otherSide : P ⊆ t)
    (oldNext : P ⊆ step s x y)
    (newNext : P ⊆ applyRule (exactSize N) t (x,y)) :
    (enabled s x y ↔ enabled t x y) ∧
    agreeFor P x (step s x y) (applyRule (exactSize N) t (x,y)) := by
  have same : enabled s x y ↔ enabled t x y := by
    by_cases hidden : hiddenFrom P x y
    · have off : ¬enabled s x y :=
        fun h => notTheProduct h oldNext inside hidden.2
      have equal : applyRule (exactSize N) t (x,y) = step t x y := by
        simp [applyRule,exactSize,hidden.1]
      rw [equal] at newNext
      exact iff_of_false off (fun h => notTheProduct h newNext otherSide hidden.2)
    simp only [enabled,l,r,matchUp y hidden]
  refine ⟨same,fun z clear => ?_⟩
  by_cases on : enabled s x y
  · have can := same.mp on
    have out := notTheProduct on oldNext inside
    by_cases atProduct : z = x*y
    · subst z
      have change : applyRule (exactSize N) t (x,y) = step t x y := by
        unfold applyRule
        exact if_neg (fun h => clear (newHidden room otherSide can h.2.1 out h.2.2))
      rw [change,step,if_pos on,step,if_pos can,target,target,matchUp _ clear]
    rw [step,if_pos on,Composite.other _ atProduct,matchUp _ clear]
    unfold applyRule
    split
    · exact Iff.rfl
    rw [step,if_pos can,Composite.other _ atProduct]
  have off : ¬enabled t x y := mt same.mpr on
  simpa [step,on,applyRule,off] using matchUp z clear

theorem foreverOnLeft (room : N ≤ P.card + 1) (l : x ∈ s) (r : x ∈ t)
    (same : agreeFor P x s t)
    (ok : safeguards old P s (route old s n p))
    (ok' : safeguards (exactSize N) P t (route (exactSize N) t n p))
    (onLeft : alwaysLeft x (route old s n p)) :
    reads old s n p = reads (exactSize N) t n p := by
  induction n generalizing p s t with
  | zero => rfl
  | succ k ih =>
    cases p with
    | stop => rfl
    | ask i j yes no =>
      rw [route] at onLeft
      have eq : i = x := onLeft _ (List.mem_cons_self ..)
      subst i
      rw [route,safeguards,alwaysOld] at ok
      rw [route,safeguards] at ok'
      obtain ⟨hit,after⟩ := cannotVisit room same l r ok.1 ok'.1 (atStart ok.2) (atStart ok'.2)
      have first := stillHere old l j
      have keep := ok.2
      rw [alwaysOld] at first onLeft
      simp only [alone,alwaysOld,hit] at keep onLeft ⊢
      exact congrArg _ (ih first (stillHere _ r _) after keep ok'.2
        (fun p h => onLeft p (List.mem_cons_of_mem _ h)))

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
