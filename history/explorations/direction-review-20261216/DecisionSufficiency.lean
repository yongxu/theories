import InformationGap
import Dao.Analysis.ActionValue

/-! Finite experiments. A delivered message is sampled from K x and a target
from P x, independently given x. Only events with positive joint mass count.
For each target outcome a decision trades a sure payment for a unit claim.
All pairwise midpoint prices suffice, even when K itself is randomized. -/

namespace DecisionSufficiency

open Dao.Analysis.Probability Dao.Analysis.ActionValue InformationGap

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y)

noncomputable def weighted (r : FinDist Z → ℝ) (x : X) := μ.w x * r (P x)

def Keeps (u v : FinDist Z → ℝ) : Prop :=
  value (through K (weighted μ P u)) (through K (weighted μ P v)) =
    value (weighted μ P u) (weighted μ P v)

def Ticket (z : Z) (price : ℝ) : Prop :=
  Keeps μ P K (fun _ => price) (fun p => p.w z)

theorem keepsOfPreserved (h : Preserved μ P K) (u v : FinDist Z → ℝ) :
    Keeps μ P K u v := by
  apply (valueThroughEqIff _ _ _).mpr
  intro y x t hxy hty prefers
  unfold weighted at *
  rcases (μ.nonneg x).eq_or_lt with zero | hx
  · simp [← zero] at prefers
  rcases (μ.nonneg t).eq_or_lt with zero | ht
  · simp [← zero]
  rw [← h y x t hx hxy ht hty]
  exact mul_le_mul_of_nonneg_left (lt_of_mul_lt_mul_left prefers hx.le).le ht.le

/-- Given two sources of the same signal and a discrepancy in a single
coordinate, *any* intervening price makes loss strict. -/
theorem strictLoss {x t : X} {y : Y} {z : Z} {c : ℝ}
    (hx : 0 < μ.w x) (hxy : 0 < (K x).w y)
    (ht : 0 < μ.w t) (hty : 0 < (K t).w y)
    (lo : (P x).w z < c) (hi : c < (P t).w z) :
    let u := weighted μ P (fun _ => c)
    let v := weighted μ P (fun p => p.w z)
    value (through K u) (through K v) < value u v := by
  intro u v
  refine lt_of_le_of_ne (valueThroughLe K u v) ?_
  intro eq
  have wrong := (valueThroughEqIff K u v).mp eq y t x hty hxy
    (mul_lt_mul_of_pos_left hi ht)
  exact (mul_lt_mul_of_pos_left lo hx).not_ge wrong

theorem midpointIff :
    (∀ z x t, Ticket μ P K z (((P x).w z + (P t).w z) / 2)) ↔ Preserved μ P K := by
  constructor
  · intro ok y x t hx hxy ht hty
    apply FinDist.ext
    intro z
    rcases lt_trichotomy ((P x).w z) ((P t).w z) with lt | eq | gt
    · exact False.elim ((strictLoss μ P K (z := z) (c := ((P x).w z + (P t).w z) / 2)
        hx hxy ht hty (by linarith) (by linarith)).ne (ok z x t))
    · exact eq
    · exact False.elim ((strictLoss μ P K (z := z) (c := ((P x).w z + (P t).w z) / 2)
        ht hty hx hxy (by linarith) (by linarith)).ne (ok z x t))
  · exact fun h _ _ _ => keepsOfPreserved μ P K h _ _

theorem gapZeroIffTickets : gap μ P K = 0 ↔
    ∀ z x t, Ticket μ P K z (((P x).w z + (P t).w z) / 2) :=
  (gapZeroIff μ P K).trans (midpointIff μ P K).symm

theorem gapZeroIffAllPairs : gap μ P K = 0 ↔ ∀ u v, Keeps μ P K u v := by
  constructor
  · intro h
    exact keepsOfPreserved μ P K ((gapZeroIff μ P K).mp h)
  · exact fun h => (gapZeroIffTickets μ P K).mpr (fun _ _ _ => h _ _)

/-- A finite menu evaluated on the target law. A single response per message
is simultaneously optimal at every positive-mass source of that message. -/
theorem menu {A : Type} [Fintype A] [Nonempty A] (r : FinDist Z → A → ℝ)
    (h : gap μ P K = 0) :
    ∃ d : Y → A, ∀ y x, 0 < μ.w x → 0 < (K x).w y →
      ∀ a, r (P x) a ≤ r (P x) (d y) := by
  have best (y : Y) : ∃ a, ∀ b, r (posterior μ P K y) b ≤ r (posterior μ P K y) a := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
      (r (posterior μ P K y)) Finset.univ_nonempty
    exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩
  choose d opt using best
  refine ⟨d, fun y x hx hxy a => ?_⟩
  rw [← posteriorOfPreserved μ P K ((gapZeroIff μ P K).mp h) hx hxy]
  exact opt y a

/-- Deterministic targets and messages recover the ordinary fiber condition
on the prior support. -/
theorem deterministic (f : X → Z) (q : X → Y) :
    gap μ (fun x => diracDist (f x)) (fun x => diracDist (q x)) = 0 ↔
      ∀ x t, 0 < μ.w x → 0 < μ.w t → q x = q t → f x = f t := by
  classical
  rw [gapZeroIff]
  constructor
  · intro h x t hx ht eq
    have e := h (q x) x t hx (by simp [diracDist]) ht (by simp [diracDist, eq])
    have w := congrArg (fun p : FinDist Z => p.w (f x)) e
    by_contra ne
    simp [diracDist,ne] at w
  · intro h y x t hx hxy ht hty
    have a : y = q x := by by_contra n; simp [diracDist,n] at hxy
    have b : y = q t := by by_contra n; simp [diracDist,n] at hty
    exact congrArg diracDist (h x t hx ht (a.symm.trans b))

#print axioms strictLoss
#print axioms midpointIff
#print axioms gapZeroIffTickets
#print axioms gapZeroIffAllPairs
#print axioms menu
#print axioms deterministic

end DecisionSufficiency
