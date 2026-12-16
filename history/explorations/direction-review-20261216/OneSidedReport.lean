import Dao.Analysis.Probability

/-!
# One condition must lead to a fixed action, the other to a specified law

P is the report under the ordinary condition. Q is the report under
the exceptional condition. We must always perform x under P. Exactly
Q(support P) of the exceptional mass is then forced onto x. This is
directional. Neither a prior nor a symmetric error criterion is used.
-/

namespace OneSidedReport

open Dao.Analysis.Probability
noncomputable section

variable {Y A : Type} [Fintype Y] [Fintype A]

def forced (P Q : FinDist Y) := ∑ y, if 0 < P.w y then Q.w y else 0

def Simulates (P Q : FinDist Y) (x : A) (target : FinDist A) :=
  ∃ k : FinKernel Y A, pushKernel k P = diracDist x ∧ pushKernel k Q = target

theorem full (P Q : FinDist Y) (h : ∀ y, 0 < Q.w y → 0 < P.w y) : forced P Q = 1 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) Q.sumEqOne
  intro y _
  by_cases e : 0 < P.w y
  · exact if_pos e
  · have z := le_antisymm (le_of_not_gt (mt (h y) e)) (Q.nonneg y)
    rw [z,ite_self]

private theorem atMostOne (P : FinDist Y) (y : Y) : P.w y ≤ 1 :=
  (Finset.single_le_sum (fun z _ => P.nonneg z) (Finset.mem_univ y)).trans P.sumEqOne.le

/-- A condition with zero prior mass still constrains the decoder when
its prescribed action must be correct. -/
theorem pinned {P : FinDist Y} {x : A} {k : FinKernel Y A}
    (ok : pushKernel k P = diracDist x) {y : Y} (seen : 0 < P.w y) : (k y).w x = 1 := by
  have z : ∑ j, P.w j * (1-(k j).w x) = 0 := by
    have e := congrArg (fun u => u.w x) ok
    simp only [pushKernel,diracDist,if_pos] at e
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,P.sumEqOne,e,sub_self]
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (P.nonneg j) (sub_nonneg.mpr (atMostOne (k j) x)))).mp
    z y (Finset.mem_univ y)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left seen.ne')).symm

private theorem residual {P Q : FinDist Y} {x : A} {target : FinDist A}
    (room : forced P Q ≤ target.w x) :
    ∃ R : FinDist A, ∀ b, forced P Q * (diracDist x).w b + (1-forced P Q) * R.w b =
      target.w b := by
  let z (b : A) := target.w b - forced P Q * (diracDist x).w b
  have nn (b : A) : 0 ≤ z b := by
    by_cases e : b = x
    · subst b
      simpa [z,diracDist] using room
    · simpa [z,diracDist,e] using target.nonneg b
  have total : ∑ b, z b = 1-forced P Q := by
    unfold z
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,target.sumEqOne,(diracDist x).sumEqOne,mul_one]
  rcases (sub_nonneg.mpr (room.trans (atMostOne target x))).eq_or_lt with zero | pos
  · refine ⟨target,fun b => ?_⟩
    have w : z b = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp
      (total.trans zero.symm) b (Finset.mem_univ _)
    rw [← zero,zero_mul,add_zero]
    exact (sub_eq_zero.mp w).symm
  · let R : FinDist A := {
      w := fun b => z b / (1-forced P Q)
      nonneg := fun b => div_nonneg (nn b) pos.le
      sumEqOne := by rw [← Finset.sum_div,total,div_self pos.ne'] }
    refine ⟨R,fun b => ?_⟩
    dsimp only [R]
    rw [mul_div_cancel₀ _ pos.ne']
    unfold z
    ring

theorem exact (P Q : FinDist Y) (x : A) (target : FinDist A) :
    Simulates P Q x target ↔ forced P Q ≤ target.w x := by
  constructor
  · rintro ⟨k,regular,rfl⟩
    refine Finset.sum_le_sum fun y _ => ?_
    dsimp only
    split
    · next e => rw [pinned regular e,mul_one]
    · exact mul_nonneg (Q.nonneg y) ((k y).nonneg x)
  · intro room
    obtain ⟨R,res⟩ := residual room
    let k : FinKernel Y A := fun y => if 0 < P.w y then diracDist x else R
    refine ⟨k,FinDist.ext fun b => ?_,FinDist.ext fun b => ?_⟩
    · change ∑ y, P.w y * (k y).w b = _
      calc
        _ = ∑ y, P.w y * (diracDist x).w b := by
          apply Finset.sum_congr rfl
          intro y _
          rcases (P.nonneg y).eq_or_lt with z | e
          · rw [← z, zero_mul,zero_mul]
          · simp only [k,if_pos e]
        _ = _ := by rw [← Finset.sum_mul,P.sumEqOne,one_mul]
    · rw [← res b]
      change ∑ y, Q.w y * (k y).w b = _
      have other : 1 - forced P Q = ∑ y, (Q.w y - if 0 < P.w y then Q.w y else 0) := by
        rw [Finset.sum_sub_distrib,Q.sumEqOne]
        rfl
      rw [other,forced,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases e : 0 < P.w y <;> simp [k,e]

theorem copies {Z : Type} [Fintype Z] (P Q : FinDist Y) (R S : FinDist Z)
    (P' Q' : FinDist (Y × Z))
    (p : ∀ y z, P'.w (y,z) = P.w y * R.w z)
    (q : ∀ y z, Q'.w (y,z) = Q.w y * S.w z) :
    forced P' Q' = forced P Q * forced R S := by
  unfold forced
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [p,q]
  rcases (P.nonneg y).eq_or_lt with py | py
  · simp [← py]
  rcases (R.nonneg z).eq_or_lt with rz | rz
  · simp [← rz]
  · simp [mul_pos py rz,py,rz]

#print axioms pinned
#print axioms full
#print axioms exact
#print axioms copies

end
end OneSidedReport
