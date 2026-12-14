import FirstArrival
import Mathlib.Algebra.BigOperators.Fin

/-! Two shortest paths can cancel even with a nonzero distant row. -/
namespace Pulse
noncomputable section
open Matrix Return Polynomial

def twisted : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = 0 then (if j = 2 then 0 else 1)
    else if i = 1 then (if j = 1 then 0 else 1)
    else if i = 2 then (if j = 0 then 0 else if j = 1 then 1 else -1)
    else if j = 2 then 1 else 0

theorem cancellation : Beyond twisted 2 0 3 ∧ Route twisted 2 0 3 ∧
    (response twisted ^ 2) 0 3 = 0 ∧
    ∀ s, run (X^2) twisted 0 = run (X^2) (scale twisted 3 s) 0 := by
  have direct : response twisted 0 3 = 0 := by
    simp (config := { decide := true }) [entry,twisted]
  have a : Acts twisted 1 0 := by
    apply (acts_iff _ (by decide : (0 : Fin 4) ≠ 1)).mpr
    simp (config := { decide := true }) [entry,twisted,Fin.sum_univ_three]
  have b : Acts twisted 3 1 := by
    apply (acts_iff _ (by decide : (1 : Fin 4) ≠ 3)).mpr
    simp (config := { decide := true }) [entry,twisted]
  have far : Beyond twisted 2 0 3 := by
    intro m lt h
    match m with
    | 0 => exact (by decide : (0 : Fin 4) ≠ 3) h
    | 1 =>
      obtain ⟨i,p,q⟩ := h
      have t : (0 : Fin 4) = i := p
      subst i
      exact ((acts_iff _ (by decide : (0 : Fin 4) ≠ 3)).mp q) direct
    | _ + 2 => omega
  have z : (response twisted ^ 2) 0 3 = 0 := by
    simp (config := { decide := true }) [sq,Matrix.mul_apply,Fin.sum_univ_four,entry,twisted,Fin.sum_univ_three]
    norm_num
  refine ⟨far,⟨1,⟨0,rfl,a⟩,b⟩,z,?_⟩
  intro s
  funext j
  have e := edge (B := twisted) ((X:ℝ[X])^2) (by decide : (0:Fin 4) ≠ 3)
    (by simpa using far) s j
  rw [natDegree_X_pow,z,mul_zero,zero_mul] at e
  exact sub_eq_zero.mp e

end
end Pulse
