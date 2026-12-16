import SpacelikePeriod
import CylinderLines

/-! Split all integer windings into the two possible sides of the
cylinder. Upper bounds on departure and lower bounds on return
are sufficient to test the earliest readings. -/
namespace Radar.Gradiometer.Cylinder
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d B : ℝ} (hd : 0 < d) (hB : 0 < B)

theorem departure {s r : ℝ}
    (w : (circle p hd hB).Reach ((central p).pos s) ((remote p d hB).pos r)) :
    s ≤ -d+B⁻¹*r ∨ s ≤ -B*d+B*r := by
  rw [origin,on_line,criterion] at w
  obtain ⟨n,i,j⟩ := w
  by_cases le : n ≤ 0
  · have a : (n:ℝ) ≤ 0 := by exact_mod_cast le
    left
    linarith only [i,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*d) a]
  · have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    right
    linarith only [j,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*d*B)]

theorem return_bound {r j : ℝ}
    (w : (circle p hd hB).Reach ((remote p d hB).pos r) ((central p).pos j)) :
    B*d+B*r ≤ j ∨ d+B⁻¹*r ≤ j := by
  rw [origin,on_line,criterion] at w
  obtain ⟨n,i,k⟩ := w
  by_cases le : 0 ≤ n
  · have a : 0 ≤ (n:ℝ) := by exact_mod_cast le
    left
    linarith only [k,mul_nonneg (by positivity : 0 ≤ 2*d*B) a]
  · have a : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    right
    linarith only [i,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*d)]

theorem leaves {s r : ℝ} (n : ℤ)
    (i : -d+B⁻¹*r ≤ s) (j : -B*d+B*r ≤ s)
    (a : s ≤ -d+B⁻¹*r+2*d*n)
    (b : s ≤ B*d+B*r-2*d*B*n) :
    (circle p hd hB).Hit ((central p).pos s) (remote p d hB) r := by
  refine ⟨mem_univ _,?_,?_⟩
  · rw [origin,on_line,criterion]
    exact ⟨n,a,b⟩
  · intro t _ lt w
    rcases departure p hd hB w with u|v
    · linarith only [u,i,mul_lt_mul_of_pos_left lt (inv_pos.mpr hB)]
    · linarith only [v,j,mul_lt_mul_of_pos_left lt hB]

theorem returns {r s : ℝ} (n : ℤ)
    (i : s ≤ B*d+B*r) (j : s ≤ d+B⁻¹*r)
    (a : -d+B⁻¹*r ≤ s+2*d*n)
    (b : B*d+B*r ≤ s-2*d*B*n) :
    (circle p hd hB).Hit ((remote p d hB).pos r) (central p) s := by
  refine ⟨mem_univ _,?_,?_⟩
  · rw [origin,on_line,criterion]
    exact ⟨n,a,b⟩
  · intro t _ lt w
    rcases return_bound p hd hB w with u|v <;> linarith

end
end Radar.Gradiometer.Cylinder
