import LineIndex

/-! The same integer multiplier clears the coordinates and dates
of every point and every test at once. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

def Fits (t : ℝ) (v : E 3) (n : ℕ) :=
  ∃ (d : ℤ) (x : Grid 3), (d:ℝ) = n*t ∧ grid 3 x = (n:ℝ) • v

theorem Fits.mult {t : ℝ} {v : E 3} {n m : ℕ} (h : Fits t v n) (d : n ∣ m) :
    Fits t v m := by
  obtain ⟨a,x,p,q⟩ := h
  obtain ⟨k,rfl⟩ := d
  refine ⟨(k:ℤ)*a,k • x,?_,?_⟩
  · push_cast
    rw [p]
    ring
  rw [map_nsmul,q,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_mul,mul_comm]

theorem shared {J : Type*} [Finite J] (v : J → E 3) (t : J → ℝ)
    (each : ∀ j, ∃ n, 0 < n ∧ Fits (t j) (v j) n) :
    ∃ m, 0 < m ∧ ∀ j, Fits (t j) (v j) m := by
  classical
  letI := Fintype.ofFinite J
  choose n pos ok using each
  exact ⟨∏ j, n j,Finset.prod_pos (fun j _ => pos j),
    fun j => (ok j).mult (Finset.dvd_prod_of_mem n (Finset.mem_univ j))⟩

theorem point_fits (i : ℕ) : ∃ n, 0 < n ∧ Fits 0 (point i) n := by
  refine ⟨1+(i+1)^2,by positivity,0,
    ![2*((i:ℤ)+1),1-((i:ℤ)+1)^2,0],by simp,?_⟩
  have h : 0 < 1+((i:ℝ)+1)^2 := by positivity
  ext j
  fin_cases j <;> simp [point,grid,px,py] <;> field_simp

theorem axis_fits (k : ℕ) : ∃ n, 0 < n ∧ Fits (distance k) (axis k) n := by
  refine ⟨2*(k+2),by positivity,((k:ℤ)+2)^2+1,
    ![0,0,((k:ℤ)+2)^2-1],?_,?_⟩
  · unfold distance len
    push_cast
    field_simp
  ext j
  fin_cases j <;> simp [axis,ht,grid]
  field_simp

end
end Relay.Deadline
