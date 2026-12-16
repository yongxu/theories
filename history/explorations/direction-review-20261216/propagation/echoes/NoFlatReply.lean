import BoundaryRead
import ClockSupport
import ProperTime

/-! A local timing inequality for an inertial central clock in a
flat coordinate patch. The proper clock returning the signals can turn
and accelerate. The two clock origins and all directions are free. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)} {C R : Clock A.flat.frame p} {d m : ℝ}

private theorem inequality {u z w : W} {x y k : ℝ}
    (fu : Future u) (unit : g.tensor u u = 1)
    (fz : Future z) (fw : Future w) (nz : g.tensor z z = 0) (nw : g.tensor w w = 0)
    (outward : 0 ≤ g.tensor ((x+k) • u - z) ((x+k) • u - z))
    (final : g.tensor ((y+k) • u - w) ((y+k) • u - w) = 0)
    (one : 0 < x+k) (two : 0 < y+k) (hy : 0 ≤ y) :
    g.tensor (z+w-k • u) (z+w-k • u) ≤ x*y := by
  have a : 2 * g.tensor u z - k ≤ x := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,g.tensor_symm z u,nz,unit] at outward
    by_contra! neg
    linarith only [outward,mul_lt_mul_of_pos_left neg one]
  have b : y = 2 * g.tensor u w - k := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,g.tensor_symm w u,nw,unit] at final
    apply mul_left_cancel₀ two.ne'
    linarith only [final]
  have j := mul_le_mul_of_nonneg_right a hy
  rw [b] at j ⊢
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,g.tensor_symm z u,g.tensor_symm w u,g.tensor_symm w z,
    nz,nw,unit]
  linarith only [j,null_upper fu unit fz fw nz nw]

theorem Exchange.flat_bound {s u j k r v : ℝ} (h : Exchange C R s u j k r v)
    (free : C.Free) (sj : s < j) (uk : u < k)
    (rv : r < v) : (v-r)^2 ≤ (u-s)*(k-j) := by
  obtain ⟨start,i,a,b,c,last⟩ := h
  have jk : j ≤ k := by
    by_contra! early
    have line := R.reach a.1 c.1 rv.le
    exact b.2.2 k last.1 early (line.join last.2.1)
  let U := C.vel u
  let z := C.pos j - R.pos r
  let w := R.pos v - C.pos u
  have outward : R.pos r - C.pos s = ((u-s)+(j-u)) • U - z := by
    unfold U z
    rw [show (u-s)+(j-u)=j-s by ring,← C.displacement free i start b.1]
    abel
  have back : C.pos k - R.pos v = ((k-j)+(j-u)) • U - w := by
    unfold U w
    rw [show (k-j)+(j-u)=k-u by ring,← C.displacement free i i last.1]
    abel
  have length : z+w-(j-u) • U = R.pos v - R.pos r := by
    unfold U z w
    rw [← C.displacement free i i b.1]
    abel
  have first : 0 ≤ g.tensor (R.pos r - C.pos s) (R.pos r - C.pos s) :=
    ((g.future_iff _).mp (needed p (A := A.flat) a.2.1)).2
  have endpt := last.boundary i uk
  rw [outward] at first
  rw [back] at endpt
  have bound := inequality (C.future _ i) (C.normalized _ i)
    (needed p (A := A.flat) b.2.1) (needed p (A := A.flat) c.2.1)
    (b.boundary start sj) (c.boundary a.1 rv)
    first endpt (by linarith) (by linarith) (sub_nonneg.mpr jk)
  change g.tensor (z+w-(j-u) • U) (z+w-(j-u) • U) ≤ _ at bound
  rw [length] at bound
  exact (R.chord a.1 c.1 rv).trans bound

theorem Tape.flat_bound (h : Tape C R d m t)
    (free : C.Free) (pos : 0 < d) (elapsed : 0 < m) : m^2 ≤ d*(t-d) := by
  have copy := h
  obtain ⟨_,_,a,b,c,j⟩ := copy
  have dt : d ≤ t := by
    by_contra! early
    have line := R.reach a.1 c.1 elapsed.le
    exact b.2.2 t j.1 early (line.join j.2.1)
  simpa using Exchange.flat_bound h free (by linarith) (pos.trans_le dt) elapsed

theorem Log.flat_bound (h : Log C R d t) (free : C.Free)
    (pos : 0 < d) : 2*d ≤ t := by
  have r := Tape.flat_bound h free pos pos
  apply le_of_mul_le_mul_left _ pos
  linarith

end
end Radar.Gradiometer
