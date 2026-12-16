import SlabVerdict
import SlabThreshold

/-! A second neutral test body. Its velocity points along
the original longitudinal plane. Its round trip from the
observer multiplies the observer's proper time by the square of the initial longitudinal rate in
both metrics. The body does not need to read or display time. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable {c : ℝ} (hc : 1 < c)

def guide (e : V) (c s r : ℝ) : W :=
  r • O + (elapsed s r/(2*c^2)-r/2) • ((1,e) : W)

def runner (e : V) (c s r : ℝ) : W :=
  c • O + (length s r^2/(2*c)-c/2) • ((1,e) : W)

def drift (e : V) (c s r : ℝ) : W := (length s r)⁻¹ • runner e c s r

def launch (e : V) (c : ℝ) : W :=
  c • O + (1/(2*c)-c/2) • ((1,e) : W)

theorem rest (e : V) (s : ℝ) : drift e c s 0 = launch e c := by
  ext <;> norm_num [launch,drift,length,runner]

include p
theorem along (s r : ℝ) : g.tensor K (guide e c s r) = r := by
  have h := (beam_axes p.ee p.ea p.aa).1
  have w : g.tensor K O = 1 := by simp [Metric.tensor_apply]
  simp only [guide,map_add,map_smul,smul_eq_mul,h,w,mul_zero,mul_one,add_zero]

theorem valid (c s : ℝ) (i : r ∈ slab) : guide e c s r ∈ interval g K := by
  simp only [interval,mem_inter_iff,mem_setOf_eq,along p]
  exact i

theorem pace (s r : ℝ) : g.tensor K (runner e c s r) = c := by
  have h := (beam_axes p.ee p.ea p.aa).1
  have w : g.tensor K O = 1 := by simp [Metric.tensor_apply]
  simp only [runner,map_add,map_smul,smul_eq_mul,h,w,mul_zero,mul_one,add_zero]

include hc
theorem magnitude (s r : ℝ) :
    g.tensor (runner e c s r) (runner e c s r) = length s r ^ 2 := by
  have v := form p c (length s r^2/(2*c)-c/2) 0
  simp only [zero_smul,add_zero] at v
  rw [runner,v]
  have hc' : 0 < c := one_pos.trans hc
  field_simp
  ring

include d
theorem proper (i : r ∈ slab) : g.tensor (drift e c s r) (drift e c s r) = 1 := by
  simp only [drift,map_smul,LinearMap.smul_apply,smul_eq_mul,magnitude p hc]
  have w := (positive d i).ne'
  field_simp

omit p in
theorem guide_d (e : V) (r : ℝ) :
    HasDerivAt (guide e c s) (c⁻¹ • runner e c s r) r := by
  have y := hasDerivAt_id' r
  convert (y.smul_const O).add ((((elapsed_d d r).hasDerivAt.div_const (2*c^2)).sub
    (y.div_const 2)).smul_const ((1,e) : W)) using 1
  unfold runner
  have hc' : 0 < c := one_pos.trans hc
  match_scalars <;> field_simp

variable [FiniteDimensional ℝ V]
theorem drift_d (i : r ∈ slab) :
    HasDerivAt (drift e c s)
      ((length s r^2/c) • (-(scene p d).Ω (guide e c s r) (drift e c s r) (drift e c s r))) r := by
  have y := (positive d i).ne'
  have b : HasDerivAt (runner e c s) ((-(s*length s r)/c) • K) r := by
    convert (((((length_d s r).pow 2).div_const (2*c)).sub_const (c/2)).smul_const K).const_add
      (c • O) using 1
    norm_num
    constructor
    · ring
    module
  have u := ((length_d s r).inv y).smul b
  have j := valid p c s i
  have hc' : 0 < c := one_pos.trans hc
  have k : (model g K d).rate (guide e c s r) = (length s r)⁻¹ := by
    simp only [model,factor,along p,length]
  convert u using 1
  simp only [scene,(gradient d g K).omega p j,proper p d hc i,B,k]
  simp only [drift,map_smul g.tensor,LinearMap.smul_apply,map_smul,smul_eq_mul,pace p,Pi.inv_apply]
  match_scalars <;> field_simp

end
end Radar.Radiation.Signal
