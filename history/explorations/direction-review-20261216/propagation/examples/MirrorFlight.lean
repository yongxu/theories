import ScaleMirror

/-! The second neutral reflector follows the same metric,
with no steering. Certify an actual neutral test probe in
proper time, then discard its time labels. -/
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

def stretch (c s t : ℝ) := readAt s (c*t)
def spanTime (c s : ℝ) := Ioo (elapsed s (-1)/c) (elapsed s 1/c)

include hc
theorem span_iff (s t : ℝ) : t ∈ spanTime c s ↔ c*t ∈ duration s := by
  have k := one_pos.trans hc
  simp only [spanTime,duration,mem_Ioo,div_lt_iff₀ k,lt_div_iff₀ k,mul_comm c]

include d
theorem stretch_d (j : t ∈ spanTime c s) :
    HasDerivAt (stretch c s) ((length s (stretch c s t)^2/c)⁻¹) t := by
  have b := read_d d ((span_iff hc _ _).mp j)
  have i : HasDerivAt (fun x : ℝ => c*x) c t := by simpa using (hasDerivAt_id' t).const_mul c
  unfold stretch
  convert b.comp t i using 1
  rw [inv_div,div_eq_mul_inv,mul_comm]

theorem start : stretch c s 0 = 0 ∧ 0 ∈ spanTime c s := by
  rw [stretch,span_iff hc,mul_zero]
  exact at_zero d

variable [FiniteDimensional ℝ V]

theorem moves (j : t ∈ spanTime c s) :
    HasDerivAt (guide e c s ∘ stretch c s)
      ((scene p d).frame.vec (guide e c s (stretch c s t)) (drift e c s (stretch c s t))) t := by
  have i : stretch c s t ∈ slab := (runs d ((span_iff hc _ _).mp j)).1
  have h := (guide_d d hc e _).scomp t (stretch_d d hc j)
  have k : (model g K d).rate (guide e c s (stretch c s t)) = (length s (stretch c s t))⁻¹ := by
    simp only [model,factor,along p,length]
  change HasDerivAt _ ((model g K d).frame.vec _ _) t
  rw [(model g K d).vec (valid p c s i),k,drift]
  convert h using 1
  have a := (positive d i).ne'
  have h' := one_pos.trans hc
  rw [smul_smul,smul_smul]
  congr 1
  field_simp

theorem free_d (j : t ∈ spanTime c s) :
    HasDerivAt (drift e c s ∘ stretch c s)
      (-(scene p d).Ω (guide e c s (stretch c s t)) (drift e c s (stretch c s t))
        (drift e c s (stretch c s t))) t := by
  have i : stretch c s t ∈ slab := (runs d ((span_iff hc _ _).mp j)).1
  have y := (drift_d p d hc i).scomp t (stretch_d d hc j)
  have n : length s (stretch c s t)^2/c ≠ 0 :=
    (div_pos (sq_pos_of_pos (positive d i)) (one_pos.trans hc)).ne'
  rwa [inv_smul_smul₀ n] at y

def shuttle : (scene p d).Probe 0 (launch e c) 0 where
  domain := spanTime c s
  opened := isOpen_Ioo
  connected := isPreconnected_Ioo
  now := (start d hc).2
  path := guide e c s ∘ stretch c s
  speed := drift e c s ∘ stretch c s
  start := by simp [Function.comp_apply,(start d hc).1,guide,elapsed]
  initial := by rw [Function.comp_apply,(start d hc).1,rest]
  moves := by
    refine ⟨fun t j => valid p c s (runs d ((span_iff hc _ _).mp j)).1,fun _ j => moves p d hc j,
      fun t j => ?_⟩
    rw [Pi.zero_apply,zero_smul,add_zero,zero_sub]
    exact free_d p d hc j

theorem located_guide (r : ℝ) : (shuttle p d hc).path (elapsed s r/c) = guide e c s r := by
  simp only [shuttle,Function.comp_apply,stretch,show c*(elapsed s r/c) = elapsed s r by
    field_simp [(one_pos.trans hc).ne'],read_back d]

end
end Radar.Radiation.Signal
