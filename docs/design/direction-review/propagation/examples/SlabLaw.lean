import SlabProtocol

/-! Identify the raised Ricci and the source in the
dimension-independent formulation. At every event both traces
vanish, while the field and the null stress need not vanish. -/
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

variable [FiniteDimensional ℝ V] {x : ℝ × V}

theorem slab_geometry (i : x ∈ interval g K) : (scene p d).Geometry g x := by
  let F := (model g K d).frame
  have j := F.smooth_omega p i
  have q := beam_axes p.ee p.ea p.aa
  refine ⟨⟨F.torsion p x,F.metric p x⟩,fun v w => ?_,fun u v w => ?_,fun v w => ?_⟩
  · exact ((j.clm_apply (contDiffAt_const (c := v))).clm_apply
      (contDiffAt_const (c := w))).differentiableAt (by simp)
  · change F.D u (fun y => F.omega p y v w) x - F.D v (fun y => F.omega p y u w) x +
      F.omega p x u (F.omega p x v w) - F.omega p x v (F.omega p x u w) -
      F.omega p x (F.bracket x u v) w = F.riem p x u v w
    rw [F.D_fixed (j.clm_apply (contDiffAt_const (c := v))) u w,
      F.D_fixed (j.clm_apply (contDiffAt_const (c := u))) v w,F.D_fixed j,F.D_fixed j]
    rfl
  change g.tensor ((scene p d).Y x v) w = F.ricci p x v w
  rw [show F.ricci p x = _ from Radiation.ricci p d q.1 i]
  simp only [scene,LinearMap.smul_apply,smulRight_apply,map_smul,smul_eq_mul,flux_apply,mul_assoc]

theorem slab_gravity (x : ℝ × V) : LocalLaw g ((scene p d).Y x) ((scene p d).field x) 4 0 := by
  have q := beam_axes p.ee p.ea p.aa
  intro v w
  change _ = 4 * source g K A s x v w
  rw [source_apply d q]
  simp only [scene,map_smul,trace_smulRight,q.1,LinearMap.smul_apply,smul_eq_mul,smulRight_apply]
  ring

theorem zero_shift : (scene p d).Fixed 4 0 0 := by
  have q := beam_axes p.ee p.ea p.aa
  intro x _
  simp only [Split.Shift,scene,raised,field,q.square,map_smul,trace_smulRight,q.1,smul_eq_mul]
  ring

theorem slab_pure : (scene p d).Pure g := by
  intro x _
  exact ⟨K,A,_,beam_axes p.ee p.ea p.aa,rfl⟩

end
end Radar.Radiation.Signal
