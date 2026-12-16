import ConeBounds

/-! The two endpoints approach the launch together. Their
difference may be of much smaller order than their individual
displacements. Control the error relative to that difference. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

open LocalFrame
variable {F : LocalFrame U (ℝ × V)} {x : U} {w : ℝ × V}
  {c j : ℝ → U} {r : ℝ → ℝ}

structure LimitRay (F : LocalFrame U (ℝ × V)) (x : U) (r : ℝ → ℝ)
    (c j : ℝ → U) (w : W) : Prop where
  pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < r t
  near : Tendsto c (𝓝[>] 0) (𝓝 x)
  far : Tendsto j (𝓝[>] 0) (𝓝 x)
  ray : Tendsto (fun t => r t • (j t - c t)) (𝓝[>] (0:ℝ)) (𝓝 (F.vec x w))

namespace LimitRay

omit [NormedSpace ℝ V] in
theorem rate {b : ℝ} (p : 0 < b) (w : W) :
    ∃ a : ℝ, 0 < a ∧ a * ‖w‖ < b := by
  have n : 0 < ‖w‖+1 := by positivity
  refine ⟨b/(‖w‖+1),div_pos p n,?_⟩
  rw [div_mul_eq_mul_div,(div_lt_iff₀ n)]
  linarith

variable (d : LimitRay F x r c j w)
include d

theorem read :
    Tendsto (fun t => r t • F.back x (j t - c t)) (𝓝[>] (0:ℝ)) (𝓝 w) := by
  simpa only [Function.comp_def,map_smul,F.retract] using
    ((F.back x).continuous.tendsto _).comp d.ray

theorem value :
    Tendsto (fun t => slack (r t • F.back x (j t - c t))) (𝓝[>] (0:ℝ)) (𝓝 (slack w)) :=
  d.read.fst_nhds.sub d.read.snd_nhds.norm

theorem arrives (g : Metric V) (i : x ∈ F.region) (m : 0 < slack w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), F.Reaches g (c t) (j t) := by
  obtain ⟨a,p,q⟩ := rate m w
  obtain ⟨b,z,u⟩ := inner_path i g p
  have l := ((d.read.norm.const_mul a).eventually_lt d.value q)
  filter_upwards [d.near.eventually (Metric.ball_mem_nhds x z),
    d.far.eventually (Metric.ball_mem_nhds x z),d.pos,l] with t h k n e
  apply u _ h _ k
  rw [slack_scale _ n.le,norm_smul,Real.norm_eq_abs,abs_of_pos n,mul_left_comm] at e
  exact (lt_of_mul_lt_mul_left e n.le).le

theorem misses (h : F.Tight g) (i : x ∈ F.region)
    (b : ∀ᶠ t in 𝓝[>] (0:ℝ), F.Reaches g x (c t)) (m : slack w < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬F.Reaches g (c t) (j t) := by
  obtain ⟨a,p,q⟩ := rate (neg_pos.mpr m) w
  have l := d.value.eventually_lt (d.read.norm.const_mul a).neg (by linarith : slack w < -(a*‖w‖))
  filter_upwards [b,d.far.eventually (h.outer i p),d.pos,l] with t y k n e
  intro path
  have z := mul_le_mul_of_nonneg_left (k _ y path) n.le
  rw [slack_scale _ n.le,norm_smul,Real.norm_eq_abs,abs_of_pos n,mul_left_comm a,
    ← mul_neg] at e
  exact e.not_ge z

end LimitRay
end
end Radar.Optics.Extra
