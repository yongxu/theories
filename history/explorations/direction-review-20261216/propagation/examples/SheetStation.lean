import SheetTravel
import LocalGates

/-! A detector travelling along the null coordinate plane uses
its own proper time, including gravitational time dilation.
Compute the rate of the counter from the measured stress. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

open Maxwell.Cone
variable {R f : ℝ → ℝ} {s d : ℝ}

def station (R : ℝ → ℝ) (s : ℝ) := S.pointAt s (R s)

omit [FiniteDimensional ℝ V] in
theorem trajectory (r : HasDerivAt R d s) :
    HasDerivAt (S.station R) (S.l + d • S.k) s := by
  simpa only [one_smul] using (((hasDerivAt_id' s).smul_const S.l).add (r.smul_const S.k))

omit [FiniteDimensional ℝ V] in
theorem velocity_sq (t : ℝ) :
    g.tensor (S.l + t • S.k) (S.l + t • S.k) = 2*t := by
  have kl : g.tensor S.k S.l = 1 := S.kl
  have lk : g.tensor S.l S.k = 1 := S.lk
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    kl,lk,S.axes.beam.1,S.axes.ll]
  ring

theorem on_board (p : S.FutureAxes) (i : 0 < R s) (r : HasDerivAt R d s)
    {t : ℝ} (rate : t = d + S.B m (S.station R s)) (pos : 0 < t) :
    let c := Real.sqrt (2*t)
    ∃ v : W, 0 < c ∧ 0 < v.1 ∧ g.tensor v v = 1 ∧
      HasDerivAt (S.station R) (c • (S.frame m).vec (S.station R s) v) s := by
  let c := Real.sqrt (2*t)
  have u : 0 < c := Real.sqrt_pos.mpr (mul_pos zero_lt_two pos)
  refine ⟨c⁻¹ • (S.l + t • S.k),u,?_,?_,?_⟩
  · exact mul_pos (inv_pos.mpr u) (add_pos p.2 (mul_pos pos p.1))
  · rw [map_smul g.tensor,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      S.velocity_sq,← mul_assoc,← sq,inv_pow]
    rw [show c^2 = 2*t from Real.sq_sqrt (mul_pos zero_lt_two pos).le]
    exact inv_mul_cancel₀ (mul_pos zero_lt_two pos).ne'
  rw [map_smul,smul_inv_smul₀ u.ne',S.vec m (show S.station R s ∈ S.zone from S.at_positive s i)]
  simp only [map_add,map_smul,S.kl,S.kk,S.pk,S.pl,smul_zero,smul_eq_mul,
    mul_zero,add_zero,mul_one]
  convert S.trajectory r using 1
  rw [rate]
  module

omit [FiniteDimensional ℝ V] in
theorem station_level (i : 0 < R s) :
    Real.sqrt (level g (S.arm (S.strength f)) (S.station R s)) = |f s| / R s := by
  rw [S.measured,Real.sqrt_sq_eq_abs,station,strength,δ,S.at_phase,S.at_radius,
    abs_mul,abs_of_pos (inv_pos.mpr i),div_eq_mul_inv]

variable {m S} {j Λ : ℝ} {D N : ℝ → ℝ}

theorem Solution.reads (p : S.Solution m (S.strength f) j Λ) (a : S.FutureAxes)
    (r : ∀ s ∈ Ioo (0:ℝ) 1, 0 < R s) (c : Continuous D) (e : Continuous N)
    (move : ∀ s ∈ Ioo (0:ℝ) 1, ∃ d t, HasDerivAt R d s ∧ t = d + S.B m (S.station R s) ∧
      0 < t ∧ D s = Real.sqrt (2*t) ∧ N s = |f s| / R s) :
    Detector (S.frame m) g S.α (fun _ => S.k) (S.arm (S.strength f))
      (S.station R) (totalTo D) (totalTo N) := by
  refine ⟨fun s _ => S.at_phase s _, (total_cont c).continuousOn,(total_cont e).continuousOn,?_⟩
  intro s i
  obtain ⟨d,t,u,h,v,c₁,c₂⟩ := move s i
  obtain ⟨w,l,b,z,k⟩ := S.on_board m a (r _ i) u h v
  have y : S.station R s ∈ S.zone := S.at_positive s (r _ i)
  have pulse := S.pulse m _ y (p.regular _ y) (p.free _ y)
  rw [← c₁] at l k
  refine ⟨D s,w,l,b,z,k,total_deriv c s,?_⟩
  have ell := normalized pulse.phase (X := S.station R) (fun t _ => S.at_phase _ _) i k
  rw [magnitude pulse l ell,S.station_level (r s i),← c₂]
  exact total_deriv e s

end Sheet
end
end Radar.Optics
