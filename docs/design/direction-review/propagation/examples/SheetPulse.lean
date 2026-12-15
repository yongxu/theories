import SheetCurrent

/-! Maxwell determines the radial falloff from the local
equations. Nonzero radiation determines the expansion rank.
Both implications hold pointwise, including at dark phases. -/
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
variable (q : (ℝ × V) → ℝ)

def ProfileAt (x : W) := ∃ t : ℝ, ∀ u, S.gradientTerm m q x u = t*S.α u
def Free (x : W) := Vacuum (S.frame m) (S.Ω m x) g x (S.emitter q)

theorem source_free (h : x ∈ S.zone) (d : DifferentiableAt ℝ q x) :
    S.Free m q x ↔ S.ProfileAt m q x ∧ (S.active = 2 ∨ q x = 0) := by
  rw [Free,emitter,vacuum_iff (S.levi m h) (S.direction_cov m x) (S.amplitude_cov m q d)]
  constructor
  · rintro ⟨p,t⟩
    have a : S.gradientTerm m q x S.a = 0 := by
      have i := t S.l
      rw [S.current,S.kl,S.al] at i
      simpa using i
    have r (u : W) : S.gradientTerm m q x u = S.gradientTerm m q x S.l*S.α u := by
      have z := p u S.l S.a
      rw [S.cyclic,S.kl,S.al,S.ka,S.aa,a] at z
      linarith
    refine ⟨⟨_,r⟩,?_⟩
    have i := t S.a
    rw [S.current,a,r S.k,S.kk,S.aa] at i
    have z := (S.positive h).ne'
    simp only [zero_mul,mul_zero,sub_zero,zero_add,mul_eq_zero,neg_eq_zero,one_ne_zero,
      z,or_false,sub_eq_zero] at i
    exact i.imp Eq.symm id
  rintro ⟨⟨t,r⟩,nz⟩
  constructor
  · intro u v w
    rw [S.cyclic,r,r,r]
    ring
  intro v
  rw [S.current,r S.a,r S.k,S.ka,S.kk]
  rcases nz with j|j <;> simp [j]

theorem pulse (h : x ∈ S.zone) (d : DifferentiableAt ℝ q x) (r : S.Free m q x) :
    PulseAt (S.frame m) g S.α (fun _ => S.k) (S.arm q) x (S.Ω m x) (S.L m x) (S.M m q x) := by
  refine ⟨h,S.levi m h,S.phase m h,⟨S.l,S.kl⟩,Eventually.of_forall (fun _ => S.kk),
    Eventually.of_forall ?_,S.direction_cov m x,S.amplitude_cov m q d,r⟩
  intro y
  rw [arm,map_smul]
  change q y • S.α S.a = 0
  rw [S.ka,smul_zero]

omit [FiniteDimensional ℝ V] in
theorem amplitude (x : W) :
    S.emitter q x = q x • polar g S.k S.a := by
  apply LinearMap.ext
  intro u
  rw [emitter,wave,arm,polar_apply,LinearMap.smul_apply,polar_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  module

theorem energy (x : W) :
    stress g (S.emitter q x) = q x ^ 2 • flux g S.k := by
  rw [S.amplitude,S.axes.beam.energy]

omit [FiniteDimensional ℝ V] in
theorem measured (x : W) : level g (S.arm q) x = q x ^ 2 := by
  rw [level,arm,map_smul g.tensor,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    S.axes.beam.2.2]
  ring

end Sheet
end
end Radar.Optics
