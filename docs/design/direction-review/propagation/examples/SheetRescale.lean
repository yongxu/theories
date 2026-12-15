import SheetAlone

/-! Unknown amplitude calibration can hide the coupling even
on a complete record. Rescale the actual field and solve the source
law again at the compensating coupling. -/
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
variable {q : (ℝ × V) → ℝ} {j Λ l : ℝ}

def multiply (l : ℝ) (q : W → ℝ) (y : W) := l*q y

theorem rescale_sample (q : W → ℝ) (x v b : W) (l : ℝ) :
    S.read m (multiply l q) x v b = (S.read m q x v b).units 1 (l^2) := by
  simp only [read,Sample.units,one_mul,S.observed,multiply,mul_pow,mul_assoc]

variable {S m}

theorem Solution.rescale (s : S.Solution m q j Λ) (i : x ∈ S.zone) (u : q x ≠ 0)
    (r : 0 < l) : S.Solution m (multiply l q) (j/l^2) Λ := by
  obtain ⟨a,n,c,M,f,d,k,e,z⟩ := s.forces i u
  have b : 0 < j/l^2 := div_pos a (sq_pos_of_pos r)
  refine Data.solution ⟨b,n,c,M,fun t => l*f t,fun t => (d t).const_mul l,?_,?_,z⟩
  · intro t
    have h : j/l^2*(l*f t)^2 = j*f t^2 := by field_simp
    rw [h]
    exact k t
  intro y h
  rw [multiply,e h,strength,strength,mul_assoc]

theorem scale_detector {X : ℝ → (ℝ × V)} {C B : ℝ → ℝ}
    (t : Detector (S.frame m) g S.α (fun _ => S.k) (S.arm q) X C B) (r : 0 < l) :
    Detector (S.frame m) g S.α (fun _ => S.k) (S.arm (multiply l q))
      X C (fun y => l*B y) := by
  refine ⟨t.encounters,t.clock,continuousOn_const.mul t.record,?_⟩
  intro s i
  obtain ⟨c,v,p,a,u,h,k,w⟩ := t.reads s i
  refine ⟨c,v,p,a,u,h,k,?_⟩
  have z : Optics.energy g (fun _ => S.k) (S.arm (multiply l q)) (X s) v =
      l^2 * Optics.energy g (fun _ => S.k) (S.arm q) (X s) v := by
    change S.matter (multiply l q) (X s) v v = l^2*S.matter q (X s) v v
    rw [S.observed,S.observed,multiply,mul_pow,mul_assoc]
  rw [z,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq r.le,mul_left_comm c l]
  exact w.const_mul l

end Sheet
end
end Radar.Optics
