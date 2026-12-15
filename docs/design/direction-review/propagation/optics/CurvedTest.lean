import GeneratorPassage
import LocalPause

/-! No conformal flatness assumption. The comparison still requires
isotropic expansion over the whole transverse space along each common ray. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {k l a u v : ℝ × V} {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {θ : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U}
  {F : LocalFrame U (ℝ × V)} {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {K A : U → ℝ × V} {s : U → ℝ}

open Maxwell.Cone
variable {X Y : ℝ → U} {C B H N : ℝ → ℝ} {t z : ℝ} {y : U}

variable [FiniteDimensional ℝ V]

theorem Detector.per_front (p : Detector F g s K A X C B) (i : t ∈ Ioo (0:ℝ) 1)
    (w : OpenBeam F g s K A (X t)) : HasDerivAt B (Real.sqrt (level g A (X t))) t := by
  obtain ⟨_,_,_,_,h,_⟩ := w
  obtain ⟨c,v,m,_,_,d,_,e⟩ := p.reads _ i
  rw [magnitude h m (normalized h.phase p.encounters i d)] at e
  exact e

def darkAt (g : Metric V) (K A : U → W) (x : U) :=
  ∀ v : W, 0 < v.1 → g.tensor v v = 1 → energy g K A x v = 0

def passage (F : LocalFrame U (ℝ × V)) (g : Metric V) (s : U → ℝ) (K A : U → W)
    (x y : U) :=
  Channel F g s K A x y ∨ darkAt g K A x ∧ darkAt g K A y

omit [FiniteDimensional ℝ V] in
theorem Detector.pause (p : Detector F g s K A X C B) (i : t ∈ Ioo (0:ℝ) 1)
    (h : darkAt g K A (X t)) : HasDerivAt B 0 t := by
  obtain ⟨c,v,_,m,k,_,_,d⟩ := p.reads t i
  rwa [h _ m k,Real.sqrt_zero,mul_zero] at d

variable (p : Detector F g s K A X C B) (q : Detector F g s K A Y H N)
  (w : ∀ t ∈ Ioo (0:ℝ) 1, passage F g s K A (X t) (Y t))
include p q w

theorem same_counts (other : Module.finrank ℝ (W) ≠ 4) :
    ∀ t ∈ Icc (0:ℝ) 1, Early B t = Early N t := by
  refine fun _ i => common_rate p.record q.record (fun t h => ?_) i
  rcases w t h with r|⟨f,l⟩
  · have e := r.equal other
    obtain ⟨γ,a,b,_,m,_⟩ := r
    have f := m 0 (left_mem_Icc.mpr zero_le_one)
    have l := m 1 (right_mem_Icc.mpr zero_le_one)
    rw [a] at f
    rw [b] at l
    have c := p.per_front h f
    rw [e] at c
    simpa only [sub_self] using c.sub (q.per_front h l)
  simpa only [sub_self] using (p.pause h f).sub (q.pause h l)

theorem single (d : B 1-B 0 ≠ N 1-N 0) : Module.finrank ℝ (W) = 4 :=
  Classical.byContradiction fun o => d (same_counts p q w o 1 (right_mem_Icc.mpr zero_le_one))

theorem scale_free (i : t ∈ Icc 0 1) (j : z ∈ Icc 0 1) {a b c d : ℝ}
    (m : contrast (units a b B) (units c d N) t z ≠ 0) : Module.finrank ℝ (W) = 4 := by
  by_contra other
  exact m (by rw [rescaled,no_contrast (same_counts p q w other) i j,mul_zero])

theorem local_readings {a c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (l : StrictMono U₁) (r : StrictMono U₂) (A₁ : 0 < a) (A₂ : 0 < c) (b d : ℝ)
    (other : Module.finrank ℝ (W) ≠ 4) (f : ℝ) :
    (localLog (U₁ ∘ C) (units a b B)).pauses f ↔
      (localLog (U₂ ∘ H) (units c d N)).pauses f := by
  rw [trace_units (l.comp_strictMonoOn p.ticks) A₁,trace_units (r.comp_strictMonoOn q.ticks) A₂]
  exact common_pauses (same_counts p q w other) f

end
end Radar.Optics
