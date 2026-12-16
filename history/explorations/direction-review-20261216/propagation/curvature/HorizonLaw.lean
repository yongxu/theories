import OpticalArea
import HeatBalance
import ContractedBianchi
import Invisible

/-! Local horizon experiments with independent past schedules.
Both the measured area and the flux use the same geodesic family.
The Ricci tensor, its symmetry and its divergence are outputs of
the smooth frame computation. -/
namespace Radar.LocalFrame
noncomputable section
open Horizon Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {e a b : V}
  (p : g.Basis3 e a b) (T : Field U V)

structure Trial (x : U) (k : ℝ × V) where
  ray : F.Ray p x k
  spread : ray.PencilData
  record : Experiment
  area : record.area = spread.pencil.area
  flux : ∀ᶠ s in 𝓝 (0:ℝ), record.stress s =
    T (ray.path s) (ray.tangent (ray.path s)) (ray.tangent (ray.path s))
  sample : ℕ → ℝ
  past : Tendsto sample atTop (𝓝[<] (0:ℝ))

variable {F p T} {x : U} {k : ℝ × V}

theorem Trial.measure (L : F.Trial p T x k) (h : x ∈ F.region) (one : k.1 = 1) :
    Rest L.record.area (-F.ricci p x k k * L.record.area 0) := by
  rw [L.area]
  exact L.spread.focus h one

theorem Trial.source (L : F.Trial p T x k) : L.record.stress 0 = T x k k := by
  simpa only [L.ray.origin,L.ray.atEvent] using L.flux.self_of_nhds

theorem Trial.balance (L : F.Trial p T x k) (h : x ∈ F.region) (one : k.1 = 1)
    (K : Constants) :
    K.Balanced L.record L.sample ↔ F.ricci p x k k = K.coupling * T x k k := by
  rw [K.balance_iff L.record (L.measure h one) L.past,L.source]

variable (F p T)

abbrev Observations :=
  ∀ (x : U), x ∈ F.region → ∀ i : Fin 9, F.Trial p T x (Metric.rays e a b i)

variable {F p T} (L : F.Observations p T) (K : Constants)

def Balance (L : F.Observations p T) (K : Constants) :=
  ∀ (x : U) (h : x ∈ F.region) (i : Fin 9), K.Balanced (L x h i).record (L x h i).sample

theorem balance_nine : Balance L K ↔ (F.patch p).Nine e a b (F.ricci p) T K.coupling := by
  exact ⟨fun d x h i => ((L x h i).balance h (p.lightlike i).1 K).mp (d x h i),
    fun q x h i => ((L x h i).balance h (p.lightlike i).1 K).mpr (q x h i)⟩

theorem from_nine_iff (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b)
    {T : Field U V} {κ : ℝ} (pos : κ ≠ 0) (live : F.region.Nonempty) (smooth : (F.patch p).Smooth T)
    (sym : ∀ y ∈ F.region, ∀ u v, T y u v = T y v u) :
    (F.patch p).Conserved e a b T ∧ (F.patch p).Nine e a b (F.ricci p) T κ ↔
      ∃! Λ : ℝ, (F.patch p).Einstein e a b (F.ricci p) T κ Λ := by
  have b := F.contracted_bianchi p
  have s := F.ricci_differentiable p
  constructor
  · rintro ⟨c,h⟩
    have r (y) (hy : y ∈ F.region) (u v : ℝ × V) :
        Patch.residual (F.ricci p) T κ y u v =
          Patch.residual (F.ricci p) T κ y v u := by
      simp only [Patch.residual,LinearMap.sub_apply,LinearMap.smul_apply,
        F.ricci_sym p hy u v,sym y hy u v]
    obtain ⟨Λ,z⟩ := (F.patch p).from_nine p s smooth b c r h
    exact ⟨Λ,z,fun _ q => (F.patch p).unique_constant live q z⟩
  · rintro ⟨Λ,z,_⟩
    exact ⟨(F.patch p).must_conserve p s smooth b pos z,
      (F.patch p).gives_nine p z⟩

theorem horizon_law (live : F.region.Nonempty) (smooth : (F.patch p).Smooth T)
    (sym : ∀ y ∈ F.region, ∀ u v, T y u v = T y v u) :
    (F.patch p).Conserved e a b T ∧ Balance L K ↔
      ∃! Λ : ℝ, (F.patch p).Einstein e a b (F.ricci p) T K.coupling Λ := by
  rw [balance_nine]
  exact F.from_nine_iff p K.positive.ne' live smooth sym

end
end Radar.LocalFrame
