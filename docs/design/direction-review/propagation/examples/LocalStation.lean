import FourTrials
import DimensionRatio

/-! The station report contains only four cuts on observed
relations. The clock jets here are conditions of the theorem,
not inputs to the calculation of the result. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

variable {y : ℝ × V}
local notation "Y" => (S.raisedRic m)
local notation "G" => (S.baseRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)
local notation "M" => (S.magnetic A)
local notation "N" => (Module.finrank ℝ (LinearMap.range S.P))

open Extra.Model
variable {σ τ : ℝ → ℝ} {s t k l z b e : ℝ} {R R' : LocalRatios}
local notation "L" => (S.ambient m A)

def FieldReport (S : Sheet g) (m : Potential) (A : W → (Op)) (x : W) (R : LocalRatios) :=
  ∃ u v e σ τ k l z b, S.SideLaunch u v ∧ e ≠ 0 ∧ Jet σ 0 k z ∧ Jet τ 0 l b ∧
    0 < k ∧ 0 < l ∧ ∃ p : Trials (S.ambient m A) x u v e, p.Reports g σ τ R

theorem Interacts.local_report (h : S.Interacts m A κ)
    (a : S.SideLaunch u v) (f : e ≠ 0)
    (c : Jet σ 0 k z) (d : Jet τ 0 l b) (i : 0 < k) (j : 0 < l)
    (p : Trials L x u v e) :
    ∃ R, p.Reports g σ τ R ∧ S.ReadsAt A x R := by
  obtain ⟨_,w⟩ := interacts_iff.mp h
  obtain ⟨r,h',n⟩ := a.factor
  obtain ⟨R,y,t⟩ := p.result w.compatible (S.tight m) a.rider.unit a.first a.unit
    a.second a.apart h' n c d i j f
  exact ⟨R,y,u,v,a,t⟩

theorem Interacts.realized (h : S.Interacts m A κ) (c : S.FieldReport m A x R) :
    S.ReadsAt A x R := by
  obtain ⟨u,v,e,σ,τ,k,l,z,b,a,f,c,d,i,j,p,y⟩ := c
  obtain ⟨T,w,z'⟩ := h.local_report a f c d i j p
  rw [y.unique w]
  exact z'

theorem Interacts.four_by_echo (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (d : S.Next x y) (a : S.FieldReport m A x R) (c : S.FieldReport m A y R')
    (p : R.Usable) :
    R'.Matches R ↔ Module.finrank ℝ (W) = 4 :=
  h.test_dimension i d (h.realized a) (h.realized c) p

end Sheet
end
end Radar.Optics
