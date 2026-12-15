import LocalStation

/-! Existence for regular fields and every allowed preparation.
No special clock or synchronized pair is required. -/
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

theorem Interacts.conduct (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (ready : (S.ambient m A).Ready) (a : S.SideLaunch u v) (f : e ≠ 0)
    (c : Jet σ 0 k z) (d : Jet τ 0 l b) (w : 0 < k) (y : 0 < l) :
    ∃ R, S.FieldReport m A x R ∧ ∃ p : Trials L x u v e, p.Reports g σ τ R := by
  have o : x ∈ (S.ambient m A).frame.region := i
  obtain ⟨c₁⟩ := ready.launch o u 0
  obtain ⟨c₂⟩ := ready.launch o v 0
  obtain ⟨r₁⟩ := ready.launch o u e
  obtain ⟨r₂⟩ := ready.launch o v e
  let p : Trials L x u v e := ⟨c₁,c₂,r₁,r₂⟩
  obtain ⟨R,m',_⟩ := h.local_report a f c d w y p
  exact ⟨R,⟨u,v,e,σ,τ,k,l,z,b,a,f,c,d,w,y,p,m'⟩,p,m'⟩

theorem Interacts.report (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (ready : (S.ambient m A).Ready) (one : S.k.1 = 1) : ∃ R, S.FieldReport m A x R := by
  have c : Jet (fun t : ℝ => t) 0 1 0 :=
    ⟨rfl,fun _ => 1,rfl,Eventually.of_forall hasDerivAt_id',hasDerivAt_const _ _⟩
  obtain ⟨R,m',_⟩ := h.conduct i ready (prepare one S.center) one_ne_zero c c one_pos one_pos
  exact ⟨R,m'⟩

end Sheet
end
end Radar.Optics
