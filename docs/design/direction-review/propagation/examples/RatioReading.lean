import LocalRatios

/-! A pair of weighted scores cancels both clock rates and the size of the boost.
If it is positive and different from one, all directions
participate. No timelike curvature trace is read. -/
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

variable {R : LocalRatios}

def ReadsAt (S : Sheet g) (A : W → (Op)) (x : W) (R : LocalRatios) :=
  ∃ u v, S.SideLaunch u v ∧
    R.Evaluates (g.tensor u v) (electricSq g (A x) u) (electricSq g (A x) v)

theorem Interacts.factors (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.ReadsAt A x R) :
    ∃ s : ℝ, 0 < s ∧ R.top = s*M x ∧ (M x ≠ 0 → R.bottom = s*(q x)^2) := by
  obtain ⟨u,v,a,t⟩ := e
  rw [h.tilt_difference i a] at t
  obtain ⟨s,z,c,b⟩ := LocalRatios.weights t
  exact ⟨s,z,c,fun f => by rw [b,h.clean_reading i a.rider f]⟩

theorem Interacts.both (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.ReadsAt A x R) : R.Both ↔ q x ≠ 0 ∧ 0 < M x := by
  obtain ⟨s,z,c,b⟩ := h.factors i e
  constructor
  · rintro ⟨l,t⟩
    rw [c] at l
    have p := pos_of_mul_pos_right l z.le
    rw [b p.ne'] at t
    exact ⟨fun a => by simp [a] at t,p⟩
  rintro ⟨l,t⟩
  exact ⟨c.symm ▸ mul_pos z t,(b t.ne').symm ▸ mul_pos z (sq_pos_of_ne_zero l)⟩

theorem Interacts.usable (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.ReadsAt A x R) :
    R.Usable ↔ q x ≠ 0 ∧ 0 < M x ∧ M x ≠ (q x)^2 := by
  obtain ⟨s,z,c,b⟩ := h.factors i e
  rw [LocalRatios.Usable,h.both i e]
  constructor
  · rintro ⟨⟨l,t⟩,r⟩
    exact ⟨l,t,fun j => r (by rw [c,b t.ne',j])⟩
  rintro ⟨l,t,r⟩
  refine ⟨⟨l,t⟩,fun j => r (mul_left_cancel₀ z.ne' ?_)⟩
  rw [← c,← b t.ne',j]

theorem Interacts.excludes (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.ReadsAt A x R) (p : R.Usable) : S.Full := by
  by_contra a
  exact ((h.usable i e).mp p).2.2 (eq_neg_of_add_eq_zero_left (h.hidden_balance a i)).symm

end Sheet
end
end Radar.Optics
