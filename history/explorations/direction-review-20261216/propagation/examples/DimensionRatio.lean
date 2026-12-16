import RatioReading

/-! No distance calibration between the two experiments.
Only the second station lying strictly farther along the same
outgoing generator is needed for the equality test. -/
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

variable {R T' : LocalRatios}

omit [FiniteDimensional ℝ V] in
theorem Next.separation (e : S.Next x y) (i : x ∈ S.zone) :
    1 < S.β y / S.β x := (one_lt_div (show 0 < S.β x from i)).mpr e.grows

theorem Interacts.remains (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.Next x y) (a : S.ReadsAt A x R) (b : S.ReadsAt A y T')
    (p : R.Both) : T'.Both := by
  obtain ⟨l,t⟩ := (h.both i a).mp p
  apply (h.both (e.inside i) b).mpr
  refine ⟨h.still_electric i e l,?_⟩
  rw [← h.magnetic_scale i e] at t
  exact pos_of_mul_pos_right t (pow_nonneg (zero_lt_one.trans (e.separation i)).le _)

theorem Interacts.ratio_law (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.Next x y) (a : S.ReadsAt A x R) (b : S.ReadsAt A y T')
    (p : R.Both) :
    (S.β y / S.β x)^4 * (T'.top*R.bottom) =
      (S.β y / S.β x)^(2*N) * (R.top*T'.bottom) := by
  have l := ((h.both i a).mp p).2.ne'
  obtain ⟨s,_,c,f⟩ := h.factors i a
  obtain ⟨t,_,d,w⟩ := h.factors (e.inside i) b
  rw [c,d,f l,w (h.still_magnetic i e l),← h.magnetic_scale i e,← h.electric_scale i e]
  rw [mul_comm 2 N,pow_mul,mul_pow]
  ring

theorem Interacts.test_dimension (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.Next x y) (a : S.ReadsAt A x R) (b : S.ReadsAt A y T')
    (p : R.Usable) :
    T'.Matches R ↔ Module.finrank ℝ (W) = 4 := by
  have z := (S.all_iff.mp (h.excludes i a p))
  rw [S.active_rank] at z
  have r := h.ratio_law i e a b p.1
  constructor
  · intro t
    unfold LocalRatios.Matches at t
    rw [t] at r
    have c := mul_right_cancel₀ (mul_pos p.1.1 (h.remains i e a b p.1).2).ne' r
    have w : 4 = 2*N := (pow_right_strictMono₀ (e.separation i)).injective c
    have d : N = 2 := by omega
    exact (S.all_four (by rw [S.active_rank,d];norm_num)).mp (h.excludes i a p)
  intro t
  rw [t] at z
  have d : N = 2 := by
    have w : (N : ℝ) = 2 := by norm_num at z; linarith
    exact_mod_cast w
  rw [d] at r
  exact mul_left_cancel₀ (pow_ne_zero _ (zero_lt_one.trans (e.separation i)).ne') r

end Sheet
end
end Radar.Optics
