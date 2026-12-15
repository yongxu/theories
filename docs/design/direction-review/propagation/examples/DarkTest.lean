import RelativeArms

/-! In the dark gap the field vanishes while two independent
sets of three tidal readings rule out every smooth positive
rescaling of flat spacetime. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Control
variable {n a b z : ℝ × V}

open Maxwell.Cone
variable [FiniteDimensional ℝ V] {S : Sheet g} {j : ℝ}

omit [FiniteDimensional ℝ V] in
theorem dark_profile (t : S.α x ∈ Gap) : S.strength flashes x = 0 := by
  have d : flashes (S.α x) = 0 := not_ne_iff.mp fun i => unlit t ((flashes_on _).mp i)
  rw [Sheet.strength,d,zero_mul]

theorem dark_tide (s : S.Rider v) (i : x ∈ S.zone) (t : S.α x ∈ Gap) (j : ℝ) :
    S.tide (Sheet.engine j) x v S.a = -Mass.amount j flashes (S.α x)/S.β x^3 := by
  have r : 0 < S.β x := i
  let M := Mass.fromPulse j smooth_flashes
  have z : deriv M.value (S.α x) = 0 := by
    have d : flashes (S.α x) = 0 := not_ne_iff.mp fun h => unlit t ((flashes_on _).mp h)
    change deriv (Mass.amount j flashes) (S.α x) = 0
    rw [(Mass.amount_rate j smooth_flashes.continuous _).deriv,d]
    ring
  rw [s.tide _ i]
  change S.J (M.make 0) x * _ + S.cross (M.make 0) x = _
  rw [Sheet.J,Sheet.cross,Sheet.b,Sheet.coord,M.dphase 0 _ r,M.dsize 0 _ r,z,Sheet.δ]
  change _ = -M.value (S.α x) / S.β x^3
  field_simp
  ring

theorem dark_test (s : S.Rider v) (d : S.Second b) (i : x ∈ S.zone) (t : S.α x ∈ Gap)
    (p : 0 < j) {l r : ℝ} (u : 0 < l) (w : 0 < r) :
    let R := S.curvature (Sheet.engine j) x
    S.emitter (S.strength flashes) x = 0 ∧
    mismatch (first R g v (S.turn v) S.a b l) (second R g v (S.turn v) S.a b r) < 0 := by
  have k := (gap_inside t).1.le
  have a : 0 < compare (S.curvature (Sheet.engine j) x) g v (Sheet.boost v b) S.a (S.turn v) := by
    rw [expands s d (Sheet.engine j) (Mass.fromPulse j smooth_flashes) 0 i (fun _ _ _ => rfl)]
    exact div_pos (mul_pos (by norm_num) (Mass.amount_pos p _ k)) (pow_pos (show 0 < S.β x from i) _)
  have y := s.reference (Sheet.engine j) d i
  refine ⟨by rw [S.amplitude,dark_profile t,zero_smul],?_⟩
  rw [reduce _ (v := v) (b := b) (show tide (S.curvature (Sheet.engine j) x) g
    (Sheet.boost v b) (Sheet.boost b v) = _ from y.2.trans y.1.symm)]
  apply mul_neg_of_pos_of_neg (mul_pos (mul_pos u w) a)
  change S.tide (Sheet.engine j) x v b < 0
  rw [y.1,dark_tide s i t]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Mass.amount_pos p _ k))
    (pow_pos (show 0 < S.β x from i) _)

end Control
end
end Radar.Optics
