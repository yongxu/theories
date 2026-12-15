import FewestPulses

/-! Finite error margins and changes of units. The interval bounds
concern recorded durations. They do not authorize propagation
delays, missed earlier signals, or non-inertial motion. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)} {C R : Clock A.flat.frame p}
  {s u w j k l r v : ℝ}

theorem Exchange.interval_test (h : Exchange C R s u j k r v)
    (free : C.Free) (sj : s < j) (uk : u < k)
    (rv : r < v) (su : s ≤ u) (jk : j ≤ k)
    {E D M : ℝ} (i : u-s ≤ E) (a : k-j ≤ D) (b : M ≤ v-r) (pos : 0 ≤ M) :
    M^2 ≤ E*D :=
  (pow_le_pow_left₀ pos b 2).trans ((h.flat_bound free sj uk rv).trans
    (mul_le_mul i a (sub_nonneg.mpr jk) ((sub_nonneg.mpr su).trans i)))

theorem Echo.interval_test (free : C.Free) (turn : R.Free)
    (first : Echo C R s j) (middle : Echo C R u k) (last : Echo C R w l)
    (jk : j < k) (kl : k < l) {U L P : ℝ}
    (i : j-s ≤ U) (a : L ≤ k-u) (b : l-w ≤ P) :
    L ≤ max U P :=
  a.trans ((Echo.no_peak free turn first middle last jk kl).trans (max_le_max i b))

theorem margin (free : C.Free) (turn : R.Free)
    (first : Echo C R s j) (middle : Echo C R u k) (last : Echo C R w l)
    (jk : j < k) (kl : k < l) {d ε : ℝ}
    (h : d ∈ Ioo (0:ℝ) 1) (i : j-s ≤ arrival d + ε)
    (a : 2*d - ε ≤ k-u) (b : l-w ≤ arrival d + ε) :
    0 < (2*d-arrival d)/2 ∧ (2*d-arrival d)/2 ≤ ε := by
  have z := Echo.interval_test free turn first middle last jk kl i a b
  rw [max_self] at z
  constructor <;> linarith [sooner h]

theorem change_units (S B D : ℝ) (h : 0 < S) :
    (((S*v+D)-(S*r+D))^2 ≤ ((S*u+B)-(S*s+B))*((S*k+B)-(S*j+B)) ↔
      (v-r)^2 ≤ (u-s)*(k-j)) ∧
    ((S*k+B)-(S*u+B) ≤ max ((S*j+B)-(S*s+B)) ((S*l+B)-(S*w+B)) ↔
      k-u ≤ max (j-s) (l-w)) := by
  constructor
  · simp only [add_sub_add_right_eq_sub,← mul_sub,mul_pow]
    rw [show S*(u-s)*(S*(k-j)) = S^2*((u-s)*(k-j)) by ring]
    exact mul_le_mul_iff_right₀ (sq_pos_of_pos h)
  · simp only [add_sub_add_right_eq_sub,← mul_sub,← mul_max_of_nonneg _ _ h.le]
    exact mul_le_mul_iff_right₀ h

end
end Radar.Gradiometer
