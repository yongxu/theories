import Lines
import Mathlib.Analysis.Normed.Module.Basic

/-! Place every intermediate register as well as every terminal.
Each direct effect has norm at most one, even at the junctions.
There is no dependence on starting with empty auxiliary registers. -/
namespace Relay.TrackPlan
noncomputable section
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : TrackPlan G) (a : G →+ V)

def pace (k : ℕ) := (D.len k:ℝ)⁻¹ • a (D.jump k)

def location (i : Site G) := a i.1 + (i.2.2:ℝ) • D.pace a i.2.1

def Fits := ∀ k, ‖a (D.jump k)‖ ≤ D.len k

theorem unit_pace (h : D.Fits a) (k : ℕ) : ‖D.pace a k‖ ≤ 1 := by
  have p : (0:ℝ) < D.len k := Nat.cast_pos.mpr (D.positive k)
  rw [pace,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr p.le),← div_eq_inv_mul,div_le_one p]
  exact h k

theorem meets (k : ℕ) : (D.len k:ℝ) • D.pace a k = a (D.jump k) :=
  smul_inv_smul₀ (Nat.cast_ne_zero.mpr (D.positive k).ne') _

theorem one_hop (h : D.Fits a) (d : Key) (i : Site G) :
    ‖D.location a (D.swap d i) - D.location a i‖ ≤ 1 := by
  rcases i with ⟨x,k,j⟩
  cases d with
  | row p => by_cases e : j = 0 <;> simp [swap,location,e]
  | spur p =>
    have e : |(pair p j:ℝ) - j| ≤ 1 := by
      have l : pair p j ≤ j+1 := by unfold pair; split <;> omega
      have r : j ≤ pair p j+1 := by unfold pair; split <;> omega
      have u := (Nat.cast_le (α := ℝ)).mpr l
      have v := (Nat.cast_le (α := ℝ)).mpr r
      push_cast at u v
      rw [abs_le]; constructor <;> linarith
    simp only [swap,location,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ e (norm_nonneg _) (D.unit_pace a h k)
  | gate =>
    by_cases e : j = 0
    · simp [swap,location,e,D.meets]
    by_cases u : j = D.len k
    · simp [swap,location,u,(D.positive k).ne',D.meets]
    simp [swap,e,u]

theorem max_speed (h : D.Fits a) {i j : Site G} {n : ℕ}
    (p : (survey G).Via D.controls n i j) : ‖D.location a j - D.location a i‖ ≤ n := by
  induction p with
  | stay => simp
  | wait _ ih => rw [Nat.cast_add,Nat.cast_one]; linarith
  | @next n i j k _ t ih =>
    obtain ⟨d,rfl⟩ := (D.adjacent _ _).mp t
    have b := norm_sub_le_norm_sub_add_norm_sub (D.location a (D.swap d j)) (D.location a j)
      (D.location a i)
    rw [Nat.cast_add,Nat.cast_one]
    linarith [D.one_hop a h d j]

theorem limit_lower (all : Function.Surjective D.jump) (h : D.Fits a) (x : G) :
    ‖a x‖ ≤ (D.medium all).clock.rate x := by
  have mul (n : ℕ) (y : G) : ‖a (n • y)‖ = n*‖a y‖ := by
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  apply ((D.medium all).clock.lower_iff (fun y => ‖a y‖) mul).mpr _ x
  intro y
  have q := D.max_speed a h ((fastest ((D.medium all).reach y)).via D.trace (writable _))
  change ‖D.location a (ground y) - D.location a (ground 0)‖ ≤ _ at q
  simpa only [ground,location,map_zero,Nat.cast_zero,zero_smul,add_zero,sub_zero] using q

end
end Relay.TrackPlan
