import CommonTimes
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Homogeneous travel budgets. No distance, real spatial coordinates
or norm have been supplied. The limit can be zero off the origin. -/
namespace Relay
noncomputable section
open Filter Topology Set

structure Travel (G : Type*) [AddCommGroup G] where
  ticks : G → ℕ
  idle : ticks 0 = 0
  join : ∀ x y, ticks (x+y) ≤ ticks x + ticks y

structure Gauge (G : Type*) [AddCommGroup G] where
  time : G → ℝ
  zero : time 0 = 0
  pos : ∀ x, 0 ≤ time x
  triangle : ∀ x y, time (x+y) ≤ time x + time y
  copies : ∀ (n : ℕ) x, time (n • x) = n * time x

namespace Travel
variable {G : Type*} [AddCommGroup G] (D : Travel G)

def bill (x : G) (n : ℕ) : ℝ := D.ticks (n • x)

theorem add (x : G) : Subadditive (D.bill x) := by
  intro m n
  simp only [bill,add_nsmul]
  exact_mod_cast D.join _ _

theorem below (x : G) : BddBelow (range fun n => D.bill x n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def rate (x : G) := (D.add x).lim

theorem limit (x : G) : Tendsto (fun n => D.bill x n / n) atTop (𝓝 (D.rate x)) :=
  (D.add x).tendsto_lim (D.below x)

theorem no_negative (x : G) : 0 ≤ D.rate x := by
  apply ge_of_tendsto (D.limit x)
  exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem no_larger (x : G) {n : ℕ} (pos : 0 < n) : D.rate x ≤ D.bill x n / n :=
  (D.add x).lim_le_div (D.below x) pos.ne'

theorem idle_rate : D.rate 0 = 0 := by
  exact le_antisymm (by simpa [bill,D.idle] using D.no_larger 0 (n := 1) (by decide))
    (D.no_negative 0)

theorem triangle (x y : G) : D.rate (x+y) ≤ D.rate x + D.rate y := by
  apply le_of_tendsto_of_tendsto (D.limit _) ((D.limit _).add (D.limit _))
  apply Eventually.of_forall
  intro n
  simp only [← add_div,bill,nsmul_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast D.join _ _

theorem hom (k : ℕ) (x : G) : D.rate (k • x) = k * D.rate x := by
  by_cases h : k = 0
  · simp [h,D.idle_rate]
  have hk := Nat.pos_of_ne_zero h
  have mul : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have eq : (fun n => D.bill (k • x) n / n) =
      (fun n => (k:ℝ) * (D.bill x (k*n) / (k*n:ℕ))) := by
    funext n
    simp only [bill,mul_nsmul,Nat.cast_mul,div_eq_mul_inv,mul_inv]
    have nz : (k:ℝ) ≠ 0 := by exact_mod_cast h
    rw [show ∀ a b : ℝ, (k:ℝ)*(a*((k:ℝ)⁻¹*b)) = a*b from fun a b => by
      calc
        _ = (k:ℝ)*(k:ℝ)⁻¹*(a*b) := by ring
        _ = a*b := by rw [mul_inv_cancel₀ nz,one_mul]]
  have t := D.limit (k • x)
  rw [eq] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.mul ((D.limit x).comp mul))

def gauge : Gauge G where
  time := D.rate
  zero := D.idle_rate
  pos := D.no_negative
  triangle := D.triangle
  copies := D.hom

/-- The boundary is the closure of possible average times. Equality at
the boundary need not be attained by a finite implementation. -/
theorem boundary (x : G) (t : ℝ) : D.rate x ≤ t ↔
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ D.bill x n ≤ n * (t+ε) := by
  constructor
  · intro h ε p
    have e := (D.limit x).eventually (gt_mem_nhds (show D.rate x < t+ε by linarith))
    obtain ⟨n,a,b⟩ := (e.and (eventually_gt_atTop 0)).exists
    exact ⟨n,b,(div_le_iff₀' (by exact_mod_cast b : (0:ℝ) < n)).mp (le_of_lt a)⟩
  · intro h
    by_contra! g
    obtain ⟨n,b,c⟩ := h ((D.rate x-t)/2) (by linarith)
    have e := D.no_larger x b
    have p := (div_le_iff₀' (by exact_mod_cast b : (0:ℝ) < n)).mpr c
    linarith

/-- A proposed homogeneous lower time bound passes at stable scale
exactly when it passes each finite transmission, without offsets. -/
theorem lower_iff (f : G → ℝ) (mult : ∀ (n : ℕ) x, f (n • x) = n * f x) :
    (∀ x, f x ≤ D.rate x) ↔ ∀ x, f x ≤ D.ticks x := by
  constructor
  · intro h x
    exact (h x).trans (by simpa [bill] using D.no_larger x (n := 1) (by decide))
  · intro h x
    apply ge_of_tendsto (D.limit x)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    have b := h (n • x)
    rw [mult] at b
    exact (le_div_iff₀' (by exact_mod_cast p : (0:ℝ) < n)).mpr b

end Travel
end
end Relay
