import PathSignal
import DepthFromGrowth

namespace Pulse.Path
noncomputable section
open Matrix Finset Return
variable {L : ℕ}

/-- The clock counts complete feedback rounds, not layers of neighbour communication. -/
theorem enough {m n : ℕ} (hL : 0 < L) (size : L ≤ 2^m) (time : 3*m+17 ≤ n) :
    2 * mass (feed L) ≤ (9/4:ℝ)^n * (1/4096) := by
  have a : (1:ℝ) ≤ L := by exact_mod_cast hL
  have b : (L:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast size
  have le : 2*((L:ℝ)+1) ≤ 4*(L:ℝ) := by linarith
  calc
    _ ≤ 2 * ((L:ℝ) * (2*((L:ℝ)+1))^2) := by gcongr; exact cost _
    _ ≤ 2 * ((L:ℝ) * (4*(L:ℝ))^2) := by gcongr
    _ = 32 * (L:ℝ)^3 := by ring
    _ ≤ 32 * ((2:ℝ)^m)^3 := by gcongr
    _ = (2:ℝ)^(3*m+17) * (1/4096) := by
      rw [pow_add,Nat.mul_comm 3 m,pow_mul]
      ring
    _ ≤ (2:ℝ)^n * (1/4096) := by gcongr; norm_num
    _ ≤ _ := by gcongr; norm_num

theorem contrast {m n : ℕ} (hL : 0 < L) (size : L ≤ 2^m) (time : 3*m+17 ≤ n) :
    1/16 < response (update^[n] (half L)) 0 0 - response (update^[n] (table L)) 0 0 := by
  have lo := endpoint (contracts L).2 (different hL) (sign_sq L)
    (sends hL) n (enough hL size time)
  have hi := constraint (contracts L).1 n (quiet_null L) (quiet_zero L) (quiet_mass L)
  linarith

variable {I J : Type*} [Fintype I] [Fintype J]

theorem unused {B : Matrix I J ℝ} {j : J} (off : ∀ i, B i j = 0) (n : ℕ) :
    ∀ i, update^[n] B i j = 0 := by
  induction n with
  | zero => exact off
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    simp [update,Matrix.mul_apply,ih]

/-- The only intervention after preparation writes a *single entry* at
the receiving end, identically in both histories. -/
def listen (B : Matrix (Fin (L+1)) (Option (Fin L)) ℝ) (n : ℕ) : ℝ :=
  update (inject (update^[n] B) 0 none) 0 none

theorem listening {B : Matrix (Fin (L+1)) (Option (Fin L)) ℝ}
    (off : ∀ i, B i none = 0) (n : ℕ) :
    listen B n = 5/4 - response (update^[n] B) 0 0 / 2 :=
  probe _ _ _ (unused off n)

theorem half_empty (i : Fin (L+1)) : half L i none = 0 := by
  simp [half,scale,empty]

theorem detectable {m n : ℕ} (hL : 0 < L) (size : L ≤ 2^m) (time : 3*m+17 ≤ n) :
    1/32 < listen (table L) n - listen (half L) n := by
  rw [listening empty,listening half_empty]
  linarith [contrast hL size time]

/-- The same probe cannot detect a change before the row itself can. -/
theorem first_possible (n : ℕ) (lt : count 1 n < L) :
    listen (table L) n = listen (half L) n := by
  have off : Beyond (table L) ((iterPoly law n).natDegree+1) 0 (Fin.last L) := by
    rw [degree_iter]
    exact fun q h => (distance L).1 q (by omega)
  have eq (j : Option (Fin L)) : update^[n] (table L) 0 j = update^[n] (half L) 0 j := by
    rw [iteration,iteration]
    exact outer_eq _ off _ _
  rw [listening empty,listening half_empty,entry,entry]
  simp only [eq]

theorem grow {m : ℕ} (h : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

/-- For every slope and intercept, a path outruns the proposed line.
The time charged includes the local probe. -/
theorem no_linear_bound (v b : ℕ) :
    ∃ (L n : ℕ), v*(n+1) + b < L ∧
      Beyond (table L) L 0 (Fin.last L) ∧ Route (table L) L 0 (Fin.last L) ∧
      1/32 < listen (table L) n - listen (half L) n := by
  let m := 22*v+b+5
  have g : 4 ≤ m := by unfold m; omega
  have p : 0 < 2^m := Nat.two_pow_pos _
  refine ⟨2^m,3*m+17,?_,(distance _).1,(distance _).2,detectable p le_rfl le_rfl⟩
  apply lt_of_lt_of_le _ (grow g)
  have major : 22*v + b + 4 < m := by unfold m; omega
  nlinarith [Nat.mul_le_mul_left v (show 3*m+17+1 ≤ 22*m by omega)]

end
end Pulse.Path
