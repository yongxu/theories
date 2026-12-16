import PairTable
import PathWeights

namespace Pulse.Track
noncomputable section
open Matrix Return Finset
variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)

def quiet : Row E → ℝ
  | .inl _ => 1
  | .inr (_,e) => - G.flow e

theorem quiet_mass : mass G.quiet ≤ 5 := by
  rw [mass,dotProduct,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [quiet,← sq,neg_sq]
  linarith [G.energy]

def feed : Col V → ℝ
  | none => 0
  | some (_,v) => 2 * Path.sign (G.level v)

theorem energy_feed : mass G.feed = 8 * Fintype.card V := by
  rw [mass,dotProduct,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [feed,← sq,mul_pow,Path.sign_sq]
  simp
  ring

variable [DecidableEq V]
theorem cancels_all (x : Col V → ℝ) : G.quiet ⬝ᵥ (G.pairs *ᵥ x) = 0 := by
  have sub (b : Bool) :
      (∑ e, -G.flow e * ((x (some (b,G.src e)) + x (some (b,G.dst e)))/4)) =
      -(x (some (b,G.start)) + x (some (b,G.stop)))/4 := by
    have h := G.cancels (fun v => x (some (b,v)))
    rw [← h]
    simp only [div_eq_mul_inv,Finset.sum_mul,← sum_neg_distrib,neg_mul,mul_assoc]
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [quiet,eval_pair,left,right]
  rw [sub,sub]
  ring

theorem quiet_null : G.pairsᵀ *ᵥ G.quiet = 0 := by
  funext a
  have h := G.cancels_all (Pi.single a 1)
  rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_single,mul_one] at h
  exact h

variable [DecidableEq E]

theorem feeds : G.cut *ᵥ G.feed = point here := by
  funext i
  rw [eval_cut,eval_pair]
  rcases i with (_|_) | ⟨b,e⟩ <;>
    simp [factor,here,there,left,right,feed,G.origin,G.next,pow_succ,point,Path.sign]
  ring

theorem low (t : ℕ) : response (update^[t] G.pairs) here here ≤ 4/5 := by
  have unit : G.quiet here = 1 := rfl
  linarith [constraint_at G.contracts.1 t G.quiet_null unit (1/5),G.quiet_mass]

theorem high {m t : ℕ} (size : Fintype.card V ≤ 2*16^m) (time : 4*m+9 ≤ t) :
    15/16 ≤ response (update^[t] G.cut) here here := by
  have b := attainable G.contracts.2 t G.feed
  rw [feeds,residual_at,energy_feed] at b
  have c : (Fintype.card V:ℝ) ≤ 2*16^m := by exact_mod_cast size
  have d : 2 * (8 * (Fintype.card V:ℝ)) ≤ (9/4:ℝ)^t * (1/16) := by
    calc
      _ ≤ 2 * (8 * (2*16^m)) := by gcongr
      _ = (2:ℝ)^(4*m+9) * (1/16) := by rw [pow_add,pow_mul]; norm_num; ring
      _ ≤ (2:ℝ)^t * (1/16) := by gcongr; norm_num
      _ ≤ _ := by gcongr; norm_num
  have e := le_of_mul_le_mul_left (b.trans d) (by positivity : (0:ℝ) < (9/4:ℝ)^t)
  linarith

end
end Pulse.Track
