import RoundTrip
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Every vector in the span can be followed up to a fixed error
at *every* scale. Only integer repeats of genuine stations are used. -/
namespace Relay
noncomputable section
open Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]

def Follows (a : G →+ V) (v : V) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∃ x : G, ‖a x - t • v‖ ≤ C

theorem tracks_span (a : G →+ V) {v : V} (hv : v ∈ Submodule.span ℝ (range a)) :
    Follows a v := by
  induction hv using Submodule.span_induction with
  | mem v e =>
    obtain ⟨x,rfl⟩ := e
    refine ⟨‖a x‖,norm_nonneg _,fun t => ⟨⌊t⌋ • x,?_⟩⟩
    rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ,← sub_smul,norm_smul,Real.norm_eq_abs]
    have b : |(⌊t⌋:ℝ) - t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right b (norm_nonneg (a x))
  | zero =>
    exact ⟨0,le_rfl,fun t => ⟨0,by simp⟩⟩
  | add v w _ _ iv iw =>
    obtain ⟨B,p,f⟩ := iv
    obtain ⟨C,q,g⟩ := iw
    refine ⟨B+C,add_nonneg p q,fun t => ?_⟩
    obtain ⟨x,b⟩ := f t
    obtain ⟨y,c⟩ := g t
    refine ⟨x+y,?_⟩
    rw [map_add,smul_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add b c)
  | smul k v _ ih =>
    obtain ⟨B,p,f⟩ := ih
    exact ⟨B,p,fun t => by rw [← mul_smul]; exact f _⟩

theorem tracks (a : G →+ V) (full : Submodule.span ℝ (range a) = ⊤) (v : V) :
    Follows a v := tracks_span a (by rw [full]; trivial)

theorem approach (a : G →+ V) (full : Submodule.span ℝ (range a) = ⊤)
    (v : V) (N : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ (n : ℕ) (x : G), N < n ∧ ‖a x - (n:ℝ) • v‖ < n*ε := by
  obtain ⟨C,_,h⟩ := tracks a full v
  obtain ⟨n,b⟩ := exists_nat_gt (max (C/ε) (N:ℝ))
  obtain ⟨b,p⟩ := max_lt_iff.mp b
  have pn : N < n := Nat.cast_lt.mp p
  obtain ⟨x,u⟩ := h n
  exact ⟨n,x,pn,u.trans_lt ((div_lt_iff₀ pos).mp b)⟩

end
end Relay
