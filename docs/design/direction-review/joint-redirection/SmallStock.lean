import Calibration

/-!
Arbitrarily many sites. Squared lengths at most two impose a transfer
constraint. An input from a site of squared length one strictly lowers
the receiving site's squared length whenever it acts. This holds also
when the current amplitudes vanish, as it is about coefficients.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] {s : Stock I K} {i j k : I}

def size (s : Stock I K) (i : I) := -gain (s i) (s i)
def small (s : Stock I K) := ∀ i, size s i ≤ 2

theorem nonneg (s : Stock I K) (i : I) : 0 ≤ size s i := by
  rw [size,gain,neg_neg]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem source (h : gain (s i) (s j) ≠ 0) : 0 < size s i := by
  rw [size,gain,neg_neg]
  obtain ⟨k,hk⟩ := Division.witness h
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k,Finset.mem_univ _,
    mul_self_pos.mpr (fun eq => hk (by rw [eq,zero_mul]))⟩

theorem inert (h : size s i = 0) (j : I) : gain (s i) (s j) = 0 :=
  Classical.byContradiction fun ne => (by have := source ne;omega)

variable [DecidableEq I]

theorem change (s : Stock I K) (i j : I) :
    size (retain s i j) j = size s j - (gain (s i) (s j))^2 * (2 - size s i) := by
  simp only [size,retained,shape]
  ring

theorem decrease (thin : small s) (i j k : I) : size (retain s i j) k ≤ size s k := by
  by_cases e : k = j
  · subst k
    rw [change,pow_two]
    exact sub_le_self _ (mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (thin i)))
  · rw [size,untouched _ e]; exact le_rfl

theorem small.next (thin : small s) (i j : I) : small (retain s i j) :=
  fun k => le_trans (decrease thin i j k) (thin k)

/-- If the source has size one and actually affects the other site,
the old size of the recipient must strictly exceed its new one. -/
theorem spentAt (thin : small s) (hit : gain (s i) (s j) ≠ 0)
    (weak : size s i ≠ 2) : size (retain s i j) j < size s j := by
  have one : size s i = 1 := by have := source hit;have := thin i;omega
  rw [change,one,pow_two]
  have pos := mul_self_pos.mpr hit
  omega

theorem untouchedValue (s : Stock I K) (v : Values I) {i j k : I} (ne : k ≠ j) :
    Division.send s v i j k = v k := by rw [effect,if_neg ne]

theorem absentValue (s : Stock I K) (v : Values I) {k : I} (empty : size s k = 0) (i j : I) :
    Division.send s v i j k = v k := by
  by_cases e : k = j
  · subst j
    rw [effect,if_pos rfl,swap,inert empty,mul_zero,add_zero]
  · exact untouchedValue s v e

theorem gone (thin : small s) (zero : size s k = 0) (v : Values I) (P : Plan I) :
    play s v P k = v k := by
  induction P generalizing s v with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    have still : size (retain s i j) k = 0 := by
      have := decrease thin i j k
      have := nonneg (retain s i j) k
      omega
    rw [play,ih (thin.next i j) still,absentValue s v zero]

theorem lastSize (thin : small s) (P : Plan I) :
    small (stock s P) ∧ ∀ k, size (stock s P) k ≤ size s k := by
  induction P generalizing s with
  | nil => exact ⟨thin,fun _ => le_rfl⟩
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨bounded,less⟩ := ih (thin.next i j)
    exact ⟨bounded,fun k => le_trans (less k) (decrease thin i j k)⟩

end JointDecision.Raw
