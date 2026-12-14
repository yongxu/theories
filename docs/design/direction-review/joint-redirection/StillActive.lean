import CurrentOnly

/-! In a stock of short integer vectors, every site which could still
participate has primitive coefficients. All integer readings at that
site are already possible without a pulse. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] {s : Stock I K} {i j : I}

def active (s : Stock I K) (i : I) := ∃ j, Meets s i j

theorem unitEntry (small : Raw.size s i ≤ 2) (nz : gain (s i) (s j) ≠ 0) :
    ∃ k, s i k = 1 ∨ s i k = -1 := by
  obtain ⟨k,hit⟩ := Division.witness nz
  have off := left_ne_zero_of_mul hit
  rw [Raw.size,gain,neg_neg] at small
  have bound := le_trans (Finset.single_le_sum
    (f := fun k => s i k * s i k) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)) small
  change s i k * s i k ≤ 2 at bound
  refine ⟨k,?_⟩
  by_cases high : 2 ≤ s i k
  · have := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 2) high
    omega
  by_cases low : 2 ≤ -s i k
  · have h := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 2) low
    rw [neg_mul_neg] at h
    omega
  omega

theorem saturated (small : Raw.small s) (on : active s i) (z : ℤ) :
    ∃ u, datum s u i = z := by
  classical
  obtain ⟨j,_,hit⟩ := on
  obtain ⟨k,one⟩ := unitEntry (small i) hit
  refine ⟨fun t => if t = k then -(s i k)*z else 0,?_⟩
  rcases one with h|h <;> simp [datum,gain,h]

variable [DecidableEq I]

/-- The contact plan can be of any length. Unknowns are now just the
common field, not freely chosen readings at every site. -/
theorem stillBlind (small : Raw.small s) (a : I) (x : ℤ) (P L : Plan I)
    (on : active (Raw.stock (Raw.stock s P) L) i) (w : K → ℤ) :
    ∃ u, here s a P L x w i = here s a P L 0 u i := by
  have thin := (Raw.lastSize (Raw.lastSize small P).1 L).1
  obtain ⟨u,eq⟩ := saturated thin on (here s a P L x w i)
  refine ⟨u,?_⟩
  have z : here s a P L 0 u = datum (Raw.stock (Raw.stock s P) L) u := by
    rw [here,Raw.zero,kept,kept]
  rw [z,eq]

end JointDecision.Field
