import CommonField

/-! The obstruction with a private change is a statement about the
whole settled path, not just the current reading or a particular rule. -/
set_option autoImplicit false
namespace Division.Return.CommonField
open Finset
variable {I K : Type} [Fintype I] [Fintype K]
    {s : Stock I K} {v z w : Values I} {m a : I} {τ : I → ℕ}

def entry (τ : I → ℕ) (z : Values I) (n : ℕ) (i : I) : ℤ :=
  if τ i = n then z i else 0

def run (s : Stock I K) (v : Values I) (τ : I → ℕ) (z : Values I) : ℕ → Values I
  | 0 => fun i => v i + entry τ z 0 i
  | n+1 => fun i => next s (run s v τ z n) i + entry τ z (n+1) i

variable [DecidableEq I]

def distance (m a i : I) : ℕ :=
  if a = i then 0 else if a = m ∨ i = m then 1 else 2

def informed (m : I) (τ : I → ℕ) (n : ℕ) (i : I) :=
  ∀ a, τ a + distance m a i ≤ n

omit [DecidableEq I] in
theorem unchanged (agree : ∀ j, j ≠ a → z j = w j)
    (n : ℕ) (early : n < τ a) :
    run s v τ z n = run s v τ w n := by
  have eq (k : ℕ) (le : k ≤ n) (i : I) : entry τ z k i = entry τ w k i := by
    by_cases ia : i = a
    · subst i;simp [entry,show τ a ≠ k by omega]
    simp [entry,agree i ia]
  induction n with
  | zero => funext i;simp only [run];rw [eq 0 le_rfl i]
  | succ n ih =>
    have old := ih (by omega) (fun k le => eq k (by omega))
    funext i;simp only [run];rw [eq _ le_rfl i,old]

omit [DecidableEq I] in
theorem atAnother (agree : ∀ j, j ≠ a → z j = w j)
    (n : ℕ) (early : n ≤ τ a) (i : I) (ia : i ≠ a) :
    run s v τ z n i = run s v τ w n i := by
  have eq : entry τ z n i = entry τ w n i := by simp [entry,agree _ ia]
  cases n with
  | zero => simp only [run];rw [eq]
  | succ n =>
    simp only [run];rw [eq,unchanged agree n (by omega)]

theorem notHere (hub : Hub s m) (agree : ∀ j, j ≠ a → z j = w j)
    (n : ℕ) (i : I) (early : n < τ a + distance m a i) :
    run s v τ z n i = run s v τ w n i := by
  by_cases ia : i = a
  · subst i
    simp [distance] at early
    rw [unchanged agree n early]
  by_cases edges : a = m ∨ i = m
  · exact atAnother agree n (by simp [distance,Ne.symm ia,edges] at early;omega) i ia
  obtain ⟨am,im⟩ := not_or.mp edges
  simp [distance,am,im,Ne.symm ia] at early
  cases n with
  | zero => exact atAnother agree 0 (Nat.zero_le _) i ia
  | succ n =>
    simp only [run];rw [leaf hub im,leaf hub im,
      atAnother agree n (by omega) m (Ne.symm am)]
    simp [entry,agree i ia]

theorem enoughTime (hub : Hub s m) (reg : regular s m) {n : ℕ} {i : I}
    (yes : informed m τ n i) :
    1 ≤ n ∧ (i ≠ m → 2 ≤ n) := by
  have big : 2 < Fintype.card I := by
    have large := hub.large
    unfold regular at reg
    omega
  obtain ⟨j,ji,jm⟩ : ∃ j : I, j ≠ i ∧ j ≠ m := by
    by_contra! none
    have sub : (univ : Finset I) ⊆ {i,m} := by
      intro j _
      by_cases ji : j = i
      · simp [ji]
      simp [none _ ji]
    have top := card_le_card sub
    rw [card_univ] at top
    have bound := card_insert_le i ({m} : Finset I)
    rw [card_singleton] at bound
    omega
  have e := yes j
  simp [distance,ji,jm] at e
  by_cases im : i = m
  · simp [im] at e ⊢;omega
  simp [im] at e ⊢;omega

end Division.Return.CommonField
