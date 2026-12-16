import WhatCouldReach

/-! No address book at the decoder. For votes originating at different
times, distinguish a member's own veto from the other contributions. -/
set_option autoImplicit false
namespace Division.Return.CommonField
open Finset
variable {I K : Type} [Fintype I] [Fintype K]
    {s : Stock I K} {m i : I} {τ : I → ℕ}

theorem cumulative (hub : Hub s m) (reg : regular s m) (v : Values I)
    (τ : I → ℕ) (z : Values I) (n : ℕ) :
    ∑ j, run s v τ z n j = (∑ j, v j) + ∑ j, if τ j ≤ n then z j else 0 := by
  induction n with
  | zero => simp [run,entry,sum_add_distrib]
  | succ n ih =>
    simp only [run,sum_add_distrib]
    rw [(balanceIff hub).mpr reg,ih,add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    unfold entry
    split_ifs <;> omega

def recent (s : Stock I K) (v : Values I) (τ : I → ℕ) (z : Values I)
    (d : ℤ) (n : ℕ) (i : I) :=
  run s v τ z n i + d * run s v τ z (n-1) i

theorem atCentre (hub : Hub s m) (reg : regular s m) (v : Values I)
    (τ : I → ℕ) (z : Values I) (n : ℕ) :
    recent s v τ z (size (s m)) (n+1) m =
      (∑ j, v j) + (∑ j, if τ j ≤ n then z j else 0) + entry τ z (n+1) m := by
  unfold recent
  rw [Nat.add_sub_cancel]
  change next s (run s v τ z n) m + _ + _ = _
  rw [add_right_comm,centre hub,cumulative hub reg]

variable [DecidableEq I]

omit [Fintype K] in
theorem complete {n : ℕ} {z : Values I} (byNow : τ m ≤ n+1)
    (rest : ∀ j, j ≠ m → n < τ j → z j = 0) :
    (∑ j, if τ j ≤ n then z j else 0) + entry τ z (n+1) m = ∑ j, z j := by
  have e : entry τ z (n+1) m = ∑ j, if j = m then entry τ z (n+1) m else 0 := by simp
  rw [e,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases jm : j = m
  · subst j;rw [if_pos rfl,entry];split_ifs <;> omega
  rw [if_neg jm,add_zero]
  by_cases time : τ j ≤ n
  · rw [if_pos time]
  rw [if_neg time,rest j jm (lt_of_not_ge time)]

omit [DecidableEq I] in
theorem atLeaf (hub : Hub s m) (im : i ≠ m) (v : Values I)
    {z : Values I} (quiet : z i = 0) (n : ℕ) :
    recent s v τ z (size (s m)) (n+2) i =
      recent s v τ z (size (s m)) (n+1) m := by
  have here (k : ℕ) : run s v τ z (k+1) i = run s v τ z k m := by
    simp only [run,leaf hub im,entry,quiet,ite_self,add_zero]
  unfold recent
  rw [show n+2-1 = n+1 by omega,show n+1-1 = n by omega,here (n+1),here n]

/-- Silence on one's own objection is permissible. In every other
case two local integers recover the exact total when all changes
could have reached this place. -/
theorem receives (hub : Hub s m) (reg : regular s m) (v : Values I)
    {n : ℕ} {z : Values I} (time : informed m τ n i) (quiet : z i = 0) :
    recent s v τ z (size (s m)) n i = (∑ j, v j) + ∑ j, z j := by
  have len := enoughTime hub reg time
  by_cases im : i = m
  · subst i
    obtain _|k := n
    · omega
    have one : τ m ≤ k+1 := by simpa [distance] using time m
    have rest (j : I) (jm : j ≠ m) (late : k < τ j) : z j = 0 := by
      have bound := time j
      simp [distance,jm] at bound;omega
    rw [atCentre hub reg,add_assoc,complete one rest]
  obtain _|(_|k) := n
  · omega
  · have := len.2 im;omega
  have one : τ m ≤ k+1 := by
    have bound := time m
    simp [distance,Ne.symm im] at bound;omega
  have rest (j : I) (jm : j ≠ m) (late : k < τ j) : z j = 0 := by
    by_cases ji : j = i
    · rw [ji,quiet]
    have bound := time j
    simp [distance,ji,im,jm] at bound;omega
  rw [atLeaf hub im v quiet,atCentre hub reg,add_assoc,complete one rest]

end Division.Return.CommonField
