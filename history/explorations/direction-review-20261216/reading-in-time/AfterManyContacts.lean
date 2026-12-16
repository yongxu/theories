import AfterDivision

/-! Continue using the original paid law on the two successors only.
What is still detectable after any finite number of further contacts,
including changes of direction? -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division JointDecision.Field

variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {i j : I}

theorem nextGain (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0) :
    gain (pay s i j i) (pay s i j j) = gain (s i) (s j) * (gain (s i) (s j) - 1)^2 := by
  let g := gain (s i) (s j)
  have left (k : K) : pay s i j i k = (1-g) * s i k := by
    rw [pay, if_pos rfl]
    dsimp [g]
    ring
  have right (k : K) : pay s i j j k = (1-g) * s j k := by
    have eq := paid (s := s) ne k
    rw [left, opp] at eq
    have neg : s j k = -s i k := by have := opp k; omega
    rw [neg, mul_neg]
    omega
  change -(∑ k, pay s i j i k * pay s i j j k) = -(∑ k, s i k * s j k) * (g-1)^2
  rw [neg_mul, Finset.sum_mul, neg_inj]
  apply Finset.sum_congr rfl
  intro k _
  rw [left, right]
  ring

private theorem grow {g : ℤ} (big : 2 ≤ g) : 2 ≤ g * (g - 1)^2 := by
  have h := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 1) (show 1 ≤ g-1 by omega)
  rw [sq]
  exact big.trans (by simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega))

private theorem increment {m : ℤ} (v : Values I) (d : m ∣ gain (s i) (s j)) (k : I) :
    m ∣ pass s v i j k - v k := by
  by_cases a : k = i
  · subst k
    rw [pass, if_pos rfl, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right d _)
  rw [pass, if_neg a, effect]
  split
  · subst k
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right d _
  · simp

/-- In either direction, every contact preserves all local residues.
Both rows stay opposite and the next gain remains at least two. -/
theorem later {m : ℤ} (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 2 ≤ gain (s i) (s j)) (d : m ∣ gain (s i) (s j))
    (v : Values I) (L : Division.Plan I)
    (only : ∀ p ∈ L, p = (i,j) ∨ p = (j,i)) :
    Allowed s L ∧ ∀ k, m ∣ exchange s v L k - v k := by
  induction L generalizing s v with
  | nil => simp [Allowed, exchange]
  | cons pair L ih =>
    have tail : ∀ p ∈ L, p = (i,j) ∨ p = (j,i) :=
      fun p mem => only p (List.mem_cons_of_mem _ mem)
    rcases only pair (.head _) with rfl | rfl
    · have next := nextGain ne opp
      obtain ⟨ok, delta⟩ := ih (s := pay s i j) (fun k => (paid ne k).trans (opp k))
        (by rw [next]; exact grow big) (by rw [next]; exact dvd_mul_of_dvd_left d _)
        (pass s v i j) tail
      refine ⟨⟨⟨ne, by omega⟩, ok⟩, fun k => ?_⟩
      rw [exchange, ← sub_add_sub_cancel _ (pass s v i j k) (v k)]
      exact dvd_add (delta k) (increment v d k)
    · have next := nextGain ne.symm (s := s) (fun k => (add_comm ..).trans (opp k))
      rw [← swap (s i) (s j), swap (pay s j i j) (pay s j i i)] at next
      obtain ⟨ok, delta⟩ := ih (s := pay s j i)
        (fun k => by rw [add_comm, paid ne.symm, add_comm, opp])
        (by rw [next]; exact grow big) (by rw [next]; exact dvd_mul_of_dvd_left d _)
        (pass s v j i) tail
      refine ⟨⟨⟨ne.symm, by rw [swap]; omega⟩, ok⟩, fun k => ?_⟩
      rw [exchange, ← sub_add_sub_cancel _ (pass s v j i k) (v k)]
      exact dvd_add (delta k) (increment v (by rw [swap]; exact d) k)

theorem persistent {c : ℤ} (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (g : gain (s i) (s j) = c^2) (large : 3 ≤ modulus c)
    (v : Values I) (L : Division.Plan I)
    (only : ∀ p ∈ L, p = (i,j) ∨ p = (j,i)) :
    Allowed s ((i,j) :: L) ∧
      ∀ k, modulus c ∣ exchange s v ((i,j) :: L) k - pass s v i j k := by
  have big : 2 ≤ gain (s i) (s j) := by unfold modulus at large; omega
  have next := nextGain ne opp
  have mult : modulus c ∣ gain (pay s i j i) (pay s i j j) := by
    rw [next, g, sq (c^2-1)]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨ok, delta⟩ := later (s := pay s i j) ne (fun k => (paid ne k).trans (opp k))
    (by rw [next]; exact grow big) mult (pass s v i j) L only
  exact ⟨⟨⟨ne, by omega⟩, ok⟩, delta⟩

/-- Even if the last contact goes the other way, any original policy
that works on all allocations must still leave the first sender silent
and place a successful action at the first recipient. It sees no clock. -/
theorem firstRecipient {X : Type*} {P Q : X → Prop} {a b c : ℤ}
    {f g : ℤ → Option X} (conflict : ∀ t, P t → Q t → False)
    (ok : covers P Q (source true c) (result c a) (result c b) f g)
    (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (gainEq : gain (s i) (s j) = c^2) (large : 3 ≤ modulus c)
    (v : Values I) (total : v i + v j = a) (L : Division.Plan I)
    (only : ∀ p ∈ L, p = (i,j) ∨ p = (j,i)) :
    let final := exchange s v ((i,j) :: L)
    f (final i) = none ∧ ∃ t, g (final j) = some t ∧ P t := by
  intro final
  have ds := (persistent ne opp gainEq large v L only).2
  have init := readings ne gainEq total true
  have left : pass s v i j i = source true c (v i) := init.1
  have right : pass s v i j j = result c a (v i) := init.2
  obtain ⟨u, l⟩ := ds i
  obtain ⟨w, r⟩ := ds j
  have x : final i = source true c (v i-u) := by
    rw [left] at l
    simp only [source, if_true, mul_sub] at l ⊢
    dsimp only [final]
    omega
  have y : final j = result c a (v i+w) := by
    rw [right] at r
    simp only [result, mul_add] at r ⊢
    dsimp only [final]
    omega
  rw [x, y]
  have wait := (forced conflict ok).1
  exact ⟨(wait _).1, mustAct (ok.1 _).1 (wait _).1⟩

end InTime.WhoActs
