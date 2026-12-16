import ContactTrace

/-! No reader is given the schedule, a role or the current strength.
The first incoming transmission leaves a nonzero remainder. Every
later internal contact preserves it, in either direction. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division

def fits (g t : ℤ) := -1 ≤ t ∧ t + 1 < g - 1 ∧ t ≠ 0

/-- The first n attempts here are sends at the site in question. -/
def markAt (g z t : ℤ) (n : ℕ) :=
  (∀ k < n, level g k - 1 ∣ z) ∧ level g n - 1 ∣ z - t

theorem moreRoom {g t : ℤ} (big : 4 ≤ g) (ok : fits g t) :
    fits (g * (g-1)^2) t := ⟨ok.1, by have := growsAt big; have := ok.2.1; omega, ok.2.2⟩

theorem startMark {g z t : ℤ} {n : ℕ} (zero : g-1 ∣ z)
    (h : markAt (g * (g-1)^2) z t n) : markAt g z t (n+1) := by
  refine ⟨?_, by rw [← levelShift]; exact h.2⟩
  intro k hk
  cases k with
  | zero => exact zero
  | succ k => rw [← levelShift]; exact h.1 k (by omega)

variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {i j : I}

theorem firstIncoming (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) (v : Values I)
    (L : Plan I) (inside : internalTo i j L) (received : (i,j) ∈ L) :
    ∃ n, markAt (gain (s i) (s j)) (exchange s v L j) (v i + v j) n := by
  induction L generalizing s v with
  | nil => contradiction
  | cons p L ih =>
    have tail : internalTo i j L := fun a mem => inside a (List.mem_cons_of_mem _ mem)
    rcases inside p (.head _) with rfl | rfl
    · have step := nextGain ne opp
      have d : gain (s i) (s j) - 1 ∣ gain (pay s i j i) (pay s i j j) := by
        rw [step, sq]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have keep := (later (s := pay s i j) ne (fun k => (paid ne k).trans (opp k))
        (by rw [step]; exact (show 2 ≤ gain (s i) (s j) by omega).trans (growsAt big).le)
        d (pass s v i j) L tail).2 j
      refine ⟨0, fun _ h => by omega, ?_⟩
      rw [exchange, level, ← sub_add_sub_cancel _ (pass s v i j j) (v i + v j)]
      apply dvd_add keep
      refine ⟨v i, ?_⟩
      rw [pass, if_neg ne.symm, effect, if_pos rfl]
      ring
    · have mem : (i,j) ∈ L := (List.mem_cons.mp received).resolve_left
        (by intro e; exact ne (congrArg Prod.fst e))
      have step := nextGain ne.symm (s := s) (fun k => (add_comm ..).trans (opp k))
      rw [swap (s j) (s i), swap (pay s j i j) (pay s j i i)] at step
      have o : ∀ k, pay s j i i k + pay s j i j k = 0 := by
        intro k
        rw [add_comm, paid ne.symm, add_comm, opp]
      have large := (show 4 ≤ gain (pay s j i i) (pay s j i j) by
        rw [step]; exact big.trans (growsAt big).le)
      obtain ⟨n, h⟩ := ih o large (pass s v j i) tail mem
      rw [step, add_comm (pass s v j i i), amount ne.symm, add_comm (v j)] at h
      refine ⟨n+1, startMark ?_ h⟩
      have d : gain (s i) (s j) - 1 ∣ gain (pay s j i i) (pay s j i j) := by
        rw [step, sq]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have keep := (later ne o (by omega) d (pass s v j i) L tail).2 j
      rw [exchange, ← sub_add_cancel (exchange (pay s j i) (pass s v j i) L j) (pass s v j i j)]
      apply dvd_add keep
      refine ⟨-v j, ?_⟩
      rw [pass, if_pos rfl, swap (s j) (s i)]
      ring

end InTime.WhoActs
