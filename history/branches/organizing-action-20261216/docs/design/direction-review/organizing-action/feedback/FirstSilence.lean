import CheckThenWrite

/-! A tested starting point turns as soon as it produces silence.
The part left untested gets its turn within the fixed message. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem fixed_turn (h : H) (b : Bool) (d e : Nat)
    (pos : 0 < d) (off : port h ≠ some b) (small : size h ≤ d) :
    outside h ∈ targets ((run h (flex d e b 0)).take (2*d+1)) := by
  rw [flex,run_line,List.take_append_of_le_length (by rw [(paid _ _ h).1]; omega)]
  by_cases yes : outside h ∈ targets (lead d b)
  · exact yes
  · exact (disagrees h b d off small pos ((hears ..).mpr yes)).elim

theorem next_sign (h : H) (b : Bool) (d e q : Nat) (zero : port h = none)
    (test : 0 < q ∨ d = 0) :
    (run h (flex d e (!b) q) ++ [b]).head? = some b := by
  cases q with
  | zero =>
    rw [test.resolve_left (by omega),flex,run_line,Bool.not_not]
    cases e <;> rfl
  | succ q =>
    rw [zero_step _ _ _ _ _ zero,Bool.not_not]
    have pos : 0 < beats d (q+1) e / 2 := by unfold beats; omega
    cases a : beats d (q+1) e / 2 with
    | zero => omega
    | succ => rfl

theorem turn_by (h : H) (b : Bool) (d e q : Nat) (small : size h ≤ d+q)
    (on : port h = some (!b)) :
    outside h ∈ targets ((run h (flex d e b q)).take (2*d+q+1)) := by
  induction q generalizing h b with
  | zero =>
    have pos : 0 < d := by
      by_cases r : 0 < d
      · exact r
      · rw [(silent h).mpr (by omega)] at on; contradiction
    exact fixed_turn _ _ _ _ pos (by rw [on]; cases b <;> decide) small
  | succ q ih =>
    obtain ⟨count,next⟩ := into h b on
    rw [live_step _ _ _ _ _ (by simp [on]),List.take_succ_cons,step_target]
    by_cases z : port (hit h b) = none
    · by_cases checked : 0 < q ∨ d = 0
      · left
        have first := next_sign (hit h b) b d e q z checked
        refine ⟨?_,?_⟩
        · cases f : run (hit h b) (flex d e (!b) q) ++ [b] with
          | nil => rw [f] at first; contradiction
          | cons => rw [f] at first; exact first
        · rw [read_outside,sign_none,hit_outside] at z
          unfold unit; omega
      · right
        rw [List.take_append,show q = 0 by omega,
          show back b (outside h) = outside (hit h b) by rw [hit_outside]; rfl]
        exact extend_targets _ _ _ (fixed_turn (hit h b) (!b) d e (by omega)
          (by simp [z]) (by omega))
    · right
      have again : port (hit h b) = some (!!b) := by rw [Bool.not_not]; exact next z
      rw [List.take_append,show back b (outside h) = outside (hit h b) by rw [hit_outside]; rfl]
      exact extend_targets _ _ _ (ih _ _ (by omega) again)

theorem answer_again (h : H) (b : Bool) (d e q : Nat) (small : size h ≤ d+q)
    (on : port h = some (!b)) :
    readBy (2*d+q) (voices h ((run h (flex d e b q)).take (2*d+q+1))) = some b := by
  have turn := turn_by h b d e q small on
  have again : listen none (voices h ((run h (flex d e b q)).take (2*d+q+1))) ≠ none :=
    fun no => (hears ..).mp no turn
  have le := short _ _ again
  rw [List.length_take] at le
  rw [early_answer _ _ (by omega) again]
  obtain ⟨v,start⟩ := starts_live h _ on ((run h (flex d e b q)).take (2*d+q+1))
  rw [start]; cases b <;> rfl

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
