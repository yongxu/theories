import NoSilence

/-! A single construction achieves both deadlines at every
budget. The reader knows the bound and the check allowance.
It never receives the sender's answers or their times. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem answer (h : H) (b : Bool) (d e q : Nat) (small : size h ≤ d+q)
    (room : 2*d+q+1 < beats d q e) :
    readBy (2*d+q) (voices h ((run h (flex d e b q)).take (2*d+q+1))) = some b := by
  by_cases z : port h = none
  · cases q with
    | zero =>
      by_cases pos : 0 < d
      · rw [flex,run_line,List.take_append_of_le_length (by rw [(paid _ _ h).1]; omega)]
        exact read_code h b d small pos
      · have noneLeft : d = 0 := by omega
        subst d
        rw [flex,run_line]
        exact answer_from_zero h b 0 e (by unfold beats at room; omega) z
    | succ q =>
      rw [zero_step _ _ _ _ _ z]
      exact answer_from_zero _ _ _ _ (by unfold beats at *; omega) z
  · by_cases on : port h = some b
    · have ne := mt (silent h).mpr z
      exact answer_away h b d e q on (by omega)
    · have other : port h = some (!b) := by
        rcases s : port h with _|(_|_) <;> cases b <;> first | rfl | contradiction
      exact answer_again h b d e q small other

/-- Allocate up to one check per unit of initial uncertainty.
The rest is paid for by fixed movements. -/
def policy (m q n : Nat) (b : Bool) :=
  flex (m-q) ((n-(2*m+(m-q)))/2) b (min m q)

theorem achieve (m q k n : Nat) (budget : Price m q k n) :
    Fits m q k n (policy m q n) := by
  obtain ⟨⟨le,start,even,minimal,long,pair⟩,byNow,byEnd⟩ := budget
  let d := m-q
  let r := min m q
  let e := (n-(2*m+d))/2
  have count : d+r=m := by unfold d r; omega
  have len : beats d r e = n := by unfold beats e d r; omega
  have soon : 2*d+r+1 ≤ k := by unfold d r; omega
  have room : 2*d+r+1 < beats d r e := by rw [len]; unfold d r; omega
  change Fits m q k n (fun b => flex d e b r)
  refine ⟨⟨le,?_,readBy (2*d+r),stable _,?_⟩,?_⟩
  · intro h _ b
    have paid := duration h d e b r
    rw [len] at paid; exact paid
  · intro h small b
    apply stays _ (stable _) _ _ _ (2*d+r+1)
    rw [List.take_take,Nat.min_eq_left soon]
    exact answer h b d e r (by omega) room
  · intro b h _
    exact Nat.le_trans (bill d e b r h) (Nat.min_le_right ..)

theorem price_iff (m q k n : Nat) :
    (∃ p, Fits m q k n p) ↔ Price m q k n :=
  ⟨fun ⟨_,ok⟩ => price ok,fun yes => ⟨_,achieve m q k n yes⟩⟩

theorem silence_iff (m k n : Nat) :
    (∃ p, Exchange m k n (perform p)) ↔ Budget m k n := by
  refine ⟨fun ⟨_,ok⟩ => any_bound ok,?_⟩
  intro ok
  have yes : Price m m k n := ⟨ok,by unfold Budget at ok; omega,by unfold Budget at ok; omega⟩
  exact ⟨_,(achieve _ _ _ _ yes).1⟩

/-- A full history of the hidden state cannot improve either
deadline over a silence detector with sufficient opportunities. -/
theorem same_range (m k n : Nat) :
    (∃ send, Exchange m k n send) ↔ (∃ p, Exchange m k n (perform p)) :=
  ⟨fun ⟨_,ok⟩ => (silence_iff ..).mpr (any_bound ok),fun ⟨_,ok⟩ => ⟨_,ok⟩⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
