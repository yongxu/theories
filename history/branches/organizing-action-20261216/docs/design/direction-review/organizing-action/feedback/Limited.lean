import PriorCount

/-! Bounding the old workload can reduce the number of further
live pulses needed to recognize a sufficient prefix. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

def limited (last : Option Bool) : Nat → Reader
  | _, [] => none
  | 0, b::_ => some b
  | n+1, b::xs => if last = some b then some b else limited (some b) n xs

theorem fixes (last : Option Bool) (n : Nat) : Irrevocable (limited last n) := by
  intro xs ys b
  induction xs generalizing last n with
  | nil => cases n <;> simp [limited]
  | cons a xs ih =>
    cases n with
    | zero => exact id
    | succ n =>
      rw [List.cons_append,limited,limited]
      split
      · exact id
      · exact ih _ _

/-- Take the first repeat or the fifth pulse, whichever comes first. -/
theorem fifth (h : H) (j : Nat) (d : H) (even : size h%2 = 0)
    (le : j ≤ size h) (low : size h ≤ j+1) (cap : size h ≤ 4) :
    limited none 4 (live h j d ++ [wire d]) = some (wire d) := by
  obtain ⟨b,start⟩ := start_sign h
  by_cases all : size h = j
  · let n := j/2
    have eq := complete h d b n (by unfold n; omega) start
    rw [show j = 2*n by unfold n; omega,eq]
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by unfold n; omega with a|a|a <;>
      rw [a] <;> cases b <;> cases wire d <;> rfl
  · let n := j/2
    have eq := remaining h d b n (by unfold n; omega) (start (by omega))
    rw [show j = 2*n+1 by unfold n; omega,eq]
    rcases show n = 0 ∨ n = 1 by unfold n; omega with a|a <;>
      rw [a] <;> cases b <;> cases wire d <;> rfl

def required (cap : Nat) (full : Bool) :=
  if cap < 2 then 0 else if cap < 6 ∨ full = true then 1 else 2

theorem capped (cap k : Nat) (full : Bool) :
    CanCommit (· ≤ cap) full k ↔ required cap full ≤ k := by
  unfold required
  by_cases tiny : cap < 2
  · rw [if_pos tiny]
    refine ⟨fun _ => Nat.zero_le _,fun _ => ⟨takePulse 0,waits _,?_⟩⟩
    intro h j d small even le low _
    exact ⟨[],Nat.zero_le _,by rw [List.append_nil]; exact known h j d 0 (by omega) le low⟩
  rw [if_neg tiny]
  split
  next mid =>
    refine ⟨need_one (Nat.zero_le _) (by omega),?_⟩
    intro ok
    rcases mid with small | complete
    · refine ⟨limited none 4,fixes _ _,?_⟩
      intro h j d bound even le low _
      exact ⟨[wire d],ok,fifth _ _ _ even le low (by omega)⟩
    · subst full; exact enough ok
  next high =>
    have late : full = false := by cases full <;> simp_all
    subst full
    exact ⟨need_two (by omega) (by omega) (by omega),enough (full := false)⟩

end Organizing.Ports.Drafts.Feedback.Arrival
