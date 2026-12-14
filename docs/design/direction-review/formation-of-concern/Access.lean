import Correction

set_option autoImplicit false

namespace Concern.Reaction
universe u v
variable {A : Type u} {B : Type v}

theorem split_stack (a c : A) (b d : B) (r j : Nat) (h : Trace A B) :
    stack a c b d (r+j) h = stack a c b d r (stack a c b d j h) := by
  induction r with
  | zero => simp [stack]
  | succ r ih => rw [Nat.succ_add]; simp only [stack,ih]

variable [DecidableEq A] [DecidableEq B]

def turn (a : A) (b d : B) (z : Pulses) (t : Trace A B) :=
  Both (evoke a b d t) ∧ Left (present a b d z t true) ∧ Right (present a b d z t false)

theorem turn_iff (a : A) (b d : B) (z : Pulses) (t : Trace A B) :
    turn a b d z t ↔ Both (evoke a b d t) ∧ (diff z).natAbs < diff (evoke a b d t) := by
  simp only [Both,turn,present,reroute a b d,ite_true,Bool.false_eq_true,ite_false,
    left_iff,right_iff,diff,mix,swap]
  omega

variable (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d)
include ac bd

/-- First undo n exchanges. Then any number r up to n can be used in
    the other direction while keeping the last complete square intact. -/
theorem partial_turn (n r : Nat) (le : r ≤ n) :
    ∃ t, Within (r+n) (opposed a c b d n) t ∧
      evoke a b d t = ⟨n+r+1,n-r+1⟩ := by
  let floor := square a c b d 1 []
  let tail := stack a c d b (n-r) floor
  have path := (switch_stack a c d b r tail).under a c b d n
  have eq : source a c b d n = stack a c b d n (stack a c d b r tail) := by
    unfold source square tail floor
    rw [← split_stack, Nat.add_sub_of_le le]
    rfl
  rw [← eq] at path
  refine ⟨_, (fork a c b d n).2.undo.append path, ?_⟩
  have base : evoke a b d floor = ⟨1,1⟩ := square_from_blank a c b d ac bd 1
  unfold tail
  rw [(inventory a c b d ac bd n _).1,(inventory a c b d ac bd r _).1,
      (inventory a c b d ac bd (n-r) _).2,base]
  simp only [mix]
  congr 1 <;> omega

theorem exchange_cost (n k : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) :
    (∃ t, Within k (opposed a c b d n) t ∧ turn a b d z t) ↔
       n + 1 + (diff z).natAbs / 2 ≤ k := by
  constructor
  · rintro ⟨t,path,done⟩
    have gain := budget a b d path
    rw [(stocks a c b d ac bd n).2.2] at gain
    have yes := ((turn_iff ..).1 done).2
    simp only [diff] at *
    omega
  · intro enough
    obtain ⟨t,path,et⟩ := partial_turn a c b d ac bd n (1 + (diff z).natAbs / 2) (by omega)
    have pad := path.append (.stay (n := k - (1 + (diff z).natAbs / 2 + n)))
    rw [Nat.sub_add_cancel (by omega)] at pad
    refine ⟨t,pad,(turn_iff ..).2 ?_⟩
    rw [et]
    simp only [Both,diff] at *
    omega

omit ac bd in
/-- An append-only intervention can add at most one net pulse per trace. -/
theorem add_bound (h extra : Trace A B) :
    diff (evoke a b d (extra ++ h)) ≤ diff (evoke a b d h) + extra.length := by
  induction extra with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨i,j⟩ := p
    have step : diff (matchPair a b d i j) ≤ 1 := by
      simp only [diff,matchPair]
      split <;> split <;> omega
    unfold evoke at *
    simp only [List.cons_append,List.length_cons,pool,diff_mix]
    omega

omit ac in
theorem repeat_effect (h : Trace A B) (k : Nat) :
    evoke a b d (List.replicate k (a,b) ++ h) = mix ⟨k,0⟩ (evoke a b d h) := by
  induction k with
  | zero => simp [mix]
  | succ k ih =>
    unfold evoke at *
    rw [List.replicate_succ,List.cons_append,pool,ih]
    simp [matchPair,mix,bd]
    omega

/-- The original traces are unalterable. Each new contact adds just one
    pair. This is a different permission from re-pairing what is there. -/
theorem append_cost (n k : Nat) (z : Pulses) :
    (∃ extra : Trace A B, extra.length ≤ k ∧ turn a b d z (extra ++ opposed a c b d n)) ↔
       2*n + (diff z).natAbs + 1 ≤ k := by
  constructor
  · rintro ⟨extra,le,done⟩
    have gain := add_bound a b d (opposed a c b d n) extra
    rw [(stocks a c b d ac bd n).2.2] at gain
    have yes := ((turn_iff ..).1 done).2
    simp only [diff] at *
    omega
  · intro enough
    refine ⟨List.replicate k (a,b),by simp,(turn_iff ..).2 ?_⟩
    rw [repeat_effect a b d bd, (stocks a c b d ac bd n).2.2]
    simp only [mix,Both,diff] at *
    omega

theorem append_neutral (n k : Nat) :
    (∃ extra : Trace A B, extra.length ≤ k ∧
       diff (evoke a b d (extra ++ opposed a c b d n)) = 0) ↔ 2*n ≤ k := by
  constructor
  · rintro ⟨extra,le,even⟩
    have gain := add_bound a b d (opposed a c b d n) extra
    rw [even,(stocks a c b d ac bd n).2.2] at gain
    simp only [diff] at gain
    omega
  · intro enough
    refine ⟨List.replicate (2*n) (a,b),by simpa using enough,?_⟩
    rw [repeat_effect a b d bd, (stocks a c b d ac bd n).2.2]
    simp only [mix,diff]
    omega

end Concern.Reaction
