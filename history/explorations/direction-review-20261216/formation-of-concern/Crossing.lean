import RevisionCost
import Control

set_option autoImplicit false

namespace Concern.Reaction
universe u v w z
variable {A : Type u} {B : Type v}

theorem Within.same {n : Nat} {h k : Trace A B} (w : Within n h k) : Same h k := by
  induction w with
  | stay => exact ⟨.refl _,.refl _⟩
  | more e _ ih =>
    cases e with
    | @step a c b d t before after =>
      obtain ⟨l,r⟩ := switch_same a c b d t
      exact ⟨(before.map _).trans (l.trans ((after.symm.map _).trans ih.1)),
        (before.map _).trans (r.trans ((after.symm.map _).trans ih.2))⟩

theorem Within.under {n : Nat} {h k : Trace A B} (w : Within n h k)
    (a c : A) (b d : B) (j : Nat) :
    Within n (stack a c b d j h) (stack a c b d j k) := by
  induction j with
  | zero => exact w
  | succ j ih => exact (ih.keep (c,d)).keep (a,b)

variable (a c : A) (b d : B)

/-- Each round adds the whole product of two pairs, including both matchings.
    No single arm of a matching is counted as a prior round. -/
def square (n : Nat) (tail : Trace A B) :=
  stack a c b d n (stack a c d b n tail)

def source (n : Nat) := square a c b d n (square a c b d 1 [])
def aligned (n : Nat) := stack a c b d n (stack a c b d n (square a c b d 1 []))
def opposed (n : Nat) := stack a c d b n (stack a c d b n (square a c b d 1 []))

theorem fork (n : Nat) :
    Within n (source a c b d n) (aligned a c b d n) ∧
    Within n (source a c b d n) (opposed a c b d n) :=
  ⟨(switch_stack a c d b n _).under a c b d n, switch_stack a c b d n _⟩

variable [DecidableEq A] [DecidableEq B] (ac : a ≠ c) (bd : b ≠ d)
include ac bd

theorem inventory (n : Nat) (tail : Trace A B) :
    evoke a b d (stack a c b d n tail) = mix ⟨n,0⟩ (evoke a b d tail) ∧
    evoke a b d (stack a c d b n tail) = mix ⟨0,n⟩ (evoke a b d tail) := by
  induction n with
  | zero => simp [stack,mix]
  | succ n ih =>
    simp only [stack,direct a c b d ac bd,crossed a c b d ac bd,ih.1,ih.2,mix]
    constructor <;> congr 1 <;> omega

theorem square_from_blank (n : Nat) : evoke a b d (square a c b d n []) = ⟨n,n⟩ := by
  unfold square
  rw [(inventory a c b d ac bd ..).1, (inventory a c b d ac bd ..).2]
  simp [evoke,pool,mix]

theorem stocks (n : Nat) :
    evoke a b d (source a c b d n) = ⟨n+1,n+1⟩ ∧
    evoke a b d (aligned a c b d n) = ⟨2*n+1,1⟩ ∧
    evoke a b d (opposed a c b d n) = ⟨1,2*n+1⟩ := by
  have stock := inventory a c b d ac bd n
  unfold source aligned opposed
  unfold square
  have base := square_from_blank a c b d ac bd 1
  unfold square at base
  simp only [(stock _).1,(stock _).2,base,mix]
  constructor
  · congr 1 <;> omega
  · constructor <;> congr 1 <;> omega

omit ac bd in
/-- No copying and no calibration here. One recall, plus whatever was
    already active. true routes b left and d right, false reverses them. -/
def present (a : A) (b d : B) (z : Pulses) (h : Trace A B) (straight : Bool) :=
  mix z (if straight then evoke a b d h else evoke a d b h)

theorem before (n : Nat) (z : Pulses) (route : Bool) :
    diff (present a b d z (source a c b d n) route) = diff z := by
  unfold present
  rw [diff_mix,reroute a b d,(stocks a c b d ac bd n).1]
  cases route <;> simp [diff,swap]

def Cross (run : Trace A B → Bool → Pulses) (p q : Trace A B) :=
  (Left (run p true) ∧ Right (run p false)) ∧
  (Right (run q true) ∧ Left (run q false))

/-- Exact bound with a common arbitrary background. The labels b and d
    acquire opposite effects on the two reachable branches. -/
theorem cross_iff (n : Nat) (z : Pulses) :
    Cross (present a b d z) (aligned a c b d n) (opposed a c b d n) ↔
      -(2 * (n : Int)) < diff z ∧ diff z < 2 * (n : Int) := by
  obtain ⟨_,yes,no⟩ := stocks a c b d ac bd n
  simp only [Cross,present,reroute a b d,yes,no,left_iff,right_iff]
  simp [diff,mix,swap]
  omega

end Concern.Reaction
