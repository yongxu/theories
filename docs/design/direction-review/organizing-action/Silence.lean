import Ports
import Balance

/-! Compare only the surviving role at each complete round. No further
events are supplied. A silent state stays silent. -/
set_option autoImplicit false
namespace Organizing.Balance
open Organizing.Ports

def move (a b : Nat) (x : Int) : Int :=
  if 0 < x then x - a else if x < 0 then x + b else x

def path (a b : Nat) (x : Int) : Nat → Int
  | 0 => x
  | n+1 => path a b (move a b x) n

def Stops (a b : Nat) (x : Int) := ∃ n, path a b x n = 0
def Alike (a b : Nat) (x y : Int) := ∀ n, sign (path a b x n) = sign (path a b y n)

variable {a b : Nat} {x y : Int}

/-- Every nonnegative solution for the counts can be executed up to
silence, possibly stopping before both counts are exhausted. -/
theorem execute {x : Int} (m n : Nat) (e : x = (↑(m*a) : Int) - ↑(n*b)) :
    ∃ t ≤ m+n, path a b x t = 0 := by
  by_cases pos : 0 < x
  · cases m with
    | zero => simp only [Nat.zero_mul] at e; omega
    | succ m =>
      rw [Nat.succ_mul] at e
      obtain ⟨t,ht,done⟩ := execute (x:=x-a) m n (by omega)
      exact ⟨t+1,by omega,by rw [path,move,if_pos pos]; exact done⟩
  by_cases neg : x < 0
  · cases n with
    | zero => simp only [Nat.zero_mul] at e; omega
    | succ n =>
      rw [Nat.succ_mul] at e
      obtain ⟨t,ht,done⟩ := execute (x:=x+b) m n (by omega)
      exact ⟨t+1,by omega,by rw [path,move,if_neg pos,if_pos neg]; exact done⟩
  exact ⟨0,by omega,show x = 0 by omega⟩
termination_by m+n

theorem counted (t : Nat) (h : path a b x t = 0) : Span a b x := by
  induction t generalizing x with
  | zero =>
    change x = 0 at h
    exact ⟨0,0,by simp [h]⟩
  | succ t ih =>
    obtain ⟨m,n,e⟩ := ih (x:=move a b x) h
    unfold move at e
    split at e
    · exact ⟨m+1,n,by rw [Nat.succ_mul]; omega⟩
    · split at e
      · exact ⟨m,n+1,by rw [Nat.succ_mul]; omega⟩
      · exact ⟨m,n,e⟩

theorem stops_iff (ha : 0 < a) (hb : 0 < b) :
    Stops a b x ↔ (↑(Nat.gcd a b) : Int) ∣ x := by
  rw [← span_iff ha hb]
  constructor
  · rintro ⟨t,h⟩; exact counted t h
  · rintro ⟨m,n,e⟩
    obtain ⟨t,_,h⟩ := execute m n e
    exact ⟨t,h⟩

private theorem sameSide (lt : x < y) (e : sign x = sign y) :
    0 < x ∨ y < 0 := by
  unfold sign at e
  repeat' first | split at e | contradiction | omega

private theorem sideOfGap (gap : ∀ z, x ≤ z → z ≤ y → ¬ Stops a b z) :
    0 < x ∨ y < 0 := by
  by_cases p : 0 < x
  · exact .inl p
  by_cases q : y < 0
  · exact .inr q
  exact False.elim (gap 0 (by omega) (by omega) ⟨0,rfl⟩)

/-- Two different starts cannot give the same infinite answer if anything
between them (including an endpoint) ever goes silent. -/
theorem excludes (lt : x < y) (same : Alike a b x y) {z : Int} (l : x ≤ z) (r : z ≤ y) :
    ¬ Stops a b z := by
  rintro ⟨n,h⟩
  induction n generalizing x y z with
  | zero =>
    have first : sign x = sign y := same 0
    change z = 0 at h
    have side := sameSide lt first
    omega
  | succ n ih =>
    have first : sign x = sign y := same 0
    have side := sameSide lt first
    have later : Alike a b (move a b x) (move a b y) := fun i => same (i+1)
    apply ih (x:=move a b x) (y:=move a b y) (z:=move a b z) _ later _ _ h
    all_goals unfold move; split <;> split <;> omega

theorem agrees (lt : x < y)
    (gap : ∀ z, x ≤ z → z ≤ y → ¬ Stops a b z) : Alike a b x y := by
  intro n
  induction n generalizing x y with
  | zero =>
    have side := sideOfGap gap
    change sign x = sign y
    unfold sign
    repeat' first | split | rfl | omega
  | succ n ih =>
    have side := sideOfGap gap
    rw [path,path]
    apply ih
    · unfold move; split <;> split <;> omega
    · intro z l r h
      obtain ⟨t,ht⟩ := h
      rcases side with p|q
      · rw [move,if_pos p] at l
        rw [move,if_pos (by omega)] at r
        apply gap (z+a) (by omega) (by omega)
        exact ⟨t+1,by rw [path, move, if_pos (by omega), Int.add_sub_cancel]; exact ht⟩
      · rw [move,if_neg (by omega),if_pos (by omega)] at l
        rw [move,if_neg (by omega),if_pos q] at r
        apply gap (z-b) (by omega) (by omega)
        exact ⟨t+1,by rw [path, move, if_neg (by omega), if_pos (by omega),
          Int.sub_add_cancel]; exact ht⟩

theorem gap_iff (ha : 0 < a) (hb : 0 < b) (lt : x < y) :
    Alike a b x y ↔ ∀ z : Int, x ≤ z → z ≤ y → ¬ (↑(Nat.gcd a b) : Int) ∣ z := by
  simp only [← stops_iff ha hb]
  exact ⟨fun e _ l r => excludes lt e l r, agrees lt⟩

end Organizing.Balance
