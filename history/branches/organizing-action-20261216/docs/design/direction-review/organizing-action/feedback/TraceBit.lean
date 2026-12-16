import NewPulse

/-! A second trace listening at one input can supply the old bit.
If it advances with the receiver, the two traces lose it together. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback
open Future Dao.Core.Continuation

def bit (y : Int) := decide (2 ≤ y%4)

theorem half (z : Int) : bit (2*z) = decide (z%2 = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [bit,decide_eq_true_eq]
  omega

theorem bit_bound (d n : Nat) :
    CanRead d n (fun z => bit (2*z)) ↔ 2*d ≤ n+1 := by
  rw [can_read_iff]
  refine and_iff_right ?_
  intro z _ _ e
  rw [half,half,Bool.eq_iff_iff] at e
  simp only [decide_eq_true_eq] at e
  omega

private theorem adjacent {m : Int → Bool} (e : ∀ z, m z ≠ m (z+1)) (z : Int) :
    m (z+1) = !(m z) := by
  have p := e z
  cases h : m z <;> cases g : m (z+1) <;> simp_all only [ne_eq,not_true_eq_false] <;> rfl

/-- A single binary code for all finite ranges is forced up to a flip. -/
theorem forced (m : Int → Bool) (all : ∀ d, ∃ n, CanRead d n m) (z : Int) :
    m z = via (bit (2*z)) (m 0) := by
  have e (x : Int) : m x ≠ m (x+1) := by
    obtain ⟨n,h⟩ := all (x.natAbs+1)
    exact ((can_read_iff ..).mp h).1 x (by omega) (by omega)
  have step (x : Int) : bit (2*(x+1)) = !(bit (2*x)) := by
    rw [half,half,Bool.eq_iff_iff]
    simp; omega
  generalize len : z.natAbs = n
  induction n generalizing z with
  | zero =>
    rw [show z = 0 by omega]
    rfl
  | succ n ih =>
    by_cases pos : 0 < z
    · have back := adjacent e (z-1)
      have prev := step (z-1)
      rw [Int.sub_add_cancel,ih _ (by omega : (z-1).natAbs = n)] at back
      rw [Int.sub_add_cancel] at prev
      rw [back,prev]
      cases bit (2*(z-1)) <;> simp [via]
    · have back := adjacent e z
      rw [ih _ (by omega : (z+1).natAbs = n),step] at back
      have rev := congrArg Bool.not back
      rw [Bool.not_not] at rev
      rw [← rev]
      cases bit (2*z) <;> simp [via]

/-- The bit changes precisely on positive incoming pulses, independent
of the old magnitude and of the count of earlier pulses. -/
theorem next_bit (h : H) (b : Bool) :
    bit (outside (hit h b)) = via b (bit (outside h)) := by
  rw [hit_outside,Bool.eq_iff_iff]
  cases b <;> simp [bit,via] <;> omega

def Witness (h m : H) :=
  wire m = bit (outside h) ∧ outside m = if bit (outside h) then -1 else 0

theorem blank_witness : Witness [] [] := by unfold Witness; decide

theorem witnessed {h m : H} (w : Witness h m) (b : Bool) :
    Witness (hit h b) (receive m (onePort b)) := by
  unfold Witness
  rw [wire_append _ _ _ (incoming m (onePort b)),next_bit,w.1,packet,w.2]
  cases b <;> cases bit (outside h) <;> decide

/-- No missed pulse. Only the bit part of the original input survives
in this second trace, accessible through its ordinary port. -/
def tap (p : H × H) (b : Bool) := (hit p.1 b,receive p.2 (onePort b))

theorem throughout (p : H × H) (e : Witness p.1 p.2) (xs : List Bool) :
    Witness (xs.foldl tap p).1 (xs.foldl tap p).2 := by
  induction xs generalizing p with
  | nil => exact e
  | cons b xs ih => exact ih _ (witnessed e b)

theorem visible {h m : H} (w : Witness h m) :
    (port m ≠ none ↔ bit (outside h) = true) := by
  rw [read_outside,Ne,sign_none,w.2]
  cases bit (outside h) <;> decide

/-- A synchronous duplicate cannot resolve *any* collision of the main
trace, even with all its own future port experiments. -/
theorem synchronous {h g m r : H} (x : Witness h m) (y : Witness g r)
    (b c : Bool) (eq : outside (hit h b) = outside (hit g c)) :
    Same (extendStep inject react) (extendAsk observe observe)
      (receive m (onePort b)) (receive r (onePort c)) := by
  rw [outside_exact,(witnessed x b).2,(witnessed y c).2,eq]

/-- The old port and a later reading of the updated receiver suffice
if that later reading identifies the new balance. -/
theorem retained {h g m r : H} (x : Witness h m) (y : Witness g r)
    (b c : Bool) (old : port m = port r) (eq : outside (hit h b) = outside (hit g c)) :
    b = c := by
  have e : bit (outside h) = bit (outside g) := by
    rw [Bool.eq_iff_iff,← visible x,← visible y,old]
  have f := congrArg bit eq
  rw [next_bit,next_bit,e] at f
  cases b <;> cases c <;> cases v : bit (outside g) <;> rw [v] at f <;> first | rfl | contradiction

end Organizing.Ports.Drafts.Feedback
