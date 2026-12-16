import SeedRetain

/-!
The same relation at another time scale. Only the new lamp is observed.
This says nothing about replacing a material flow, erasure, or any other
unlearnt intervention. It can even take more physical time than before.
-/
namespace Seed.Interval
open Counter Coupling

def sample (stride : Nat) (g : Signal) (w : List Unit) := g (wait (stride*w.length))

private theorem block (k d : Nat) :
    walk (top k) ((k+1)*d) (k+1) = (k+1)*tick k d := by
  cases d with
  | zero => exact atPhase (top k) ((k+1)*k) k
  | succ d =>
    rw [Nat.mul_succ]
    exact atPhase (top k) ((k+1)*d) (k+1)

theorem positionAt (k n : Nat) :
    walk (top k) 0 ((k+1)*n) = (k+1)*walk k 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,walkAdd,ih,block,stepTime]

variable {k i : Nat} {f g : Signal}

theorem scaled (h : Pattern g (top k)) : Pattern (sample (k+1) g) k := by
  intro w
  unfold sample
  rw [h]
  unfold pulse
  rw [waitLength,positionAt]
  cases walk k 0 w.length with
  | zero => rfl
  | succ d =>
    rw [Nat.mul_succ]
    rfl

/-- Each intervening generation supplies its own spacing. -/
def stride (k : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (rank k i+1)*stride k i

private theorem compose (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

theorem resampled (h : Pattern g (rank k i)) : Pattern (sample (stride k i) g) k := by
  induction i generalizing g with
  | zero =>
    intro w
    unfold sample
    rw [stride,Nat.one_mul,waitSelf]
    exact h w
  | succ i ih =>
    have q := ih (scaled (k := rank k i) h)
    intro w
    have e := q w
    unfold sample at e
    rw [waitLength,← compose] at e
    exact e

theorem strideSize (k i : Nat) : rank k i + 1 = stride k i * (k+1) := by
  induction i with
  | zero => rw [stride,Nat.one_mul]; rfl
  | succ i ih =>
    rw [rank,square,stride,compose,← ih]

/-- At any finite generation, this is the shortest uniform spacing.
The readout must be the lamp itself, with no synthesized answers. -/
theorem necessaryStride (h : Pattern g (rank k i)) (pos : 0 < k) {d : Nat}
    (ok : Pattern (sample d g) k) : stride k i ≤ d := by
  cases d with
  | zero =>
    have on : sample 0 g [()] = false := precedes (i := 0) ok.next.2 pos
    change g [] = false at on
    exact False.elim (Bool.false_ne_true (on.symm.trans h.next.1))
  | succ d =>
    apply Nat.le_of_not_gt
    intro small
    have on : sample (d+1) g (wait (k+1)) = true :=
      atMark (f := fromWord (sample (d+1) g) [()]) (d := k) ok.next.2
    unfold sample at on
    rw [waitLength] at on
    have few := Nat.mul_lt_mul_of_pos_right small (Nat.zero_lt_succ k)
    rw [← strideSize,Nat.succ_mul] at few
    have b : d*(k+1)+k < rank k i := Nat.lt_of_succ_lt_succ few
    have dark : g (wait (d*(k+1)+k+1)) = false :=
      precedes (i := d*(k+1)+k) h.next.2 b
    rw [Nat.succ_mul] at on
    exact Bool.false_ne_true (dark.symm.trans on)

/-- Every actual descendant of a checked handoff provides the original
passive responses, at its derived spacing, and is itself more finely
distinguishable. The old source can be absent during this replay. -/
theorem carries (order : Alphabet Switch) (on : f [] = true)
    (gap : first (fromWord f [()]) k = true) {m : Nat} (cap : Cap f (m+2))
    (large : 2 ≤ k) {s : List Unit} {child : Signal}
    (given : (retain order.letters m).run f [] = (s,some child)) (i : Nat) :
    ∃ h, run order.letters ⟨1,child,none⟩ (time (top k) i) = ⟨1+i,h,none⟩ ∧
      (∀ w, sample (stride k (i+1)) h w = f (s ++ w)) ∧
      Pattern h (rank k (i+1)) ∧
      (∀ x, Opportunity (sample (stride k (i+1)) h) x) ∧
      Cap (sample (stride k (i+1)) h) (k+1) ∧ ¬ Cap (sample (stride k (i+1)) h) k ∧
      More (sample (stride k (i+1)) h) h := by
  have yes : ((retain order.letters m).run f []).2.isSome = true := by rw [given]; rfl
  have mark := (permitIff order on gap cap).mp yes
  obtain ⟨_,_,ran,_,ok⟩ := deliver order on gap cap mark
  rw [ran] at given
  cases given
  obtain ⟨h,here,q⟩ := repeated order ok 1 i
  have ranks (n : Nat) : rank (top k) n = rank k (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg top ih
  rw [ranks] at q
  have old := resampled q
  have bigger : k+1 ≤ rank k (i+1) := Nat.le_trans (Nat.add_le_add_left
    (Nat.succ_le_succ (Nat.zero_le i)) k) (diverges large (i+1))
  refine ⟨h,here,?_,q,old.cyclic.live large,old.cyclic.exact.1,old.cyclic.exact.2,
    ⟨_,old.cyclic.exact.1,fun small => q.cyclic.exact.2 (small.larger bigger)⟩⟩
  intro w
  exact (old w).trans ((identify mark on gap w).symm.trans (mark _ _ on (aligned on gap mark m) w))

end Seed.Interval
