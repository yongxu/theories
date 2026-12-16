import SharedCue

/-!
# Which phase changes can a raw cue supply?

Read just the centre, but check all eleven updates within radius five.
A rise 01 cannot precede a fall 10 an EVEN number of ticks later.
The two finite sets below are a backward invariant, not an assumption
about the initial state. Each local implication is checked by the kernel.
-/

namespace CueOrder

open Dao.Core.LocalRegeneration (State step fire)
open LocalPeriod

open TrialTimes EncounterTrace

/-- Bits run from -5 to 2, in spatial order. -/
private def bad (a b c d e f g h : Bool) :=
  (!d && !e && f && !g) ||
  (!d && !e && f && !h) ||
  (!a && !d && e && !g && !h) ||
  (!e && f && !g && !h) ||
  (!a && !d && !e && g && !h) ||
  (!c && !d && e && !g && !h) ||
  (!a && b && c && !d && !e && !g) ||
  (!c && !d && !e && g && !h) ||
  (!d && f && !g && !h)

/-- Intermediate frame: from -4 to 4. -/
private def aux (a b c d e f g h i : Bool) :=
  (!b && c && !d && !e && !f && !g) ||
  (!a && !b && d && !e && !f && !h) ||
  (!a && c && !d && !e && !h && !i) ||
  (!b && !c && !d && !e && f && g && !h) ||
  (!a && !b && d && !e && !f && !i) ||
  (!b && !d && !e && !f && g && h && !i) ||
  (!a && c && !d && !e && !f && !h) ||
  (!b && c && !d && !e && !h && !i) ||
  (!a && !b && !c && d && !e && !g && !h) ||
  (!b && c && !e && !f && !g && !h) ||
  (!a && b && !d && !e && f && !h && !i) ||
  (!b && c && !d && !e && !f && !h) ||
  (!a && c && !d && !e && !f && !g && !i) ||
  (!a && !b && !c && d && !e && !h && !i) ||
  (!a && !b && c && !e && !g && !h && !i) ||
  (!a && !b && c && !d && !f && !g && !h && !i) ||
  (!a && !c && !d && !e && !f && g && h && !i) ||
  (!b && !c && d && !e && f && !g && !h && !i) ||
  (!a && !b && !c && !d && e && !f && g && !h && !i)

private theorem toBad : ∀ a b c d e f g h i j k l : Bool,
    (bad (fire a b d e)
      (fire b c e f)
      (fire c d f g)
      (fire d e g h)
      (fire e f h i)
      (fire f g i j)
      (fire g h j k)
      (fire h i k l)) = true →
      aux d e f g h i j k l = true := by
  decide +kernel

private theorem toAux : ∀ a b c d e f g h i j k l m : Bool,
    (aux (fire a b d e)
      (fire b c e f)
      (fire c d f g)
      (fire d e g h)
      (fire e f h i)
      (fire f g i j)
      (fire g h j k)
      (fire h i k l)
      (fire i j l m)) = true →
      bad b c d e f g h i = true := by
  decide +kernel

private theorem detect : ∀ a b c d e f g h : Bool,
    (f = true → fire d e g h = false → bad a b c d e f g h = true) ∧
    (f = false → fire d e g h = true → bad a b c d e f g h = false) := by
  decide +kernel

def Law (x : History) :=
  ∀ (t : Nat) (i : Int), -5 ≤ i → i ≤ 5 → x (t+1) i = step (x t) i

def pair (x : History) (t : Nat) (b : Bool) :=
  Good b (x t 0) (x (t+1) 0)

private def danger (s : State) := bad (s (-5)) (s (-4)) (s (-3)) (s (-2)) (s (-1)) (s 0) (s 1) (s 2)
private def middle (s : State) := aux (s (-4)) (s (-3)) (s (-2)) (s (-1)) (s 0) (s 1) (s 2) (s 3) (s 4)

variable {x : History} {t : Nat}

private theorem back (h : Law x) (t : Nat) :
    danger (x (t+2)) = true → danger (x t) = true := by
  have first : danger (x (t+2)) = true → middle (x (t+1)) = true := by
    have r := h (t+1)
    unfold danger
    rw [r (-5) (by decide) (by decide),
      r (-4) (by decide) (by decide),
      r (-3) (by decide) (by decide),
      r (-2) (by decide) (by decide),
      r (-1) (by decide) (by decide),
      r 0 (by decide) (by decide),
      r 1 (by decide) (by decide),
      r 2 (by decide) (by decide)]
    exact toBad (x (t+1) (-7)) (x (t+1) (-6)) (x (t+1) (-5)) (x (t+1) (-4)) (x (t+1) (-3)) (x (t+1) (-2)) (x (t+1) (-1)) (x (t+1) 0) (x (t+1) 1) (x (t+1) 2) (x (t+1) 3) (x (t+1) 4)
  intro d
  have f := first d
  have r := h t
  unfold middle at f
  rw [r (-4) (by decide) (by decide),
      r (-3) (by decide) (by decide),
      r (-2) (by decide) (by decide),
      r (-1) (by decide) (by decide),
      r 0 (by decide) (by decide),
      r 1 (by decide) (by decide),
      r 2 (by decide) (by decide),
      r 3 (by decide) (by decide),
      r 4 (by decide) (by decide)] at f
  exact toAux (x t (-6)) (x t (-5)) (x t (-4)) (x t (-3)) (x t (-2)) (x t (-1)) (x t 0) (x t 1) (x t 2) (x t 3) (x t 4) (x t 5) (x t 6) f

theorem ordered (h : Law x) (u : pair x t true) (k : Nat) :
    ¬ pair x (t+2*k) false := by
  have rule (j : Nat) :
      (pair x j false → danger (x j) = true) ∧ (pair x j true → danger (x j) = false) := by
    unfold pair Good
    rw [h j 0 (by decide) (by decide)]
    have d := detect (x j (-5)) (x j (-4)) (x j (-3)) (x j (-2)) (x j (-1)) (x j 0) (x j 1) (x j 2)
    exact ⟨fun e => d.1 e.1 e.2,fun e => d.2 e.1 e.2⟩
  have no (n : Nat) : danger (x (t+2*n)) ≠ true := by
    induction n with
    | zero =>
      change danger (x t) ≠ true
      rw [(rule t).2 u]; decide
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact fun r => ih (back h _ r)
  exact fun e => no k ((rule _).1 e)

/-- Two consecutive lights make this position permanently bright. -/
private theorem together : ∀ a b c d e f g h i : Bool, e = true → fire c d f g = true →
    fire (fire a b d e) (fire b c e f) (fire d e g h) (fire e f h i) = true := by
  decide +kernel

private theorem spread {v : State} (x : v 0 = true) (y : step v 0 = true) :
    fire (step v (-2)) (step v (-1)) (step v 1) (step v 2) = true := by
  have a : step v (-2) = fire (v (-4)) (v (-3)) (v (-1)) (v 0) := rfl
  have b : step v (-1) = fire (v (-3)) (v (-2)) (v 0) (v 1) := rfl
  have c : step v 1 = fire (v (-1)) (v 0) (v 2) (v 3) := rfl
  have d : step v 2 = fire (v 0) (v 1) (v 3) (v 4) := rfl
  rw [a,b,c,d]
  exact together _ _ _ _ _ _ _ _ _ x y

private theorem trap (h : Law x) (a : x t 0 = true) (b : x (t+1) 0 = true) :
    x (t+2) 0 = true := by
  rw [h _ 0 (by decide) (by decide)]
  change fire (x (t+1) (-2)) (x (t+1) (-1)) (x (t+1) 1) (x (t+1) 2) = true
  have r := h t
  rw [r (-2) (by decide) (by decide),
      r (-1) (by decide) (by decide),
      r 1 (by decide) (by decide),
      r 2 (by decide) (by decide)]
  rw [r 0 (by decide) (by decide)] at b
  exact spread a b

theorem forever (h : Law x) (a : x t 0 = true) (b : x (t+1) 0 = true)
    {j : Nat} (s : t ≤ j) : x j 0 = true ∧ x (j+1) 0 = true := by
  induction s with
  | refl => exact ⟨a,b⟩
  | step _ ih => exact ⟨ih.2,trap h ih.1 ih.2⟩

private theorem inner (h : Law x) (t : Nat) : valid (x t) (x (t+1)) = true := by
  have r := h t
  have z (i : Int) (p : -5 ≤ i) (q : i ≤ 5) :
      (x (t+1) i == step (x t) i) = true := by
    rw [r i p q]
    cases step (x t) i <;> rfl
  change ((x (t+1) (-5) == step (x t) (-5)) && ((x (t+1) (-3) == step (x t) (-3)) && ((x (t+1) (-2) == step (x t) (-2)) && ((x (t+1) (-1) == step (x t) (-1)) && ((x (t+1) 0 == step (x t) 0) && ((x (t+1) 1 == step (x t) 1) && ((x (t+1) 2 == step (x t) 2) && ((x (t+1) 3 == step (x t) 3) && ((x (t+1) 5 == step (x t) 5) && true))))))))) = true
  rw [z (-5) (by decide) (by decide),
      z (-3) (by decide) (by decide),
      z (-2) (by decide) (by decide),
      z (-1) (by decide) (by decide),
      z 0 (by decide) (by decide),
      z 1 (by decide) (by decide),
      z 2 (by decide) (by decide),
      z 3 (by decide) (by decide),
      z 5 (by decide) (by decide)]
  rfl

#print axioms ordered
#print axioms forever

/-- Absolute starting time is measured from the common launch of
the two devices. The correct pair at an odd time is reversed. -/
def fits (x : History) (b : Bool) (n : Nat) :=
  pair x n (advance b n)

-- The first successful attempt starts on an even tick because ordinary
-- recovery takes four or six ticks. A later opportunity may have either parity.
def Again (x : History) (b : Bool) :=
  ∃ i j, pair x (2*i) b ∧ 2*i < j ∧ fits x b j

private theorem halves (n : Nat) : ∃ k, n = 2*k ∨ n = 2*k+1 := by
  induction n with
  | zero => exact ⟨0,.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,rfl|rfl⟩ := ih
    · exact ⟨k,.inr rfl⟩
    · exact ⟨k+1,.inl (Nat.mul_succ 2 k).symm⟩

private theorem precedes {i j : Nat} (h : Law x)
    (a : pair x (2*i) false) (b : pair x (2*j) true) : i < j := by
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨k,q⟩ := SharedCue.gap l
  rw [q,Nat.mul_add] at a
  exact ordered h b k a

private theorem afterRise {i j : Nat} (h : Law x)
    (a : x (2*i+1) 0 = false) (b : x (2*j+1) 0 = true) (l : i ≤ j) :
    held (x (2*j+1)) := by
  induction l with
  | refl => exact False.elim (Bool.noConfusion (a.symm.trans b))
  | @step j _ ih =>
    rw [Nat.mul_succ] at b ⊢
    cases e : x (2*j+1) 0 with
    | true => exact returns (inner h _) (inner h _) (ih e)
    | false => exact rise (inner h _) (inner h _) e b

private theorem afterHold {i j : Nat} (h : Law x)
    (a : held (x (2*i+1))) (l : i ≤ j) : held (x (2*j+1)) := by
  induction l with
  | refl => exact a
  | step _ ih =>
    rw [Nat.mul_succ]
    exact returns (inner h _) (inner h _) ih

/-- If 10 at an even time can work twice, there is a rising pair
at an odd time. It must precede every later even 01. -/
private theorem second {i j : Nat} (h : Law x) (a : pair x (2*i) false)
    (b : pair x (2*j) true) {m : Nat} (l : 2*i < m) (c : fits x false m) :
    ∃ k, k < j ∧ pair x (2*k+1) true := by
  obtain ⟨k,rfl|rfl⟩ := halves m
  · unfold fits at c
    rw [SharedCue.advanceEven] at c
    have before := precedes h c b
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ k =>
      rw [Nat.mul_succ] at c
      refine ⟨k,Nat.lt_trans (Nat.lt_succ_self _) before,?_,c.1⟩
      cases r : x (2*k+1) 0 with
      | false => rfl
      | true => exact False.elim (Bool.noConfusion ((trap h r c.1).symm.trans c.2))
  · unfold fits at c
    rw [advance,SharedCue.advanceEven] at c
    refine ⟨k,?_,c⟩
    apply Nat.lt_of_not_ge
    intro p
    have z := (afterHold h (afterRise h a.2 b.2 (Nat.le_of_lt (precedes h a b))) p).1
    exact Bool.noConfusion (z.symm.trans c.1)

/-- Independent of the gap, and even if different on the two runs.
Once each starting phase needs a second chance, at most one can get it. -/
theorem impossible (h : Law x) (a : Again x false) (b : Again x true) : False := by
  obtain ⟨i,m,f,l,s⟩ := a
  obtain ⟨j,n,g,r,d⟩ := b
  obtain ⟨k,e,z⟩ := second h f g l s
  have bright : x (2*j+2) 0 = true := by
    cases y : x (2*j+2) 0 with
    | true => rfl
    | false =>
      obtain ⟨u,w⟩ := SharedCue.gap (Nat.le_of_lt e)
      have q : 2*j+1 = 2*k+1+2*u := by
        rw [w,Nat.mul_add,Nat.add_right_comm]
      have r' : pair x (2*j+1) false := ⟨g.2,y⟩
      rw [q] at r'
      exact False.elim (ordered h z u r')
  have f := forever h (t := 2*j+1) g.2 bright (j := n) r
  unfold fits pair Good at d
  rw [f.1,f.2] at d
  revert d
  cases advance true n <;> decide

#print axioms impossible

end CueOrder
