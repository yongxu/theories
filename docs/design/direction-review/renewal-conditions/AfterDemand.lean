import FiveBooks

/-!
# What the last payment costs the next reader

Net displacement is twice the number of rounds with no charge.
Each real machine that succeeds eventually stops paying. Afterwards
a fresh, passive one-site-per-tick reader can distinguish the two
encounter histories only by keeping pace from the moving location.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Walking

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)
open TripleGrowth (Solid stepSolid)

def urgent (p : Flows) (n : Nat) := (orders p n).1 || (orders p n).2

theorem signal (p : Flows) (h : Bool) (n : Nat) :
    (stop p h n).on = urgent p n := by
  have q := served p h n
  rw [q.need,q.a,q.b]
  rfl

theorem moveBy (p : Flows) (h : Bool) (n : Nat) :
    (journey p h (n+1)).d = if urgent p n then (journey p h n).d else (journey p h n).d+2 := by
  rw [← signal p h n]; rfl

def vacant (p : Flows) := total fun i => (!urgent p i).toNat

theorem drift (p : Flows) (h : Bool) (n : Nat) :
    (journey p h n).d = 2*(vacant p n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moveBy,ih,show vacant p (n+1) = vacant p n + (!urgent p n).toNat from rfl]
    cases urgent p n <;> simp <;> omega

theorem Tracks.done {r : Course} {e : Stream} {t : Trials} {w : Stream} (a : Tracks r e t w)
    (s : live r) : ∃ j, ∀ i, j ≤ i → e i = false := by
  rw [a.1] at s
  rw [a.2]
  exact Trials.stops s

def Quiet (p : Flows) (n : Nat) := ∀ k, n ≤ k → urgent p k = false

theorem quiet {p : Flows} {h : Bool} (a : ∀ b, live (rotating p h b))
    (c : live (thirdUnit p h)) : ∃ n, Quiet p n := by
  obtain ⟨i,l⟩ := (follows p h true).done (a true)
  obtain ⟨j,r⟩ := (follows p h false).done (a false)
  obtain ⟨k,t⟩ := (thirdFollows p h).done c
  refine ⟨i+j+k,fun n hn => ?_⟩
  have first : debit p h (clock true n) (2*n+1) = false := by
    cases clock true n
    · exact r _ (by omega)
    · exact l _ (by omega)
  have second := t (2*n+1) (by omega)
  rw [debit,(slots _ _).2,beq_self_eq_true,show (2*n+1)/2 = n by omega,Bool.true_and] at first
  rw [thirdDebit,decide_eq_true (by omega : (2*n+1)%2 = 1),
    show (2*n+1)/2 = n by omega,Bool.true_and] at second
  rw [← signal p h n,(served p h n).need,first,second]
  rfl

theorem later {p : Flows} {n : Nat} (q : Quiet p n) (h : Bool) (k : Nat) :
    (journey p h (n+k)).d = (journey p h n).d + 2*(k : Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,moveBy,q _ (by omega),ih,if_neg (by decide : ¬ false = true)]
    omega

def coast (s : State) : Nat → State
  | 0 => s
  | i+1 => idle (coast s i)

theorem unchangedLine {p : Flows} {n : Nat} (q : Quiet p n) (h : Bool) (k : Nat) :
    (journey p h (n+k)).group.field = coast (journey p h n).group.field (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let z := stop p h (n+k)
    have none : (z.a || z.b) = false :=
      (served p h (n+k)).need.symm.trans ((signal _ _ _).trans (q _ (by omega)))
    have e : z.rest = z.group.field := by
      unfold Half.rest
      cases a : z.a <;> cases b : z.b <;> rw [a,b] at none <;>
        first | contradiction | funext i; simp [pick]
    change idle z.rest = _
    rw [e,show 2*(k+1) = 2*k+1+1 by omega,coast,coast,← ih]
    rfl

/-- A reader anywhere between the old station and the moving head on
the right. No restriction on how the location within that interval
was chosen. -/
theorem onlyAtHead (p : Flows) (n : Nat) (x : Int)
    (left : -10 ≤ x) (right : x ≤ 10+2*(vacant p n : Int)) :
    (register (journey p false n).group.field x ≠ register (journey p true n).group.field x)
      ↔ x = 10+2*(vacant p n : Int) := by
  have a := (linked p false n).holds
  have b := (linked p true n).holds
  by_cases e : x = 10+2*(vacant p n : Int)
  · rw [e,← drift p false,answer,drift,← drift p true,answer]
    simp
  have m := a.lit x left (by rw [drift]; omega)
  have t := b.lit x left (by rw [drift]; omega)
  simp [register,m,t,e]

private theorem inside {s : State} {d : Int} {h : Bool} (q : Holds h s d) (k : Nat) :
    Solid (coast s k) (-10-(k:Int)) (9+d+(k:Int)) := by
  have f := q.forward
  induction k with
  | zero => simpa [coast] using q.lit
  | succ k ih =>
    have o := stationary (ih (-10) (by omega) (by omega)) (ih (-8) (by omega) (by omega))
    rw [coast,idle,o]
    exact fun i l r => stepSolid _ _ _ (by omega) ih i (by omega) (by omega)

/-- Starting even one place behind the head, no order of passive
unit moves can find the lost answer once real withdrawals stop.
Starting exactly there, the only successful endpoint after k two-tick rounds
requires using the entire eastward allowance. -/
theorem mustFollow {p : Flows} {n : Nat} (q : Quiet p n) (k gap : Nat)
    (l : (gap:Int) ≤ 10+2*(vacant p n : Int)) (x : Int)
    (lo : -(2*(k:Int)) ≤ x) (hi : x ≤ 2*(k:Int)) :
    let i := 10+2*(vacant p n : Int)-(gap:Int)+x
    (register (journey p false (n+k)).group.field i ≠ register (journey p true (n+k)).group.field i)
      ↔ gap = 0 ∧ x = 2*(k:Int) := by
  intro i
  have e := later q false k
  rw [drift,drift] at e
  by_cases b : -10 ≤ i
  · rw [onlyAtHead _ _ _ b (by dsimp [i]; omega)]
    dsimp [i]
    omega
  have bright (h : Bool) : (journey p h (n+k)).group.field i = true := by
    rw [unchangedLine q]
    exact inside (linked p h n).holds (2*k) i (by dsimp [i]; omega)
      (by rw [drift]; dsimp [i] at b ⊢; omega)
  have bad : ¬(gap = 0 ∧ x = 2*(k:Int)) := by dsimp [i] at b; omega
  simp [bad,register,bright]

#print axioms signal
#print axioms drift
#print axioms quiet
#print axioms later
#print axioms unchangedLine
#print axioms onlyAtHead
#print axioms mustFollow

end ReturnFuel.Rebuild.Fault.Front.Touch.Walking
