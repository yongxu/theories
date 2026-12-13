import PairedDraw
import FibreRepair

/-!
Optional bridge to the separate scale study. We use its actual update,
not its damage preparation. All rows draw at the same pair of positions,
in phase, with no other writes. A fixed pair read on just one row can
mislead. A simultaneous two-sample test across all rows is exact.
-/
set_option autoImplicit false

namespace PairedRows
open FibreRepair PairedDraw WorkReserve
open Dao.Core.LocalRegeneration (State fire evolve sites remove)

variable {K : Type}

def Take (b : Bool) (f : Field K) : Field K := fun k => withdraw b (f k)
def AllOn (b : Bool) (f : Field K) := ∀ k, Ready b (f k)
def Order (f g : Field K) := ∀ k, Below (f k) (g k)
def floorAt (s : State) (f : Field K) := ∀ k, Below s (f k)

def draw (u : Shift K) : Nat → Bool → Field K → Prop
  | 0, b, f => AllOn b f
  | n+1, b, f => AllOn b f ∧ draw u n (!b) (step u (Take b f))

def Both (u : Shift K) (b : Bool) (f : Field K) := ∀ n, draw u n b f
def CanWait (u : Shift K) (b : Bool) (f : Field K) :=
  ∃ n, Both u (nextPhase b (wait n)) (run u f n)
def Seen (u : Shift K) (f : Field K) (n : Nat) :=
  AllOn true (run u f n) ∧ AllOn true (run u f (n+1))

private theorem raises {x y : Bool} (le : x = true → y = true) : x.toNat ≤ y.toNat := by
  cases a : x
  · exact Nat.zero_le _
  · rw [le a]
    exact Nat.le_refl _

private theorem mono (u : Shift K) {f g : Field K} (h : Order f g) :
    Order (step u f) (step u g) := by
  intro k i lit
  have a := raises (h (u.down k) (i-2))
  have b := raises (h k (i-1))
  have c := raises (h k (i+1))
  have d := raises (h (u.up k) (i+2))
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true lit)
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d))

private theorem lowerStep (u : Shift K) {s : State} {f : Field K} (h : floorAt s f) :
    floorAt (Dao.Core.LocalRegeneration.step s) (step u f) :=
  mono u (f := fun _ => s) h

private theorem applyCuts (b : Bool) {s : State} {f : Field K} (h : floorAt s f) :
    floorAt (withdraw b s) (Take b f) := by
  intro k i v
  change remove _ _ i = true at v
  unfold remove at v
  cases x : s i
  · rw [x] at v
    exact False.elim (Bool.noConfusion v)
  · unfold Take withdraw remove
    rw [h k i x]
    rw [x] at v
    exact v

private theorem transfer (u : Shift K) {b : Bool} {s : State} {f : Field K}
    (le : floorAt s f) (h : Forever b s) : Both u b f := by
  have lit {t : State} {g : Field K} (c : Bool) (m : floorAt t g) (p : Ready c t) :
      AllOn c g := fun k => ⟨m k _ p.1,m k _ p.2⟩
  intro n
  induction n generalizing s f b with
  | zero => exact lit b le (h 0)
  | succ n ih =>
    exact ⟨lit b le (h 0),ih (lowerStep u (applyCuts b le)) (fun j => (h (j+1)).2)⟩

def middle := sites [-7,-6,-5,-4]

private theorem block : TripleGrowth.Solid middle (-7) (-4) := by
  intro i lo hi
  have pos : i = -7 ∨ i = -6 ∨ i = -5 ∨ i = -4 := by omega
  rcases pos with rfl | rfl | rfl | rfl <;> rfl

private theorem common (u : Shift K) {f : Field K}
    (p : AllOn true f) (q : AllOn true (step u f)) : floorAt middle (step u f) := by
  intro k i h
  have l : step u f k (-7) = true := by
    have a : f k (-6) = true := (p k).1
    have b : f (u.up k) (-5) = true := (p (u.up k)).2
    change fire (f (u.down k) (-9)) (f k (-8)) (f k (-6)) (f (u.up k) (-5)) = true
    rw [a,b]
    cases f (u.down k) (-9) <;> cases f k (-8) <;> rfl
  have r : step u f k (-4) = true := by
    have a : f (u.down k) (-6) = true := (p (u.down k)).1
    have b : f k (-5) = true := (p k).2
    change fire (f (u.down k) (-6)) (f k (-5)) (f k (-3)) (f (u.up k) (-2)) = true
    rw [a,b]
    cases f k (-3) <;> cases f (u.up k) (-2) <;> rfl
  match i with
  | .ofNat _ => exact False.elim (Bool.noConfusion h)
  | .negSucc n =>
    match n with
    | 3 => exact r
    | 4 => exact (q k).2
    | 5 => exact (q k).1
    | 6 => exact l
    | 0 | 1 | 2 | _+7 => exact False.elim (Bool.noConfusion h)

/-- As in the line, count the three waiting ticks from the second sample. -/
theorem start (u : Shift K) {f : Field K} {n : Nat} (seen : Seen u f n) (b : Bool) :
    Both u b (run u f (n+1+3)) := by
  have a := common u seen.1 seen.2
  exact transfer u (lowerStep u (lowerStep u (lowerStep u a))) (fromFour block b)

private theorem leTake (b : Bool) {f g : Field K} (h : Order f g) : Order (Take b f) g := by
  intro k i hit
  apply h
  unfold Take withdraw remove at hit
  cases e : f k i
  · rw [e] at hit
    exact False.elim (Bool.noConfusion hit)
  · rfl

/-- In an outer withdrawal, every voter's outer sites disappear. To
provide both inner sites next tick, each row already needs both now. -/
private theorem inner (u : Shift K) {f : Field K} (p : AllOn true (step u (Take false f))) :
    AllOn true f := by
  intro k
  let t := Take false f
  have a (j : K) : t j (-7) = false := Bool.and_false _
  have b (j : K) : t j (-4) = false := Bool.and_false _
  have l := (p k).1
  have r := (p k).2
  change fire (t (u.down k) (-8)) (t k (-7)) (t k (-5)) (t (u.up k) (-4)) = true at l
  change fire (t (u.down k) (-7)) (t k (-6)) (t k (-4)) (t (u.up k) (-3)) = true at r
  rw [a,b] at l
  rw [a,b] at r
  have m : Order t f := leTake false (fun _ _ h => h)
  have claim : ∀ x y, fire x false y false = true → y = true := by
    intro x y; cases x <;> cases y <;> decide
  have other : ∀ x y, fire false x false y = true → x = true := by
    intro x y; cases x <;> cases y <;> decide
  exact ⟨m k (-6) (other _ _ r),m k (-5) (claim _ _ l)⟩

private theorem needed (u : Shift K) {f g : Field K} (h : Order f g)
    (p : AllOn true (step u (Take false f))) :
    AllOn true g ∧ AllOn true (step u g) := by
  have l := inner u p
  have m := mono u (leTake false h)
  exact ⟨fun k => ⟨h k _ (l k).1,h k _ (l k).2⟩,fun k => ⟨m k _ (p k).1,m k _ (p k).2⟩⟩

theorem exact (u : Shift K) (b : Bool) (f : Field K) :
    CanWait u b f ↔ ∃ n, Seen u f n := by
  constructor
  · rintro ⟨n,p⟩
    have eq : Order (run u f n) (run u f n) := fun _ _ e => e
    cases v : nextPhase b (wait n)
    · rw [v] at p
      exact ⟨n,needed u eq (p 1).2⟩
    · rw [v] at p
      exact ⟨n+1,needed u (mono u (leTake true eq)) (p 2).2.2⟩
  · rintro ⟨n,seen⟩
    exact ⟨n+1+3,start u seen _⟩

/-! ## Same preparation and reported pair, different dependency -/

def switched : Shift Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
def seed (k : Bool) : State := if k then sites [] else middle
def one (k : Bool) : State := if k then sites [] else sites [-6,-5]
def zero (_ : Bool) : State := fun _ => false

private theorem sub (m j : Nat) : Int.subNatNat (m+j) j = Int.ofNat m :=
  (Dao.Core.Arithmetic.subNatNatOfGe (Nat.le_add_left j m)).trans
    (congrArg Int.ofNat (Dao.Core.Arithmetic.addSubCancel m j))

private theorem first : Agree (step switched seed) one := by
  intro k i
  match i with
  | .ofNat n =>
    match n with
    | 0 | 1 => cases k <;> rfl
    | m+2 =>
      unfold step
      rw [show Int.ofNat (m+2) - 2 = Int.ofNat m from sub m 2,
        show Int.ofNat (m+2) - 1 = Int.ofNat (m+1) from sub (m+1) 1]
      cases k <;> rfl
  | .negSucc n =>
    match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 => cases k <;> rfl

private theorem second : Agree (step switched one) zero := by
  intro k i
  match i with
  | .ofNat n =>
    match n with
    | 0 | 1 => cases k <;> rfl
    | m+2 =>
      unfold step
      rw [show Int.ofNat (m+2) - 2 = Int.ofNat m from sub m 2,
        show Int.ofNat (m+2) - 1 = Int.ofNat (m+1) from sub (m+1) 1]
      cases k <;> rfl
  | .negSucc n =>
    match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => cases k <;> rfl

/-- The observed row separately passes the exact one-line test. With
crossed long steps the SAME two samples occur before total extinction. -/
theorem wrongRow (b : Bool) :
    Signal (seed false) 0 ∧ Forever b (evolve (seed false) 4) ∧
    Ready true (run switched seed 0 false) ∧ Ready true (run switched seed 1 false) ∧
    ∀ n, Agree (run switched seed (n+2)) zero := by
  have l : Signal (seed false) 0 := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  refine ⟨l,confirmed l b,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  intro n
  induction n with
  | zero =>
    intro k i
    exact (next switched first k i).trans (second k i)
  | succ _ ih => exact next switched ih

#print axioms start
#print axioms exact
#print axioms wrongRow
end PairedRows
