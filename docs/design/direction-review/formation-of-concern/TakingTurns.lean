import InAnyOrder
import UsingOnce
import RankedRuns

/- Same offers and scores, equal sequence of withdrawals. Compare a fresh
stock every time, one shared stock, and one change to the order of rows. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Examples

def A := [0,3]
def B := [1,2,4,5]

def deal (r i : Nat) : Nat := (i / 3) * 3 + (i + r) % 3

def rows := [deal 0, deal 1, deal 2]

def value (x : Nat) := 5 - x + 1

theorem positive (x : Nat) : 0 < value x := Nat.succ_pos _

/-- For any assignment whatsoever when choices are replenished. -/
theorem fresh (w : Nat → Nat) : ratio A B rows 2 w :=
  (Tiers.universal_iff A B rows 2).mp (by decide) w

/-- Every side still has an option at every comparison. -/
def occupied (A B : List Nat) (w : Nat → Nat) (spent : List Nat) :
    List (Nat → Nat) → Bool
  | [] => true
  | m::ms =>
    let a := openTo A m spent
    let b := openTo B m spent
    !a.isEmpty && !b.isEmpty && occupied A B w ((collect w (a++b)).toList ++ spent) ms

theorem sixOutcomes :
    tally (scored rows value) A B = 1 ∧ tally (scored rows value) B A = 2 ∧
    tally (scored (shift rows) value) A B = 1 ∧ tally (scored (shift rows) value) B A = 2 ∧
    occupied A B value [] rows = true ∧ occupied A B value [] (shift rows) = true ∧
    play A B value [] rows = [0,1,2].map leftWin ∧
    play A B value [] (shift rows) = [0,1,2].map rightWin := by
  decide

/-- Looking only at one label at a time can miss a tie made by a shared
label on the other row. Here k = 1 and there are exactly two rows. -/
def shared := [three 0 1 1, three 2 0 2]

theorem oneIsTooFew :
    (∀ x : Nat, ratio [0] [1,2] shared 1 (highlight x)) ∧
    ¬ ratio [0] [1,2] shared 1 (two 0 2) := by
  constructor
  · intro x
    by_cases a : x = 0
    · subst x; unfold ratio; decide
    by_cases b : x = 1
    · subst x; unfold ratio; decide
    by_cases c : x = 2
    · subst x; unfold ratio; decide
    simp [ratio,tally,scored,shared,strictlyPrefersB,evalSet,foldNatMax,natMax,
      Function.comp_def,three,highlight,Ne.symm a,Ne.symm b,Ne.symm c]
  · unfold ratio; decide



/-- With the same valuation, only the rows that stay in place are A wins.
Check each permutation, not just the two extreme outcomes. -/
def orders := [[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]]

theorem eachOrder :
    orders.map (fun r => left (play A B value [] (r.map deal))) = [3,0,0,1,1,1] ∧
    orders.map (fun r => right (play A B value [] (r.map deal))) = [0,3,3,2,2,2] ∧
    orders.all (fun r => (play A B value [] (r.map deal)).map Prod.fst ==
      [some 0,some 1,some 2]) = true := by decide

def four (a b c d i : Nat) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Tied outcomes 0 and 1 first, with 2 still available to both sides later.
Going from A-first to B-first in play swaps the *record* fields as well. -/
def tieOrder := [four 0 0 1 0, four 0 2 1 2]

theorem tieConvention :
    (∀ w : Nat → Nat, left (play [0,1] [2,3] w [] tieOrder) ≤
      right (play [0,1] [2,3] w [] tieOrder)) ∧
    play [0,1] [2,3] (three 2 2 1) [] tieOrder =
      [(some 0,false,false),(some 1,false,true)] ∧
    play [2,3] [0,1] (three 2 2 1) [] tieOrder =
      [(some 1,false,false),(some 0,false,true)] ∧
    occupied [0,1] [2,3] (three 2 2 1) [] tieOrder = true ∧
    occupied [2,3] [0,1] (three 2 2 1) [] tieOrder = true := by
  constructor
  · intro w
    have h := (test_iff [0,1] [2,3] 1 tieOrder).mp (by decide) w
    rwa [Nat.one_mul] at h
  · decide

def early := four 0 0 1 2
def late := four 1 0 0 0
def safeOrder := [early,early,late]
def exposedOrder := [late,early,early]

/-- A *universal* guarantee can differ between row orders. Here the two
earlier shared offers force at least one B win if A is to win in the last
row. With the exceptional row first the guarantee already fails at 0/1 scores. -/
theorem orderChangesTest :
    Tiers.check [0] [1,2,3] 2 3 safeOrder 0 0 = true ∧
    Tiers.check [0] [1,2,3] 2 3 exposedOrder 0 0 = true ∧
    test [0] [1,2,3] 1 safeOrder = true ∧ test [0] [1,2,3] 1 exposedOrder = false ∧
    play [0] [1,2,3] (three 3 1 2) [] safeOrder =
      [(some 0,false,false),rightWin 2,leftWin 1] ∧
    play [0] [1,2,3] (three 0 1 0) [] exposedOrder =
      [leftWin 1,(some 0,false,false),(some 2,false,false)] := by decide




/-- Restore the names of the two sides after scanning the second list first. -/
def restoreSides (e : Entry Nat) : Entry Nat := (e.1,e.2.2,e.2.1)

def atLeast (k : Nat) (trace : List (Entry Nat)) : Bool :=
  decide (k * left trace ≤ right trace)

theorem namedSides :
    checkRuns false [0,1] [2,3] tieOrder (atLeast 1) = true ∧
    checkRuns true [2,3] [0,1] tieOrder
      (fun t => atLeast 1 (t.map restoreSides)) = false ∧
    (play [2,3] [0,1] (three 2 2 1) [] tieOrder).map restoreSides =
      [(some 1,false,false),leftWin 0] := by decide

theorem floorMatters :
    checkRuns false [0] [1,2,3] exposedOrder (atLeast 1) = false ∧
    checkRuns true [0] [1,2,3] exposedOrder (atLeast 1) = true := by decide

theorem allPositive (w : Nat → Nat) (pos : ∀ x, 0 < w x) :
    left (play [0] [1,2,3] w [] exposedOrder) ≤ right (play [0] [1,2,3] w [] exposedOrder) := by
  have h := (runs_iff true [0] [1,2,3] exposedOrder (atLeast 1)).mp floorMatters.2 w (fun _ => pos)
  rwa [atLeast,decide_eq_true_eq,Nat.one_mul] at h

#print axioms positive
#print axioms fresh
#print axioms sixOutcomes
#print axioms oneIsTooFew
#print axioms eachOrder
#print axioms tieConvention
#print axioms orderChangesTest
#print axioms namedSides
#print axioms floorMatters
#print axioms allPositive

end OrbitAudit.Stock.Examples
