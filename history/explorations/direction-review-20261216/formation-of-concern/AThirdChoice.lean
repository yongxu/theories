import WhatARefusalTells

/- The only declined item gets cheaper. Nonetheless a later third
    choice can make every fixed explanation impossible. Prices that
    vary together cannot be replaced by independent intervals. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry.Three

inductive Day | first | middle | last deriving DecidableEq
open Day
inductive Good | x | y deriving DecidableEq
open Good

def offers (back : Bool) : Test Day Good where
  offer
    | first => [x]
    | middle => if back then [y,x] else [x,y]
    | last => [x,y]
  advance s _ := match s with
    | first => middle
    | _ => last

def record : Pick Day Good
  | first,_ => none
  | _,l => collect (fun z => if z = x then 2 else 1) l

theorem legal : mayWait record := by
  intro s l z h
  have ok := lawful (S := Day) (fun q => if q = x then 2 else 1) s l
  unfold fixed at ok
  cases s <;> simp only [record] at h
  · contradiction
  all_goals rw [h] at ok; exact ok

def path (back : Bool) := run (offers back) record 3 first []

theorem rows (back : Bool) : path back =
    [(first,[x],none),(middle,if back then [y,x] else [x,y],some x),(last,[y],some y)] := by
  cases back <;> rfl

def fee (p a b q : Nat) : Day → Good → Nat
  | first,_ => p
  | middle,x => a
  | middle,y => b
  | last,_ => q

/-- Exact lower price of x implied by the two takes. -/
def limit (back : Bool) (a b q : Nat) :=
  a + max 1 (q + 1 - b + (if back then 1 else 0))

theorem value (back : Bool) (p a b q : Nat) :
    required (exactCost (fee p a b q)) (path back) x = limit back a b q := by
  rw [rows]
  cases back <;>
    simp [required,raise,floorNet,net,exactCost,fee,limit,earlier,evalSet,foldNatMax,natMax]
  all_goals first | omega | split <;> omega

theorem costs_iff (back : Bool) (p a b q : Nat) :
    (∃ u, run (offers back) (buys u (fee p a b q)) 3 first [] = path back) ↔
      limit back a b q ≤ p := by
  obtain ⟨v,o,_⟩ := run_once legal (offers back) 3 first []
  simp only [path,feedback,refusal_iff v o]
  change clears (exactCost (fee p a b q)) (path back) ↔ _
  have w := value back p a b q
  rw [rows] at w ⊢
  simp [clears,w]
  rfl

/-- Even if the common charge is wholly unknown, no fixed value system
   can reproduce the record when the first and last charges agree. -/
theorem tiedPrices (back : Bool) (p : Nat) :
    ¬ ∃ u, run (offers back) (buys u (fee p 0 0 p)) 3 first [] = path back := by
  rw [costs_iff]
  unfold limit
  omega

/-- Fixed charges for all three decisions, not chosen by a branching rule.
    Every two observations can be explained in the original price setting. -/
theorem separately (p : Nat) (high : 0 < p) :
    (∃ u, choose u (fee p 0 0 p first) [x] = none ∧
          choose u (fee p 0 0 p middle) [x,y] = some x) ∧
    (∃ u, choose u (fee p 0 0 p first) [x] = none ∧
          choose u (fee p 0 0 p last) [y] = some y) ∧
    (∃ u, choose u (fee p 0 0 p middle) [x,y] = some x ∧
          choose u (fee p 0 0 p last) [y] = some y) := by
  refine ⟨⟨fun _ => 1,?_⟩,⟨fun z => if z = x then 0 else p+1,?_⟩,⟨fun _ => p+1,?_⟩⟩
  all_goals simp [take_iff,leave_iff,earlier,net,fee] <;> omega

/-- If the two unknown prices can be chosen separately, there is already
    a fixed explanation within the very narrow band [p,p+1]. -/
theorem separatePrices (p : Nat) :
    ∃ u, run (offers false) (buys u (fee (p+1) 0 0 p)) 3 first [] = path false := by
  rw [costs_iff]; simp [limit]

theorem positionMatters (p : Nat) :
    ¬ ∃ u, run (offers true) (buys u (fee (p+1) 0 0 p)) 3 first [] = path true := by
  rw [costs_iff]; simp [limit]

#print axioms costs_iff
#print axioms tiedPrices
#print axioms separately
#print axioms separatePrices
#print axioms positionMatters
end OrbitAudit.Stock.Inquiry.Three
