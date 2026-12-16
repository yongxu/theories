import VisitRun

/-!
# Immediately recharge both machines

The certificate below supplies intermediate rows, not a cutoff.
Both infinite tails and both carriers are checked at every step.
At tick 15 the two fields are solid intervals with different ends.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core.LocalRegeneration

def strip (l r : Int) := (List.range (r-l+1).toNat).map fun i : Nat => l + (i : Int)

theorem inside (i l r : Int) : sites (strip l r) i = true ↔ l ≤ i ∧ i ≤ r := by
  simp only [sites,List.contains_iff_mem,strip,List.mem_map,List.mem_range]
  refine ⟨?_,fun h => ⟨(i-l).toNat,by omega,by omega⟩⟩
  rintro ⟨j,u,v⟩
  omega

def tip (here : Bool) : Int := if here then 9 else 10

def rapid (here : Bool) : Nat → Row
  | 5 => together (withVisit [-7,-5,-4,-2,-1] here true) .ready
  | 6 => together (withVisit [-6,-5,-4,-3,-2,0] here false) .launch
  | 7 => together (withVisit (strip (-7) (-1)) here true) .stay
  | 8 => together (withVisit (strip (-8) 0) here false) .receive
  | 9 => together (withVisit (strip (-9) 1) here true) .stay
  | 10 => together (withVisit (-11 :: strip (-9) 2) here false) .receive
  | 11 => together (withVisit (strip (-12) 3) here true) .stay
  | 12 => together (withVisit (strip (-13) 5) here false) .receive
  | 13 => together (sites (strip (-14) 7 ++ if here then [9] else [9,10])) .stay
  | 14 => together (sites (strip (-15) 8 ++ if here then [] else [9,11])) .receive
  | 15 => together (sites (strip (-16) (tip here))) .stay
  | n => early here n

set_option maxHeartbeats 1400000 in
private theorem rapidStep (here : Bool) (n : Nat) (lo : 4 ≤ n) (hi : n < 15) :
    advanceRow false n (rapid here n) = rapid here (n+1) := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
    n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases here <;> refine verify rfl rfl (checked rfl ?_) <;> intro k <;>
    match k with | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem fast (here : Bool) (n : Nat) (h : n ≤ 15) :
    path false here n = rapid here n := by
  by_cases lo : 4 ≤ n
  · induction lo with
    | refl => exact opened _ _ _ (by decide : 4 ≤ 4)
    | @step i l ih => rw [path,ih (by omega),rapidStep _ i l h]
  rw [opened _ _ _ (by omega)]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl

theorem localUntil (here : Bool) (n : Nat) (h : n ≤ 15) :
    register (path false here n).field 10 = here := by
  rw [fast here n h]
  have t : ∀ b : Bool, ∀ i : Fin 16, register (rapid b i.val).field 10 = b := by decide +kernel
  exact t _ ⟨n,by omega⟩

#print axioms inside
#print axioms fast
#print axioms localUntil

end ReturnFuel.Rebuild.Fault.Front
