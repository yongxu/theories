import VisitCost

/-!
# Replaying the two visits and both orders

Use the intermediate rows and the exact infinite tails. Evaluating
the nested four-neighbour rule recursively from scratch is exponential.
The printable range below is for replay only.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)

def display (hold here : Bool) (i : Nat) : State :=
  if hold then
    if i ≤ 4 then (early here i).field
    else if i = 5 then (pending here).field
    else if i = 6 then paired here false
    else paired here (clock true (i-7))
  else
    if i ≤ 15 then (rapid here i).field
    else sites (strip (-16-((i-15:Nat):Int)) (tip here+((i-15:Nat):Int)))

theorem faithful (u z : Piece) (hold here : Bool) (i : Nat) :
    (machines u z hold here i).line = display hold here i := by
  rw [(followsPath u z hold here i).1]
  cases hold
  · by_cases h : i ≤ 15
    · rw [fast here i h,display,if_neg (by decide),if_pos h]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 15 ≤ i)
    rw [display,if_neg (by decide),if_neg h,Nat.add_sub_cancel_left]
    funext j
    rw [Bool.eq_iff_iff,front,inside]
  · by_cases h : i ≤ 4
    · rw [opened _ _ _ h,display,if_pos rfl,if_pos h]
    rw [display,if_pos rfl,if_neg h]
    split
    · subst i; rw [(waitThenTake here).1]
    split
    · subst i; rw [(waitThenTake here).2.1]; rfl
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ i)
    rw [heldPhase,Nat.add_sub_cancel_left]

def printRow (hold here : Bool) (n : Nat) : String :=
  let s := display hold here n
  let xs := ((List.range 111).map fun k : Nat => (k : Int)-56).filter s
  String.intercalate " " [toString hold.toNat,toString here.toNat,toString n,
    toString (takes hold n).toNat,toString (relocated hold n s).toNat,
    toString (register s 10).toNat,String.intercalate "," (xs.map toString)]

#print axioms faithful

end ReturnFuel.Rebuild.Fault.Front

def main : IO Unit := do
  for hold in [false,true] do
    for here in [false,true] do
      for n in List.range 37 do
        IO.println (ReturnFuel.Rebuild.Fault.Front.printRow hold here n)
