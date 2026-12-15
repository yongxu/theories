import TimingCases

set_option autoImplicit false
open OrbitAudit.Stock.Inquiry OrbitAudit.Stock.Dates
open Timing Timing.Tests Receipts.Item

private def words : List A :=
  let acts := [none,some x,some y]
  acts.flatMap fun i => acts.flatMap fun j => acts.map fun k => [i,j,k]

private def code (p : A) : String :=
  String.join (p.map fun a => match a with | none => "-" | some x => "x" | some y => "y")

private def casesOf {W : Type} (name : String) (t : Test W Good) (s : W) : IO Unit := do
  let ps := String.intercalate "/" ((words.filter (canDo t s)).map code)
  for a in [3:9] do
    for b in [2:a] do
      for c in [1:b] do
        IO.println s!"{name},{a},{b},{c},{ps},{(test t s a b c).toNat}"

def main : IO Unit := do
  for e in [false,true] do
    for m in [false,true] do
      for o in [false,true] do
        for l in [false,true] do
          let id := s!"{e.toNat}{m.toNat}{o.toNat}{l.toNat}"
          casesOf id (supplier ⟨e,m,o,l⟩) []
  for h in [false,true] do
    for r in [false,true] do
      casesOf s!"R{h.toNat}{r.toNat}" (Receipts.shop ⟨h,r⟩) Receipts.Day.first
  casesOf "Queue" (queue Good) [x,y]
