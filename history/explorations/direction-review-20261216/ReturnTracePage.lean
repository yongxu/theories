import ReturnTrace

/-!
Reproduce the two decisions in the early handoff. The webpage reads
these rows directly. No second implementation of the dynamics is used.
After delivery five the working contact again determines the route.
-/

namespace ReturnTracePage

open ReturnPass ReturnPressure ReturnTrace

private def tag : Piece → String
  | .a => "a"
  | .b => "b"
  | .c => "c"

private def piece (p : Option Piece) := (p.map tag).getD "-"

-- The lost lifetime distinction is deliberately absent in this view.
private def row (state : ReturnPass.State) (before : Option ReturnPass.State) : String :=
  let stock := if state.stock.isEmpty then "-" else String.join (state.stock.map tag)
  let back := before.bind fun s =>
    if returning s then held (if s.right then s.rightCell else s.leftCell) else none
  String.intercalate " " [stock,piece (held state.leftCell),piece (held state.rightCell),
    if state.right then "R" else "L",piece back]

def records (w bypass : Bool) : List ReturnPass.State :=
  let full := ReturnTrace.step false true true
  let x := (openAt false)
  let y := sixth w bypass
  [seed,(full emptyStart).field,x.field,(full x).field,
    (fourth false w).field,fifth w bypass,y,coupled w y,coupled w (coupled w y)]

def run (w bypass : Bool) : IO Unit := do
  let mode := (if w then "long" else "short") ++ (if bypass then "-bypass" else "-cross")
  let mut prev := none
  for s in records w bypass do
    IO.println (mode ++ " " ++ row s prev)
    prev := some s

end ReturnTracePage

def main : IO Unit := do
  for w in [true,false] do
    for bypass in [true,false] do
      ReturnTracePage.run w bypass
