import TakingTurns

/- Run-time cross-check, kept separate from the proof modules. -/
set_option autoImplicit false
open OrbitAudit

private def row (i : Nat) : Nat → Nat := three (i / 9) ((i / 3) % 3) (i % 3)

def main : IO Unit := do
  for i in [:27] do
    for j in [:27] do
      for k in [:27] do
        let d := [row i, row j, row k]
        let stable := Tiers.check [0] [1,2] 2 3 d 0 0
        let two := Stock.test [0] [1,2] 2 d
        let one := Stock.test [0] [1,2] 1 d
        IO.println s!"{i},{j},{k},{stable},{two},{one}"
