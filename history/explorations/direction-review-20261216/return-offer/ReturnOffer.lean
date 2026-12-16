import ReturnDeadline

/-!
Compare a forecast from the tick-12 queue with two actual transitions.
Permission and choice never enter this emitter. Old and shifted runs
differ only at the tick-6 return (for the same tick-7 recovery).
-/
open ReturnPass ReturnPressure ReturnMeeting ReturnReopen ReturnDeadline

def main : IO Unit := do
  let z := moveLast 3 (donor .a [.b,.c] 5) (runFrom .a false 5)
  let owner := run true .bypass z.1 7
  for (date,early) in [(7,false),(8,false),(9,false),(0,false),(7,true)] do
    let wide := fun t => decide (date ≠ 0 ∧ date ≤ t)
    let s := if early then shifted z.2 else eleven (wide 7) (wide 8) (wide 9) z.2
    let current := localStep (wide 12) s
    let paid := moveLast 1 current owner
    for change in [false,true] do
      let enough := decide (current.stock.length ≥ (if change then 2 else 3))
      let countOnly := decide (current.stock.length ≥ 2)
      -- Replay checks the forecast. It is not an input to it.
      let both := fun n =>
        intact true (run true .bypass paid.2 n) &&
        intact true (if change then run (wide 13) .bypass paid.1 n
                     else Nat.repeat (localStep (wide 13)) n paid.1)
      unless enough == (both 0 && both 1 && both 2) do
        throw (IO.userError "counterexample to the two-tick forecast")
      unless (countOnly != report s) == early do
        throw (IO.userError "unexpected result for the count-only control")
      IO.println <| String.intercalate " " [toString date,toString early,toString change,
        toString (occupied current.rightCell),toString (report s),toString enough]
