import Settlement

open PaidConcepts

/- A separate reader for the two immutable tabular ledgers. -/
def getInt (s : String) : IO Int := do
  let some i := s.toInt? | throw (IO.userError "not an integer")
  return i

def parseBill (t : Nat) (s : String) : IO Bill := do
  let [n, f, v] := s.splitOn "," | throw (IO.userError "invalid bill")
  let m ← getInt n
  if h : 0 < m then
    let delivery := t == 30 || t == 60
    unless v == "0" || (delivery && v == "1") do
      throw (IO.userError "misplaced review fee")
    return ⟨m, h, ← getInt f, delivery, v == "1"⟩
  else throw (IO.userError "nonpositive floor")

def feasible (bs : List Bill) (p : Nat) : Bool :=
  match required 3300000 p bs with
  | some m => decide (m ≤ 3200000)
  | none => false

theorem justified (bs : List Bill) (p : Nat) :
    feasible bs p = true ↔ survives 3300000 p bs 3200000 := by
  rw [PaidConcepts.exact _ _ _ _ (by decide)]
  unfold feasible
  cases required 3300000 p bs <;> simp

def test (bs : List Bill) (n actual : Nat) (price : Int) : Bool :=
  let segment := bs.take n
  let expected := decide (actual ≥ n)
  (feasible segment 720000 == expected) &&
    if price == -1 then !(feasible segment 0)
    else decide (0 ≤ price ∧ price ≤ 3300000) && feasible segment price.toNat &&
      !(feasible segment (price.toNat + 1))

/-- A separate, retrospective calculation. The two payments still sum to 1.44. -/
def settlement (key : String) (bs : List Bill) (seen : Nat) : IO Unit := do
  let first := bs.take 30
  let middle := (bs.drop 30).take 30
  let last := bs.drop 60
  let opening := Settlement.finish 3300000 first 3200000
  let x := Settlement.upfront 3300000 720000 middle opening
  let y := 1440000 - x
  let ok := Settlement.affordable 3300000 first 3200000 &&
    Settlement.affordable 3300000 middle (opening - x)
  let live := fun l => Settlement.testPlan 3300000 first middle l 3200000
  let pass := live (last.take 1) x y
  let full := live last x y
  unless live (last.take 1) 720000 720000 == decide (seen ≥ 61) &&
      live last 720000 720000 == decide (seen ≥ 90) do
    throw (IO.userError "segmented replay disagrees with original")
  if ok then
    let some b := last.head? | throw (IO.userError "empty last segment")
    let margin := Settlement.finish 3300000 middle (opening - x) - y - b.toll 0 - b.floor
    unless pass == decide (0 ≤ margin) do throw (IO.userError "wrong margin")
    IO.println s!"{key}\t{x}\t{y}\t{margin}\t{pass}\t{full}"
  else
    unless !pass && !full do throw (IO.userError "impossible outcome")
    IO.println s!"{key}\t-\t-\t-\tfalse\tfalse"

def main (args : List String) : IO Unit := do
  let (folder, later) ← match args with
    | [folder] => pure (folder, false)
    | [folder, "--defer"] => pure (folder, true)
    | _ => throw (IO.userError "pass the two ledgers' folder [--defer]")
  if later then
    IO.println "seed\tcase\trule\tfirst\tsecond\tmargin60\tpossible61\tpossible90"
  let runs ← IO.FS.lines (folder ++ "/runs.tsv")
  let bills ← IO.FS.lines (folder ++ "/charges.tsv")
  unless runs.size == 361 && bills.size == 361 do
    throw (IO.userError "expect 360 paired rows")
  for (r, c) in (runs.toList.drop 1).zip (bills.toList.drop 1) do
    let row := r.splitOn "\t"
    let tape := c.splitOn "\t"
    unless row.length == 15 && tape.length == 93 && row.take 3 == tape.take 3 do
      throw (IO.userError "wrong key or length")
    let bs ← (tape.drop 3).zipIdx.mapM fun (cell, t) => parseBill t cell
    let seen ← getInt row[3]!
    let a ← getInt row[11]!
    let b ← getInt row[12]!
    unless test bs 61 seen.toNat a && test bs 90 seen.toNat b do
      throw (IO.userError ("invalid price certificate: " ++ r))
    if later then settlement (String.intercalate "\t" (row.take 3)) bs seen.toNat
  unless later do IO.println "Checked both price boundaries and paid outcomes for 360 paired rows."
