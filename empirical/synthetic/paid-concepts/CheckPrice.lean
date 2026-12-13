import Price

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

def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "pass the two ledgers' folder")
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
  IO.println "Checked both price boundaries and paid outcomes for 360 paired rows."
