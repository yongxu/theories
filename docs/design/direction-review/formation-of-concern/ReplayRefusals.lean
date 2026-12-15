import FinerValues

/- Exhaustive only at the dimensions in REFUSAL-TEST.zh.md. Emit the actual
    menus too, so differences in stock filtering cannot disappear in counts. -/
set_option autoImplicit false
open OrbitAudit.Stock.Inquiry

private def menus : List (List Nat) := [[],[0],[1],[0,1],[1,0],[0,0],[1,0,1]]

abbrev Limits := ((Nat × Nat) × (Nat × Nat))
private def two (a b : Nat) : Limits := ((a,b),(a,b))

private def cell : Nat → Nat → Limits
  | 0,_ => two 0 0
  | 1,_ => two 0 1
  | 2,1 | 3,1 => two 0 0
  | 2,_ => two 1 2
  | 3,_ => two 2 2
  | 4,0 => ((1,1),(0,0))
  | 4,1 => ((0,0),(2,2))
  | 4,_ => ((2,2),(1,1))
  | _,0 => ((0,1),(1,2))
  | _,1 => ((1,1),(0,2))
  | _,_ => ((2,2),(0,1))

private def rangeAt (k day x : Nat) : Nat × Nat :=
  if x = 0 then (cell k day).1 else (cell k day).2

private def limits (k : Nat) : Band Nat Nat where
  low s x := (rangeAt k s x).1
  high s x := (rangeAt k s x).2
  ok s x := by
    have both : ∀ z, (cell k z).1.1 ≤ (cell k z).1.2 ∧ (cell k z).2.1 ≤ (cell k z).2.2 := by
      intro z
      unfold cell
      split <;> decide
    unfold rangeAt
    split
    · exact (both s).1
    · exact (both s).2

private def plans (day : Nat) (used : List Nat) :
    List (List Nat) → List (Log Nat Nat)
  | [] => [[]]
  | l::ls =>
    let open' := free used l
    (none::open'.eraseDups.map some).flatMap fun a =>
      (plans (day+1) (a.toList ++ used) ls).map fun rest => (day,open',a)::rest

private def code (l : List Nat) : String := String.join (l.map toString)

private def rankings : List (List Nat) :=
  (List.range 27).filterMap fun i =>
    let r := [i / 9, i / 3 % 3, i % 3]
    if 0 ∈ r ∧ (2 ∈ r → 1 ∈ r) then some r else none

private def posted (r : Log Nat Nat) (m p q : Nat) : Bool :=
  testPrices (byPrice (fun day => (if day == 0 then p else if day == 1 then 0 else q) * m)) r

private def extra (r : Log Nat Nat) (m : Nat) : String :=
  let p := posted r m 1 1
  let q := posted r m 2 2
  let independentEnds := p || q || posted r m 1 2 || posted r m 2 1
  let binary := (List.range 8).any fun k =>
    testPrices (byPrice (fun day => (k / 2^day % 2) * m)) r
  code ([p,q,p || q,independentEnds,binary].map Bool.toNat)

def main : IO Unit := do
  for i in [:menus.length] do
    for j in [:menus.length] do
      for k in [:menus.length] do
        for r in plans 0 [] [menus[i]!,menus[j]!,menus[k]!] do
          let actions := code (r.map fun row => row.2.2.getD 2)
          let offers := String.intercalate "/" (r.map fun row => code row.2.1)
          let results := code ((List.range 6).map fun b => (testPrices (limits b) r).toNat)
          let tiers := code (rankings.map fun c =>
            (testPrices (byPrice (spread r (fun s => c[s]!))) r).toNat)
          IO.println s!"{i}{j}{k},{actions},{offers},{results},{span r},{tiers},{extra r 1},{extra r 2}"
