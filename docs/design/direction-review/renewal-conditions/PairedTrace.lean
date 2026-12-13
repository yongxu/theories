import FirstReturn

/-!
# Observable events, from the same pair histories

One short tick affects both sides. A row covers ticks 0 through 12.
A mark names a reactivation (+), a long right landing (R), a short
right landing (X) or a left exchange without reactivation (.).
-/
namespace ReturnFuel.Common.Record

open Relay (point trial)

def mark (goRight paid wide : Bool) : Char :=
  if goRight then (if wide then 'R' else 'X') else if paid then '+' else '.'

def line (d e : ReturnPass.Piece) (odd : Bool) (w : Stream) (i : Nat) :=
  let t := priority d e (slot false) (slot odd)
  (mark ((t.a w).go w i).live.right (t.da w w i) (w i),
   mark ((t.b w).go w i).live.right (t.db w w i) (w i))

def glyph (p : Stream) (odd : Bool) (w : Stream) (i : Nat) :=
  let y := (point p (slot odd) w i).atStage
  mark y.frame.right (p i && y.charge) (w i)

def remaining (w : Stream) (i : Nat) :=
  clock true i && !(clock true i && (point (clock true) (slot false) w i).atStage.charge)

def icons (odd : Bool) (w : Stream) (i : Nat) :=
  (glyph (clock true) false w i, glyph (remaining w) odd w i)

theorem faithful (d e : ReturnPass.Piece) (odd : Bool) (w : Stream) (i : Nat) :
    line d e odd w i = icons odd w i := by
  have h (p : Stream) (q : ReturnPass.Piece) (a : Bool) :
      mark ((trial q p (slot a)).go w i).live.right (take (trial q p (slot a)) w i) (w i) =
        glyph p a w i := by
    change mark ((trial q p (slot a)).state w i).right _ _ = _
    unfold take
    rw [(Relay.represents ..).2,Relay.drawsAt]; rfl
  have eq : spare d (slot false) w = remaining w := by
    funext j
    unfold spare take remaining
    rw [Relay.drawsAt]
  simp only [line,Pair.da,Pair.db,priority,eq,h,icons]

def tally (odd : Bool) (k : Nat) (i : Nat) :=
  let w := blot (late 0) k
  let a := point (clock true) (slot false) w i
  let b := point (remaining w) (slot odd) w i
  a.misses + a.atStage.credit + (b.misses + b.atStage.credit)

theorem price (d e : ReturnPass.Piece) (odd : Bool) (k i : Nat) :
    let w := blot (late 0) k
    let t := priority d e (slot false) (slot odd)
    (t.a w).paid w i + (t.b w).paid w i = tally odd k i := by
  intro w t
  have eq : spare d (slot false) w = remaining w := by
    funext j
    unfold spare take remaining
    rw [Relay.drawsAt]
  change (trial d (clock true) (slot false)).paid w i +
    (trial e (spare d (slot false) w) (slot odd)).paid w i = _
  rw [eq,Relay.bill,Relay.bill]
  rfl

theorem reverse : tally true 5 13 = 3 ∧ tally false 5 13 = 2 := by decide +kernel

def showRow (k : Nat) (odd : Bool) : String :=
  let r := (List.range 13).map (icons odd (blot (late 0) k))
  String.intercalate " " [toString k,if odd then "saved" else "clamped",
    String.ofList (r.map Prod.fst),String.ofList (r.map Prod.snd),toString (tally odd k 13)]

#print axioms faithful
#print axioms price
#print axioms reverse
end ReturnFuel.Common.Record

def main : IO Unit := do
  for k in List.range 9 do
    for b in [true,false] do
      IO.println (ReturnFuel.Common.Record.showRow k b)
