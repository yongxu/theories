import Init

/-!
A four-port switch and the equatorial coordinates of a spin.
Each step on a specified branch returns twice its probability and the next
state. Impossible branches have weight zero. The passage from matrices to
these coordinates, and the bound for general quantum instruments, are in
the accompanying note.
-/

namespace Echo

inductive Port where
  | east | north | west | south
  deriving DecidableEq

open Port

def quarter : Port → Port
  | east => north
  | north => west
  | west => south
  | south => east

def turn (k p : Port) : Port :=
  match k with
  | east => p
  | north => quarter p
  | west => quarter (quarter p)
  | south => quarter (quarter (quarter p))

def mirror : Port → Port
  | east => east
  | north => south
  | west => west
  | south => north

/-- The four ports correspond to the four pure directions, not to all mixtures. -/
def xy : Port → Int × Int
  | east => (1, 0)
  | north => (0, 1)
  | west => (-1, 0)
  | south => (0, -1)

/-- The named port specifies the positive answer. Its opposite is negative. -/
inductive Op where
  | rotate | reflect
  | read (positive : Port) (negativeResult : Bool)

def branch (p : Port) (negative : Bool) := if negative then turn west p else p

def dial (k : Port) : Op → Nat × Port
  | .rotate => (2, quarter k)
  | .reflect => (2, mirror k)
  | .read p r =>
    let v := branch p r
    (if k = v then 2 else if k = turn west v then 0 else 1, v)

def spin (u : Int × Int) : Op → Nat × (Int × Int)
  | .rotate => (2, -u.2, u.1)
  | .reflect => (2, u.1, -u.2)
  | .read p r =>
    let v := xy (branch p r)
    ((1 + u.1 * v.1 + u.2 * v.2).toNat, v)

def run {S : Type} (step : S → Op → Nat × S) (s : S) : List Op → Nat × S
  | [] => (1, s)
  | o :: rest =>
    let first := step s o
    let next := run step first.2 rest
    (first.1 * next.1, next.2)

private theorem one (k : Port) (o : Op) :
    spin (xy k) o = ((dial k o).1, xy (dial k o).2) := by
  cases o with
  | rotate | reflect => cases k <;> rfl
  | read p r => cases k <;> cases p <;> cases r <;> rfl

/-- A list contains the actual outcomes along one path of a decision tree. -/
theorem samePath (k : Port) (ops : List Op) :
    run spin (xy k) ops = ((run dial k ops).1, xy (run dial k ops).2) := by
  induction ops generalizing k with
  | nil => rfl
  | cons o ops ih =>
    rw [run, run, one]
    change ((dial k o).1 * (run spin (xy (dial k o).2) ops).1,
      (run spin (xy (dial k o).2) ops).2) = _
    rw [ih]

/-- b = true adds half a turn to the second setting. -/
def later (k : Port) (b : Bool) := branch k b

def finish (k : Port) (b : Bool) (middle : Port → Port) :=
  turn (later k b) (middle (turn k east))

/-- Reindexing uniform k by one step pairs the two passive output laws. -/
theorem passive (k : Port) : finish k false id = finish (quarter k) true id := by
  cases k <;> rfl

theorem echo (k : Port) (b : Bool) : finish k b mirror = branch east b := by
  cases k <;> cases b <;> rfl

/-- At fixed second setting l the two first settings are l and its opposite.
The decoder may see l and the projective result. The score is out of four. -/
def score (p l : Port) (guessPos guessNeg : Bool) :=
  (dial (later l guessPos) (.read p false)).1 +
  (dial (later l guessNeg) (.read p true)).1

def cap (p l : Port) := if l = p ∨ l = turn west p then 4 else 2

private theorem localCap (p l : Port) (s t : Bool) :
    score p l s t ≤ cap p l := by
  cases p <;> cases l <;> cases s <;> cases t <;> decide

/-- Even revealing the second setting after the first hard read cannot
raise success above 12/16. Randomized decoders are mixtures of these. -/
theorem hardReadCeiling (p : Port) (g : Port → Bool → Bool) :
    let points := fun l => score p l (g l false) (g l true)
    points east + points north + points west + points south ≤ 12 := by
  have h (l : Port) := localCap p l (g l false) (g l true)
  have total : cap p east + cap p north + cap p west + cap p south = 12 := by
    cases p <;> rfl
  exact total ▸ Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h east) (h north))
    (h west)) (h south)

/-- The actual strategy requires no access to l. Sum the probabilities of
the two intermediate results times the conditional chance of a correct end. -/
def readThenEcho (k : Port) (b : Bool) :=
  let path := fun r =>
    let (w, v) := dial k (.read east r)
    w * (dial (turn (later k b) (mirror v)) (.read east b)).1
  path false + path true

theorem hardReadAttains (b : Bool) :
    readThenEcho east b + readThenEcho north b +
    readThenEcho west b + readThenEcho south b = 12 := by
  cases b <;> rfl

/-- For each k, a uniform second setting of matching parity or opposite
parity. The sums below are eight times the branch probabilities. -/
def paritySum {R : Type} [Add R] (f : Port → Port → R) (opposite : Bool) :=
  let pair := fun k =>
    let l := if opposite then quarter k else k
    f k l + f k (turn west l)
  pair east + pair north + pair west + pair south

/-- The hypothesis follows from a single use of the last phase channel.
It suffices even if the first setting is known exactly. -/
theorem parityBlind {R : Type} [Add R] [Std.Commutative (α := R) (· + ·)]
    (f : Port → Port → R)
    (h : ∀ k, f k east + f k west = f k north + f k south) :
    paritySum f false = paritySum f true := by
  have swap (k i j) : f k i + f k j = f k j + f k i := Std.Commutative.comm _ _
  change (f east east + f east west) + (f north north + f north south) +
      (f west west + f west east) + (f south south + f south north) =
    (f east north + f east south) + (f north west + f north east) +
      (f west south + f west north) + (f south east + f south west)
  rw [swap north west east, swap west west east, swap west south north,
      swap south south north, h east, h north, h west, h south]

/-- Reusing each setting twice turns the hidden parity relation into a port. -/
theorem twice (k l : Port) (opposite : Bool)
    (h : l = (if opposite then quarter k else k) ∨
         l = turn west (if opposite then quarter k else k)) :
    turn l (turn l (turn k (turn k east))) = branch east opposite := by
  cases h with
  | inl e | inr e => subst l; cases k <;> cases opposite <;> rfl

#print axioms samePath
#print axioms passive
#print axioms echo
#print axioms hardReadCeiling
#print axioms hardReadAttains
#print axioms parityBlind
#print axioms twice

end Echo
