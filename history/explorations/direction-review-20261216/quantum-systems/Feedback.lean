import Echo

/-!
Each visit consumes a probe, reports a sign and overwrites a hidden sign.
False denotes +, true denotes -. A kernel entry is 20 times its probability.
No probability is conditioned on a zero-weight branch.
-/

namespace Feedback

open Echo Echo.Port

abbrev Kernel := Port → Bool → Bool → Nat
abbrev Record := Port × Bool
abbrev Vec := Bool → Nat
abbrev Mat := Bool → Vec

def sign (r : Bool) : Int := if r then -1 else 1

/-- a=A/5, b=3/5, c=C/5. Only used for the nonnegative tables below. -/
def table (A C : Int) (j : Port) (r s : Bool) : Nat :=
  (5 + A * sign r * (xy j).1 + 3 * sign s * (xy j).2 + C * sign r * sign s).toNat

def step (k : Kernel) (p : Record) (h : Bool) : Vec := k (branch p.1 h) p.2

def dot (v w : Vec) := v false * w false + v true * w true

/-- Weight of a specified transcript, summed over all hidden signs.
Divide by 20 to the power of its length. -/
def path (k : Kernel) : List Record → Vec
  | [] => fun _ => 1
  | p :: ps => fun h => dot (step k p h) (path k ps)

/-- Weak Y followed by projective X. Squared modulus with denominator 80. -/
def amplitudeSq (j : Port) (r s : Bool) : Nat :=
  let (x, y) := xy j
  let re := 3 + sign s * y + 3 * sign r * x
  let im := -sign s * x + 3 * sign r * y + sign r * sign s
  (re * re + im * im).toNat

theorem amplitude (j : Port) (r s : Bool) :
    amplitudeSq j r s = 4 * table 4 0 j r s := by
  cases j <;> cases r <;> cases s <;> rfl

def spinHead (j : Port) (r s : Bool) := amplitudeSq j r s / 4

theorem samePath (ps : List Record) (h : Bool) :
    path spinHead ps h = path (table 4 0) ps h := by
  have localEq (j r s) : spinHead j r s = table 4 0 j r s := by
    cases j <;> cases r <;> cases s <;> rfl
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    change dot (step spinHead p h) (path spinHead ps) =
      dot (step (table 4 0) p h) (path (table 4 0) ps)
    unfold dot step
    rw [localEq, localEq, ih, ih]

def first (c : Int) (j : Port) (r : Bool) := path (table 4 c) [(j, r)] false

def second (c : Int) (j v w : Port) (t : Bool) :=
  path (table 4 c) [(j, false), (v, t)] false +
  path (table 4 c) [(j, true), (w, t)] false

theorem fixedMarginals (j v : Port) (t : Bool) :
    first 0 j t = first 1 j t ∧ second 0 j v v t = second 1 j v v t := by
  cases j <;> cases v <;> cases t <;> decide

theorem followOrReverse (j : Port) :
    second 0 j east west false = 200 ∧ second 1 j east west false = 232 ∧
    second 0 j west east false = 200 ∧ second 1 j west east false = 168 := by
  cases j <;> decide

/-- A linear combination of accessible (+,-) frequencies with east on return.
Every single-qubit input rule must obey the opposite weak inequality. -/
def witness (j : Port) := path (table 4 1) [(j, false), (east, true)] false

theorem gap : 3 * witness west + 3 * witness north + 44 = witness east := by
  rfl

/- A second pair of tables. Encode the old sign by flipping it 1/4 of the
time, then use the new head on every visit. No inverse stochastic flip is
required. All finite transcripts agree. -/

def code (h u : Bool) : Nat := if h = u then 3 else 1

def compose (m n : Mat) (h s : Bool) := dot (m h) (fun u => n u s)

theorem encodeStep (p : Record) (h s : Bool) :
    compose code (step (table 2 1) p) h s = compose (step (table 1 2) p) code h s := by
  obtain ⟨j, r⟩ := p
  cases j <;> cases r <;> cases h <;> cases s <;> rfl

-- Derive the arithmetic identities directly so the path lemma needs no axioms.
private theorem distribute (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem assoc (m n : Mat) (w : Vec) (h : Bool) :
    dot (m h) (fun s => dot (n s) w) = dot (compose m n h) w := by
  unfold compose dot
  rw [Nat.mul_add, Nat.mul_add, distribute, distribute,
      mulAssoc, mulAssoc, mulAssoc, mulAssoc]
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (m h false * (n false true * w true))]

theorem encodedPath (ps : List Record) (h : Bool) :
    dot (code h) (path (table 2 1) ps) = 4 * path (table 1 2) ps h := by
  induction ps generalizing h with
  | nil => cases h <;> rfl
  | cons p ps ih =>
    rw [path, assoc]
    have swap (w : Vec) :
        dot (compose code (step (table 2 1) p) h) w =
          dot (compose (step (table 1 2) p) code h) w := by
      unfold dot
      rw [encodeStep, encodeStep]
    rw [swap, ← assoc, path]
    let v := step (table 1 2) p h
    change v false * dot (code false) (path (table 2 1) ps) +
      v true * dot (code true) (path (table 2 1) ps) = 4 * dot v (path (table 1 2) ps)
    rw [ih, ih, dot, Nat.mul_add 4, ← mulAssoc, ← mulAssoc, ← mulAssoc, ← mulAssoc,
        Nat.mul_comm 4 (v false), Nat.mul_comm 4 (v true)]

#print axioms amplitude
#print axioms samePath
#print axioms fixedMarginals
#print axioms followOrReverse
#print axioms gap
#print axioms encodeStep
#print axioms encodedPath

end Feedback
