/-!
An integer specialization of continual learning in TWO-READINGS §§1–2,6.
The two weights count the rank-one summands. The first two fields coincide.
The order in an operating round is always a then c, with no charge, delay or
cross-transfer. No clock or parent name is passed to either outlet.
-/

namespace ReadingHorizon

inductive Sample where
  | a | c
  deriving DecidableEq

inductive Port where
  | plus | minus | shut
  deriving DecidableEq

structure Reader where
  u : Nat
  v : Nat
  cash : Nat
  deriving DecidableEq

/-- Compare the two contributions to the third field, before writing. -/
def sign (positive negative : Nat) : Port :=
  if negative < positive then .plus else if positive < negative then .minus else .shut

def read (u v : Nat) : Sample → Port
  | .a => sign (3*u) v
  | .c => sign u (3*v)

/-- In the parental phase only, each success converts one unit of support. -/
def expose (r : Reader) (z : Sample) : Reader :=
  match z with
  | .a => ⟨r.u+1, r.v, r.cash + if 0 < 3*r.u+r.v ∧ read r.u r.v z = .plus then 1 else 0⟩
  | .c => ⟨r.u, r.v+1, r.cash + if 0 < r.u+3*r.v ∧ read r.u r.v z = .minus then 1 else 0⟩

def train (zs : List Sample) : Reader := zs.foldl expose ⟨0,0,0⟩

/-- Restrict to one active parent and a single faithfully reconstructed successor.
The two actual lists below attain capacity one. -/
def birth (zs : List Sample) : Option Reader :=
  let r := train zs
  if zs.length ≤ 162 ∧ min (130 / 13) (r.cash / 20) = 1 then
    some {r with cash := r.cash - 20}
  else none

abbrev Scene := Option Reader × Option Reader
abbrev Ports := Port × Port
abbrev Income := Nat × Nat

def alternating : List Sample := (List.replicate 19 [.a, .c]).flatten
def repeated : List Sample := [.a, .c] ++ List.replicate 36 .a
def shifted : List Sample := (List.replicate 18 [.a, .c]).flatten ++ [.c, .c]

def initial : Scene := (birth alternating, birth repeated)
def alternative : Scene := (birth shifted, birth repeated)

def pair (u v x y b c : Nat) : Scene := (some ⟨u,v,b⟩, some ⟨x,y,c⟩)

theorem learned :
    train alternating = ⟨19,19,36⟩ ∧ train repeated = ⟨37,1,36⟩ ∧
    train shifted = ⟨18,20,36⟩ := by decide +kernel

theorem newborns :
    initial = pair 19 19 37 1 16 16 ∧ alternative = pair 18 20 37 1 16 16 := by
  decide +kernel

/-- The second decision uses the weights *after* the first update. -/
def ports : Option Reader → Ports
  | none => (.shut, .shut)
  | some r => (read r.u r.v .a, read (r.u+1) r.v .c)

def share (pos neg : Nat) (own other : Port) : Nat :=
  let supply := match own with
    | .plus => pos
    | .minus => neg
    | .shut => 0
  if own = other then supply / 2 else supply

def earn (p q : Ports) : Nat :=
  share 20 0 p.1 q.1 + share 10 10 p.2 q.2

def income (s : Scene) : Income :=
  let p := ports s.1
  let q := ports s.2
  (earn p q, earn q p)

def calls (p : Port) : Nat := if p = .plus then 1 else 0

/-- Two regular samples, then k extra a's per actual positive connection.
One fresh set of 13 precursors is supplied. Only a paid copy can take the slot. -/
def renew (k : Nat) (p : Ports) (pay : Nat) : Option Reader → Option Reader
  | none => none
  | some r =>
    if 20 ≤ r.cash + pay then
      some ⟨r.u + 1 + k * (calls p.1 + calls p.2), r.v + 1, r.cash + pay - 20⟩
    else none

def step (k : Nat) (s : Scene) : Scene :=
  (renew k (ports s.1) (income s).1 s.1, renew k (ports s.2) (income s).2 s.2)

def run (k : Nat) (s : Scene) : Nat → Scene
  | 0 => s
  | t+1 => step k (run k s t)

/-- The only histories being compared. -/
def history (m : Nat) : Scene := run 1 initial m

/-- The earnings of round t count even if renewal fails at its end. -/
def receipt (k m t : Nat) : Income := income (run k (history m) t)

theorem run_add (k : Nat) (s : Scene) (m t : Nat) :
    run k s (m+t) = run k (run k s m) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step k) ih

theorem split_ports {u v b : Nat} (a : v < 3*u) (c : u+1 < 3*v) :
    ports (some ⟨u,v,b⟩) = (.plus,.minus) := by
  simp [ports, read, sign, a, c, Nat.not_lt.mpr (Nat.le_of_lt c)]

theorem joined_ports {u v b : Nat} (a : v < 3*u) (c : 3*v < u+1) :
    ports (some ⟨u,v,b⟩) = (.plus,.plus) := by
  simp [ports, read, sign, a, c]

theorem zero_ports {u v b : Nat} (a : v < 3*u) (c : u+1 = 3*v) :
    ports (some ⟨u,v,b⟩) = (.plus,.shut) := by
  simp [ports, read, sign, a, c]

/-- A single step, with the two distinct responses justified by the fields. -/
theorem separate (k : Nat) {u v x y : Nat}
    (ha : v < 3*u) (hc : u+1 < 3*v) (ha' : y < 3*x) (hc' : 3*y < x+1) :
    income (pair u v x y 16 16) = (20,20) ∧
    step k (pair u v x y 16 16) =
      pair (u+1+k) (v+1) (x+1+k*2) (y+1) 16 16 := by
  simp only [step, income, pair, split_ports ha hc, joined_ports ha' hc']
  refine ⟨rfl, ?_⟩
  simp [renew, calls, earn, share]

theorem reached (m : Nat) :
    history m = pair (19+2*m) (19+m) (37+3*m) (1+m) 16 16 := by
  unfold history
  induction m with
  | zero => exact newborns.1
  | succ m ih =>
    rw [run, ih, (separate 1 (by omega) (by omega) (by omega) (by omega)).2]
    congr 1 <;> omega

theorem unchanged (m t : Nat) : receipt 1 m t = (20,20) := by
  change income (run 1 (run 1 initial m) t) = _
  rw [← run_add]
  change income (history (m+t)) = _
  rw [reached]
  exact (separate 1 (by omega) (by omega) (by omega) (by omega)).1

end ReadingHorizon
