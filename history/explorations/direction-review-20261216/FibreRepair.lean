import Dao.Core.RepairEvidence

/-!
# Repair when an observed site has many members

A short step preserves the row. A long step transports the row along an
arbitrary bijection. All row-constant fields evolve as on the original
line. Damage at time one may vary independently at every member of the
three sites of RepairEvidence. Writes are allowed only at members of 2.
-/

namespace FibreRepair

open Dao.Core.LocalRegeneration (State fire orbit Same)
open Dao.Core.RepairEvidence

structure Shift (K : Type) where
  up : K → K
  down : K → K
  up_down : ∀ k, up (down k) = k
  down_up : ∀ k, down (up k) = k

abbrev Field (K : Type) := K → State

variable {K : Type} (s : Shift K)

def step (s : Shift K) (f : Field K) : Field K := fun k i =>
  fire (f (s.down k) (i-2)) (f k (i-1)) (f k (i+1)) (f (s.up k) (i+2))

def run (s : Shift K) (f : Field K) : Nat → Field K
  | 0 => f
  | n+1 => step s (run s f n)

def Agree (f g : Field K) := ∀ k, Same (f k) (g k)

theorem next {f g : Field K} (h : Agree f g) : Agree (step s f) (step s g) := by
  intro k i
  unfold step
  rw [h, h, h, h]

theorem uniform (u : State) (n : Nat) :
    Agree (run s (fun _ => u) n) (fun _ => Dao.Core.LocalRegeneration.evolve u n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact next s ih

/-- Values still present at 2, −2 and 3. They need not agree across rows. -/
structure Lamps (K : Type) where
  a : K → Bool
  left : K → Bool
  right : K → Bool

def start (d : Lamps K) : Field K := fun k i =>
  if i == 2 then d.a k else if i == -2 then d.left k else
  if i == 3 then d.right k else orbit .six false i

def write (d : Lamps K) (w : K → Bool) : Lamps K :=
  { d with a := fun k => w k || d.a k }

def linked (d : K → Damage) : Lamps K :=
  ⟨fun k => first (d k), fun k => second (d k), fun k => second (d k)⟩

def leftAt (d : Lamps K) (k : K) := d.left (s.down (s.down k))
def rightAt (d : Lamps K) (k : K) := d.right (s.up k)

def west (d : Lamps K) (k : K) := d.a k || leftAt s d k
def east (d : Lamps K) (k : K) := d.a k || rightAt s d k

/-- The three possibly missing outputs assigned to writer k are
(0, down k), (1,k), (4,up k), in (index,row) coordinates. -/
def evenRow (l r : K → Bool) : Field K := fun k i =>
  if i == 0 then l (s.up k) else if i == 1 then r k else
  if i == 4 then r (s.down k) else orbit .six true i

def oddRow (l r : K → Bool) : Field K := fun k i =>
  if i == -1 then l (s.up k) else if i == 2 then r k else
  if i == 3 then r (s.down k) else orbit .six false i

def join (l r : K → Bool) (k : K) := l k || r k

/-- Split a coordinate, keeping both infinite tails. -/
local macro "sitesOf " i:ident : tactic => `(tactic|
  (match ($i:ident) with
    | Int.ofNat 0 => ?_
    | Int.ofNat 1 => ?_
    | Int.ofNat 2 => ?_
    | Int.ofNat 3 => ?_
    | Int.ofNat 4 => ?_
    | Int.ofNat 5 => ?_
    | Int.ofNat 6 => ?_
    | Int.ofNat 7 => ?_
    | Int.ofNat 8 => ?_
    | Int.ofNat 9 => ?_
    | Int.ofNat 10 => ?_
    | Int.ofNat 11 => ?_
    | Int.ofNat (_+12) => ?_
    | Int.negSucc 0 => ?_
    | Int.negSucc 1 => ?_
    | Int.negSucc 2 => ?_
    | Int.negSucc 3 => ?_
    | Int.negSucc 4 => ?_
    | Int.negSucc 5 => ?_
    | Int.negSucc 6 => ?_
    | Int.negSucc 7 => ?_
    | Int.negSucc 8 => ?_
    | Int.negSucc 9 => ?_
    | Int.negSucc 10 => ?_
    | Int.negSucc 11 => ?_
    | Int.negSucc (_+12) => ?_))

private theorem far (n : Nat) :
    Int.ofNat (n+12) - 2 = Int.ofNat (n+10) ∧
    Int.ofNat (n+12) - 1 = Int.ofNat (n+11) := by
  have sub (a b : Nat) : Int.subNatNat (n+a+b) b = .ofNat (n+a) :=
    (Dao.Core.Arithmetic.subNatNatOfGe (Nat.le_add_left b (n+a))).trans
      (congrArg Int.ofNat (Dao.Core.Arithmetic.addSubCancel _ _))
  exact ⟨sub 10 2, sub 11 1⟩

theorem firstStep (d : Lamps K) :
    Agree (step s (start d)) (evenRow s (west s d) (east s d)) := by
  intro k i
  sitesOf i
  all_goals try rfl
  case refine_13 =>
    rename_i n
    unfold step
    rw [(far n).1, (far n).2]
    rfl
  · change fire (d.left (s.down k)) true false (d.a (s.up k)) =
      (d.a (s.up k) || d.left (s.down (s.down (s.up k))))
    rw [s.down_up]
    cases d.left (s.down k) <;> cases d.a (s.up k) <;> rfl
  · change fire true false (d.a k) (d.right (s.up k)) = (d.a k || d.right (s.up k))
    cases d.a k <;> cases d.right (s.up k) <;> rfl
  · change fire false false (d.right k) false = false
    cases d.right k <;> rfl
  · change fire false (d.a k) false false = false
    cases d.a k <;> rfl
  · change fire (d.a (s.down k)) (d.right k) false true =
      (d.a (s.down k) || d.right (s.up (s.down k)))
    rw [s.up_down]
    cases d.a (s.down k) <;> cases d.right k <;> rfl
  · change fire false (d.left k) false false = false
    cases d.left k <;> rfl
  · change fire true false (d.left k) true = true
    cases d.left k <;> rfl
  · change fire true true false (d.left (s.up k)) = true
    cases d.left (s.up k) <;> rfl

theorem fromEven (l r : K → Bool) :
    Agree (step s (evenRow s l r)) (oddRow s (join l r) r) := by
  intro k i
  sitesOf i
  all_goals try rfl
  case refine_13 =>
    rename_i n
    unfold step
    rw [(far n).1, (far n).2]
    rfl

  · change fire false false (r k) false = false
    cases r k <;> rfl
  · change fire false (l (s.up k)) false false = false
    cases l (s.up k) <;> rfl
  · change fire (l (s.up (s.down k))) (r k) false (r (s.down (s.up k))) = r k
    rw [s.down_up, s.up_down]
    cases r k <;> cases l k <;> rfl
  · change fire (r (s.down k)) false (r (s.down k)) true = r (s.down k)
    cases r (s.down k) <;> rfl
  · change fire false (r (s.down k)) false false = false
    cases r (s.down k) <;> rfl
  · change fire true false (l (s.up k)) (r (s.up k)) = (l (s.up k) || r (s.up k))
    cases l (s.up k) <;> cases r (s.up k) <;> rfl
  · change fire true true false (l (s.up (s.up k))) = true
    cases l (s.up (s.up k)) <;> rfl

theorem fromOdd (l r : K → Bool) :
    Agree (step s (oddRow s l r)) (evenRow s (join l r) r) := by
  intro k i
  sitesOf i
  all_goals try rfl
  case refine_13 =>
    rename_i n
    unfold step
    rw [(far n).1, (far n).2]
    rfl

  · change fire true (l (s.up k)) false (r (s.up k)) = (l (s.up k) || r (s.up k))
    cases l (s.up k) <;> cases r (s.up k) <;> rfl
  · change fire (l (s.up (s.down k))) false (r k) (r (s.down (s.up k))) = r k
    rw [s.down_up, s.up_down]
    cases r k <;> cases l k <;> rfl
  · change fire false false (r (s.down k)) false = false
    cases r (s.down k) <;> rfl
  · change fire false (r k) false false = false
    cases r k <;> rfl
  · change fire (r (s.down k)) (r (s.down k)) false true = r (s.down k)
    cases r (s.down k) <;> rfl
  · change fire false false (l (s.up k)) false = false
    cases l (s.up k) <;> rfl
  · change fire true false true (l (s.up (s.up k))) = true
    cases l (s.up (s.up k)) <;> rfl

def shape (b : Bool) (l r : K → Bool) : Field K :=
  if b then evenRow s l r else oddRow s l r

private theorem shapeStep (b : Bool) (l r : K → Bool) :
    Agree (step s (shape s b l r)) (shape s (!b) (join l r) r) := by
  cases b
  · exact fromOdd s l r
  · exact fromEven s l r

/-- n is the slack beyond tick 2. No further writes are made. -/
def later (d : Lamps K) : Nat → K → Bool
  | 0 => west s d
  | n+1 => join (later d n) (east s d)

theorem trajectory (d : Lamps K) (n : Nat) :
    Agree (run s (start d) (n+1))
      (shape s (Dao.Core.LocalRegeneration.phase (n+1)) (later s d n) (east s d)) := by
  induction n with
  | zero => exact firstStep s d
  | succ n ih =>
    intro k i
    exact ((next s ih) k i).trans (shapeStep s _ _ _ k i)

private theorem filled (b : Bool) (l r : K → Bool) :
    Agree (shape s b l r) (fun _ => orbit .six b) ↔
      ∀ k, l k = true ∧ r k = true := by
  constructor
  · intro h k
    cases b
    · have a := h (s.down k) (Int.negSucc 0)
      change l (s.up (s.down k)) = true at a
      rw [s.up_down] at a
      exact ⟨a, h k 2⟩
    · have a : l (s.up (s.down k)) = true := h (s.down k) 0
      rw [s.up_down] at a
      exact ⟨a, h k 1⟩
  · intro h k i
    have hl (j : K) := (h j).1
    have hr (j : K) := (h j).2
    cases b
    · change oddRow s l r k i = _
      unfold oddRow
      rw [hl, hr, hr]
      sitesOf i <;> rfl
    · change evenRow s l r k i = _
      unfold evenRow
      rw [hl, hr, hr]
      sitesOf i <;> rfl

def Restored (d : Lamps K) (n : Nat) :=
  Agree (run s (start d) (n+1)) (fun _ => Dao.Core.LocalRegeneration.run .six (n+2))

def support (d : Lamps K) (k : K) : Nat → Bool
  | 0 => leftAt s d k && rightAt s d k
  | _+1 => rightAt s d k

/-- This is the original two-input decision with the second input derived
from the physical support paths and deadline. -/
def need (d : Lamps K) (n : Nat) (k : K) :=
  decideWrite (d.a k) (support s d k n)

private theorem atWriter (d : Lamps K) (n : Nat) (k : K) :
    (later s d n k = true ∧ east s d k = true) ↔ need s d n k = false := by
  cases n with
  | zero =>
    change ((d.a k || leftAt s d k) = true ∧ (d.a k || rightAt s d k) = true) ↔
      decideWrite (d.a k) (leftAt s d k && rightAt s d k) = false
    cases d.a k <;> cases leftAt s d k <;> cases rightAt s d k <;> decide
  | succ n =>
    change ((later s d n k || east s d k) = true ∧ east s d k = true) ↔
      (!(east s d k)) = false
    cases later s d n k <;> cases east s d k <;> decide

theorem restoredIff (d : Lamps K) (n : Nat) :
    Restored s d n ↔ ∀ k, need s d n k = false := by
  have traj := trajectory s d n
  have target := Dao.Core.LocalRegeneration.runOrbit .six (n+1)
  constructor
  · intro h k
    exact (atWriter s d n k).mp ((filled s _ _ _).mp
      (fun j i => ((traj j i).symm.trans (h j i)).trans (target i)) k)
  · intro h k i
    have ok := (filled s (Dao.Core.LocalRegeneration.phase (n+1)) _ _).mpr
      (fun j => (atWriter s d n j).mpr (h j))
    exact (traj k i).trans ((ok k i).trans (target i).symm)

/-- Every successful write set contains the same least one, even for an
infinite family of simultaneous cuts. Extra writes at 2 cannot hurt. -/
theorem repairIff (d : Lamps K) (w : K → Bool) (n : Nat) :
    Restored s (write d w) n ↔ ∀ k, need s d n k = true → w k = true := by
  have bit : ∀ a b c : Bool, decideWrite (c || a) b = false ↔
      (decideWrite a b = true → c = true) := by decide
  have localCheck (k : K) : need s (write d w) n k = false ↔
      (need s d n k = true → w k = true) := by
    cases n <;> exact bit _ _ _
  exact (restoredIff s _ n).trans
    ⟨fun h k => (localCheck k).mp (h k), fun h k => (localCheck k).mpr (h k)⟩

def Least (d : Lamps K) (w : K → Bool) (n : Nat) :=
  Restored s (write d w) n ∧ ∀ v, Restored s (write d v) n → ∀ k, w k = true → v k = true

theorem leastIff (d : Lamps K) (w : K → Bool) (n : Nat) :
    Least s d w n ↔ ∀ k, w k = need s d n k := by
  constructor
  · rintro ⟨ok, small⟩ k
    have h := (repairIff s d w n).mp ok k
    have g := small _ ((repairIff s d (need s d n) n).mpr fun _ e => e) k
    cases a : w k
    · cases b : need s d n k
      · rfl
      · exact a.symm.trans (h b)
    · exact (g a).symm
  · intro h
    exact ⟨(repairIff s d w n).mpr fun k e => (h k).trans e,
      fun v ok k e => (repairIff s d v n).mp ok k ((h k).symm.trans e)⟩

/-- Every row is precisely one of the original four jobs before the rows
interact. The distinction enters solely through the neighbouring rows. -/
theorem linkedRow (d : K → Damage) (k : K) :
    Same (start (linked d) k) (current (d k)) := by
  intro i
  change _ = (Dao.Core.LocalRegeneration.run .six 1 i && !(cuts (d k)).contains i)
  rw [Dao.Core.LocalRegeneration.runOne]
  dsimp only [start, linked]
  generalize d k = x
  cases x with
  | mk a b =>
    cases a <;> cases b <;> sitesOf i <;> rfl

theorem sameJob (d : Damage) (n : Nat) (k : K) :
    need s (linked (fun _ => d)) n k = decideWrite (first d) (second d) := by
  cases n
  · change decideWrite (first d) (second d && second d) = decideWrite (first d) (second d)
    cases second d <;> rfl
  · rfl

#print axioms uniform
#print axioms linkedRow
#print axioms sameJob
#print axioms trajectory
#print axioms restoredIff
#print axioms repairIff
#print axioms leastIff

end FibreRepair
