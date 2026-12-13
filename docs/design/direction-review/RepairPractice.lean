import RepairCalibration

/-!
# Reuse the returning field and act from the saved readings
The field, the controller's archive and the codebook are different objects.
Only the field is required to recover. The controller is given row names.
-/

namespace RepairPractice

open FibreRepair RepairCalibration
open Dao.Core.LocalRegeneration (orbit runOne runOrbit)

variable {K : Type}

def Ready (f : Field K) := Agree f (fun _ => orbit .six false)

def begin (s : Shift K) := run s (fun _ => Dao.Core.LocalRegeneration.initial .six) 1

theorem opened (s : Shift K) : Ready (begin s) :=
  fun k i => (uniform s _ 1 k i).trans (runOne .six i)

/-- Only deletions. No operation puts back the starting field. -/
def cut (f : Field K) (d : Lamps K) : Field K := fun k i =>
  if i == 2 then f k i && d.a k else
  if i == -2 then f k i && d.left k else
  if i == 3 then f k i && d.right k else f k i

theorem cutReady {f : Field K} (h : Ready f) (d : Lamps K) :
    Agree (cut f d) (start d) := by
  intro k i
  unfold cut start
  rw [h]
  match i with
  | .ofNat 0 | .ofNat 1 | .ofNat 2 | .ofNat 3 | .ofNat (_+4)
  | .negSucc 0 | .negSucc 1 | .negSucc (_+2) => rfl

def code (bits : List (K → Bool)) (k : K) := bits.map (fun b => b k)

abbrev Record (K : Type) := K → List Bool

/-- Use the intermediate field for the measurement and the next field
for the next trial. Keep the results in chronological order. -/
def collect (s : Shift K) : List (K → Bool) → Field K → Field K × Record K
  | [], f => (f, fun _ => [])
  | b :: tail, f =>
    let mid := step s (cut f (probe b))
    let later := collect s tail (step s mid)
    (later.1, fun k => mid k 0 :: later.2 k)

theorem reuse (s : Shift K) (bits : List (K → Bool)) {f : Field K} (h : Ready f) :
    Ready (collect s bits f).1 ∧
    ∀ k, (collect s bits f).2 k = code bits (s.down k) := by
  induction bits generalizing f with
  | nil => exact ⟨h, fun _ => rfl⟩
  | cons b tail ih =>
    have mid := next s (cutReady h (probe b))
    have again : Ready (step s (step s (cut f (probe b)))) := by
      intro k i
      exact ((next s mid) k i).trans
        (((laterReturn (probeSafe b s) 0) k i).trans (runOrbit .six 2 i))
    obtain ⟨ok, readings⟩ := ih again
    refine ⟨ok, fun k => ?_⟩
    exact (congrArg (fun z => z :: _) ((mid k 0).trans (signal b s k))).trans
      (congrArg (List.cons _) (readings k))

def locate (labels : Record K) (target : List Bool) : List K → Option K
  | [] => none
  | k :: rest => if labels k = target then some k else locate labels target rest

private theorem found (labels : Record K) (target : List Bool) (x : K)
    (only : ∀ k, labels k = target ↔ k = x) (rows : List K) (mem : x ∈ rows) :
    locate labels target rows = some x := by
  induction rows with
  | nil => cases mem
  | cons k rest ih =>
    rw [locate]
    split
    · rename_i yes
      exact congrArg some ((only k).mp yes)
    · rename_i no
      cases mem with
      | head => exact False.elim (no ((only _).mpr rfl))
      | tail _ h => exact ih h

/-- No shift argument. Find the supplier by searching the archive.
For tick 2 also trace two steps back through the codebook. -/
def plan (rows : List K) (book log : Record K) (d : Lamps K) (n : Nat) (k : K) :
    Option Bool := do
  let supplier ← locate log (book k) rows
  let r := d.right supplier
  match n with
  | 0 =>
    let a ← locate book (log k) rows
    let b ← locate book (log a) rows
    return Dao.Core.RepairEvidence.decideWrite (d.a k) (d.left b && r)
  | _+1 => return Dao.Core.RepairEvidence.decideWrite (d.a k) r

/-- Apply the actual writes to the field left by all the trials. -/
def patch (f : Field K) (v : K → Bool) : Field K := fun k i =>
  if i == 2 then v k || f k i else f k i

def completes (s : Shift K) (f : Field K) (d : Lamps K) (n : Nat) (v : K → Bool) :=
  Agree (run s (patch (cut f d) v) (n+1)) (fun _ => Dao.Core.LocalRegeneration.run .six (n+2))

theorem executes (s : Shift K) {f : Field K} (h : Ready f) (d : Lamps K)
    (n : Nat) (v : K → Bool) :
    completes s f d n v ↔ ∀ k, need s d n k = true → v k = true := by
  have agree (m : Nat) : Agree (run s (patch (cut f d) v) m) (run s (start (write d v)) m) := by
    induction m with
    | zero =>
      intro k i
      change patch (cut f d) v k i = start (write d v) k i
      unfold patch
      rw [cutReady h]
      unfold start
      split <;> rfl
    | succ m ih => exact next s ih
  refine Iff.trans ?_ (repairIff s d v n)
  exact ⟨fun yes k i => (agree _ k i).symm.trans (yes k i),
    fun yes k i => (agree _ k i).trans (yes k i)⟩

/-- Learn from an uninterrupted run. The returned plan works on its
own actual field, and every successful set contains it. -/
theorem deploy (s : Shift K) (bits : List (K → Bool)) (rows : List K)
    (all : ∀ k, k ∈ rows) (sep : ∀ x y, code bits x = code bits y → x = y)
    (d : Lamps K) (n : Nat) :
    let pair := collect s bits (begin s)
    ∃ w : K → Bool, (∀ k, plan rows (code bits) pair.2 d n k = some (w k)) ∧
      ∀ v, completes s pair.1 d n v ↔ ∀ k, w k = true → v k = true := by
  have trial := reuse s bits (opened s)
  let log := (collect s bits (begin s)).2
  have down (k : K) : locate (code bits) (log k) rows = some (s.down k) := by
    apply found _ _ _ _ _ (all _)
    intro j
    have hit : log k = code bits (s.down k) := trial.2 k
    rw [hit]
    exact ⟨sep _ _, congrArg (code bits)⟩
  have up (k : K) : locate log (code bits k) rows = some (s.up k) := by
    apply found _ _ _ _ _ (all _)
    intro j
    have hit : log j = code bits (s.down j) := trial.2 j
    rw [hit]
    constructor
    · intro e
      exact (s.up_down j).symm.trans (congrArg s.up (sep _ _ e))
    · intro e
      rw [e, s.down_up]
  refine ⟨need s d n, ?_, executes s trial.1 d n⟩
  intro k
  change plan rows (code bits) log d n k = _
  unfold plan
  rw [up]
  cases n
  · change (locate (code bits) (log k) rows).bind _ = _
    rw [down]
    change (locate (code bits) (log (s.down k)) rows).bind _ = _
    rw [down]
    rfl
  · rfl

/-! Executable regression. The same reader at 0 sees its centre gone
and its own supports intact in all three jobs. -/
section Replay
private abbrev Row := Fin 4

private def ring : Shift Row where
  up k := ⟨(k.val+1)%4, Nat.mod_lt _ (by decide)⟩
  down k := ⟨(k.val+3)%4, Nat.mod_lt _ (by decide)⟩
  up_down := by decide
  down_up := by decide

private def replay (s : Shift Row) (missing : Row) : List (Option Bool) :=
  let bits : List (Row → Bool) := [fun k => decide (2 ≤ k.val), fun k => k.val % 2 == 1]
  let log := (collect s bits (begin s)).2
  let decideAt := plan [0,1,2,3] (code bits) log (linked (challenge 0 missing))
  [decideAt 0 0, decideAt 1 0]

#guard replay (straight Row) 1 == [some false, some false]
#guard replay ring 2 == [some true, some false]
#guard replay ring 1 == [some true, some true]

end Replay

#print axioms opened
#print axioms cutReady
#print axioms reuse
#print axioms executes
#print axioms deploy

end RepairPractice
