import FibreRepair

/-!
# Learn a coupling from trials that leave the orbit intact

Each trial starts on the gap-six orbit at tick 1, with the same unknown
transport of rows. A trial may delete any subset of lamps at −2, 2, 3.
It gets no rescue writes. It must eventually restore the *whole* field.
An archive can include every site at every time, with row names.
-/

namespace RepairCalibration

open FibreRepair
open Dao.Core.RepairEvidence

variable {K I : Type}

def Returns (s : Shift K) (d : Lamps K) := ∃ n, Restored s d n
def Safe (d : Lamps K) := ∀ s : Shift K, Returns s d

/-- Eventual return, when possible at all, already happens by tick 3. -/
theorem returnsIff (s : Shift K) (d : Lamps K) :
    Returns s d ↔ ∀ k, east s d k = true := by
  constructor
  · rintro ⟨n,h⟩ k
    have e := (restoredIff s d n).mp h k
    change (d.a k || rightAt s d k) = true
    cases n with
    | zero =>
      change decideWrite (d.a k) (leftAt s d k && rightAt s d k) = false at e
      cases a : d.a k <;> cases b : rightAt s d k <;> try rfl
      · rw [a,b] at e
        cases c : leftAt s d k <;> rw [c] at e <;> cases e
    | succ n =>
      change decideWrite (d.a k) (rightAt s d k) = false at e
      cases a : d.a k <;> cases b : rightAt s d k <;> try rfl
      · rw [a,b] at e
        cases e
  · intro h
    refine ⟨1, (restoredIff s d 1).mpr ?_⟩
    intro k
    change (!east s d k) = false
    rw [h]
    rfl

theorem laterReturn {s : Shift K} {d : Lamps K} (h : Returns s d) (n : Nat) :
    Restored s d (n+1) := by
  apply (restoredIff s d (n+1)).mpr
  intro k
  change (!east s d k) = false
  rw [(returnsIff s d).mp h]
  rfl

def straight (K : Type) : Shift K := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

section Swap
variable [DecidableEq K]

def exchange (x y k : K) := if k = x then y else if k = y then x else k

theorem send (x y : K) : exchange x y x = y := if_pos rfl

private theorem twice (x y k : K) : exchange x y (exchange x y k) = k := by
  by_cases h : k = x
  · subst k
    rw [send]
    unfold exchange
    split
    · assumption
    · exact if_pos rfl
  by_cases j : k = y
  · subst k
    rw [show exchange x y y = x from (if_neg h).trans (if_pos rfl), send]
  · have fix : exchange x y k = k := (if_neg h).trans (if_neg j)
    rw [fix, fix]

def switched (x y : K) : Shift K := ⟨exchange x y, exchange x y, twice x y, twice x y⟩

/-- The unknown connection can route any row to any other. -/
theorem safeIff (d : Lamps K) :
    Safe d ↔ ∀ k j, (d.a k || d.right j) = true := by
  constructor
  · intro h k j
    have a := (returnsIff _ _).mp (h (switched k j)) k
    change (d.a k || d.right (exchange k j k)) = true at a
    rwa [send] at a
  · intro h s
    exact (returnsIff s d).mpr fun k => h k (s.up k)

end Swap

/-- The one transient bit not forced by eventual recovery. -/
def read (s : Shift K) (d : Lamps K) (k : K) := run s (start d) 1 k 0

theorem readIff (s : Shift K) (d : Lamps K) (k : K) :
    read s d k = (d.a (s.up k) || d.left (s.down k)) := by
  have e : read s d k = (d.a (s.up k) || d.left (s.down (s.down (s.up k)))) :=
    firstStep s d k 0
  rwa [s.down_up] at e

def SameLog (s t : Shift K) (d : Lamps K) :=
  ∀ n, Agree (run s (start d) n) (run t (start d) n)

/-- On returning trials, storing all time and space gives exactly the
same distinctions as storing column 0 at tick 2. -/
theorem archiveIff {s t : Shift K} {d : Lamps K} (hs : Returns s d) (ht : Returns t d) :
    SameLog s t d ↔ ∀ k, read s d k = read t d k := by
  refine ⟨fun h k => h 1 k 0, ?_⟩
  intro h n k i
  match n with
  | 0 => rfl
  | n+2 => exact (laterReturn hs n k i).trans (laterReturn ht n k i).symm
  | 1 =>
    have v : west s d (s.up k) = west t d (t.up k) :=
      ((firstStep s d k 0).symm.trans (h k)).trans (firstStep t d k 0)
    refine (firstStep s d k i).trans (Eq.trans ?_ (firstStep t d k i).symm)
    unfold evenRow
    rw [v, (returnsIff s d).mp hs, (returnsIff s d).mp hs,
      (returnsIff t d).mp ht, (returnsIff t d).mp ht]

/-- Even row-dependent original Damage settings give no evidence at all
if each trial has to return without help for every possible wiring. -/
theorem pairedBlind [DecidableEq K] (d : K → Damage) (ok : Safe (linked d)) (s t : Shift K) :
    SameLog s t (linked d) := by
  apply (archiveIff (ok s) (ok t)).mpr
  intro k
  rw [readIff, readIff]
  exact (((safeIff _).mp ok (s.up k) (s.down k))).trans
    (((safeIff _).mp ok (t.up k) (t.down k))).symm

/-- The trial operator need not know the row transport. -/
def probe (bits : K → Bool) : Lamps K := ⟨fun _ => false, bits, fun _ => true⟩

theorem probeSafe (bits : K → Bool) : Safe (probe bits) :=
  fun s => (returnsIff s _).mpr fun _ => rfl

theorem signal (bits : K → Bool) (s : Shift K) (k : K) :
    read s (probe bits) k = bits (s.down k) := readIff s _ k

def Separates (bits : I → K → Bool) :=
  ∀ x y, (∀ i, bits i x = bits i y) → x = y

/-- The archive has to determine the outcome of *every* later job,
including arbitrary write sets since write d w is itself a Lamps value. -/
def Adequate (trials : I → Lamps K) :=
  ∀ s t : Shift K, (∀ i, SameLog s t (trials i)) →
    ∀ (d : Lamps K) (n : Nat), Restored s d n ↔ Restored t d n

theorem probeEnough (bits : I → K → Bool) (sep : Separates bits) :
    Adequate (fun i => probe (bits i)) := by
  intro s t h d n
  have dn (k : K) : s.down k = t.down k := by
    apply sep
    intro i
    exact ((signal _ s k).symm.trans (h i 1 k 0)).trans (signal _ t k)
  have up (k : K) : s.up k = t.up k := by
    have e := s.down_up k
    rw [dn] at e
    exact (t.up_down (s.up k)).symm.trans (congrArg t.up e)
  have same (k : K) : need s d n k = need t d n k := by
    cases n
    · change decideWrite (d.a k) (d.left (s.down (s.down k)) && d.right (s.up k)) =
        decideWrite (d.a k) (d.left (t.down (t.down k)) && d.right (t.up k))
      rw [dn, dn, up]
    · change decideWrite (d.a k) (d.right (s.up k)) = decideWrite (d.a k) (d.right (t.up k))
      rw [up]
  refine (restoredIff s d n).trans (Iff.trans ?_ (restoredIff t d n).symm)
  exact ⟨fun yes k => (same k).symm.trans (yes k), fun yes k => (same k).trans (yes k)⟩

section LowerBound
variable [DecidableEq K]

/-- Two ordinary jobs, one centre-only cut and one supports-only cut.
Other rows are intact. No row is individually a joint failure. -/
def challenge (x y k : K) : Damage :=
  if k = x then ⟨true, false⟩ else if k = y then ⟨false, true⟩ else ⟨false, false⟩

theorem opposite {x y : K} (xy : x ≠ y) (n : Nat) :
    Restored (straight K) (linked (challenge x y)) n ∧
    ¬ Restored (switched x y) (linked (challenge x y)) n := by
  constructor
  · apply (restoredIff _ _ _).mpr
    intro k
    cases n <;>
      dsimp only [need, support, leftAt, rightAt, linked, straight, id, challenge] <;>
      split <;> first | rfl | (split <;> rfl)
  · intro h
    have bad := (restoredIff _ _ n).mp h x
    have eq : (switched x y).up x = y := send x y
    have ax : first (challenge x y x) = false := by unfold challenge; rw [if_pos rfl]; rfl
    have ry : second (challenge x y y) = false := by
      unfold challenge
      rw [if_neg (Ne.symm xy), if_pos rfl]
      rfl
    cases n with
    | zero =>
      change decideWrite (first (challenge x y x)) (_ && second (challenge x y
        ((switched x y).up x))) = false at bad
      rw [eq, ry, ax, Bool.and_false] at bad
      cases bad
    | succ n =>
      change decideWrite (first (challenge x y x))
        (second (challenge x y ((switched x y).up x))) = false at bad
      rw [eq, ry, ax] at bad
      cases bad

/-- The bit which would have been recorded with straight wiring. -/
def mark (d : Lamps K) (k : K) := d.a k || d.left k

theorem hiddenSwap {x y : K} {d : Lamps K} (same : mark d x = mark d y)
    (left : Returns (straight K) d) (right : Returns (switched x y) d) :
    SameLog (straight K) (switched x y) d := by
  apply (archiveIff left right).mpr
  intro k
  rw [readIff, readIff]
  change mark d k = mark d (exchange x y k)
  unfold exchange
  split
  · rename_i h
    subst k
    exact same
  · split
    · rename_i h
      subst k
      exact same.symm
    · rfl

/-- A lower bound for *arbitrary* universally returning trials. The
separating challenge still belongs to the old paired-support family. -/
theorem necessary (trials : I → Lamps K) (safe : ∀ i, Safe (trials i))
    (enough : Adequate trials) : Separates (fun i => mark (trials i)) := by
  intro x y e
  by_cases eq : x = y
  · exact eq
  · have indist := fun i => hiddenSwap (e i) (safe i _) (safe i _)
    have conflict := opposite eq 0
    exact False.elim (conflict.2 ((enough _ _ indist _ 0).mp conflict.1))

theorem capacity :
    (∃ trials : I → Lamps K, (∀ i, Safe (trials i)) ∧ Adequate trials) ↔
    ∃ bits : I → K → Bool, Separates bits := by
  constructor
  · rintro ⟨trials, safe, enough⟩
    exact ⟨_, necessary trials safe enough⟩
  · rintro ⟨bits, sep⟩
    exact ⟨fun i => probe (bits i), fun _ => probeSafe _, probeEnough bits sep⟩

end LowerBound

#print axioms probeSafe
#print axioms signal
#print axioms probeEnough
#print axioms opposite
#print axioms hiddenSwap
#print axioms necessary
#print axioms capacity

/-- A deterministic protocol may use *every* previous reading, even
beyond tick 3. The argument s describes a run, not a parameter visible
to the experimenter. Nonanticipation is the first premise below. -/
def History (p : Shift K → Nat → Lamps K) (s t : Shift K) (m : Nat) :=
  ∀ j, j < m → p s j = p t j ∧ SameLog s t (p s j)

/-- Safety need only hold along the actual path in each world. The goal
can be as weak as diagnosing the original paired jobs at tick 2. -/
theorem adaptiveLower [DecidableEq K] (p : Shift K → Nat → Lamps K) (m : Nat)
    (causal : ∀ s t j, j < m → History p s t j → p s j = p t j)
    (safe : ∀ s j, j < m → Returns s (p s j))
    (works : ∀ s t, History p s t m → ∀ d : K → Damage,
      Restored s (linked d) 0 ↔ Restored t (linked d) 0) :
    Separates (fun i : Fin m => mark (p (straight K) i.val)) := by
  intro x y eq
  by_cases e : x = y
  · exact e
  · let a := straight K
    let b := switched x y
    have all (n : Nat) (bound : n ≤ m) : History p a b n := by
      induction n with
      | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
      | succ j ih =>
        have past := ih (Nat.le_of_succ_le bound)
        have same := causal a b j bound past
        have ret : Returns b (p a j) := same.symm ▸ safe b j bound
        intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h|h
        · subst k
          exact ⟨same, hiddenSwap (eq ⟨j,bound⟩) (safe a j bound) ret⟩
        · exact past k h
    have split := opposite e 0
    exact False.elim (split.2 ((works a b (all m (Nat.le_refl m)) _).mp split.1))

#print axioms adaptiveLower

#print axioms returnsIff
#print axioms safeIff
#print axioms archiveIff
#print axioms pairedBlind

end RepairCalibration
