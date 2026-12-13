import Passing
import OriginCheck

/-!
Two separate tests of the archived definitions. The first uses the exact
retirement transition and the present test of renewal. The second checks
the cost of holding the child's new aim from the outset.
-/

namespace Audit
open Correction.Passing
open UnificationFrontiers.MetabolicHistoricityAndRenewal

abbrev Shell := dc2_LineageShellState
abbrev law := dc2_gracefulRetireProc

/-- Keep all eight other fields of the original state. -/
def visible (s : Shell) : Shell := { s with newLineages := 0, macroSheng := 0 }

/-- Every original transition can be followed from an indistinguishable
state, keeping the action and the next visible state. -/
theorem sameStep {s u t : Shell} (e : visible s = visible u)
    (h : law.step s () t) :
    ∃ v, law.step u () v ∧ visible t = visible v := by
  obtain ⟨age, funds, rfl⟩ := h
  refine ⟨{u with
      shellAlive := false, shellLocked := false,
      newLineages := u.newLineages + 1, macroSheng := u.macroSheng + 1},
    ⟨?_, ?_, rfl⟩, ?_⟩
  · change (visible u).retireThresh ≤ (visible u).shellAge
    rw [← e]
    exact age
  · change (dc2_handoffEnvelope (visible u)).withinEnvelope
    rw [← e]
    exact funds
  · exact congrArg (fun x : Shell => {x with shellAlive := false, shellLocked := false}) e

/-- Finite traces include all the existing actions of this particular law. -/
theorem sameTrace {s u t : Shell} {w : List Unit} (e : visible s = visible u)
    (h : Generative.Trace law s w t) :
    ∃ v, Generative.Trace law u w v ∧ visible t = visible v := by
  induction h generalizing u with
  | nil => exact ⟨u, .nil _, e⟩
  | @cons s m t a w h _ ih =>
    cases a
    obtain ⟨v, step, eq⟩ := sameStep e h
    obtain ⟨z, run, last⟩ := ih eq
    exact ⟨z, .cons step run, last⟩

private theorem afterFirst {s t : Shell} (h : law.step s () t) (w : List Unit)
    (goal : Shell → Prop) :
    (∃ y, Generative.Trace law s (() :: w) y ∧ goal (visible y)) ↔
    (∃ y, Generative.Trace law t w y ∧ goal (visible y)) := by
  constructor
  · rintro ⟨y, tr, endAt⟩
    cases tr with
    | @cons _ v _ _ _ first rest =>
      have eq : v = t := first.2.2.trans h.2.2.symm
      exact ⟨y, eq ▸ rest, endAt⟩
  · rintro ⟨y, tr, endAt⟩
    exact ⟨y, .cons h tr, endAt⟩

/-- Compare the same nonempty action sequence before and after an admitted
retirement. Exactly the same tests on the eight remaining endpoint fields
can be met. Empty sequences are excluded because retirement can be seen. -/
theorem sameOpportunities {s t : Shell} (h : law.step s () t) (w : List Unit)
    (goal : Shell → Prop) :
    (∃ y, Generative.Trace law s (() :: w) y ∧ goal (visible y)) ↔
    (∃ y, Generative.Trace law t (() :: w) y ∧ goal (visible y)) := by
  obtain ⟨_, u, next, _⟩ := Recovery.retirement_repeats h
  have eq : visible t = visible u := by
    rw [next.2.2, h.2.2]
    rfl
  refine (afterFirst h w goal).trans (Iff.trans ?_ (afterFirst next w goal).symm)
  constructor
  · rintro ⟨y, tr, endAt⟩
    obtain ⟨z, trace, keep⟩ := sameTrace eq tr
    exact ⟨z, trace, keep ▸ endAt⟩
  · rintro ⟨z, tr, endAt⟩
    obtain ⟨y, trace, keep⟩ := sameTrace eq.symm tr
    exact ⟨y, trace, keep ▸ endAt⟩

variable {r : Nat → Shell} (h : ∀ n, law.step (r n) () (r (n+1)))
include h

theorem fixedAfter (n : Nat) : visible (r (n+2)) = visible (r (n+1)) := by
  rw [(h (n+1)).2.2, (h n).2.2]
  rfl

/-- No assumption about the initial state, decidability, or the relation R.
The same R has to be used throughout. No external timestamp is supplied. -/
theorem noVisibleRenewal (R : Shell → Shell → Prop) :
    ¬ Passes (fun i j => R (visible (r i)) (visible (r j))) := by
  intro hp
  obtain ⟨n, pos, change⟩ := recurs hp 1
  cases n with
  | zero => cases pos
  | succ k =>
    have next := separates hp change
    change R (visible (r (k+2))) (visible (r (k+3))) at next
    rw [fixedAfter h (k+1), fixedAfter h k] at next
    apply change
    show R (visible (r (k+1))) (visible (r (k+2)))
    rw [fixedAfter h k]
    exact next

/-- Using each new counter value as the identity of a lineage also fails. -/
theorem noCounterRenewal :
    ¬ Passes (fun i j => (r i).newLineages = (r j).newLineages) := by
  have different (n : Nat) : (r n).newLineages ≠ (r (n+1)).newLineages := by
    rw [(h n).2.2]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  exact flicker (n := 0) (different 0) (different 1)

omit h in
/-- The two conclusions apply simultaneously to the actual archived example. -/
theorem counted :
    ∃ s : Nat → Shell, s 0 = dc2_canonicalSenescentState ∧
       (∀ n, law.step (s n) () (s (n+1))) ∧
       (∀ n, (s (n+1)).shellAlive = false ∧ (s (n+1)).newLineages = n+1 ∧
         (s (n+1)).macroSheng = n+1 ∧ (s (n+1)).reserve = 10) ∧
       (∀ R : Shell → Shell → Prop,
         ¬ Passes (fun i j => R (visible (s i)) (visible (s j)))) ∧
       ¬ Passes (fun i j => (s i).newLineages = (s j).newLineages) := by
  obtain ⟨s, start, run, counts⟩ := Recovery.retirement_history
  exact ⟨s, start, run, counts, noVisibleRenewal run, noCounterRenewal run⟩

#print axioms Audit.sameStep
#print axioms Audit.sameTrace
#print axioms Audit.sameOpportunities
#print axioms Audit.fixedAfter
#print axioms Audit.noVisibleRenewal
#print axioms Audit.noCounterRenewal
#print axioms Audit.counted
end Audit

namespace Schedule
open EndogenousOrderEscape.OpenMirrorGovernanceMechanics
open EndogenousOrderEscape.EmergentVetoGenesis
open Becoming

private theorem minRight {m n : Nat} (le : n ≤ m) : min m n = n := by
  rw [Nat.min_def]
  split
  · exact Nat.le_antisymm (by assumption) le
  · rfl

private theorem minBound (m n : Nat) : min m n ≤ n := by
  rcases Nat.le_or_ge m n with h | h
  · rw [Nat.min_eq_left h]
    exact h
  · rw [minRight h]
    exact Nat.le_refl _

def fixed (p : LineageParams) (_ : Nat) := (forkWithoutAmnesia p).aim

/-- Compare the given target schedule with using the new aim throughout.
The first d updates are in the old regime. Natural subtraction saturates at 0. -/
theorem reserveAt (p : LineageParams) (d t : Nat) :
    lineageReserve p d (fixed p) t = p.initRes - min t d * p.mismatchDrain := by
  induction t with
  | zero =>
    rw [Nat.min_eq_left (Nat.zero_le _), Nat.zero_mul, Nat.sub_zero]
    rfl
  | succ n ih =>
    rw [lineageReserve, ih]
    change cond (Nat.beq p.shiftedAim (regimeTarget p d n)) _ _ = _
    unfold regimeTarget
    rcases Nat.lt_or_ge n d with before | after
    · have neq : Nat.beq p.shiftedAim p.oldAim = false := by
        cases e : Nat.beq p.shiftedAim p.oldAim with
        | false => rfl
        | true => exact False.elim (p.aims_distinct (Nat.eq_of_beq_eq_true e).symm)
      rw [CoreHelpers.natBlt_true_iff.mpr before, Nat.min_eq_left (Nat.le_of_lt before),
        Nat.min_eq_left (show n.succ ≤ d from before)]
      change cond (Nat.beq p.shiftedAim p.oldAim) _ _ = _
      rw [neq, Nat.succ_mul]
      exact Naturals.sub_sub _ _ _
    · rw [CoreHelpers.natBlt_false_iff.mpr after, minRight after,
        minRight (Nat.le_succ_of_le after)]
      change cond (Nat.beq p.shiftedAim p.shiftedAim) _ _ = _
      rw [Becoming.beq_self]
      rfl

/-- Exactly how much initial reserve is required for the fixed aim.
No step is added to the original system. -/
theorem viableIff (p : LineageParams) (d : Nat) :
    (∀ t, bareViable (lineageBareState p d (fixed p) t)) ↔
      p.floor + d * p.mismatchDrain ≤ p.initRes := by
  constructor
  · intro good
    have h : p.floor ≤ lineageReserve p d (fixed p) d := good d
    rw [reserveAt, Nat.min_eq_left (Nat.le_refl d)] at h
    have within : d * p.mismatchDrain ≤ p.initRes := by
      rcases Nat.le_or_ge (d * p.mismatchDrain) p.initRes with ok | empty
      · exact ok
      · rw [Becoming.sub_eq_zero_of_le empty] at h
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le p.floor_pos h))
    rw [Nat.add_comm]
    exact Naturals.add_le_of_le_sub within h
  · intro enough t
    show p.floor ≤ lineageReserve p d (fixed p) t
    rw [reserveAt]
    apply Naturals.le_sub_of_add_le
    rw [Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right p.mismatchDrain (minBound t d)) _) enough

/-- The two inputs already separate for a shift at the initial reserve.
This does not identify who could have learned or supplied the schedule. -/
theorem different (p : LineageParams) :
    (∀ t, bareViable (lineageBareState p p.initRes (regimeTarget p p.initRes) t)) ∧
      ¬ bareViable (lineageBareState p p.initRes (fixed p) p.initRes) := by
  constructor
  · exact fun t => ((fork_without_amnesia_preserves_memory_and_severs_coercion p p.initRes).2.1 t).1
  · intro h
    have enough : p.floor ≤ lineageReserve p p.initRes (fixed p) p.initRes := h
    have spent : p.initRes ≤ p.initRes * p.mismatchDrain := by
      have q := Nat.mul_le_mul_left p.initRes p.drain_pos
      rw [Nat.mul_one] at q
      exact q
    rw [reserveAt, Nat.min_eq_left (Nat.le_refl _), Becoming.sub_eq_zero_of_le spent] at enough
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le p.floor_pos enough)

#print axioms Schedule.reserveAt
#print axioms Schedule.viableIff
#print axioms Schedule.different
end Schedule
