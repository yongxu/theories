import Retirement
import Becoming.HeldPossible

/-!
Keep the original retirement process, its action, and the same run.
Use the old alternating rule only to group counter values. No rule
change or enlargement of what can be done has been added to the process.
-/

namespace Recovery
open Audit Correction.Passing
open Becoming.RaisedEveryOther (rule step_cases)
open UnificationFrontiers.MetabolicHistoricityAndRenewal (dc2_canonicalSenescentState)

/-- Counter values 0,1 receive label 1, then 2,3 label 2, and so forth. -/
def paired (s t : Shell) : Prop :=
  rule (s.newLineages + 1) = rule (t.newLineages + 1)

private theorem alternate (k : Nat) :
    (rule k = rule (k+1) ∧ rule (k+1) ≠ rule (k+2)) ∨
    (rule k ≠ rule (k+1) ∧ rule (k+1) = rule (k+2)) := by
  have two : rule (k+2) = rule k + 1 := by rw [rule]
  have diff : rule k ≠ rule (k+2) :=
    fun eq => Nat.succ_ne_self (rule k) (two.symm.trans eq.symm)
  rcases step_cases k with ⟨up, _⟩ | ⟨stay, _⟩
  · have same := up.trans two.symm
    exact .inr ⟨fun eq => diff (eq.trans same), same⟩
  · exact .inl ⟨stay.symm, fun eq => diff (stay.symm.trans eq)⟩

theorem pairedPasses {r : Nat → Shell} (run : ∀ i, law.step (r i) () (r (i+1))) :
    Passes (fun i j => paired (r i) (r j)) := by
  have inc (i) : (r (i+1)).newLineages = (r i).newLineages + 1 := by
    rw [(run i).2.2]
  have alt (i) :
      (paired (r i) (r (i+1)) ∧ ¬ paired (r (i+1)) (r (i+2))) ∨
      (¬ paired (r i) (r (i+1)) ∧ paired (r (i+1)) (r (i+2))) := by
    unfold paired
    rw [inc (i+1), inc i]
    exact alternate ((r i).newLineages + 1)
  refine (Correction.Passing.exact (E := fun i j => paired (r i) (r j))
    (fun _ => Nat.decEq _ _)).mpr ⟨?_, ?_⟩
  · intro i
    rcases alt i with ⟨_, next⟩ | ⟨now, _⟩
    · exact ⟨i+1, Nat.le_succ i, next⟩
    · exact ⟨i, Nat.le_refl i, now⟩
  · intro i change
    exact (alt i).elim (fun h => False.elim (change h.1)) (fun h => h.2)

private theorem time {r : Nat → Shell} (start : r 0 = dc2_canonicalSenescentState)
    (run : ∀ i, law.step (r i) () (r (i+1))) (i : Nat) :
    (r i).newLineages = i := by
  induction i with
  | zero => rw [start]; rfl
  | succ i ih =>
    rw [(run i).2.2]
    exact congrArg Nat.succ ih

/-- On the canonical course, even a fixed relation on states can encode
any relation on times if it may read the counter. -/
theorem readTime {r : Nat → Shell} (start : r 0 = dc2_canonicalSenescentState)
    (run : ∀ i, law.step (r i) () (r (i+1))) (E : Nat → Nat → Prop) :
    ∃ R : Shell → Shell → Prop, ∀ i j, R (r i) (r j) ↔ E i j := by
  refine ⟨fun s t => E s.newLineages t.newLineages, fun i j => ?_⟩
  change E (r i).newLineages (r j).newLineages ↔ E i j
  rw [time start run i, time start run j]

/-- A passing reading does not imply that some new nonempty experiment
can meet a previously unattainable endpoint test on the other eight fields. -/
theorem noNewTest :
    ∃ r : Nat → Shell, r 0 = dc2_canonicalSenescentState ∧
      (∀ i, law.step (r i) () (r (i+1))) ∧
      Passes (fun i j => paired (r i) (r j)) ∧
      ¬ ∃ (i : Nat) (w : List Unit) (goal : Shell → Prop),
        (∃ y, Generative.Trace law (r (i+1)) (() :: w) y ∧ goal (visible y)) ∧
        ¬ (∃ y, Generative.Trace law (r i) (() :: w) y ∧ goal (visible y)) := by
  obtain ⟨r, start, run, _⟩ := retirement_history
  refine ⟨r, start, run, pairedPasses run, ?_⟩
  rintro ⟨i, w, goal, later, never⟩
  exact never ((sameOpportunities (run i) w goal).mpr later)

open Becoming

/-- In the archived sense of PossibleHeld (which permits zero steps), no
test of the other fields keeps widening. The relation may read both counts. -/
theorem noVisibleWidening {r : Nat → Shell} (run : ∀ i, law.step (r i) () (r (i+1)))
    (same : Shell → Shell → Prop) {X : Type} (test : Shell → X → Prop) :
    ¬ Reaching.KeepsWidening (fun i => Reaching.PossibleHeld law same
      (fun s x => test (visible s) x) (r i)) := by
  have inv : Invariant law (fun s => visible s = visible (r 1)) := by
    intro s a t h eq
    cases a
    obtain ⟨u, step, sameEnd⟩ := sameStep eq h
    have det : u = r 2 := step.2.2.trans (run 1).2.2.symm
    exact sameEnd.trans ((congrArg visible det).trans (fixedAfter run 0))
  let course : Run law := ⟨r, fun _ => (), run⟩
  intro widen
  obtain ⟨d, x, later, never⟩ := widen.2 1
  obtain ⟨t, path, hit⟩ := course.possible_of_later 1 d (Reaching.PossibleHeld.possible later)
  have eq : visible t = visible (r 1) := inv.reach path rfl
  exact never ⟨r 1, Reach.refl _ _, Eq.subst (motive := fun v => test v x) eq hit⟩

/-- A deliberately supplied interpretation: admit each number up to the
current label. No new activity is required for admitting it. -/
def numbered (s : Shell) (x : Nat) : Prop := x ≤ rule (s.newLineages + 1)

open Becoming.RaisedEveryOther (course held_iff held_keeps_widening)
open Becoming.RaisedRule (process Same adm)

/-- The held predicates for the two distinct processes agree after a
one-step shift. This transports no other property of the original course. -/
theorem sameNumbered {r : Nat → Shell} (start : r 0 = dc2_canonicalSenescentState)
    (run : ∀ i, law.step (r i) () (r (i+1))) (k x : Nat) :
    Reaching.PossibleHeld law paired numbered (r k) x ↔
    Reaching.PossibleHeld process Same adm (course.state (k+1)) x := by
  have cls : «类» paired :=
    ⟨fun _ => rfl, fun h => Eq.symm h, fun h g => Eq.trans h g⟩
  have origin : numbered (r k) x ↔ x ≤ rule (k+1) := by
    unfold numbered
    rw [time start run k]
  refine Iff.trans ?_ (origin.trans (held_iff (k+1) x).symm)
  constructor
  · rintro ⟨t, path, hit⟩
    have e := Reach.same_of_heldMoves cls path
    exact Nat.le_trans hit (Nat.le_of_eq (Eq.symm e))
  · exact fun h => ⟨r k, Reach.refl _ _, h⟩

/-- Reuse the old widening result, now on the counter-only reading. -/
theorem numberedWidens {r : Nat → Shell} (start : r 0 = dc2_canonicalSenescentState)
    (run : ∀ i, law.step (r i) () (r (i+1))) :
    Reaching.KeepsWidening (fun i => Reaching.PossibleHeld law paired numbered (r i)) := by
  have shift (k d : Nat) : k + d + 1 = k + 1 + d := Nat.add_right_comm k d 1
  constructor
  · intro k d x now
    apply (sameNumbered start run (k+d) x).mpr
    rw [shift k d]
    exact held_keeps_widening.1 (k+1) d x ((sameNumbered start run k x).mp now)
  · intro k
    obtain ⟨d, x, found, absent⟩ := held_keeps_widening.2 (k+1)
    exact ⟨d, x, (sameNumbered start run (k+d) x).mpr (by rw [shift k d]; exact found),
      fun h => absent ((sameNumbered start run k x).mp h)⟩

/-- Same possible answer, different effect of removing the option to move.
On the rule course 1 requires an actual nonempty line of held moves.
The added counter test grants it immediately at every corresponding state. -/
theorem zeroSeparates {r : Nat → Shell} (start : r 0 = dc2_canonicalSenescentState)
    (run : ∀ i, law.step (r i) () (r (i+1))) (k : Nat) :
    numbered (r k) 1 ∧ ¬ adm (course.state (k+1)) 1 ∧
    ∃ t, «相续» (Steps process) Same (course.state (k+1)) t ∧ adm t 1 := by
  have now : numbered (r k) 1 := by
    unfold numbered
    rw [time start run k, Nat.add_comm k 1]
    exact RaisedEveryOther.rule_le 1 k
  have absent : ¬ adm (course.state (k+1)) 1 := Nat.succ_ne_self 0
  have held := (sameNumbered start run k 1).mp ⟨r k, Reach.refl _ _, now⟩
  exact ⟨now, absent, (Reaching.possibleHeld_iff_line.mp held).resolve_left absent⟩

section AtChanges

variable {S : Type u} {A : Type v} {P : Generative.Process S A}
  {X : Type} {keep : S → S → Prop} {test : S → X → Prop}

/-- At a break on the actual course, a held possibility is already
admitted or can still be pursued by a different first successor.
Only successors are distinguished. The action labels may coincide. -/
theorem atChange_iff (r : Run P) {n : Nat}
    (change : ¬ keep (r.state n) (r.state (n+1))) (x : X) :
    Reaching.PossibleHeld P keep test (r.state n) x ↔
      test (r.state n) x ∨ ∃ t, Steps P (r.state n) t ∧ keep (r.state n) t ∧
        t ≠ r.state (n+1) ∧ Reaching.PossibleHeld P keep test t x := by
  constructor
  · rintro ⟨z, ⟨_, trace⟩, hit⟩
    cases trace with
    | nil => exact .inl hit
    | @cons _ t _ a _ first rest =>
      exact .inr ⟨t, ⟨a, first.1⟩, first.2, fun eq => change (eq ▸ first.2),
        z, ⟨_, rest⟩, hit⟩
  · rintro (here | ⟨t, ⟨a, step⟩, same, _, z, ⟨_, rest⟩, hit⟩)
    · exact ⟨_, Reach.refl _ _, here⟩
    · exact ⟨z, ⟨_, .cons (a := a) ⟨step, same⟩ rest⟩, hit⟩

/-- If the actual next state is the only one at this break, this
conclusion holds for every test, including tests that read a clock. -/
theorem uniqueAtChange (r : Run P) {n : Nat}
    (change : ¬ keep (r.state n) (r.state (n+1)))
    (unique : ∀ t, Steps P (r.state n) t → t = r.state (n+1)) (x : X) :
    Reaching.PossibleHeld P keep test (r.state n) x ↔ test (r.state n) x := by
  exact (atChange_iff r change x).trans
    ⟨fun alt => alt.resolve_right fun ⟨t, step, _, other, _⟩ => other (unique t step),
     Or.inl⟩

end AtChanges

/-- No restriction on the grouping or on which fields the tests read.
At arbitrarily late changes every held possibility is immediate. -/
theorem onlyImmediate {r : Nat → Shell} (run : ∀ i, law.step (r i) () (r (i+1)))
    {keep : Shell → Shell → Prop} (pass : Passes (fun i j => keep (r i) (r j))) (i : Nat) :
    ∃ n, i ≤ n ∧ ¬ keep (r n) (r (n+1)) ∧ ∀ {X : Type} (test : Shell → X → Prop) (x : X),
      Reaching.PossibleHeld law keep test (r n) x ↔ test (r n) x := by
  obtain ⟨n, later, change⟩ := recurs pass i
  refine ⟨n, later, change, ?_⟩
  intro X test x
  apply uniqueAtChange (P := law) (n := n) ⟨r, fun _ => (), run⟩ change
  rintro t ⟨a, step⟩
  cases a
  exact step.2.2.trans (run n).2.2.symm

/-- Some number out of reach with the rule held at the specified moment
can be reached at a later break in one position-changing, rule-preserving step.
This makes no promise about controlling which successor occurs. -/
theorem raisedAlternative (i : Nat) :
    ∃ n x, i < n ∧ ¬ Same (course.state n) (course.state (n+1)) ∧
      ¬ Reaching.PossibleHeld process Same adm (course.state i) x ∧
      ¬ adm (course.state n) x ∧
      ∃ t, Steps process (course.state n) t ∧ Same (course.state n) t ∧
        t ≠ course.state (n+1) ∧ t ≠ course.state n ∧ adm t x := by
  obtain ⟨n, le, change⟩ := course.held_change_recurs_of_keepsWidening
    (Same := Same) (fun j => (Nat.decEq (rule (j+1)) (rule j)).em)
    held_keeps_widening (i+2)
  have prior : ¬ Reaching.PossibleHeld process Same adm (course.state i) (rule i + 1) :=
    fun h => Nat.not_succ_le_self _ ((held_iff _ _).mp h)
  have later : Reaching.PossibleHeld process Same adm (course.state n) (rule i + 1) := by
    obtain ⟨d, rfl⟩ := Nat.le.dest le
    exact held_keeps_widening.1 (i+2) d _ ((held_iff (i+2) _).mpr (Nat.le_refl _))
  have absent : ¬ adm (course.state n) (rule i + 1) := fun eq => Nat.noConfusion eq
  let t := (rule n, rule i + 1)
  have same : Same (course.state n) t := rfl
  have hit : adm t (rule i + 1) := rfl
  have move : Steps process (course.state n) t :=
    ⟨(), .inr ⟨rfl, (held_iff n _).mp later⟩⟩
  exact ⟨n, _, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) le,
    change, prior, absent, t, move, same, fun eq => change (eq ▸ same),
    fun eq => absent (eq ▸ hit), hit⟩

#print axioms Recovery.pairedPasses
#print axioms Recovery.readTime
#print axioms Recovery.noNewTest
#print axioms Recovery.noVisibleWidening
#print axioms Recovery.sameNumbered
#print axioms Recovery.numberedWidens
#print axioms Recovery.zeroSeparates
#print axioms Recovery.atChange_iff
#print axioms Recovery.uniqueAtChange
#print axioms Recovery.onlyImmediate
#print axioms Recovery.raisedAlternative
end Recovery
