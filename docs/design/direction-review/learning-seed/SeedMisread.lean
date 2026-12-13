import SeedRebuild

/-!
Old source and newly built device must not be confused. Their agreement
for every permitted use has a precise condition. The two identical runs
below can persist through every future generation even when they start
from different sources and only one was correctly interpreted.
-/
namespace Seed.Interval
open Counter Coupling

variable {f g : Signal} {k : Nat}

theorem waitSelf (w : List Unit) : wait w.length = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    exact congrArg (() :: ·) ih

theorem sameInterval (on : f [] = true) (gap : first (fromWord f [()]) k = true)
    (w : List Unit) (b : w.length ≤ k+1) : f w = pulse 0 k w := by
  cases w with
  | nil => exact on
  | cons a w =>
    cases a
    have small := Nat.le_of_succ_le_succ b
    have q : fromWord f [()] (wait w.length) = pulse k k (wait w.length) := by
      rcases Nat.eq_or_lt_of_le small with e | earlier
      · rw [e,atMark gap,atMark (firstPulse _ _)]
      · exact (precedes gap earlier).trans (precedes (firstPulse k k) earlier).symm
    rw [waitSelf] at q
    exact q

/-- Agreement at the second marker on all possible continuations is
equivalent to the landmark condition from the *first* sighting onward. -/
theorem faithfulIff (on : f [] = true) (gap : first (fromWord f [()]) k = true) :
    (∀ x, pulse 0 k x = advance f (k+1) x) ↔ Marked f := by
  have actual : f (wait (k+1)) = true := atMark (f := fromWord f [()]) (d := k) gap
  constructor
  · intro eq
    have q : Pattern (pulse 0 k) k := fun _ => rfl
    have same := q.marked [] (wait (k+1)) rfl ((sameInterval on gap _ (by
      rw [waitLength]; exact Nat.le_refl _)).symm.trans actual)
    have learned : Pattern f k := by
      intro w
      rcases Nat.lt_or_ge w.length (k+1) with small | large
      · exact sameInterval on gap w (Nat.le_of_lt small)
      obtain ⟨n,t⟩ := Nat.le.dest large
      have split : w = wait (k+1) ++ wait n := by rw [← waitAdd,t,waitSelf]
      rw [split,← advanceRead f (k+1) (wait n),← eq]
      exact same _
    exact learned.marked
  · intro m x
    rw [advanceRead,← identify m on gap x]
    exact m [] _ on actual x

/-- Even if a single wiring hides a mistake, universal substitution
includes the synchronous use, which reads the source without distortion. -/
theorem allUses (on : f [] = true) (gap : first (fromWord f [()]) k = true) :
    (∀ (w : Wiring Unit Bool) x,
      w.join (pulse 0 k) x = w.join (advance f (k+1)) x) ↔ Marked f := by
  constructor
  · intro h
    apply (faithfulIff on gap).mp
    intro x
    have e := h together x
    rw [togetherLaw,togetherLaw] at e
    exact e
  · intro mark w
    exact w.sameSource ((faithfulIff on gap).mpr mark)

/-- The initial flash and first return are genuine. From that return
onward this lamp remains bright, however long one waits. -/
def stuck (k : Nat) : Signal
  | [] => true
  | _ :: x => decide (k ≤ x.length)

theorem stuckGap (k : Nat) : first (fromWord (stuck k) [()]) k = true := by
  have q (g : Signal) (n : Nat) (e : ∀ w, g w = decide (n ≤ w.length)) : first g n = true := by
    induction n generalizing g with
    | zero => exact (e []).trans (decide_eq_true (Nat.zero_le _))
    | succ n ih =>
      rw [first,e []]
      have rest : first (fromWord g [()]) n = true := by
        apply ih
        intro w
        unfold fromWord
        rw [e]
        change decide (n+1 ≤ w.length+1) = _
        by_cases b : n ≤ w.length
        · rw [decide_eq_true b,decide_eq_true (Nat.succ_le_succ b)]
        · rw [decide_eq_false b,decide_eq_false (fun h => b (Nat.le_of_succ_le_succ h))]
      rw [rest]
      rfl
  exact q _ _ (fun w => rfl)

theorem stuckOn (k : Nat) (w : List Unit) : advance (stuck k) (k+1) w = true := by
  rw [advanceRead]
  change decide (k ≤ (wait k ++ w).length) = true
  apply decide_eq_true
  rw [len,waitLength]
  exact Nat.le_add_right _ _

theorem wrong {k : Nat} (positive : 0 < k) : ¬ Marked (stuck k) := by
  intro mark
  have e := (faithfulIff (f := stuck k) rfl (stuckGap k)).mpr mark [()]
  rw [stuckOn] at e
  cases k with
  | zero => exact Nat.not_succ_le_self _ positive
  | succ _ => cases e

/-- Identical evidence leads to the identical replacement, even at the
level of complete machine state. Its very first post-build tick gives
the wrong prediction for coupling two copies of the actually reached
source. Subsequent operation of the replacement cannot expose that error. -/
theorem lost (order : Alphabet Switch) (large : 2 ≤ k) :
    (∀ w, w.length ≤ k+1 → stuck k w = pulse 0 k w) ∧ ¬ Marked (stuck k) ∧
    (∀ n, run order.letters ⟨0,stuck k,none⟩ (k+2+n) =
      run order.letters ⟨0,pulse 0 k,none⟩ (k+2+n)) ∧
    ∃ t, choose order.letters k = some t ∧ Pattern (build k t) (top k) ∧
      build k t [()] ≠ (wire t).join (advance (stuck k) (k+1)) [()] := by
  have pos := Nat.le_trans (Nat.le_succ 1) large
  have q : Pattern (pulse 0 k) k := fun _ => rfl
  obtain ⟨t,a,left,ok⟩ := construct (d := 0) (f := stuck k) order rfl (stuckGap k) 0
  obtain ⟨s,b,right,_⟩ := construct (d := 0) (f := pulse 0 k) order q.next.1 q.next.2 0
  rw [a] at b
  cases b
  rw [Nat.zero_add] at left right
  refine ⟨sameInterval rfl (stuckGap k),wrong pos,?_,t,a,ok,?_⟩
  · intro n
    rw [resume,resume _ ⟨0,pulse 0 k,none⟩,left,right]
  · have after : build k t [()] = false :=
      precedes (i := 0) ok.next.2 (Nat.lt_trans pos (growth pos))
    rw [after]
    unfold Wiring.join
    rw [stuckOn,stuckOn]
    exact Bool.false_ne_true

end Seed.Interval
