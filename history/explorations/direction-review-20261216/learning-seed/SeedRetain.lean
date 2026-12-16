import SeedDelay

/-!
A listener starts at a flash with a trusted upper bound m+2. It measures
a gap, performs the necessary forward check, and uses the resulting phase
to choose when to build. No reset. No period or interpretation oracle.
-/
namespace Seed

variable {A O R S : Type}

def Session.thenDo (next : R → Session A O S) : Session A O R → Session A O S
  | .finish r => next r
  | .probe w k => .probe w fun o => thenDo next (k o)

theorem Session.combined (next : R → Session A O S) (c : Session A O R)
    (f : List A → O) (s : List A) :
    (c.thenDo next).run f s = (next (c.run f s).2).run f (c.run f s).1 := by
  induction c generalizing s with
  | finish _ => rfl
  | probe w k ih => exact ih _ _

namespace Interval
open Counter Coupling
abbrev OfferChild := Session Unit Bool (Option Signal)

/-- Count the dark readings after the current flash, then pass only this
count to the next part. Abort if no light within the allowed window. -/
def count (next : Nat → OfferChild) (i : Nat) : Nat → OfferChild
  | 0 => .finish none
  | fuel+1 => .probe [()] fun lit =>
    if lit then next i else count next (i+1) fuel

def release (order : List Switch) (m k : Nat) (passed : Bool) : OfferChild :=
  if passed then
    .probe (wait (walk k 0 m)) fun lit =>
      if lit then .finish ((choose order k).map (build k)) else .finish none
  else .finish none

def verify (order : List Switch) (m k : Nat) : OfferChild :=
  (watch (pulse 0 k) m).thenDo (release order m k)

def retain (order : List Switch) (m : Nat) : OfferChild :=
  .probe [] fun lit => if lit then count (verify order m) 0 (m+2) else .finish none

variable {f : Signal} {m n k : Nat} {s : List Unit}

theorem countRead (next : Nat → OfferChild) (i : Nat)
    (gap : first (fromWord f (s ++ [()])) k = true) (bound : k < n) :
    (count next i n).run f s = (next (i+k)).run f (s ++ wait (k+1)) := by
  induction n generalizing i k s with
  | zero => cases bound
  | succ n ih =>
    rw [count,Session.run]
    cases k with
    | zero =>
      change f (s ++ [()] ++ []) = true at gap
      rw [appNil] at gap
      rw [if_pos gap]
      rfl
    | succ k =>
      rw [first] at gap
      have now : fromWord f (s ++ [()]) [] = f (s ++ [()]) := congrArg f (appNil _)
      rw [now] at gap
      cases lit : f (s ++ [()]) <;> rw [lit] at gap
      · have left : first (fromWord f (s ++ [()] ++ [()])) k = true :=
          (first_eq (g := fromWord (fromWord f (s ++ [()])) [()])
            (fun w => congrArg f (assoc (s ++ [()]) [()] w)) k).trans gap
        rw [if_neg Bool.false_ne_true,ih _ left (Nat.lt_of_succ_lt_succ bound),
          Nat.succ_add,assoc]
        rfl
      · cases gap

theorem gapBound (gap : first (fromWord f [()]) k = true) (cap : Cap f (m+2)) :
    k < m+2 := by
  obtain ⟨w,b,q⟩ := reaches unary (cap.after [()]) (wait k)
  apply Nat.lt_succ_of_le
  apply Nat.le_of_not_gt
  intro more
  have earlier := precedes gap (Nat.lt_of_le_of_lt b more)
  rw [waitSelf] at earlier
  exact Bool.false_ne_true (earlier.symm.trans (q.now.symm.trans (atMark gap)))

theorem measuredGap (order : List Switch) (on : f [] = true)
    (gap : first (fromWord f [()]) k = true) (cap : Cap f (m+2)) :
    (retain order m).run f [] = (verify order m k).run f (wait (k+1)) := by
  rw [retain,Session.run,appNil,if_pos on]
  have e := countRead (s := []) (f := f) (verify order m) 0 gap (gapBound gap cap)
  rw [Nat.zero_add] at e
  exact e

def endAt (k m : Nat) := (wait (k+1) ++ wait m) ++ wait (walk k 0 m)

theorem aligned (on : f [] = true) (gap : first (fromWord f [()]) k = true)
    (mark : Marked f) (m : Nat) : f (endAt k m) = true := by
  unfold endAt
  rw [assoc,← advanceRead f (k+1),← (faithfulIff on gap).mpr mark]
  unfold pulse
  rw [len,waitLength,waitLength,walkAdd,flash]
  rfl

theorem deliver (order : Alphabet Switch) (on : f [] = true)
    (gap : first (fromWord f [()]) k = true) (cap : Cap f (m+2)) (mark : Marked f) :
    ∃ t, choose order.letters k = some t ∧
      (retain order.letters m).run f [] = (endAt k m,some (build k t)) ∧
      (∀ x, build k t x = (wire t).join (fromWord f (endAt k m)) x) ∧
      Pattern (build k t) (top k) := by
  obtain ⟨t,chosen,ok⟩ := create order k
  have passed := (watchIff on gap cap).mpr mark
  have atEnd := watchEnd passed
  have lit := aligned on gap mark m
  refine ⟨t,chosen,?_,?_,ok⟩
  · rw [measuredGap _ on gap cap,verify,Session.combined,passed,atEnd]
    unfold release
    unfold endAt at lit
    rw [if_pos rfl,Session.run,if_pos lit,chosen]
    rfl
  · exact (wire t).sameSource (fun u =>
      (identify mark on gap u).symm.trans (mark _ _ on lit u))

/-- With the gap measured from scratch, refusal is now also exact. The
assumptions refer to the original device only. A refusal says nothing
against a different way of using the source. -/
theorem permitIff (order : Alphabet Switch) (on : f [] = true)
    (gap : first (fromWord f [()]) k = true) (cap : Cap f (m+2)) :
    ((retain order.letters m).run f []).2.isSome = true ↔ Marked f := by
  constructor
  · intro yes
    apply (watchIff on gap cap).mp
    rw [measuredGap _ on gap cap,verify,Session.combined] at yes
    cases e : ((watch (pulse 0 k) m).run f (wait (k+1))).2 with
    | true => rfl
    | false => rw [e] at yes; cases yes
  · intro mark
    obtain ⟨_,_,e,_⟩ := deliver order on gap cap mark
    rw [e]
    rfl

/-- The actual product of the checked handoff becomes the new source.
After the first certified handoff, the later readers use no bound at all.
The old source and the old verifier's counter are absent from the run. -/
theorem afterRelease (order : Alphabet Switch) (on : f [] = true)
    (gap : first (fromWord f [()]) k = true) (cap : Cap f (m+2)) (large : 2 ≤ k)
    {s : List Unit} {child : Signal}
    (given : (retain order.letters m).run f [] = (s,some child)) :
    (∃ t, choose order.letters k = some t ∧
      ∀ x, child x = (wire t).join (fromWord f s) x) ∧
    ∀ i, ∃ g, run order.letters ⟨1,child,none⟩ (time (top k) i) = ⟨1+i,g,none⟩ ∧
      Cap g (rank (top k) i+1) ∧ ¬ Cap g (rank (top k) i) ∧ (∀ x, Opportunity g x) := by
  have yes : ((retain order.letters m).run f []).2.isSome = true := by rw [given]; rfl
  have mark := (permitIff order on gap cap).mp yes
  obtain ⟨t,chosen,ran,e,ok⟩ := deliver order on gap cap mark
  rw [ran] at given
  cases given
  refine ⟨⟨t,chosen,e⟩,?_⟩
  intro i
  obtain ⟨g,arrived,q⟩ := repeated order ok 1 i
  have high : 2 ≤ top k := Nat.le_trans large (Nat.le_add_left _ _)
  have b := Nat.le_trans high (Nat.le_trans (Nat.le_add_right _ _) (diverges high i))
  exact ⟨g,arrived,q.cyclic.exact.1,q.cyclic.exact.2,q.cyclic.live b⟩

end Interval
end Seed
