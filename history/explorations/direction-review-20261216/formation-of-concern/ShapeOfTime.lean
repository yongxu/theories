import FirstInLine

/- A failure of log-concavity anywhere in the range can be detected
   without scripting a hidden rule for a missed opportunity. The queue,
   the two goods and the idle option never depend on the time weights. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Clock
open Timing Inquiry

namespace Line
variable {d : Nat → Nat} {a b : Nat} {p : Plan Bool}

theorem headIsX {z : Bool} (ok : start (some z::p)) : z = false := by
  simpa [Inquiry.free,queue] using (legal_cons.mp ok).1 z rfl

theorem notEnoughTime (d : Nat → Nat) (a b : Nat)
    (len : p.length = 1) (ok : start p) : gain d (score a b) p ≤ 0 := by
  obtain _ | ⟨z,p⟩ := p
  · contradiction
  have e := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
  subst p
  cases z with
  | none => simp [gain]
  | some x =>
    rw [headIsX ok]
    simp only [gain,score,Int.natCast_zero,Int.zero_sub,Int.mul_neg,Int.add_zero]
    have := Int.mul_nonneg (Int.natCast_nonneg (d 1)) (Int.natCast_nonneg b)
    exact Int.neg_nonpos_of_nonneg this

theorem atFront (early : earlierBetter d) (pos : 0 < a) (n : Nat)
    (curve : through d (n+2)) (len : p.length = n+2) (ok : start p)
    (good : 0 < gain d (score a b) p) :
    p = both n ∨ gain d (score a b) p < gain d (score a b) (both n) := by
  induction n generalizing p <;>
    cases p with
    | nil => contradiction
    | cons z p =>
      have same := Nat.succ.inj len
      cases z with
      | some x =>
        have e := headIsX ok
        subst x
        exact takeNow early pos b _ same ok
      | none =>
        right
        rw [gain,Int.sub_self,Int.mul_zero,Int.zero_add] at good ⊢
        have tail : start p := (skipWait (stationary Bool) _ _ _).mp ok
        first
        | have small := notEnoughTime d a b same tail
          omega
        | rename_i n ih
          have best : gain d (score a b) p ≤ gain d (score a b) (both n) := by
            rcases ih (fun k hk le => curve _ hk (Nat.le_succ_of_le le)) same tail good with e | h
            · rw [e]
              exact Int.le_refl _
            · exact Int.le_of_lt h
          have enough := Int.lt_of_lt_of_le good best
          have faster := advanceGains early (worth _ _ _ _ enough)
            (by simpa [both,endWithY] using curve) enough
          rw [gain,Int.sub_self,Int.mul_zero,Int.zero_add] at faster
          have eq : both n ++ [none] = both (n+1) := by
            simp [both,endWithY,List.replicate_succ']
          rw [eq] at faster
          exact Int.lt_of_le_of_lt best faster

def late (n : Nat) := none::both n
def witness (d : Nat → Nat) (n : Nat) := score (d (n+3)) (d (n+2))

theorem lateOK (n : Nat) : start (late n) :=
  (skipWait (stationary Bool) _ _ _).mpr (legalBoth n)

theorem lateGood {n : Nat} (h : d (n+2)*d (n+2) < d (n+3)*d (n+1)) :
    0 < gain d (witness d n) (late n) := by
  rw [witness,late,gain,Int.sub_self,Int.mul_zero,Int.zero_add,pairGain,
    ← Int.natCast_mul,← Int.natCast_mul,Nat.mul_comm (d (n+1))]
  omega

theorem frontZero (d : Nat → Nat) (n : Nat) : gain d (witness d n) (both (n+1)) = 0 := by
  rw [witness,pairGain]
  exact Int.sub_eq_zero.mpr (Int.mul_comm _ _)

theorem firstBreak (early : earlierBetter d) {n : Nat}
    (before : through d (n+2)) (bad : d (n+2)*d (n+2) < d (n+3)*d (n+1)) :
    firstPlace d (witness d n) (queue Bool) [false,true] [] (late n) := by
  have pos := positive early (by omega : 0 < n+3)
  have good := lateGood bad
  intro p len ok ne
  apply (better_iff d (witness d n) len).mpr
  have size : p.length = n+3 := by simpa [late,both,endWithY] using len
  cases p with
  | nil => contradiction
  | cons z p =>
    have same := Nat.succ.inj size
    cases z with
    | some x =>
      have e := headIsX ok
      subst x
      apply Int.lt_of_le_of_lt _ good
      rcases takeNow early pos (d (n+2)) (n+1) same ok with first | lt
      · rw [first,frontZero]
        exact Int.le_refl _
      · exact Int.le_trans (Int.le_of_lt lt) (Int.le_of_eq (frontZero _ _))
    | none =>
      rw [gain,Int.sub_self,Int.mul_zero,Int.zero_add]
      by_cases profitable : 0 < gain d (witness d n) p
      · have tail : start p := (skipWait (stationary Bool) _ _ _).mp ok
        rcases atFront early pos (b := d (n+2)) n before same tail profitable with e | lt
        · exact (ne (congrArg (List.cons _) e)).elim
        · rw [late,gain,Int.sub_self,Int.mul_zero,Int.zero_add]
          exact lt
      exact Int.lt_of_le_of_lt (by omega) good

end Line

/-- Test just one queue, one specified valuation and one candidate
    at each horizon. A failed screen produces an actual legal winner. -/
def screen (d : Nat → Nat) (N : Nat) : Prop :=
  ∀ n, n+3 ≤ N →
    ¬ firstPlace d (Line.witness d n) (queue Bool) [false,true] [] (Line.late n)

def noDelay (d : Nat → Nat) (N : Nat) : Prop :=
  ∀ {W X : Type} [DecidableEq X] (t : Test W X), still t →
    ∀ s used (u : Option X → Nat) (p : Plan X), p.length+1 ≤ N →
      legal t s used (none::p) → firstPlace d u t s used (none::p) →
      p = List.replicate p.length none

variable {d : Nat → Nat} {N : Nat}

theorem tested (law : noDelay d N) : screen d N := by
  intro n le best
  have eq := law _ (stationary Bool) _ _ _ (Line.both n)
    (by simpa [Line.both,Line.endWithY] using le) (Line.lateOK n) best
  simp [Line.both,List.replicate_succ] at eq

theorem sufficientTest (early : earlierBetter d) (h : screen d N) : through d N := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk le
    cases k with
    | zero => contradiction
    | succ n =>
      have before : through d (n+2) :=
        fun j hj t => ih j (by omega) hj (by omega)
      exact Nat.le_of_not_gt (fun bad => h n le (Line.firstBreak early before bad))

theorem safe (early : earlierBetter d) (h : through d N) : noDelay d N := by
  intro W X inst t st s used u p len ok top
  exact cannotDelay early (fun k hk le => h k hk (Nat.le_trans le len)) st ok top

theorem sharp (early : earlierBetter d) : noDelay d N ↔ through d N :=
  ⟨fun h => sufficientTest early (tested h), safe early⟩

theorem onlyTwoGoods (early : earlierBetter d) : noDelay d N ↔ screen d N :=
  ⟨tested,fun h => safe early (sufficientTest early h)⟩

theorem allLengths (early : earlierBetter d) :
    (∀ N, noDelay d N) ↔ logConcave d := by
  constructor
  · exact fun h k hk => (sharp early).mp (h (k+2)) k hk (Nat.le_refl _)
  · exact fun h _ => safe early (fun k hk _ => h k hk)

/-- No inventory or transition system is needed. Quantify over
    arbitrary feasible sets, with only the observed path's right to
    stop and the specific one-place shift at issue. Ties are allowed. -/
def needsChange (d : Nat → Nat) (N : Nat) :=
  ∀ {X : Type} (can : Plan X → Prop) (p : Plan X) (u : Option X → Nat),
    p.length+1 ≤ N → can (none::p) → mayStop can (none::p) →
    maximal can d u (none::p) → 0 < gain d u (none::p) → ¬can (p ++ [none])

theorem abstractSharp (early : earlierBetter d) : needsChange d N ↔ through d N := by
  constructor
  · intro law
    apply sufficientTest early
    intro n le best
    have ok := Line.lateOK n
    have active : Line.late n ≠ List.replicate (Line.late n).length none := by
      simp [Line.late,Line.both,List.replicate_succ]
    exact law _ (Line.both n) _
      (by simpa [Line.both,Line.endWithY] using le) ok (stopAt ok)
      (weaker best) (nonidleGain best active) (finish (Line.legalBoth n))
  · intro curve X can p u len _ stop best good
    exact waitingOpened early (fun k hk le => curve k hk (Nat.le_trans le len))
      stop best good

#print axioms abstractSharp
#print axioms Line.firstBreak
#print axioms sharp
#print axioms onlyTwoGoods
#print axioms allLengths
end OrbitAudit.Stock.Dates.Clock
