import GuidedVisit

/-!
A common accounting theorem for recurrent tests. Silent time advances
only the line. All actions, repairs and probes live in the supplied
protocol. Previous receipts are excluded from the next inputs.
-/

namespace RepeatedRead

open EncounterEntry PendingEntry ActingNames LaterNotice ReturnVisit LivingRecord GuidedVisit
open Dao.Core.LocalRegeneration
open Retest (Input Mask left both post)

structure Protocol where
  run : Joint → Option (Mask × Joint)
  read : Joint → Mask

def waitFor (t : Nat) (y : Joint) : Joint := (y.1, evolve y.2 t)

/-- The wall-clock gaps can be chosen separately at every iteration. -/
def perform (how : Protocol) : List Nat → Joint → Outcome
  | [], y => some ([], y)
  | t::ts, y => do
    let (m,z) ← how.run (waitFor t y)
    extend m (perform how ts z)

def deliver (how : Protocol) (delays : List Nat) (y : Joint) (ms : List Mask) (endAt : Mask) :=
  ∃ z, perform how delays y = some (ms,z) ∧ how.read z = endAt ∧ Together z.1 fourth

def faithful (how : Protocol) (ds : List Nat) (y : Joint) (x : Input) :=
  deliver how ds y (List.replicate ds.length x.val) x.val

/-- Each induction step includes the test and any corrective response.
A quote for the next step must agree with the actual change in state. -/
structure Stable (how : Protocol) (x : Input) (a b : Nat) (I : Joint → Prop) : Prop where
  setup : ∀ y, I y → able y.1 ∧ how.read y = x.val
  step : ∀ y, I y → ∀ t, ∃ z, I z ∧
    z.1.reserve = y.1.reserve - a ∧ z.1.stepsLeft = y.1.stepsLeft - b ∧
    how.run (waitFor t y) =
      if y.1.stepsLeft < b then none else some (x.val, z)

private theorem endAtFourth {st : ProcState} (ok : able st) :
    Together st fourth ↔ 9 ≤ st.reserve ∧ 4 ≤ st.stepsLeft := by
  have pass : ∀ a ∈ st.queue ++ [fourth], verifyPasses canonicalObserver a = true := by
    rw [ok.1, List.nil_append]
    intro a mem
    rw [List.mem_singleton] at mem
    subst a
    rfl
  rw [togetherIff st fourth rfl pass]
  simp [Fits, need, waiting, ok.1, ok.2.1, queueCap, reserveFloor]

theorem first (how : Protocol) (y : Joint) (m : Mask) (u : Mask) (ms : List Mask)
    (t : Nat) (ts : List Nat) (z : Joint) (b : Nat)
    (run : how.run (waitFor t y) =
      if y.1.stepsLeft < b then none else some (m, z)) :
    deliver how (t::ts) y (m::ms) u ↔
      b ≤ y.1.stepsLeft ∧ deliver how ts z ms u := by
  by_cases stop : y.1.stepsLeft < b
  · simp [deliver, perform, run, stop, Nat.not_le.mpr stop]
  simp only [Nat.le_of_not_lt stop, true_and, deliver]
  apply exists_congr
  intro out
  apply and_congr_left'
  rw [perform, run, if_neg stop]
  change extend m (perform how ts z) = _ ↔ _
  rcases perform how ts z with _ | ⟨_,_⟩ <;> simp [extend]

theorem price {how : Protocol} {x : Input} {a b : Nat} {I : Joint → Prop}
    (rule : Stable how x a b I) (ds : List Nat) (y : Joint) (ok : I y) :
    faithful how ds y x ↔
      9 + a * ds.length ≤ y.1.reserve ∧ 4 + b * ds.length ≤ y.1.stepsLeft := by
  induction ds generalizing y with
  | nil =>
    obtain ⟨base, read⟩ := rule.setup y ok
    simp [faithful, deliver, perform, read, endAtFourth base]
  | cons t ts ih =>
    obtain ⟨z, next, charge, time, run⟩ := rule.step y ok t
    unfold faithful at *
    rw [List.length_cons, List.replicate_succ, first how y _ _ _ t ts z b run, ih z next,
        charge, time, Nat.mul_succ, Nat.mul_succ]
    omega

def plain (retry : Bool) : Protocol := ⟨consult retry, readLast 0⟩

def coded (x : Input) (y : Joint) :=
  able y.1 ∧ ∃ p, y.2 = shape x p

private theorem plainRead {x : Input} {y : Joint} (ok : coded x y) :
    readLast 0 y = x.val := by
  obtain ⟨p,e⟩ := ok.2
  simp only [readLast, e, quiet, last]

theorem litA (retry : Bool) (x : Input) (on : false ∈ x.val) :
    Stable (plain retry) x 1 1 (coded x) where
  setup _ ok := ⟨ok.1, plainRead ok⟩
  step := by
    rintro ⟨st, book⟩ ⟨ok, p, rfl⟩ t
    let q := EncounterTrace.advance p t
    refine ⟨(post st true true, shape x (!q)),
      ⟨readyNext ok true, !q, rfl⟩, rfl, rfl, ?_⟩
    simp only [plain, waitFor, quiet, immediate ok x _ _ on, q, Nat.lt_one_iff]

theorem litB :
    Stable (plain true) Retest.right 7 2 (coded Retest.right) where
  setup _ ok := ⟨ok.1, plainRead ok⟩
  step := by
    rintro ⟨st, book⟩ ⟨ok, p, rfl⟩ t
    let q := EncounterTrace.advance p t
    refine ⟨(GuidedVisit.second st, shape Retest.right q),
      ⟨readyNext (readyNext ok false) true, q, rfl⟩, ?_, ?_, ?_⟩
    · change st.reserve - 6 - 1 = st.reserve - 7
      omega
    · change st.stepsLeft - 1 - 1 = st.stepsLeft - 2
      omega
    · simp only [plain, waitFor, quiet, retrying ok, q]

/-- The first receipt says B, all remaining ones and the final line say
both. Raising the budget permits *more* confirmations of the wrong answer. -/
theorem persists {st : ProcState} (ok : able st) (p : Bool) (t : Nat) (ts : List Nat) :
    deliver (plain false) (t::ts) (st, shape Retest.right p)
      (Retest.right.val :: List.replicate ts.length both.val) both.val ↔
      15 + ts.length ≤ st.reserve ∧ 5 + ts.length ≤ st.stepsLeft := by
  let z := (post st true false, shape both (!(EncounterTrace.advance p t)))
  have run : (plain false).run (waitFor t (st, shape Retest.right p)) =
      if st.stepsLeft < 1 then none else some (Retest.right.val, z) := by
    simp only [plain, waitFor, quiet, drift ok, Nat.lt_one_iff, z]
  have code : coded both z := ⟨readyNext ok false, _, rfl⟩
  rw [first _ _ _ _ _ t ts z 1 run]
  have tail := price (litA false both (by simp [both])) ts z code
  unfold faithful at tail
  rw [tail]
  change 1 ≤ st.stepsLeft ∧ 9 + 1 * ts.length ≤ st.reserve - 6 ∧
    4 + 1 * ts.length ≤ st.stepsLeft - 1 ↔ _
  simp only [one_mul]
  omega

#print axioms price
#print axioms litA
#print axioms litB
#print axioms persists

end RepeatedRead
