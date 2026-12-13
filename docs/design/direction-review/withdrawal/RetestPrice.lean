import Retest

/-!
Can a late investigation complete *and* leave a fourth correction feasible?
Every observation below is an actuator response, charged to the same
processor. The environment can repeat the input with named channels muted.
It either retains the danger or offers a harmless replay. Masking and
copying the replies have no separate charge.
-/

namespace Retest

open EncounterEntry PendingEntry AfterLoss Relearned ActingNames LaterNotice
open Dao.Core.Observation

def masked (risk : Bool) (x : Input) (d : Mask) : World :=
  { event x with
    hazard := risk
    channels := fun i => (event x).channels i && decide ((i == 1) ∉ d) }

def signal : Act → Bool
  | .protect => true
  | _ => false

/-- Only the actuator response controls the next test. -/
def execute (risk : Bool) (x : Input) (st : ProcState) : Tree → Option (ProcState × Mask)
  | .stop msg => some (st, msg)
  | .ask d next => do
      let z ← execStep st (.actuate (masked risk x d))
      execute risk x z (next (signal z.lastAct))

def post (st : ProcState) (risk b : Bool) :=
  { st with
    reserve := st.reserve - draw risk b
    drawTotal := st.drawTotal + draw risk b
    stepsLeft := st.stepsLeft - 1
    lastAct := if b then .protect else .normalOp }

private theorem hit (p : Pair) (r s : Nat) (h risk : Bool) (st : ProcState)
    (same : st.installed = (finished p r s h true).installed) (x : Input) (d : Mask) :
    matchesInstalled st.installed (masked risk x d) = response x d := by
  have eq : matchesInstalled (finished p r s h true).installed (masked risk x d) =
      ((masked risk x d).channels 1 || (masked risk x d).channels (cause p h)) :=
    effects p r s h true false _
  have lo : (cause p h == 1) = false := by cases p <;> cases h <;> rfl
  have sub : x.val ⊆ d ↔ (false ∈ x.val → false ∈ d) ∧ (true ∈ x.val → true ∈ d) :=
    ⟨fun z => ⟨fun m => z m, fun m => z m⟩, fun z i => by cases i; exact z.1; exact z.2⟩
  rw [same, eq]
  simp only [masked, event, response, lo, beq_self_eq_true]
  by_cases a : false ∈ x.val <;> by_cases b : true ∈ x.val <;>
    by_cases c : false ∈ d <;> by_cases e : true ∈ d <;> simp [sub, a, b, c, e]

theorem advance (p : Pair) (r s : Nat) (h risk : Bool) (st : ProcState)
    (same : st.installed = (finished p r s h true).installed) (x : Input) (d : Mask) :
    execStep st (.actuate (masked risk x d)) =
      if st.stepsLeft = 0 then none else some (post st risk (response x d)) := by
  have read : publicRead (masked risk x d) = true := rfl
  unfold execStep
  cases t : st.stepsLeft
  · rfl
  · simp only [policyAct, read, hit p r s h risk st same]
    cases response x d <;> cases risk <;> simp [post, t, actDraw, draw, miss, natLeBool, masked]

def completes (risk : Bool) (x : Input) (st : ProcState) (tree : Tree) :=
  ∃ z, execute risk x st tree = some (z, emitted tree x) ∧ Together z fourth

/-- A successful branch must have produced its advertised message.
Admission alone is not the postcondition. -/
theorem cost (p : Pair) (r s : Nat) (h risk : Bool) (x : Input) (tree : Tree) (st : ProcState)
    (same : st.installed = (finished p r s h true).installed)
    (empty : st.queue = []) (clear : st.pending = none) :
    completes risk x st tree ↔
      9 + (bill risk x tree).1 ≤ st.reserve ∧ 4 + (bill risk x tree).2 ≤ st.stepsLeft := by
  induction tree generalizing st with
  | stop msg =>
    have passes : ∀ t ∈ st.queue ++ [fourth], verifyPasses canonicalObserver t = true := by
      rw [empty, List.nil_append]
      intro t mem
      rw [List.mem_singleton] at mem
      subst t
      rfl
    have stop : completes risk x st (.stop msg) ↔ Together st fourth := by
      constructor
      · rintro ⟨z, run, ok⟩
        have eq : st = z := congrArg Prod.fst (Option.some.inj run)
        exact eq.symm ▸ ok
      · exact fun ok => ⟨st, rfl, ok⟩
    rw [stop, togetherIff st fourth rfl passes]
    simp [Fits, need, waiting, empty, clear, bill, queueCap, reserveFloor]
  | ask d next ih =>
    by_cases out : st.stepsLeft = 0
    · simp [completes, execute, advance p r s h risk st same x d, out]
    let b := response x d
    let z := post st risk b
    have run : execute risk x st (.ask d next) = execute risk x z (next b) := by
      rw [execute, advance p r s h risk st same x d, if_neg out]
      have acts : signal z.lastAct = b := by simp [z, post]; cases b <;> rfl
      change execute risk x z (next (signal z.lastAct)) = _
      rw [acts]
    have step : completes risk x st (.ask d next) ↔ completes risk x z (next b) := by
      unfold completes
      rw [run]
      rfl
    rw [step, ih b z same empty clear]
    simp only [bill, z, post, b]
    omega

/-- A single tree for the three possible inputs. No raw signals or hidden
cause are arguments of the reader. The history is the one in ActingNames. -/
def possible (p : Pair) (r s : Nat) (h risk : Bool) :=
  ∃ tree : Tree, ExactSummary (answer p r s h 1) (emitted tree) ∧
    ∀ x, ∃ st, firstAct p r s h x = some st ∧ completes risk x st tree

private theorem commonData (p : Pair) (r s : Nat) (h : Bool) :
    (common p r s h).reserve + 18 + trialBill h = r + 29 ∧
    (common p r s h).stepsLeft = s + 1 := by
  cases p <;> cases h <;> exact ⟨rfl, rfl⟩

theorem retestIff (p : Pair) (r s : Nat) (h risk : Bool) :
    possible p r s h risk ↔
      28 + trialBill h + miss risk ≤ r + 29 ∧ 20 ≤ s + 15 := by
  let st := common p r s h
  have bounds := commonData p r s h
  have ok (x : Input) (tree : Tree) := cost p r (s+1) h risk x tree st rfl rfl rfl
  constructor
  · rintro ⟨tree, valid, works⟩
    have inj := (sufficientIff p r s h _).mp valid
    obtain ⟨x, fuel, time⟩ := unavoidable risk tree inj
    obtain ⟨z, run, final⟩ := works x
    have eq : z = st := Option.some.inj (run.symm.trans (reached p r s h x))
    subst z
    have budget := (ok x tree).mp final
    unfold st at budget
    omega
  · intro room
    refine ⟨two, (sufficientIff p r s h _).mpr ?_, ?_⟩
    · intro x y eq
      exact Subtype.ext (((upper x risk).1.symm.trans eq).trans (upper y risk).1)
    · intro x
      refine ⟨st, reached p r s h x, (ok x two).mpr ?_⟩
      have enough := (upper x risk).2
      unfold st
      omega

/-- Log both tests at the single live input, and run the actual actuator
from that very same state. The log is passed out separately. -/
def recordAndAct (p : Pair) (r s : Nat) (h : Bool) (x : Input) :
    Option (ProcState × Mask) := do
  let st ← patch p (r+15) (s+5) h true
  let note := recordNow st (event x)
  let z ← execStep st (.actuate (event x))
  return (z, note)

theorem sameVisit (p : Pair) (r s : Nat) (h : Bool) (x : Input) :
    recordAndAct p r s h x = some (common p r s h, x.val) := by
  have note := observed p r s h x
  have run := reached p r s h x
  unfold recordAndAct
  unfold firstAct at run
  cases e : patch p (r+15) (s+5) h true with
  | none => simp [e] at note
  | some st =>
    simp only [e, Option.map_some, Option.some.injEq] at note
    rw [e] at run
    change execStep st (.actuate (event x)) = some (common p r s h) at run
    change (execStep st (.actuate (event x))).bind (fun z =>
      some (z, recordNow st (event x))) = _
    rw [run, note]
    rfl

/-- Reading both tests while the event is present needs no second visit.
No price for this extra access or writing the record is assigned here. -/
theorem nowIff (p : Pair) (r s : Nat) (h : Bool) :
    (∀ x : Input, ∃ st, recordAndAct p r s h x = some (st, x.val) ∧ Together st fourth) ↔
      27 + trialBill h ≤ r+29 ∧ 18 ≤ s+15 := by
  let st := common p r s h
  have ok : Together st fourth ↔ 9 ≤ st.reserve ∧ 4 ≤ st.stepsLeft := by
    have passes : ∀ t ∈ st.queue ++ [fourth], verifyPasses canonicalObserver t = true := by
      change ∀ t ∈ [fourth], _
      intro t mem
      rw [List.mem_singleton] at mem
      subst t
      rfl
    rw [togetherIff st fourth rfl passes]
    exact ⟨fun g => ⟨g.2.1, g.2.2⟩, fun g => ⟨show 0 < 4 by decide, g.1, g.2⟩⟩
  have bounds := commonData p r s h
  constructor
  · intro all
    obtain ⟨z, run, done⟩ := all left
    have eq : z = st := congrArg Prod.fst (Option.some.inj (run.symm.trans (sameVisit p r s h left)))
    subst z
    have budget := ok.mp done
    unfold st at budget
    omega
  · intro good x
    refine ⟨st, sameVisit p r s h x, ok.mpr ?_⟩
    unfold st
    omega

/-- The recorder can inspect the live input but hands on only one bit.
Any finite adaptive follow-up tree can be selected by that bit. -/
def oneBit (p : Pair) (r s : Nat) (h risk : Bool) :=
  ∃ (keep : Mask → Bool) (plan : Bool → Tree),
    ExactSummary (answer p r s h 1) (fun x => emitted (plan (keep x.val)) x) ∧
    ∀ x, ∃ st b, (recordAndAct p r s h x).map (fun z => (z.1, keep z.2)) = some (st,b) ∧
      completes risk x st (plan b)

theorem bitIff (p : Pair) (r s : Nat) (h risk : Bool) :
    oneBit p r s h risk ↔
      27 + trialBill h + miss risk ≤ r + 29 ∧ 19 ≤ s + 15 := by
  let st := common p r s h
  have bounds := commonData p r s h
  have ok (x : Input) (tree : Tree) := cost p r (s+1) h risk x tree st rfl rfl rfl
  constructor
  · rintro ⟨keep, plan, exact, works⟩
    have inj := (sufficientIff p r s h _).mp exact
    obtain ⟨x, y, ne, eq⟩ := collision (fun z => keep z.val)
    change keep x.val = keep y.val at eq
    have diff : emitted (plan (keep x.val)) x ≠ emitted (plan (keep x.val)) y := by
      intro bad
      apply ne
      apply inj
      simpa only [← eq] using bad
    obtain ⟨z, choice, fuel, time⟩ := pair risk x y _ diff
    have kept : keep z.val = keep x.val := by rcases choice with rfl | rfl; rfl; exact eq.symm
    obtain ⟨v, b, run, done⟩ := works z
    rw [sameVisit, Option.map_some, kept] at run
    obtain ⟨e, f⟩ := Prod.mk.inj (Option.some.inj run)
    subst v b
    have budget := (ok z _).mp done
    unfold st at budget
    omega
  · intro good
    let keep := fun names : Mask => decide (false ∈ names)
    have test (x : Input) : keep x.val = response x {true} := by
      exact decide_eq_decide.mpr (survivesOne x false).symm
    refine ⟨keep, finishTest, (sufficientIff p r s h _).mpr ?_, ?_⟩
    · intro x y eq
      simp only [test] at eq
      exact Subtype.ext (((upper x risk).1.symm.trans eq).trans (upper y risk).1)
    · intro x
      refine ⟨st, keep x.val, ?_, (ok x _).mpr ?_⟩
      · rw [sameVisit]; rfl
      · have bound : draw risk (response x {false}) ≤ miss risk := by
          cases risk <;> cases response x {false} <;> decide
        simp only [finishTest, bill, st]
        omega

/-- The costly profile that tests positive first and negative second.
Replay the fourth person's actual four operations after the last read.
At 39 the same investigation yields the correct record but blocks entry. -/
def replayFourth (r : Nat) : Option (Mask × Nat × Nat × Option (Act × Nat × Nat)) := do
  let st ← firstAct .zeroTwo r 5 false left
  let (z, msg) ← execute true left st two
  let last := (runOps z (accept fourth)).map fun done =>
    (done.lastAct, done.reserve, done.stepsLeft)
  return (msg, z.reserve, z.stepsLeft, last)

theorem turn :
    replayFourth 10 = some ({false}, 8, 4, none) ∧
    replayFourth 11 = some ({false}, 9, 4, some (.protect, 5, 0)) := by
  exact ⟨rfl, rfl⟩

#print axioms turn
#print axioms bitIff
#print axioms advance
#print axioms cost
#print axioms retestIff
#print axioms sameVisit
#print axioms nowIff

end Retest
