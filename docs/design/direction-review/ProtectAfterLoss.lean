import AfterLoss
import BeforeDelivery

/-!
After the same loss, must we recover the cause to keep the next admission
open? The two environments differ only in which of two signals is hazardous.
The next signal pattern is not known when the common preparation is made.
The verifier has retained the old samples. The preparation cannot use
a fresh sample labelled by the hidden cause.

The original processor only adds rules. Once all disagreements are covered
in both environments, any subsequent original commands interleaved with
any further visits leave the *entire* processor state identical. The hidden
hazard of a visit is supplied to actuation, not to the person choosing tests.
-/

namespace ProtectAfterLoss

open EncounterEntry PendingEntry AfterLoss

/-- All contacts actually used to compare the two causes have the same
observable input. Their public health reading is true. -/
def Visible (p : Pair) (z : ProcState) :=
  ∀ x, label z (scene p false x) = label z (scene p true x)

/-- Whichever of the two explanations holds, any one next pattern may
arrive. The original gate must still admit t after that action. -/
def Keeps (p : Pair) (z : ProcState) (t : Submission) :=
  ∀ h x, ∃ y, execStep z (.actuate (scene p h x)) = some y ∧ openGate y t = true

def Covers (p : Pair) (z : ProcState) :=
  ∀ x, (scene p false x).hazard ≠ (scene p true x).hazard →
    ∀ h, label z (scene p h x) = true

/-- Besides ordinary common commands, allow visits to either environment
with any chosen signals. The supplied hazard is not readable separately. -/
abbrev Request := Sum ProcOp Signals

def command (p : Pair) (h : Bool) : Request → ProcOp
  | .inl op => op
  | .inr x => .actuate (scene p h x)

def Silent (p : Pair) (z : ProcState) :=
  ∀ requests : List Request,
    runOps z (requests.map (command p false)) = runOps z (requests.map (command p true))

private theorem sameStep {p : Pair} {z : ProcState} (covered : Covers p z) (x : Signals) :
    execStep z (.actuate (scene p false x)) = execStep z (.actuate (scene p true x)) := by
  by_cases eq : (scene p false x).hazard = (scene p true x).hazard
  · have same : scene p false x = scene p true x := congrArg (fun b => World.mk true b x) eq
    rw [same]
  have protect (h : Bool) : policyAct z (scene p h x) = .protect := by
    change (match label z (scene p h x) with | true => Act.protect | false => Act.normalOp) = _
    rw [covered x eq h]
  simp only [execStep, protect, actDraw]

/-- A single use of the original monotonicity theorem propagates coverage
past any successful old command. This includes checks and later additions. -/
theorem permanent {p : Pair} {z : ProcState} (covered : Covers p z) : Silent p z := by
  intro requests
  induction requests generalizing z with
  | nil => rfl
  | cons req tail ih =>
    have same : execStep z (command p false req) = execStep z (command p true req) := by
      cases req with
      | inl => rfl
      | inr x => exact sameStep covered x
    simp only [List.map_cons, runOps, same]
    cases step : execStep z (command p true req) with
    | none => rfl
    | some y =>
      have reach : ReachableProc z [command p true req] y := .cons step (.nil _)
      exact ih (fun x e h => (reachable_preserves_phase_and_installed_mono reach).2
        _ (covered x e h))

/-- If an action remains, a single contact already separates every case
not covered: different actions or a different cumulative bill. -/
theorem silentIff {p : Pair} {z : ProcState} (time : 1 ≤ z.stepsLeft) :
    Silent p z ↔ Covers p z := by
  refine ⟨?_, permanent⟩
  intro silent x diff h
  have eq := silent [.inr x]
  have t := (natLeBool_true_iff _ _).2 time
  have evidence := congrArg (Option.map (fun r => (r.lastAct, r.drawTotal))) eq
  simp only [List.map_cons, List.map_nil, command, runOps, execStep, t, Option.map,
    Option.some.injEq, Prod.mk.injEq, policyAct] at evidence
  have pub (b : Bool) : publicRead (scene p b x) = true := rfl
  simp only [pub] at evidence
  unfold label
  cases i : matchesInstalled z.installed (scene p false x) <;>
    cases j : matchesInstalled z.installed (scene p true x) <;>
    cases a : (scene p false x).hazard <;> cases b : (scene p true x).hazard <;>
    simp [i, j, a, b, actDraw] at evidence diff <;> cases h <;> assumption

private theorem budget {p : Pair} {z : ProcState} {t : Submission}
    (keep : Keeps p z t) (h : Bool) (x : Signals) :
    9 + actDraw (scene p h x) (policyAct z (scene p h x)) ≤ z.reserve ∧
      5 ≤ z.stepsLeft := by
  obtain ⟨y, act, gate⟩ := keep h x
  cases time : natLeBool 1 z.stepsLeft <;>
    simp only [execStep, time, reduceCtorEq, Option.some.injEq] at act
  subst y
  obtain ⟨_, fuel, left⟩ := openGate_components gate
  simp only [reserveFloor] at fuel
  change 2 * z.queue.length + 4 ≤ z.stepsLeft - 1 at left
  omega

private theorem forced {p : Pair} {z : ProcState} {t : Submission}
    (keep : Keeps p z t) (low : z.reserve < 15) (x : Signals) (h : Bool)
    (danger : (scene p h x).hazard = true) : label z (scene p h x) = true := by
  have price := (budget keep h x).1
  have pub : publicRead (scene p h x) = true := rfl
  unfold label
  cases obs : matchesInstalled z.installed (scene p h x) with
  | true => rfl
  | false =>
    simp only [policyAct, pub, obs, actDraw, danger] at price
    omega

/-- A budget restriction on the very next admission precludes learning by
*any* later sequence, even when the reader gets the whole resulting state. -/
theorem locked {p : Pair} {z : ProcState} {t : Submission}
    (visible : Visible p z) (keep : Keeps p z t) (low : z.reserve < 15) :
    Silent p z := by
  apply permanent
  intro x diff h
  cases d : (scene p false x).hazard with
  | true =>
    have a := forced keep low x false d
    cases h
    · exact a
    · exact (visible x).symm.trans a
  | false =>
    have e : (scene p true x).hazard = true := by
      cases e : (scene p true x).hazard
      · exact absurd (d.trans e.symm) diff
      · rfl
    have a := forced keep low x true e
    cases h
    · exact (visible x).trans a
    · exact a


/-- No rule can be added in fewer than three commands from the empty queue
and empty pending slot. This counts the actual commands, not a memory fee. -/
private theorem firstTwo {s z : ProcState} {ops : List ProcOp}
    (run : runOps s ops = some z) (empty : s.queue = []) (free : s.pending = none)
    (short : ops.length < 3) : z.installed = s.installed := by
  have one {a b : ProcState} {op : ProcOp} (e : execStep a op = some b)
      (f : a.pending = none) :
      b.installed = a.installed ∧ (a.queue = [] → b.pending = none) := by
    cases op with
    | submit t =>
      cases g : openGate a t <;> simp only [execStep, g, reduceCtorEq, Option.some.injEq] at e
      subst b
      exact ⟨rfl, fun _ => f⟩
    | actuate w =>
      cases t : natLeBool 1 a.stepsLeft <;>
        simp only [execStep, t, reduceCtorEq, Option.some.injEq] at e
      subst b
      exact ⟨rfl, fun _ => f⟩
    | applyRevision d =>
      cases r : natLeBool 1 a.reserve <;> simp only [execStep, r, reduceCtorEq] at e
      cases t : natLeBool 1 a.stepsLeft <;> simp only [t, reduceCtorEq, Option.some.injEq] at e
      subst b
      cases d <;> simp [f]
    | verifyHead o =>
      cases r : natLeBool 1 a.reserve <;> simp only [execStep, r, reduceCtorEq] at e
      cases t : natLeBool 1 a.stepsLeft <;> simp only [t, reduceCtorEq] at e
      cases q : a.queue with
      | nil => simp [q] at e
      | cons u vs =>
        cases ok : verifyPasses o u <;> simp only [q, ok, Option.some.injEq] at e <;>
          subst b <;> simp
  have reach := runOps_implies_reachable run
  cases reach with
  | nil => rfl
  | cons step rest =>
    have first := one step free
    cases rest with
    | nil => exact first.1
    | cons second remaining =>
      cases remaining with
      | nil => exact (one second (first.2 empty)).1.trans first.1
      | cons => simp at short; omega

/-- No extra observation has arrived before the first unknown pattern.
The common preparation may run any old commands and use the known pair.
It must not select actions by directly reading an unseen hazard. -/
def Ready (p : Pair) (r s : Nat) (t : Submission) (z : ProcState) :=
  (∃ ops, runOps (lost r s) ops = some z) ∧ Visible p z ∧ Keeps p z t

private theorem lower {p : Pair} {r s : Nat} {t : Submission} {z : ProcState}
    (ok : Ready p r s t z) :
    (15 ≤ r ∧ 4 ≤ s) ∨ (13 ≤ r ∧ 7 ≤ s ∧ Silent p z) := by
  obtain ⟨⟨ops, run⟩, visible, keep⟩ := ok
  obtain ⟨fuel, time⟩ := BeforeDelivery.costs run
  change z.reserve ≤ r - ops.length at fuel
  change z.stepsLeft ≤ s + 1 - ops.length at time
  have bill := budget keep false (alone p.left)
  by_cases enough : 15 ≤ z.reserve
  · exact .inl (by omega)
  have low := Nat.lt_of_not_ge enough
  have risk : (scene p false (alone p.left)).hazard = true := by cases p <;> rfl
  have protect := forced keep low _ _ risk
  have charge : 1 ≤ actDraw (scene p false (alone p.left))
      (policyAct z (scene p false (alone p.left))) := by
    cases policyAct z (scene p false (alone p.left)) <;> simp [actDraw, risk]
  have work : 3 ≤ ops.length := by
    apply Nat.le_of_not_gt
    intro short
    unfold label at protect
    rw [firstTwo run rfl rfl short] at protect
    cases p <;> exact Bool.noConfusion protect
  exact .inr ⟨by omega, by omega, locked visible keep low⟩

/-- Reuse the retained safe and costly encounters. Fire when *any*
candidate consistent with both bills lights. No h or new probe. -/
def shelter (p : Pair) (r s : Nat) : Submission :=
  ⟨3, fun w => (candidates p r s).any w.channels, worldSafeBase, incident p⟩

def admit (t : Submission) : List ProcOp :=
  [.submit t, .verifyHead canonicalObserver, .applyRevision true]

def equipped (r s : Nat) (t : Submission) : ProcState :=
  { lost (r + 13) (s + 7) with
    installed := [install t, install entrant2Sub]
    reserve := r + 10, stepsLeft := s + 5, drawTotal := 17 }

def coveredState (p : Pair) (r s : Nat) := equipped r s (shelter p (r+13) (s+7))

private theorem unionRule (p : Pair) (r s : Nat) (w : World) :
    label (coveredState p r s) w =
      (w.channels p.left || w.channels p.right || w.channels 1) := by
  have hit : (shelter p (r+13) (s+7)).query (incident p) = true := by cases p <;> rfl
  have query : (shelter p (r+13) (s+7)).query w = (w.channels p.left || w.channels p.right) := by
    change (candidates p _ _).any w.channels = _
    rw [(question p _ _).1]
    simp
  change matchesInstalled [⟨(shelter p (r+13) (s+7)).query,
    (shelter p (r+13) (s+7)).query (incident p)⟩, install entrant2Sub] w = _
  rw [matchesInstalled]
  dsimp only
  rw [hit, query]
  cases a : w.channels p.left <;> cases b : w.channels p.right <;>
    cases c : w.channels 1 <;> simp [matchesInstalled, install, entrant2Sub, worldRisk2, boolEq, c]

private theorem oneUnit (p : Pair) (r s : Nat) (h : Bool) (x : Signals) :
    actDraw (scene p h x) (policyAct (coveredState p r s) (scene p h x)) = 1 := by
  change actDraw _ (match label (coveredState p r s) (scene p h x) with
    | true => Act.protect | false => Act.normalOp) = 1
  rw [unionRule]
  cases h <;> cases a : x p.left <;> cases b : x p.right <;> cases c : x 1 <;>
    simp [scene, cause, actDraw, a, b, c]

theorem shelterWorks (p : Pair) (r s : Nat) (t : Submission) :
    Ready p (r+13) (s+7) t (coveredState p r s) ∧ Silent p (coveredState p r s) := by
  have vis : Visible p (coveredState p r s) := by
    intro x
    rw [unionRule, unionRule]
    rfl
  have keep : Keeps p (coveredState p r s) t := by
    intro h x
    simp only [execStep, oneUnit]
    exact ⟨_, rfl, rfl⟩
  refine ⟨⟨⟨admit (shelter p (r+13) (s+7)), ?_⟩, vis, keep⟩, ?_⟩
  · cases p <;> rfl
  apply permanent
  intro x diff b
  rw [unionRule]
  cases a : x p.left <;> cases c : x p.right <;> cases d : x 1 <;>
    simp [scene, cause, a, c, d] at diff ⊢


private theorem raw (p : Pair) (r s : Nat) (t : Submission) (fuel : 15 ≤ r) (time : 4 ≤ s) :
    Ready p r s t (lost r s) ∧ ¬ Silent p (lost r s) := by
  refine ⟨⟨⟨[], rfl⟩, fun _ => rfl, ?_⟩, ?_⟩
  · intro h x
    refine ⟨_, trial p r s h x, (price _ _ _ _ _ _).2 ⟨?_, time⟩⟩
    have small : charge p h x ≤ 6 := by
      unfold charge
      cases policyAct (lost 0 0) (scene p h x) <;> cases d : (scene p h x).hazard <;> simp [actDraw, d]
    omega
  · intro silent
    have hidden := (silentIff (p := p) (z := lost r s) (Nat.succ_pos s)).1 silent
    have diff : (scene p false (alone p.left)).hazard ≠
        (scene p true (alone p.left)).hazard := by
      cases p <;> exact fun e => Bool.noConfusion e
    have blocked := hidden _ diff false
    cases p <;> exact Bool.noConfusion blocked

/-- Either the processor can face the full six-unit loss, or it has
time to install a rule covering both alternatives first. -/
theorem entryIff (p : Pair) (r s : Nat) (t : Submission) :
    (∃ z, Ready p r s t z) ↔ (15 ≤ r ∧ 4 ≤ s) ∨ (13 ≤ r ∧ 7 ≤ s) := by
  constructor
  · rintro ⟨z, ok⟩
    rcases lower ok with cash | ⟨a, b, _⟩
    · exact .inl cash
    · exact .inr ⟨a, b⟩
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact ⟨_, (raw p r s t a b).1⟩
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le a
      obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le b
      rw [Nat.add_comm 13, Nat.add_comm 7]
      exact ⟨_, (shelterWorks p r' s' t).1⟩

/-- For arbitrary common preparations and arbitrary future tests, keeping
both possibilities is exactly as expensive as the earlier single selected
probe. Its result suffices to recover the old policy on every input. -/
theorem learnIff (p : Pair) (r s : Nat) (t : Submission) :
    (∃ z, Ready p r s t z ∧ ¬ Silent p z) ↔
      ∃ x, enough p x ∧ ∀ h, openGate (visited p r s h x) t = true := by
  rw [sharp]
  constructor
  · rintro ⟨z, ok, distinguish⟩
    rcases lower ok with ⟨a,b⟩ | ⟨_, _, same⟩
    · omega
    · exact absurd same distinguish
  · rintro ⟨a,b⟩
    exact ⟨_, raw p r s t (by omega) (by omega)⟩

/-- The extra region in the original coordinates is nonempty. Every
admissible preparation there hides the distinction, even if the reader
does not use the particular rule above. -/
theorem forcedWindow (p : Pair) (r s : Nat) (t : Submission) :
    ((∃ z, Ready p r s t z) ∧ ∀ z, Ready p r s t z → Silent p z) ↔
      27 ≤ r + 14 ∧ r + 14 < 29 ∧ 17 ≤ s + 10 := by
  rw [entryIff]
  constructor
  · rintro ⟨ok, all⟩
    have low : ¬ (15 ≤ r ∧ 4 ≤ s) := fun ⟨a,b⟩ =>
      (raw p r s t a b).2 (all _ (raw p r s t a b).1)
    omega
  · rintro ⟨lo, hi, time⟩
    refine ⟨by omega, fun z ok => ?_⟩
    rcases lower ok with ⟨a,_⟩ | ⟨_, _, blind⟩
    · omega
    · exact blind


/-- The old verifier permits the query to inspect the true hazard. This
would trivially evade the tradeoff: both bills are one but actions differ. -/
def oracle (p : Pair) : Submission := ⟨3, World.hazard, worldSafeBase, incident p⟩

theorem oracleControl (p : Pair) (t : Submission) :
    let a := equipped 0 0 (oracle p)
    runOps (lost 13 7) (admit (oracle p)) = some a ∧
    Keeps p a t ∧ ¬ Visible p a ∧ ¬ Silent p a := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h x
    have unit : actDraw (scene p h x) (policyAct (equipped 0 0 (oracle p)) (scene p h x)) = 1 := by
      cases d : (scene p h x).hazard
      · cases policyAct (equipped 0 0 (oracle p)) (scene p h x) <;> simp [actDraw, d]
      · have hit : matchesInstalled (equipped 0 0 (oracle p)).installed (scene p h x) = true :=
          matchesInstalled_cons_hit _ _ _ d
        have pub : publicRead (scene p h x) = true := rfl
        simp only [policyAct, pub, hit]
        rfl
    simp only [execStep, unit]
    exact ⟨_, rfl, rfl⟩
  · intro vis
    have v := vis (alone p.left)
    cases p <;> exact Bool.noConfusion v
  · intro silent
    have v := congrArg (Option.map ProcState.lastAct) (silent [.inr (alone p.left)])
    cases p <;> change some Act.protect = some Act.normalOp at v <;> cases v

/-- A new hazard outside the old law is used only *after* admission.
No old sample could establish its occurrence. On the preceding pattern
the shelter falsely protects one of the two worlds, at no extra charge. -/
def fourth : Submission := ⟨4, fun w => w.channels 4, worldSafeBase, unexpected⟩

theorem newVoice (p : Pair) (h : Bool) :
    let z := coveredState p 0 0
    (scene p true (alone p.left)).hazard = false ∧
    policyAct z (scene p true (alone p.left)) = .protect ∧
    policyAct z unexpected = .normalOp ∧
    (runOps (lost 13 7) (admit (shelter p 13 7) ++
        (.actuate (scene p h (alone p.left)) :: accept fourth))).map
      (fun y => (y.lastAct, y.reserve, y.stepsLeft)) = some (.protect, reserveFloor, 0) ∧
    (runOps (lost 13 7) [.actuate (scene p false (alone p.left)), .submit fourth]) = none := by
  cases p <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A countercheck at the earlier 24/14 budget. Even charging one safe
visit, the union rule always protects on the selected new danger. It
also protects on a matched safe visit on which the intact policy would
not protect. Scoring only the danger cannot test exact recovery. -/
theorem dangerOnly (p : Pair) (h : Bool) :
    let prepare := ProcOp.actuate worldSafeBase :: admit (shelter p 10 4)
    let safe := scene p h (newRisk p (!h)).channels
    let result := fun w => (runOps (lost 10 4) (prepare ++ [.actuate w])).map
      (fun z => (z.lastAct, z.reserve, z.stepsLeft))
    result (newRisk p h) = some (.protect, reserveFloor, 0) ∧
    safe.hazard = false ∧ policyAct (intact p h) safe = .normalOp ∧
    result safe = some (.protect, reserveFloor, 0) := by
  cases p <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Change timing alone at the lower corner. If one bit of the next
pattern is available free *before* preparation, protect the active
candidate if there is one. Its rival can still be tested after this
visit. Exercising that option costs the entry that was just saved. -/
def single (p : Pair) (b : Bool) : Submission :=
  ⟨3, fun w => w.channels (cause p b), worldSafeBase, incident p⟩

theorem earlyBit (p : Pair) (x : Signals) (t : Submission) :
    let b := !(x p.left)
    let chosen := single p b
    let a := equipped 0 0 chosen
    let test := alone (cause p (!b))
    let read := fun z => (ProcState.reserve z, openGate z t)
    runOps (lost 13 7) (admit chosen) = some a ∧ Visible p a ∧
      ∃ z, (∀ h, execStep a (.actuate (scene p h x)) = some z) ∧
        openGate z t = true ∧
        (execStep z (.actuate (scene p b test))).map read = some (8, false) ∧
        (execStep z (.actuate (scene p (!b) test))).map read = some (3, false) := by
  let b := !(x p.left)
  let a := equipped 0 0 (single p b)
  have applyPaid : runOps (lost 13 7) (admit (single p b)) = some a := by
    unfold a
    cases b <;> cases p <;> rfl
  have hit : (single p b).query (incident p) = true := by
    cases b <;> cases p <;> rfl
  have unit (h : Bool) : actDraw (scene p h x) (policyAct a (scene p h x)) = 1 := by
    change actDraw (scene p h x) (match matchesInstalled
        [⟨(single p b).query, (single p b).query (incident p)⟩, install entrant2Sub]
        (scene p h x) with | true => Act.protect | false => Act.normalOp) = 1
    rw [hit]
    cases h <;> cases l : x p.left <;> cases r : x p.right <;> cases j : x 1 <;>
      simp [matchesInstalled, single, b, cause, scene, actDraw, boolEq, install,
        entrant2Sub, worldRisk2, l, r, j]
  let z := { a with
    lastAct := policyAct a (scene p false x), reserve := 9, stepsLeft := 4, drawTotal := 18 }
  refine ⟨applyPaid, ?_, z, ?_, rfl, ?_⟩
  · intro y
    rfl
  · intro h
    change execStep a (.actuate (scene p h x)) = some z
    simp only [execStep, unit]
    rfl
  · change (execStep z (.actuate (scene p b (alone (cause p (!b)))))).map _ = _ ∧
        (execStep z (.actuate (scene p (!b) (alone (cause p (!b)))))).map _ = _
    unfold z a
    cases b <;> cases p <;> exact ⟨rfl, rfl⟩

#print axioms permanent
#print axioms silentIff
#print axioms locked
#print axioms shelterWorks
#print axioms entryIff
#print axioms learnIff
#print axioms forcedWindow
#print axioms oracleControl
#print axioms newVoice
#print axioms dangerOnly
#print axioms earlyBit
end ProtectAfterLoss
