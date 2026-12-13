import PendingEntry

/-!
A named objection *before* installation. There is no removal command in
EncounterEntry. Use only its original operations. The new input is a notice
arriving after the second check, with an external convention about whose
submission may be installed. The tag is assumed reliable for that purpose.
-/

namespace BeforeDelivery

open EncounterEntry EntryRecord Dao.Core.Observation

def signed (q : Question) (tag : Nat) : Submission :=
  { EntryRecord.submit q with entrantTag := tag }

def four (q : Question) (tag : Nat) : List ProcOp :=
  [.submit entrant1Sub, .verifyHead canonicalObserver, .applyRevision true,
   .submit (signed q tag)]

def queued (r s : Nat) (q : Question) (tag : Nat) : ProcState :=
  { start r s with
    installed := [PendingEntry.install entrant1Sub]
    queue := [signed q tag], reserve := r + 8, stepsLeft := s + 3, drawTotal := 4 }

def checked (r s : Nat) (q : Question) : ProcState :=
  { start r s with
    installed := [PendingEntry.install entrant1Sub]
    pending := some ⟨q.ask, true⟩
    reserve := r + 7, stepsLeft := s + 2, drawTotal := 5 }

/-- The last place in the original state where a reader can copy the
tag. All states after step five coincide for fixed r, s and q. -/
theorem erasure (r s : Nat) (q : Question) (tag : Nat) :
    runOps (start r s) (four q tag) = some (queued r s q tag) ∧
    (queued r s q tag).queue.head?.map Submission.entrantTag = some tag ∧
    execStep (queued r s q tag) (.verifyHead canonicalObserver) = some (checked r s q) := by
  refine ⟨rfl, rfl, ?_⟩
  have ok : verifyPasses canonicalObserver (signed q tag) = true :=
    congrArg (fun x => x.2.2.2) (history q)
  let z := { checked r s q with pending := some ⟨q.ask, q.ask worldRisk2⟩ }
  change (match verifyPasses canonicalObserver (signed q tag) with
    | true => some z
    | false => some { z with pending := none, rejectedCount := 1 }) = _
  rw [ok]
  unfold z
  rw [q.second]
  rfl

/-- An order to install, an order to clear without installing, and the
weaker requirement not to install through the handoff. -/
inductive Handling where
  | install
  | clear
  | withhold

open Handling

def rules (k : Handling) (q : Question) : List InstalledRule :=
  match k with
  | .install => [⟨q.ask, true⟩, PendingEntry.install entrant1Sub]
  | _ => [PendingEntry.install entrant1Sub]

def extra : Handling → Nat
  | .withhold => 0
  | _ => 1

/-- The danger is encountered before the next admission. Allow arbitrary
original commands before the encounter and between it and the handoff.
Both cuts must have the requested rule list. Only the weaker contract
allows a pending report on handoff. No fee for a notice or a private note
is assumed. The old gate does not itself check either contract. -/
def AtGate (r s : Nat) (q : Question) (w : Risk) (next : Submission) (k : Handling)
    (z : ProcState) :=
  ∃ (before after : List ProcOp) (a b : ProcState),
    runOps (checked r s q) before = some a ∧ a.installed = rules k q ∧
    execStep a (.actuate w.world) = some b ∧
    runOps b after = some z ∧ z.installed = rules k q ∧
    (extra k = 1 → z.pending = none) ∧ openGate z next = true

def Possible (r s : Nat) (q : Question) (w : Risk) (next : Submission) (k : Handling) :=
  ∃ z, AtGate r s q w next k z

private theorem spend {x y : ProcState} {op : ProcOp} (h : execStep x op = some y) :
    y.reserve ≤ x.reserve - 1 ∧ y.stepsLeft ≤ x.stepsLeft - 1 := by
  have cost (w : World) : 1 ≤ actDraw w (policyAct x w) := by
    cases policyAct x w <;> cases v : w.hazard <;> simp [actDraw, v]
  cases op with
  | actuate w =>
    cases t : natLeBool 1 x.stepsLeft <;>
      simp only [execStep, t, reduceCtorEq, Option.some.injEq] at h
    subst y
    exact ⟨Nat.sub_le_sub_left (cost w) _, Nat.le_refl _⟩
  | submit sub =>
    cases g : openGate x sub <;> simp only [execStep, g, reduceCtorEq, Option.some.injEq] at h
    subst y
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | verifyHead obs =>
    cases r : natLeBool 1 x.reserve <;> simp only [execStep, r, reduceCtorEq] at h
    cases t : natLeBool 1 x.stepsLeft <;> simp only [t, reduceCtorEq] at h
    cases e : x.queue with
    | nil => simp [e] at h
    | cons a l =>
      cases v : verifyPasses obs a <;> simp only [e, v, Option.some.injEq] at h <;>
        subst y <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | applyRevision d =>
    cases r : natLeBool 1 x.reserve <;> simp only [execStep, r, reduceCtorEq] at h
    cases t : natLeBool 1 x.stepsLeft <;> simp only [t, reduceCtorEq, Option.some.injEq] at h
    subst y
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem costs {x z : ProcState} {ops : List ProcOp} (h : runOps x ops = some z) :
    z.reserve ≤ x.reserve - ops.length ∧ z.stepsLeft ≤ x.stepsLeft - ops.length := by
  have path := runOps_implies_reachable h
  clear h
  induction path with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons step _ ih =>
    have first := spend step
    simp only [List.length_cons]
    omega

def draw (q : Question) (w : Risk) : Handling → Nat
  | .install => if q.ask w.world then 1 else 6
  | _ => 6

private theorem actual (k : Handling) (q : Question) (w : Risk) (a : ProcState)
    (arr : a.installed = rules k q) :
    actDraw w.world (policyAct a w.world) = draw q w k := by
  unfold policyAct
  rw [w.publicOK, arr]
  cases k <;> cases h : q.ask w.world <;>
    simp [rules, PendingEntry.install, entrant1Sub, matchesInstalled, boolEq, worldRisk1, w.missed,
      h, w.hazard, actDraw, draw]

/-- Charge the actual action. Clearing the pending position requires
at least one other operation, on either side of the action. -/
private theorem lower (r s : Nat) (q : Question) (w : Risk) (next : Submission)
    (k : Handling) (z : ProcState) (h : AtGate r s q w next k z) :
    (9 + draw q w k + extra k ≤ r + 7 ∧ 5 + extra k ≤ s + 2) ∧
    ((10 + draw q w k ≤ r + 7 ∧ 6 ≤ s + 2) ∨ z.pending = some ⟨q.ask, true⟩) := by
  obtain ⟨before, after, a, b, run, arr, act, rest, _, clear, gate⟩ := h
  obtain ⟨_, money, time⟩ := openGate_components gate
  unfold reserveFloor at money
  have paid : 1 ≤ before.length + after.length ∨ z.pending = some ⟨q.ask, true⟩ := by
    cases before with
    | cons => exact .inl (by simp; omega)
    | nil =>
      cases after with
      | cons => exact .inl (by simp)
      | nil =>
        change some (checked r s q) = some a at run
        change some b = some z at rest
        cases run
        cases rest
        cases t : natLeBool 1 (checked r s q).stepsLeft <;>
          simp only [execStep, t, reduceCtorEq, Option.some.injEq] at act
        cases act
        exact .inr rfl
  obtain ⟨ar, atime⟩ := costs run
  obtain ⟨zr, ztime⟩ := costs rest
  change a.reserve ≤ r + 7 - before.length at ar
  change a.stepsLeft ≤ s + 2 - before.length at atime
  cases t : natLeBool 1 a.stepsLeft <;>
    simp only [execStep, t, reduceCtorEq, Option.some.injEq] at act
  subst b
  simp only [actual k q w a arr] at zr
  change z.stepsLeft ≤ a.stepsLeft - 1 - after.length at ztime
  rcases paid with cost | same
  · have : extra k ≤ 1 := by cases k <;> decide
    exact ⟨by omega, .inl (by omega)⟩
  · have : extra k = 0 := by
      cases k with
      | withhold => rfl
      | _ => cases same.symm.trans (clear rfl)
    exact ⟨by omega, .inr same⟩

def plan : Handling → List ProcOp
  | .install => [.applyRevision true]
  | .clear => [.applyRevision false]
  | .withhold => []

def prepared (r s : Nat) (q : Question) (k : Handling) : ProcState :=
  { checked r s q with
    installed := rules k q
    pending := if extra k = 1 then none else some ⟨q.ask, true⟩
    reserve := r + 7 - extra k
    stepsLeft := s + 2 - extra k
    drawTotal := 5 + extra k }

private theorem prepare (r s : Nat) (q : Question) (k : Handling) :
    runOps (checked r s q) (plan k) = some (prepared r s q k) := by
  cases k <;> rfl

/-- For the upper bound, no intervening actions after the encounter
are needed. Tightness is uniform in the second rule and missed hazard. -/
theorem possibleIff (r s : Nat) (q : Question) (w : Risk) (next : Submission)
    (k : Handling) :
    Possible r s q w next k ↔ 9 + draw q w k + extra k ≤ r + 7 ∧ 5 + extra k ≤ s + 2 := by
  refine ⟨fun ⟨z, h⟩ => (lower r s q w next k z h).1, ?_⟩
  rintro ⟨money, time⟩
  let a := prepared r s q k
  let b := { a with
    reserve := a.reserve - draw q w k
    stepsLeft := a.stepsLeft - 1
    drawTotal := a.drawTotal + draw q w k
    lastAct := policyAct a w.world }
  have t : natLeBool 1 a.stepsLeft = true := by
    apply (natLeBool_true_iff _ _).2
    change 1 ≤ s + 2 - extra k
    omega
  refine ⟨b, plan k, [], a, b, prepare r s q k, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [execStep, t, actual k q w a rfl]
    rfl
  · intro h
    change (if extra k = 1 then (none : Option VerifiedReport) else some ⟨q.ask, true⟩) = none
    rw [if_pos h]
  · have res : 9 ≤ b.reserve := by
      change 9 ≤ r + 7 - extra k - draw q w k
      omega
    have steps : 4 ≤ b.stepsLeft := by
      change 4 ≤ s + 2 - extra k - 1
      omega
    change (true && natLeBool 9 b.reserve && natLeBool 4 b.stepsLeft) = true
    rw [(natLeBool_true_iff _ _).2 res, (natLeBool_true_iff _ _).2 steps]
    rfl

/-- The installation case recovers the original path's admission
criterion even with arbitrary extra operations. -/
theorem originalIff (r s : Nat) (q : Question) (w : Risk) (next : Submission) :
    Possible r s q w next .install ↔ admits r s next w q := by
  rw [possibleIff, EntryRecord.gate]
  cases h : q.ask w.world <;> simp [extra, draw, h] <;> omega

theorem refusal (r s : Nat) (q : Question) (w : Risk) (next : Submission) :
    (Possible r s q w next .clear ↔ 9 ≤ r ∧ 4 ≤ s) ∧
    (Possible r s q w next .withhold ↔ 8 ≤ r ∧ 3 ≤ s) := by
  simp only [possibleIff, extra, draw]
  omega


/-- Exactly in the additional window obtained by withholding instead of
clearing, *every* successful handoff still permits installing this very
report with the next original command. No guessing which report survived. -/
theorem exposed {r s : Nat} {q : Question} {w : Risk} {next : Submission}
    {z : ProcState} (handoff : AtGate r s q w next .withhold z)
    (tight : r < 9 ∨ s < 4) :
    z.pending = some ⟨q.ask, true⟩ ∧
    (execStep z (.applyRevision true)).map ProcState.installed = some (rules .install q) := by
  have pend := (lower _ _ _ _ _ _ _ handoff).2.resolve_left (by simp only [draw]; omega)
  obtain ⟨_, _, _, _, _, _, _, _, arr, _, gate⟩ := handoff
  obtain ⟨_, money, time⟩ := openGate_components gate
  have enough := (natLeBool_true_iff 1 z.reserve).2 (by omega)
  have left := (natLeBool_true_iff 1 z.stepsLeft).2 (by omega)
  refine ⟨pend, ?_⟩
  simp only [execStep, enough, left, pend, arr]
  rfl


/-- A notice can name any tag authorized by the given convention.
If it names the current submitter the question has answer V, else A.
For example take V and A to be the two corresponding Possible claims. -/
def outcome (mayName : Nat → Prop) (V A : Prop)
    (notice : {i // mayName i}) (tag : Nat) : Prop :=
  if notice.val = tag then V else A

/-- For an instruction take V = False, A = True. For a prediction the
two branches can coincide, even when the instructions must differ.
Restricting who can object may allow other authors to share a receipt. -/
theorem receiptIff {X : Type} (mayName : Nat → Prop) (V A : Prop) (record : Nat → X) :
    ExactSummary (outcome mayName V A) record ↔
      (V ↔ A) ∨ ∀ i j, record i = record j → mayName i → i = j := by
  refine (exactSummaryIffFibers _ _).trans ?_
  constructor
  · intro h
    by_cases same : V ↔ A
    · exact .inl same
    refine .inr (fun i j eq hi => ?_)
    by_cases ij : i = j
    · exact ij
    have both := h i j eq ⟨i, hi⟩
    simp only [outcome, if_neg ij] at both
    exact absurd both same
  · rintro (same | separates) i j eq ⟨n, hn⟩
    · unfold outcome
      split <;> split <;> first | exact Iff.rfl | exact same | exact same.symm
    · by_cases ij : i = j
      · rw [ij]
      have ni : n ≠ i := fun e => ij (separates i j eq (e ▸ hn))
      have nj : n ≠ j := fun e => ij (separates j i eq.symm (e ▸ hn)).symm
      simp only [outcome, if_neg ni, if_neg nj, iff_self]

def second : Risk := ⟨worldRisk2, rfl, rfl, rfl⟩

/-- Even a complete copy of the post-check state fails for a single
permitted name. A single comparison made in the queue suffices. -/
theorem oneName (r s : Nat) (q : Question) (name : Nat) :
    let ask := outcome (· = name) False True
    (¬ ExactSummary ask (fun _ => checked r s q)) ∧
    ExactSummary ask (fun i => ((queued r s q i).queue.head?.map Submission.entrantTag
      == some name)) := by
  dsimp only
  constructor
  · intro h
    rcases (receiptIff _ _ _ _).mp h with bad | sep
    · exact bad.mpr trivial
    · exact (Nat.ne_of_lt (Nat.lt_succ_self name)) (sep name (name + 1) rfl rfl)
  · apply (receiptIff _ _ _ _).mpr
    right
    rintro i j eq hi
    subst i
    change ((some name == some name) = (some j == some name)) at eq
    exact (Option.some.inj (eq_of_beq (eq.symm.trans (beq_self_eq_true _)))).symm

/-- If the notice must result in an empty pending slot, loss of identity
changes the *admission prediction* exactly in the old resource window and
only when the second rule would really have fired. -/
theorem namedWindow (r s : Nat) (q : Question) (w : Risk) (next : Submission) (name : Nat) :
    (¬ ExactSummary (outcome (· = name) (Possible r s q w next .clear)
      (Possible r s q w next .install)) (fun _ => checked r s q)) ↔
      q.ask w.world = true ∧ 4 ≤ r ∧ r < 9 ∧ 4 ≤ s := by
  rw [receiptIff]
  have no : ¬ (∀ i j : Nat, checked r s q = checked r s q → i = name → i = j) :=
    fun h => Nat.ne_of_lt (Nat.lt_succ_self name) (h name (name + 1) rfl rfl)
  rw [or_iff_left no, originalIff, EntryRecord.gate, (refusal r s q w next).1]
  cases h : q.ask w.world <;> simp <;> omega

/-- With enough time and a tight reserve, only installing admits
the third party. With more reserve but one fewer step, withholding can admit them even
when protection and clean refusal both fail to do so. -/
theorem reversal :
    let ok := fun r s => Possible r s original second later
    ok 5 4 .install ∧ ¬ ok 5 4 .withhold ∧ ¬ ok 5 4 .clear ∧
    ¬ ok 8 3 .install ∧ ok 8 3 .withhold ∧ ¬ ok 8 3 .clear := by
  simp only [possibleIff]
  decide

/-- Check the consequential branch through the third party's actual
protection. The queue stays empty until the encounter is over. -/
def handoff : ProcState :=
  { checked 8 3 original with
    lastAct := .normalOp, drawTotal := 11, reserve := 9, stepsLeft := 4 }

theorem nextPerson :
    execStep (checked 8 3 original) (.actuate worldRisk2) = some handoff ∧
    AtGate 8 3 original second later .withhold handoff ∧
    ¬ PendingEntry.Together handoff later ∧
    (runOps handoff [.submit later, .applyRevision true]).map ProcState.installed =
      some (rules .install original) ∧
    (runOps handoff [.submit later, .verifyHead canonicalObserver,
      .applyRevision true, .actuate later.probeRisk]).map
        (fun z => (z.installed, z.pending, z.lastAct, z.reserve, z.stepsLeft)) =
      some ([PendingEntry.install later, PendingEntry.install entrant1Sub],
        none, .protect, reserveFloor, 0) := by
  refine ⟨rfl, ⟨[], [], _, _, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩, ?_, rfl, rfl⟩
  · intro h
    cases h
  · intro h
    exact (by decide : ¬ 5 ≤ 4) (PendingEntry.necessary h).2.2

#print axioms erasure
#print axioms possibleIff
#print axioms originalIff
#print axioms refusal
#print axioms exposed
#print axioms receiptIff
#print axioms oneName
#print axioms namedWindow
#print axioms reversal
#print axioms nextPerson
end BeforeDelivery
