import EntryRecord

/-!
# Whose verified report is still waiting?

Use the unmodified EncounterEntry transition. EntryRecord asks whether
a newcomer can be admitted. We ask for a continuation that also installs
the outstanding rules. Every queued submission is assumed to pass the
canonical check. We compare rules in installation order, with multiplicity;
the original rule record does not preserve personal identifiers.
-/

namespace PendingEntry

open EncounterEntry

def waiting (s : ProcState) : Nat := if s.pending.isSome then 1 else 0

def due (s : ProcState) : List InstalledRule :=
  match s.pending with
  | none => s.installed
  | some a => ⟨a.query, a.triggerVal⟩ :: s.installed

def install (t : Submission) : InstalledRule := ⟨t.query, t.query t.probeRisk⟩

/-- The final rule list if the old queue is processed in order. -/
def owed (s : ProcState) (t : Submission) :=
  install t :: ((s.queue.reverse.map install) ++ due s)

/-- Start by admitting t. Allow any intervening operations, including
different observers, provided the old and new rules really end up on
the list in order. Exercise the new rule's risk and respect the floor. -/
def Together (s : ProcState) (t : Submission) :=
  ∃ (ops : List ProcOp) (rev done : ProcState),
    runOps s (.submit t :: ops) = some rev ∧
    rev.installed = owed s t ∧ rev.pending = none ∧ rev.queue = [] ∧
    execStep rev (.actuate t.probeRisk) = some done ∧
    done.lastAct = .protect ∧ reserveFloor ≤ done.reserve

def need (s : ProcState) := 2 * s.queue.length + 4 + waiting s

def Fits (s : ProcState) :=
  s.queue.length < queueCap ∧ reserveFloor + need s ≤ s.reserve ∧ need s ≤ s.stepsLeft

private theorem gateIff (s : ProcState) (t : Submission) :
    openGate s t = true ↔ s.queue.length < queueCap ∧
      reserveFloor + 2 * s.queue.length + 4 ≤ s.reserve ∧
      2 * s.queue.length + 4 ≤ s.stepsLeft := by
  refine ⟨openGate_components, ?_⟩
  rintro ⟨cap, r, time⟩
  unfold openGate natLtBool
  rw [(natLeBool_true_iff _ _).2 cap, (natLeBool_true_iff _ _).2 r,
    (natLeBool_true_iff _ _).2 time]
  rfl

/-- One verification earns at most one unit, as does one installation.
A second verification before installation may destroy the earlier work. -/
private def credit (s : ProcState) := 2 * s.installed.length + waiting s

private def Budget (s z : ProcState) :=
  credit z + z.reserve ≤ credit s + s.reserve ∧
  credit z + z.stepsLeft ≤ credit s + s.stepsLeft

private theorem oneStep (s z : ProcState) (op : ProcOp)
    (run : execStep s op = some z) : Budget s z := by
  cases op with
  | submit t =>
    cases e : openGate s t <;> simp only [execStep, e, reduceCtorEq, Option.some.injEq] at run
    subst z
    dsimp [Budget, credit, waiting]
    omega
  | actuate w =>
    cases e : natLeBool 1 s.stepsLeft <;>
      simp only [execStep, e, reduceCtorEq, Option.some.injEq] at run
    subst z
    dsimp [Budget, credit, waiting]
    omega
  | verifyHead obs =>
    cases r : natLeBool 1 s.reserve <;>
      simp only [execStep, r, reduceCtorEq] at run
    cases b : natLeBool 1 s.stepsLeft <;> simp only [b, reduceCtorEq] at run
    have hr := (natLeBool_true_iff _ _).1 r
    have hb := (natLeBool_true_iff _ _).1 b
    cases e : s.queue with
    | nil => simp [e] at run
    | cons t rest =>
      cases v : verifyPasses obs t <;> simp only [e, v, Option.some.injEq] at run <;>
        subst z <;> simp [Budget, credit, waiting] <;> omega
  | applyRevision deliver =>
    cases r : natLeBool 1 s.reserve <;> simp only [execStep, r, reduceCtorEq] at run
    cases b : natLeBool 1 s.stepsLeft <;> simp only [b, reduceCtorEq, Option.some.injEq] at run
    have hr := (natLeBool_true_iff _ _).1 r
    have hb := (natLeBool_true_iff _ _).1 b
    subst z
    cases deliver <;> cases p : s.pending <;> simp [Budget, credit, waiting, p] <;> omega

private theorem anyRun (s z : ProcState) (ops : List ProcOp)
    (run : runOps s ops = some z) : Budget s z := by
  induction ops generalizing s with
  | nil =>
    change some s = some z at run
    cases run
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons op ops ih =>
    cases e : execStep s op with
    | none => simp [runOps, e] at run
    | some mid =>
      rw [runOps, e] at run
      have first := oneStep s mid op e
      have rest := ih mid run
      exact ⟨Nat.le_trans rest.1 first.1, Nat.le_trans rest.2 first.2⟩

private def admitted (s : ProcState) (t : Submission) : ProcState :=
  { s with
    queue := s.queue ++ [t]
    reserve := s.reserve - 1
    stepsLeft := s.stepsLeft - 1
    drawTotal := s.drawTotal + 1 }

private theorem dueLength (s : ProcState) : (due s).length = s.installed.length + waiting s := by
  cases e : s.pending <;> simp [due, waiting, e]

/-- Lower bound even for schedules that interleave extra operations. -/
theorem necessary {s : ProcState} {t : Submission} (h : Together s t) : Fits s := by
  obtain ⟨ops, rev, done, run, kept, cleared, _, act, _, floor⟩ := h
  cases g : openGate s t with
  | false => simp [runOps, execStep, g] at run
  | true =>
    have start : execStep s (.submit t) = some (admitted s t) := by
      simp only [execStep, g, admitted]
    rw [runOps, start] at run
    obtain ⟨cr, ct⟩ := anyRun (admitted s t) rev ops run
    have size : credit rev = 2 * (s.queue.length + (s.installed.length + waiting s) + 1) := by
      simp [credit, kept, cleared, waiting, owed, dueLength]
    rw [size] at cr ct
    change _ ≤ 2 * s.installed.length + waiting s + (s.reserve - 1) at cr
    change _ ≤ 2 * s.installed.length + waiting s + (s.stepsLeft - 1) at ct
    have draw : 1 ≤ actDraw t.probeRisk (policyAct rev t.probeRisk) := by
      cases policyAct rev t.probeRisk <;> cases hz : t.probeRisk.hazard <;> simp [actDraw, hz]
    cases b : natLeBool 1 rev.stepsLeft with
    | false => simp [execStep, b] at act
    | true =>
      have hb := (natLeBool_true_iff _ _).1 b
      simp only [execStep, b, Option.some.injEq] at act
      subst done
      dsimp only [reserveFloor] at floor
      obtain ⟨cap, r, time⟩ := openGate_components g
      refine ⟨cap, ?_, ?_⟩ <;> unfold need <;> unfold reserveFloor at * <;> omega

private def Pass (t : Submission) := verifyPasses canonicalObserver t = true

/-- Use exactly the archived drain order after taking care of the
outstanding verified report. -/
private theorem drain (q : List Submission) (s : ProcState)
    (queue : s.queue = q) (pending : s.pending = none)
    (ok : ∀ u ∈ q, Pass u)
    (r : 2 * q.length + 6 ≤ s.reserve) (b : 2 * q.length + 1 ≤ s.stepsLeft) :
    ∃ z, runOps s (drainQueueOps canonicalObserver q.length) = some z ∧
      z.installed = q.reverse.map install ++ s.installed ∧
      z.pending = none ∧ z.queue = [] ∧ 6 ≤ z.reserve ∧ 1 ≤ z.stepsLeft := by
  induction q generalizing s with
  | nil => exact ⟨s, rfl, rfl, pending, queue, r, b⟩
  | cons u rest ih =>
    have vu : verifyPasses canonicalObserver u = true := ok u (.head _)
    simp only [List.length_cons] at r b
    let next : ProcState := { s with
      installed := install u :: s.installed
      queue := rest
      pending := none
      reserve := s.reserve - 1 - 1
      stepsLeft := s.stepsLeft - 1 - 1
      drawTotal := s.drawTotal + 1 + 1 }
    have r1 := (natLeBool_true_iff 1 s.reserve).2 (by omega)
    have r2 := (natLeBool_true_iff 1 (s.reserve - 1)).2 (by omega)
    have b1 := (natLeBool_true_iff 1 s.stepsLeft).2 (by omega)
    have b2 := (natLeBool_true_iff 1 (s.stepsLeft - 1)).2 (by omega)
    have run : runOps s [.verifyHead canonicalObserver, .applyRevision true] = some next := by
      simp only [runOps, execStep, queue, vu, r1, r2, b1, b2]
      rfl
    obtain ⟨z, walked, kept, post⟩ := ih next rfl rfl
      (fun t h => ok t (.tail _ h)) (by dsimp [next]; omega) (by dsimp [next]; omega)
    refine ⟨z, runOps_append _ (drainQueueOps canonicalObserver rest.length) _ _ _ run walked, ?_, post⟩
    rw [kept]
    simp [next]

private theorem flush (s : ProcState) (t : Submission) (h : Fits s) :
    ∃ (ops : List ProcOp) (z : ProcState), runOps s (.submit t :: ops) = some z ∧
      z.installed = due s ∧ z.pending = none ∧ z.queue = s.queue ++ [t] ∧
      2 * (s.queue ++ [t]).length + 6 ≤ z.reserve ∧
      2 * (s.queue ++ [t]).length + 1 ≤ z.stepsLeft := by
  obtain ⟨cap, r, b⟩ := h
  unfold reserveFloor need at r
  unfold need at b
  have gate := (gateIff s t).mpr ⟨cap, by unfold reserveFloor; omega, by omega⟩
  have start : execStep s (.submit t) = some (admitted s t) := by simp only [execStep, gate, admitted]
  cases p : s.pending with
  | none =>
    refine ⟨[], admitted s t, ?_, ?_, p, rfl, ?_, ?_⟩
    · rw [runOps, start]; rfl
    · simp [admitted, due, p]
    · simp [waiting, p] at r
      simp [admitted]; omega
    · simp [waiting, p] at b
      simp [admitted]; omega
  | some old =>
    let z : ProcState := { admitted s t with
      installed := due s
      pending := none
      reserve := s.reserve - 1 - 1
      stepsLeft := s.stepsLeft - 1 - 1
      drawTotal := s.drawTotal + 1 + 1 }
    have r1 := (natLeBool_true_iff 1 (s.reserve - 1)).2 (by omega)
    have b1 := (natLeBool_true_iff 1 (s.stepsLeft - 1)).2 (by omega)
    refine ⟨[.applyRevision true], z, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · rw [runOps, start]
      simp only [runOps, execStep, admitted, r1, b1, p, z, due]
    · simp [waiting, p] at r
      simp [z]; omega
    · simp [waiting, p] at b
      simp [z]; omega

/-- Exact resource and time criterion. On the left the scheduler may
choose any order after admission. On the right a single schedule suffices,
regardless of the incoming queries and without looking at future draws. -/
theorem togetherIff (s : ProcState) (t : Submission)
    (pub : publicRead t.probeRisk = true)
    (passes : ∀ a ∈ s.queue ++ [t], verifyPasses canonicalObserver a = true) :
    Together s t ↔ Fits s := by
  refine ⟨necessary, fun h => ?_⟩
  obtain ⟨first, cleared, walk, saved, clean, q, r, b⟩ := flush s t h
  obtain ⟨rev, worked, kept, rest, empty, fuel, time⟩ :=
    drain (s.queue ++ [t]) cleared q clean passes r b
  have all : rev.installed = owed s t := by rw [kept, saved]; simp [owed]
  have acts : policyAct rev t.probeRisk = .protect := by
    simp only [policyAct, pub, all, owed]
    rw [matchesInstalled_cons_hit _ _ _ (show (install t).query t.probeRisk = (install t).triggerVal from rfl)]
  let done : ProcState := { rev with
    lastAct := .protect
    reserve := rev.reserve - 1
    stepsLeft := rev.stepsLeft - 1
    drawTotal := rev.drawTotal + 1 }
  refine ⟨first ++ drainQueueOps canonicalObserver (s.queue ++ [t]).length, rev, done,
    runOps_append (.submit t :: first) _ _ _ _ walk worked, all, rest, empty, ?_, rfl, ?_⟩
  · simp only [execStep, (natLeBool_true_iff _ _).2 time, acts, actDraw, done]
  · dsimp [done, reserveFloor]; omega

/-- This removes no histories from the original EntryRecord comparison:
both revisions were already applied when the seventh operation ran. -/
theorem noDebt (s : ProcState) (t : Submission) (cleared : s.pending = none) :
    Fits s ↔ openGate s t = true := by
  rw [gateIff]
  simp only [Fits, need, waiting, cleared]
  dsimp
  omega

theorem unchanged (r s : Nat) (w : EntryRecord.Risk) (q : EntryRecord.Question)
    (t : Submission) (pub : publicRead t.probeRisk = true)
    (passes : verifyPasses canonicalObserver t = true) :
    Together (EntryRecord.finish r s q (q.ask w.world)) t ↔
      EntryRecord.admits r s t w q := by
  let z := EntryRecord.finish r s q (q.ask w.world)
  have empty : z.queue = [] := by unfold z; cases q.ask w.world <;> rfl
  have cleared : z.pending = none := by unfold z; cases q.ask w.world <;> rfl
  have ok : ∀ a ∈ z.queue ++ [t], verifyPasses canonicalObserver a = true := by
    rw [empty]
    simpa using passes
  rw [togetherIff z t pub ok, noDebt z t cleared]
  unfold EntryRecord.admits
  rw [EntryRecord.execute]
  exact Option.some.injEq _ _ |>.symm.to_iff

/-- Two histories out of the same initial state. One has a verified
report in hand, the other had two uneventful operations. -/
def checkedFirst : List ProcOp :=
  [.submit entrant1Sub, .verifyHead canonicalObserver]

def spare : ProcState := { initResolved 9 4 with drawTotal := 2 }
def busy : ProcState :=
  { spare with pending := some ⟨entrant1Sub.query, true⟩ }

def accept (t : Submission) : List ProcOp :=
  [.submit t, .verifyHead canonicalObserver, .applyRevision true, .actuate t.probeRisk]

def only (t : Submission) : ProcState :=
  { initResolved 5 0 with
    installed := [install t]
    drawTotal := 6
    lastAct := .protect }

/-- The same remaining budget, queue and every other state field except
pending. The gate says yes in both. Only one continuation can pay all
the promised installations. The old new-entrant schedule reaches the
same entire state from either history. -/
theorem missingBit :
    runOps (initResolved 11 6) checkedFirst = some busy ∧
    runOps (initResolved 11 6) [.actuate worldSafeBase, .actuate worldSafeBase] = some spare ∧
    { busy with pending := none } = spare ∧
    openGate busy entrant2Sub = true ∧ openGate spare entrant2Sub = true ∧
    ¬ Together busy entrant2Sub ∧ Together spare entrant2Sub ∧
    runOps busy (accept entrant2Sub) = some (only entrant2Sub) ∧
    runOps spare (accept entrant2Sub) = some (only entrant2Sub) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · intro h
    have z := (necessary h).2.2
    exact (by decide : ¬ 5 ≤ 4) z
  · apply (togetherIff _ _ rfl ?_).mpr
    · exact ⟨by decide, by decide, by decide⟩
    · intro a e
      change a ∈ [entrant2Sub] at e
      rw [List.mem_singleton] at e
      subst a
      rfl

/-- Only exchange the first application and second verification.
All checks succeed, every delivery flag is true, and both plans
produce protection on the second hazard with the same total cost. -/
def schedule (early : Bool) : List ProcOp :=
  checkedFirst ++ [.submit entrant2Sub] ++
    (if early then [.applyRevision true, .verifyHead canonicalObserver]
     else [.verifyHead canonicalObserver, .applyRevision true]) ++
    [.applyRevision true, .actuate worldRisk2]

def after (early : Bool) : ProcState :=
  { initResolved 6 1 with
    installed := install entrant2Sub :: (if early then [install entrant1Sub] else [])
    drawTotal := 7
    lastAct := .protect }

theorem order :
    (∀ early, runOps (initResolved 13 8) (schedule early) = some (after early)) ∧
    (execStep (after false) (.actuate worldRisk1)).map (fun z => (z.lastAct, z.reserve)) =
      some (.normalOp, 0) ∧
    (execStep (after true) (.actuate worldRisk1)).map (fun z => (z.lastAct, z.reserve)) =
      some (.protect, reserveFloor) := by
  exact ⟨fun early => by cases early <;> rfl, rfl, rfl⟩

/-- Countercheck. Change the second submission itself. Its author
must be able to name both channels. The original check still uses
only the second author's pair of examples. -/
def combined : Submission :=
  { entrant2Sub with query := fun w => w.channels 0 || w.channels 1 }

/-- One combined rule has the same action on every world as the two
separate ones. It does not meet the stronger preservation contract. -/
theorem actionOnly :
    verifyPasses canonicalObserver combined = true ∧
    runOps busy (accept combined) = some (only combined) ∧
    (∀ w, policyAct (only combined) w = policyAct (after true) w) ∧
    ¬ Together busy combined := by
  refine ⟨rfl, rfl, ?_, fun h => (by decide : ¬ 5 ≤ 4) (necessary h).2.2⟩
  intro w
  cases hz : w.channels 0 <;> cases ho : w.channels 1 <;>
    simp [policyAct, matchesInstalled, only, after, combined, entrant2Sub, entrant1Sub,
      worldRisk1, worldRisk2, install, hz, ho, boolEq]

#print axioms necessary
#print axioms togetherIff
#print axioms noDebt
#print axioms unchanged
#print axioms missingBit
#print axioms order
#print axioms actionOnly

end PendingEntry
