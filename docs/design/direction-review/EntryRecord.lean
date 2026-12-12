import EncounterEntry
import Dao.Core.Observation

/-!
The original controller retains the submitted function. A reader of the test
answers alone need not know which function was installed. Run the controller
itself to learn when this difference matters to the next entrant.
Recheck with bash docs/design/direction-review/check_entry_record.sh.
-/

namespace EntryRecord

open EncounterEntry Dao.Core.Observation

/-- All second questions agreeing with the original on the three old worlds. -/
structure Question where
  ask : World → Bool
  safe : ask worldSafeBase = false
  first : ask worldRisk1 = false
  second : ask worldRisk2 = true

def original : Question := ⟨entrant2Sub.query, rfl, rfl, rfl⟩
def wider : Question := ⟨fun w => entrant2Sub.query w || w.channels 2, rfl, rfl, rfl⟩
def submit (q : Question) : Submission := { entrant2Sub with query := q.ask }

def answers (q : Question) :=
  (q.ask worldSafeBase, q.ask worldRisk1, q.ask worldRisk2, verifyPasses canonicalObserver (submit q))

theorem history (q : Question) : answers q = (false, false, true, true) := by
  unfold answers verifyPasses
  change (q.ask worldSafeBase, q.ask worldRisk1, q.ask worldRisk2,
    match boolEq (q.ask worldSafeBase) (q.ask worldRisk2) with
    | true => false | false => true) = _
  rw [q.safe, q.first, q.second]
  rfl

/-- These are precisely the dangers with positive public reading missed by rule one. -/
structure Risk where
  world : World
  publicOK : publicRead world = true
  hazard : world.hazard = true
  missed : world.channels 0 = false

def unseen : Risk :=
  ⟨⟨true, true, fun i => match i with | 2 => true | _ => false⟩, rfl, rfl, rfl⟩

def revisions (q : Question) : List ProcOp :=
  [.submit entrant1Sub, .verifyHead canonicalObserver, .applyRevision true,
   .submit (submit q), .verifyHead canonicalObserver, .applyRevision true]

def path (w : Risk) (q : Question) := revisions q ++ [.actuate w.world]

/-- Budget offsets make both submissions possible, even at r = s = 0. -/
def start (r s : Nat) := initResolved (r + 12) (s + 7)

def ready (r s : Nat) (q : Question) : ProcState :=
  { start r s with
    installed := [⟨q.ask, true⟩, ⟨entrant1Sub.query, true⟩]
    reserve := r + 6, stepsLeft := s + 1, drawTotal := 6 }

private theorem install (r s : Nat) (q : Question) :
    runOps (start r s) (revisions q) = some (ready r s q) := by
  let queued := { start r s with
    installed := [⟨entrant1Sub.query, true⟩]
    queue := [submit q], reserve := r + 8, stepsLeft := s + 3, drawTotal := 4 }
  let checked := { queued with
    queue := [], pending := some ⟨q.ask, q.ask worldRisk2⟩
    reserve := r + 7, stepsLeft := s + 2, drawTotal := 5 }
  have passed : verifyPasses canonicalObserver (submit q) = true :=
    congrArg (fun x => x.2.2.2) (history q)
  have step : execStep queued (.verifyHead canonicalObserver) = some checked := by
    change (match verifyPasses canonicalObserver (submit q) with
      | true => some checked
      | false => some { checked with pending := none, rejectedCount := 1 }) = _
    rw [passed]
  change runOps queued [.verifyHead canonicalObserver, .applyRevision true] = _
  rw [runOps, step]
  unfold checked
  rw [q.second]
  rfl

def finish (r s : Nat) (q : Question) (hit : Bool) : ProcState :=
  match hit with
  | true => { ready r s q with
      lastAct := .protect, reserve := r + 5, stepsLeft := s, drawTotal := 7 }
  | false => { ready r s q with
      lastAct := .normalOp, reserve := r, stepsLeft := s, drawTotal := 12 }

theorem execute (r s : Nat) (w : Risk) (q : Question) :
    runOps (start r s) (path w q) = some (finish r s q (q.ask w.world)) := by
  apply runOps_append _ _ _ _ _ (install r s q)
  change (some { ready r s q with
    reserve := (r + 6) - actDraw w.world (policyAct (ready r s q) w.world)
    drawTotal := 6 + actDraw w.world (policyAct (ready r s q) w.world)
    stepsLeft := s, lastAct := policyAct (ready r s q) w.world }) = _
  have h : matchesInstalled (ready r s q).installed w.world = q.ask w.world := by
    change matchesInstalled [⟨q.ask, true⟩, ⟨fun u => u.channels 0, true⟩] w.world = _
    rw [matchesInstalled, matchesInstalled]
    dsimp only
    rw [w.missed]
    cases q.ask w.world <;> rfl
  unfold policyAct
  rw [w.publicOK, h]
  cases q.ask w.world
  · change some { ready r s q with
      lastAct := .normalOp, stepsLeft := s,
      reserve := r + 6 - (match w.world.hazard with | true => 6 | false => 1),
      drawTotal := 6 + (match w.world.hazard with | true => 6 | false => 1) } = _
    rw [w.hazard]
    rfl
  · rfl

def admits (r s : Nat) (next : Submission) (w : Risk) (q : Question) : Prop :=
  (runOps (start r s) (path w q)).map (fun st => openGate st next) = some true

theorem gate (r s : Nat) (next : Submission) (w : Risk) (q : Question) :
    admits r s next w q ↔
      (if q.ask w.world then 4 else 9) ≤ r ∧ 4 ≤ s := by
  unfold admits
  rw [execute]
  have both (k : Nat) :
      some (natLeBool k r && natLeBool 4 s) = some true ↔ k ≤ r ∧ 4 ≤ s := by
    constructor
    · intro h
      have e := Option.some.inj h
      cases b : natLeBool k r <;> rw [b] at e
      · exact Bool.noConfusion e
      · exact ⟨(natLeBool_true_iff _ _).1 b, (natLeBool_true_iff _ _).1 e⟩
    · intro h
      rw [(natLeBool_true_iff _ _).2 h.1, (natLeBool_true_iff _ _).2 h.2]
      rfl
  cases q.ask w.world
  · exact both 9
  · exact both 4

/-- For a fixed opportunity, a summary must and need only retain the answers
    on the risks the first rule misses. No assumption of finite questions. -/
theorem reportIff {Q : Type} (log : Question → Q) (next : Submission)
    {r s : Nat} (enough : 4 ≤ r) (tight : r < 9) (time : 4 ≤ s) :
    ExactSummary (admits r s next) log ↔
      ∀ a b, log a = log b → ∀ w : Risk, a.ask w.world = b.ask w.world := by
  have iffHit (w : Risk) (q : Question) :
      admits r s next w q ↔ q.ask w.world = true := by
    refine (gate r s next w q).trans ?_
    cases q.ask w.world
    · exact ⟨fun h => absurd h.1 (Nat.not_le.mpr tight), fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨enough, time⟩⟩
  refine (exactSummaryIffFibers _ _).trans ?_
  constructor
  · intro h a b eq w
    have iffAB := (iffHit w a).symm.trans ((h a b eq w).trans (iffHit w b))
    cases ha : a.ask w.world <;> cases hb : b.ask w.world <;> rw [ha, hb] at iffAB
    · exact Bool.noConfusion (iffAB.mpr rfl)
    · exact Bool.noConfusion (iffAB.mp rfl)
  · intro h a b eq w
    refine (iffHit w a).trans (Iff.trans ?_ (iffHit w b).symm)
    rw [h a b eq w]

/-- Outside this interval the test record suffices for this one question,
    even when every actual submission would be turned away. -/
theorem window (r s : Nat) (next : Submission) :
    (¬ ExactSummary (admits r s next) answers) ↔ 4 ≤ r ∧ r < 9 ∧ 4 ≤ s := by
  constructor
  · intro fail
    have holds (q : Question) (w : Risk) := gate r s next w q
    have low : 4 ≤ r := by
      cases Nat.lt_or_ge r 4 with
      | inl small =>
        have shut (w : Risk) (q : Question) (h : admits r s next w q) : False := by
          have bound := ((holds q w).mp h).1
          apply Nat.not_le.mpr small
          cases e : q.ask w.world <;> rw [e] at bound
          · exact Nat.le_trans (by decide : 4 ≤ 9) bound
          · exact bound
        exact absurd ⟨fun _ _ => False, fun w q => ⟨False.elim, shut w q⟩⟩ fail
      | inr ok => exact ok
    have time : 4 ≤ s := by
      cases Nat.lt_or_ge s 4 with
      | inl small =>
        exact absurd ⟨fun _ _ => False, fun w q =>
          ⟨False.elim, fun h => Nat.not_le.mpr small ((holds q w).mp h).2⟩⟩ fail
      | inr ok => exact ok
    refine ⟨low, ?_, time⟩
    cases Nat.lt_or_ge r 9 with
    | inl ok => exact ok
    | inr large =>
      apply False.elim
      apply fail
      refine ⟨fun _ _ => True, fun w q => ⟨fun _ => (holds q w).mpr ⟨?_, time⟩, fun _ => trivial⟩⟩
      cases q.ask w.world
      · exact large
      · exact low
  · rintro ⟨enough, tight, time⟩ h
    have eq := (reportIff answers next enough tight time).mp h
      original wider ((history original).trans (history wider).symm) unseen
    exact Bool.noConfusion eq

def later : Submission := {
  entrantTag := 3
  query := fun w => w.channels 3
  probeSafe := worldSafeBase
  probeRisk := ⟨true, true, fun i => match i with | 3 => true | _ => false⟩ }

/-- Apply the archive's admission theorem at the reachable endpoint. This
    third entrant supplies a distinction neither installed rule yet makes. -/
theorem third :
    (∃ blocked, runOps (start 5 4) (path unseen original) = some blocked ∧
      blocked.lastAct = .normalOp ∧ blocked.reserve = reserveFloor ∧ blocked.stepsLeft = 4 ∧
      execStep blocked (.submit later) = none) ∧
    (∃ room, runOps (start 5 4) (path unseen wider) = some room ∧
      room.lastAct = .protect ∧ room.reserve = 10 ∧ room.stepsLeft = 4 ∧
      policyAct room later.probeRisk = .normalOp ∧
      (runOps room [.submit later, .verifyHead canonicalObserver,
          .applyRevision true, .actuate later.probeRisk]).map
        (fun st => (st.lastAct, st.reserve, st.stepsLeft)) = some (.protect, 6, 0) ∧
      ∀ sub : Submission, publicRead sub.probeRisk = true →
        sub.query sub.probeSafe ≠ sub.query sub.probeRisk →
        sub.probeSafe.hazard = false → sub.probeRisk.hazard = true →
        ∃ ops revised acted, runOps room ops = some revised ∧
          execStep revised (.actuate sub.probeRisk) = some acted ∧
          acted.lastAct = .protect ∧ reserveFloor ≤ acted.reserve) := by
  refine ⟨⟨_, execute 5 4 unseen original, rfl, rfl, rfl, rfl⟩, ?_⟩
  let room := finish 5 4 wider true
  have run : runOps (initResolved 17 11) (path unseen wider) = some room :=
    execute 5 4 unseen wider
  refine ⟨room, run, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro sub pub sep safe risk
  have incoming : openGate room sub = true :=
    Option.some.inj ((gate 5 4 sub unseen wider).mpr ⟨by decide, Nat.le_refl 4⟩)
  obtain ⟨ops, revised, acted, installed, _, action, protect, kept, _⟩ :=
    fair_open_entry_after_any_revision 17 11 _ room sub canonicalObserver
      (runOps_implies_reachable run) incoming pub sep safe risk rfl
  exact ⟨ops, revised, acted, installed, action, protect, kept⟩

/-- The archive imposes no law relating channels to danger. Protection
    costs just one even when triggered on the harmless counterpart. -/
theorem control :
    let harmless := { unseen.world with hazard := false }
    policyAct (ready 5 4 original) harmless = .normalOp ∧
    policyAct (ready 5 4 wider) harmless = .protect ∧
    ∀ w : World, actDraw w .protect = 1 := by
  exact ⟨rfl, rfl, fun _ => rfl⟩

#print axioms history
#print axioms execute
#print axioms gate
#print axioms reportIff
#print axioms window
#print axioms third
#print axioms control

end EntryRecord
