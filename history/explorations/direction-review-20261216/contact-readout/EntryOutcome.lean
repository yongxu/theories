import PendingEntry

/-! The sensor drives channel 2. The underlying hazard remains available to
the independent verifier and to actDraw. It is not an input to the reader. -/
namespace EntryOutcome
open EncounterEntry EntryRecord

def signal (hazard plus : Bool) : World :=
  { (if plus then unseen.world else worldSafeBase) with hazard := hazard }

def fault (plus : Bool) : Risk :=
  ⟨signal true plus, by cases plus <;> rfl, rfl, by cases plus <;> rfl⟩

/-- An actual restriction on questions. The old World also contains an
unobservable truth label. Giving it to the recipient would leak the answer. -/
def Visible (q : Question) : Prop :=
  ∀ u v, publicRead u = publicRead v → u.channels = v.channels → q.ask u = q.ask v

theorem widerVisible : Visible wider := by
  intro u v _ e
  change (u.channels 1 || u.channels 2) = (v.channels 1 || v.channels 2)
  rw [e]

theorem output (q : Question) (see : Visible q) (b y : Bool) :
    q.ask (signal b y) = (y && q.ask unseen.world) := by
  cases y
  · exact (see (signal b false) worldSafeBase rfl rfl).trans q.safe
  · exact see (signal b true) unseen.world rfl rfl

/-- No receipt is substituted for execution. The action selected by the
installed list is the one the old program actually records. -/
theorem response (r s : Nat) (q : Question) (see : Visible q) (b y : Bool) :
    (runOps (start r s) (revisions q ++ [.actuate (signal b y)])).map
        (fun st => st.lastAct) =
      some (if y && q.ask unseen.world then Act.protect else Act.normalOp) := by
  have checked : verifyPasses canonicalObserver (EntryRecord.submit q) = true :=
    congrArg (fun x => x.2.2.2) (history q)
  have installed : runOps (start r s) (revisions q) = some (ready r s q) := by
    let mid := { start r s with
      installed := [⟨entrant1Sub.query, true⟩]
      queue := [EntryRecord.submit q], reserve := r + 8, stepsLeft := s + 3, drawTotal := 4 }
    change runOps mid [.verifyHead canonicalObserver, .applyRevision true] = _
    rw [runOps]
    change (match (match verifyPasses canonicalObserver (EntryRecord.submit q) with
      | true => some { mid with queue := [], pending := some ⟨q.ask, q.ask worldRisk2⟩, reserve := r+7, stepsLeft := s+2, drawTotal := 5 }
      | false => some { mid with queue := [], rejectedCount := 1, reserve := r+7, stepsLeft := s+2, drawTotal := 5 }) with
      | none => none
      | some m => runOps m [.applyRevision true]) = _
    rw [checked, q.second]
    rfl
  have read : publicRead (signal b y) = true := by cases y <;> rfl
  have zero : (signal b y).channels 0 = false := by cases y <;> rfl
  have act : policyAct (ready r s q) (signal b y) =
      (if y && q.ask unseen.world then Act.protect else Act.normalOp) := by
    simp only [policyAct, read, ready, matchesInstalled, output q see, entrant1Sub, zero]
    cases y <;> cases q.ask unseen.world <;> rfl
  let z := ready r s q
  let a := policyAct z (signal b y)
  let cost := actDraw (signal b y) a
  let last := {z with reserve := z.reserve - cost, stepsLeft := s, drawTotal := z.drawTotal + cost, lastAct := a}
  have tail : runOps z [.actuate (signal b y)] = some last := rfl
  rw [runOps_append _ _ _ _ _ installed tail, ← act]
  rfl

def room (r s : Nat) (q : Question) (y : Bool) : Prop :=
  PendingEntry.Together (finish r s q (q.ask (fault y).world)) later

/-- This asks for a continuation which installs all rules and actually
protects the third entrant's sample. Here the old and new tests coincide. -/
theorem boundary (r s : Nat) (q : Question) (see : Visible q) (y : Bool) :
    room r s q y ↔ (if y && q.ask unseen.world then 4 else 9) ≤ r ∧ 4 ≤ s := by
  unfold room
  rw [PendingEntry.unchanged r s (fault y) q later rfl rfl, gate]
  change ((if q.ask (signal true y) then 4 else 9) ≤ r ∧ 4 ≤ s) ↔ _
  rw [output q see]

theorem window (r s : Nat) (q : Question) (see : Visible q)
    (lo : 4 ≤ r) (hi : r < 9) (time : 4 ≤ s) (y : Bool) :
    room r s q y ↔ y = true ∧ q.ask unseen.world = true := by
  rw [boundary r s q see, and_iff_left time]
  cases y <;> cases q.ask unseen.world <;> simp [lo, Nat.not_le.mpr hi]

/-- At 17 units and 11 moves the same wider rule is used on both branches.
The observed output changes whether the third report gets all the way through. -/
theorem actual :
    (runOps (start 5 4) (path (fault false) wider ++ [.submit later])) = none ∧
    (runOps (start 5 4) (path (fault true) wider ++ PendingEntry.accept later)).map
      (fun st => (st.lastAct, st.reserve, st.stepsLeft)) = some (.protect, 6, 0) := by
  constructor
  · rfl
  · obtain ⟨_, st, route, _, _, _, _, finished, _⟩ := third
    change (runOps (start 5 4) (path unseen wider ++ PendingEntry.accept later)).map _ = _
    cases h : runOps st (PendingEntry.accept later) with
    | none => change (runOps st (PendingEntry.accept later)).map _ = _ at finished
              rw [h] at finished; contradiction
    | some z =>
      rw [runOps_append _ _ _ _ _ route h]
      change (runOps st (PendingEntry.accept later)).map _ = _ at finished
      rwa [h] at finished

/-- The old tests allow reading the answer directly if visibility is dropped. -/
def leaked : Question :=
  ⟨fun w => if w.channels 0 then false else w.hazard, rfl, rfl, rfl⟩

theorem leak : ¬ Visible leaked ∧ ∀ y, room 5 4 leaked y := by
  constructor
  · intro v
    exact Bool.noConfusion (v (signal true false) worldSafeBase rfl rfl)
  · intro y
    unfold room
    rw [PendingEntry.unchanged _ _ _ _ _ rfl rfl, gate]
    cases y <;> decide

#print axioms response
#print axioms boundary
#print axioms window
#print axioms actual
#print axioms leak
end EntryOutcome
