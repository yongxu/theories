import PendingEntry

/-! Replay the archived machine. A notice, the right to refuse, the
handoff rule and any promise by the next operator are external. -/
namespace DeliveryRead

open EncounterEntry EntryRecord

def front (tag : Nat) : List ProcOp :=
  [.submit entrant1Sub, .verifyHead canonicalObserver, .applyRevision true,
   .submit { EntryRecord.submit original with entrantTag := tag }]

def checked (tag : Nat) := front tag ++ [.verifyHead canonicalObserver]
def now : ProcOp := .actuate worldRisk2

def after (tail : List ProcOp) (r := 20) (s := 10) :=
  runOps (initResolved r s) (checked 2 ++ tail)

-- The query is literally original.ask (channel 1). Check the remaining
-- copyable cells at the same point as the tag, before consuming the head.
theorem before (i : Nat) :
    (runOps (initResolved 20 10) (front i)).bind
      (fun s => s.queue.head?.map fun t =>
        (t.query,s.installed.length,t.query t.probeSafe,s.queue.length,
          t.entrantTag,t.query t.probeRisk,s.stepsLeft)) =
      some (original.ask,1,false,1,i,true,6) := rfl

theorem erased (i : Nat) :
    runOps (initResolved 20 10) (checked i) =
      some { initResolved 15 5 with
        installed := [PendingEntry.install entrant1Sub]
        pending := some ⟨original.ask,true⟩, drawTotal := 5 } := rfl

def summary (s : ProcState) :=
  (s.reserve,s.stepsLeft,s.pending.isSome,s.lastAct,openGate s later)

theorem atHandoff :
    (after [now]).map summary = some (9,4,true,.normalOp,true) ∧
    (after [.applyRevision false,now]).map summary = some (8,3,false,.normalOp,false) ∧
    (after [.applyRevision true,now]).map summary = some (13,3,false,.protect,false) ∧
    (after [now,.applyRevision false]).map summary = some (8,3,false,.normalOp,false) :=
  ⟨rfl,rfl,rfl,rfl⟩

def head3 : List ProcOp := [now,.submit later,.verifyHead canonicalObserver]

theorem successor :
    (after [now,.applyRevision true]).map (fun s =>
      (s.installed,s.reserve,s.stepsLeft)) =
        some ([PendingEntry.install (EntryRecord.submit original),
               PendingEntry.install entrant1Sub],8,3) ∧
    (after head3).map (fun s => (s.pending,s.reserve,s.stepsLeft)) =
      some (some ⟨later.query,true⟩,7,2) ∧
    after (now :: PendingEntry.accept later) = some {
      initResolved 5 0 with
      installed := [PendingEntry.install later,PendingEntry.install entrant1Sub]
      drawTotal := 15, lastAct := .protect } :=
  ⟨rfl,rfl,rfl⟩

-- Clear first. An extra step alone or one extra reserve alone fails.
theorem slack :
    (after [.applyRevision false,now] 20 11).map summary = some (8,4,false,.normalOp,false) ∧
    (after [.applyRevision false,now] 21 10).map summary = some (9,3,false,.normalOp,false) ∧
    (after [.applyRevision false,now] 21 11).map summary = some (9,4,false,.normalOp,true) ∧
    (after [.applyRevision true,now] 20 11).map summary = some (13,4,false,.protect,true) :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms before
#print axioms erased
#print axioms atHandoff
#print axioms successor
#print axioms slack

end DeliveryRead
