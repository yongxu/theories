import DeliveryRead

/-! Post-reply replay. Try to run the whole third correction, even
where its first submission fails. Only the operator knows the notice. -/
namespace DeliveryReply

open EncounterEntry EntryRecord DeliveryRead

def attempt (i : Nat) (prior : List ProcOp) :=
  runOps (initResolved 20 10) (checked i ++ prior ++ (now :: PendingEntry.accept later))

-- The two fallback instructions on the ordinary checklist are physically
-- successful, even on the ticket where skipping delivery breaks the agreement.
theorem identical :
    attempt 4 [] = attempt 2 [] ∧
    (attempt 2 []).map (fun s => (s.lastAct,s.reserve,s.stepsLeft)) =
      some (.protect,5,0) ∧
    attempt 4 [.applyRevision true] = none ∧
    attempt 2 [.applyRevision false] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

-- A submission alone cannot displace the old report. Pressing "install"
-- before the new verification still installs the old one.
theorem premature :
    (after [now,.submit later]).map (fun s => (s.pending,s.queue)) =
      some (some ⟨original.ask,true⟩,[later]) ∧
    (after [now,.submit later,.applyRevision true]).map (fun s =>
      (s.installed,s.queue,s.reserve,s.stepsLeft)) =
        some ([PendingEntry.install (EntryRecord.submit original),
               PendingEntry.install entrant1Sub],[later],7,2) :=
  ⟨rfl,rfl⟩

#print axioms identical
#print axioms premature

end DeliveryReply
