import RoleCycle

/-!
# The successful path conceals what the reader must be able to check

Keep the outer light today. The other holder sees exactly the prescribed
work line and own record tomorrow. If they still fund their record, take
the inner light as scheduled. The next common hit erases even the private
physical difference. No change to a work-site choice was necessary.
-/

namespace UnseenRefusal

open Dao.Core.LocalRegeneration RoleCycle WorkReserve EncounterTrace

def paid (w : World) := moveWorld w .saveOuter .inner
def kept (w : World) := moveWorld w .outer .inner
def follow (w : World) := moveWorld w .inner .saveOuter

def SameWorld (w z : World) :=
  Same w.work z.work ∧ Same w.tags.1 z.tags.1 ∧ Same w.tags.2 z.tags.2

/-- Even access to all work sites and the entire other record misses
the change on the first holder's line. -/
theorem hiddenNow (w : World) :
    Same (paid w).work (kept w).work ∧ Same (paid w).tags.2 (kept w).tags.2 :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem butNotHere {w : World} (h : FitsWorld w (.ready false true)) :
    see (paid w) = .ready true false ∧ see (kept w) = .ready false false :=
  ⟨readable (realizes h .saveOuter .inner).1,readable (realizes h .outer .inner).1⟩

private theorem wiped {s : State} {b : Bool} (h : Flag s b) (x y z : Bool) :
    Same (record (record s x) z) (record (record s y) z) := by
  obtain ⟨p,e⟩ := h
  exact (recordedAt (recordedAt e x) z).trans (recordedAt (recordedAt e y) z).symm

theorem rejoined {w : World} (h : FitsWorld w (.ready false true)) :
    SameWorld (follow (paid w)) (follow (kept w)) :=
  ⟨fun _ => rfl,wiped h.2.1 _ _ _,fun _ => rfl⟩

/-- The first holder keeps one more outer light and receives exactly the
same next inner light. No other receipt or reachable state changes later. -/
theorem gain {w : World} (h : FitsWorld w (.ready false true)) :
    consume w .saveOuter true = .skip ∧ consume w .outer true = .outer ∧
    consume (paid w) .inner true = .inner ∧ consume (kept w) .inner true = .inner ∧
    SameWorld (follow (paid w)) (follow (kept w)) := by
  have a := realizes h .saveOuter .inner
  have b := realizes h .outer .inner
  exact ⟨a.2.1,b.2.1,(realizes a.1 .inner .saveOuter).2.1,
    (realizes b.1 .inner .saveOuter).2.1,rejoined h⟩

/-- Any policy which only sees the work and the other holder's own
record, including their histories up to the fork, must act identically.
The common past is an arbitrary fixed parameter of the policy. -/
theorem misses {Y : Type} (sense : State → State → Y)
    (respects : ∀ a b c d, Same a b → Same c d → sense a c = sense b d)
    (w : World) (act : Y → Act)
    (ok : act (sense (paid w).work (paid w).tags.2) = .saveOuter) :
    act (sense (kept w).work (kept w).tags.2) = .saveOuter :=
  (congrArg act (respects _ _ _ _ (hiddenNow w).1 (hiddenNow w).2)).symm.trans ok

/-- The two bits can be read privately twice, without committing to a
historical meaning. An immediate round of unpaid damage removes them. -/
theorem noArchive {s : State} {p : Bool} (e : Same s (once p)) :
    Same (hit s) (twice (!p)) ∧ Same (hit (twice p)) (twice (!p)) :=
  ⟨(e.remove _).step.trans (strikes p).2.1,(strikes p).2.2⟩

#print axioms hiddenNow
#print axioms butNotHere
#print axioms rejoined
#print axioms gain
#print axioms misses
#print axioms noArchive

end UnseenRefusal
