import ChooseClock

/-!
An extra measurement matters only through the actions it enables.
The new ticket and who made the advance are announced after both probes.
-/
namespace ClockAction
open VoiceReturn (lit)
open VoiceOverlap LearnContact BillAction SoloClock ClockArchive ChooseClock
open Shift Ticket

def advise (old : List Card) (live : List Word) (a : Ticket) (p : Panel) :=
  !live.isEmpty && live.all fun w => predict (fit old) (features a p (read w a))

def serve (old : List Card) (s : State) (c : Shift) (a : Ticket) (b : Bool)
    (v : Consent) (m : Bool) :=
  let r := play s.world c a b
  act r.world (advise old s.live a r.note.1) v m

def outcome (openNow : Bool) (v : Consent) : Score :=
  if openNow then
    if v.b && v.a then (true,1,true) else (false,1,false)
  else (false,1 + v.c.toNat,v.c)

variable {α : Type} {menu : List α} {ticket : α → Ticket} {x : Three}

private theorem exactAdvice (h : Valid false x) (s : State) (c : Shift)
    (valid : Valid false s.world) (live : s.live = [pattern c]) (a : Ticket) (b : Bool) :
    advise (history x).2 s.live a (play s.world c a b).note.1 = label c a b := by
  rw [live,(played valid c a b).2]
  unfold advise
  change (true && (predict _ (features a (note b).1 (read (pattern c) a)) && true)) = _
  rw [reuse h c a b]
  cases label c a b <;> rfl

theorem delivery (h : Valid false x) (all : Offers menu ticket)
    (c : Shift) (a : Ticket) (b : Bool) (v : Consent) (m : Bool) :
    let s := ChooseClock.run menu ticket x c
    let r := play s.world c a b
    advise (history x).2 s.live a r.note.1 = answer s.world c a b ∧
    serve (history x).2 s c a b v m = outcome (label c a b) v := by
  obtain ⟨z,w⟩ := found h all c
  have u := (played z c a b).1
  have e := exactAdvice h _ c z w a b
  refine ⟨e.trans (paid z c a b).1.symm,?_⟩
  unfold serve
  dsimp only
  rw [e]
  have o := outcomes u v m
  cases q : label c a b
  · exact o.2
  · rw [q] at o
    exact o.1

-- When the selector alone reads the other half of the archive, there
-- is still a split on the other advance at the relevant outer ticket.
private theorem noAgreement (h : Valid false x) (b : Bool) :
    advise (history x).2 (afterReport b) (branch b) (note false).1 = false := by
  unfold advise fit
  rw [(actual h).2.2]
  cases b <;> rfl

theorem lostVisit (h : Valid false x) (all : Offers menu ticket)
    (c k : Shift) (diff : label k mid true ≠ label c mid true)
    (v : Consent) (m : Bool) :
    let s := one menu ticket x c
    let prev := (one menu ticket x k).live
    let missed := again menu ticket s c prev
    let a := branch (label c mid true)
    missed.live.length = 2 ∧
    serve (history x).2 missed c a false v m = (false,1 + v.c.toNat,v.c) := by
  obtain ⟨z,e⟩ := swapMemory h all c k
  have n : (label k mid true == label c mid true) = false := by
    revert diff
    cases label k mid true <;> cases label c mid true <;>
      intro bad <;> first | rfl | exact False.elim (bad rfl)
  rw [n,if_neg Bool.false_ne_true,(first h all c).2] at e
  dsimp only
  refine ⟨(congrArg List.length e).trans (by cases label c mid true <;> rfl),?_⟩
  have p := played z c (branch (label c mid true)) false
  unfold serve
  dsimp only
  rw [e,p.2,noAgreement h]
  exact (outcomes p.1 v m).2

-- A concrete loss on a combination absent even from the earlier jobs.
-- The first answer from s3 chooses the probe, but everything else
-- (including the actual world and update) still belongs to s1.
theorem burden (h : Valid false x) (all : Offers menu ticket) (m : Bool) :
    let s := one menu ticket x s1
    let wrong := again menu ticket s s1 (one menu ticket x s3).live
    serve (history x).2 (ChooseClock.run menu ticket x s1) s1 left false yes m =
      (true,1,true) ∧
    serve (history x).2 wrong s1 left false yes m = (false,2,true) := by
  exact ⟨(delivery h all s1 left false yes m).2,
    (lostVisit h all s1 s3 (fun e => Bool.noConfusion e) yes m).2⟩

-- If the lamp arrives in time, or if C has conditional authority, the
-- same outcomes require neither the old archive nor the two probes.
theorem alternatives (h : Valid false x) (c : Shift) (a : Ticket) (b m : Bool) :
    let r := play x c a b
    act r.world (lit r.world.pair) yes m = outcome (label c a b) yes ∧
    (conditional r.world yes m).2 = outcome (label c a b) yes := by
  have p := (played h c a b).1
  have t := (direct p m).trans
    (show (if !(label c a b) then (false,2,true) else (true,1,true)) =
      outcome (label c a b) yes by cases label c a b <;> rfl)
  exact ⟨t,(withoutHistory p m).trans t⟩

#print axioms delivery
#print axioms lostVisit
#print axioms burden
#print axioms alternatives
end ClockAction
