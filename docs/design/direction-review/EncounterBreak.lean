import EncounterSuccession

/-!
# A silent failure and a check that is able to expose it

Compare two equally long histories. They agree even on the last main contact
and the last checking contact. A missing *flank* write leaves both lines
marked. Ordinary visitors then agree with themselves, on either line.
-/

namespace EncounterBreak

open Dao.Core.LocalRegeneration hiding run
open EncounterTrace EncounterRenewal EncounterStart EncounterSuccession

/-- A two-tick visit with the incoming line first. This always includes the
checking hit, even in cases in which the ordinary visitor would stop early. -/
def inspectBoth (x : Pair) := turn (turn x true false) false true

def alarm (z : Pair) := register z.1 && register z.2

/-- In both histories the primary is fresh. Omit exactly the flank write:
no write if both are bright, only the central write if the peer is dark. -/
def skipFlank (x : Pair) : Pair :=
  let y := inspectBoth x
  (y.1, if register y.2 then renew y.2 else y.2)

/-- false: wait two ticks. true: establish the other source in two ticks.
In both histories the final, incomplete visit enters from the first side. -/
def past (p q old : Bool) :=
  let x := virgin p q
  if old then hand x (true,true) else turn (turn x false false) false false

private theorem freshProof (p : Bool) : Same (fresh p) (shape false false p) :=
  fun _ => rfl

private theorem initialPair (p q old : Bool) :
    Same (past p q old).1 (shape false false p) ∧
    Same (past p q old).2 (shape false old q) := by
  have a := idle (freshProof p)
  have b := idle (freshProof q)
  have go (v : Bool) : (!(!v)) = v := by cases v <;> rfl
  cases old
  · have f := idle a
    have g := idle b
    rw [go] at f g
    exact ⟨f,g⟩
  · have w := post a
    have f := ((oneWrite w).2.2 _).mpr rfl
    have g := (post (freshProof q)).step.trans (cycles (!q)).2.1
    have r : dark (central (hit (fresh q))) = false := (oneWrite (post (freshProof q))).1
    have t : dark (central (hit (step (fresh p)))) = false := (oneWrite w).1
    rw [go] at f g
    change Same (run visitor (turn (fresh q,fresh p) true false)).state.2 (fresh p) ∧
      Same (run visitor (turn (fresh q,fresh p) true false)).state.1 (once q)
    rw [unfoldVisit]
    dsimp only
    rw [r,t]
    exact ⟨f,g⟩

theorem collapse (p q old : Bool) :
    let z := skipFlank (past p q old)
    Same z.1 (once p) ∧ Same z.2 (once q) := by
  obtain ⟨a,b⟩ := initialPair p q old
  have first := (post a).step.trans (cycles (!p)).2.1
  have second := post (idle b)
  have e (v : Bool) : (!(!v)) = v := by cases v <;> rfl
  rw [e] at first second
  refine ⟨first,?_⟩
  let s := hit (step (past p q old).2)
  change Same (if register s then renew s else s) (once q)
  have d : register s = old := (oneWrite second).1
  rw [d]
  cases old
  · exact second
  · exact ((oneWrite second).2.2 _).mpr rfl

/-- A reader respecting pointwise equality can use *both entire lines*.
The original identity still has no total decoder. -/
theorem cannotRecover (p q : Bool) (decode : Pair → Bool)
    (respects : ∀ x y, Same x.1 y.1 → Same x.2 y.2 → decode x = decode y) :
    ¬ ∀ old, decode (skipFlank (past p q old)) = old := by
  intro ok
  have a := collapse p q false
  have b := collapse p q true
  have eq := respects _ _ (a.1.trans b.1.symm) (a.2.trans b.2.symm)
  exact Bool.noConfusion ((ok false).symm.trans (eq.trans (ok true)))

def Both (x : Pair) := Fits true x.1 ∧ Fits true x.2

/-- No ordinary visit, even with the extra write available, escapes this pair.
Both incoming ports now claim to be the original reference. -/
theorem silent {x : Pair} (bad : Both x) (v : Visit) :
    (visit x v).here = true ∧ Both (hand x v) := by
  have localStep (y : Pair) (h : Both y) (full : Bool) :
      let z := run (policy full) (turn y true false)
      z.here = true ∧ Both z.state := by
    obtain ⟨⟨p,a⟩,⟨q,b⟩⟩ := h
    have d := post (m := true) (due := false) a
    have r : dark (central (hit y.1)) = true := (oneWrite d).1
    dsimp only
    rw [unfoldVisit]
    dsimp only
    rw [r]
    exact ⟨rfl, ⟨_, ((oneWrite d).2.2 _).mpr rfl⟩, ⟨_, b.step.trans (cycles q).2.1⟩⟩
  rcases v with ⟨i,full⟩
  cases i
  · exact localStep x bad full
  · have z := localStep (x.2,x.1) ⟨bad.2,bad.1⟩ full
    exact ⟨z.1,z.2.2,z.2.1⟩

/-- The incoming hit and then a checking hit turn each pre-existing mark
into darkness. This checks membership in the protocol, not channel identity. -/
theorem diagnose {x : Pair} {a b d : Bool}
    (u : ∃ p, Same x.1 (shape d a p)) (v : ∃ q, Same x.2 (shape d b q)) :
    alarm (inspectBoth x) = (a && b) := by
  obtain ⟨p,h⟩ := u
  obtain ⟨q,k⟩ := v
  have first : Same (step (hit x.1)) (used a (!(!p))) := by
    apply (post h).step.trans
    cases a
    · exact (cycles _).2.1
    · exact (cycles _).2.2
  change (register (step (hit x.1)) && register (hit (step x.2))) = _
  rw [(oneWrite first).1,(oneWrite (post (idle k))).1]

/-- When exactly one line is the reference, a deliberate check of both
lines costs two writes to return to full service. This also settles debt. -/
def checkedService (z : Pair) : Result :=
  ⟨(renew z.1,renew z.2),register z.1,[false,true]⟩

theorem checkNamed {x : Pair} {r due : Bool} (ok : Named r due x) :
    alarm (inspectBoth x) = false ∧ Leaves (!r) (checkedService (inspectBoth x)) := by
  have safe := diagnose (a := !r) (b := r) (d := due) ok.1 ok.2.1
  obtain ⟨⟨p,h⟩,⟨q,k⟩,_⟩ := ok
  have l : Same (step (hit x.1)) (used (!r) (!(!p))) := by
    apply (post h).step.trans
    cases r
    · exact (cycles _).2.2
    · exact (cycles _).2.1
  have v := post (idle k)
  have u : (!(!r)) = r := by cases r <;> rfl
  refine ⟨by cases r <;> exact safe,(oneWrite l).1,⟨_,((oneWrite l).2.2 _).mpr rfl⟩,?_⟩
  rw [u]
  exact ⟨_,((oneWrite v).2.2 _).mpr rfl⟩

/-- Explicit new agreement AFTER rejecting the old reference. Bring the
incoming line from two lights to three, the peer from two to four.
An application must invalidate or reconnect any old names separately. -/
def restart (z : Pair) : Pair := (renew z.1,renew (renew z.2))

theorem checkAndRestart {x : Pair} (bad : Both x) :
    alarm (inspectBoth x) = true ∧ Named false false (restart (inspectBoth x)) := by
  refine ⟨diagnose (a := true) (b := true) (d := false) bad.1 bad.2,?_⟩
  obtain ⟨⟨p,a⟩,⟨q,b⟩⟩ := bad
  have l := (post (m := true) (due := false) a).step.trans (cycles (!p)).2.2
  have r := post (m := true) (due := false) (idle (m := true) (due := false) b)
  have onceR := ((oneWrite r).2.2 _).mpr rfl
  exact ⟨⟨_,((oneWrite (m := true) (p := !(!p)) l).2.2 _).mpr rfl⟩,
    ⟨_,((oneWrite (m := false) (p := !(!q)) onceR).2.2 _).mpr rfl⟩,fun h => Bool.noConfusion h.2⟩

#print axioms collapse
#print axioms cannotRecover
#print axioms silent
#print axioms diagnose
#print axioms checkNamed
#print axioms checkAndRestart

end EncounterBreak
