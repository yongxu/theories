import EncounterStart
import EncounterChoice

/-!
# Relaying a reference without appointing a founder

A visit contains a main contact, possibly a check of the other line, then
the prescribed maintenance. Reordering at its boundary is physical routing,
not a shared port label. No previous report is fed to the next visitor.
-/

namespace EncounterSuccession

open Dao.Core.LocalRegeneration hiding run
open EncounterTrace EncounterRenewal EncounterStart EncounterChoice

/-- A visit is indexed by the real source of its main contact (evaluator
only) and whether the second write, if needed, is available. -/
abbrev Visit := Bool × Bool

def order (i : Bool) (x : Pair) := if i then (x.2,x.1) else x

def visit (x : Pair) (v : Visit) : Result :=
  let z := run (policy v.2) (turn (order v.1 x) true false)
  { z with state := order v.1 z.state }

def hand (x : Pair) (v : Visit) := (visit x v).state
def virgin (p q : Bool) : Pair := (fresh p,fresh q)

def Named (r due : Bool) := Condition (!r) r due

private theorem swap {x : Pair} {a b due : Bool} (h : Condition a b due x) :
    Condition b a due (x.2,x.1) :=
  ⟨h.2.1,h.1,fun bad => h.2.2 ⟨bad.2,bad.1⟩⟩

/-- The name is supplied only to the theorem, never to the visitor. -/
theorem establish {x : Pair} (init : Initial false false x) (v : Visit) :
    (visit x v).here = true ∧ Named v.1 false (hand x v) := by
  have h : Condition false false false x := init
  rcases v with ⟨i,full⟩
  cases i
  · have k := manage full h
    exact ⟨k.1,k.2.1⟩
  · have k := manage full (swap h)
    exact ⟨k.1,swap k.2.1⟩

def owed (r : Bool) (v : Visit) := (v.1 != r) && !v.2

theorem relay {r due : Bool} {x : Pair} (ok : Named r due x) (v : Visit) :
    (visit x v).here = (v.1 == r) ∧ Named r (owed r v) (hand x v) := by
  rcases v with ⟨i,full⟩
  cases i
  · have k := manage full ok
    cases r <;> exact ⟨k.1,k.2.1⟩
  · have k := manage full (swap ok)
    cases r <;> exact ⟨k.1,swap k.2.1⟩

def outstanding (r : Bool) (w : List Visit) := w.foldl (fun _ v => owed r v) false

/-- No cross-visit state other than the two lines. After the first visit
the *last main contact and its budget* determine outstanding service. -/
theorem history (p q : Bool) (first : Visit) (w : List Visit) :
    Named first.1 (outstanding first.1 w)
      (w.foldl hand (hand (virgin p q) first)) := by
  have go (x : Pair) (d : Bool) (h : Named first.1 d x) :
      Named first.1 (w.foldl (fun _ v => owed first.1 v) d) (w.foldl hand x) := by
    induction w generalizing d x with
    | nil => exact h
    | cons v w ih => exact ih _ _ (relay h v).2
  exact go _ false (establish (x := virgin p q)
    ⟨⟨p,fun _ => rfl⟩,⟨q,fun _ => rfl⟩,fun h => Bool.noConfusion h.1⟩ first).2

theorem darkIffDue {r due : Bool} {x : Pair} (h : Named r due x) (i : Bool) :
    register (side x i) = ((i == r) && due) := by
  obtain ⟨⟨p,a⟩,⟨q,b⟩,_⟩ := h
  cases i
  · change register x.1 = _
    unfold register right
    rw [a 1,a 2]
    cases r <;> cases due <;> cases p <;> rfl
  · change register x.2 = _
    unfold register right
    rw [b 1,b 2]
    cases r <;> cases due <;> cases q <;> rfl

/-- A concrete report from the last visitor, following the founding visit
and any number of intervening visits with varying resources. -/
def receipt (p q give pay : Bool) (w : List Visit) (h : Scene) : Report :=
  let x := w.foldl hand (hand (virgin p q) (h.first,give))
  ⟨(logbook h).1,(logbook h).2.2.2,(visit x (h.last,pay)).here⟩

theorem sameReport (p q give pay : Bool) (w : List Visit) (h : Scene) :
    receipt p q give pay w h = report (fun _ => false) [] h := by
  have last := (relay (history p q (h.first,give) w) (h.last,pay)).1
  unfold receipt report
  dsimp only
  rw [last, recurrent]

theorem sameChoice (p q give pay : Bool) (w : List Visit) (h : Scene) (x y : Bool) :
    covered h x y ↔ y = reply (summarize (receipt p q give pay w h)) x := by
  rw [sameReport]
  exact act (fun _ => false) [] h x y

/-- When a reference already exists and both sides are in service, a main
hit on it takes one tick. A different main contact takes two. Observe the
phase at either fixed line before and after an isolated visit. -/
def padded (z : Result) := if z.here then turn z.state false false else z.state

private theorem zero {s : State} {m p : Bool} (h : Same s (base m p)) : s 0 = p := by
  rw [h]
  cases m <;> cases p <;> rfl

private theorem timing {x : Pair} {m : Bool} (h : Initial m (!m) x) :
    let z := run visitor (turn x true false)
    ((z.state.1 0 != x.1 0) = m ∧ (z.state.2 0 != x.2 0) = m) ∧
    Same (padded z).1 x.1 ∧ Same (padded z).2 x.2 := by
  obtain ⟨⟨p,l⟩,⟨q,r⟩,_⟩ := h
  have f := post (due := false) (m := m) l
  have g := idle (due := false) (m := !m) r
  have read : dark (central (hit x.1)) = m := (oneWrite f).1
  have e (k : Bool) : (!(!k)) = k := by cases k <;> rfl
  dsimp only
  rw [unfoldVisit]
  dsimp only
  rw [read]
  cases m
  · have a := idle (due := false) (m := true) (p := !p) f
    have b := post g
    have check : dark (central (hit (step x.2))) = true := (oneWrite b).1
    rw [check]
    have left := ((oneWrite (m := false) (p := !(!p)) a).2.2 _).mpr rfl
    have right := ((oneWrite b).2.2 _).mpr rfl
    rw [e] at left right
    have u := left.trans l.symm
    have v := right.trans r.symm
    refine ⟨⟨?_,?_⟩,u,v⟩
    · change (addAt (step (hit x.1)) _ 0 != x.1 0) = false
      rw [u 0]
      cases x.1 0 <;> rfl
    · change (addAt (hit (step x.2)) _ 0 != x.2 0) = false
      rw [v 0]
      cases x.2 0 <;> rfl
  · have left := ((oneWrite f).2.2 _).mpr rfl
    have u := idle (due := false) (m := true) left
    have v := idle g
    rw [e] at u v
    refine ⟨⟨?_,?_⟩,u.trans l.symm,v.trans r.symm⟩
    · change (addAt (hit x.1) _ 0 != x.1 0) = true
      rw [zero left,zero l]
      cases p <;> rfl
    · change (step x.2 0 != x.2 0) = true
      rw [zero (m := false) g,zero r]
      cases q <;> rfl

/-- A single clock comparison discloses whether the last *main* visitor
used the reference. One idle tick on the short branch removes the entire
physical difference at handoff, not an external log of the visit. -/
theorem lastVisit {r : Bool} {x : Pair} (ok : Named r false x) (i j : Bool) :
    let z := visit x (i,true)
    (side z.state j 0 != side x j 0) = (i == r) ∧ Same (side (padded z) j) (side x j) := by
  have flip (b : Bool) : (!(!b)) = b := by cases b <;> rfl
  cases i
  · have b : Initial (!r) (!(!r)) x := by rw [flip r]; exact ok
    obtain ⟨⟨l,t⟩,u,v⟩ := timing b
    cases j
    · exact ⟨by cases r <;> exact l,u⟩
    · exact ⟨by cases r <;> exact t,v⟩
  · have b : Initial r (!r) (x.2,x.1) := swap ok
    obtain ⟨⟨l,t⟩,u,v⟩ := timing b
    have comm (z : Result) :
        padded {z with state := (z.state.2,z.state.1)} = ((padded z).2,(padded z).1) := by
      unfold padded
      cases z.here <;> rfl
    dsimp only [visit]
    change _ ∧ Same (side (padded { run (policy true) (turn (order true x) true false) with
      state := (_,_) }) j) _
    rw [comm]
    cases j
    · exact ⟨by cases r <;> exact t,v⟩
    · exact ⟨by cases r <;> exact l,u⟩

#print axioms lastVisit
#print axioms establish
#print axioms relay
#print axioms history
#print axioms darkIffDue
#print axioms sameReport
#print axioms sameChoice

end EncounterSuccession
