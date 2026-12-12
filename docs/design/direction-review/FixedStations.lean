import ThroughVote

/-!
# Every relative placement of the two stations

The moving lamp votes on entry and once more on exit. It does not
wait for a partner. At some offsets the second lamp's final vote
*changes* the orbit predicted by a simultaneous-release model.
Here every such vote is counted.
-/

namespace FixedStations

open Dao.Core.LocalRegeneration EncounterTrace WorkReserve WornPaths
open TwoDrops ThroughVote TrialTimes Restart PairRelay

def Works (h z : Int) := ∀ u b p, Ready u b → Settles u (cue h z p)
def Fits (h z : Int) := (h = 2 ∨ h = -2) ∧ (z = 2 ∨ z = 1+h)

private theorem lost (h z : Int) (p : Bool)
    (no : Same (second h p) dark) : ¬ Works h z := by
  have three : Same (third h p) dark := by
    apply singleDies
    intro i j a b
    rw [no] at a b
    exact (of_decide_eq_true (show decide (i = address (!p)+h) = true from a)).trans
      (of_decide_eq_true (show decide (j = address (!p)+h) = true from b)).symm
  have black (n : Nat) : cue h z p (n+3) = false := by
    have e : Same (evolve (third h p) n) dark := by
      induction n with
      | zero => exact three
      | succ n ih => exact ih.step
    rw [ThroughVote.after,e]
    rfl
  intro all
  have u := initial false p p p p p
  have e := (afterFour u (fun n => (black (n+3)).trans (black (n+1)).symm)).mp (all _ _ p u)
  rw [(firstTwo h z p).1,(firstTwo h z p).2,black 1,black 2] at e
  unfold Good at e
  cases p <;> revert e <;> decide

def Small (h : Int) := h = -3 ∨ h = -2 ∨ h = 0 ∨ h = 2 ∨ h = 3

theorem limited {h z : Int} (w : Works h z) : Small h := by
  have possible (p : Bool) : ∃ i, second h p i = true := by
    apply Classical.byContradiction
    intro no
    apply lost h z p _ w
    intro i
    cases e : second h p i
    · rfl
    · exact False.elim (no ⟨i,e⟩)
  obtain ⟨i,l⟩ := possible false
  obtain ⟨j,r⟩ := possible true
  change step (TwoDrops.pair (2+h) 1) i = true at l
  change step (TwoDrops.pair (1+h) 2) j = true at r
  rw [lit] at l r
  unfold close at l r
  unfold Small
  omega

def atTwo (h : Int) (p : Bool) : State :=
  sites (if h = -3 then [0]
    else if h = -2 then (if p then [0,1] else [-1,2])
    else if h = 0 then [0,3]
    else if h = 2 then (if p then [1,4] else [2,3])
    else [3])

private theorem early {h : Int} (e : Small h) (p : Bool) :
    Same (second h p) (atTwo h p) := by
  rcases e with rfl|rfl|rfl|rfl|rfl <;> cases p <;> exact checked rfl (fun _ => rfl)

/-- Whole-line supports after the last moving lamp and one step later. -/
def stages (h : Int) (p : Bool) : List Int × List Int :=
  if h = -3 then (if p then ([-2,1],[-1,0]) else ([-1],[]))
  else if h = -2 then (if p then ([-1,2],[0,1]) else ([0,1],[-1,2]))
  else if h = 0 then (if p then ([1,2,4],[0,2,3]) else ([-1,1,2],[0,1,3]))
  else if h = 2 then (if p then ([2,3],[1,4]) else ([1,4],[2,3]))
  else (if p then ([4],[]) else ([2,5],[3,4]))

def four (h : Int) (p : Bool) := sites (stages h p).2
def five (h : Int) (p : Bool) :=
  sites (if (stages h p).2.isEmpty then [] else (stages h p).1)

set_option maxHeartbeats 1000000 in
private theorem table {h : Int} (e : Small h) (p : Bool) :
    Same (third h p) (sites (stages h p).1) ∧
    Same (step (sites (stages h p).1)) (four h p) ∧
    Same (step (four h p)) (five h p) ∧ Same (step (five h p)) (four h p) := by
  have w : Same (third h p) (step (fun i => atTwo h p i || decide (i = address (!p)+h))) := by
    apply Same.step
    intro i
    exact congrArg (fun v => v || decide (i = address (!p)+h)) (early e p i)
  refine ⟨w.trans ?_,?_⟩ <;> rcases e with rfl|rfl|rfl|rfl|rfl <;> cases p
  all_goals first | exact checked rfl (fun _ => rfl) | exact ⟨checked rfl (fun _ => rfl),
    checked rfl (fun _ => rfl),checked rfl (fun _ => rfl)⟩

private theorem later {h : Int} (e : Small h) (p : Bool) (z : Int) :
    cue h z p 4 = four h p z ∧ cue h z p 5 = five h p z ∧
    ∀ n, cue h z p (n+6) = cue h z p (n+4) := by
  obtain ⟨a,b,c,d⟩ := table e p
  have q := a.step.trans b
  have r := q.step.trans c
  rw [ThroughVote.after h z p 1,ThroughVote.after h z p 2]
  refine ⟨q z,r z,fun n => ?_⟩
  have cycle : Same (evolve (third h p) (n+3)) (evolve (third h p) (n+1)) := by
    induction n with
    | zero => exact r.step.trans (d.trans q.symm)
    | succ n ih => exact ih.step
  rw [ThroughVote.after h z p (n+3),ThroughVote.after h z p (n+1)]
  exact cycle z

def Both (h z : Int) := Good false (four h false z) (five h false z) ∧
  Good true (four h true z) (five h true z)

private theorem reduced {h : Int} (e : Small h) (z : Int) : Works h z ↔ Both h z := by
  have ok {u : Device} {b : Bool} (start : Ready u b) (p : Bool) :
      Settles u (cue h z p) ↔ Good b p (!p) ∨ Good b (four h p z) (five h p z) := by
    obtain ⟨a,b,c⟩ := later e p z
    apply (afterFour start c).trans
    rw [(firstTwo _ _ _).1,(firstTwo _ _ _).2,a,b]
  constructor
  · intro w
    have agree (p : Bool) : Good p (four h p z) (five h p z) := by
      have a := initial false p p p p p
      exact ((ok a p).mp (w _ _ _ a)).resolve_left (by unfold Good; cases p <;> decide)
    exact ⟨agree false,agree true⟩
  · rintro ⟨l,r⟩ u b p a
    apply (ok a p).mpr
    cases b <;> cases p
    · exact Or.inr l
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr r

private theorem classify {h : Int} (e : Small h) (z : Int) : Both h z ↔ Fits h z := by
  rcases e with rfl|rfl|rfl|rfl|rfl <;>
    simp [Both,Good,four,five,sites,stages,Fits] <;> omega

theorem exact (h z : Int) : Works h z ↔ Fits h z := by
  constructor
  · intro w
    have e := limited w
    exact (classify e z).mp ((reduced e z).mp w)
  · intro f
    have e : Small h := by unfold Small; unfold Fits at f; omega
    exact (reduced e z).mpr ((classify e z).mpr f)

#print axioms limited
#print axioms later
#print axioms exact

end FixedStations
