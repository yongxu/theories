import FuturePolicy
import JointLoss

/-!
# Identical post-state information can conceal loss in a transition

Take any range closed under an unreported physical relation. A single
request permits waiting or making one such move. Compare to waiting
alone. The old observations agree after every request. Which source
could reach which result differs.
-/

namespace HiddenMove

open Dao.Core.Handoff Dao.Core.Guarantee Dao.Core.Unfolding
open Dao.Core.Persistence Responsible Possibility

universe u
variable {S : Type u} (r q : S → S → Prop) (X : Range S)

def channel : Channel S PUnit PUnit PUnit where
  move _ := ⟨fun s _ t => s = t ∨ r s t⟩
  report _ _ _ _ := ⟨⟩

def Closed := ∀ s, X.mem s → ∀ t, r s t → X.mem t

def same (Y : Range S) := ∀ s, Y.mem s ↔ X.mem s

def requests (_ : Range S) (_ : PUnit.{u+1}) := True

theorem enabled (Y : Range S) (d a : PUnit) :
    Common (channel r) Y d a := fun s _ => ⟨s,.inl rfl⟩

theorem unchanged (stay : Closed r X) {Y Z : Range S} (sameY : same X Y)
    (d a : PUnit) (step : ((observed (channel r)).move d).step Y a Z) :
    same X Z := by
  rcases step with ⟨_,_,_,rfl⟩
  intro t
  constructor
  · rintro ⟨s,hs,move,_⟩
    have start := (sameY _).mp hs
    exact move.elim (fun eq => eq ▸ start) (stay _ start t)
  · exact fun h => ⟨t,(sameY _).mpr h,.inl rfl,rfl⟩

/-- In particular this holds both ways with the wait-only channel. -/
theorem oldGuarantees (left : Closed r X) (right : Closed q X) :
    Transfers (observed (channel r)) (observed (channel q)) X X := by
  let K := fun I J => same X I ∧ same X J
  refine ⟨K,?_,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  rintro I J ⟨hI,hJ⟩
  refine ⟨fun p ok s m => ok s ((hI s).mpr ((hJ s).mp m)),?_⟩
  intro d a yes
  refine ⟨a,(enabledIff _ _ _ _).mpr (enabled q J d a),?_⟩
  intro Y move
  obtain ⟨Z,step⟩ := yes
  exact ⟨Z,step,unchanged r X left hI d a step,unchanged q X right hJ d a move⟩

/-- All transition obligations, for arbitrarily many requests. -/
theorem responsibleIff (stay : Closed r X) (guard : S → S → Prop) :
    Ready (channel r) requests (fun _ => guard) X ↔
      ∀ s, X.mem s → ∀ t, s = t ∨ r s t → guard s t := by
  constructor
  · intro live
    obtain ⟨_,_,safe,_⟩ :=
      (readyIff (channel r) requests (fun _ => guard) X).mp live ⟨⟩ trivial
    exact safe
  · intro safe
    refine gfpGreatest (K := same X) ?_ X (fun _ => Iff.rfl)
    intro I known d _
    exact ⟨⟨⟩,enabled r I d _,fun s m => safe s ((known s).mp m),fun _ => unchanged r X stay known d _⟩

/-- Even the old bidirectional guarantee transfer cannot settle
whether a particular transition obligation was kept. -/
theorem wait (guard : S → S → Prop) (self : ∀ x, guard x x) :
    Ready (channel (fun _ _ => False)) requests (fun _ => guard) X :=
  (responsibleIff _ X (fun _ _ _ h => h.elim) guard).mpr
    (fun s _ _ step => step.elim (fun e => e ▸ self s) False.elim)

open FuturePolicy Horizon

/-- For a fixed physical system, the structural hypothesis of
FuturePolicy.fromTests is also necessary if the decision procedure is
to work for all channels, priorities and requests. Necessity already
follows from a single request, action and report. -/
theorem boundary {D : Intrinsic.System S} (h : D.Laws) (k : Nat) :
    Helly D (fun e : D.Event => e.val) (k+1) ↔
      ∀ (R A O : Type u) (L : Channel S R A O) (due : Range S → R → Prop)
        (want : R → S → List D.Event → Prop) (start : Range S),
        Physical D L → Menu L due →
        ((∃ rule, Serves L due (protect D (fun e => e.val) want) start rule) ↔
        ∀ n, through L due (inspect D (fun e => e.val) want k) n start) := by
  constructor
  · exact fun joint _ _ _ L due want start steps menu =>
      fromTests D L due h joint steps menu want start
  · intro exactForAll
    apply (FutureEvents.arityIff h k).mp
    intro x y _ step xs possible short
    let edge (s t : S) := s = x ∧ t = y
    let here : Range S := ⟨fun _ => True,x,trivial⟩
    let want (_ : PUnit.{u+1}) (s : S) (us : List D.Event) := s = x ∧ us = xs
    let a := fun e : D.Event => e.val
    have closed : Closed edge here := fun _ _ _ _ => trivial
    have steps : Physical D (channel edge) := by
      rintro d s b t (eq | ⟨hx,hy⟩)
      · exact eq ▸ Intrinsic.System.Reach.refl s
      · rw [hx,hy]
        exact .ofStep step
    have menu : Menu (channel edge) requests := by
      intro _ _ _
      exact ⟨[⟨⟩],fun ⟨⟩ _ => .head _⟩
    have limited : Ready (channel edge) requests (inspect D a want k) here := by
      apply (responsibleIff _ _ closed (inspect D a want k ⟨⟩)).mpr
      rintro s _ t move us ⟨rfl,rfl⟩ old vs sub len
      rcases move with rfl | ⟨_,rfl⟩
      · exact old vs sub (Nat.le_succ_of_le len)
      · exact short vs sub len
    have ok := (exactForAll _ _ _ _ _ want here steps menu).mpr (finite _ _ _ limited)
    have full := (policyIff _ _ _ _).mpr ok
    have all := (responsibleIff _ _ closed (protect D a want ⟨⟩)).mp full
    exact all x trivial y (.inr ⟨rfl,rfl⟩) xs ⟨rfl,rfl⟩ possible

section Sharp

open JointLoss FuturePolicy

variable (k : Nat)

def change (s t : State k) := s = (sys k).root ∧ t = first k

def rangeHere : Range (State k) :=
  ⟨fun s => s = (sys k).root ∨ s = first k,_,.inl rfl⟩

theorem within : Closed (change k) (rangeHere k) :=
  fun _ _ _ h => .inr h.2

theorem physical : Physical (sys k) (channel (change k)) := by
  rintro d s a t (eq | ⟨u,v⟩)
  · exact eq ▸ Intrinsic.System.Reach.refl s
  · rw [u,v]
    exact .ofStep (lost k).1

theorem bothWays :
    Transfers (observed (channel (change k))) (observed (channel (fun _ _ => False)))
      (rangeHere k) (rangeHere k) ∧
    Transfers (observed (channel (fun _ _ => False))) (observed (channel (change k)))
      (rangeHere k) (rangeHere k) :=
  ⟨oldGuarantees _ _ _ (within k) (fun _ _ _ h => h.elim),
    oldGuarantees _ _ _ (fun _ _ _ h => h.elim) (within k)⟩

def allGroups (_ : PUnit) (_ : State k) (_ : List (sys k).Event) := True

/-- The old tests cannot distinguish these channels even recursively.
A one-slot menu, an actual step of the reconstructed system and every
short test can still conceal loss. No policy repairs the longer test. -/
theorem shortMisses :
    Ready (channel (change k)) requests (inspect (sys k) (origin k) (allGroups k) k)
      (rangeHere k) ∧
    ¬ Ready (channel (change k)) requests (protect (sys k) (origin k) (allGroups k))
      (rangeHere k) := by
  constructor
  · apply (responsibleIff _ _ (within k)
      (inspect (sys k) (origin k) (allGroups k) k ⟨⟩)).mpr
    intro s _ t step xs _ ok us sub len
    rcases step with rfl | ⟨_,rfl⟩
    · exact ok us sub (Nat.le_succ_of_le len)
    · exact small k us len
  · intro works
    have safe := (responsibleIff _ _ (within k)
      (protect (sys k) (origin k) (allGroups k) ⟨⟩)).mp works
    have no := (lost k).2.2.2
    exact no (safe _ (.inl rfl) _ (.inr ⟨rfl,rfl⟩) _ trivial (lost k).2.2.1)

end Sharp

#print axioms enabled
#print axioms unchanged
#print axioms oldGuarantees
#print axioms responsibleIff
#print axioms wait
#print axioms boundary
#print axioms within
#print axioms physical
#print axioms bothWays
#print axioms shortMisses

end HiddenMove
