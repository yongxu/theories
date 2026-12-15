import WhenOrderMatters
import Becoming.SeedReach
import FormationSymmetry

/-! Reuse the original v1 seed and projection results on endogenous
requests. The seed relation in this file is a derived relation, used
only to compute what an exhausted scene will contain. -/
namespace Composite.Invitation
open Generative Becoming.SeedReachProcesses
variable {H : Type*} [Group H] [DecidableEq H]
  {s t : World H} {i j a : H}

def induced (s : World H) : Process H H where
  step p actor out := actor ∈ s.pending ∧ p = s.partner actor ∧ out = s.out actor

omit [DecidableEq H] in
theorem from_seed (s : World H) (a : H) :
    Due s a ↔ FromSeed (induced s) (· ∈ s.here) a := by
  rw [fromSeed_iff_invariant]
  constructor
  · exact fun d P b c => d P ⟨b,fun i p h => c _ i _ ⟨p,rfl,rfl⟩ h⟩
  · intro d P c
    apply d _ c.1
    rintro _ i _ ⟨p,rfl,rfl⟩
    exact c.2 i p

/-- The historical least closure is exact even though the actual
process is non-monotone and spends its own edges along the way. -/
theorem historical_closure {l : List H} (f : Free s)
    (a : Follows s l) (b : Stopped (follow s l)) (x : H) :
    x ∈ (follow s l).here ↔ FromSeed (induced s) (· ∈ s.here) x :=
  ((endpoint f a b).1 _).trans (from_seed _ _)

def ownActions : Process (World H) H where
  step s i t := Open s i ∧ t = advance s i

theorem literal_path {l : List H} :
    Trace ownActions s l t ↔ Follows s l ∧ t = follow s l := by
  induction l generalizing s with
  | nil => rw [trace_nil_iff]; exact ⟨fun e => ⟨trivial,e.symm⟩,fun e => e.2.symm⟩
  | cons i l ih =>
    rw [trace_cons_iff]
    constructor
    · rintro ⟨_,⟨o,rfl⟩,h⟩
      exact ⟨⟨o,(ih.mp h).1⟩,(ih.mp h).2⟩
    · rintro ⟨⟨o,f⟩,e⟩
      exact ⟨_,⟨o,rfl⟩,ih.mpr ⟨f,e⟩⟩

theorem internal_quiet (z : Stopped s) (l : List H) :
    Feasible ownActions s l ↔ l = [] := by
  constructor
  · rintro ⟨_,p⟩
    exact idle_end z (literal_path.mp p).1
  · rintro rfl; exact ⟨_,.nil _⟩

/-- A request label reveals the requester only. The contact and loss
labels are separate interventions, never enabled by a hidden policy. -/
inductive Event (H : Type*) where
  | contact : H → H → Event H
  | loss : H → Event H
  | own : H → Event H

def among : Process (World H) (Event H) where
  step s a t := match a with
    | .contact x y => enabled s.here x y ∧ t = meet s x y
    | .loss u => u ∈ s.here ∧ t = drop s u
    | .own i => Open s i ∧ t = advance s i

theorem tryThree {x y u : H} :
    Feasible among s [.contact x y,.loss u,.own i] ↔
    enabled s.here x y ∧ u ∈ (meet s x y).here ∧ Open (drop (meet s x y) u) i := by
  constructor
  · simp only [Feasible,trace_cons_iff,trace_nil_iff,among]
    rintro ⟨_,_,⟨o,rfl⟩,_,⟨h,rfl⟩,_,⟨r,_⟩,_⟩
    exact ⟨o,h,r⟩
  · rintro ⟨o,h,r⟩
    exact ⟨_,.cons ⟨o,rfl⟩ (.cons ⟨h,rfl⟩ (.cons ⟨r,rfl⟩ (.nil _)))⟩

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Generative

/-- A different next response, even if the only visible result of an
own move is whether the requester can act. -/
def testWord (d x : Bool) : List (Invitation.Event G) :=
  let p := put d U (traceItem d)
  [.contact p.1 p.2,.loss (missing x),.own (traceItem d)]

theorem separates (d x : Bool) :
    Feasible among (complete d x) (testWord d x) ∧
    ¬Feasible among (complete d (!x)) (testWord d x) := by
  unfold testWord
  dsimp only
  rw [tryThree,tryThree]
  refine ⟨⟨(recontact d x).1,?_,(alter d x).1.1⟩,fun h => other_loss d x _ h.2.2⟩
  change missing x ∈ (relay d x).here
  rw [(recontact d x).2.2.2.1,(settled d x).1]
  cases d <;> cases x <;> decide

/-- Endpoints have identical matter and identical feasible own words.
Any summary preserving feasibility with interventions separates them. -/
theorem open_distinction (d : Bool) :
    (∀ l, Feasible ownActions (complete d true) l ↔ Feasible ownActions (complete d false) l) ∧
    ∀ {R : Type*} (q : Local → R) (Q : Process R (Invitation.Event G)),
      (∀ s l, Feasible among s l ↔ Feasible Q (q s) l) →
      q (complete d true) ≠ q (complete d false) := by
  constructor
  · intro l
    rw [internal_quiet (complete_stop d true),internal_quiet (complete_stop d false)]
  · intro R q Q h
    obtain ⟨p,n⟩ := separates d true
    exact feasible_difference_implies_projection_difference h p n

end Composite.Possibility.Four.Echo
