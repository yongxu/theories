import Possibility
import Identity
import Meeting

/-!
# What failed to remain possible?

Pass from arbitrary questions to events reconstructed from reachability.
For every lost continuation, locate a fork along that very continuation
where the original new event and another event can no longer coexist.
-/

namespace FutureEvents

open Intrinsic Intrinsic.System Possibility

universe u v
variable {S : Type u} {E : Type v} {D : System S}

theorem fromPresentation (p : Presentation D E) (a : E → S)
    (identifies : ∀ x e, p.seen x e ↔ D.Reach (a e) x) : Basis D a := by
  classical
  refine ⟨fun e => p.laws.rooted _,?_⟩
  intro x _
  obtain ⟨xs,finite⟩ := p.finite x
  refine ⟨xs.filter (fun e => decide (p.seen x e)),fun t => ?_⟩
  rw [p.reach_iff]
  constructor
  · exact fun h e m => (identifies t e).mp (h e (of_decide_eq_true (List.mem_filter.mp m).2))
  · exact fun h e he => (identifies t e).mpr
      (h e (List.mem_filter.mpr ⟨finite e he,decide_eq_true he⟩))

/-- The origins are obtained from the bare relation. -/
theorem basis (h : D.Laws) : Basis D (fun e : D.Event => e.val) :=
  fromPresentation h.presentation _ (fun _ _ => Iff.rfl)

theorem arityIff (h : D.Laws) (k : Nat) :
    Detects D (fun e : D.Event => e.val) k ↔ Helly D (fun e : D.Event => e.val) (k+1) :=
  detectsIff (basis h)

theorem atomicTests (h : D.Laws) {x y : S} (xy : D.Reach x y) {k : Nat}
    (c : Helly D (fun e : D.Event => e.val) (k+1)) :
    (∀ p, Persistent D p → May D x p → May D y p) ↔
      ∀ us : List D.Event, us.length ≤ k →
        Can D (fun e => e.val) x us → Can D (fun e => e.val) y us :=
  (keepsIff D x y).symm.trans (keepsShort (basis h) c (h.rooted _) xy)

/-- The critical step lies on a route to t, not elsewhere in the system. -/
private theorem pivot {x y t : S} (can : D.Bounded y x) (path : D.Reach x t)
    (lost : ¬ D.Bounded y t) :
    ∃ z v, D.Reach x z ∧ D.step z v ∧ D.Reach v t ∧ D.Bounded y z ∧ ¬ D.Bounded y v := by
  induction path with
  | refl => exact (lost can).elim
  | @tail z t xz step ih =>
    by_cases ok : D.Bounded y z
    · exact ⟨z,t,xz,step,.refl _,ok,lost⟩
    · obtain ⟨a,b,xa,ab,bz,yes,no⟩ := ih ok
      exact ⟨a,b,xa,ab,bz.tail step,yes,no⟩

/-- Defer the original occurrence until just before the loss.
At that fork either event can happen next; taking the first precludes
the other forever. The state t is still reachable by taking the other.
The case z = x is allowed. -/
def Conflict (D : System S) (x y t : S) :=
  ∃ z u v a b, D.Reach x z ∧ D.Join y z u ∧ D.Reach v t ∧
    D.LastStep x y a ∧ D.LastStep z u a ∧ D.LastStep z v b ∧
    ¬ May D u (fun w => D.Present w b)

theorem conflictIff (h : D.Laws) {x y t : S} (step : D.step x y) (path : D.Reach x t) :
    ¬ D.Bounded y t ↔ Conflict D x y t := by
  constructor
  · intro lost
    obtain ⟨z,v,xz,zv,vt,ok,blocked⟩ := pivot ⟨y,.refl _,.ofStep step⟩ path lost
    have notYet : ¬ D.Reach y z := fun yz => blocked ⟨v,yz.tail zv,.refl _⟩
    obtain ⟨u,join,zu⟩ := (h.transport_iff step xz notYet).mp ok
    obtain ⟨a,absent,add⟩ := (h.step_iff_adds _ _).mp step
    have fresh : ¬ D.Present z a := by
      intro za
      apply notYet
      exact (h.reach_iff_present _ _).mpr fun e m => ((add e).mp m).elim
        (fun xe => Reach.trans xe xz) (fun eq => eq.symm ▸ za)
    have ya := (add a).mpr (.inr rfl)
    obtain ⟨b,before,other⟩ := (h.step_iff_adds _ _).mp zv
    refine ⟨z,u,v,a,b,xz,join,vt,⟨step,absent,ya⟩,⟨zu,fresh,Reach.trans ya join.1⟩,
      ⟨zv,before,(other b).mpr (.inr rfl)⟩,?_⟩
    rintro ⟨w,uw,bw⟩
    apply blocked
    refine ⟨w,join.1.trans uw,(h.reach_iff_present v w).mpr ?_⟩
    intro e m
    exact ((other e).mp m).elim (fun ze => Reach.trans ze (join.2.1.trans uw))
      (fun eq => eq.symm ▸ bw)
  · rintro ⟨z,u,v,a,b,_,join,vt,_,_,⟨zv,_,vb⟩,no⟩ ⟨w,yw,tw⟩
    have vw := vt.trans tw
    exact no ⟨w,join.2.2 w yw ((Reach.ofStep zv).trans vw),Reach.trans vb vw⟩

/-- A local exclusion at some reachable reordering is both necessary
and sufficient for losing *any* persistent possibility at this step.
The witness is the same occurrence, not an unrelated fork. -/
theorem lossIff (h : D.Laws) {x y : S} (step : D.step x y) :
    ¬ Keeps D x y ↔
      ∃ z u v a, D.Reach x z ∧ D.Join y z u ∧ D.LastStep x y a ∧
        D.LastStep z u a ∧ D.step z v ∧ D.Neighbor u v := by
  constructor
  · intro lost
    apply Classical.byContradiction
    intro no
    apply lost
    intro t path
    apply Classical.byContradiction
    intro clash
    obtain ⟨z,u,v,a,b,xz,join,_,orig,delayed,other,blocked⟩ :=
      (conflictIff h step path).mp clash
    apply no
    refine ⟨z,u,v,a,xz,join,orig,delayed,other.1,
      (h.exclusive delayed.1 other.1).mpr ?_⟩
    rintro ⟨w,uw,vw⟩
    exact blocked ⟨w,uw,Reach.trans other.2.2 vw⟩
  · rintro ⟨z,u,v,a,xz,join,_,delayed,zv,neighbors⟩ keep
    obtain ⟨w,yw,vw⟩ := keep v (xz.tail zv)
    exact (h.exclusive delayed.1 zv).mp neighbors
      ⟨w,join.2.2 w yw ((Reach.ofStep zv).trans vw),vw⟩

#print axioms fromPresentation
#print axioms basis
#print axioms arityIff
#print axioms atomicTests
#print axioms conflictIff
#print axioms lossIff

end FutureEvents
