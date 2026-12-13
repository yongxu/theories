import Signal
import PaidCourse

/-!
The distinction on the old two-wallet machine is operational. Which
requirement could be met by the *first* successful use, before any
earlier use? A fresh timestamp and a change of phase do not answer it.
-/
namespace Correction.Signal
open Correction.Paid Study Becoming
noncomputable section

abbrev Place := Node Site Bool H

/-- A finite, actually payable course. Even a failed intervening use
is excluded. This tests a possibility, not knowledge of the answer. -/
inductive CanServe (g : Setup) (i : Bool) : Frame → Prop
  | finish {u v} : (machine g).move.step u .use v → v.actual.body = .marked (!i) →
      CanServe g i u
  | earlier {u v a} : (machine g).move.step u a v → a ≠ .use → CanServe g i v →
      CanServe g i u

def sameWork (g : Setup) (u v : Frame) := ∀ i, CanServe g i u ↔ CanServe g i v

/-- The old operation really supplied the opportunity to inspect
a different requirement, restoring both accounts. -/
def delivered (g : Setup) (u : Frame) (a : Act) (v : Frame) :=
  ∃ i, a = .use ∧ u.actual.body = .installed i i ∧ v.actual.body = .marked (!i) ∧
    v.actual.cash false = u.actual.cash false + 2 ∧
    v.actual.cash true = u.actual.cash true + 1 ∧ funded v 2 2 ∧
    offer g u.actual .inspect = none ∧
    (machine g).allowed (fun _ => True) v .inspect

variable (g : Setup)

def question : Question Site Bool Act H := ⟨fun _ => True, sameWork g, delivered g⟩
abbrev work := (machine g).course (question g)

def need : Site → Bool
  | .marked i | .faded i | .openForWrite i | .installed i _ => i
  | .failed => false

def remaining : Site → Nat
  | .marked _ => 3
  | .faded _ => 2
  | .openForWrite _ => 1
  | .installed .. | .failed => 0

theorem receipt {u v : Frame} {a : Act} :
    (machine g).move.step u a v ↔
      ∃ c, offer g u.actual a = some c ∧ paidFor u.actual c ∧ v = arrive g u c := by
  constructor
  · rintro ⟨o,x,r,y,hy,rfl⟩
    obtain ⟨c,l,p,e⟩ := (runIff ..).mp r
    cases e
    simp [machine, Dao.Analysis.Probability.diracDist] at hy
    subst y
    exact ⟨c,l,p,rfl⟩
  · rintro ⟨c,l,p,rfl⟩
    exact ⟨_,_,(runIff ..).mpr ⟨c,l,p,rfl⟩,_,
      by simp [machine, Dao.Analysis.Probability.diracDist],rfl⟩

private theorem beforeUse {u v : Frame} {a : Act} (step : (machine g).move.step u a v)
    (early : a ≠ .use) :
    need u.actual.body = need v.actual.body ∧ remaining v.actual.body < remaining u.actual.body := by
  obtain ⟨c,l,_,rfl⟩ := (receipt g).mp step
  cases e : u.actual.body <;> cases a <;> simp [offer,e] at l early
  all_goals
    first | subst c | obtain ⟨_, eq⟩ := l; subst c
    simp [arrive,post,bill,need,remaining]

private theorem afterUse {u v : Frame} (step : (machine g).move.step u .use v)
    (live : v.actual.body ≠ .failed) : delivered g u .use v := by
  obtain ⟨c,l,b,rfl⟩ := (receipt g).mp step
  cases e : u.actual.body with
  | installed i r =>
    by_cases correct : i = r
    · subst r
      simp [offer,e] at l
      subst c
      have lft := b false
      have rgt := b true
      simp [bill,Funded.clears] at lft rgt
      refine ⟨i, rfl, e, rfl, rfl, ?_, ?_, by simp [offer,e], ?_⟩
      · simp [arrive,post,bill]
      · simp [funded,arrive,post,bill]
        omega
      · rw [enabled]
        refine ⟨bill (.openForWrite (!i)) (!i) [-2] [], rfl, ?_⟩
        simp [paidFor,arrive,post,bill,Funded.clears]
        omega
    · simp [offer,e,correct] at l
      subst c
      exact (live rfl).elim
  | _ => simp [offer,e] at l

theorem identifies {i : Bool} {u : Frame} (h : CanServe g i u) :
    need u.actual.body = i := by
  induction h with
  | finish step endAt =>
    obtain ⟨j,_,old,new,_⟩ := afterUse g step (by rw [endAt]; nofun)
    rw [old]
    have eq := Site.marked.inj (new.symm.trans endAt)
    simpa [need] using eq
  | earlier step early _ ih => exact (beforeUse g step early).1.trans ih

variable {g} {D : Place → Prop} {π : Cell → Act}

private theorem notFailed (h : (work g).Safe D π) {x : Place}
    (hx : (work g).Reached D π x) : x.2.actual.body ≠ .failed := by
  intro fail
  obtain ⟨c,l,_⟩ := (enabled ..).mp (h _ hx)
  cases π x.1 <;> simp [offer,fail] at l

/-- No promise of a successful use is assumed in the old safety test.
It follows here by descent and by extending the chosen public action. -/
theorem possible (h : (work g).Safe D π) {x : Place} (hx : (work g).Reached D π x) :
    CanServe g (need x.2.actual.body) x.2 := by
  obtain ⟨y,edge⟩ := (work g).next _ _ (h _ hx)
  have step : (machine g).move.step x.2 (π x.1) y.2 := edge.1
  have hy := Course.Reached.after hx edge
  by_cases use : π x.1 = .use
  · rw [use] at step
    obtain ⟨i,_,old,new,_⟩ := afterUse g step (notFailed h hy)
    rw [old]
    exact .finish step new
  · obtain ⟨same,drop⟩ := beforeUse g step use
    rw [same]
    exact .earlier step use (possible h hy)
termination_by remaining x.2.actual.body

theorem workIff (h : (work g).Safe D π) {x y : Place} (hx : (work g).Reached D π x)
    (hy : (work g).Reached D π y) :
    sameWork g x.2 y.2 ↔ need x.2.actual.body = need y.2.actual.body := by
  have test (v : Place) (hv : (work g).Reached D π v) (i : Bool) :
      CanServe g i v.2 ↔ need v.2.actual.body = i :=
    ⟨identifies g, fun e => e ▸ possible h hv⟩
  exact ⟨fun same => (test _ hx _).mp ((same _).mpr (possible h hy)),
    fun eq i => by rw [test _ hx, test _ hy, eq]⟩

/-- An explicit certificate. Every supported safe run on this machine
has a new opportunity within four actions, including a possible wait. -/
def proofFor (g : Setup) (D : Place → Prop) (π : Cell → Act) : Course.Certificate Place :=
  ⟨(work g).Reached D π, fun u => ∃ i, u.2.actual.body = .marked i,
    fun u => remaining u.2.actual.body⟩

theorem covers (h : (work g).Safe D π) : (work g).Covers D π (proofFor g D π) := by
  refine ⟨fun _ hx => .start hx, ?_⟩
  intro x hx
  change (work g).Reached D π x at hx
  refine ⟨h _ hx, ?_⟩
  intro y edge
  have step : (machine g).move.step x.2 (π x.1) y.2 := edge.1
  have hy := Course.Reached.after hx edge
  refine ⟨hy, ?_⟩
  by_cases use : π x.1 = .use
  · rw [use] at step
    have delivery := afterUse g step (notFailed h hy)
    obtain ⟨i,_,old,new,_⟩ := afterUse g step (notFailed h hy)
    refine ⟨fun _ => ⟨?_,?_,!i,new⟩, fun same => ?_⟩
    · change delivered g x.2 (π x.1) y.2
      rwa [use]
    · rintro ⟨_, e⟩
      rw [old] at e
      contradiction
    · have eq := (workIff h hx hy).mp same
      simp [old,new,need] at eq
  · have move := beforeUse g step use
    exact ⟨fun diff => (diff ((workIff h hx hy).mpr move.1)).elim, fun _ => move.2⟩

theorem passingEverywhere : (work g).Produces D π ↔ (work g).Safe D π :=
  ⟨And.left, fun h => (covers h).sound⟩

variable (g)

theorem fromAny (B : Cell) :
    (∃ π, (work g).Produces (fromBelief B) π) ↔ ok g B := by
  constructor
  · exact fun ⟨_, h⟩ => (machine g).necessaryForPassing (question g) h
  · intro h
    letI : Nonempty Act := ⟨.wait⟩
    obtain ⟨π, good⟩ := (machine g).controller (fun _ => True)
    exact ⟨π, passingEverywhere.mpr (((machine g).fromCell (question g)).mpr (good B h))⟩

theorem fullBoundary :
    (∃ π, (work g).Produces (fromBelief (initialCell g)) π) ↔
    g.report = true ∧ g.permit = true ∧ 2 ≤ g.left ∧ 2 ≤ g.right :=
  (fromAny g _).trans (boundary g)

theorem afterWaiting (l : 0 ≤ g.left) (r : 0 ≤ g.right) :
    let z : H 1 := Fin.cons false Fin.elim0
    (∀ i, ((machine g).experiment.records i 1).w (some z) = 1) ∧
    ¬ ∃ π, (work g).Produces (fromBelief ((machine g).belief 1 z)) π :=
  ⟨(actualWait g l r).1, mt (fromAny g _).mp (actualWait g l r).2⟩

end
#print axioms receipt
#print axioms identifies
#print axioms possible
#print axioms workIff
#print axioms covers
#print axioms passingEverywhere
#print axioms fromAny
#print axioms fullBoundary
#print axioms afterWaiting
end Correction.Signal
