import ConcernTransfer
import OnlineReading

/-!
# Compare the two questions on *the same* history

A static ranking orders the current labels. An explanation by
achievable ends orders sets of attainable facts. The facts must be
visible in the labels. Their attainability need not be.
-/
set_option autoImplicit false
namespace RouteConcern

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin
open Beforehand Prospective ReadingRoute OnlineReading RouteRecord
open ConcernTransfer SignedChoices

universe u v
variable {S : Type u} {V : Type v} {D : System S} (s : Sequence D)
  {f : (S → Prop) → Prop} {a : S} {d : S → V} {report : S → Bool}

def row (n : Nat) : Concern.Record S where
  offered := D.step (s.atTime n)
  picked := fun x => s.atTime (n+1) = x
  rejected := s.reject n
  somePick := ⟨_,rfl⟩
  pickOffered := fun e => e ▸ s.step n
  rejectOffered := s.available n _

def history : Concern.History S := fun o => ∃ i, o = row s i

theorem steps (m : Move S) :
    (∃ n, m ∈ Ongoing.log s n) ↔ ∃ i, m = Ongoing.move s i := by
  constructor
  · rintro ⟨n,h⟩
    induction n with
    | zero => cases h
    | succ n ih =>
      cases h with
      | head => exact ⟨n,rfl⟩
      | tail _ k => exact ih k
  · rintro ⟨i,rfl⟩
    exact ⟨i+1,.head _⟩

def profile (D : System S) (f : (S → Prop) → Prop) (x : S) (p : S → Prop) :=
  f p ∧ May D x p

def contains (a b : (S → Prop) → Prop) := ∀ p, b p → a p

theorem agrees :
    ExplainsAll s f ↔ (∀ p, f p → Persistent D p) ∧
      ∀ o, history s o → Concern.Agrees (profile D f) contains o o.offered := by
  let H := history s
  let r := EvidenceClosure.Preserves (DisclosedEnds.future D) f
  have cmp (x y : S) : r x y ↔ contains (profile D f x) (profile D f y) :=
    ⟨fun h p m => ⟨m.1,h p m.1 m.2⟩,fun h p m z => (h p ⟨m,z⟩).2⟩
  have signs' := SignedChoices.signs (menu H) (pick H) (reject H)
    (ConcernTransfer.anchors H) (r := r) (fun _ _ _ h g p m l => h p m (g p m l))
  constructor
  · intro ok
    have rows : SignedChoices.Agrees (menu H) (pick H) (reject H) r := by
      apply signs'.mpr
      constructor
      · rintro x y ⟨⟨o,i,rfl⟩,m,n⟩
        exact (ok (i+1)).2.1 x y ⟨Ongoing.move s i,.head _,m,n⟩
      · rintro x y ⟨⟨o,i,rfl⟩,m,n⟩
        exact (ok (i+1)).2.2 x y ⟨Ongoing.move s i,.head _,n,m⟩
    refine ⟨(ok 0).1,?_⟩
    intro o h
    exact ⟨fun x px y my => (cmp _ _).mp (rows.1 ⟨o,h⟩ x px y my),
      fun x nx best => rows.2 ⟨o,h⟩ x nx fun y my => (cmp _ _).mpr (best y my)⟩
  · rintro ⟨v,all⟩ n
    have rows : SignedChoices.Agrees (menu H) (pick H) (reject H) r :=
      ⟨fun i x p y m => (cmp _ _).mpr ((all _ i.property).1 _ p _ m),
        fun i x b h => (all _ i.property).2 _ b fun y m => (cmp _ _).mp (h y m)⟩
    obtain ⟨pos,neg⟩ := signs'.mp rows
    refine ⟨v,?_,?_⟩
    · rintro x y ⟨m,h,p,e⟩
      obtain ⟨i,rfl⟩ := (steps s m).mp ⟨n,h⟩
      exact pos x y ⟨⟨_,i,rfl⟩,p,e⟩
    · rintro x y ⟨m,h,p,e⟩
      obtain ⟨i,rfl⟩ := (steps s m).mp ⟨n,h⟩
      exact neg x y ⟨⟨_,i,rfl⟩,e,p⟩

theorem asRanking (ok : ExplainsAll s f) : Concern.Fits (profile D f) (history s) :=
  ⟨contains,⟨fun _ _ h => h,fun h g p m => h p (g p m)⟩,((agrees s).mp ok).2⟩

/-- Enough to refute a static rule, including when other records
or unchosen alternatives are present. -/
theorem conflict {n : Nat} {x : S} (bad : s.reject n x)
    (same : d (s.atTime (n+1)) = d x) : ¬ Concern.Fits d (history s) := by
  rintro ⟨r,_,fit⟩
  have h := fit (row s n) ⟨n,rfl⟩
  exact h.2 _ bad fun y m => same ▸ h.1 _ rfl _ m

/-- With one actual refusal to stop, the live/stop bit suffices
as a current ranking, yet no family of persistent goals expressed
by that same bit can account for it. -/
theorem oneBit (obs : RecordsStops a s) (bit : Signal D report)
    {i : Nat} {x : S} (bad : s.reject i x) :
    Concern.Fits report (history s) ∧ ¬ Possible s report := by
  constructor
  · refine ⟨fun a b => b = true → a = true,
      ⟨fun _ h => h,fun h k e => h (k e)⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    have live := (bit _).mpr (goes s (j+1))
    constructor
    · intro t m _ _ _
      exact (show s.atTime (j+1) = t from m) ▸ live
    · intro y d h
      exact ((obs.2 j y).mp d).2 ((bit _).mp (h _ (s.step j) live))
  · rintro ⟨f,ok⟩
    obtain ⟨p,_,v,r,l,d⟩ := reason s report ok ((unionIff s _).mpr ⟨i,bad⟩)
    obtain ⟨u,_,h⟩ := l i
    by_cases y : Live D u
    · have eq := ((bit _).mpr y).trans ((bit _).mpr (goes s i)).symm
      exact d ⟨x,.refl _,v (.ofStep (s.available _ _ bad)) (r u h _ eq)⟩
    · have no := ((obs.2 i x).mp bad).2
      exact d ⟨x,.refl _,r u h x (sameReport bit ⟨fun k => (y k).elim,fun k => (no k).elim⟩)⟩

#print axioms steps
#print axioms agrees
#print axioms asRanking
#print axioms conflict
#print axioms oneBit

end RouteConcern
