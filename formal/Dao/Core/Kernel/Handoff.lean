import Dao.Core.Kernel.Guarantee

set_option genInjectivity false

/-!
# Transfer on the evidence left by actual moves

**Main theorem.** `handoffIff`: every greatest-fixed-point positive test holding at every reachable source range transfers to the target system if and only if `Covers` holds at every reachable source range.

No report with an empty preimage is a successor. A handoff may occur at
any reachable source record. At that point the recipient gets precisely
the prior compatible with the record. Subsequent actions and sensors may
be different. Atoms range over all predicates of the common physical state.
-/

namespace Dao.Core.Kernel.Handoff

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Guarantee

universe u
variable {S D A B O M : Type u}

/-- A nonempty range of possibilities. -/
structure Range (S : Type u) where
  mem : S → Prop
  witness : ∃ s, mem s

structure Channel (S D A O : Type u) where
  move : D → Process S A
  report : D → S → A → S → O

variable (L : Channel S D A O) (R : Channel S D B M)

def Common (X : Range S) (d : D) (a : A) :=
  ∀ s, X.mem s → Enabled (L.move d) s a

def after (X : Range S) (d : D) (a : A) (o : O) (t : S) :=
  ∃ s, X.mem s ∧ (L.move d).step s a t ∧ L.report d s a t = o

/-- Only an observation made on a real step can give a successor. -/
def observed : System (Range S) A D (S → Prop) where
  ask p X := ∀ t, X.mem t → p t
  move d := ⟨fun X a Y => Common L X d a ∧
    ∃ o, ∃ h : ∃ t, after L X d a o t, Y = ⟨after L X d a o, h⟩⟩

theorem enabledIff (X : Range S) (d : D) (a : A) :
    Enabled ((observed L).move d) X a ↔ Common L X d a := by
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · intro h
    obtain ⟨s, hs⟩ := X.witness
    obtain ⟨t, st⟩ := h s hs
    exact ⟨_, h, L.report d s a t, ⟨t, s, hs, st, rfl⟩, rfl⟩

/-- Before seeing the next report, choose a single response. Each
possible report must leave no possibilities outside some source report.
It need not identify the original event or encode its message. -/
def Covers (X : Range S) :=
  ∀ d a, Common L X d a → ∃ b, Common R X d b ∧
    ∀ m, (∃ t, after R X d b m t) → ∃ o, ∀ t, after R X d b m t → after L X d a o t

/-- Source histories with arbitrary requests. -/
def histories : Process (Range S) (D × A) :=
  ⟨fun X da Y => ((observed L).move da.1).step X da.2 Y⟩

/-- A narrower range after handoff may enable additional actions.
We need only support the ones that were available before. -/
theorem fromCoverage (start : Range S)
    (cover : ∀ X, Reach (histories L) start X → Covers L R X)
    {X Y : Range S} (reach : Reach (histories L) start X)
    (sub : ∀ s, Y.mem s → X.mem s) :
    Transfers (observed L) (observed R) X Y := by
  let K := fun I J : Range S =>
    Reach (histories L) start I ∧ ∀ s, J.mem s → I.mem s
  refine ⟨K, ?_, reach, sub⟩
  rintro I J ⟨path, inc⟩
  refine ⟨fun _ yes s hs => yes s (inc s hs), ?_⟩
  intro d a onA
  have common := (enabledIff L I d a).mp onA
  obtain ⟨b, onB, fit⟩ := cover I path d a common
  refine ⟨b, (enabledIff R J d b).mpr (fun s hs => onB s (inc s hs)), ?_⟩
  rintro _ ⟨_, m, live, rfl⟩
  have widen (t : S) : after R J d b m t → after R I d b m t := by
    rintro ⟨s, hs, st, seen⟩
    exact ⟨s, inc s hs, st, seen⟩
  obtain ⟨t, ht⟩ := live
  obtain ⟨o, all⟩ := fit m ⟨t, widen t ht⟩
  let next : Range S := ⟨after L I d a o, ⟨t, all t (widen t ht)⟩⟩
  have step : ((observed L).move d).step I a next :=
    ⟨common, o, next.witness, rfl⟩
  exact ⟨next, step, path.trans (Reach.ofStep (a := (d,a)) step), fun y hy => all y (widen y hy)⟩

/-- One layer of questions suffices for necessity. The atom queried at
the next step is the entire range left by the matching source report. -/
theorem coverageOfTransfer (X : Range S)
    (tr : Transfers (observed L) (observed R) X X) : Covers L R X := by
  obtain ⟨K, sim, here⟩ := tr
  intro d a onA
  obtain ⟨b, onB, fit⟩ := (sim X X here).2 d a ((enabledIff L X d a).mpr onA)
  refine ⟨b, (enabledIff R X d b).mp onB, ?_⟩
  intro m live
  obtain ⟨_, ⟨_,o,prior,rfl⟩, rel⟩ := fit ⟨after R X d b m, live⟩
    ⟨(enabledIff R X d b).mp onB, m, live, rfl⟩
  exact ⟨o, (sim _ _ rel).1 (after L X d a o) (fun _ h => h)⟩

/-- An exact local condition for *all* subsequent positive recursive
questions at *every* reachable handoff. No control over impossible
histories is required. -/
theorem handoffIff (start : Range S) :
    (∀ X, Reach (histories L) start X →
      ∀ (V : Type u) (e : V → Test D (S → Prop) V) (v : V),
        Gfp (unfoldTest (observed L) e) (v,X) → Gfp (unfoldTest (observed R) e) (v,X)) ↔
    ∀ X, Reach (histories L) start X → Covers L R X := by
  constructor
  · intro h X path
    exact coverageOfTransfer L R X ((transfersIff _ _ X X).mpr (h X path))
  · intro h X path
    exact (transfersIff _ _ X X).mp (fromCoverage L R start h path (fun _ p => p))

/-- Hold the physical process and requested action fixed. Only the
reading of its result changes. -/
def sensor (P : Process S D) (q : S → O) : Channel S D PUnit O :=
  ⟨fun d => ⟨fun s _ t => P.step s d t⟩, fun _ _ _ t => q t⟩

def Possible (P : Process S D) (X : Range S) (d : D) (t : S) :=
  ∃ s, X.mem s ∧ P.step s d t

/-- With the operation fixed, a failure is witnessed by two possible
results of the *same* feasible request. The initial states may differ.
No comparison outside that range is needed. -/
theorem sensorIff (P : Process S D) (q : S → O) (r : S → M) (X : Range S) :
    Covers (sensor P q) (sensor P r) X ↔
      ∀ d, (∀ s, X.mem s → Enabled P s d) →
        ∀ x y, Possible P X d x → Possible P X d y → r x = r y → q x = q y := by
  constructor
  · rintro h d onD x y ⟨i,hi,ix⟩ ⟨j,hj,jy⟩ same
    obtain ⟨b,_,fit⟩ := h d PUnit.unit onD
    have hx : after (sensor P r) X d b (r x) x := ⟨i,hi,ix,rfl⟩
    obtain ⟨_,all⟩ := fit (r x) ⟨x,hx⟩
    obtain ⟨_,_,_,ex⟩ := all x hx
    obtain ⟨_,_,_,ey⟩ := all y ⟨j,hj,jy,same.symm⟩
    exact ex.trans ey.symm
  · intro localTest d a onD
    refine ⟨PUnit.unit, onD, ?_⟩
    rintro m ⟨x,i,hi,ix,ex⟩
    refine ⟨q x, ?_⟩
    rintro y ⟨j,hj,jy,ey⟩
    exact ⟨j,hj,jy,localTest d onD y x ⟨j,hj,jy⟩ ⟨i,hi,ix⟩ (ey.trans ex.symm)⟩

/-- A single known discrepancy gives a one-request separating question.
At the successor one must be able to assert an old reading with certainty.
The formula allows the answer to depend on the report actually received. -/
def identifies (d : D) (q : S → O) : Test D (S → Prop) D :=
  .ensure d (.any fun o => .atom (fun y => q y = o))

theorem sensorSeparation (P : Process S D) (q : S → O) (r : S → M)
    (X : Range S) (d : D) (onD : ∀ s, X.mem s → Enabled P s d)
    {x y : S} (hx : Possible P X d x) (hy : Possible P X d y)
    (same : r x = r y) (apart : q x ≠ q y) :
    holds (observed (sensor P q)) (fun _ => False) (identifies d q) X ∧
    ¬ holds (observed (sensor P r)) (fun _ => False) (identifies d q) X := by
  constructor
  · refine ⟨PUnit.unit, (enabledIff _ X d _).mpr onD, ?_⟩
    rintro _ ⟨_,o,_,rfl⟩
    refine ⟨o, ?_⟩
    rintro _ ⟨_,_,_,eq⟩
    exact eq
  · rintro ⟨b,_,know⟩
    obtain ⟨i,hi,ix⟩ := hx
    obtain ⟨j,hj,jy⟩ := hy
    have hit : after (sensor P r) X d b (r x) x := ⟨i,hi,ix,rfl⟩
    obtain ⟨o,answer⟩ := know ⟨_,⟨x,hit⟩⟩ ⟨onD,r x,⟨x,hit⟩,rfl⟩
    exact apart ((answer x hit).trans (answer y ⟨j,hj,jy,same.symm⟩).symm)

end Dao.Core.Kernel.Handoff
