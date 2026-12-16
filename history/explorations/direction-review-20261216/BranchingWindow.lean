import Dao.Core.Unit

/-! On image-finite processes, finite modal tests generate the coarsest
window that reads the given atoms and matches each individual successor.
This is the image-finite modal characterization of bisimulation. -/

namespace BranchingWindow

open Dao.Core.Unfolding Dao.Core.JointKernel Dao.Core.Persistence Dao.Core.Unit

universe u v w z
variable {S : Type u} {A : Type v} {C : Type w} {O : Type z}

inductive Test (A : Type v) (C : Type w) where
  | top
  | atom (c : C)
  | neg (f : Test A C)
  | conj (f g : Test A C)
  | may (a : A) (f : Test A C)

def holds (P : Process S A) (ask : C → S → Prop) : Test A C → S → Prop
  | .top, _ => True
  | .atom c, s => ask c s
  | .neg f, s => ¬ holds P ask f s
  | .conj f g, s => holds P ask f s ∧ holds P ask g s
  | .may a f, s => ∃ t, P.step s a t ∧ holds P ask f t

def window (P : Process S A) (ask : C → S → Prop) (s : S) (f : Test A C) : Prop :=
  holds P ask f s

def ImageFinite (P : Process S A) : Prop :=
  ∀ s a, ∃ xs : List S, ∀ t, P.step s a t ↔ t ∈ xs

variable (P : Process S A) (ask : C → S → Prop)

private theorem agrees {s t : S} (h : window P ask s = window P ask t) (f : Test A C) :
    holds P ask f s ↔ holds P ask f t :=
  Iff.of_eq (congrFun h f)

/-- Orient a separating test towards the state we want to keep. -/
private theorem separate {s t : S} (ne : window P ask s ≠ window P ask t) :
    ∃ f, holds P ask f s ∧ ¬ holds P ask f t := by
  classical
  apply Classical.byContradiction
  intro none
  apply ne
  funext f
  apply propext
  constructor
  · intro hs
    exact Classical.byContradiction (fun ht => none ⟨f, hs, ht⟩)
  · intro ht
    exact Classical.byContradiction (fun hs => none ⟨.neg f, hs, fun hn => hn ht⟩)

private theorem separateList (s : S) (xs : List S)
    (diff : ∀ t ∈ xs, window P ask s ≠ window P ask t) :
    ∃ f, holds P ask f s ∧ ∀ t ∈ xs, ¬ holds P ask f t := by
  induction xs with
  | nil => exact ⟨.top, True.intro, fun _ h => nomatch h⟩
  | cons t ts ih =>
    obtain ⟨f,hf,nt⟩ := separate P ask (diff t (.head _))
    obtain ⟨g,hg,ns⟩ := ih (fun v h => diff v (.tail _ h))
    refine ⟨.conj f g, ⟨hf,hg⟩, ?_⟩
    intro v mem hv
    cases mem with
    | head => exact nt hv.1
    | tail _ tail => exact ns v tail hv.2

theorem windowFiberLift (fin : ImageFinite P) : FiberLift P (window P ask) := by
  intro s t eq a v step
  apply Classical.byContradiction
  intro noMatch
  obtain ⟨xs, enum⟩ := fin s a
  obtain ⟨f, yes, no⟩ := separateList P ask v xs (fun w hw same =>
    noMatch ⟨w, (enum w).mpr hw, same.symm⟩)
  obtain ⟨w, hw, hit⟩ := (agrees P ask eq (.may a f)).mpr ⟨v,step,yes⟩
  exact no w ((enum w).mp hw) hit

/-- Every other atom-preserving window with one-step lifting refines this one.
This direction does not require finite branching. -/
theorem coarsest (q : S → O) (lift : FiberLift P q)
    (reads : ∀ s t, q s = q t → ∀ c, ask c s ↔ ask c t)
    {s t : S} (eq : q s = q t) : window P ask s = window P ask t := by
  funext f
  apply propext
  induction f generalizing s t with
  | top => exact Iff.rfl
  | atom c => exact reads s t eq c
  | neg f ih => exact not_congr (ih eq)
  | conj f g ih jh => exact and_congr (ih eq) (jh eq)
  | may a f ih =>
    constructor
    · rintro ⟨v,step,yes⟩
      obtain ⟨w,hw,same⟩ := lift t s eq.symm a v step
      exact ⟨w,hw,(ih same).mpr yes⟩
    · rintro ⟨v,step,yes⟩
      obtain ⟨w,hw,same⟩ := lift s t eq a v step
      exact ⟨w,hw,(ih same).mpr yes⟩

def triple (guard : S → Prop) : Triple S A (Test A C → Prop) :=
  ⟨P, window P ask, guard⟩

theorem asWhole (fin : ImageFinite P) (guard : S → Prop) :
    (triple P ask guard).AsWhole := windowFiberLift P ask fin

/-- Transfer any guard readable through the generated window. -/
theorem bodyIffOuter (fin : ImageFinite P) (guard : S → Prop)
    (readGuard : (Test A C → Prop) → Prop) (reads : ∀ s, guard s ↔ readGuard (window P ask s))
    (s : S) :
    let T := triple P ask guard
    T.body s ↔ ViabilityKernel T.outer (fun r => readGuard r ∧ CanStep T.outer r) (T.window s) :=
  (triple P ask guard).bodyIffOuter readGuard reads (asWhole P ask fin guard) s

/-- In particular the guard may be a single finite test. -/
theorem bodyIffTest (fin : ImageFinite P) (guard : S → Prop) (f : Test A C)
    (reads : ∀ s, guard s ↔ holds P ask f s) (s : S) :
    let T := triple P ask guard
    T.body s ↔ ViabilityKernel T.outer (fun r => r f ∧ CanStep T.outer r) (T.window s) :=
  bodyIffOuter P ask fin guard (fun r => r f) reads s

#print axioms windowFiberLift
#print axioms coarsest
#print axioms asWhole
#print axioms bodyIffOuter
#print axioms bodyIffTest

end BranchingWindow
