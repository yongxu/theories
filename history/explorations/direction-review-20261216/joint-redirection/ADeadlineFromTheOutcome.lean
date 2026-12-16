import AnActionAndItsRemainder

/-! The two allowed alternatives are silence and one immediate request for u. Necessity is tested by running silence through the remaining schedule, not by handing a completion flag to the caller. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

def task : QuietAttempts.System Bool (Call M) (State M) where
  attempts j := record source (before j)
  due := needed
  finish j t := t = after j true
  good _ t := u ∈ t

/-- Exact comparison with the operational success condition on *both*
actions. Whichever action the rule chooses has to work after resuming. -/
theorem succeedsIff {Q : Type*} (read : QuietAttempts.Reader (Call M) Q) :
    read.Valid task ↔
      ∀ j act, (act = true ↔ read.triggers task j) → met j act := by
  constructor
  · rintro ⟨due,safe⟩ j (_|_) choice
    · by_contra fail
      exact Bool.false_ne_true (choice.mpr (due j fail))
    exact (safe j (choice.mp rfl)).2 _ rfl
  intro yes
  constructor
  · intro j need
    by_contra hold
    exact need (yes j false (iff_of_false Bool.false_ne_true hold))
  intro j triggered
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro t eq
  change t = after j true at eq
  subst t
  exact yes j true (iff_of_true rfl triggered)

theorem anyEncodingFails {V Q : Type*} (enc : Call M → V) (rd : QuietAttempts.Reader V Q) :
    ¬ (rd.comap enc).Valid task :=
  QuietAttempts.no_valid_encoded_reader_of_bad_twin (sys := task) (h := true) (k := false)
    (s := after false true) ((needIff true).mpr rfl) indistinguishable.1 rfl
    (fun bad => Bool.false_ne_true ((mustAct false true).mp bad).symm) enc rd

def present (j : Bool) (x : M) := x ∈ now j
def fitNow (j : Bool) (x : M) :=
  active (now j) (marks j) x ∧
  u ∈ run (finish (now j) 2 (talk false x)) (remaining j)

theorem canNow (j : Bool) (x : M) : fitNow j x ↔ x = key 4 ∧ j = true := by
  constructor
  · rintro ⟨who,hits⟩
    have eq := actualName (readyHere j) who
    subst x
    exact ⟨rfl,((mustAct j true).mp hits).symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨available true,(mustAct true true).mpr rfl⟩

def localView (j : Bool) (x : M) :=
  (x,words j x,marks j x,task.visible j)

/-- Even if everyone also learns every successful contact, the
one qualified respondent faces a conflict. -/
theorem noSignal :
    ¬∃ π, Readiness.Works present localView fitNow needed π := by
  apply Readiness.no_works_of_forced_clash (h := true) (h' := false)
    (i := key 4) (j := key 4) ((needIff true).mpr rfl)
  · exact fun x _ ok => ((canNow _ x).mp ok).1
  · exact (available false).1
  · have visible : task.visible true = task.visible false := indistinguishable.1
    simp only [localView,identical.2.2,identical.2.1,visible]
  exact fun ok => Bool.false_ne_true ((canNow _ _).mp ok).2

theorem fromMark {V : Type*} (news : Bool → M → V)
    (diff : news false (key 4) ≠ news true (key 4)) :
    Readiness.Works present (fun j x => (live (marks j x),news j x)) fitNow needed
      (fun pair => pair.1 = true ∧ pair.2 = news true (key 4)) := by
  have single : ∀ j x, present j x → live (marks j x) = true → x = key 4 :=
    fun j x hx yes => actualName (readyHere j) (k := x) ⟨hx,yes⟩
  refine ⟨?_,?_,?_⟩
  · intro j x hx seen
    have e := single j x hx seen.1
    have h : news j x = news true (key 4) := seen.2
    apply (canNow j x).mpr
    refine ⟨e,?_⟩
    cases j
    · rw [e] at h
      exact (diff h).elim
    exact rfl
  · intro j x y hx hy one two
    exact (single j x hx one.1).trans (single j y hy two.1).symm
  intro j req
  obtain rfl := (needIff _).mp req
  exact ⟨key 4,(available true).1,(available true).2,rfl⟩

theorem atCaller {V : Type*} (news : Bool → M → V)
    (works : ∃ π, Readiness.Works present (fun j x => (localView j x,news j x)) fitNow needed π) :
    news false (key 4) ≠ news true (key 4) := by
  intro eq
  apply Readiness.no_works_of_forced_clash (here := present)
    (view := fun j x => (localView j x,news j x)) (ok := fitNow) (due := needed)
    (h := true) (h' := false) (i := key 4) (j := key 4) ((needIff true).mpr rfl)
    (fun x _ ok => ((canNow _ x).mp ok).1) (available false).1 ?_
    (fun ok => Bool.false_ne_true ((canNow _ _).mp ok).2) works
  have visible : task.visible true = task.visible false := indistinguishable.1
  simp only [localView,identical.2.2,identical.2.1,visible,eq]

/-- The distinguishing signal must reach the caller even with
complete success records. It suffices with just each local mark. -/
theorem additional {V : Type*} (news : Bool → M → V) :
    (∃ π, Readiness.Works present (fun j x => (live (marks j x),news j x)) fitNow needed π) ↔
    news false (key 4) ≠ news true (key 4) := by
  constructor
  · intro works eq
    apply Readiness.no_works_of_forced_clash (here := present)
      (view := fun j x => (live (marks j x),news j x)) (ok := fitNow) (due := needed)
      (h := true) (h' := false) (i := key 4) (j := key 4) ((needIff true).mpr rfl)
      (fun x _ ok => ((canNow _ x).mp ok).1) (available false).1 ?_
      (fun ok => Bool.false_ne_true ((canNow _ _).mp ok).2) works
    simp only [identical.2.1,eq]
  exact fun diff => ⟨_,fromMark news diff⟩

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
