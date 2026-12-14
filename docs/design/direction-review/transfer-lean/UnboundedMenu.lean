import HistoryChecks
import HiddenMove

/-!
# Every finite horizon, no continuing policy

At the first request pick any natural n. Then exactly n further
requests can be met. After that even the sole subsequent action is
disabled. The family of choices is unbounded only at the first step.
Use actual steps on the history tree, where pairwise tests suffice.
-/

namespace UnboundedMenu

open Intrinsic.System Possibility Responsible Horizon FuturePolicy
open Dao.Core.Handoff

def take : Option Nat → Nat → Option Nat → Prop
  | none, a, t => t = some a
  | some 0, _, _ => False
  | some (n+1), a, t => a = 0 ∧ t = some n

def tree : Intrinsic.System (Option Nat) := ⟨none,fun s t => ∃ a, take s a t⟩

def world : Channel tree.History Unit Nat Unit where
  move _ := ⟨fun x a y => tree.history.step x y ∧ take (endpoint x) a (endpoint y)⟩
  report _ _ _ _ := ()

def due (_ : Range tree.History) (_ : Unit) := True

def start : Range tree.History := ⟨(· = tree.history.root),_,rfl⟩

def atState (X : Range tree.History) (s : Option Nat) := ∀ x, X.mem x → endpoint x = s

theorem initial : atState start none := fun _ m => congrArg endpoint m

theorem physical : Physical tree.history world := fun _ _ _ _ m => .ofStep m.1

theorem bound : Helly tree.history (fun e : tree.history.Event => e.val) 2 :=
  (FutureEvents.arityIff tree.history_laws 1).mp (HistoryChecks.histories tree)

private theorem act {X : Range tree.History} {s t : Option Nat} (known : atState X s)
    {a : Nat} (move : take s a t) : Common world X () a := by
  intro x m
  have actual : take (endpoint x) a t := (known x m).symm ▸ move
  obtain ⟨y,xy,eq,_⟩ := history_step_lift_unique (D := tree) x (show tree.step _ t from ⟨a,actual⟩)
  exact ⟨y,xy,eq.symm ▸ actual⟩

private theorem afterStep {X Y : Range tree.History} {s t : Option Nat}
    (known : atState X s) {a : Nat} (move : take s a t)
    (step : ((observed world).move ()).step X a Y) : atState Y t := by
  rcases step with ⟨_,_,_,rfl⟩
  rintro y ⟨x,m,⟨_,hit⟩,_⟩
  rw [known x m] at hit
  cases s with
  | none => exact Eq.trans hit (Eq.symm move)
  | some n =>
    cases n with
    | zero => exact False.elim hit
    | succ _ => exact hit.2.trans move.2.symm

def free (_ : Unit) (_ _ : tree.History) := True

private theorem extend {X : Range tree.History} {s t : Option Nat} (known : atState X s)
    {a n : Nat} (move : take s a t)
    (further : ∀ Y, atState Y t → through world due free n Y) :
    through world due free (n+1) X := by
  change advance world due free _ X
  exact fun () _ => ⟨a,act known move,fun _ _ _ _ => trivial,
    fun Y step => further Y (afterStep known move step)⟩

theorem finiteDepth (n : Nat) : through world due free n start := by
  have enough (k : Nat) (X : Range tree.History) (known : atState X (some k)) :
      through world due free k X := by
    induction k generalizing X with
    | zero => trivial
    | succ k ih => exact extend known (a := 0) (t := some k) ⟨rfl,rfl⟩ ih
  cases n with
  | zero => trivial
  | succ k => exact extend initial (a := k) (t := some k) rfl (enough k)

private theorem more {X : Range tree.History} {s : Option Nat} (known : atState X s)
    (ready : Ready world due free X) :
    ∃ a t Y, take s a t ∧ atState Y t ∧ Ready world due free Y := by
  obtain ⟨a,onA,_,future⟩ := (readyIff world due free X).mp ready () trivial
  obtain ⟨x,m⟩ := X.witness
  obtain ⟨y,_,hit⟩ := onA x m
  rw [known x m] at hit
  obtain ⟨Y,next⟩ := (enabledIff world X () a).mpr onA
  exact ⟨a,endpoint y,Y,hit,afterStep known hit next,future _ next⟩

theorem impossible : ¬ Ready world due free start := by
  have fails (k : Nat) (X : Range tree.History) (known : atState X (some k)) :
      ¬ Ready world due free X := by
    induction k generalizing X with
    | zero =>
      intro live
      obtain ⟨_,_,_,bad,_⟩ := more known live
      exact bad
    | succ k ih =>
      intro live
      obtain ⟨_,t,Y,move,there,next⟩ := more known live
      exact ih Y (move.2 ▸ there) next
  intro live
  obtain ⟨a,t,Y,move,there,next⟩ := more initial live
  exact fails a Y ((show t = some a from move) ▸ there) next

theorem notFinite : ¬ Menu world due :=
  fun menu => impossible ((readyIffAll world due free menu start).mpr finiteDepth)

/-- The failure is already present with no preservation demands;
each request still needs a genuine executable action. -/
theorem limit :
    let a := fun e : tree.history.Event => e.val
    let want := fun (_ : Unit) (_ : tree.History) (_ : List tree.history.Event) => False
    (∀ n, through world due (inspect tree.history a want 1) n start) ∧
      ¬ ∃ rule, Serves world due (protect tree.history a want) start rule := by
  intro a want
  have h : inspect tree.history a want 1 = free := by
    funext _ _ _
    exact propext ⟨fun _ => trivial,fun _ _ no => False.elim no⟩
  have g : protect tree.history a want = free := by
    funext _ _ _
    exact propext ⟨fun _ => trivial,fun _ _ no => False.elim no⟩
  rw [h,g]
  exact ⟨finiteDepth,fun rule => impossible ((policyIff _ _ _ _).mpr rule)⟩

#print axioms initial
#print axioms physical
#print axioms bound
#print axioms finiteDepth
#print axioms impossible
#print axioms notFinite
#print axioms limit

end UnboundedMenu
