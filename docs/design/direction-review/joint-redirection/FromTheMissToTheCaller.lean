import ADeadlineFromTheOutcome
import ContactEvidence

/-! When a failed attempt is noticed, which subsequent exchanges could actually carry that distinction to the person who can use it? -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

open InTime.Spread

/-- The site noticing an unsuccessful attempt. The Boolean fact
carried by 'clear' is that this attempt has not been spent. -/
def access (i : M) (_ : Unit) := i = g
def clear (j : Bool) (_ : Unit) := j = false

def capable (V : Type) (route : Script M) :=
  ∃ (read : (Unit → Prop) → M → V) (flow : List (Contact M V)),
    respects access read ∧ orderOf flow = route ∧
    ∃ π, Readiness.Works present
      (fun j x => (live (marks j x),InTime.Spread.run flow (read (clear j)) x)) fitNow needed π

/-- The order of these exchanges is fixed here. Their implementation,
state and encoding are arbitrary. -/
theorem onlyAlong {route : Script M} {V : Type} (can : capable V route) :
    toDate route access (key 4) () := by
  obtain ⟨read,flow,localRead,rfl,w⟩ := can
  by_contra no
  apply (additional (fun j => InTime.Spread.run flow (read (clear j)))).mp w
  exact stillLocal flow localRead _ _ _ (by rintro ⟨⟩ h;exact (no h).elim)

theorem oneBitIff (route : Script M) :
    capable Bool route ↔ toDate route access (key 4) () := by
  refine ⟨onlyAlong,fun delivered => ?_⟩
  refine ⟨allHere access,route.map compareAt,localBit access,
    by simp [InTime.Spread.orderOf,List.map_map,Function.comp_def,compareAt],?_⟩
  apply (additional (fun j => InTime.Spread.run (route.map compareAt) (allHere access (clear j)))).mpr
  rw [gathered,gathered]
  intro eq
  have good := (here (toDate route access) (clear false) (key 4)).mpr (fun _ _ => rfl)
  rw [eq] at good
  exact Bool.false_ne_true ((here _ _ _).mp good () delivered).symm

/-- Extract the opportunities after the possible failed contact
from the schedules themselves. No step in this tail uses g. -/
def tailCalls : Script M := [(f,key 4),(key 4,d),(key 4,d)]
def firstCalls : Script M := making ++ [(c,f),(f,d),(f,key 4)]

theorem extracted :
    before false = firstCalls ++ tailCalls ∧
    before true = firstCalls ++ [(b,g)] ++ tailCalls ∧
    record (Composite.run source firstCalls) tailCalls = tailCalls.map some ∧
    (∀ p ∈ tailCalls, g ≠ p.1 ∧ g ≠ p.2 ∧ g ≠ p.1*p.2) := by
  decide

theorem cannotTell (V : Type) : ¬capable V tailCalls := by
  intro can
  have out := onlyAlong can
  have diff : key 4 ≠ g ∧ f ≠ g ∧ d ≠ g := by decide
  simp [toDate,tailCalls,joinAt,access,diff.1,diff.2.1,diff.2.2] at out

def tell := (g,key 4)

theorem contactChanges :
    capable Bool (tailCalls ++ [tell]) ∧ capable Bool (tailCalls ++ [tell,tell]) := by
  have no : g ≠ key 4 ∧ g ≠ d ∧ g ≠ f := by decide
  constructor <;> rw [oneBitIff] <;>
    simp [toDate,tailCalls,tell,joinAt,access,no.1,no.2.1,no.2.2]

/-- Genuine interactions change the material too. The forward
direction can leave a new product temporarily. The reverse would
break an existing possibility. -/
theorem whatItCosts (j : Bool) :
    let t := now j
    enabled t g (key 4) ∧ g*key 4 ∉ t ∧
      step t g (key 4) = insert (g*key 4) t ∧
      step t (key 4) g = t.erase f ∧ f ∈ t ∧
      Composite.run t [tell,tell] = t ∧
      written t (marks j) [tell,tell] = marks j := by
  have basic : ∀ t ∈ ({now false} : Finset (State M)), enabled t g (key 4) ∧ g*key 4 ∉ t ∧
      step t g (key 4) = insert (g*key 4) t ∧ step t (key 4) g = t.erase f ∧ f ∈ t := by
    decide
  have mem : now j ∈ ({now false} : Finset (State M)) :=
    mem_singleton.mpr (by cases j;exact rfl;exact identical.1)
  obtain ⟨on,blank,add,cut,old⟩ := basic (now j) mem
  have msg : (marks j g).sent = true ∧ marks j (g*key 4) = fresh := by
    cases j <;> decide
  have one : tick (now j) (marks j) g (key 4) = marks j := by
    rw [tick,if_pos on]
    funext x
    by_cases p : x = g
    · subst x
      rw [sendSide,send,← msg.1]
    by_cases q : x = key 4
    · subst x
      rw [getSide _ on.2.2,msg.1,(readyHere j).2.2.1]
      rfl
    by_cases r : x = g*key 4
    · subst x
      rw [clearProduct _ on.2.2,msg.2]
    exact untouched _ _ p q r
  refine ⟨on,blank,add,cut,old,Composite.undo ..,?_⟩
  change tick (step (now j) g (key 4)) (tick (now j) (marks j) g (key 4)) g (key 4) = _
  rw [one,tick,if_pos (Composite.stay on)]
  rwa [tick,if_pos on] at one

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
