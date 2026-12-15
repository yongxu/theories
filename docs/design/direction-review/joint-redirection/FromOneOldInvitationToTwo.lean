import IfSomeoneElseIsAlreadyWaiting

/-! Reach both sides of the two-record examples by the same successful histories. Only an additional failed attempt distinguishes each pair. No preloaded records or marks. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

def front (risk : Bool) : Script M :=
  if risk then Pending.before false ++ [(b,g),(u,e)] else Pending.before true

def rest (risk : Bool) : Script M :=
  if risk then [(u,e),(f,key 4),(b,g),(f,key 4)] else []

def extraPair (risk : Bool) := if risk then (g,u) else (u,b)
def background : Notes M := {(b,g)}
def additions (risk more : Bool) :=
  front risk ++ ((if more then [extraPair risk] else []) ++ rest risk)

def endStock (risk : Bool) := if risk then complete else now true
def commonField (risk : Bool) := bare source (additions risk false)
def debt (risk more : Bool) :=
  if more then insert (extraPair risk) background else background

theorem justOneMiss (risk more : Bool) :
    run source (additions risk more) = endStock risk ∧
    requests source ∅ (additions risk more) = debt risk more ∧
    bare source (additions risk more) = commonField risk := by
  refine ⟨?_,?_,?_⟩
  · cases risk <;> cases more <;> decide
  · cases risk <;> cases more <;> decide
  cases more with
  | false => rfl
  | true =>
    have miss : ¬enabled (run source (front risk)) (extraPair risk).1 (extraPair risk).2 :=
      by cases risk <;> decide
    let s := run source (front risk)
    let x := (extraPair risk).1
    let y := (extraPair risk).2
    have state : step s x y = s := if_neg miss
    have field (μ : Field M) : tick s μ x y = μ := if_neg miss
    simp only [commonField,bare,additions,if_true,Bool.false_eq_true,if_false,List.nil_append,
      List.singleton_append,sequence]
    change written s (written source (fun _ => fresh) (front risk)) ((x,y)::rest risk) = _
    rw [written,field,state]

theorem canArise (risk more : Bool) :
    let p := firstPlace (additions risk more)
    (process p).Reach p ⟨endStock risk,commonField risk,debt risk more,[]⟩ := by
  obtain ⟨st,notes,mem⟩ := justOneMiss risk more
  intro p
  rw [← st,← mem,← notes]
  have path := replay p (additions risk more) [] source (fun _ => fresh) ∅
  rw [List.append_nil] at path
  exact path

theorem earlierThanAlone :
    ¬ byThen (endStock false) u b 0 ∧
    changesWith (endStock false) (commonField false) background u b 0 := by
  have on : enabled (endStock false) b g := stillAvailable
  have helpful := (othersCanHelp on (by decide) (commonField false)).2
  rw [show b*g = u by decide] at helpful
  exact helpful

theorem lostDespiteReadiness :
    byThen (endStock true) g u 0 ∧
    ∀ n, ¬changesWith (endStock true) (commonField true) background g u n := by
  have on : enabled (endStock true) b g := by decide
  have lose := (othersCanPrevent on (by decide) (commonField true)).2
  rw [show b*g = u by decide] at lose
  exact lose

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
