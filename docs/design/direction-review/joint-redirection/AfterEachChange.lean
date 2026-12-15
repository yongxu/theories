import NoPermanentSpeaker

/-! Read out the answer, withdraw an earlier result, or replace a site. The list specifies events to consider, not a set of simultaneous actions. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

inductive Event where
  | ask (i : Bool)
  | toggle (i : Bool)
  | replace (pair : Fin 8) (order : Fin 6)

theorem distinctChoices : Function.Injective key :=
  fun x y => (by decide : ∀ a b, key a = key b → a = b) x y

/-- On a request the first operand comes only from current activity.
The two other kinds of events are external interventions. To rotate
the system one needs to access the old operation, its producing pair,
and the next formation sequence. -/
def handlesAll (t : State M) (μ : Field M) : List Event → Prop
  | [] => ∃! x, active t μ x
  | .ask i :: more =>
    (∃! x, active t μ x) ∧
    ∀ x, active t μ x →
      let p := talk i x
      (firstRead t p = true ↔ goal i ∈ t) ∧
      endsAt t t (insert (goal i) t) 2 p ∧
      handlesAll (finish t 2 p) (written t μ (path t 2 p)) more
  | .toggle i :: more =>
    let L := [pairOf i]
    Live t L ∧ (goal i ∈ run t L ↔ goal i ∉ t) ∧
    handlesAll (run t L) (written t μ L) more
  | .replace m o :: more =>
    (∃! n, active t μ (key n)) ∧
    ∀ n, active t μ (key n) →
      let leave := [startPair n]
      let L := startPair n :: prep m o
      run t leave = t.erase (key n) ∧
      (¬∃ x, active (run t leave) (written t μ leave) x) ∧
      Live t L ∧ run t L = insert (key m) (t.erase (key n)) ∧
      active (run t L) (written t μ L) (key m) ∧
      handlesAll (run t L) (written t μ L) more

theorem beyond {μ : Field M} {t : State M} {n : Fin 8} (h : stays n t μ)
    (events : List Event) : handlesAll t μ events := by
  induction events generalizing n t μ with
  | nil => exact chosen h
  | cons event rest ih =>
    cases event with
    | ask i =>
      refine ⟨chosen h,fun x now => ?_⟩
      obtain ⟨first,endAt,next⟩ := h.answer now i
      exact ⟨first,endAt,ih next⟩
    | toggle i =>
      have on := enabledMore (oldWithin h.1) (oldPair i).1
      refine ⟨⟨on,trivial⟩,?_,ih (h.change i)⟩
      rw [run,run,step,if_pos on,(oldPair i).2,target]
    | replace m o =>
      refine ⟨⟨n,⟨h.1.2.2,(solo h).1⟩,fun j here => distinctChoices (actualName h here)⟩,
        fun j here => ?_⟩
      have eq := distinctChoices (actualName h here)
      subst j
      obtain ⟨lost,no⟩ := unmade h
      obtain ⟨all,endAt,next⟩ := canReplace h m o
      exact ⟨lost,noAnswer no,all,endAt,⟨next.1.2.2,(solo next).1⟩,ih next⟩

theorem fromTheBeginning (n : Fin 8) (o : Fin 6) {i j : Fin 6} (le : i ≤ j)
    (events : List Event) :
    let L := making ++ arrange n o i j
    handlesAll (run source L) (bare source L) events :=
  beyond (everyOrder n o le) events

/-- The same two material changes, with the same intermediate
stock and the same two successful attempts, need not preserve
who is still able to answer. -/
def prior := making ++ arrange 3 1 0 0
def ordinary := prior ++ [(a,h),(a,h)]
def substituted := prior ++ [(c,f),(c,f)]

theorem identicalSteps :
    v ∈ run source prior ∧ a*h = v ∧ c*f = v ∧
    Live (run source prior) [(a,h),(a,h)] ∧ Live (run source prior) [(c,f),(c,f)] ∧
    run source (prior ++ [(a,h)]) = (run source prior).erase v ∧
    run source (prior ++ [(c,f)]) = (run source prior).erase v ∧
    run source ordinary = run source prior ∧ run source substituted = run source prior := by
  simp only [Live]
  decide

theorem otherIntervention :
    active (run source substituted) (bare source substituted) f ∧
    active (run source substituted) (bare source substituted) (key 3) ∧ f ≠ key 3 := by
  unfold active
  decide

theorem twoWaysBack :
    (∃! x, active (run source ordinary) (bare source ordinary) x) ∧
    ¬∃! x, active (run source substituted) (bare source substituted) x := by
  have initial : stays 3 (run source prior) (bare source prior) :=
    everyOrder 3 1 (le_rfl : (0 : Fin 6) ≤ 0)
  constructor
  · rw [ordinary,bare,sequence,Composite.append]
    exact chosen ((initial.change true).change true)
  intro ok
  exact otherIntervention.2.2 (ok.unique otherIntervention.1 otherIntervention.2.1)

end JointDecision.Attempts.Futures.Handoff.Shared
