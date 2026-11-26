import Becoming.EndogenousHeadroomDP

/-!
AI-written. Relate the P1 strategy tree to a separately specified execution.
A physical probe emits a receipt, consumes a nonnegative debit and changes the
physical state. A terminal outcome carries an extended debit; an application
can assign infinity to failed service. Coverage is forward only. The table
can conservatively charge more or include extra branches.
-/
namespace OperationalBound

open Becoming.EndogenousHeadroomDP

structure Table (Q Act Obs Rem : Type) where
  states : List Q
  receipts : List Obs
  transitions : List (TransEntry Q Act Obs)
  terminal : Rem → Q → ExtNat
  eqState : Q → Q → Bool
  eqAct : Act → Act → Bool
  eqObs : Obs → Obs → Bool

structure Plant (X Act Obs Rem : Type) where
  probe : X → Act → Obs → Nat → X → Prop
  finish : X → Rem → ExtNat → Prop

/-- An accumulated physical debit is covered by a reachable table state. -/
def Covers (spent : Nat) (entry : Option Nat) : Prop :=
  ∃ bound, entry = some bound ∧ spent ≤ bound

private theorem covers_max_left {n x : Nat} (h : n ≤ x) (y : Option Nat) :
    Covers n (optNatMax (some x) y) := by
  cases y with
  | none => exact ⟨x, rfl, h⟩
  | some t => exact ⟨_, rfl, Nat.le_trans h (Becoming.CoreHelpers.le_natMax_left x t)⟩

private theorem covers_max_right {n : Nat} {y : Option Nat} (x : Nat) (h : Covers n y) :
    Covers n (optNatMax (some x) y) := by
  obtain ⟨t, ht, hnt⟩ := h
  rw [ht]
  exact ⟨_, rfl, Nat.le_trans hnt (Becoming.CoreHelpers.le_natMax_right x t)⟩

/-- One represented transition suffices for a lower bound on the updated
belief-debit. Extra matching rows may increase the bound. -/
theorem stepBelief_covers_entry {Q Act Obs : Type}
    (eqQ : Q → Q → Bool) (eqA : Act → Act → Bool) (eqO : Obs → Obs → Bool)
    (d : Q → Option Nat) {q t : Q} {a : Act} {o : Obs} {spent used listed : Nat}
    (cmpQ : eqQ t t = true) (cmpA : eqA a a = true) (cmpO : eqO o o = true)
    (prior : Covers spent (d q)) (charge : used ≤ listed)
    {rows : List (TransEntry Q Act Obs)} (mem : (q, a, o, listed, t) ∈ rows) :
    Covers (spent + used) (stepBelief eqQ eqA eqO rows d a o t) := by
  obtain ⟨pre, hPre, hSpent⟩ := prior
  induction mem with
  | head tail =>
    change Covers _ (if eqA a a && eqO o o && eqQ t t then
      (match d q with
       | none => _
       | some amount => optNatMax (some (amount + listed)) _) else _)
    rw [cmpA, cmpO, cmpQ, hPre]
    exact covers_max_left (Nat.add_le_add hSpent charge) _
  | tail first _ ih =>
    change Covers _ (if eqA first.2.1 a && eqO first.2.2.1 o && eqQ first.2.2.2.2 t then
      (match d first.1 with
       | none => _
       | some amount => optNatMax (some (amount + first.2.2.2.1)) _) else _)
    cases hMatch : eqA first.2.1 a && eqO first.2.2.1 o && eqQ first.2.2.2.2 t with
    | false => exact ih
    | true =>
      cases hFirst : d first.1 with
      | none => exact ih
      | some amount => exact covers_max_right _ ih

/-- Independent, local obligations on the physical transitions. Only
reflexivity of the comparators is needed for a one-sided upper bound. -/
structure Coverage {X Q Act Obs Rem : Type} (P : Plant X Act Obs Rem)
    (T : Table Q Act Obs Rem) (project : X → Q) : Prop where
  stateListed : ∀ x, project x ∈ T.states
  stateRefl : ∀ x, T.eqState (project x) (project x) = true
  actRefl : ∀ a, T.eqAct a a = true
  obsRefl : ∀ o, T.eqObs o o = true
  stepCovered : ∀ {x a o used y}, P.probe x a o used y →
    o ∈ T.receipts ∧ ∃ listed, used ≤ listed ∧
      (project x, a, o, listed, project y) ∈ T.transitions
  finishCovered : ∀ {x r cost}, P.finish x r cost → ExtLe cost (T.terminal r (project x))

/-- A completed execution follows the receipt emitted by the physical plant
at each node of the very same strategy. The final cost includes the prefix. -/
inductive Execution {X Act Obs Rem : Type} (P : Plant X Act Obs Rem) :
    {k : Nat} → Strategy Act Obs Rem k → X → Nat → ExtNat → Prop where
  | stop {k r x spent cost} (h : P.finish x r cost) :
      Execution P (@Strategy.stop Act Obs Rem k r) x spent (extAdd (.fin spent) cost)
  | probe {k a x o used y spent total} {next : Obs → Strategy Act Obs Rem k}
      (h : P.probe x a o used y) (tail : Execution P (next o) y (spent + used) total) :
      Execution P (.probe a next) x spent total

private theorem total_mono {p q : Nat} (hp : p ≤ q) {l r : ExtNat} (hr : ExtLe l r) :
    ExtLe (extAdd (.fin p) l) (extAdd (.fin q) r) := by
  cases l with
  | inf =>
    cases r with
    | inf => rfl
    | fin n => exact Bool.noConfusion hr
  | fin n =>
    cases r with
    | inf => rfl
    | fin m => exact (extLe_fin_iff _ _).mpr (Nat.add_le_add hp ((extLe_fin_iff n m).mp hr))

theorem execution_cost_bound {X Q Act Obs Rem : Type} {P : Plant X Act Obs Rem}
    {T : Table Q Act Obs Rem} {project : X → Q} (cover : Coverage P T project)
    {k : Nat} {policy : Strategy Act Obs Rem k} {x : X} {spent : Nat} {cost : ExtNat}
    (run : Execution P policy x spent cost) :
    ∀ d : Q → Option Nat, Covers spent (d (project x)) →
      ExtLe cost (stratCost T.receipts T.states T.terminal T.transitions
        T.eqState T.eqAct T.eqObs policy d) := by
  induction run with
  | @stop k r x spent cost h =>
    intro d hd
    obtain ⟨pre, hPre, hSpent⟩ := hd
    have leaf : ExtLe (extAdd (.fin spent) cost) (stateRemCost T.terminal r d (project x)) := by
      unfold stateRemCost
      rw [hPre]
      exact total_mono hSpent (cover.finishCovered h)
    exact extLe_trans leaf (le_foldExtMax_of_mem (cover.stateListed x))
  | @probe k a x o used y spent total next h tail ih =>
    intro d hd
    obtain ⟨hReceipt, listed, hCost, hRow⟩ := cover.stepCovered h
    have updated := stepBelief_covers_entry T.eqState T.eqAct T.eqObs d
      (cover.stateRefl y) (cover.actRefl a) (cover.obsRefl o) hd hCost hRow
    exact extLe_trans (ih _ updated) (le_foldExtMax_of_mem
      (f := fun receipt => stratCost T.receipts T.states T.terminal T.transitions
        T.eqState T.eqAct T.eqObs (next receipt)
          (stepBelief T.eqState T.eqAct T.eqObs T.transitions d a receipt)) hReceipt)

/-- Universal execution bounds alone allow a silent deadlock. These separate
local availability obligations supply at least one completion of every finite
decision tree. Useful work can be required in the physical terminal outcome. -/
structure Total {X Act Obs Rem : Type} (P : Plant X Act Obs Rem) : Prop where
  probe : ∀ x a, ∃ o used y, P.probe x a o used y
  finish : ∀ x r, ∃ cost, P.finish x r cost

theorem execution_exists {X Act Obs Rem : Type} {P : Plant X Act Obs Rem}
    (total : Total P) {k : Nat} (policy : Strategy Act Obs Rem k) :
    ∀ x spent, ∃ cost, Execution P policy x spent cost := by
  induction policy with
  | stop r =>
    intro x spent
    obtain ⟨cost, h⟩ := total.finish x r
    exact ⟨_, .stop h⟩
  | probe a next ih =>
    intro x spent
    obtain ⟨o, used, y, h⟩ := total.probe x a
    obtain ⟨cost, tail⟩ := ih o y (spent + used)
    exact ⟨cost, .probe h tail⟩

/-- P1's actual synthesized policy completes on a total physical plant.
Every possible completion, including failures assigned infinity by the plant,
respects the stated finite budget when the model covers the execution. -/
theorem synthesized_operational_bound {X Q Act Obs Rem : Type} {P : Plant X Act Obs Rem}
    {T : Table Q Act Obs Rem} {project : X → Q} (cover : Coverage P T project)
    (total : Total P) (acts : List Act) (remedies : List Rem) (a₀ : Act) (r₀ : Rem)
    (hasAct : acts ≠ []) (hasRem : remedies ≠ []) (k : Nat) (d : Q → Option Nat)
    (x : X) (spent H : Nat) (initial : Covers spent (d (project x)))
    (budget : ExtLe (V acts T.receipts remedies T.states T.terminal T.transitions
      T.eqState T.eqAct T.eqObs k d) (.fin H)) :
    let policy := synthStrategy acts T.receipts remedies T.states T.terminal T.transitions
      T.eqState T.eqAct T.eqObs a₀ r₀ k d
    (∃ cost, Execution P policy x spent cost) ∧
      ∀ cost, Execution P policy x spent cost → ExtLe cost (.fin H) := by
  intro policy
  refine ⟨execution_exists total policy x spent, fun cost run => ?_⟩
  exact extLe_trans (execution_cost_bound cover run d initial)
    (extLe_trans (synthStrategy_cost_le acts T.receipts remedies T.states T.terminal
      T.transitions T.eqState T.eqAct T.eqObs a₀ r₀ hasAct hasRem k d) budget)

end OperationalBound
