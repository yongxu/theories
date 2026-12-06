import Becoming.Kernel.Modal
import Becoming.GuardHorizon
import GenerativeViability.Core
import EndogenousDiscovery.MeasurementAndHandoff

/-!
# Oracle-Free Endogenous History Splitting (`EndogenousDiscovery.HistorySplitting`)

`FPC5` Stage 2 / B1 (`CS2` Wave D1), 6 December 2026. Strictly `0`-axiom (`[]`), `Init`-only L1
module (zero Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
zero `private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS` in declarations).

Eliminates any external slot bank or `routeSeq` oracle by deriving separating coordinates
endogenously from raw action-observation suffix responses (Myhill–Nerode behavioral splitting):

1. **`HistoryMachine`, `runSuffix`, `obsAfter`, `DistinguishingSuffix`, `inducedCoord`:**
   - Behavioral model `(step : S → A → S, obs : S → O)` driven purely by visible action suffixes
     `w : List A`.
   - `inducedCoord M ws s := (M.obs s, ws.map (obsAfter M s))` accumulates discovered
     distinguishing suffixes on top of the raw sensor.
2. **Fiber Refinement & Closed-Certificate Walls (`inducedCoord_refines_raw`,
   `inducedCoord_cons_refines`, `splitting_suffix_strictly_refines_fibers`):**
   - Appending any suffix monotonically refines observation fibers.
   - Any `DistinguishingSuffix M w x y` strictly breaks `inducedCoord M (w :: ws)`'s merge
     between `x` and `y` while refuting every raw-closed exact certificate via
     `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
3. **Redundant-Suffix Zero-Gain Wall (`redundant_suffix_zero_gain`):**
   - Joins `MeasurementAndHandoff.relabel_probe_never_refineAdmissible` + `GenerativeViability.Core`:
     any action suffix whose readout factors through existing partition `O₀` yields zero new
     `classCount`, zero `fiberHeadroom` gain, and fails `RefineAdmissible`.
4. **Constructive Oracle-Free Synthesis (`endogenous_splitting_synthesizes_feasible_coord`):**
   - Exhibits a deterministic machine `histMachine` with NO candidate handle permutation or
     `routeSeq` oracle (`idle = false`, `stim = true`): raw observation fails `UniformPolicy`,
     passive `[false]` never splits `(false, false)` from `(false, true)`, active `[true]`
     is a `DistinguishingSuffix`, and `inducedCoord histMachine [[true]]` constructs both
     `GuardHorizon.UniformPolicy` and `GuardHorizon.FiberFeasible`.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace EndogenousDiscovery.HistorySplitting

open Becoming
open Becoming.Kernel.Modal
open Becoming.GuardHorizon
open GenerativeViability
open EndogenousDiscovery.MeasurementAndHandoff

universe u v w

/-! ## 1. History Machine & Behavioral Suffix Coordinates -/

/-- Deterministic interactive transition-observation system driven by action suffixes. -/
structure HistoryMachine (S A O : Type) where
  step : S → A → S
  obs : S → O

/-- Execute an action suffix `w : List A` starting from state `s`. -/
def runSuffix {S A O : Type} (M : HistoryMachine S A O) : S → List A → S
  | s, [] => s
  | s, a :: ws => runSuffix M (M.step s a) ws

/-- Observation obtained after executing suffix `w` from state `s`. -/
def obsAfter {S A O : Type} (M : HistoryMachine S A O) (s : S) (w : List A) : O :=
  M.obs (runSuffix M s w)

/-- Behavioral separation witness: `x` and `y` merge under `M.obs` yet diverge after `w`. -/
def DistinguishingSuffix {S A O : Type} (M : HistoryMachine S A O) (w : List A) (x y : S) :
    Prop :=
  M.obs x = M.obs y ∧ obsAfter M x w ≠ obsAfter M y w

/-- Coordinate formed by pairing the raw reading `M.obs s` with responses to accumulated
action suffixes `ws`. -/
def inducedCoord {S A O : Type} (M : HistoryMachine S A O) (ws : List (List A)) (s : S) :
    O × List O :=
  (M.obs s, ws.map (obsAfter M s))

def listConsHeadEq {α : Type} : {a b : α} → {as bs : List α} → a :: as = b :: bs → a = b
  | _, _, _, _, rfl => rfl

def listConsTailEq {α : Type} : {a b : α} → {as bs : List α} → a :: as = b :: bs → as = bs
  | _, _, _, _, rfl => rfl

def prodEq {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β} : a₁ = a₂ → b₁ = b₂ → (a₁, b₁) = (a₂, b₂)
  | rfl, rfl => rfl

/-! ## 2. Fiber Refinement & Separation Walls -/

/-- Any suffix-induced coordinate refines raw observation `M.obs`. -/
theorem inducedCoord_refines_raw {S A O : Type} (M : HistoryMachine S A O)
    (ws : List (List A)) {x y : S}
    (hEq : inducedCoord M ws x = inducedCoord M ws y) :
    M.obs x = M.obs y :=
  congrArg Prod.fst hEq

/-- Prepending another suffix `w` monotonically refines `inducedCoord M ws`. -/
theorem inducedCoord_cons_refines {S A O : Type} (M : HistoryMachine S A O)
    (w : List A) (ws : List (List A)) {x y : S}
    (hEq : inducedCoord M (w :: ws) x = inducedCoord M (w :: ws) y) :
    inducedCoord M ws x = inducedCoord M ws y :=
  prodEq (congrArg Prod.fst hEq) (listConsTailEq (congrArg Prod.snd hEq))

/-- **Strict Behavioral Fiber Refinement (`splitting_suffix_strictly_refines_fibers`):**
Any `DistinguishingSuffix M w x y` strictly splits `inducedCoord M (w :: ws)` between `x` and `y`
while refuting every exact certificate closed under raw observation `M.obs`. -/
theorem splitting_suffix_strictly_refines_fibers {S A O : Type} (M : HistoryMachine S A O)
    (w : List A) (ws : List (List A)) {x y : S}
    (hSplit : DistinguishingSuffix M w x y)
    {PropS : S → Prop} (hYes : PropS x) (hNo : ¬ PropS y) :
    inducedCoord M (w :: ws) x ≠ inducedCoord M (w :: ws) y ∧
    (∀ cert : S → Prop, Closed (fun u v => M.obs u = M.obs v) cert →
      ¬ ((∀ s, PropS s → cert s) ∧ (∀ s, cert s → PropS s))) := by
  refine ⟨fun hEq => ?_, fun cert hCl => ?_⟩
  · exact hSplit.2 (listConsHeadEq (congrArg Prod.snd hEq))
  · exact (agree_refutes_closed_cert (Agree := fun u v => M.obs u = M.obs v)
      hSplit.1 hYes hNo cert hCl).2.2

/-- **Redundant-Suffix Zero-Gain Wall (`redundant_suffix_zero_gain`):**
If executing suffix `w` emits an observation already factoring through `O₀.obs` on `xs`, then
turning `w` into a encoded `GenerativeViability.Probe` produces zero new partition classes,
zero `fiberHeadroom` gain, and never passes `GenerativeViability.RefineAdmissible`. -/
theorem redundant_suffix_zero_gain {X A O Act : Type}
    (xs : List X) (acts : List Act)
    (stepDebit : X → Act → Becoming.EndogenousHeadroomDP.ExtNat)
    (ifaceDraw : Partition X → Nat)
    (floor resBound : Nat)
    (O₀ : Partition X) (M : HistoryMachine X A O) (codeObs : O → Nat)
    (w : List A) (probeDraw : Nat)
    (hDup : ∀ x, x ∈ xs → ∀ y, y ∈ xs → O₀.obs x = O₀.obs y →
      obsAfter M x w = obsAfter M y w) :
    let p : Probe X := ⟨fun x => codeObs (obsAfter M x w), probeDraw⟩
    classCount xs (splitBy O₀ p) = classCount xs O₀ ∧
    (∀ x, x ∈ xs →
      fiberHeadroom xs acts stepDebit (splitBy O₀ p) ((splitBy O₀ p).obs x) =
        fiberHeadroom xs acts stepDebit O₀ (O₀.obs x)) ∧
    ¬ RefineAdmissible xs acts stepDebit ifaceDraw floor O₀ resBound p := by
  intro p
  have hRel := relabel_probe_never_refineAdmissible xs acts stepDebit ifaceDraw floor resBound O₀ p
    (fun x hx y hy hEq => congrArg codeObs (hDup x hx y hy hEq))
  exact ⟨hRel.1, hRel.2.1, hRel.2.2.2⟩

/-! ## 3. Constructive Oracle-Free Coordinate Synthesis -/

/-- State `(coarse, hidden)` for the oracle-free interaction plant (`Bool × Bool`). -/
abbrev HistPlantState : Type := Bool × Bool

/-- Interaction alphabet (`false = idle`, `true = stim`), with no candidate slot bank or
permutation oracle. -/
abbrev HistPlantAct : Type := Bool

/-- Concrete oracle-free `HistoryMachine`: `obs` exposes only `.1`, `idle` (`false`) leaves state
unchanged, while `stim` (`true`) drives `coarse ↦ xor coarse hidden`. -/
def histMachine : HistoryMachine HistPlantState HistPlantAct Bool where
  step s a := if a then (Bool.xor s.1 s.2, s.2) else s
  obs s := s.1

/-- Control target on `HistPlantState`: chosen action must equal the hidden bit `.2`. -/
def histGood (s : HistPlantState) (a : Bool) : Prop :=
  a = s.2

/-- Decoder synthesized endogenously from `inducedCoord histMachine [[true]]`:
takes `(coarse, resp :: _)` to `Bool.xor coarse resp`. -/
def synthesizedHistPolicy : Bool × List Bool → Bool
  | (_, []) => false
  | (c, r :: _) => Bool.xor c r

def boolXorCancel (c h : Bool) : Bool.xor c (Bool.xor c h) = h :=
  match c, h with
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

/-- **Oracle-Free Constructive Synthesis (`endogenous_splitting_synthesizes_feasible_coord`):**
From pure interactive responses on `histMachine` (zero slot-bank permutation or `routeSeq` oracle):
1. Raw observation `histMachine.obs` cannot support a uniform policy (`¬ UniformPolicy _ histGood`);
2. The passive action suffix `[false]` fails to distinguish `(false, false)` from `(false, true)`;
3. The active action suffix `[true]` witnesses `DistinguishingSuffix histMachine [true] (false, false) (false, true)`
   and strictly separates their `inducedCoord histMachine [[true]]` readings;
4. `inducedCoord histMachine [[true]]` achieves both `GuardHorizon.UniformPolicy` and
   `GuardHorizon.FiberFeasible` for `histGood`. -/
theorem endogenous_splitting_synthesizes_feasible_coord :
    ¬ UniformPolicy histMachine.obs histGood ∧
    ¬ DistinguishingSuffix histMachine [false] (false, false) (false, true) ∧
    (DistinguishingSuffix histMachine [true] (false, false) (false, true) ∧
      inducedCoord histMachine [[true]] (false, false) ≠
        inducedCoord histMachine [[true]] (false, true)) ∧
    (UniformPolicy (inducedCoord histMachine [[true]]) histGood ∧
      FiberFeasible (inducedCoord histMachine [[true]]) histGood) := by
  have hNoRaw : ¬ UniformPolicy histMachine.obs histGood := by
    intro ⟨pol, hValid⟩
    have h0 : pol false = false := hValid (false, false)
    have h1 : pol false = true := hValid (false, true)
    exact Bool.noConfusion (h0.symm.trans h1)
  have hNoIdle : ¬ DistinguishingSuffix histMachine [false] (false, false) (false, true) := by
    intro hDist
    exact hDist.2 rfl
  have hStimDist : DistinguishingSuffix histMachine [true] (false, false) (false, true) :=
    ⟨rfl, fun hEq => Bool.noConfusion hEq⟩
  have hCoordNe :
      inducedCoord histMachine [[true]] (false, false) ≠
        inducedCoord histMachine [[true]] (false, true) :=
    fun hEq => hStimDist.2 (listConsHeadEq (congrArg Prod.snd hEq))
  have hUnif : UniformPolicy (inducedCoord histMachine [[true]]) histGood :=
    ⟨synthesizedHistPolicy, fun s => boolXorCancel s.1 s.2⟩
  have hFib : FiberFeasible (inducedCoord histMachine [[true]]) histGood :=
    fiber_of_uniform (inducedCoord histMachine [[true]]) histGood hUnif
  exact ⟨hNoRaw, hNoIdle, ⟨hStimDist, hCoordNe⟩, ⟨hUnif, hFib⟩⟩

end EndogenousDiscovery.HistorySplitting
