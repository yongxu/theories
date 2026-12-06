import Becoming.Kernel.Modal
import Becoming.EvaluativeIndependence
import Becoming.PremiseRecognition

/-!
# Stage Boundary Core: Oracle-Free Splitting Interface & Firewalls 1–2 (`ContinuousConceptEmergence.StageBoundaryCore`)

Wave B1 (`CCE1`, Row `CCE1`, `order: 219`), 6 December 2026. Strictly `0`-axiom (`[]`), `Init`-only
L1 module (zero Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
zero `private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS` in declarations).

Provides the strictly `0`-axiom relational spine bridging `CS2`'s discrete oracle-free history
splitting (`EndogenousDiscovery.HistorySplitting`) and `TC1`'s continuous nonlinear emergence and
pass-through labs (`experiments/nonlinear-concept-emergence-lab/`,
`experiments/grokking-passthrough-lab/`) without pulling `EndogenousDiscovery` or `FiniteProbKrylov`:

1. **Abstract `HistorySplitBridge` Interface (`HistorySplitBridge`, `runSuffix`, `obsAfter`,
   `DistinguishingSuffix`, `inducedCoord`, `inducedCoord_refines_raw`, `inducedCoord_cons_refines`,
   `splitting_suffix_refutes_raw_closed_cert`, `historySplit_separates_hidden_bit`):**
   - Matches `EndogenousDiscovery.HistorySplitting`'s Myhill–Nerode action-suffix coordinate
     splitting so Slot 11+ can instantiate the interface directly with zero file conflicts.
   - Proves monotonic fiber refinement and closed-certificate refutation via
     `Becoming.Kernel.Modal.agree_refutes_closed_cert`, plus a concrete 2-bit non-vacuous witness.
2. **Order-Widening Summary Separation (`order_widening_separates_blind_summary`):**
   - Wraps `Becoming.Kernel.Modal.widening_refines_separates` as the discrete relational skeleton
     underlying order-1 vs. order-2 spectral emergence (`R_NONLINEAR_INTERACTION`) and order-2
     blindness under degree-3 odd interactions (`W_DEGREE3_HIGHER_ORDER`).
3. **Abstract `ContinuousSignalMonitor` Interface & Firewall 1 (`验 ⊭`,
   `NEVER_CERTIFIED_BY_FINITE_LOGS`):**
   - Pairs a finite-prefix `Becoming.PremiseRecognition.PremiseMonitor Obs` with a finite-horizon
     concept-birth trigger `births : List Obs → Bool`.
   - Proves `finite_prefix_never_certifies_eternal_emergence` (via
     `Becoming.PremiseRecognition.no_green_light_from_agreement`) and
     `delayed_collapse_never_certified_by_finite_logs` (via
     `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`): passing
     sound finite monitors yields `.u` (`≠ .t`), never certifying eternal premise satisfaction.
4. **Discrete Transient-vs-Terminal Incomparability & Firewall 2 (`独 ⊭`,
   `Becoming.EvaluativeIndependence`):**
   - Captures `TC1` Stage 1's honest `H2` defeat (`Arm3` `T1_min_ret = 0.9955` vs `Arm0` `0.6513`,
     while `Arm0` `joint_val = 1.0000` vs `Arm3` `0.9947`) as a Pareto-incomparable pair
     (`transient_vs_terminal_pareto_incomparable`).
   - Proves `continuous_emergence_evaluative_independence` (`∀ d v v', law d v → law d v'` via
     `Becoming.EvaluativeIndependence.Independent`) and `transient_terminal_preference_not_entailed`
     so no evaluative preference is smuggled from dynamics.

What is not proved here (Rule 2): empirical verification that any trained model or physical system
satisfies a theorem's premises remains fallible recognition outside these proofs.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ContinuousConceptEmergence.StageBoundaryCore

open Becoming
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence
open Becoming.PremiseRecognition

universe u v w

/-! ## 1. Abstract Oracle-Free History Splitting Interface (`HistorySplitBridge`) -/

/-- Abstract deterministic interactive transition-observation system matching
`EndogenousDiscovery.HistorySplitting.HistoryMachine` for conflict-free Slot 11+ joins. -/
structure HistorySplitBridge (S A O : Type) where
  step : S → A → S
  obs : S → O

/-- Execute an action suffix `w : List A` starting from state `s`. -/
def runSuffix {S A O : Type} (B : HistorySplitBridge S A O) : S → List A → S
  | s, [] => s
  | s, a :: ws => runSuffix B (B.step s a) ws

/-- Observation emitted after executing action suffix `w` from state `s`. -/
def obsAfter {S A O : Type} (B : HistorySplitBridge S A O) (s : S) (w : List A) : O :=
  B.obs (runSuffix B s w)

/-- Behavioral separation witness: `x` and `y` merge under raw `B.obs` yet diverge after `w`. -/
def DistinguishingSuffix {S A O : Type} (B : HistorySplitBridge S A O) (w : List A) (x y : S) :
    Prop :=
  B.obs x = B.obs y ∧ obsAfter B x w ≠ obsAfter B y w

/-- Suffix-augmented coordinate pairing raw observation `B.obs s` with responses to `ws`. -/
def inducedCoord {S A O : Type} (B : HistorySplitBridge S A O) (ws : List (List A)) (s : S) :
    O × List O :=
  (B.obs s, ws.map (obsAfter B s))

def listConsHeadEq {α : Type} : {a b : α} → {as bs : List α} → a :: as = b :: bs → a = b
  | _, _, _, _, rfl => rfl

def listConsTailEq {α : Type} : {a b : α} → {as bs : List α} → a :: as = b :: bs → as = bs
  | _, _, _, _, rfl => rfl

def prodEq {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β} : a₁ = a₂ → b₁ = b₂ → (a₁, b₁) = (a₂, b₂)
  | rfl, rfl => rfl

/-- Any suffix-induced coordinate refines raw observation `B.obs`. -/
theorem inducedCoord_refines_raw {S A O : Type} (B : HistorySplitBridge S A O)
    (ws : List (List A)) {x y : S}
    (hEq : inducedCoord B ws x = inducedCoord B ws y) :
    B.obs x = B.obs y :=
  congrArg Prod.fst hEq

/-- Prepending another suffix `w` monotonically refines `inducedCoord B ws`. -/
theorem inducedCoord_cons_refines {S A O : Type} (B : HistorySplitBridge S A O)
    (w : List A) (ws : List (List A)) {x y : S}
    (hEq : inducedCoord B (w :: ws) x = inducedCoord B (w :: ws) y) :
    inducedCoord B ws x = inducedCoord B ws y :=
  prodEq (congrArg Prod.fst hEq) (listConsTailEq (congrArg Prod.snd hEq))

/-- **Behavioral Splitting Refutes Raw-Closed Certificates (`splitting_suffix_refutes_raw_closed_cert`):**
Any `DistinguishingSuffix B w x y` strictly separates `inducedCoord B (w :: ws)` on `(x, y)` while
refuting every exact certificate closed under raw observation `B.obs`. -/
theorem splitting_suffix_refutes_raw_closed_cert {S A O : Type} (B : HistorySplitBridge S A O)
    (w : List A) (ws : List (List A)) {x y : S}
    (hSplit : DistinguishingSuffix B w x y)
    {PropS : S → Prop} (hYes : PropS x) (hNo : ¬ PropS y) :
    inducedCoord B (w :: ws) x ≠ inducedCoord B (w :: ws) y ∧
    (∀ cert : S → Prop, Closed (fun u v => B.obs u = B.obs v) cert →
      ¬ ((∀ s, PropS s → cert s) ∧ (∀ s, cert s → PropS s))) := by
  refine ⟨fun hEq => ?_, fun cert hCl => ?_⟩
  · exact hSplit.2 (listConsHeadEq (congrArg Prod.snd hEq))
  · exact (agree_refutes_closed_cert (Agree := fun u v => B.obs u = B.obs v)
      hSplit.1 hYes hNo cert hCl).2.2

/-- Concrete non-vacuous `HistorySplitBridge` on `Bool × Bool`: `false` idles, `true` xors hidden
coordinate `.2` into visible coordinate `.1`. -/
def xorSplitBridge : HistorySplitBridge (Bool × Bool) Bool Bool where
  step s a := if a then (Bool.xor s.1 s.2, s.2) else s
  obs s := s.1

/-- Non-vacuous witness: passive `[false]` fails to distinguish `(false, false)` from
`(false, true)`, whereas active `[true]` is a `DistinguishingSuffix` separating `inducedCoord`
and refuting every raw-closed exact detector for `Prod.snd = true`. -/
theorem historySplit_separates_hidden_bit :
    ¬ DistinguishingSuffix xorSplitBridge [false] (false, false) (false, true) ∧
    DistinguishingSuffix xorSplitBridge [true] (false, false) (false, true) ∧
    inducedCoord xorSplitBridge [[true]] (false, false) ≠
      inducedCoord xorSplitBridge [[true]] (false, true) ∧
    (∀ cert : Bool × Bool → Prop,
      Closed (fun u v => xorSplitBridge.obs u = xorSplitBridge.obs v) cert →
      ¬ ((∀ s, s.2 = true → cert s) ∧ (∀ s, cert s → s.2 = true))) := by
  have hIdle : ¬ DistinguishingSuffix xorSplitBridge [false] (false, false) (false, true) :=
    fun h => h.2 rfl
  have hStim : DistinguishingSuffix xorSplitBridge [true] (false, false) (false, true) :=
    ⟨rfl, fun hEq => Bool.noConfusion hEq⟩
  have hRef := splitting_suffix_refutes_raw_closed_cert xorSplitBridge [true] [] hStim
    (PropS := fun s => s.2 = false) rfl (fun hEq => Bool.noConfusion hEq)
  have hRefTrue := splitting_suffix_refutes_raw_closed_cert xorSplitBridge [true] []
    (x := (false, true)) (y := (false, false))
    ⟨rfl, fun hEq => Bool.noConfusion hEq⟩
    (PropS := fun s => s.2 = true) rfl (fun hEq => Bool.noConfusion hEq)
  exact ⟨hIdle, hStim, hRef.1, hRefTrue.2⟩

/-! ## 2. Order-Widening Relational Summary Separation -/

/-- **Order-Widening Summary Separation (`order_widening_separates_blind_summary`):**
Relational skeleton of Stage-0 order-1 vs. order-2 spectral emergence (`R_NONLINEAR_INTERACTION`):
whenever a finer summary (`AgreeFine`) refines a coarser summary (`AgreeCoarse`), the coarse
summary merges a signal/null split `(u₁, u₂)`, and the fine summary admits an exact closed
certificate, (1) all coarse-closed certificates stay fine-closed, (2) no coarse-closed exact
certificate exists, (3) the fine summary separates `u₁` from `u₂`, and (4) refinement is strict. -/
theorem order_widening_separates_blind_summary {U : Type u}
    {AgreeCoarse AgreeFine : U → U → Prop} {Signal : U → Prop}
    (hRefines : ∀ x y, AgreeFine x y → AgreeCoarse x y)
    {u₁ u₂ : U} (hCoarse : AgreeCoarse u₁ u₂) (hYes : Signal u₁) (hNo : ¬ Signal u₂)
    (hFine : ∃ cert : U → Prop, Closed AgreeFine cert ∧ ∀ u, cert u ↔ Signal u) :
    (∀ cert : U → Prop, Closed AgreeCoarse cert → Closed AgreeFine cert) ∧
    (¬ ∃ cert : U → Prop, Closed AgreeCoarse cert ∧ ∀ u, cert u ↔ Signal u) ∧
    (¬ AgreeFine u₁ u₂) ∧
    (∃ x y, AgreeCoarse x y ∧ ¬ AgreeFine x y) :=
  widening_refines_separates hRefines hCoarse hYes hNo hFine

/-! ## 3. Abstract `ContinuousSignalMonitor` Interface & Firewall 1 (`验 ⊭`) -/

/-- Abstract finite-prefix continuous-emergence monitor combining a sound finite-horizon premise
refuter (`PremiseMonitor Obs`) with a decidable concept-birth trigger (`births : List Obs → Bool`),
bridging `Becoming.PremiseRecognition` and `TC1`'s sequential Ville/Stein runtime monitors. -/
structure ContinuousSignalMonitor (Obs : Type) where
  refuter : PremiseMonitor Obs
  births : List Obs → Bool

/-- Soundness of a `ContinuousSignalMonitor` with respect to an eternal `Premise` and observation
map `obs : S → Obs`. -/
def MonitorSoundBridge {S Obs : Type} (Premise : (Nat → S) → Prop) (obs : S → Obs)
    (mon : ContinuousSignalMonitor Obs) : Prop :=
  MonitorSound Premise obs mon.refuter

/-- **Firewall 1 (`finite_prefix_never_certifies_eternal_emergence`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):**
For ANY finite horizon `T`, ANY observation map `obs`, ANY two trajectories `trGood` and `trBad`
agreeing through step `T` where `Premise trGood` holds, EVERY sound `ContinuousSignalMonitor`
passes `trBad` on `0..T` (`refutes = false`) and emits verdict `Becoming.Undecided.Value.u`
(`≠ Becoming.Undecided.Value.t`), never certifying eternal premise satisfaction from finite logs. -/
theorem finite_prefix_never_certifies_eternal_emergence {S Obs : Type}
    (Premise : (Nat → S) → Prop) (obs : S → Obs) (T : Nat)
    (trGood trBad : Nat → S)
    (hGood : Premise trGood) (hAgree : ∀ t, t ≤ T → obs (trGood t) = obs (trBad t))
    (mon : ContinuousSignalMonitor Obs) (hSound : MonitorSoundBridge Premise obs mon) :
    ∀ t, t ≤ T →
      mon.refuter.refutes (tracePrefix (upStreamOf obs trBad) t) = false ∧
      monitorVerdict mon.refuter (tracePrefix (upStreamOf obs trBad) t) =
        Becoming.Undecided.Value.u ∧
      monitorVerdict mon.refuter (tracePrefix (upStreamOf obs trBad) t) ≠
        Becoming.Undecided.Value.t :=
  no_green_light_from_agreement Premise obs T trGood trBad hGood hAgree mon.refuter hSound

/-- **Delayed-Collapse Non-Certification Witness (`delayed_collapse_never_certified_by_finite_logs`):**
Direct specialization of `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`:
for ANY horizon `T`, `drainMax`, and upstream stream `upStream`, there exist trajectories
`(trGood, trBad)` identical through `0..T` such that `trGood` satisfies `conePlantPremise drainMax`
eternally, `trBad` collapses at every step `T + 1 + k`, yet EVERY sound `ContinuousSignalMonitor`
(whether reading `conePlantUpObs` or external witness port `conePlantPortObs`) passes `trBad` on
`0..T` with undecided verdict `.u` (`≠ .t`). -/
theorem delayed_collapse_never_certified_by_finite_logs
    (upStream : Nat → Nat) (drainMax T : Nat) :
    ∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧ (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ mon : ContinuousSignalMonitor Nat,
        MonitorSoundBridge (conePlantPremise drainMax) conePlantUpObs mon →
        ∀ t, t ≤ T →
          mon.refuter.refutes (tracePrefix (upStreamOf conePlantUpObs trBad) t) = false ∧
          monitorVerdict mon.refuter (tracePrefix (upStreamOf conePlantUpObs trBad) t) =
            Becoming.Undecided.Value.u ∧
          monitorVerdict mon.refuter (tracePrefix (upStreamOf conePlantUpObs trBad) t) ≠
            Becoming.Undecided.Value.t) ∧
      (∀ mon : ContinuousSignalMonitor (Nat × Bool),
        MonitorSoundBridge (conePlantPremise drainMax) conePlantPortObs mon →
        ∀ t, t ≤ T →
          mon.refuter.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
          monitorVerdict mon.refuter (tracePrefix (upStreamOf conePlantPortObs trBad) t) =
            Becoming.Undecided.Value.u ∧
          monitorVerdict mon.refuter (tracePrefix (upStreamOf conePlantPortObs trBad) t) ≠
            Becoming.Undecided.Value.t) := by
  have hMain := (passing_finite_monitors_never_entails_eternal_premise upStream drainMax T).1
  obtain ⟨trGood, trBad, hAgree, hGood, hBad, hUp, hPort⟩ := hMain
  refine ⟨trGood, trBad, hAgree, hGood, hBad, fun mon hS t ht => ?_, fun mon hS t ht => ?_⟩
  · have h := hUp mon.refuter hS t ht
    exact ⟨h.1, h.2, monitorVerdict_never_true mon.refuter _⟩
  · have h := hPort mon.refuter hS t ht
    exact ⟨h.1, h.2, monitorVerdict_never_true mon.refuter _⟩

/-! ## 4. Transient-vs-Terminal Incomparability & Firewall 2 (`独 ⊭`) -/

/-- Scaled discrete `(transientMin, terminalJoint)` performance profile (`10000 = 1.0000`). -/
structure TransientTerminalScore where
  transientMin : Nat
  terminalJoint : Nat

/-- Componentwise weak dominance across both transient online retention and terminal joint score. -/
def WeaklyDominates (a b : TransientTerminalScore) : Prop :=
  b.transientMin ≤ a.transientMin ∧ b.terminalJoint ≤ a.terminalJoint

/-- `TC1` Stage 1 `Arm0_PlainMLP_HighWD` held-out profile (`T1_min_ret = 0.6513`, `joint = 1.0000`). -/
def tc1Arm0Score : TransientTerminalScore := ⟨6513, 10000⟩

/-- `TC1` Stage 1 `Arm3_SplitResidual_GatedRecruit` held-out profile (`T1_min_ret = 0.9955`,
`joint = 0.9947`). -/
def tc1Arm3Score : TransientTerminalScore := ⟨9955, 9947⟩

/-- **Discrete Transient-vs-Terminal Pareto Incomparability (`transient_vs_terminal_pareto_incomparable`):**
Preserves `TC1` Stage 1's honest `H2` defeat (`Arm3` strictly exceeds `Arm0` on transient minimum
retention `9955 > 6513`, while `Arm0` strictly exceeds `Arm3` on terminal offline joint score
`10000 > 9947`), so neither architecture weakly dominates the other. -/
theorem transient_vs_terminal_pareto_incomparable :
    tc1Arm0Score.transientMin < tc1Arm3Score.transientMin ∧
    tc1Arm3Score.terminalJoint < tc1Arm0Score.terminalJoint ∧
    ¬ WeaklyDominates tc1Arm0Score tc1Arm3Score ∧
    ¬ WeaklyDominates tc1Arm3Score tc1Arm0Score := by
  have hTrans : tc1Arm0Score.transientMin < tc1Arm3Score.transientMin :=
    Becoming.CoreHelpers.natBlt_true_iff.mp rfl
  have hTerm : tc1Arm3Score.terminalJoint < tc1Arm0Score.terminalJoint :=
    Becoming.CoreHelpers.natBlt_true_iff.mp rfl
  refine ⟨hTrans, hTerm, fun hDom => ?_, fun hDom => ?_⟩
  · exact Nat.lt_irrefl tc1Arm0Score.transientMin (Nat.lt_of_lt_of_le hTrans hDom.1)
  · exact Nat.lt_irrefl tc1Arm3Score.terminalJoint (Nat.lt_of_lt_of_le hTerm hDom.2)

/-- **Firewall 2 (`continuous_emergence_evaluative_independence`, `独 ⊭`):**
Any dynamical law `law : D → V → Prop` invariant under evaluative parameter `v : V`
(`∀ d v v', law d v → law d v'`, i.e., `Becoming.EvaluativeIndependence.Independent law`) and
satisfied at `(d, v)` never entails any evaluative target `Target : D → V → Prop` admitting a
counter-parameter `v₀` at `d` (`¬ Target d v₀`). -/
theorem continuous_emergence_evaluative_independence {D : Type u} {V : Type v}
    {law : D → V → Prop}
    (hInd : ∀ d v v', law d v → law d v')
    {Target : D → V → Prop} {d : D} {v : V} (hHolds : law d v)
    {v₀ : V} (hFails : ¬ Target d v₀) :
    Independent law ∧ ¬ (∀ d' v', law d' v' → Target d' v') :=
  ⟨hInd, Independent.cannot_entail_dep hInd hHolds hFails⟩

/-- **Dynamics Never Entails Transient-vs-Terminal Ranking (`transient_terminal_preference_not_entailed`):**
For ANY satisfiable dynamics-only law `law : D → Prop`, no evaluative preference between
`tc1Arm3Score` (online transient retention) and `tc1Arm0Score` (terminal offline replay) is
entailed: both `preferTransient` and `preferTerminal` are consistent strict rankings that reverse
on `(tc1Arm3Score, tc1Arm0Score)`. -/
theorem transient_terminal_preference_not_entailed {D : Type u}
    {law : D → Prop} {d : D} (hHolds : law d) :
    ¬ (∀ d' (pref : TransientTerminalScore → TransientTerminalScore → Prop),
        law d' → pref tc1Arm3Score tc1Arm0Score) ∧
    ¬ (∀ d' (pref : TransientTerminalScore → TransientTerminalScore → Prop),
        law d' → pref tc1Arm0Score tc1Arm3Score) := by
  have hInd : Independent (D := D)
      (V := TransientTerminalScore → TransientTerminalScore → Prop)
      (fun d' _ => law d') := independent_of_dynamics law
  have hTrans : tc1Arm0Score.transientMin < tc1Arm3Score.transientMin :=
    Becoming.CoreHelpers.natBlt_true_iff.mp rfl
  have hTerm : tc1Arm3Score.terminalJoint < tc1Arm0Score.terminalJoint :=
    Becoming.CoreHelpers.natBlt_true_iff.mp rfl
  let preferTransient : TransientTerminalScore → TransientTerminalScore → Prop :=
    fun a b => b.transientMin < a.transientMin
  let preferTerminal : TransientTerminalScore → TransientTerminalScore → Prop :=
    fun a b => b.terminalJoint < a.terminalJoint
  have hNot30 : ¬ preferTerminal tc1Arm3Score tc1Arm0Score :=
    fun h => Nat.lt_irrefl tc1Arm3Score.terminalJoint (Nat.lt_trans hTerm h)
  have hNot03 : ¬ preferTransient tc1Arm0Score tc1Arm3Score :=
    fun h => Nat.lt_irrefl tc1Arm0Score.transientMin (Nat.lt_trans hTrans h)
  refine ⟨?_, ?_⟩
  · intro hEnt
    exact (continuous_emergence_evaluative_independence hInd
      (Target := fun _ pref => pref tc1Arm3Score tc1Arm0Score)
      (v := preferTransient) hHolds (v₀ := preferTerminal) hNot30).2
      (fun d' pref h => hEnt d' pref h)
  · intro hEnt
    exact (continuous_emergence_evaluative_independence hInd
      (Target := fun _ pref => pref tc1Arm0Score tc1Arm3Score)
      (v := preferTerminal) hHolds (v₀ := preferTransient) hNot03).2
      (fun d' pref h => hEnt d' pref h)

end ContinuousConceptEmergence.StageBoundaryCore
