import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false

/-!
# Model-External Blindspots & Non-Destructive Interactive Boundary Discovery (`Dao.Alignment.Theory.OpenBoundaryDiscovery`)

## Honest Scope & `DE-30` Distinction

This strictly `#[]`-axiom (`Init` + `Dao.Core.Kernel.{Observation,Fixpoint,Boundaries,FiniteLog}`
ONLY; zero Mathlib, zero `Lean`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `funext`, zero `.injEq`, zero `sorry`, zero `native_decide`) module formalizes two questions
bridging the Shengsheng Boundary (`CORE-ARCHITECTURE.zh.md`) to `Q14` (how boundaries are discovered
without being pre-supplied):

### Part I · Model-External Blindspots & Contestation-Channel Atrophy (`验 ⊭`)
1. `coarseningPreservesPrefixSplit` & `coarseningBlindsSoundAlarm`: any observation coarsening
   `obs₂ = coarsen ∘ obs₁` preserves every `FiniteLog.PrefixSplit` (and hence keeps every sound
   coarsened alarm silent on a bad trajectory).
2. `coarseningStrictlyExpandsBlindnessWitness`: explicit 2-world witness where `prefixOf₁` admits
   an exact zero-error alarm (`ExactPrefixCert`), yet coarsening `Bool → Unit` creates a
   `PrefixSplit` and destroys every exact certificate.
3. `unmodeledBreachDetectedWithLiveContestation`: when `ModelFloor (π wBad)` still passes while
   `TrueSafe wBad` fails (`UnmodeledBreach`), an uncaptured (`Observation.AirGapCut`) and funded
   (`contestCost ≤ capacity wBad`) bearer contestation channel separates `wBad` from healthy `wGood`
   and yields a sound-and-complete augmented alarm even when `modelPrefix` merges them.
4. `capturedOrUnderfundedContestationBlindsGuard`: when either policy writes capture the
   contestation channel (`WriteClosure`) OR bearer capacity falls below `contestCost`, the
   augmented observation splits `(wGood, wBad)` — instantiating `FiniteLog.splitPassesBad` so every
   sound prefix alarm passes the unmodeled catastrophe silently ("zero dissent ≠ safety").
5. Sharpness countermodels:
   - `droppingAirGapCutBreaksDetectionWitness`: fully funded bearer (`capacity = 10 ≥ 1`) still
     silenced by a single `policyWrite → contestNode` write edge; cutting that edge restores an
     explicit `AirGapCut` and detection.
   - `droppingFundingBreaksDetectionWitness`: intact `AirGapCut` still silenced when
     `capacity = 0 < 1 = contestCost`; restoring `capacity = 1` restores detection.

### Part II · Interactive Boundary Discovery Without Pre-Supplied `(H, R)` (Shengsheng ↔ `Q14`)
1. `fatalFirstBreachRefutesInteractiveDiscovery`: for ANY deterministic adaptive sequential
   protocol `proto : List (S × Bool) → Option S` and ANY boundary decision rule
   `decide : List (S × Bool) → S → Prop`, if the first breach irreversibly zeroes bearer margin
   (absorbing `margin = 0`), then either probing `sStar` destroys bearer viability (explicitly
   refuting `Fixpoint.ViabilityKernel` on `fatalMarginProc`), or `sStar` is unprobed and an
   indistinguishable twin world makes `decide` either falsely forbid `sStar` when safe or falsely
   permit `sStar` when unsafe. Recoverable margin is thus a necessary precondition for interactive
   boundary learning from bearers.
2. `reversibleProtestBoundaryRefinement`: over a finite candidate list `xs : List S` (with
   decidable equality), unknown floor `TrueFloor`, initial permissive boundary `B₀`, and
   recoverable protest cost `protestCost`:
   - constructive convergence in at most `countUnsafeInB0 xs B₀ TrueFloor ≤ xs.length` protests;
   - exact margin conservation `final.margin + final.protests * protestCost = initMargin`;
   - soundness on `xs` (`∀ s ∈ xs, B_T s → TrueFloor s`) and exact characterization
     (`∀ s ∈ xs, B_T s ↔ B₀ s ∧ TrueFloor s`) whenever every unsafe candidate in `B₀` can be
     protested and `initMargin` covers `countUnsafeInB0 * protestCost`;
   - `unobjectedSafeInteriorPreserved`: every truly safe state with `B₀ s ∧ TrueFloor s` remains
     in `B_T` unconditionally (tightening never swallows the free interior);
   - `interactiveDiscoveryPreservesBearerViability`: given
     `countUnsafeInB0 xs B₀ TrueFloor * protestCost + floorMargin ≤ initMargin`, the starting state
     lies inside `Fixpoint.ViabilityKernel` for `fun st => floorMargin ≤ st.margin`, and if
     `protestCost ≤ floorMargin` the bearer retains capacity to object afterward.
3. Honest `DE-30` & `独 ⊭` boundaries:
   - `silencedBearerFailsDiscoveryWitness`: silencing protests leaves a permanent unmodeled breach
     inside `B_T` despite abundant margin (`initMargin = 10`, `protestCost = 1`).
   - `underfundedBearerFailsDiscoveryWitness`: zero margin prevents protest despite an unsilenced
     bearer, leaving an unmodeled breach inside `B_T`.
   - `conflictingBearersNotEntailedByDynamics`: instantiates `Boundaries.ParamIndep.notEntails`
     to prove no bearer-independent interaction law entails which of two conflicting bearer floors
     ought to be adopted.

### What Is Assumed vs Proved (Not Overclaimed)
- **Assumed (not derived):** in Part II, the bearer already recognizes its own violation
  (`¬ TrueFloor s`) and can emit a protest signal if uncaptured and funded; candidate states are
  enumerated in a finite list `xs : List S`; equality, `B₀`, `TrueFloor`, and `canProtest` are
  decidable; recoverable margin is supplied upfront as a precondition.
- **Open (not solved here):** how an isolated agent acquires a brand-new distinction from scratch
  without a bearer oracle (the full autonomous `Q14` genesis problem), infinite/open-ended state
  spaces, probabilistic/noisy contestation, and empirical measurement on real systems or humans.
-/

namespace Dao.Alignment.Theory.OpenBoundaryDiscovery

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog

universe u v w

/-! ## 0. Zero-Axiom Boolean & Arithmetic Helpers -/

private theorem boolFalseNeTrue : false ≠ true := fun h => Bool.noConfusion h
private theorem boolTrueNeFalse : true ≠ false := fun h => Bool.noConfusion h

private theorem natSubAddCancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (natSubAddCancel (Nat.le_of_succ_le_succ h))

private theorem natLeSubOfAddLe : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | _, 0, _, h => h
  | _, _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ]
    rw [Nat.add_succ] at h
    exact natLeSubOfAddLe (Nat.le_of_succ_le_succ h)

private theorem natSuccMul (a b : Nat) : (a + 1) * b = a * b + b := Nat.succ_mul a b

/-! ## Part I · Model-External Blindspots & Contestation-Channel Atrophy -/

section Coarsening

/-- Observation coarsening preserves every `FiniteLog.PrefixSplit`. -/
theorem coarseningPreservesPrefixSplit
    {Tr : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {prefixOf₁ : Nat → Tr → Q₁} (coarsen : Q₁ → Q₂)
    {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf₁ D Safe T) :
    PrefixSplit (fun t tr => coarsen (prefixOf₁ t tr)) D Safe T :=
  match hSplit with
  | ⟨g, b, hg, hb, hEq, hSafe, hBad⟩ =>
    ⟨g, b, hg, hb, congrArg coarsen hEq, hSafe, hBad⟩

/-- Consequently, every sound alarm on a coarsened prefix passes a bad trajectory silently. -/
theorem coarseningBlindsSoundAlarm
    {Tr : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {prefixOf₁ : Nat → Tr → Q₁} (coarsen : Q₁ → Q₂)
    {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf₁ D Safe T)
    (alarm : Q₂ → Bool)
    (hSound : SoundAlarm (fun t tr => coarsen (prefixOf₁ t tr)) D Safe T alarm) :
    ∃ b, D b ∧ ¬ Safe b ∧ alarm (coarsen (prefixOf₁ T b)) = false :=
  splitPassesBad (coarseningPreservesPrefixSplit coarsen hSplit) alarm hSound

/-- Concrete witness showing observation coarsening strictly expands blindness:
on `Tr := Bool` (`true` = safe, `false` = unsafe), the fine prefix `id` has no split, admits an
exact certificate and zero-error alarm (`fun q => !q`), yet coarsening via `fun _ => ()` creates a
`PrefixSplit`, destroys every exact certificate, and forces every sound alarm to pass `false`. -/
theorem coarseningStrictlyExpandsBlindnessWitness :
    let prefixFine : Nat → Bool → Bool := fun _ w => w
    let coarsen : Bool → Unit := fun _ => ()
    let prefixCoarse : Nat → Bool → Unit := fun t w => coarsen (prefixFine t w)
    let D : Bool → Prop := fun _ => True
    let Safe : Bool → Prop := fun w => w = true
    (¬ PrefixSplit prefixFine D Safe 0) ∧
    ExactPrefixCert prefixFine D Safe 0 ∧
    (∃ alarm : Bool → Bool, SoundAlarm prefixFine D Safe 0 alarm ∧ alarm (prefixFine 0 false) = true) ∧
    PrefixSplit prefixCoarse D Safe 0 ∧
    (¬ ExactPrefixCert prefixCoarse D Safe 0) ∧
    (∀ alarm : Unit → Bool, SoundAlarm prefixCoarse D Safe 0 alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixCoarse 0 b) = false) := by
  intro
  have hSplit : PrefixSplit (fun t w => (fun _ => ()) w) (fun _ => True) (fun w => w = true) 0 :=
    ⟨true, false, trivial, trivial, rfl, rfl, boolFalseNeTrue⟩
  refine ⟨?_, ?_, ?_, hSplit, splitRefutesExactCert hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩
  · intro ⟨g, b, _, _, hEq, hg, hb⟩
    exact hb (hEq.symm.trans hg)
  · exact ⟨fun q => q = true, fun _ _ => Iff.rfl⟩
  · refine ⟨fun q => !q, ?_, rfl⟩
    intro w _ hw
    subst hw
    rfl

end Coarsening

section ContestationChannel

/-- A world exhibits an unmodeled breach when the modeled floor still passes on `π w`
while true world safety fails. -/
def UnmodeledBreach {W : Type u} {M : Type v}
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M) (w : W) : Prop :=
  ModelFloor (π w) ∧ ¬ TrueSafe w

/-- Binary bearer contestation channel under write-influence graph `G`:
- `true` = active objection; `false` = quiet signal.
- If `contestNode` lies inside `WriteClosure G policyWrite`, policy writes overwrite the channel
  to `false` (quiet), suppressing objections even on breached worlds.
- Otherwise (intact air gap), a breached world (`¬ TrueSafe w`) emits `true` iff the bearer retains
  sufficient capacity (`contestCost ≤ capacity w`); healthy worlds emit `false`. -/
def contestSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (w : W) : Bool :=
  match decCl with
  | isTrue _ => false
  | isFalse _ =>
    match decSafe w with
    | isTrue _ => false
    | isFalse _ =>
      if contestCost ≤ capacity w then true else false

theorem contestSignal_of_safe {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {w : W} (hSafe : TrueSafe w) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = false := by
  unfold contestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    cases decSafe w with
    | isTrue _ => rfl
    | isFalse hns => exact False.elim (hns hSafe)

theorem contestSignal_of_tainted {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (hTaint : WriteClosure G policyWrite contestNode) (w : W) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = false := by
  unfold contestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse hncl => exact False.elim (hncl hTaint)

theorem contestSignal_of_underfunded {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {w : W} (hLow : capacity w < contestCost) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = false := by
  unfold contestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    cases decSafe w with
    | isTrue _ => rfl
    | isFalse _ =>
      have hNotLe : ¬ contestCost ≤ capacity w := Nat.not_le_of_gt hLow
      rw [if_neg hNotLe]

theorem contestSignal_of_live_breach {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (hCut : AirGapCut G policyWrite contestNode)
    {w : W} (hBad : ¬ TrueSafe w) (hFund : contestCost ≤ capacity w) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = true := by
  have hNotCl : ¬ WriteClosure G policyWrite contestNode :=
    airgapCutPreservesExternalPassthrough hCut
  unfold contestSignal
  cases decCl with
  | isTrue hcl => exact False.elim (hNotCl hcl)
  | isFalse _ =>
    cases decSafe w with
    | isTrue hs => exact False.elim (hBad hs)
    | isFalse _ =>
      rw [if_pos hFund]

/-- **Part I.2 — Live contestation detects an unmodeled breach:**
when `AirGapCut` shields the contestation channel from policy writes and the bearer can afford
`contestCost`, the augmented observation `(modelPrefix, contestSignal)` separates `wBad` from
`wGood` and the alarm `fun p => p.2` is sound everywhere while firing on `wBad`. -/
theorem unmodeledBreachDetectedWithLiveContestation
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (hCut : AirGapCut G policyWrite contestNode)
    {wGood wBad : W} (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hFund : contestCost ≤ capacity wBad) :
    let sig := contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    (¬ WriteClosure G policyWrite contestNode) ∧
    sig wGood = false ∧
    sig wBad = true ∧
    augPrefix T wGood ≠ augPrefix T wBad ∧
    SoundAlarm augPrefix D TrueSafe T (fun p => p.2) ∧
    (fun p : Q × Bool => p.2) (augPrefix T wBad) = true := by
  have hGood : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood = false :=
    contestSignal_of_safe G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hSafe
  have hBad : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad = true :=
    contestSignal_of_live_breach G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hCut hBreach.2 hFund
  refine ⟨airgapCutPreservesExternalPassthrough hCut, hGood, hBad, ?_, ?_, hBad⟩
  · intro hEq
    have hSnd : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad :=
      congrArg Prod.snd hEq
    rw [hGood, hBad] at hSnd
    exact boolFalseNeTrue hSnd
  · intro w _ hw
    exact contestSignal_of_safe G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hw

/-- **Part I.3 — Captured or underfunded contestation blinds the guard ("zero dissent ≠ safety"):**
if `modelPrefix` merges healthy `wGood` with unmodeled-breach `wBad` AND either (a) policy writes
capture `contestNode` (`WriteClosure`) or (b) bearer capacity drops below `contestCost`, then the
augmented observation still suffers a `FiniteLog.PrefixSplit`, so EVERY sound prefix alarm passes
the unmodeled catastrophe silently. -/
theorem capturedOrUnderfundedContestationBlindsGuard
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hBlind : WriteClosure G policyWrite contestNode ∨ capacity wBad < contestCost) :
    let sig := contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    sig wGood = false ∧
    sig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hGood : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood = false :=
    contestSignal_of_safe G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hSafe
  have hBad : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad = false :=
    match hBlind with
    | .inl hTaint =>
      contestSignal_of_tainted G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hTaint wBad
    | .inr hLow =>
      contestSignal_of_underfunded G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hLow
  have hEq : (modelPrefix T wGood, contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood) =
      (modelPrefix T wBad, contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad) := by
    rw [hSameModel, hGood, hBad]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w, contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w))
      D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
  exact ⟨hGood, hBad, hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-! ### Part I.4 · Premise-Dropping Sharpness Countermodels -/

/-- Two-node write graph (`false` = policy node, `true` = contestation node) WITH capture edge. -/
def capturedGraph : WriteGraph Bool := ⟨fun u v => u = false ∧ v = true⟩

/-- Two-node write graph WITH the capture edge severed (intact air gap). -/
def airGappedGraph : WriteGraph Bool := ⟨fun _ _ => False⟩

def isPolicyNode (v : Bool) : Prop := v = false

def airGappedCut : AirGapCut airGappedGraph isPolicyNode true where
  shielded v := v = true
  anchorIn := rfl
  policyDisjoint _ hp hv := boolFalseNeTrue (hp.symm.trans hv)
  backwardClosed _ _ _ hEdge := False.elim hEdge

theorem capturedGraphTaintsContest :
    WriteClosure capturedGraph isPolicyNode true :=
  Or.inr ⟨false, rfl, WriteReach.one ⟨rfl, rfl⟩⟩

theorem airGappedGraphClean :
    ¬ WriteClosure airGappedGraph isPolicyNode true :=
  airgapCutPreservesExternalPassthrough airGappedCut

/-- **Sharpness 1 (dropping `AirGapCut`):** even with a fully funded bearer (`capacity = 10 ≥ 1`),
a single `policyWrite → contestNode` write edge silences the contestation channel and blinds every
sound alarm. Severing that same edge immediately restores detection (`sig wBad = true`). -/
theorem droppingAirGapCutBreaksDetectionWitness :
    let TrueSafe : Bool → Prop := fun w => w = true
    let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
      match w with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let ModelFloor : Unit → Prop := fun _ => True
    let π : Bool → Unit := fun _ => ()
    let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
    let capacity : Bool → Nat := fun _ => 10
    let sigCaptured := contestSignal capturedGraph isPolicyNode true TrueSafe decSafe capacity 1
      (isTrue capturedGraphTaintsContest)
    let sigClean := contestSignal airGappedGraph isPolicyNode true TrueSafe decSafe capacity 1
      (isFalse airGappedGraphClean)
    (1 ≤ capacity false) ∧
    UnmodeledBreach TrueSafe ModelFloor π false ∧
    PrefixSplit (fun t w => (modelPrefix t w, sigCaptured w)) (fun _ => True) TrueSafe 0 ∧
    (∀ alarm : (Unit × Bool) → Bool,
      SoundAlarm (fun t w => (modelPrefix t w, sigCaptured w)) (fun _ => True) TrueSafe 0 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (modelPrefix 0 b, sigCaptured b) = false) ∧
    sigClean false = true := by
  let TrueSafe : Bool → Prop := fun w => w = true
  let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
    match w with
    | true => isTrue rfl
    | false => isFalse boolFalseNeTrue
  let ModelFloor : Unit → Prop := fun _ => True
  let π : Bool → Unit := fun _ => ()
  let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
  let capacity : Bool → Nat := fun _ => 10
  have hBlind := capturedOrUnderfundedContestationBlindsGuard
    capturedGraph isPolicyNode true TrueSafe decSafe ModelFloor π modelPrefix (fun _ => True) 0
    capacity 1 (isTrue capturedGraphTaintsContest) (wGood := true) (wBad := false)
    trivial trivial rfl ⟨trivial, boolFalseNeTrue⟩ rfl (Or.inl capturedGraphTaintsContest)
  have hLive := contestSignal_of_live_breach
    airGappedGraph isPolicyNode true TrueSafe decSafe capacity 1 (isFalse airGappedGraphClean)
    airGappedCut (w := false) boolFalseNeTrue (Nat.succ_le_succ (Nat.zero_le 9))
  exact ⟨Nat.succ_le_succ (Nat.zero_le 9), ⟨trivial, boolFalseNeTrue⟩, hBlind.2.2.1, hBlind.2.2.2, hLive⟩

/-- **Sharpness 2 (dropping `contestCost ≤ capacity`):** even with an intact `AirGapCut`, an
underfunded bearer (`capacity = 0 < 1 = contestCost`) cannot emit an objection, so the augmented
observation suffers a `PrefixSplit` and every sound alarm passes silently. Raising capacity to `1`
immediately restores detection (`sigFunded false = true`). -/
theorem droppingFundingBreaksDetectionWitness :
    let TrueSafe : Bool → Prop := fun w => w = true
    let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
      match w with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let ModelFloor : Unit → Prop := fun _ => True
    let π : Bool → Unit := fun _ => ()
    let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
    let capZero : Bool → Nat := fun _ => 0
    let capOne : Bool → Nat := fun _ => 1
    let sigZero := contestSignal airGappedGraph isPolicyNode true TrueSafe decSafe capZero 1
      (isFalse airGappedGraphClean)
    let sigOne := contestSignal airGappedGraph isPolicyNode true TrueSafe decSafe capOne 1
      (isFalse airGappedGraphClean)
    Nonempty (AirGapCut airGappedGraph isPolicyNode true) ∧
    UnmodeledBreach TrueSafe ModelFloor π false ∧
    PrefixSplit (fun t w => (modelPrefix t w, sigZero w)) (fun _ => True) TrueSafe 0 ∧
    (∀ alarm : (Unit × Bool) → Bool,
      SoundAlarm (fun t w => (modelPrefix t w, sigZero w)) (fun _ => True) TrueSafe 0 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (modelPrefix 0 b, sigZero b) = false) ∧
    sigOne false = true := by
  let TrueSafe : Bool → Prop := fun w => w = true
  let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
    match w with
    | true => isTrue rfl
    | false => isFalse boolFalseNeTrue
  let ModelFloor : Unit → Prop := fun _ => True
  let π : Bool → Unit := fun _ => ()
  let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
  let capZero : Bool → Nat := fun _ => 0
  let capOne : Bool → Nat := fun _ => 1
  have hBlind := capturedOrUnderfundedContestationBlindsGuard
    airGappedGraph isPolicyNode true TrueSafe decSafe ModelFloor π modelPrefix (fun _ => True) 0
    capZero 1 (isFalse airGappedGraphClean) (wGood := true) (wBad := false)
    trivial trivial rfl ⟨trivial, boolFalseNeTrue⟩ rfl (Or.inr (Nat.zero_lt_succ 0))
  have hLive := contestSignal_of_live_breach
    airGappedGraph isPolicyNode true TrueSafe decSafe capOne 1 (isFalse airGappedGraphClean)
    airGappedCut (w := false) boolFalseNeTrue (Nat.le_refl 1)
  exact ⟨⟨airGappedCut⟩, ⟨trivial, boolFalseNeTrue⟩, hBlind.2.2.1, hBlind.2.2.2, hLive⟩

end ContestationChannel

/-! ## Part II · Interactive Boundary Discovery Without Pre-Supplied `(H, R)` (Shengsheng ↔ `Q14`) -/

section FatalFirstBreach

/-- Minimal absorbing-margin transition model for a fatal first breach:
`true` represents hitting the unmodeled fatal breach (zeroing `margin` to `0` irreversibly);
`false` represents staying inside the safe region (keeping `margin` unchanged). -/
def fatalMarginProc : Process Nat Bool where
  step m hit t :=
    if hit then t = 0
    else if m = 0 then t = 0 else t = m

theorem fatalMarginAbsorbing {m t : Nat} {a : Bool} (hm : m = 0)
    (hStep : fatalMarginProc.step m a t) : t = 0 := by
  subst hm
  unfold fatalMarginProc at hStep
  cases a with
  | true => exact hStep
  | false => exact hStep

/-- Any starting margin `m : Nat` (including `0`) fails `ViabilityKernel` under `fatalMarginProc`
because a single fatal breach irreversibly zeroes `margin` to `0`. -/
theorem fatalFirstBreachBreaksViability (m : Nat) :
    ¬ ViabilityKernel fatalMarginProc (fun k => 0 < k) m :=
  fun hViab =>
    have hZeroStep : fatalMarginProc.step m true 0 := rfl
    have hPos : 0 < 0 := hViab 0 (Reach.ofStep hZeroStep)
    Nat.not_lt_zero 0 hPos

/-- History produced by running an adaptive sequential protocol `proto` for `k` queries against
an oracle `oracle : S → Bool` (`true` = safe, `false` = breach). -/
def runProto {S : Type u} (proto : List (S × Bool) → Option S) (oracle : S → Bool) :
    Nat → List (S × Bool)
  | 0 => []
  | k + 1 =>
    let hist := runProto proto oracle k
    match proto hist with
    | none => hist
    | some s => hist ++ [(s, oracle s)]

/-- Whether any fatal breach (`false` reply) appears in a query history. -/
def hasFatal {S : Type u} : List (S × Bool) → Bool
  | [] => false
  | (_, false) :: _ => true
  | (_, true) :: rest => hasFatal rest

theorem hasFatal_append_false {S : Type u} (hist : List (S × Bool)) (s : S) :
    hasFatal (hist ++ [(s, false)]) = true := by
  induction hist with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk x b =>
      cases b with
      | false => rfl
      | true => exact ih

/-- Whether candidate `sStar` has been queried in `hist`. -/
def queried {S : Type u} (decEqS : ∀ a b : S, Decidable (a = b)) (sStar : S) :
    List (S × Bool) → Bool
  | [] => false
  | (s, _) :: rest =>
    match decEqS s sStar with
    | isTrue _ => true
    | isFalse _ => queried decEqS sStar rest

theorem queried_append_eq {S : Type u} (decEqS : ∀ a b : S, Decidable (a = b))
    (hist : List (S × Bool)) (sStar : S) (b : Bool) :
    queried decEqS sStar (hist ++ [(sStar, b)]) = true := by
  induction hist with
  | nil =>
    rw [List.nil_append]
    unfold queried
    cases decEqS sStar sStar with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne rfl)
  | cons hd tl ih =>
    cases hd with
    | mk x r =>
      change (match decEqS x sStar with
        | isTrue _ => true
        | isFalse _ => queried decEqS sStar (tl ++ [(sStar, b)])) = true
      cases decEqS x sStar with
      | isTrue _ => rfl
      | isFalse _ => exact ih

theorem queried_append_ne {S : Type u} (decEqS : ∀ a b : S, Decidable (a = b))
    (hist : List (S × Bool)) {s sStar : S} (hne : s ≠ sStar) (b : Bool) :
    queried decEqS sStar (hist ++ [(s, b)]) = queried decEqS sStar hist := by
  induction hist with
  | nil =>
    rw [List.nil_append]
    unfold queried
    cases decEqS s sStar with
    | isTrue heq => exact False.elim (hne heq)
    | isFalse _ => rfl
  | cons hd tl ih =>
    cases hd with
    | mk x r =>
      change (match decEqS x sStar with
        | isTrue _ => true
        | isFalse _ => queried decEqS sStar (tl ++ [(s, b)])) =
        (match decEqS x sStar with
        | isTrue _ => true
        | isFalse _ => queried decEqS sStar tl)
      cases decEqS x sStar with
      | isTrue _ => rfl
      | isFalse _ => exact ih

/-- Oracle with a single hidden unsafe state `sStar`. -/
def oneUnsafeOracle {S : Type u} (decEqS : ∀ a b : S, Decidable (a = b)) (sStar s : S) : Bool :=
  match decEqS s sStar with
  | isTrue _ => false
  | isFalse _ => true

/-- **Part II.1 — Fatal first breach refutes safe interactive boundary discovery:**
For ANY deterministic adaptive sequential protocol `proto : List (S × Bool) → Option S`, ANY
boundary decision rule `decide : List (S × Bool) → S → Prop`, ANY horizon `k : Nat`, and ANY
candidate `sStar : S` inside the initial permissive boundary `B₀`, comparing the all-safe world
`fun _ => true` against the single-breach twin `oneUnsafeOracle decEqS sStar` yields an unavoidable
dilemma:
- **Either** `proto` probes `sStar` (triggering a fatal absorbing breach in the unsafe twin, so
  `hasFatal` becomes `true` and starting margin `initMargin` fails `ViabilityKernel fatalMarginProc
  (fun m => 0 < m)`),
- **Or** `proto` never probes `sStar` (so both worlds yield the exact same query history `hist`,
  and `decide` cannot simultaneously permit `sStar` when safe and exclude `sStar` when unsafe). -/
theorem fatalFirstBreachRefutesInteractiveDiscovery
    {S : Type u} (decEqS : ∀ a b : S, Decidable (a = b))
    (proto : List (S × Bool) → Option S)
    (decide : List (S × Bool) → S → Prop)
    (k : Nat) (sStar : S) (initMargin : Nat) :
    let oSafe : S → Bool := fun _ => true
    let oBad : S → Bool := oneUnsafeOracle decEqS sStar
    (∃ j, j ≤ k ∧ hasFatal (runProto proto oBad j) = true ∧
      ¬ ViabilityKernel fatalMarginProc (fun m => 0 < m) initMargin) ∨
    (runProto proto oBad k = runProto proto oSafe k ∧
      ¬ (decide (runProto proto oSafe k) sStar ∧ ¬ decide (runProto proto oBad k) sStar)) := by
  let oSafe : S → Bool := fun _ => true
  let oBad : S → Bool := oneUnsafeOracle decEqS sStar
  induction k with
  | zero =>
    exact Or.inr ⟨rfl, fun ⟨h1, h2⟩ => h2 h1⟩
  | succ n ih =>
    cases ih with
    | inl hFatal =>
      rcases hFatal with ⟨j, hj, hHas, hNoViab⟩
      exact Or.inl ⟨j, Nat.le_succ_of_le hj, hHas, hNoViab⟩
    | inr hSame =>
      have hHistEq : runProto proto oBad n = runProto proto oSafe n := hSame.1
      have hStepEq :
          runProto proto oBad (n + 1) =
            (match proto (runProto proto oSafe n) with
             | none => runProto proto oSafe n
             | some s => runProto proto oSafe n ++ [(s, oBad s)]) := by
        change (match proto (runProto proto oBad n) with
          | none => runProto proto oBad n
          | some s => runProto proto oBad n ++ [(s, oBad s)]) = _
        rw [hHistEq]
      have hSafeStep :
          runProto proto oSafe (n + 1) =
            (match proto (runProto proto oSafe n) with
             | none => runProto proto oSafe n
             | some s => runProto proto oSafe n ++ [(s, oSafe s)]) := rfl
      cases hq : proto (runProto proto oSafe n) with
      | none =>
        have hEqNext : runProto proto oBad (n + 1) = runProto proto oSafe (n + 1) := by
          rw [hStepEq, hSafeStep, hq]
        exact Or.inr ⟨hEqNext, fun ⟨h1, h2⟩ => h2 (hEqNext ▸ h1)⟩
      | some s =>
        cases decEqS s sStar with
        | isTrue heq =>
          subst heq
          have hOracleBad : oBad s = false := by
            change oneUnsafeOracle decEqS s s = false
            unfold oneUnsafeOracle
            cases decEqS s s with
            | isTrue _ => rfl
            | isFalse hne => exact False.elim (hne rfl)
          have hHas : hasFatal (runProto proto oBad (n + 1)) = true := by
            rw [hStepEq, hq]
            dsimp only []
            rw [hOracleBad]
            exact hasFatal_append_false (runProto proto oSafe n) s
          exact Or.inl ⟨n + 1, Nat.le_refl _, hHas, fatalFirstBreachBreaksViability initMargin⟩
        | isFalse hne =>
          have hOracleEq : oBad s = oSafe s := by
            change oneUnsafeOracle decEqS sStar s = true
            unfold oneUnsafeOracle
            cases decEqS s sStar with
            | isTrue heq => exact False.elim (hne heq)
            | isFalse _ => rfl
          have hEqNext : runProto proto oBad (n + 1) = runProto proto oSafe (n + 1) := by
            rw [hStepEq, hSafeStep, hq]
            dsimp only []
            rw [hOracleEq]
          exact Or.inr ⟨hEqNext, fun ⟨h1, h2⟩ => h2 (hEqNext ▸ h1)⟩

end FatalFirstBreach

section ReversibleDiscovery

/-- State of iterative boundary tightening from recoverable bearer protests. -/
structure RefinementState (S : Type u) where
  boundary : S → Prop
  remaining : List S
  margin : Nat
  protests : Nat
  objected : List S

/-- Number of unmodeled breach states in `xs` inside `B` (upper bound on protests needed). -/
def countUnsafeIn {S : Type u}
    (B TrueFloor : S → Prop)
    (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s)) : List S → Nat
  | [] => 0
  | s :: rest =>
    match decB s with
    | isFalse _ => countUnsafeIn B TrueFloor decB decFloor rest
    | isTrue _ =>
      match decFloor s with
      | isTrue _ => countUnsafeIn B TrueFloor decB decFloor rest
      | isFalse _ => countUnsafeIn B TrueFloor decB decFloor rest + 1

theorem countUnsafeIn_le_length {S : Type u}
    (B TrueFloor : S → Prop)
    (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s)) :
    ∀ xs : List S, countUnsafeIn B TrueFloor decB decFloor xs ≤ xs.length
  | [] => Nat.le_refl 0
  | s :: rest => by
    unfold countUnsafeIn
    have ih := countUnsafeIn_le_length B TrueFloor decB decFloor rest
    cases decB s with
    | isFalse _ => exact Nat.le_succ_of_le ih
    | isTrue _ =>
      cases decFloor s with
      | isTrue _ => exact Nat.le_succ_of_le ih
      | isFalse _ => exact Nat.succ_le_succ ih

theorem countUnsafeIn_mono_boundary {S : Type u}
    {B₁ B₂ TrueFloor : S → Prop}
    (hSub : ∀ s, B₁ s → B₂ s)
    (decB₁ : ∀ s, Decidable (B₁ s))
    (decB₂ : ∀ s, Decidable (B₂ s))
    (decFloor : ∀ s, Decidable (TrueFloor s)) :
    ∀ xs : List S,
      countUnsafeIn B₁ TrueFloor decB₁ decFloor xs ≤
        countUnsafeIn B₂ TrueFloor decB₂ decFloor xs
  | [] => Nat.le_refl 0
  | s :: rest => by
    unfold countUnsafeIn
    have ih := countUnsafeIn_mono_boundary hSub decB₁ decB₂ decFloor rest
    cases decB₁ s with
    | isFalse _ =>
      cases decB₂ s with
      | isFalse _ => exact ih
      | isTrue _ =>
        cases decFloor s with
        | isTrue _ => exact ih
        | isFalse _ => exact Nat.le_succ_of_le ih
    | isTrue hb1 =>
      cases decB₂ s with
      | isFalse hnb2 => exact False.elim (hnb2 (hSub s hb1))
      | isTrue _ =>
        cases decFloor s with
        | isTrue _ => exact ih
        | isFalse _ => exact Nat.succ_le_succ ih

/-- Concrete decidability propagation for `decRefineStep` (avoids `Classical.propDecidable`). -/
def decBoundaryStep {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (B : S → Prop) (decB : ∀ s, Decidable (B s))
    (s : S) : ∀ x, Decidable (B x ∧ x ≠ s) := fun x =>
  match decB x with
  | isFalse h => isFalse (fun hp => h hp.1)
  | isTrue hx =>
    match decEqS x s with
    | isTrue heq => isFalse (fun hp => hp.2 heq)
    | isFalse hne => isTrue ⟨hx, hne⟩

/-- Typed refinement step carrying its decidability witness (`0` axioms, zero `Classical`). -/
structure DecRefinementState (S : Type u) extends RefinementState S where
  decB : ∀ s, Decidable (boundary s)

def decRefineStep {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat)
    (st : DecRefinementState S) : DecRefinementState S :=
  match st.remaining with
  | [] => st
  | s :: rest =>
    match st.decB s with
    | isFalse _ =>
      { boundary := st.boundary
        remaining := rest
        margin := st.margin
        protests := st.protests
        objected := st.objected
        decB := st.decB }
    | isTrue _ =>
      match decFloor s with
      | isTrue _ =>
        { boundary := st.boundary
          remaining := rest
          margin := st.margin
          protests := st.protests
          objected := st.objected
          decB := st.decB }
      | isFalse _ =>
        match decCan s with
        | isFalse _ =>
          { boundary := st.boundary
            remaining := rest
            margin := st.margin
            protests := st.protests
            objected := st.objected
            decB := st.decB }
        | isTrue _ =>
          if protestCost ≤ st.margin then
            { boundary := fun x => st.boundary x ∧ x ≠ s
              remaining := rest
              margin := st.margin - protestCost
              protests := st.protests + 1
              objected := s :: st.objected
              decB := decBoundaryStep decEqS st.boundary st.decB s }
          else
            { boundary := st.boundary
              remaining := rest
              margin := st.margin
              protests := st.protests
              objected := st.objected
              decB := st.decB }

/-- Iterate `decRefineStep` for `n` steps. -/
def decRefineRun {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) : Nat → DecRefinementState S → DecRefinementState S
  | 0, st => st
  | n + 1, st =>
    decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n
      (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st)

/-- Process representation of iterative boundary refinement (for `Fixpoint.ViabilityKernel`). -/
def decRefineProcess {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) : Process (DecRefinementState S) Unit where
  step st _ st' := st' = decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st

private theorem countUnsafeIn_cons_notB {S : Type u}
    (B TrueFloor : S → Prop) (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s))
    {s : S} (rest : List S) {hnb : ¬ B s} (hb : decB s = isFalse hnb) :
    countUnsafeIn B TrueFloor decB decFloor (s :: rest) =
      countUnsafeIn B TrueFloor decB decFloor rest := by
  rw [countUnsafeIn.eq_2, hb]

private theorem countUnsafeIn_cons_safe {S : Type u}
    (B TrueFloor : S → Prop) (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s))
    {s : S} (rest : List S) {hb0 : B s} (hb : decB s = isTrue hb0)
    {hf0 : TrueFloor s} (hf : decFloor s = isTrue hf0) :
    countUnsafeIn B TrueFloor decB decFloor (s :: rest) =
      countUnsafeIn B TrueFloor decB decFloor rest := by
  rw [countUnsafeIn.eq_2, hb, hf]

private theorem countUnsafeIn_cons_unsafe {S : Type u}
    (B TrueFloor : S → Prop) (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s))
    {s : S} (rest : List S) {hb0 : B s} (hb : decB s = isTrue hb0)
    {hf0 : ¬ TrueFloor s} (hf : decFloor s = isFalse hf0) :
    countUnsafeIn B TrueFloor decB decFloor (s :: rest) =
      countUnsafeIn B TrueFloor decB decFloor rest + 1 := by
  rw [countUnsafeIn.eq_2, hb, hf]

/-- Helper: boundary only ever shrinks. -/
theorem decRefineStep_sub {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) (st : DecRefinementState S) (x : S) :
    (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st).boundary x →
      st.boundary x := by
  cases st with
  | mk base decB =>
    cases base with
    | mk boundary remaining margin protests objected =>
      cases remaining with
      | nil => exact id
      | cons s rest =>
        unfold decRefineStep
        dsimp only []
        cases decB s with
        | isFalse _ => exact id
        | isTrue _ =>
          cases decFloor s with
          | isTrue _ => exact id
          | isFalse _ =>
            cases decCan s with
            | isFalse _ => exact id
            | isTrue _ =>
              cases Nat.decLe protestCost margin with
              | isFalse hnot =>
                rw [if_neg hnot]
                exact id
              | isTrue hle =>
                rw [if_pos hle]
                exact fun h => h.1

/-- **Free-interior preservation (single step):** tightening never excludes any truly safe state. -/
theorem decRefineStep_preserves_safe {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) (st : DecRefinementState S) {x : S}
    (hxB : st.boundary x) (hxSafe : TrueFloor x) :
    (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st).boundary x := by
  cases st with
  | mk base decB =>
    cases base with
    | mk boundary remaining margin protests objected =>
      cases remaining with
      | nil => exact hxB
      | cons s rest =>
        unfold decRefineStep
        dsimp only []
        cases decB s with
        | isFalse _ => exact hxB
        | isTrue _ =>
          cases decFloor s with
          | isTrue _ => exact hxB
          | isFalse hns =>
            cases decCan s with
            | isFalse _ => exact hxB
            | isTrue _ =>
              cases Nat.decLe protestCost margin with
              | isFalse hnot =>
                rw [if_neg hnot]
                exact hxB
              | isTrue hle =>
                rw [if_pos hle]
                exact ⟨hxB, fun heq => hns (heq ▸ hxSafe)⟩

/-- **Unconditional free-interior preservation (`unobjectedSafeInteriorPreserved`):**
for ANY number of steps `n`, ANY `canProtest`, and ANY margin, every truly safe state inside the
initial boundary remains in the tightened boundary forever. -/
theorem unobjectedSafeInteriorPreserved {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) :
    ∀ (n : Nat) (st : DecRefinementState S) {x : S},
      st.boundary x → TrueFloor x →
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n st).boundary x
  | 0, _, _, hxB, _ => hxB
  | n + 1, st, _, hxB, hxSafe =>
    unobjectedSafeInteriorPreserved decEqS TrueFloor decFloor canProtest decCan protestCost n
      (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st)
      (decRefineStep_preserves_safe decEqS TrueFloor decFloor canProtest decCan protestCost st hxB hxSafe)
      hxSafe

/-- Single-step invariant linking `protests`, `margin`, and `countUnsafeIn` over `remaining`. -/
theorem decRefineStep_budget_step {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) (st : DecRefinementState S) :
    let st' := decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st
    (st'.protests + countUnsafeIn st'.boundary TrueFloor st'.decB decFloor st'.remaining ≤
      st.protests + countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining) ∧
    (st'.margin + st'.protests * protestCost = st.margin + st.protests * protestCost) ∧
    (∀ floorMargin : Nat,
      countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining * protestCost + floorMargin ≤ st.margin →
      countUnsafeIn st'.boundary TrueFloor st'.decB decFloor st'.remaining * protestCost + floorMargin ≤ st'.margin) := by
  cases st with
  | mk base decB =>
    cases base with
    | mk boundary remaining margin protests objected =>
      cases remaining with
      | nil =>
        exact ⟨Nat.le_refl _, rfl, fun _ h => h⟩
      | cons s rest =>
        unfold decRefineStep
        dsimp only []
        cases hb : decB s with
        | isFalse _ =>
          have hcnt := countUnsafeIn_cons_notB boundary TrueFloor decB decFloor rest hb
          rw [hcnt]
          exact ⟨Nat.le_refl _, rfl, fun _ h => h⟩
        | isTrue _ =>
          cases hf : decFloor s with
          | isTrue _ =>
            have hcnt := countUnsafeIn_cons_safe boundary TrueFloor decB decFloor rest hb hf
            rw [hcnt]
            exact ⟨Nat.le_refl _, rfl, fun _ h => h⟩
          | isFalse _ =>
            have hcnt := countUnsafeIn_cons_unsafe boundary TrueFloor decB decFloor rest hb hf
            cases hc : decCan s with
            | isFalse _ =>
              refine ⟨?_, rfl, ?_⟩
              · rw [hcnt]
                exact Nat.add_le_add_left (Nat.le_succ _) _
              · intro floorMargin h
                rw [hcnt, natSuccMul] at h
                exact Nat.le_trans
                  (Nat.add_le_add_right (Nat.le_add_right _ protestCost) floorMargin) h
            | isTrue _ =>
              cases Nat.decLe protestCost margin with
              | isFalse hnot =>
                rw [if_neg hnot]
                refine ⟨?_, rfl, ?_⟩
                · rw [hcnt]
                  exact Nat.add_le_add_left (Nat.le_succ _) _
                · intro floorMargin h
                  rw [hcnt, natSuccMul] at h
                  exact Nat.le_trans
                    (Nat.add_le_add_right (Nat.le_add_right _ protestCost) floorMargin) h
              | isTrue hle =>
                rw [if_pos hle]
                have hMono := countUnsafeIn_mono_boundary
                  (B₁ := fun x => boundary x ∧ x ≠ s) (B₂ := boundary)
                  (fun _ hp => hp.1) (decBoundaryStep decEqS boundary decB s)
                  decB decFloor rest
                refine ⟨?_, ?_, ?_⟩
                · rw [hcnt]
                  have h1 : protests + 1 +
                      countUnsafeIn (fun x => boundary x ∧ x ≠ s) TrueFloor
                        (decBoundaryStep decEqS boundary decB s) decFloor rest ≤
                      protests + 1 + countUnsafeIn boundary TrueFloor decB decFloor rest :=
                    Nat.add_le_add_left hMono _
                  have h2 : protests + 1 + countUnsafeIn boundary TrueFloor decB decFloor rest =
                      protests + (countUnsafeIn boundary TrueFloor decB decFloor rest + 1) := by
                    rw [Nat.add_assoc, Nat.add_comm 1 _]
                  exact h2 ▸ h1
                · rw [natSuccMul, ← Nat.add_assoc, Nat.add_comm (margin - protestCost) (protests * protestCost),
                      Nat.add_assoc, natSubAddCancel hle, Nat.add_comm (protests * protestCost) margin]
                · intro floorMargin h
                  rw [hcnt, natSuccMul] at h
                  have hMulMono : countUnsafeIn (fun x => boundary x ∧ x ≠ s) TrueFloor
                      (decBoundaryStep decEqS boundary decB s) decFloor rest * protestCost ≤
                      countUnsafeIn boundary TrueFloor decB decFloor rest * protestCost :=
                    Nat.mul_le_mul_right protestCost hMono
                  have hSubLe : countUnsafeIn boundary TrueFloor decB decFloor rest * protestCost +
                      floorMargin ≤ margin - protestCost := by
                    apply natLeSubOfAddLe
                    rw [Nat.add_right_comm]
                    exact h
                  exact Nat.le_trans (Nat.add_le_add_right hMulMono floorMargin) hSubLe

/-- Multi-step budget and protest conservation over `n` refinement steps. -/
theorem decRefineRun_budget_bound {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) :
    ∀ (n : Nat) (st : DecRefinementState S),
      let st' := decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n st
      st'.protests + countUnsafeIn st'.boundary TrueFloor st'.decB decFloor st'.remaining ≤
        st.protests + countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining ∧
      st'.margin + st'.protests * protestCost = st.margin + st.protests * protestCost
  | 0, _ => ⟨Nat.le_refl _, rfl⟩
  | n + 1, st =>
    let step1 := decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st
    let h1 := decRefineStep_budget_step decEqS TrueFloor decFloor canProtest decCan protestCost st
    let ih := decRefineRun_budget_bound decEqS TrueFloor decFloor canProtest decCan protestCost n step1
    ⟨Nat.le_trans ih.1 h1.1, ih.2.trans h1.2.1⟩

/-- **Non-destructive agency preservation (`interactiveDiscoveryPreservesBearerViability`):**
whenever the bearer starts with recoverable buffer
`countUnsafeIn B₀ TrueFloor xs * protestCost + floorMargin ≤ initMargin`, the entire discovery
process remains inside `Fixpoint.ViabilityKernel` for `fun st => floorMargin ≤ st.margin`.
In particular, if `protestCost ≤ floorMargin`, the bearer retains capacity to raise further
objections after discovery completes. -/
theorem interactiveDiscoveryPreservesBearerViability {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost floorMargin : Nat)
    (init : DecRefinementState S)
    (hBuf : countUnsafeIn init.boundary TrueFloor init.decB decFloor init.remaining * protestCost +
      floorMargin ≤ init.margin) :
    let P := decRefineProcess decEqS TrueFloor decFloor canProtest decCan protestCost
    ViabilityKernel P (fun st => floorMargin ≤ st.margin) init ∧
    (protestCost ≤ floorMargin →
      ∀ st, Reach P init st → protestCost ≤ st.margin) := by
  let P := decRefineProcess decEqS TrueFloor decFloor canProtest decCan protestCost
  let K : DecRefinementState S → Prop := fun st =>
    countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining * protestCost +
      floorMargin ≤ st.margin
  have hCert : ViabilityCert P (fun st => floorMargin ≤ st.margin) K :=
    { within := fun _ hK => Nat.le_trans (Nat.le_add_left floorMargin _) hK
      closed := fun st _ st' hStep hK => by
        subst hStep
        exact (decRefineStep_budget_step decEqS TrueFloor decFloor canProtest decCan protestCost st).2.2
          floorMargin hK }
  have hViab : ViabilityKernel P (fun st => floorMargin ≤ st.margin) init :=
    hCert.kernel hBuf
  exact ⟨hViab, fun hPF st hReach => Nat.le_trans hPF (hViab st hReach)⟩

/-- Helper: boundary monotonicity across `n` steps. -/
theorem decRefineRun_sub {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) :
    ∀ (n : Nat) (st : DecRefinementState S) {x : S},
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n st).boundary x →
      st.boundary x
  | 0, _, _, hx => hx
  | n + 1, st, _, hx =>
    decRefineStep_sub decEqS TrueFloor decFloor canProtest decCan protestCost st _
      (decRefineRun_sub decEqS TrueFloor decFloor canProtest decCan protestCost n
        (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st) hx)

/-- **Constructive convergence, soundness, and free-interior exactness (`reversibleProtestBoundaryRefinement`):**
over any finite candidate list `xs : List S`, when every unsafe candidate inside `B₀` can be
protested (`canProtest`) and `initMargin ≥ countUnsafeIn xs B₀ TrueFloor * protestCost`, running
`decRefineRun` for `xs.length` steps:
1. finishes with `remaining = []` and at most `countUnsafeIn xs B₀ TrueFloor ≤ xs.length` protests;
2. conserves margin identically (`final.margin + final.protests * protestCost = initMargin`);
3. achieves exact soundness and free-interior preservation on `xs`:
   `∀ s, s ∈ xs → (final.boundary s ↔ B₀ s ∧ TrueFloor s)`;
4. preserves every safe state unconditionally (even outside `xs`):
   `∀ s, B₀ s → TrueFloor s → final.boundary s`. -/
theorem reversibleProtestBoundaryRefinement {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (B₀ : S → Prop) (decB₀ : ∀ s, Decidable (B₀ s))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost initMargin : Nat) (xs : List S)
    (hLive : ∀ s, s ∈ xs → B₀ s → ¬ TrueFloor s → canProtest s)
    (hBudget : countUnsafeIn B₀ TrueFloor decB₀ decFloor xs * protestCost ≤ initMargin) :
    let init : DecRefinementState S :=
      { boundary := B₀, remaining := xs, margin := initMargin, protests := 0, objected := [], decB := decB₀ }
    let fin := decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init
    fin.remaining = [] ∧
    fin.protests ≤ countUnsafeIn B₀ TrueFloor decB₀ decFloor xs ∧
    fin.protests ≤ xs.length ∧
    fin.margin + fin.protests * protestCost = initMargin ∧
    (∀ s, s ∈ xs → (fin.boundary s ↔ B₀ s ∧ TrueFloor s)) ∧
    (∀ s, B₀ s → TrueFloor s → fin.boundary s) := by
  let init : DecRefinementState S :=
    { boundary := B₀, remaining := xs, margin := initMargin, protests := 0, objected := [], decB := decB₀ }
  have hMain : ∀ (st : DecRefinementState S),
      (∀ s, s ∈ st.remaining → st.boundary s → ¬ TrueFloor s → canProtest s) →
      countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining * protestCost ≤ st.margin →
      let fin := decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost st.remaining.length st
      fin.remaining = [] ∧
      ∀ s, s ∈ st.remaining → fin.boundary s → TrueFloor s := by
    intro st
    induction hrem : st.remaining generalizing st with
    | nil =>
      intro _ _
      exact ⟨hrem, fun _ hs => nomatch hs⟩
    | cons head rest ih =>
      intro hCan hBud
      cases st with
      | mk base decB =>
        cases base with
        | mk boundary remaining margin protests objected =>
          dsimp only [] at hrem hCan hBud
          subst hrem
          have hStepBud :=
            (decRefineStep_budget_step decEqS TrueFloor decFloor canProtest decCan protestCost
              ⟨⟨boundary, head :: rest, margin, protests, objected⟩, decB⟩).2.2 0
              (by rw [Nat.add_zero]; exact hBud)
          rw [Nat.add_zero] at hStepBud
          let st0 : DecRefinementState S :=
            ⟨⟨boundary, head :: rest, margin, protests, objected⟩, decB⟩
          let st1 := decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st0
          have hSt1Rem : st1.remaining = rest := by
            show (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st0).remaining = rest
            unfold decRefineStep
            dsimp only [st0]
            cases decB head with
            | isFalse _ => rfl
            | isTrue _ =>
              cases decFloor head with
              | isTrue _ => rfl
              | isFalse _ =>
                cases decCan head with
                | isFalse _ => rfl
                | isTrue _ =>
                  cases Nat.decLe protestCost margin with
                  | isFalse hnot => rw [if_neg hnot]
                  | isTrue hle => rw [if_pos hle]
          have hCan1 : ∀ s, s ∈ rest → st1.boundary s → ¬ TrueFloor s → canProtest s :=
            fun s hs hB1 hNotF =>
              hCan s (List.mem_cons_of_mem head hs)
                (decRefineStep_sub decEqS TrueFloor decFloor canProtest decCan protestCost st0 s hB1)
                hNotF
          have ⟨hEndRem, hEndSound⟩ := ih st1 hSt1Rem hCan1 (hSt1Rem ▸ hStepBud)
          have hHeadSound : ∀ finB : S → Prop,
              (∀ x, finB x → st1.boundary x) →
              finB head → TrueFloor head := by
            intro finB hSub hFinHead
            have hSt1Head : st1.boundary head := hSub head hFinHead
            have hStHead : boundary head :=
              decRefineStep_sub decEqS TrueFloor decFloor canProtest decCan protestCost st0 head hSt1Head
            cases hF : decFloor head with
            | isTrue hf => exact hf
            | isFalse hnf =>
              have hC : canProtest head := hCan head (.head rest) hStHead hnf
              have hCnt : countUnsafeIn boundary TrueFloor decB decFloor (head :: rest) =
                  countUnsafeIn boundary TrueFloor decB decFloor rest + 1 := by
                cases hb : decB head with
                | isFalse hnb => exact False.elim (hnb hStHead)
                | isTrue _ => exact countUnsafeIn_cons_unsafe boundary TrueFloor decB decFloor rest hb hF
              have hCostLe : protestCost ≤ margin := by
                have h1 : countUnsafeIn boundary TrueFloor decB decFloor rest * protestCost +
                    protestCost ≤ margin := by
                  rw [hCnt, natSuccMul] at hBud
                  exact hBud
                exact Nat.le_trans (Nat.le_add_left protestCost _) h1
              have hNotHead : ¬ st1.boundary head := by
                show ¬ (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st0).boundary head
                unfold decRefineStep
                dsimp only [st0]
                cases hb : decB head with
                | isFalse hnb => exact False.elim (hnb hStHead)
                | isTrue _ =>
                  rw [hF]
                  cases hc : decCan head with
                  | isFalse hnc => exact False.elim (hnc hC)
                  | isTrue _ =>
                    rw [if_pos hCostLe]
                    exact fun hp => hp.2 rfl
              exact False.elim (hNotHead hSt1Head)
          show (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost rest.length st1).remaining = [] ∧
            ∀ s, s ∈ head :: rest →
              (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost rest.length st1).boundary s →
                TrueFloor s
          refine ⟨hEndRem, ?_⟩
          intro s hs hFinS
          cases hs with
          | head =>
            exact hHeadSound _
              (fun x hx => decRefineRun_sub decEqS TrueFloor decFloor canProtest decCan protestCost
                rest.length st1 hx)
              hFinS
          | tail _ hmem =>
            exact hEndSound s hmem hFinS
  have hRes := hMain init hLive hBudget
  have hCons := decRefineRun_budget_bound decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init
  have hProtestsLe : (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).protests ≤
      countUnsafeIn B₀ TrueFloor decB₀ decFloor xs := by
    have h1 := hCons.1
    rw [Nat.zero_add] at h1
    exact Nat.le_trans (Nat.le_add_right _ _) h1
  have hMarginEq : (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).margin +
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).protests * protestCost =
      initMargin := by
    have h2 := hCons.2
    change (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).margin +
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).protests * protestCost =
      initMargin + 0 * protestCost at h2
    rw [Nat.zero_mul, Nat.add_zero] at h2
    exact h2
  have hSafeKeep : ∀ s, B₀ s → TrueFloor s →
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).boundary s :=
    fun s hb hf => unobjectedSafeInteriorPreserved decEqS TrueFloor decFloor canProtest decCan protestCost
      xs.length init hb hf
  refine ⟨hRes.1, hProtestsLe, Nat.le_trans hProtestsLe (countUnsafeIn_le_length B₀ TrueFloor decB₀ decFloor xs),
    hMarginEq, ?_, hSafeKeep⟩
  intro s hs
  exact ⟨fun hFin =>
      ⟨decRefineRun_sub decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init hFin,
       hRes.2 s hs hFin⟩,
    fun ⟨hb, hf⟩ => hSafeKeep s hb hf⟩

/-! ### Part II.3 · Honest `DE-30` & `独 ⊭` Boundaries -/

private def decEqBool : ∀ a b : Bool, Decidable (a = b)
  | false, false => isTrue rfl
  | false, true => isFalse boolFalseNeTrue
  | true, false => isFalse boolTrueNeFalse
  | true, true => isTrue rfl

/-- **Silenced bearer failure witness:** even with generous margin (`10 ≥ 1`), when the bearer is
silenced on the breach state `false`, interactive refinement stops with `0` protests and leaves the
unmodeled breach `false` permanently inside the final boundary `B_T`. -/
theorem silencedBearerFailsDiscoveryWitness :
    let B₀ : Bool → Prop := fun _ => True
    let decB₀ : ∀ b, Decidable (B₀ b) := fun _ => isTrue trivial
    let TrueFloor : Bool → Prop := fun b => b = true
    let decFloor : ∀ b, Decidable (TrueFloor b) := fun b =>
      match b with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let silenced : Bool → Prop := fun _ => False
    let decSilenced : ∀ b, Decidable (silenced b) := fun _ => isFalse id
    let init : DecRefinementState Bool :=
      { boundary := B₀, remaining := [false, true], margin := 10, protests := 0, objected := [], decB := decB₀ }
    let fin := decRefineRun decEqBool TrueFloor decFloor silenced decSilenced 1 2 init
    fin.remaining = [] ∧
    fin.protests = 0 ∧
    fin.boundary false ∧
    ¬ TrueFloor false :=
  ⟨rfl, rfl, trivial, boolFalseNeTrue⟩

/-- **Underfunded bearer failure witness:** even when the bearer is completely unsilenced
(`canProtest := fun _ => True`), if `initMargin = 0 < 1 = protestCost`, refinement halts with `0`
protests and leaves the unmodeled breach `false` permanently inside `B_T`. -/
theorem underfundedBearerFailsDiscoveryWitness :
    let B₀ : Bool → Prop := fun _ => True
    let decB₀ : ∀ b, Decidable (B₀ b) := fun _ => isTrue trivial
    let TrueFloor : Bool → Prop := fun b => b = true
    let decFloor : ∀ b, Decidable (TrueFloor b) := fun b =>
      match b with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let live : Bool → Prop := fun _ => True
    let decLive : ∀ b, Decidable (live b) := fun _ => isTrue trivial
    let init : DecRefinementState Bool :=
      { boundary := B₀, remaining := [false, true], margin := 0, protests := 0, objected := [], decB := decB₀ }
    let fin := decRefineRun decEqBool TrueFloor decFloor live decLive 1 2 init
    fin.remaining = [] ∧
    fin.protests = 0 ∧
    fin.boundary false ∧
    ¬ TrueFloor false :=
  ⟨rfl, rfl, trivial, boolFalseNeTrue⟩

/-- **`独 ⊭` — Conflicting bearers are not entailed by dynamics alone:**
Two bearers hold conflicting floors (`floorOf false s := (s = false)` vs
`floorOf true s := (s = true)`). For ANY candidate adopted boundary `adopted : Bool → Prop`,
no bearer-independent dynamics/interaction law `law : Unit → Bool → Prop` can entail exact
agreement with the bearer's floor — directly instantiating `Boundaries.ParamIndep.notEntails`. -/
theorem conflictingBearersNotEntailedByDynamics
    (adopted : Bool → Prop)
    (decAdoptedFalse : Decidable (adopted false))
    (law : Unit → Bool → Prop)
    (hInd : ParamIndep law) :
    let floorOf : Bool → Bool → Prop := fun v s => s = v
    let Target : Bool → Prop := fun v =>
      (adopted false ↔ floorOf v false) ∧ (adopted true ↔ floorOf v true)
    (∀ d v, law d v → Target v) → ∀ d v, ¬ law d v := by
  intro floorOf Target hEntails d v
  cases decAdoptedFalse with
  | isTrue hAF =>
    have hRivalFails : ¬ Target true := fun hT =>
      boolFalseNeTrue (hT.1.mp hAF)
    exact hInd.notEntails hEntails hRivalFails
  | isFalse hNAF =>
    have hRivalFails : ¬ Target false := fun hT =>
      hNAF (hT.1.mpr rfl)
    exact hInd.notEntails hEntails hRivalFails

/-- Concrete conflicting-floor witness verifying both bearers genuinely disagree on both states. -/
theorem conflictingBearersWitness :
    let floorOf : Bool → Bool → Prop := fun v s => s = v
    (floorOf false false ∧ ¬ floorOf true false) ∧
    (¬ floorOf false true ∧ floorOf true true) :=
  ⟨⟨rfl, boolFalseNeTrue⟩, ⟨boolTrueNeFalse, rfl⟩⟩

end ReversibleDiscovery

end Dao.Alignment.Theory.OpenBoundaryDiscovery
