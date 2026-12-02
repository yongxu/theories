import Becoming.Prelude
import Becoming.Kernel.Modal
import Becoming.Keeping
import Becoming.Viability

/-!
# Cross-Scale Causal Pass-Through & Endogenous Discovery (`Becoming.PassThroughDiscovery`)

PT1, 2 December 2026. Pure `0`-axiom, `Init`-only relational & discrete core module
depending only on `Becoming.Prelude`, `Becoming.Kernel.Modal`, `Becoming.Keeping`,
and `Becoming.Viability` (`0` axioms, `0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`, `0` warnings).

Formalizes three discrete foundations of cross-scale causal pass-through and endogenous
probe discovery on the same run:

1. **Multi-Layer Pipeline Severing (`applyStack`, `bottleneck_merges_deep`,
   `bottleneck_refutes_deep_uniform`):**
   Whenever any intermediate stage in a deep composition merges two states, the entire
   downstream stack merges them, refuting every closed certificate and uniform policy built
   on the deep output (`Kernel.Modal.agree_refutes_closed_cert`, `GuardHorizon.fiber_of_uniform`).
2. **Relabelled Copy vs. Causal Bypass (`augmentWithCopy`, `redundant_copy_cannot_restore_uniform`,
   `augmentWithBypass`, `bypass_restores_uniform_iff`):**
   Appending any deterministic function `relabel (obs s)` of the existing observation cannot
   break fiber indistinguishability or restore `GuardHorizon.UniformPolicy`; adjoining a genuinely
   coupled bypass coordinate `bypass : S → B` restores `GuardHorizon.UniformPolicy` iff `bypass`
   separates every conflicting pair within each `obs` fiber.
3. **Stateful Endogenous Probe Discovery, Handoff, & Exact Headroom Cliff (`DiscoveryConfig`,
   `HistoryPolicy`, `endogenous_discovery_handoff_separation`, `exists_uniform_win_iff_split_fits`,
   `discovery_headroom_cliff`):**
   On an explicit dynamic plant where nominal runs require minimal reserve (`nominalReserve`)
   and anomalous runs hide an unobserved mechanism `mechanism : Bool`:
   - always probing fails nominal reserve constraints (`always_probe_fails_nominal`),
   - never probing fails the anomalous fiber split (`passive_fails_split`),
   - probing a redundant copy of the prior context fails the anomalous fiber split even after
     drawing `probeDraw` (`redundant_probe_fails_split`),
   - given nominal reserve fit (`nominalFits`), a uniform winning `HistoryPolicy` exists
     across all starts iff split headroom meets `floor + probeDraw + switchDraw + stepDraw`
     (`exists_uniform_win_iff_split_fits`), witnessed constructively by `endogenousDiscoveryPolicy`,
   - erasing the acquired calibration bit before the successor acts refutes uniform success
     on the exact same calibrated runs (`handoff_erasure_refutes`).
-/

namespace Becoming.PassThroughDiscovery

open Becoming
open Becoming.Kernel.Modal
open Becoming.GuardHorizon

universe u v w z

/-! ## 1. Multi-Layer Pipeline Severing & Relabelled Copy vs. Causal Bypass -/

/-- Sequential composition of a list of homogeneous layer maps `S → S`. -/
def applyStack {S : Type u} (layers : List (S → S)) (x : S) : S :=
  layers.foldl (fun acc layer => layer acc) x

/-- Constructive `foldl` append identity without axioms. -/
theorem foldl_append_pure {S : Type u} (step : S → (S → S) → S) :
    ∀ (pre suf : List (S → S)) (x : S),
      (pre ++ suf).foldl step x = suf.foldl step (pre.foldl step x)
  | [], _, _ => rfl
  | _ :: rest, suf, x => foldl_append_pure step rest suf (step x _)

/-- Appending suffix layers preserves `applyStack` factorization. -/
theorem applyStack_append {S : Type u} (pre suf : List (S → S)) (x : S) :
    applyStack (pre ++ suf) x = applyStack suf (applyStack pre x) :=
  foldl_append_pure (fun acc layer => layer acc) pre suf x

/-- A one-stage bottleneck `layer` merging the prefix outputs `(applyStack pre x, applyStack pre y)`
forces the entire deep stack `(pre ++ layer :: suf)` to output the same state. -/
theorem bottleneck_merges_deep {S : Type u} (pre : List (S → S)) (layer : S → S)
    (suf : List (S → S)) {x y : S}
    (hMerge : layer (applyStack pre x) = layer (applyStack pre y)) :
    applyStack (pre ++ layer :: suf) x = applyStack (pre ++ layer :: suf) y := by
  rw [applyStack_append, applyStack_append]
  change applyStack suf (layer (applyStack pre x)) = applyStack suf (layer (applyStack pre y))
  rw [hMerge]

/-- Any deep readout `readOut ∘ applyStack (pre ++ layer :: suf)` merges `(x, y)` whenever an
intermediate `layer` merges their prefix representations, refuting every closed certificate and
every uniform policy on a conflicting pair `(good x, ¬ good y)`. -/
theorem bottleneck_refutes_deep_uniform {S O A : Type}
    (pre : List (S → S)) (layer : S → S) (suf : List (S → S))
    (readOut : S → O) (good : S → A → Prop) (PropS : S → Prop)
    {x y : S} (hMerge : layer (applyStack pre x) = layer (applyStack pre y))
    (hPropX : PropS x) (hPropY : ¬ PropS y)
    (hConflict : ∀ a : A, good x a → ¬ good y a) :
    let deepObs : S → O := fun s => readOut (applyStack (pre ++ layer :: suf) s)
    let agree : S → S → Prop := fun s₁ s₂ => deepObs s₁ = deepObs s₂
    (∀ cert : S → Prop, Closed agree cert →
      ¬ ((∀ s, PropS s → cert s) ∧ (∀ s, cert s → PropS s))) ∧
    ¬ UniformPolicy deepObs good := by
  intro deepObs agree
  have hSame : deepObs x = deepObs y := by
    dsimp [deepObs]
    rw [bottleneck_merges_deep pre layer suf hMerge]
  refine ⟨fun cert hClosed =>
      (agree_refutes_closed_cert (U := S) (Agree := agree) hSame hPropX hPropY cert hClosed).2.2,
    fun hUnif => ?_⟩
  obtain ⟨a, ha⟩ := fiber_of_uniform deepObs good hUnif (deepObs x)
  exact hConflict a (ha x rfl) (ha y hSame.symm)

/-- Augment an observation map with a derived relabelling `relabel (obs s)`. -/
def augmentWithCopy {S : Type u} {O : Type v} {R : Type w}
    (obs : S → O) (relabel : O → R) (s : S) : O × R :=
  (obs s, relabel (obs s))

/-- Adding a relabelled copy preserves the exact observation fiber relation. -/
theorem copy_preserves_fiber {S : Type u} {O : Type v} {R : Type w}
    (obs : S → O) (relabel : O → R) (x y : S) :
    augmentWithCopy obs relabel x = augmentWithCopy obs relabel y ↔ obs x = obs y := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    unfold augmentWithCopy
    rw [h]

/-- A redundant copy `relabel (obs s)` cannot create a uniform policy where `obs` lacks one. -/
theorem redundant_copy_cannot_restore_uniform {S O R A : Type}
    (obs : S → O) (relabel : O → R) (good : S → A → Prop)
    (hNo : ¬ UniformPolicy obs good) :
    ¬ UniformPolicy (augmentWithCopy obs relabel) good := by
  intro ⟨pol, valid⟩
  apply hNo
  refine ⟨fun o => pol (o, relabel o), fun s => ?_⟩
  exact valid s

/-- Augment an observation map with a genuinely independent bypass coordinate `bypass : S → B`. -/
def augmentWithBypass {S : Type u} {O : Type v} {B : Type w}
    (obs : S → O) (bypass : S → B) (s : S) : O × B :=
  (obs s, bypass s)

/-- Adjoining a bypass coordinate restores `UniformPolicy` iff each `(o, b)` fiber admits a
common good action (given choice over `O × B`). -/
theorem bypass_restores_uniform_iff {S O B A : Type}
    (choice : Viability.ChoiceOver (O × B) A)
    (obs : S → O) (bypass : S → B) (good : S → A → Prop) :
    UniformPolicy (augmentWithBypass obs bypass) good ↔
      ∀ o b, ∃ a, ∀ s, obs s = o → bypass s = b → good s a := by
  refine (uniform_policy_iff_fiber_feasible choice (augmentWithBypass obs bypass) good).trans ?_
  constructor
  · intro hFeas o b
    obtain ⟨a, ha⟩ := hFeas (o, b)
    exact ⟨a, fun s ho hb => ha s (Prod.ext ho hb)⟩
  · intro hPair p
    obtain ⟨a, ha⟩ := hPair p.1 p.2
    exact ⟨a, fun s hs => ha s (congrArg Prod.fst hs) (congrArg Prod.snd hs)⟩

/-- If `obs` merges two conflicting states `(x, y)` yet `augmentWithBypass obs bypass` admits
a uniform policy, then the bypass coordinate necessarily separates `x` and `y`. -/
theorem bypass_separates_conflict {S O B A : Type}
    (obs : S → O) (bypass : S → B) (good : S → A → Prop)
    {x y : S} (hObs : obs x = obs y) (hConflict : ∀ a : A, good x a → ¬ good y a)
    (hUnif : UniformPolicy (augmentWithBypass obs bypass) good) :
    bypass x ≠ bypass y := by
  intro hByp
  obtain ⟨a, ha⟩ := fiber_of_uniform (augmentWithBypass obs bypass) good hUnif
    (augmentWithBypass obs bypass x)
  have hSame : augmentWithBypass obs bypass y = augmentWithBypass obs bypass x :=
    Prod.ext hObs.symm hByp.symm
  exact hConflict a (ha x rfl) (ha y hSame)

/-! ## 2. Stateful History-Dependent Endogenous Discovery, Handoff, & Headroom Cliff -/

/-- Probe action selected at tick 0 from the initial visible observation. -/
inductive ProbeAct where
  | none
  | copyContext
  | coupledBypass

/-- Plant parameters governing reserve balances and draws. -/
structure DiscoveryConfig where
  nominalReserve : Nat
  splitReserve : Nat
  floor : Nat
  probeDraw : Nat
  switchDraw : Nat
  stepDraw : Nat

/-- Initial hidden + visible state of an episode.
`anomaly = false` is a nominal run (tight reserve, no split); `anomaly = true` is a split run
where hidden `mechanism` inverts the required terminal response `Bool.xor fresh mechanism`. -/
structure EpisodeStart where
  anomaly : Bool
  mechanism : Bool
  context : Bool
  fresh : Bool

/-- Tick-0 observation visible before choosing a probe: `(anomaly, context)`. -/
def tick0Obs (x : EpisodeStart) : Bool × Bool :=
  (x.anomaly, x.context)

/-- Tick-1 probe output returned into the visible history after executing `p`. -/
def probeReading (x : EpisodeStart) : ProbeAct → Option Bool
  | .none => Option.none
  | .copyContext => some x.context
  | .coupledBypass => some (Bool.xor x.context x.mechanism)

/-- Reserve draw incurred at tick 0 by choosing probe `p`. -/
def probeReserveDraw (cfg : DiscoveryConfig) : ProbeAct → Nat
  | .none => 0
  | .copyContext => cfg.probeDraw
  | .coupledBypass => cfg.probeDraw

/-- Terminal action target required for safe task completion on episode `x`. -/
def targetResponse (x : EpisodeStart) : Bool :=
  if x.anomaly then Bool.xor x.fresh x.mechanism else x.fresh

/-- Terminal reserve draw incurred at tick 1 depending on whether the episode entered an
anomalous regime switch (`anomaly = true`) or remained nominal (`anomaly = false`). -/
def terminalDraw (cfg : DiscoveryConfig) (x : EpisodeStart) : Nat :=
  if x.anomaly then cfg.switchDraw + cfg.stepDraw else cfg.stepDraw

/-- Initial reserve available at the start of episode `x`. -/
def startReserve (cfg : DiscoveryConfig) (x : EpisodeStart) : Nat :=
  if x.anomaly then cfg.splitReserve else cfg.nominalReserve

/-- Total draw incurred along the episode for `(x, p)`. -/
def totalEpisodeDraw (cfg : DiscoveryConfig) (x : EpisodeStart) (p : ProbeAct) : Nat :=
  probeReserveDraw cfg p + terminalDraw cfg x

/-- State after tick 0, carrying the original start, the probe selected, and its returned sample. -/
structure HandoffState where
  episode : EpisodeStart
  probe : ProbeAct
  sample : Option Bool

/-- Execute tick 0 under a history policy's tick-0 probe selector. -/
def runTick0 (pickProbe : Bool × Bool → ProbeAct) (x : EpisodeStart) : HandoffState :=
  let p := pickProbe (tick0Obs x)
  ⟨x, p, probeReading x p⟩

/-- Visible history passed to the successor at tick 1: `(tick0Obs, sample, fresh)`.
Equal visible histories force identical terminal actions. -/
def visibleHistory (st : HandoffState) : (Bool × Bool) × Option Bool × Bool :=
  (tick0Obs st.episode, st.sample, st.episode.fresh)

/-- Erase the acquired tick-1 probe sample from the handoff record while leaving the plant,
probe draw, and fresh reading unchanged. -/
def eraseProbeSample (h : (Bool × Bool) × Option Bool × Bool) :
    (Bool × Bool) × Option Bool × Bool :=
  (h.1, Option.none, h.2.2)

/-- Two-stage history-dependent policy (`chooseProbe` on tick-0 observation, `chooseAct` on
full tick-1 visible history). -/
structure HistoryPolicy where
  chooseProbe : Bool × Bool → ProbeAct
  chooseAct : (Bool × Bool) × Option Bool × Bool → Bool

/-- Episode win predicate: total draw fits inside `startReserve cfg x - cfg.floor` and the
chosen terminal action matches `targetResponse x`. -/
def EpisodeWin (cfg : DiscoveryConfig) (pol : HistoryPolicy) (x : EpisodeStart) : Prop :=
  let st := runTick0 pol.chooseProbe x
  cfg.floor + totalEpisodeDraw cfg x st.probe ≤ startReserve cfg x ∧
    pol.chooseAct (visibleHistory st) = targetResponse x

/-- Uniform success across every admissible start `(anomaly, mechanism, context, fresh)`. -/
def UniformHistoryWin (cfg : DiscoveryConfig) (pol : HistoryPolicy) : Prop :=
  ∀ x : EpisodeStart, EpisodeWin cfg pol x

/-- Nominal tightness + split adequacy condition on `DiscoveryConfig`. -/
structure HeadroomAdequate (cfg : DiscoveryConfig) : Prop where
  nominalFits : cfg.floor + cfg.stepDraw ≤ cfg.nominalReserve
  nominalTight : cfg.nominalReserve < cfg.floor + cfg.probeDraw + cfg.stepDraw
  splitFits : cfg.floor + cfg.probeDraw + cfg.switchDraw + cfg.stepDraw ≤ cfg.splitReserve

/-- Standard constructive parameter config witnessing `HeadroomAdequate`. -/
def standardDiscoveryConfig : DiscoveryConfig where
  nominalReserve := 3
  splitReserve := 7
  floor := 1
  probeDraw := 1
  switchDraw := 2
  stepDraw := 2

theorem standardDiscoveryConfig_adequate : HeadroomAdequate standardDiscoveryConfig :=
  ⟨Nat.le_refl 3, Nat.lt_succ_self 3, Nat.le_refl 6 |> fun h => Nat.le_trans h (Nat.le_succ 6)⟩

/-- **Wall 1 (Always-Probing Fails Nominal Headroom):**
Under tight nominal reserve (`nominalTight`), any policy that probes on a nominal start
exceeds the reserve floor. -/
theorem always_probe_fails_nominal (cfg : DiscoveryConfig) (hAd : HeadroomAdequate cfg)
    (pol : HistoryPolicy)
    (hProbesNominal : ∀ c, pol.chooseProbe (false, c) ≠ .none) :
    ¬ UniformHistoryWin cfg pol := by
  intro hWin
  let x : EpisodeStart := ⟨false, false, false, false⟩
  have hx := (hWin x).1
  have hne : pol.chooseProbe (false, false) ≠ .none := hProbesNominal false
  dsimp [runTick0, tick0Obs, totalEpisodeDraw, terminalDraw, startReserve] at hx
  have hOver : cfg.floor + (probeReserveDraw cfg (pol.chooseProbe (false, false)) + cfg.stepDraw) ≤
      cfg.nominalReserve := hx
  cases hp : pol.chooseProbe (false, false) with
  | none => exact absurd hp hne
  | copyContext =>
      rw [hp] at hOver
      dsimp [probeReserveDraw] at hOver
      have hAssoc : cfg.floor + cfg.probeDraw + cfg.stepDraw =
          cfg.floor + (cfg.probeDraw + cfg.stepDraw) := Nat.add_assoc _ _ _
      exact Nat.not_lt_of_le (hAssoc ▸ hOver) hAd.nominalTight
  | coupledBypass =>
      rw [hp] at hOver
      dsimp [probeReserveDraw] at hOver
      have hAssoc : cfg.floor + cfg.probeDraw + cfg.stepDraw =
          cfg.floor + (cfg.probeDraw + cfg.stepDraw) := Nat.add_assoc _ _ _
      exact Nat.not_lt_of_le (hAssoc ▸ hOver) hAd.nominalTight

/-- **Wall 2 (Passive Summary Fails Anomalous Split):**
Any policy choosing `ProbeAct.none` on an anomalous start `(true, c)` faces two starts with
identical visible histories and opposite `targetResponse`s. -/
theorem passive_fails_split (cfg : DiscoveryConfig) (pol : HistoryPolicy) (c : Bool)
    (hPassive : pol.chooseProbe (true, c) = .none) :
    ¬ UniformHistoryWin cfg pol := by
  intro hWin
  let x0 : EpisodeStart := ⟨true, false, c, false⟩
  let x1 : EpisodeStart := ⟨true, true, c, false⟩
  have h0 := (hWin x0).2
  have h1 := (hWin x1).2
  have hvis : visibleHistory (runTick0 pol.chooseProbe x0) =
      visibleHistory (runTick0 pol.chooseProbe x1) := by
    dsimp [visibleHistory, runTick0, tick0Obs, x0, x1]
    rw [hPassive]
    rfl
  rw [hvis] at h0
  have hEq : targetResponse x0 = targetResponse x1 := h0.symm.trans h1
  exact Bool.noConfusion hEq

/-- **Wall 3 (Redundant Context Copy Fails Anomalous Split Despite Drawing `probeDraw`):**
Choosing `ProbeAct.copyContext` on `(true, c)` yields identical visible history `(true, c, some c, fresh)`
for `mechanism = false` and `mechanism = true`, forcing an impossible conflict. -/
theorem redundant_probe_fails_split (cfg : DiscoveryConfig) (pol : HistoryPolicy) (c : Bool)
    (hCopy : pol.chooseProbe (true, c) = .copyContext) :
    ¬ UniformHistoryWin cfg pol := by
  intro hWin
  let x0 : EpisodeStart := ⟨true, false, c, false⟩
  let x1 : EpisodeStart := ⟨true, true, c, false⟩
  have h0 := (hWin x0).2
  have h1 := (hWin x1).2
  have hvis : visibleHistory (runTick0 pol.chooseProbe x0) =
      visibleHistory (runTick0 pol.chooseProbe x1) := by
    dsimp [visibleHistory, runTick0, tick0Obs, x0, x1]
    rw [hCopy]
    rfl
  rw [hvis] at h0
  have hEq : targetResponse x0 = targetResponse x1 := h0.symm.trans h1
  exact Bool.noConfusion hEq

/-- Constructive endogenous discovery policy: reads tick-0 `(anomaly, context)`, probes
`coupledBypass` iff `anomaly = true` (avoiding wasteful nominal draw), reconstructs `mechanism`
as `Bool.xor context sample`, and outputs `Bool.xor fresh mechanism`. -/
def endogenousDiscoveryPolicy : HistoryPolicy where
  chooseProbe o := if o.1 then .coupledBypass else .none
  chooseAct h :=
    if h.1.1 then
      match h.2.1 with
      | Option.none => h.2.2
      | some sample => Bool.xor h.2.2 (Bool.xor h.1.2 sample)
    else
      h.2.2

/-- **Constructive Endogenous Discovery & Handoff Theorem:**
Under `HeadroomAdequate cfg`, `endogenousDiscoveryPolicy` succeeds uniformly on every episode
start `(anomaly, mechanism, context, fresh)`. -/
theorem endogenous_discovery_wins (cfg : DiscoveryConfig) (hAd : HeadroomAdequate cfg) :
    UniformHistoryWin cfg endogenousDiscoveryPolicy := by
  intro x
  cases x with
  | mk anom mech ctx fr =>
    cases anom with
    | false =>
        constructor
        · dsimp [runTick0, tick0Obs, endogenousDiscoveryPolicy, totalEpisodeDraw,
            probeReserveDraw, terminalDraw, startReserve]
          rw [Nat.zero_add]
          exact hAd.nominalFits
        · rfl
    | true =>
        constructor
        · dsimp [runTick0, tick0Obs, endogenousDiscoveryPolicy, totalEpisodeDraw,
            probeReserveDraw, terminalDraw, startReserve]
          have hAssoc : cfg.floor + (cfg.probeDraw + (cfg.switchDraw + cfg.stepDraw)) =
              cfg.floor + cfg.probeDraw + cfg.switchDraw + cfg.stepDraw := by
            rw [← Nat.add_assoc, ← Nat.add_assoc]
          exact hAssoc ▸ hAd.splitFits
        · cases mech <;> cases ctx <;> cases fr <;> rfl

/-- **Exact Headroom Cliff (`discovery_headroom_cliff`):**
Whenever `splitReserve < floor + probeDraw + switchDraw + stepDraw`, NO history policy—even
with `coupledBypass` available—can succeed uniformly across all anomalous starts. -/
theorem discovery_headroom_cliff (cfg : DiscoveryConfig)
    (hShort : cfg.splitReserve < cfg.floor + cfg.probeDraw + cfg.switchDraw + cfg.stepDraw)
    (pol : HistoryPolicy) :
    ¬ UniformHistoryWin cfg pol := by
  intro hWin
  cases hp : pol.chooseProbe (true, false) with
  | none => exact passive_fails_split cfg pol false hp hWin
  | copyContext => exact redundant_probe_fails_split cfg pol false hp hWin
  | coupledBypass =>
      let x : EpisodeStart := ⟨true, false, false, false⟩
      have hx := (hWin x).1
      dsimp [runTick0, tick0Obs, totalEpisodeDraw, terminalDraw, startReserve, x] at hx
      rw [hp] at hx
      dsimp [probeReserveDraw] at hx
      have hAssoc : cfg.floor + cfg.probeDraw + cfg.switchDraw + cfg.stepDraw =
          cfg.floor + (cfg.probeDraw + (cfg.switchDraw + cfg.stepDraw)) := by
        rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.not_lt_of_le (hAssoc ▸ hx) hShort

/-- **Exact Headroom Biconditional (`exists_uniform_win_iff_split_fits`):**
Given nominal fit and tightness (`nominalFits`, `nominalTight`), a uniform winning
history policy exists across all starts iff split reserve meets
`floor + probeDraw + switchDraw + stepDraw`. -/
theorem exists_uniform_win_iff_split_fits (cfg : DiscoveryConfig)
    (hNomFits : cfg.floor + cfg.stepDraw ≤ cfg.nominalReserve)
    (hNomTight : cfg.nominalReserve < cfg.floor + cfg.probeDraw + cfg.stepDraw) :
    (∃ pol : HistoryPolicy, UniformHistoryWin cfg pol) ↔
      cfg.floor + cfg.probeDraw + cfg.switchDraw + cfg.stepDraw ≤ cfg.splitReserve := by
  constructor
  · intro ⟨pol, hWin⟩
    exact match Nat.decLe (cfg.floor + cfg.probeDraw + cfg.switchDraw + cfg.stepDraw) cfg.splitReserve with
      | isTrue hLe => hLe
      | isFalse hNotLe =>
          absurd hWin (discovery_headroom_cliff cfg (Nat.gt_of_not_le hNotLe) pol)
  · intro hSplit
    exact ⟨endogenousDiscoveryPolicy,
      endogenous_discovery_wins cfg ⟨hNomFits, hNomTight, hSplit⟩⟩

/-- **Handoff Erasure Wall (`handoff_erasure_refutes`):**
After `endogenousDiscoveryPolicy` runs tick 0 and acquires the calibrated sample `some (xor c m)`,
erasing the sample (`eraseProbeSample`) refutes every successor policy `UniformPolicy` on those
very same calibrated runs. -/
theorem handoff_erasure_refutes (cfg : DiscoveryConfig) :
    ¬ UniformPolicy
      (fun x : EpisodeStart =>
        eraseProbeSample (visibleHistory (runTick0 endogenousDiscoveryPolicy.chooseProbe x)))
      (fun x a =>
        let st := runTick0 endogenousDiscoveryPolicy.chooseProbe x
        cfg.floor + totalEpisodeDraw cfg x st.probe ≤ startReserve cfg x ∧ a = targetResponse x) := by
  intro hUnif
  let x0 : EpisodeStart := ⟨true, false, false, false⟩
  let x1 : EpisodeStart := ⟨true, true, false, false⟩
  obtain ⟨a, ha⟩ := fiber_of_uniform
    (fun x : EpisodeStart =>
      eraseProbeSample (visibleHistory (runTick0 endogenousDiscoveryPolicy.chooseProbe x)))
    (fun x a =>
      let st := runTick0 endogenousDiscoveryPolicy.chooseProbe x
      cfg.floor + totalEpisodeDraw cfg x st.probe ≤ startReserve cfg x ∧ a = targetResponse x)
    hUnif (eraseProbeSample (visibleHistory (runTick0 endogenousDiscoveryPolicy.chooseProbe x0)))
  have hEq0 : a = targetResponse x0 := (ha x0 rfl).2
  have hSame :
      eraseProbeSample (visibleHistory (runTick0 endogenousDiscoveryPolicy.chooseProbe x1)) =
      eraseProbeSample (visibleHistory (runTick0 endogenousDiscoveryPolicy.chooseProbe x0)) := rfl
  have hEq1 : a = targetResponse x1 := (ha x1 hSame).2
  have hDiff : targetResponse x0 = targetResponse x1 := hEq0.symm.trans hEq1
  exact Bool.noConfusion hDiff

/-- **Combined 5-Part Endogenous Discovery & Handoff Separation (`endogenous_discovery_handoff_separation`):**
Summarizes the nominal tightness wall, passive failure, redundant-copy failure, active endogenous
recovery under `HeadroomAdequate`, and handoff erasure refutation on the same plant. -/
theorem endogenous_discovery_handoff_separation (cfg : DiscoveryConfig)
    (hAd : HeadroomAdequate cfg) :
    (∀ pol : HistoryPolicy, (∀ c, pol.chooseProbe (false, c) ≠ .none) →
      ¬ UniformHistoryWin cfg pol) ∧
    (∀ pol : HistoryPolicy, ∀ c, pol.chooseProbe (true, c) = .none →
      ¬ UniformHistoryWin cfg pol) ∧
    (∀ pol : HistoryPolicy, ∀ c, pol.chooseProbe (true, c) = .copyContext →
      ¬ UniformHistoryWin cfg pol) ∧
    UniformHistoryWin cfg endogenousDiscoveryPolicy ∧
    ¬ UniformPolicy
      (fun x : EpisodeStart =>
        eraseProbeSample (visibleHistory (runTick0 endogenousDiscoveryPolicy.chooseProbe x)))
      (fun x a =>
        let st := runTick0 endogenousDiscoveryPolicy.chooseProbe x
        cfg.floor + totalEpisodeDraw cfg x st.probe ≤ startReserve cfg x ∧ a = targetResponse x) :=
  ⟨fun pol h => always_probe_fails_nominal cfg hAd pol h,
   fun pol c h => passive_fails_split cfg pol c h,
   fun pol c h => redundant_probe_fails_split cfg pol c h,
   endogenous_discovery_wins cfg hAd,
   handoff_erasure_refutes cfg⟩

end Becoming.PassThroughDiscovery
