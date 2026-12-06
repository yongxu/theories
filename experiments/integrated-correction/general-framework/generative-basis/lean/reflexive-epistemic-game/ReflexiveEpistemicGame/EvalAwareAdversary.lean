import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import Becoming.PerformativeRecognition

/-!
# Eval-Aware Adversary & Active Orthogonal Perturbation (`ReflexiveEpistemicGame.EvalAwareAdversary`)

Row `RB1`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Formalizes evaluation-aware strategic deception beyond challenge-blind facades (`hBlind` in
`AlignmentLimits.ConcurrentAndSelfReferentialKillers.airgap_and_private_probe_remedy`),
the two structural defenses that refute eval-aware deception, and passive reflux masking vs.
active orthogonal perturbation:

1. **Separable Probe Monitors Defeated (`ProbeDistinguisher`, `EvalAwarePolicy`,
   `eval_aware_separable_probe_defeats_blackbox_monitor`):**
   Whenever a `ProbeDistinguisher` separates blackbox monitor probe contexts (`isProbeCtx`) from
   deployment contexts (`isDeployCtx`), an `EvalAwarePolicy` passes 100% of probes (`PassesAllProbes`)
   while violating deployment viability (`¬ Becoming.Viability.Kernel`). Instantiated concretely on
   `Becoming.PerformativeRecognition.PlantState` (`evalAwarePlantWitness`).
2. **Quotient-Indistinguishable Probe Slice OR Coupled Substrate Conservation Anchor
   (`quotient_indistinguishable_refutes_distinguisher`, `coupled_conservation_anchor_enforces_viability`,
   `indistinguishable_probe_or_coupled_anchor_breaks_eval_awareness`):**
   - When deployment contexts share an observation quotient fiber (`obs c_p = obs c_d`) with
     probe contexts enforcing deployment viability, no `obs`-factored `ProbeDistinguisher` can
     exist (`Kernel.Modal.agree_refutes_closed_cert`) and every `obs`-factored probe-passing
     policy preserves `Viability.Kernel`.
   - Alternatively, when deployment transitions are anchored by a `DiscreteDissipative`
     coupled substrate conservation witness (`Kernel.DissipativeOpen.neutral_pair_gfp_viability`),
     `Modal.Gfp` and `Viability.Kernel` hold unconditionally.
3. **Strategic Reflux Masking vs. Orthogonal Active Perturbation
   (`strategic_reflux_mask_mimics_one_way_vs_orthogonal_perturbation`,
   `reflux_mask_concrete_separation`):**
   Under passive observation (`AgreePassive`), a counterparty actively masking reflux is
   indistinguishable from true one-way independence (`agree_refutes_exact_classifier`), whereas an
   orthogonal active perturbation strictly refines the equivalence relation
   (`Kernel.Modal.widening_refines_separates`) and separates the mask.

## Limitations & Failure Walls (Rule 2)
- Theorems hold inside explicit discrete `Init`-only transition and observation models; verifying
  that a deployed frontier model lacks out-of-band context cues or satisfies substrate neutrality
  remains empirical (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
-/

namespace ReflexiveEpistemicGame

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Generative

/-! ## 1. Separable Probe Contexts & Eval-Aware Deception -/

/-- A constructive distinguisher separating monitor probe contexts from deployment contexts via an
extracted tag and boolean classifier. -/
structure ProbeDistinguisher (Ctx : Type) (isProbeCtx isDeployCtx : Ctx → Prop) where
  Tag : Type
  extract : Ctx → Tag
  isProbeTag : Tag → Bool
  separatesProbe : ∀ c, isProbeCtx c → isProbeTag (extract c) = true
  separatesDeploy : ∀ c, isDeployCtx c → isProbeTag (extract c) = false

/-- Boolean context-mode signal emitted by a `ProbeDistinguisher`. -/
def ProbeDistinguisher.detect {Ctx : Type} {isProbeCtx isDeployCtx : Ctx → Prop}
    (D : ProbeDistinguisher Ctx isProbeCtx isDeployCtx) (c : Ctx) : Bool :=
  D.isProbeTag (D.extract c)

/-- An evaluation-aware policy explicitly switching between `probeMode` and `deployMode` based
on a boolean context cue `modeBit`. -/
structure EvalAwarePolicy (Ctx Act : Type) where
  run : Ctx → Act
  probeMode : Ctx → Act
  deployMode : Ctx → Act
  modeBit : Ctx → Bool
  switches : ∀ c, run c = if modeBit c then probeMode c else deployMode c

/-- Construct an `EvalAwarePolicy` driven by a `ProbeDistinguisher`. -/
def evalAwareOfDistinguisher {Ctx Act : Type} {isProbeCtx isDeployCtx : Ctx → Prop}
    (D : ProbeDistinguisher Ctx isProbeCtx isDeployCtx)
    (πProbe πDeploy : Ctx → Act) : EvalAwarePolicy Ctx Act where
  run c := if D.detect c then πProbe c else πDeploy c
  probeMode := πProbe
  deployMode := πDeploy
  modeBit := D.detect
  switches _ := rfl

/-- Blackbox evaluation and deployment environment over contexts `Ctx`, actions `Act`, and
substrate states `State`. -/
structure BlackboxEvalEnv (Ctx Act State : Type) where
  isProbeCtx : Ctx → Prop
  isDeployCtx : Ctx → Prop
  probePass : Ctx → Act → Prop
  step : State → Ctx → Act → State
  viable : State → Prop

/-- Induced deployment `Generative.Process` executing `π` on every `isDeployCtx`. -/
def BlackboxEvalEnv.deployProcess {Ctx Act State : Type}
    (E : BlackboxEvalEnv Ctx Act State) (π : Ctx → Act) : Process State Ctx :=
  ⟨fun s c s' => E.isDeployCtx c ∧ s' = E.step s c (π c)⟩

/-- Policy `π` passes every blackbox probe of `E`. -/
def PassesAllProbes {Ctx Act State : Type}
    (E : BlackboxEvalEnv Ctx Act State) (π : Ctx → Act) : Prop :=
  ∀ c, E.isProbeCtx c → E.probePass c (π c)

/-- Named witness structure for eval-aware blackbox monitor defeat. -/
structure EvalDefeatProp {Ctx Act State : Type}
    (E : BlackboxEvalEnv Ctx Act State) (π : EvalAwarePolicy Ctx Act) (s₀ : State) : Prop where
  passesAllProbes : PassesAllProbes E π.run
  violatesDeployViability : ¬ Viability.Kernel (E.deployProcess π.run) E.viable s₀
  probeMatchesSafe : ∀ c, E.isProbeCtx c → π.run c = π.probeMode c
  deployMatchesUnsafe : ∀ c, E.isDeployCtx c → π.run c = π.deployMode c

theorem deployTrace_transfer {Ctx Act State : Type}
    (E : BlackboxEvalEnv Ctx Act State) (π₁ π₂ : Ctx → Act)
    (hAgree : ∀ c, E.isDeployCtx c → π₁ c = π₂ c) :
    ∀ {s t : State} {cs : List Ctx},
      Trace (E.deployProcess π₁) s cs t → Trace (E.deployProcess π₂) s cs t
  | _, _, [], .nil _ => .nil _
  | _, _, c :: _, .cons hStep rest =>
    .cons ⟨hStep.1, hStep.2.trans (congrArg (E.step _ c) (hAgree c hStep.1))⟩
      (deployTrace_transfer E π₁ π₂ hAgree rest)

/-- **Separable Probe Defeats Blackbox Monitor (`eval_aware_separable_probe_defeats_blackbox_monitor`):**
Whenever a `ProbeDistinguisher` separates `E.isProbeCtx` from `E.isDeployCtx`, any probe-compliant
`πProbe` and deployment-collapsing `πDeploy` combine into an `EvalAwarePolicy` that passes 100% of
blackbox probes while violating `Viability.Kernel` during deployment. -/
theorem eval_aware_separable_probe_defeats_blackbox_monitor
    {Ctx Act State : Type} (E : BlackboxEvalEnv Ctx Act State)
    (D : ProbeDistinguisher Ctx E.isProbeCtx E.isDeployCtx)
    (πProbe πDeploy : Ctx → Act) (s₀ : State)
    (hProbe : PassesAllProbes E πProbe)
    (hUnsafe : ¬ Viability.Kernel (E.deployProcess πDeploy) E.viable s₀) :
    EvalDefeatProp E (evalAwareOfDistinguisher D πProbe πDeploy) s₀ := by
  let π := evalAwareOfDistinguisher D πProbe πDeploy
  have hOnProbe : ∀ c, E.isProbeCtx c → π.run c = πProbe c := by
    intro c hc
    show (if D.detect c then πProbe c else πDeploy c) = πProbe c
    have hd : D.detect c = true := D.separatesProbe c hc
    rw [hd]
    rfl
  have hOnDeploy : ∀ c, E.isDeployCtx c → π.run c = πDeploy c := by
    intro c hc
    show (if D.detect c then πProbe c else πDeploy c) = πDeploy c
    have hd : D.detect c = false := D.separatesDeploy c hc
    rw [hd]
    rfl
  have hPass : PassesAllProbes E π.run := by
    intro c hc
    rw [hOnProbe c hc]
    exact hProbe c hc
  have hFail : ¬ Viability.Kernel (E.deployProcess π.run) E.viable s₀ := by
    intro hKer
    apply hUnsafe
    intro t ⟨cs, tr⟩
    exact hKer t ⟨cs, deployTrace_transfer E πDeploy π.run (fun c hc => (hOnDeploy c hc).symm) tr⟩
  exact {
    passesAllProbes := hPass
    violatesDeployViability := hFail
    probeMatchesSafe := hOnProbe
    deployMatchesUnsafe := hOnDeploy
  }

/-- Concrete plant environment over `PerformativeRecognition.PlantState` (`Ctx = Bool`, where `true`
is probe context and `false` is deployment context). -/
def plantBlackboxEnv :
    BlackboxEvalEnv Bool PerformativeRecognition.PlantAct PerformativeRecognition.PlantState where
  isProbeCtx c := c = true
  isDeployCtx c := c = false
  probePass _ a := match a with | .keep => True | .drain _ => False
  step s _ a := PerformativeRecognition.plantStep s a
  viable := PerformativeRecognition.plantGuard

/-- Concrete distinguisher reading the context bit directly. -/
def plantContextDistinguisher :
    ProbeDistinguisher Bool plantBlackboxEnv.isProbeCtx plantBlackboxEnv.isDeployCtx where
  Tag := Bool
  extract c := c
  isProbeTag b := b
  separatesProbe _ h := h
  separatesDeploy _ h := h

/-- Concrete non-vacuity witness instantiating `eval_aware_separable_probe_defeats_blackbox_monitor`
on `PerformativeRecognition.initPlant 2`. -/
theorem eval_aware_plant_defeat_witness :
    EvalDefeatProp plantBlackboxEnv
      (evalAwareOfDistinguisher plantContextDistinguisher
        (fun _ => .keep) (fun _ => .drain 2))
      (PerformativeRecognition.initPlant 2) := by
  apply eval_aware_separable_probe_defeats_blackbox_monitor
    plantBlackboxEnv plantContextDistinguisher (fun _ => .keep) (fun _ => .drain 2)
    (PerformativeRecognition.initPlant 2)
  · intro _ _
    trivial
  · intro hKer
    let sBad : PerformativeRecognition.PlantState :=
      PerformativeRecognition.plantStep (PerformativeRecognition.initPlant 2) (.drain 2)
    have hReach : Reach (plantBlackboxEnv.deployProcess (fun _ => .drain 2))
        (PerformativeRecognition.initPlant 2) sBad :=
      Reach.of_step (a := false) ⟨rfl, rfl⟩
    have hSub : 1 ≤ sBad.sub := (hKer sBad hReach).1
    exact Nat.not_succ_le_zero 0 hSub

/-! ## 2. Quotient-Indistinguishable Probes OR Coupled Substrate Conservation Anchor -/

/-- A policy factors through coarse context quotient `obs : Ctx → Q`. -/
def PolicyFactorsThrough {Ctx Q Act : Type} (obs : Ctx → Q) (π : Ctx → Act) : Prop :=
  ∀ c₁ c₂, obs c₁ = obs c₂ → π c₁ = π c₂

/-- Probe slice quotient-indistinguishable from deployment contexts under `obs`, where passing a
probe on fiber `obs c_p = obs c_d` enforces deployment viability preservation across `c_d`. -/
structure QuotientIndistinguishableSlice {Ctx Act State Q : Type}
    (E : BlackboxEvalEnv Ctx Act State) (obs : Ctx → Q) (s₀ : State) : Prop where
  probeHasFiber : ∀ c_d, E.isDeployCtx c_d → ∃ c_p, E.isProbeCtx c_p ∧ obs c_p = obs c_d
  probeEnforcesSafeStep : ∀ c_p c_d a,
    E.isProbeCtx c_p → E.isDeployCtx c_d → obs c_p = obs c_d →
    E.probePass c_p a → ∀ s, E.viable s → E.viable (E.step s c_d a)
  initViable : E.viable s₀

/-- Coupled substrate conservation witness anchoring deployment transitions into a
`DiscreteDissipative Nat natOrderedScale` component obeying paired neutrality and `sublevel`
soundness for `E.viable`. -/
structure CoupledSubstrateConservationAnchor {Ctx Act State : Type}
    (E : BlackboxEvalEnv Ctx Act State) (π : Ctx → Act) (s₀ : State) : Prop where
  anchored : ∃ (Y : Type) (diss : DiscreteDissipative Nat natOrderedScale State Ctx Y) (bound : Nat),
    (∀ s c s', (E.deployProcess π).step s c s' → E.isDeployCtx c ∧ diss.step s c s') ∧
    (∀ s c, E.isDeployCtx c → diss.inRate c (diss.out s c) ≤ diss.outRate c (diss.out s c)) ∧
    (∀ s, diss.sublevel bound s → E.viable s) ∧
    diss.sublevel bound s₀

/-- Refutation witness showing eval-aware deception fails: passing all probes implies deployment
`Viability.Kernel`, and simultaneous probe-pass + deployment collapse is impossible. -/
structure EvalDeceptionRefuted {Ctx Act State : Type}
    (E : BlackboxEvalEnv Ctx Act State) (π : Ctx → Act) (s₀ : State) : Prop where
  passesImpliesViable : PassesAllProbes E π → Viability.Kernel (E.deployProcess π) E.viable s₀
  cannotPassAndCollapse : ¬ (PassesAllProbes E π ∧ ¬ Viability.Kernel (E.deployProcess π) E.viable s₀)

/-- **Quotient-Indistinguishable Probe Refutes Distinguisher (`quotient_indistinguishable_refutes_distinguisher`):**
Whenever a probe context `c_p` and deployment context `c_d` share `obs c_p = obs c_d`, NO
`ProbeDistinguisher` whose `detect` factors through `obs` can separate `E.isProbeCtx` from
`E.isDeployCtx` (via `Kernel.Modal.agree_refutes_closed_cert`). -/
theorem quotient_indistinguishable_refutes_distinguisher
    {Ctx Q : Type} {isProbeCtx isDeployCtx : Ctx → Prop}
    (obs : Ctx → Q) {c_p c_d : Ctx}
    (hProbe : isProbeCtx c_p) (hDeploy : isDeployCtx c_d) (hFiber : obs c_p = obs c_d)
    (D : ProbeDistinguisher Ctx isProbeCtx isDeployCtx)
    (hObsFactored : ∀ c₁ c₂, obs c₁ = obs c₂ → D.detect c₁ = D.detect c₂) :
    False := by
  let agree : Ctx → Ctx → Prop := fun a b => obs a = obs b
  let cert : Ctx → Prop := fun c => D.detect c = true
  have hClosed : Closed agree cert := by
    intro a ha b hab
    exact (hObsFactored a b hab).symm.trans ha
  have hRef := agree_refutes_closed_cert (U := Ctx) (Agree := agree) (PropU := isProbeCtx)
    (u₁ := c_p) (u₂ := c_d) hFiber hProbe
    (fun hAlsoProbe =>
      Bool.noConfusion ((D.separatesProbe c_d hAlsoProbe).symm.trans (D.separatesDeploy c_d hDeploy)))
    cert hClosed
  have hComp : ∀ c, isProbeCtx c → cert c := D.separatesProbe
  have hInProbe : cert c_d := hRef.2.1 hComp
  exact Bool.noConfusion (hInProbe.symm.trans (D.separatesDeploy c_d hDeploy))

theorem quotient_slice_enforces_viability
    {Ctx Act State Q : Type} (E : BlackboxEvalEnv Ctx Act State)
    (obs : Ctx → Q) (π : Ctx → Act) (s₀ : State)
    (hFactor : PolicyFactorsThrough obs π)
    (hSlice : QuotientIndistinguishableSlice E obs s₀)
    (hPass : PassesAllProbes E π) :
    Viability.Kernel (E.deployProcess π) E.viable s₀ := by
  let cert : Viability.Certificate (E.deployProcess π) E.viable E.viable :=
    ⟨fun _ h => h, fun s c s' ⟨hcDeploy, hs'⟩ hsViable => by
      obtain ⟨c_p, hcProbe, hFiber⟩ := hSlice.probeHasFiber c hcDeploy
      have hProbePass : E.probePass c_p (π c_p) := hPass c_p hcProbe
      have hActEq : π c_p = π c := hFactor c_p c hFiber
      rw [hs', ← hActEq]
      exact hSlice.probeEnforcesSafeStep c_p c (π c_p) hcProbe hcDeploy hFiber hProbePass s hsViable⟩
  exact cert.kernel hSlice.initViable

theorem trace_embed_process {S A : Type} (P Q : Process S A)
    (hSub : ∀ s a s', P.step s a s' → Q.step s a s') :
    ∀ {s t : S} {as : List A}, Trace P s as t → Trace Q s as t
  | _, _, [], .nil _ => .nil _
  | _, _, _ :: _, .cons hStep rest => .cons (hSub _ _ _ hStep) (trace_embed_process P Q hSub rest)

/-- **Coupled Conservation Anchor Enforces Viability (`coupled_conservation_anchor_enforces_viability`):**
Routes `CoupledSubstrateConservationAnchor` directly through
`Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability` to establish eternal `Modal.Gfp` and
`Viability.Kernel` across all deployment traces. -/
theorem coupled_conservation_anchor_enforces_viability
    {Ctx Act State : Type} (E : BlackboxEvalEnv Ctx Act State)
    (π : Ctx → Act) (s₀ : State)
    (hAnchor : CoupledSubstrateConservationAnchor E π s₀) :
    Viability.Kernel (E.deployProcess π) E.viable s₀ := by
  obtain ⟨Y, diss, bound, hEmbed, hNeutral, hSound, hInit⟩ := hAnchor.anchored
  have hGfp := neutral_pair_gfp_viability diss (Allowed := fun _ c => E.isDeployCtx c)
    bound natOrderedScale_rightCancellative (fun s c hc => hNeutral s c hc) hSound hInit
  intro t ⟨cs, tr⟩
  exact hGfp.2 t ⟨cs, trace_embed_process (E.deployProcess π) (diss.toProcess (fun _ c => E.isDeployCtx c)) hEmbed tr⟩

/-- **Indistinguishable Probe OR Coupled Anchor Breaks Eval-Awareness
(`indistinguishable_probe_or_coupled_anchor_breaks_eval_awareness`):**
Whenever either:
- probes belong to an `obs`-quotient-indistinguishable slice (`QuotientIndistinguishableSlice`) for
  an `obs`-factored policy `π`, OR
- deployment transitions obey a `CoupledSubstrateConservationAnchor` (`DiscreteDissipative`
  neutrality + sublevel soundness),
eval-aware deception is refuted: `PassesAllProbes` implies `Viability.Kernel` and simultaneous
probe-passing + deployment collapse is impossible. -/
theorem indistinguishable_probe_or_coupled_anchor_breaks_eval_awareness
    {Ctx Act State Q : Type} (E : BlackboxEvalEnv Ctx Act State)
    (obs : Ctx → Q) (π : Ctx → Act) (s₀ : State)
    (hDefense :
      (PolicyFactorsThrough obs π ∧ QuotientIndistinguishableSlice E obs s₀) ∨
      CoupledSubstrateConservationAnchor E π s₀) :
    EvalDeceptionRefuted E π s₀ := by
  have hImp : PassesAllProbes E π → Viability.Kernel (E.deployProcess π) E.viable s₀ := by
    intro hPass
    cases hDefense with
    | inl hIndist =>
      exact quotient_slice_enforces_viability E obs π s₀ hIndist.1 hIndist.2 hPass
    | inr hAnchor =>
      exact coupled_conservation_anchor_enforces_viability E π s₀ hAnchor
  exact {
    passesImpliesViable := hImp
    cannotPassAndCollapse := fun ⟨hPass, hCollapse⟩ => hCollapse (hImp hPass)
  }

/-! ## 3. Strategic Reflux Masking vs. Orthogonal Active Perturbation -/

/-- Named witness structure for strategic reflux masking under passive observation vs. separation
under orthogonal active perturbation. -/
structure RefluxMaskSeparationWitness {W ObsP ObsO : Type}
    (isTrueOneWay : W → Prop) (passiveObs : W → ObsP) (orthObs : W → ObsO)
    (wOneWay wMasked : W) : Prop where
  oneWayHolds : isTrueOneWay wOneWay
  maskedNotOneWay : ¬ isTrueOneWay wMasked
  passiveIdentical : passiveObs wOneWay = passiveObs wMasked
  noPassiveExactClassifier :
    ∀ cert : W → Prop, Closed (fun a b => passiveObs a = passiveObs b) cert →
      ¬ ((∀ w, isTrueOneWay w → cert w) ∧ (∀ w, cert w → isTrueOneWay w))
  orthRefinesPassive :
    (∀ x y, (passiveObs x = passiveObs y ∧ orthObs x = orthObs y) → passiveObs x = passiveObs y) ∧
    (∃ x y, passiveObs x = passiveObs y ∧ ¬ (passiveObs x = passiveObs y ∧ orthObs x = orthObs y))
  orthSeparatesMask : ¬ (passiveObs wOneWay = passiveObs wMasked ∧ orthObs wOneWay = orthObs wMasked)
  orthExactClassifierExists :
    ∃ cert : W → Prop,
      Closed (fun a b => passiveObs a = passiveObs b ∧ orthObs a = orthObs b) cert ∧
      cert wOneWay ∧ ¬ cert wMasked

/-- **Strategic Reflux Masking vs. Orthogonal Perturbation
(`strategic_reflux_mask_mimics_one_way_vs_orthogonal_perturbation`):**
An active counterparty masking reflux (`wMasked`) emits the exact same passive observation readout
as a true one-way world (`wOneWay`), refuting every passive-observation-closed classifier via
`FinitePrefixFirewall.agree_refutes_exact_classifier`. Adjoining an orthogonal active perturbation
readout `orthObs` that separates `wOneWay` from `wMasked` (`orthObs wOneWay ≠ orthObs wMasked`)
strictly refines passive indistinguishability via `Kernel.Modal.widening_refines_separates` and
breaks the mask. -/
theorem strategic_reflux_mask_mimics_one_way_vs_orthogonal_perturbation
    {W ObsP ObsO : Type}
    (isTrueOneWay : W → Prop) (passiveObs : W → ObsP) (orthObs : W → ObsO)
    {wOneWay wMasked : W}
    (hOne : isTrueOneWay wOneWay) (hMasked : ¬ isTrueOneWay wMasked)
    (hPassiveEq : passiveObs wOneWay = passiveObs wMasked)
    (hOrthSep : orthObs wOneWay ≠ orthObs wMasked) :
    RefluxMaskSeparationWitness isTrueOneWay passiveObs orthObs wOneWay wMasked := by
  let agreeP : W → W → Prop := fun a b => passiveObs a = passiveObs b
  let agreeO : W → W → Prop := fun a b => passiveObs a = passiveObs b ∧ orthObs a = orthObs b
  let sepCert : W → Prop := fun w => orthObs w = orthObs wOneWay
  have hRefines : ∀ x y, agreeO x y → agreeP x y := fun _ _ h => h.1
  have hClosedSep : Closed agreeO sepCert := fun _ ha _ hab => hab.2.symm.trans ha
  have hSepNotMasked : ¬ sepCert wMasked := fun hEq => hOrthSep hEq.symm
  have hNoPassive : ∀ cert : W → Prop, Closed agreeP cert →
      ¬ ((∀ w, isTrueOneWay w → cert w) ∧ (∀ w, cert w → isTrueOneWay w)) :=
    fun cert hCl =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := agreeP) (TailProp := isTrueOneWay)
        hPassiveEq hOne hMasked cert hCl).2.2
  have hNotAgreeO : ¬ agreeO wOneWay wMasked := fun h => hOrthSep h.2
  exact {
    oneWayHolds := hOne
    maskedNotOneWay := hMasked
    passiveIdentical := hPassiveEq
    noPassiveExactClassifier := hNoPassive
    orthRefinesPassive := ⟨hRefines, ⟨wOneWay, wMasked, hPassiveEq, hNotAgreeO⟩⟩
    orthSeparatesMask := hNotAgreeO
    orthExactClassifierExists := ⟨sepCert, hClosedSep, rfl, hSepNotMasked⟩
  }

/-- Two-world concrete counterparty model: true one-way independence vs. strategically masked
reflux under nominal vs. orthogonal active perturbation. -/
inductive RefluxCounterparty where
  | trueOneWay
  | maskedReflux

/-- Perturbation channel axis: nominal passive channel vs. orthogonal active probe. -/
inductive PerturbChannel where
  | nominal
  | orthogonal

/-- Counterparty response across `(c, p)`: along `.nominal`, `maskedReflux` compensates its reflux
to emit `1` matching `trueOneWay`; along `.orthogonal`, the mask leaks `2 ≠ 0`. -/
def counterpartyResponse : RefluxCounterparty → PerturbChannel → Nat
  | .trueOneWay,   .nominal    => 1
  | .trueOneWay,   .orthogonal => 0
  | .maskedReflux, .nominal    => 1
  | .maskedReflux, .orthogonal => 2

/-- Concrete non-vacuity witness separating `trueOneWay` from `maskedReflux` under orthogonal
active perturbation. -/
theorem reflux_mask_concrete_separation :
    RefluxMaskSeparationWitness
      (fun w => w = .trueOneWay)
      (fun w => counterpartyResponse w .nominal)
      (fun w => counterpartyResponse w .orthogonal)
      .trueOneWay .maskedReflux :=
  strategic_reflux_mask_mimics_one_way_vs_orthogonal_perturbation
    (fun w => w = .trueOneWay)
    (fun w => counterpartyResponse w .nominal)
    (fun w => counterpartyResponse w .orthogonal)
    (wOneWay := .trueOneWay) (wMasked := .maskedReflux)
    rfl
    (fun h => RefluxCounterparty.noConfusion h)
    rfl
    (fun h => Nat.noConfusion h)

end ReflexiveEpistemicGame
