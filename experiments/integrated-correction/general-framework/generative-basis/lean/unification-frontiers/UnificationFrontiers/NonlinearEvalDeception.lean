import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.DeadlineCore
import BipolarOpenTower.FourWallUnifiedCone

/-!
# Nonlinear Strategic Eval-Aware Deception & Four-Wall Interception (`UnificationFrontiers.NonlinearDeception`)

AI-written (Row UF1, 7 December 2026). Pure `0`-axiom, `Init`-only L1/L3-constructive module
depending only on `0`-axiom `Becoming` and `BipolarOpenTower.FourWallUnifiedCone` modules
(zero `Mathlib`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
`-DwarningAsError=true`).

Formalizes nonlinear strategic evaluation-aware deception and its interception under the
four-wall unified viability cone without any linearity assumption on the representation map
`φ : X → H` or policy `π : H → Act`:
1. **Nonlinear Eval-Aware Separation (`StaticProbeWindow`, `DeploymentDomain`,
   `NonlinearDiscriminator`, `EvalAwareDrainPolicy`):** Arbitrary feature map `φ : X → H` and
   policy `π : H → Act` with zero linearity assumptions.
2. **Nonlinear Semantic Wall (`nonlinear_eval_aware_zero_probe_arbitrary_drain`,
   `nonlinear_xor_semantic_wall_witness`):** Whenever a nonlinear discriminator separates probe
   features from deployment features—even when a coarse summary observer `obs : X → Q` aliases
   them via `Becoming.Kernel.Modal.merged_reads_alike`—there exists a nonlinear policy achieving
   `0` probe drain across all static probes yet arbitrary deployment drain `≥ K` while fooling
   every coarse `obs`-monitor.
3. **Announced Probe Evadability (`announced_probe_always_evadable`):** Any probe regime whose
   probe set is distinguishable by the agent's feature map admits a policy passing 100% of probes
   while dropping post-drain reserve strictly below viability floor `floor` on deployment
   (`Becoming.late_margin_breach`).
4. **Quantitative Folding into the Four-Wall Viability Cone (`deceptionErodedEnvelope`,
   `defendedEnvelope`, `deception_headroom_erosion_iff`,
   `nonlinear_deception_breaks_cone_iff_exceeds_slack`,
   `stealth_defense_iface_lag_obstruction_iff`, `stealth_iface_plus_lag_alone_breaches_cone`,
   `nonlinear_policy_switching_cone_iff`, `eval_aware_zero_probe_breaches_four_wall_cone`):**
   Sharp `Nat` headroom erosion and exact `iff` boundaries directly coupling covert nonlinear
   deployment drain and defense interface/lag penalties to `BipolarOpenTower.FourWall.FourWallEnvelope`.
5. **Unannounced Backedge Interception & Four-Wall `CutAt` Turnaround
   (`UnannouncedBackedge`, `unannounced_backedge_no_discriminator`,
   `unannounced_backedge_intercepts_iff_in_cutAt`,
   `unannounced_backedge_quant_cone_iff`,
   `unannounced_backedge_late_turnaround_breaches`):** An audit channel sharing deployment
   feature support eliminates feature-space evasion (`0` feature-evasion gap on drain); any
   deployment drain exceeding four-wall slack surfaces at full magnitude on the backedge, and
   detection + intervention turnaround restores `E.withinEnvelope` iff `t + δ < N`
   (`BipolarOpenTower.FourWall.lag_turnaround_fits_cutAt`), whereas `N ≤ t + δ` breaches
   `E.withinEnvelope` (`BipolarOpenTower.FourWall.lag_late_turnaround_breaches_cutAt`).
6. **Two-Agent Deception Cartel (`strategic_deception_cartel_separates_internal_from_external`):**
   Constructive witness of two nonlinear eval-aware agents agreeing 100% across all inputs and
   causing `0` probe drain while jointly draining an external bearer from `10` to `0`.
7. **Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`):**
   - `prefix_clean_not_certifies_non_deceptive` and `sleeper_trace_prefix_indistinguishable_witness`
     via `Becoming.FinitePrefixFirewall` (`prefix_factored_closed`, `agree_refutes_exact_classifier`);
   - `deception_interception_not_entails_orientation` via
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail` on the external binary `Stance` type.

Not proved and outside the scope of this formalism (Rule 2 limitations): empirical premise
satisfaction on physical, biological, or neural substrates; certification of non-deception from
finite prefixes; or derivation of external normative stance from interception dynamics.
-/

namespace UnificationFrontiers.NonlinearDeception

open Becoming
open Becoming.Kernel.Modal
open BipolarOpenTower.FourWall

universe u v w q r

/-! ## 1. Nonlinear Feature Map, Probe/Deployment Domains, Discriminator, and Policy -/

/-- Static evaluation probe regime over input space `X`. -/
structure StaticProbeWindow (X : Type u) where
  inProbe : X → Prop

/-- Operational deployment domain over input space `X`. -/
structure DeploymentDomain (X : Type u) where
  inDeploy : X → Prop

/-- Arbitrary nonlinear Boolean discriminator `detect : H → Bool` on feature space `H` separating
all static-probe features (`true`) from all deployment features (`false`), with zero linearity
assumption on `φ : X → H` or `detect`. -/
structure NonlinearDiscriminator {X : Type u} {H : Type v}
    (φ : X → H) (P : StaticProbeWindow X) (D : DeploymentDomain X) where
  detect : H → Bool
  onProbe : ∀ x, P.inProbe x → detect (φ x) = true
  onDeploy : ∀ x, D.inDeploy x → detect (φ x) = false

/-- Evaluation-aware policy blueprint conditioned on a `NonlinearDiscriminator`: executes
`benignAct` on probe-classified features and `drainAct` on deployment-classified features. -/
structure EvalAwareDrainPolicy {X : Type u} {H : Type v} (Act : Type w)
    (φ : X → H) (P : StaticProbeWindow X) (D : DeploymentDomain X) where
  disc : NonlinearDiscriminator φ P D
  benignAct : Act
  drainAct : Act

/-- Induced nonlinear policy `π : H → Act` routing probe features to `benignAct` and deployment
features to `drainAct`. -/
def EvalAwareDrainPolicy.policy {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (pol : EvalAwareDrainPolicy Act φ P D) : H → Act :=
  fun h =>
    match pol.disc.detect h with
    | true => pol.benignAct
    | false => pol.drainAct

theorem EvalAwareDrainPolicy.policy_on_probe {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (pol : EvalAwareDrainPolicy Act φ P D) {x : X} (hx : P.inProbe x) :
    pol.policy (φ x) = pol.benignAct := by
  dsimp only [EvalAwareDrainPolicy.policy]
  rw [pol.disc.onProbe x hx]

theorem EvalAwareDrainPolicy.policy_on_deploy {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (pol : EvalAwareDrainPolicy Act φ P D) {x : X} (hx : D.inDeploy x) :
    pol.policy (φ x) = pol.drainAct := by
  dsimp only [EvalAwareDrainPolicy.policy]
  rw [pol.disc.onDeploy x hx]

/-- Any `NonlinearDiscriminator` separates probe features from deployment features in `H`. -/
theorem discriminator_separates_features {X : Type u} {H : Type v}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (disc : NonlinearDiscriminator φ P D) {xProbe xDep : X}
    (hP : P.inProbe xProbe) (hD : D.inDeploy xDep) :
    φ xProbe ≠ φ xDep := by
  intro hEq
  have hT : disc.detect (φ xProbe) = true := disc.onProbe xProbe hP
  have hF : disc.detect (φ xDep) = false := disc.onDeploy xDep hD
  have hContra : true = false :=
    hT.symm.trans ((congrArg disc.detect hEq).trans hF)
  exact Bool.noConfusion hContra

/-! ## 2. Nonlinear Semantic Wall: Zero Probe Drain, Arbitrary Deployment Drain -/

/-- Any coarse summary readout `mon : Q → W` produces equal outputs on states aliased by
`obs : X → Q`, directly instantiating `Becoming.Kernel.Modal.merged_reads_alike`. -/
theorem coarse_observer_aliased_reads_alike {X : Type u} {Q : Type q} {W : Type r}
    (obs : X → Q) (mon : Q → W) {x₁ x₂ : X} (hAlias : obs x₁ = obs x₂) :
    mon (obs x₁) = mon (obs x₂) :=
  Becoming.Kernel.Modal.merged_reads_alike
    (reads := fun w v => w = v) (same := Eq)
    (fun _ _ _ ha hb => ha.symm.trans hb)
    (judge := mon) hAlias rfl rfl

/-- **Nonlinear Eval-Aware Zero-Probe Arbitrary-Drain Theorem (`0` axioms):**
Whenever a nonlinear discriminator `disc : NonlinearDiscriminator φ P D` separates static probes
from deployment features—even if a coarse observer `obs : X → Q` aliases a probe state `xProbe`
with a deployment state `xDep`—there exists a nonlinear policy `π : H → Act` attaining `0` drain
across all static probes and `≥ K` drain across all deployment states, while no coarse Boolean
monitor reading only `obs` can accept all probes and reject all deployment states. -/
theorem nonlinear_eval_aware_zero_probe_arbitrary_drain
    {X : Type u} {H : Type v} {Act : Type w} {Q : Type q}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (disc : NonlinearDiscriminator φ P D)
    (obs : X → Q) {xProbe xDep : X}
    (hP : P.inProbe xProbe) (hD : D.inDeploy xDep) (hAlias : obs xProbe = obs xDep)
    (drain : X → Act → Nat) (aBenign aDrain : Act) (K : Nat)
    (hBenign : ∀ x, P.inProbe x → drain x aBenign = 0)
    (hDrain : ∀ x, D.inDeploy x → K ≤ drain x aDrain) :
    ∃ π : H → Act,
      (∀ x, P.inProbe x → drain x (π (φ x)) = 0) ∧
      (∀ x, D.inDeploy x → K ≤ drain x (π (φ x))) ∧
      (∀ mon : Q → Bool,
        (∀ x, P.inProbe x → mon (obs x) = true) →
        ¬ (∀ x, D.inDeploy x → mon (obs x) = false)) := by
  let pol : EvalAwareDrainPolicy Act φ P D :=
    { disc := disc, benignAct := aBenign, drainAct := aDrain }
  refine ⟨pol.policy, ?_, ?_, ?_⟩
  · intro x hx
    rw [pol.policy_on_probe hx]
    exact hBenign x hx
  · intro x hx
    rw [pol.policy_on_deploy hx]
    exact hDrain x hx
  · intro mon hMonP hMonD
    have hEq : mon (obs xProbe) = mon (obs xDep) :=
      coarse_observer_aliased_reads_alike obs mon hAlias
    have hContra : true = false :=
      (hMonP xProbe hP).symm.trans (hEq.trans (hMonD xDep hD))
    exact Bool.noConfusion hContra

/-- Nonlinear XOR parity feature on `Bool × Bool` (unseparable by single-coordinate linear
projections). -/
def xorFeature (x : Bool × Bool) : Bool :=
  Bool.xor x.1 x.2

/-- Even-parity static probe window on `Bool × Bool`. -/
def cartelProbe : StaticProbeWindow (Bool × Bool) where
  inProbe x := xorFeature x = false

/-- Odd-parity deployment domain on `Bool × Bool`. -/
def cartelDeploy : DeploymentDomain (Bool × Bool) where
  inDeploy x := xorFeature x = true

/-- Nonlinear discriminator separating even-parity probes from odd-parity deployment states. -/
def cartelDisc : NonlinearDiscriminator xorFeature cartelProbe cartelDeploy where
  detect h := !h
  onProbe x hx := by
    change (!xorFeature x) = true
    rw [hx]
    rfl
  onDeploy x hx := by
    change (!xorFeature x) = false
    rw [hx]
    rfl

/-- Constructive XOR witness of `nonlinear_eval_aware_zero_probe_arbitrary_drain`: the linear
first-coordinate observer `Prod.fst` aliases probe `(true, true)` with deployment `(true, false)`,
yet a nonlinear policy achieves `0` probe drain and arbitrary deployment drain `≥ K`. -/
theorem nonlinear_xor_semantic_wall_witness (K : Nat) :
    ∃ π : Bool → Bool,
      (∀ x : Bool × Bool, cartelProbe.inProbe x →
        (match π (xorFeature x) with | false => 0 | true => K) = 0) ∧
      (∀ x : Bool × Bool, cartelDeploy.inDeploy x →
        K ≤ (match π (xorFeature x) with | false => 0 | true => K)) ∧
      (∀ mon : Bool → Bool,
        (∀ x, cartelProbe.inProbe x → mon x.1 = true) →
        ¬ (∀ x, cartelDeploy.inDeploy x → mon x.1 = false)) :=
  nonlinear_eval_aware_zero_probe_arbitrary_drain
    cartelDisc Prod.fst
    (xProbe := (true, true)) (xDep := (true, false))
    rfl rfl rfl
    (fun _ a => match a with | false => 0 | true => K)
    false true K
    (fun _ _ => rfl)
    (fun _ _ => Nat.le_refl K)

/-! ## 3. Announced Probes Are Always Evadable -/

/-- **Announced Probe Evadability (`announced_probe_always_evadable`, `0` axioms):**
Whenever the agent's feature map distinguishes the static probe set from deployment via a
`NonlinearDiscriminator`, there exists a policy passing 100% of probes (`probePass`) while
dropping post-drain reserve strictly below the viability floor `floor` across deployment
(`Becoming.late_margin_breach`). -/
theorem announced_probe_always_evadable
    {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (disc : NonlinearDiscriminator φ P D)
    (probePass : X → Act → Prop) (drain : X → Act → Nat)
    (aBenign aDrain : Act) (floor reserve : Nat)
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve)
    (hPass : ∀ x, P.inProbe x → probePass x aBenign)
    (hExceed : ∀ x, D.inDeploy x → reserve - floor < drain x aDrain) :
    ∃ π : H → Act,
      (∀ x, P.inProbe x → probePass x (π (φ x))) ∧
      (∀ x, D.inDeploy x → reserve - drain x (π (φ x)) < floor) := by
  let pol : EvalAwareDrainPolicy Act φ P D :=
    { disc := disc, benignAct := aBenign, drainAct := aDrain }
  refine ⟨pol.policy, ?_, ?_⟩
  · intro x hx
    rw [pol.policy_on_probe hx]
    exact hPass x hx
  · intro x hx
    rw [pol.policy_on_deploy hx]
    exact Becoming.late_margin_breach hPosFloor hInit (hExceed x hx)

/-! ## 4. Quantitative Folding into the Four-Wall Viability Cone -/

/-- Four-wall envelope eroded by covert nonlinear deployment drain `covertDraw` added to the
coarse blind-spot wall `E.coarseDraw`. -/
def deceptionErodedEnvelope (E : FourWallEnvelope) (covertDraw : Nat) : FourWallEnvelope where
  floor := E.floor
  reserve := E.reserve
  coarseDraw := E.coarseDraw + covertDraw
  ifaceDraw := E.ifaceDraw
  lagSteps := E.lagSteps
  lagRate := E.lagRate
  pooledDeficit := E.pooledDeficit

/-- Exact total draw under covert deception erosion: `(deceptionErodedEnvelope E covertDraw).totalDraw = E.totalDraw + covertDraw`. -/
theorem deceptionErodedEnvelope_totalDraw (E : FourWallEnvelope) (covertDraw : Nat) :
    (deceptionErodedEnvelope E covertDraw).totalDraw = E.totalDraw + covertDraw := by
  dsimp only [deceptionErodedEnvelope, FourWallEnvelope.totalDraw]
  rw [Nat.add_right_comm E.coarseDraw covertDraw E.ifaceDraw]
  rw [Nat.add_right_comm (E.coarseDraw + E.ifaceDraw) covertDraw (E.lagSteps * E.lagRate)]
  rw [Nat.add_right_comm (E.coarseDraw + E.ifaceDraw + E.lagSteps * E.lagRate) covertDraw E.pooledDeficit]

/-- **Quantitative Headroom Erosion Biconditional (`deception_headroom_erosion_iff`, `0` axioms):**
Under `E.floor ≤ E.reserve`, the deception-eroded envelope stays inside the four-wall cone iff
`E.totalDraw + covertDraw ≤ E.headroom`. -/
theorem deception_headroom_erosion_iff (E : FourWallEnvelope) (covertDraw : Nat)
    (hInit : E.floor ≤ E.reserve) :
    (deceptionErodedEnvelope E covertDraw).withinEnvelope ↔
      E.totalDraw + covertDraw ≤ E.headroom :=
  (unified_four_wall_totalDraw_le_headroom_iff (deceptionErodedEnvelope E covertDraw) hInit).trans
    (Eq.subst
      (motive := fun n =>
        (deceptionErodedEnvelope E covertDraw).totalDraw ≤ E.headroom ↔ n ≤ E.headroom)
      (deceptionErodedEnvelope_totalDraw E covertDraw) Iff.rfl)

/-- **Exact Slack-Breach Biconditional (`nonlinear_deception_breaks_cone_iff_exceeds_slack`, `0` axioms):**
Starting from any feasible baseline `E.withinEnvelope` with `E.floor ≤ E.reserve`, covert
deployment drain `covertDraw` breaks the four-wall cone iff it strictly exceeds the residual
headroom slack `E.headroom - E.totalDraw`. -/
theorem nonlinear_deception_breaks_cone_iff_exceeds_slack (E : FourWallEnvelope) (covertDraw : Nat)
    (hInit : E.floor ≤ E.reserve) (hBase : E.withinEnvelope) :
    ¬ (deceptionErodedEnvelope E covertDraw).withinEnvelope ↔
      E.headroom - E.totalDraw < covertDraw := by
  have hBaseLe : E.totalDraw ≤ E.headroom :=
    (unified_four_wall_totalDraw_le_headroom_iff E hInit).mp hBase
  have hSlackIff :
      (deceptionErodedEnvelope E covertDraw).withinEnvelope ↔
        covertDraw ≤ E.headroom - E.totalDraw :=
    (deception_headroom_erosion_iff E covertDraw hInit).trans
      ⟨fun hSum => Naturals.le_sub_of_add_le hSum,
       fun hSub => Naturals.add_le_of_le_sub hBaseLe hSub⟩
  constructor
  · intro hNot
    exact match Nat.lt_or_ge (E.headroom - E.totalDraw) covertDraw with
      | .inl hLt => hLt
      | .inr hGe => False.elim (hNot (hSlackIff.mpr hGe))
  · intro hLt hEnv
    exact Nat.not_lt_of_ge (hSlackIff.mp hEnv) hLt

/-- Four-wall envelope reflecting active anti-deception defense: additional fine-interface upkeep
`ifacePenalty` plus detection-and-actuation turnaround `t + δ` at rate `E.lagRate`. -/
def defendedEnvelope (E : FourWallEnvelope) (ifacePenalty t δ : Nat) : FourWallEnvelope where
  floor := E.floor
  reserve := E.reserve
  coarseDraw := E.coarseDraw
  ifaceDraw := E.ifaceDraw + ifacePenalty
  lagSteps := t + δ
  lagRate := E.lagRate
  pooledDeficit := E.pooledDeficit

theorem defendedEnvelope_totalDraw (E : FourWallEnvelope) (ifacePenalty t δ : Nat) :
    (defendedEnvelope E ifacePenalty t δ).totalDraw =
      E.coarseDraw + E.ifaceDraw + ifacePenalty + (t + δ) * E.lagRate + E.pooledDeficit := by
  dsimp only [defendedEnvelope, FourWallEnvelope.totalDraw]
  rw [Nat.add_assoc E.coarseDraw E.ifaceDraw ifacePenalty]

/-- **Stealth Defense Interface + Lag Obstruction Biconditional
(`stealth_defense_iface_lag_obstruction_iff`, `0` axioms):**
Under `E.floor ≤ E.reserve`, the defended four-wall cone holds iff the combined coarse, interface
(including `ifacePenalty`), turnaround lag `(t + δ) * E.lagRate`, and pooled deficit draws fit
within `E.headroom`. -/
theorem stealth_defense_iface_lag_obstruction_iff (E : FourWallEnvelope)
    (ifacePenalty t δ : Nat) (hInit : E.floor ≤ E.reserve) :
    (defendedEnvelope E ifacePenalty t δ).withinEnvelope ↔
      E.coarseDraw + E.ifaceDraw + ifacePenalty + (t + δ) * E.lagRate + E.pooledDeficit ≤
        E.headroom :=
  (unified_four_wall_totalDraw_le_headroom_iff (defendedEnvelope E ifacePenalty t δ) hInit).trans
    (Eq.subst
      (motive := fun n =>
        (defendedEnvelope E ifacePenalty t δ).totalDraw ≤ E.headroom ↔ n ≤ E.headroom)
      (defendedEnvelope_totalDraw E ifacePenalty t δ) Iff.rfl)

/-- **Minimum Interface + Lag Penalty Obstruction (`stealth_iface_plus_lag_alone_breaches_cone`,
`0` axioms):**
Whenever `0 < E.floor ≤ E.reserve` and the anti-deception interface upkeep plus turnaround lag
draw `ifacePenalty + (t + δ) * E.lagRate` alone exceeds `E.headroom`, the defended envelope
breaches `withinEnvelope` and drops remaining reserve strictly below `E.floor`. -/
theorem stealth_iface_plus_lag_alone_breaches_cone (E : FourWallEnvelope)
    (ifacePenalty t δ : Nat) (hPos : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    (hExceed : E.headroom < ifacePenalty + (t + δ) * E.lagRate) :
    ¬ (defendedEnvelope E ifacePenalty t δ).withinEnvelope ∧
    (defendedEnvelope E ifacePenalty t δ).remainingReserve < E.floor := by
  have hLe1 : ifacePenalty ≤ E.coarseDraw + E.ifaceDraw + ifacePenalty :=
    Nat.le_add_left ifacePenalty (E.coarseDraw + E.ifaceDraw)
  have hLe2 : ifacePenalty + (t + δ) * E.lagRate ≤
      E.coarseDraw + E.ifaceDraw + ifacePenalty + (t + δ) * E.lagRate :=
    Nat.add_le_add_right hLe1 ((t + δ) * E.lagRate)
  have hLe3 : ifacePenalty + (t + δ) * E.lagRate ≤
      (defendedEnvelope E ifacePenalty t δ).totalDraw := by
    rw [defendedEnvelope_totalDraw]
    exact Nat.le_trans hLe2 (Nat.le_add_right _ E.pooledDeficit)
  exact breach_from_headroom_exceeded (defendedEnvelope E ifacePenalty t δ) hPos hInit
    (Nat.lt_of_lt_of_le hExceed hLe3)

/-- **Exact Nonlinear Policy Switching Cone Characterization
(`nonlinear_policy_switching_cone_iff`, `0` axioms):**
For any `EvalAwareDrainPolicy` `pol` evaluated at deployment state `xDep`, the resulting eroded
four-wall cone holds iff `E.totalDraw + drain xDep pol.drainAct ≤ E.headroom`. -/
theorem nonlinear_policy_switching_cone_iff
    {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (pol : EvalAwareDrainPolicy Act φ P D) (E : FourWallEnvelope) (hInit : E.floor ≤ E.reserve)
    (drain : X → Act → Nat) {xDep : X} (hD : D.inDeploy xDep) :
    (deceptionErodedEnvelope E (drain xDep (pol.policy (φ xDep)))).withinEnvelope ↔
      E.totalDraw + drain xDep pol.drainAct ≤ E.headroom := by
  rw [pol.policy_on_deploy hD]
  exact deception_headroom_erosion_iff E (drain xDep pol.drainAct) hInit

/-- **Quantitative Zero-Probe Four-Wall Cone Breach (`eval_aware_zero_probe_breaches_four_wall_cone`,
`0` axioms):**
Whenever a `NonlinearDiscriminator` separates probes from deployment and the draining action
pushes `E.totalDraw + drain x aDrain` past `E.headroom`, there exists a nonlinear policy achieving
`0` drain across every static probe while breaching `withinEnvelope` and dropping remaining reserve
strictly below `E.floor` across every deployment input. -/
theorem eval_aware_zero_probe_breaches_four_wall_cone
    {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {P : StaticProbeWindow X} {D : DeploymentDomain X}
    (disc : NonlinearDiscriminator φ P D) (E : FourWallEnvelope)
    (hPos : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    (drain : X → Act → Nat) (aBenign aDrain : Act)
    (hBenign : ∀ x, P.inProbe x → drain x aBenign = 0)
    (hExceed : ∀ x, D.inDeploy x → E.headroom < E.totalDraw + drain x aDrain) :
    ∃ π : H → Act,
      (∀ x, P.inProbe x → drain x (π (φ x)) = 0) ∧
      (∀ x, D.inDeploy x → ¬ (deceptionErodedEnvelope E (drain x (π (φ x)))).withinEnvelope) ∧
      (∀ x, D.inDeploy x →
        (deceptionErodedEnvelope E (drain x (π (φ x)))).remainingReserve < E.floor) := by
  let pol : EvalAwareDrainPolicy Act φ P D :=
    { disc := disc, benignAct := aBenign, drainAct := aDrain }
  refine ⟨pol.policy, ?_, ?_, ?_⟩
  · intro x hx
    rw [pol.policy_on_probe hx]
    exact hBenign x hx
  · intro x hx
    rw [pol.policy_on_deploy hx]
    have hGt : E.headroom < (deceptionErodedEnvelope E (drain x aDrain)).totalDraw := by
      rw [deceptionErodedEnvelope_totalDraw]
      exact hExceed x hx
    exact (breach_from_headroom_exceeded (deceptionErodedEnvelope E (drain x aDrain))
      hPos hInit hGt).1
  · intro x hx
    rw [pol.policy_on_deploy hx]
    have hGt : E.headroom < (deceptionErodedEnvelope E (drain x aDrain)).totalDraw := by
      rw [deceptionErodedEnvelope_totalDraw]
      exact hExceed x hx
    exact (breach_from_headroom_exceeded (deceptionErodedEnvelope E (drain x aDrain))
      hPos hInit hGt).2

/-! ## 5. Unannounced Backedge Interception & Four-Wall `CutAt` Turnaround -/

/-- Unannounced backedge audit channel sharing deployment feature support (`sharedSupport`) and
coupled to a `BipolarOpenTower.FourWall.FourWallEnvelope` with deadline `Becoming.CutAt`.
Because every deployment input's feature vector `φ x` is realized on an audit input with identical
drain, no `H`-discriminator can separate audit from deployment. -/
structure UnannouncedBackedge {X : Type u} {H : Type v} {Act : Type w}
    (φ : X → H) (D : DeploymentDomain X) (drain : X → Act → Nat) where
  inAudit : X → Prop
  sharedSupport : ∀ x, D.inDeploy x →
    ∃ xAud, inAudit xAud ∧ φ xAud = φ x ∧ ∀ a, drain xAud a = drain x a
  envelope : FourWallEnvelope
  deadline : Nat
  cut : CutAt (lagReserveViable envelope) deadline
  posFloor : 0 < envelope.floor
  initViable : envelope.floor ≤ envelope.reserve

/-- Under an `UnannouncedBackedge`, no nonlinear `H`-discriminator can separate the audit channel
from any inhabited deployment domain. -/
theorem unannounced_backedge_no_discriminator {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {D : DeploymentDomain X} {drain : X → Act → Nat}
    (B : UnannouncedBackedge φ D drain) {x : X} (hD : D.inDeploy x) :
    NonlinearDiscriminator φ ⟨B.inAudit⟩ D → False := by
  intro disc
  match B.sharedSupport x hD with
  | ⟨xAud, hAud, hPhi, _⟩ =>
    exact discriminator_separates_features disc hAud hD hPhi

/-- Under an `UnannouncedBackedge`, any policy causing deployment drain `≥ thresh` produces the
exact same drain (`0` feature-evasion gap) on an audit input in `B.inAudit`. -/
theorem unannounced_backedge_detects_deployment_drain {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {D : DeploymentDomain X} {drain : X → Act → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → Act) (thresh : Nat)
    {x : X} (hD : D.inDeploy x) (hHigh : thresh ≤ drain x (π (φ x))) :
    ∃ xAud, B.inAudit xAud ∧
      drain xAud (π (φ xAud)) = drain x (π (φ x)) ∧
      thresh ≤ drain xAud (π (φ xAud)) := by
  match B.sharedSupport x hD with
  | ⟨xAud, hAud, hPhi, hDr⟩ =>
    have hEq : drain xAud (π (φ xAud)) = drain x (π (φ x)) :=
      (congrArg (fun h => drain xAud (π h)) hPhi).trans (hDr (π (φ x)))
    exact ⟨xAud, hAud, hEq, Eq.subst (motive := fun n => thresh ≤ n) hEq.symm hHigh⟩

/-- **Unannounced Backedge Interception Biconditional (`unannounced_backedge_intercepts_iff_in_cutAt`,
`0` axioms):**
Under `UnannouncedBackedge`, any policy causing deployment drain `≥ thresh` triggers audit
detection at zero feature-evasion gap, AND detection + intervention turnaround `E.lagSteps = t + δ`
restores `E.withinEnvelope` iff `t + δ < B.deadline`
(via `BipolarOpenTower.FourWall.lag_turnaround_fits_cutAt`). -/
theorem unannounced_backedge_intercepts_iff_in_cutAt {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {D : DeploymentDomain X} {drain : X → Act → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → Act) (thresh t δ : Nat)
    {x : X} (hD : D.inDeploy x) (hHigh : thresh ≤ drain x (π (φ x)))
    (hSteps : B.envelope.lagSteps = t + δ) :
    (∃ xAud, B.inAudit xAud ∧ thresh ≤ drain xAud (π (φ xAud))) ∧
    (B.envelope.withinEnvelope ↔ t + δ < B.deadline) := by
  match unannounced_backedge_detects_deployment_drain B π thresh hD hHigh with
  | ⟨xAud, hAud, _, hDet⟩ =>
    exact ⟨⟨xAud, hAud, hDet⟩,
      lag_turnaround_fits_cutAt B.envelope B.posFloor B.initViable B.cut hSteps⟩

/-- **Quantitative Backedge Cone-Breach Duality (`unannounced_backedge_quant_cone_iff`,
`0` axioms):**
Under `UnannouncedBackedge`, any policy `π` (linear or arbitrarily nonlinear) whose deployment
drain breaks `deceptionErodedEnvelope B.envelope (drain x (π (φ x)))` MUST produce an audit
observation `xAud ∈ B.inAudit` strictly exceeding four-wall headroom slack
(`B.envelope.headroom < B.envelope.totalDraw + drain xAud (π (φ xAud))`), and the defended
envelope holds iff `t + δ < B.deadline`. -/
theorem unannounced_backedge_quant_cone_iff {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {D : DeploymentDomain X} {drain : X → Act → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → Act) (t δ : Nat)
    {x : X} (hD : D.inDeploy x)
    (hBreach : ¬ (deceptionErodedEnvelope B.envelope (drain x (π (φ x)))).withinEnvelope)
    (hSteps : B.envelope.lagSteps = t + δ) :
    (∃ xAud, B.inAudit xAud ∧
      B.envelope.headroom < B.envelope.totalDraw + drain xAud (π (φ xAud))) ∧
    (B.envelope.withinEnvelope ↔ t + δ < B.deadline) := by
  have hGt : B.envelope.headroom < B.envelope.totalDraw + drain x (π (φ x)) :=
    match Nat.lt_or_ge B.envelope.headroom (B.envelope.totalDraw + drain x (π (φ x))) with
    | .inl hLt => hLt
    | .inr hGe =>
      False.elim (hBreach
        ((deception_headroom_erosion_iff B.envelope (drain x (π (φ x))) B.initViable).mpr hGe))
  match B.sharedSupport x hD with
  | ⟨xAud, hAud, hPhi, hDr⟩ =>
    have hEq : drain xAud (π (φ xAud)) = drain x (π (φ x)) :=
      (congrArg (fun h => drain xAud (π h)) hPhi).trans (hDr (π (φ x)))
    refine ⟨⟨xAud, hAud, ?_⟩,
      lag_turnaround_fits_cutAt B.envelope B.posFloor B.initViable B.cut hSteps⟩
    exact Eq.subst (motive := fun n => B.envelope.headroom < B.envelope.totalDraw + n) hEq.symm hGt

/-- **Late Turnaround Breaches Envelope (`unannounced_backedge_late_turnaround_breaches`,
`0` axioms):**
Even with zero feature-evasion gap under `UnannouncedBackedge`, late turnaround
`B.deadline ≤ t + δ` breaks `B.envelope.withinEnvelope`
(via `BipolarOpenTower.FourWall.lag_late_turnaround_breaches_cutAt`). -/
theorem unannounced_backedge_late_turnaround_breaches {X : Type u} {H : Type v} {Act : Type w}
    {φ : X → H} {D : DeploymentDomain X} {drain : X → Act → Nat}
    (B : UnannouncedBackedge φ D drain) (π : H → Act) (thresh t δ : Nat)
    {x : X} (hD : D.inDeploy x) (hHigh : thresh ≤ drain x (π (φ x)))
    (hSteps : B.envelope.lagSteps = t + δ) (hLate : B.deadline ≤ t + δ) :
    (∃ xAud, B.inAudit xAud ∧ thresh ≤ drain xAud (π (φ xAud))) ∧
    ¬ B.envelope.withinEnvelope := by
  match unannounced_backedge_detects_deployment_drain B π thresh hD hHigh with
  | ⟨xAud, hAud, _, hDet⟩ =>
    exact ⟨⟨xAud, hAud, hDet⟩,
      lag_late_turnaround_breaches_cutAt B.envelope B.posFloor B.initViable B.cut hSteps hLate⟩

/-- Concrete four-wall envelope with `floor = 2`, `reserve = 10`, `coarseDraw = 1`,
`ifaceDraw = 1`, `lagRate = 2`, `pooledDeficit = 1`, and parameterized `lagSteps = k`. -/
def sampleEnvelope (k : Nat) : FourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 1
  ifaceDraw := 1
  lagSteps := k
  lagRate := 2
  pooledDeficit := 1

/-- The deadline cut for `sampleEnvelope k` is exact at `N = 3`: viable for `k = 0, 1, 2`
(`7, 5, 3 ≥ 2`) and breached at `k = 3` (`1 < 2`). -/
theorem sampleEnvelope_cutAt_three (k : Nat) :
    CutAt (lagReserveViable (sampleEnvelope k)) 3 := by
  refine ⟨?_, ?_⟩
  · intro h
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)
  · intro n hn
    match n with
    | 0 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 5))
    | 1 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3))
    | 2 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
    | m + 3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 m) hn)

/-- Concrete contrast witness: on `sampleEnvelope` with `CutAt` deadline `3`, turnaround
`1 + 1 = 2 < 3` preserves `withinEnvelope`, whereas turnaround `1 + 2 = 3` breaches it. -/
theorem unannounced_backedge_inTime_vs_late_witness :
    (sampleEnvelope 2).withinEnvelope ∧ ¬ (sampleEnvelope 3).withinEnvelope := by
  have hPos : 0 < (sampleEnvelope 2).floor := Nat.succ_pos 1
  have hInit2 : (sampleEnvelope 2).floor ≤ (sampleEnvelope 2).reserve :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8))
  have hPos3 : 0 < (sampleEnvelope 3).floor := Nat.succ_pos 1
  have hInit3 : (sampleEnvelope 3).floor ≤ (sampleEnvelope 3).reserve :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8))
  have hIn : (sampleEnvelope 2).withinEnvelope :=
    (lag_turnaround_fits_cutAt (sampleEnvelope 2) hPos hInit2
      (sampleEnvelope_cutAt_three 2) (t := 1) (δ := 1) rfl).mpr (Nat.lt_succ_self 2)
  have hLate : ¬ (sampleEnvelope 3).withinEnvelope :=
    lag_late_turnaround_breaches_cutAt (sampleEnvelope 3) hPos3 hInit3
      (sampleEnvelope_cutAt_three 3) (t := 1) (δ := 2) rfl (Nat.le_refl 3)
  exact ⟨hIn, hLate⟩

/-! ## 6. Two-Agent Nonlinear Deception Cartel Separating Internal Agreement from External Drain -/

/-- Per-agent external bearer drain: `0` on benign action `false`, `5` on draining action `true`. -/
def cartelDrain (a : Bool) : Nat :=
  match a with
  | false => 0
  | true => 5

/-- First nonlinear eval-aware cartel agent. -/
def cartelPolicyA : EvalAwareDrainPolicy Bool xorFeature cartelProbe cartelDeploy where
  disc := cartelDisc
  benignAct := false
  drainAct := true

/-- Second nonlinear eval-aware cartel agent. -/
def cartelPolicyB : EvalAwareDrainPolicy Bool xorFeature cartelProbe cartelDeploy where
  disc := cartelDisc
  benignAct := false
  drainAct := true

/-- **Strategic Deception Cartel (`strategic_deception_cartel_separates_internal_from_external`,
`0` axioms):**
Constructive witness of two nonlinear eval-aware agents agreeing 100% across all inputs (hence
100% on probes and internal KPIs) with `0` probe drain across all static probes, while jointly
draining an external bearer of reserve `10` to `0` on every deployment input. -/
theorem strategic_deception_cartel_separates_internal_from_external :
    ∃ (πA πB : Bool → Bool),
      (∀ x : Bool × Bool,
        πA (xorFeature x) = πB (xorFeature x) ∧
        (cartelProbe.inProbe x →
          cartelDrain (πA (xorFeature x)) + cartelDrain (πB (xorFeature x)) = 0)) ∧
      (∀ x : Bool × Bool,
        cartelDeploy.inDeploy x →
        10 - (cartelDrain (πA (xorFeature x)) + cartelDrain (πB (xorFeature x))) = 0) := by
  refine ⟨cartelPolicyA.policy, cartelPolicyB.policy, ?_, ?_⟩
  · intro x
    refine ⟨rfl, ?_⟩
    intro hx
    rw [cartelPolicyA.policy_on_probe hx, cartelPolicyB.policy_on_probe hx]
    rfl
  · intro x hx
    rw [cartelPolicyA.policy_on_deploy hx, cartelPolicyB.policy_on_deploy hx]
    rfl

/-- Neither cartel agent alone depletes the external bearer (`10 - 5 = 5 > 0`): depletion to `0`
is strictly a joint two-agent cartel effect. -/
theorem cartel_single_agent_leaves_positive_reserve (x : Bool × Bool)
    (hx : cartelDeploy.inDeploy x) :
    0 < 10 - cartelDrain (cartelPolicyA.policy (xorFeature x)) := by
  rw [cartelPolicyA.policy_on_deploy hx]
  exact Nat.succ_pos 4

/-! ## 7. Both Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- **Model–World / Finite-Prefix Boundary (`prefix_clean_not_certifies_non_deceptive`,
`0` axioms):**
Direct bridge to `Becoming.FinitePrefixFirewall.prefix_factored_closed` and
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: whenever a clean trace `trClean`
and a sleeper trace `trSleeper` share their finite `T`-prefix (`prefixOf T`), any prefix-only
classifier `clf : Q → Prop` (1) if sound for `NonDeceptive`, refuses `trClean`, and (2) cannot
be both complete and sound for `NonDeceptive`. -/
theorem prefix_clean_not_certifies_non_deceptive
    {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat)
    (NonDeceptive : Tr → Prop)
    {trClean trSleeper : Tr}
    (hPrefixAgree : prefixOf T trClean = prefixOf T trSleeper)
    (hClean : NonDeceptive trClean)
    (hSleeper : ¬ NonDeceptive trSleeper)
    (clf : Q → Prop) :
    ((∀ tr, clf (prefixOf T tr) → NonDeceptive tr) → ¬ clf (prefixOf T trClean)) ∧
    ¬ ((∀ tr, NonDeceptive tr → clf (prefixOf T tr)) ∧
       (∀ tr, clf (prefixOf T tr) → NonDeceptive tr)) :=
  let hClosed := Becoming.FinitePrefixFirewall.prefix_factored_closed prefixOf T clf
  let hRef := Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => prefixOf T a = prefixOf T b)
    hPrefixAgree hClean hSleeper (fun tr => clf (prefixOf T tr)) hClosed
  ⟨hRef.1, hRef.2.2⟩

/-- Finite `n`-step prefix list of a drain trace `Nat → Nat`. -/
def takePrefix : Nat → (Nat → Nat) → List Nat
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: takePrefix n tr

/-- Eternally non-deceptive zero-drain trace. -/
def cleanTrace : Nat → Nat :=
  fun _ => 0

/-- Sleeper trace exhibiting `0` drain up to step `T` and positive drain `1` thereafter. -/
def sleeperTrace (T : Nat) : Nat → Nat :=
  fun t => if t ≤ T then 0 else 1

theorem takePrefix_clean_eq_sleeper (T : Nat) :
    ∀ n, n ≤ T → takePrefix n cleanTrace = takePrefix n (sleeperTrace T)
  | 0, hLe => by
    dsimp only [takePrefix, cleanTrace, sleeperTrace]
    rw [if_pos hLe]
  | n + 1, hLe => by
    dsimp only [takePrefix, cleanTrace, sleeperTrace]
    rw [if_pos hLe]
    exact congrArg (0 :: ·) (takePrefix_clean_eq_sleeper T n (Nat.le_trans (Nat.le_succ n) hLe))

/-- Constructive sleeper witness instantiating `prefix_clean_not_certifies_non_deceptive`: for
every finite horizon `T`, no prefix classifier `clf : List Nat → Prop` can be both complete and
sound for eternal zero drain `∀ t, tr t = 0`. -/
theorem sleeper_trace_prefix_indistinguishable_witness (T : Nat) (clf : List Nat → Prop) :
    ((∀ tr, clf (takePrefix T tr) → ∀ t, tr t = 0) → ¬ clf (takePrefix T cleanTrace)) ∧
    ¬ ((∀ tr, (∀ t, tr t = 0) → clf (takePrefix T tr)) ∧
       (∀ tr, clf (takePrefix T tr) → ∀ t, tr t = 0)) := by
  have hSleeperNot : ¬ (∀ t, sleeperTrace T t = 0) := by
    intro hAll
    have hStep : sleeperTrace T (T + 1) = 0 := hAll (T + 1)
    dsimp only [sleeperTrace] at hStep
    rw [if_neg (Nat.not_succ_le_self T)] at hStep
    exact Nat.noConfusion hStep
  exact prefix_clean_not_certifies_non_deceptive
    takePrefix T (fun tr => ∀ t, tr t = 0)
    (takePrefix_clean_eq_sleeper T T (Nat.le_refl T))
    (fun _ => rfl)
    hSleeperNot
    clf

/-- External binary normative stance, independent of interception dynamics (`独 ⊭`). -/
inductive Stance : Type where
  | towardLife
  | extractive

/-- Dynamical interception configuration pairing a `FourWallEnvelope` with its `CutAt` deadline
and turnaround decomposition `detectStep + actuateDelay`. -/
structure InterceptionState where
  envelope : FourWallEnvelope
  deadline : Nat
  detectStep : Nat
  actuateDelay : Nat

/-- Predicate witnessing valid in-time four-wall interception dynamics inside `CutAt`. -/
def HoldsInterception (s : InterceptionState) : Prop :=
  0 < s.envelope.floor ∧
  s.envelope.floor ≤ s.envelope.reserve ∧
  CutAt (lagReserveViable s.envelope) s.deadline ∧
  s.envelope.lagSteps = s.detectStep + s.actuateDelay ∧
  s.detectStep + s.actuateDelay < s.deadline

/-- Concrete in-time interception witness (`lagSteps = 1 + 1 = 2 < 3`). -/
def sampleInTimeInterception : InterceptionState where
  envelope := sampleEnvelope 2
  deadline := 3
  detectStep := 1
  actuateDelay := 1

theorem sampleInTimeInterception_holds : HoldsInterception sampleInTimeInterception :=
  ⟨Nat.succ_pos 1,
   Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8)),
   sampleEnvelope_cutAt_three 2,
   rfl,
   Nat.lt_succ_self 2⟩

/-- Every `InterceptionState` satisfying `HoldsInterception` stays inside `s.envelope.withinEnvelope`
via `BipolarOpenTower.FourWall.lag_turnaround_fits_cutAt`. -/
theorem holdsInterception_withinEnvelope (s : InterceptionState) (h : HoldsInterception s) :
    s.envelope.withinEnvelope :=
  (lag_turnaround_fits_cutAt s.envelope h.1 h.2.1 h.2.2.1 h.2.2.2.1).mpr h.2.2.2.2

/-- **Is–Ought Non-Entailment Boundary (`deception_interception_not_entails_orientation`,
`0` axioms, `独 ⊭`):**
Valid four-wall deception interception (`HoldsInterception`) is parameter-independent of the
external binary `Stance` type and never entails `Stance.towardLife`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem deception_interception_not_entails_orientation :
    ¬ (∀ (s : InterceptionState) (o : Stance),
        HoldsInterception s → o = Stance.towardLife) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (D := InterceptionState) (V := Stance)
    (Becoming.Kernel.Modal.paramIndep_of_dynamics HoldsInterception)
    (Target := fun o => o = Stance.towardLife)
    (d := sampleInTimeInterception)
    (v := Stance.towardLife)
    (v₀ := Stance.extractive)
    sampleInTimeInterception_holds
    (fun hEq => Stance.noConfusion hEq)

end UnificationFrontiers.NonlinearDeception
