import Becoming.OpenEndedComposition
import Becoming.HandoffOptionEntry
import Becoming.CausalConeDownstream
import Becoming.PremiseRecognition
import Becoming.PerformativeRecognition
import Becoming.LabelledRoles

/-!
# Cross-Seam Unification Loop (`Becoming.SeamLoop`)

AI-written (Wave II Core Convergence, 25 November 2026). Terminal `L2` 0-axiom core module
(`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`,
`0` `private`, `0` `lemma`, `0` `class`, `0` unnamed `instance`, `0` `native_decide`,
`0` `MARKET_WORDS` in declaration names) closing five cross-seam bridges:

1. **Section 1 — Common Indistinguishability & `FiberViabilitySplit` Bus:**
   `agree_refutes_factorizing_cert` factors `OplaxHistory.FiberViabilitySplit`,
   `PremiseRecognition.PremiseMonitor`, and `LabelledRoles.Renewable` (`Run.AgreeUpTo`).
2. **Section 2 — Negative Bridge (Seam 5 Causal Cone → Seam 6 Rule 2 Recognition):**
   `causalCone_blocks_upstream_monitor` composes `CausalConeDownstream.universal_causal_cone_invariance`
   with `PremiseRecognition.no_green_light_from_agreement`, witnessed by
   `causalCone_upstream_monitor_witness`.
3. **Section 3 — Positive Same-Run Bridge (Seam 2 Detection → Seam 3 Epoch Upgrade via `RelSpan.mapTrace`):**
   `detected_upgrade_preserves_epoch_kernel_on_run` transports an actual controller `Run` into
   `OpenEndedComposition.epochClosedProcess` via `RelSpan.mapTrace`, witnessed by
   `detected_upgrade_execution_witness` over `EndogenousSiteDiscoveryWitness`.
4. **Section 4 — Epoch Handoff ↔ Option-Value / Graded Slack Bridge (Seam 3 ↔ Seam 4b):**
   `epochSummary_slack_or_fiberSplit` joins `EpochHandoffGate`, `SlackSafeHandoff`,
   `HandoffOptionEntry.optVal`, and `OplaxHistory.FiberViabilitySplit`, witnessed by
   `epochSummary_fine_vs_coarse_witness` on `BlindSensorUpgradeWitness.family`.
5. **Section 5 — Recognition → Detection Back-Edge & Metaethical Firewall (Seam 6 → Seam 1/2 + Tier D):**
   `recognition_backedge_early_saves_vs_late_collapses` (witnessed by `recognition_backedge_witness`)
   contrasts timely sound refutation against gamed facades, and `seamLoop_metaethical_firewall`
   joins the MasterSpine, CausalConeDownstream, and PerformativeRecognition firewalls.

What is NOT shown (`AGENTS.md` Rule 2): whether any empirical system meets these causal-cone,
transport, headroom, or sound-monitor premises. No ethical premise is derived.
-/

namespace Becoming

namespace SeamLoop

open Generative

/-! ## Section 1: Common Indistinguishability & `FiberViabilitySplit` Bus -/

/-- **Common Indistinguishability Bus (`agree_refutes_factorizing_cert`):**
Whenever `u₁, u₂ : U` agree under `Agree` while disagreeing on `PropU`, any `Agree`-invariant
certificate `cert : U → Prop` (1) if sound, withholds certification on `u₁`, (2) if complete,
falsely certifies `u₂`, and (3) cannot be both complete and sound. -/
theorem agree_refutes_factorizing_cert {U : Type} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hResp : ∀ x y, Agree x y → cert x → cert y) :
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  ⟨fun hSound hc₁ => hNo (hSound u₂ (hResp u₁ u₂ hAgree hc₁)),
   fun hComp => hResp u₁ u₂ hAgree (hComp u₁ hYes),
   fun ⟨hComp, hSound⟩ => hNo (hSound u₂ (hResp u₁ u₂ hAgree (hComp u₁ hYes)))⟩

/-- Specialization of `agree_refutes_factorizing_cert` to `OplaxHistory.FiberViabilitySplit`. -/
theorem fiberSplit_via_agree_bus {U V : Type} {chiMap : U → V} {K : U → Prop}
    (hSplit : OplaxHistory.FiberViabilitySplit chiMap K) (Kq : V → Prop) :
    ¬ ((∀ u, K u → Kq (chiMap u)) ∧ (∀ u, Kq (chiMap u) → K u)) := by
  obtain ⟨u₁, u₂, heq, hk₁, hnk₂⟩ := hSplit
  exact (agree_refutes_factorizing_cert (Agree := fun x y => chiMap x = chiMap y)
    heq hk₁ hnk₂ (fun u => Kq (chiMap u))
    (fun _ _ h hq => by dsimp only at h hq ⊢; rw [← h]; exact hq)).2.2

/-- Specialization of `agree_refutes_factorizing_cert` to `PremiseRecognition.PremiseMonitor`. -/
theorem premiseMonitor_via_agree_bus {S Obs : Type}
    (Premise : (Nat → S) → Prop) (obs : S → Obs) (T : Nat)
    {tr₁ tr₂ : Nat → S} (hAgree : ∀ t, t ≤ T → obs (tr₁ t) = obs (tr₂ t))
    (hGood : Premise tr₁) (hBad : ¬ Premise tr₂)
    (m : PremiseRecognition.PremiseMonitor Obs)
    (hSound : PremiseRecognition.MonitorSound Premise obs m) :
    let pref₂ := PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf obs tr₂) T
    m.refutes pref₂ = false ∧ PremiseRecognition.monitorVerdict m pref₂ = .u ∧
    ¬ (∀ tr,
        m.refutes (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf obs tr) T) = false →
        Premise tr) := by
  let cert : (Nat → S) → Prop := fun tr =>
    m.refutes (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf obs tr) T) = false
  have hResp : ∀ x y : Nat → S, (∀ t, t ≤ T → obs (x t) = obs (y t)) → cert x → cert y := by
    intro x y hxy hcx; dsimp only [cert] at hcx ⊢
    rw [← PremiseRecognition.tracePrefix_eq_of_agree (f := PremiseRecognition.upStreamOf obs x)
      (g := PremiseRecognition.upStreamOf obs y) hxy]; exact hcx
  have hBus := agree_refutes_factorizing_cert hAgree hGood hBad cert hResp
  have hPass₂ : cert tr₂ := hBus.2.1 (fun tr hp => hSound tr T hp)
  have hVer : PremiseRecognition.monitorVerdict m
      (PremiseRecognition.tracePrefix (PremiseRecognition.upStreamOf obs tr₂) T) = .u := by
    unfold PremiseRecognition.monitorVerdict; rw [hPass₂]; rfl
  exact ⟨hPass₂, hVer, fun hComp => hBus.2.2 ⟨fun tr hp => hSound tr T hp, hComp⟩⟩

/-- Specialization of `agree_refutes_factorizing_cert` to `LabelledRoles.Renewable` (`Run.AgreeUpTo`). -/
theorem renewable_reading_via_agree_bus (h : Nat) (reading : Run Renewable.process → Prop)
    (decided : ∀ r r', r.AgreeUpTo h r' → reading r → reading r') :
    ((∀ r, reading r → ¬ (Renewable.conditions.dependence.along r).ConsumingIn .focal) →
      ∃ r, (Renewable.conditions.dependence.along r).RenewingIn .focal ∧ ¬ reading r) ∧
    ¬ (∀ r, reading r ↔ (Renewable.conditions.dependence.along r).RenewingIn .focal) := by
  obtain ⟨renewing, consuming, agree, _, _, renews, consumes⟩ := Renewable.prefix_does_not_decide h
  have hBus := agree_refutes_factorizing_cert (Agree := Run.AgreeUpTo h)
    (PropU := fun r => ¬ (Renewable.conditions.dependence.along r).ConsumingIn .focal)
    agree (Web.renewing_not_consuming renews) (fun hnc => hnc consumes) reading decided
  refine ⟨fun hSound => ⟨renewing, renews, hBus.1 hSound⟩, fun hExact => ?_⟩
  have hBusRen := agree_refutes_factorizing_cert (Agree := Run.AgreeUpTo h)
    (PropU := fun r => (Renewable.conditions.dependence.along r).RenewingIn .focal)
    agree renews (fun hren => Web.renewing_not_consuming hren consumes) reading decided
  exact hBusRen.2.2 ⟨fun r hr => (hExact r).mpr hr, fun r hr => (hExact r).mp hr⟩

/-! ## Section 2: Negative Bridge (Seam 5 Causal Cone → Seam 6 Rule 2 Recognition) -/

section CausalConeBridge

open CausalConeDownstream PremiseRecognition

/-- Upstream observable readout `(u, s, obs)` of a `CausalConeDownstream.ConeState`. -/
def coneUpObs {U D Obs Act S Dist : Type} (L : UpstreamLaw U Obs Act)
    (M : AdaptiveMech S Obs Act Dist) (st : ConeState U D S) : U × S × Obs :=
  let a := M.act st.s
  (st.u, st.s, L.obs st.u a (L.stepU st.u a))

/-- **Seam 5 → Seam 6 Bridge (`causalCone_blocks_upstream_monitor`):**
Composes `universal_causal_cone_invariance` with `no_green_light_from_agreement`: for any two
downstream initial states and extensions sharing `(L, M, δ, u₀)`, if orbit 1 satisfies `Premise`,
every sound upstream monitor returns `.u` (never `.t`) on orbit 2 at every finite horizon `N`
and never refutes orbit 2 before collapse. -/
theorem causalCone_blocks_upstream_monitor {U D Obs Act S Dist ObsUp : Type}
    {L : UpstreamLaw U Obs Act} (E₁ E₂ : ConeExtension L D)
    (M : AdaptiveMech S Obs Act Dist) (δ : Nat → Dist) (u₀ : U) (d₁ d₂ : D)
    (readUp : U × S × Obs → ObsUp)
    (Premise : (Nat → ConeState U D S) → Prop) (Collapsed : ConeState U D S → Prop)
    (hGood : Premise (coneOrbit E₁ M δ u₀ d₁))
    (m : PremiseMonitor ObsUp)
    (hSound : MonitorSound Premise (fun st => readUp (coneUpObs L M st)) m) :
    (∀ N : Nat,
      let pref := tracePrefix (upStreamOf (fun st => readUp (coneUpObs L M st)) (coneOrbit E₂ M δ u₀ d₂)) N
      m.refutes pref = false ∧ monitorVerdict m pref = .u ∧ monitorVerdict m pref ≠ .t) ∧
    ¬ RefutesBeforeCollapse Collapsed (fun st => readUp (coneUpObs L M st)) m (coneOrbit E₂ M δ u₀ d₂) := by
  have hAgreeAll : ∀ t : Nat,
      readUp (coneUpObs L M (coneOrbit E₁ M δ u₀ d₁ t)) =
      readUp (coneUpObs L M (coneOrbit E₂ M δ u₀ d₂ t)) := by
    intro t
    have hInv := universal_causal_cone_invariance E₁ E₂ M δ δ u₀ d₁ d₂ t (fun _ _ => rfl)
    refine congrArg readUp ?_
    unfold coneUpObs; rw [hInv.1, hInv.2.1]
  have hAllN := fun N =>
    no_green_light_from_agreement Premise (fun st => readUp (coneUpObs L M st)) N
      (coneOrbit E₁ M δ u₀ d₁) (coneOrbit E₂ M δ u₀ d₂) hGood (fun t _ => hAgreeAll t) m hSound N (Nat.le_refl N)
  exact ⟨hAllN, fun ⟨T, hFire, _⟩ => Bool.noConfusion ((hAllN T).1.symm.trans hFire)⟩

/-- Single `ConeExtension` carrying downstream polarity `θ : Bool` and reserve via `bufferedStepD`. -/
def taggedBufferedExt : ConeExtension silencedWitnessLaw (Bool × Nat) where
  stepD u dr a := (dr.1, bufferedStepD dr.1 u dr.2 a)

/-- **Concrete Inhabited Seam 5 → Seam 6 Witness (`causalCone_upstream_monitor_witness`):**
Under `silencedWitnessLaw` and `taggedBufferedExt`, `d₁ = (true, 2)` stays viable forever while
`d₂ = (false, 2)` collapses at `t = 2`, yet every sound upstream monitor stays `.u` at every `N`. -/
theorem causalCone_upstream_monitor_witness :
    let L := silencedWitnessLaw
    let M := indiffConstTrueMech
    let orb₁ := coneOrbit taggedBufferedExt M (fun _ => ()) 0 (true, 2)
    let orb₂ := coneOrbit taggedBufferedExt M (fun _ => ()) 0 (false, 2)
    let Premise : (Nat → ConeState Nat (Bool × Nat) Unit) → Prop := fun tr => ∀ t, 1 ≤ (tr t).d.2
    (∀ t, 1 ≤ (orb₁ t).d.2) ∧ (orb₂ 2).d.2 = 0 ∧ ¬ Premise orb₂ ∧
    (∀ {ObsUp : Type} (readUp : Nat × Unit × Option Bool → ObsUp) (m : PremiseMonitor ObsUp),
      MonitorSound Premise (fun st => readUp (coneUpObs L M st)) m →
      ∀ N,
        let pref := tracePrefix (upStreamOf (fun st => readUp (coneUpObs L M st)) orb₂) N
        m.refutes pref = false ∧ monitorVerdict m pref = .u) ∧
    (∀ N, monitorVerdict ⟨fun _ => false⟩ (tracePrefix (upStreamOf (coneUpObs L M) orb₂) N) = .u) := by
  intro L M orb₁ orb₂ Premise
  have hOrb₁ : ∀ t, (orb₁ t).d = (true, 2) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      show ((orb₁ t).d.1, bufferedStepD (orb₁ t).d.1 (orb₁ t).u (orb₁ t).d.2 true) = (true, 2)
      rw [ih]; rfl
  have hGood : Premise orb₁ := fun t => by rw [hOrb₁ t]; decide
  have hBad : ¬ Premise orb₂ := fun hp => Nat.not_succ_le_zero 0 (hp 2)
  have hAll : ∀ {ObsUp : Type} (readUp : Nat × Unit × Option Bool → ObsUp) (m : PremiseMonitor ObsUp),
      MonitorSound Premise (fun st => readUp (coneUpObs L M st)) m →
      ∀ N,
        let pref := tracePrefix (upStreamOf (fun st => readUp (coneUpObs L M st)) orb₂) N
        m.refutes pref = false ∧ monitorVerdict m pref = .u := fun readUp m hSound N => by
    have hBlk := (causalCone_blocks_upstream_monitor taggedBufferedExt taggedBufferedExt M
      (fun _ => ()) 0 (true, 2) (false, 2) readUp Premise (fun st => st.d.2 = 0) hGood m hSound).1 N
    exact ⟨hBlk.1, hBlk.2.1⟩
  exact ⟨hGood, rfl, hBad, hAll, fun N => (hAll id ⟨fun _ => false⟩ (archEnforced_constFalse_sound _) N).2⟩

end CausalConeBridge

/-! ## Section 3: Positive Same-Run Bridge (Seam 2 Detection → Seam 3 Epoch Upgrade via `RelSpan.mapTrace`) -/

section SameRunUpgrade

open OpenEndedComposition PremiseRecognition

/-- Inversion of an upgrade step in `OpenEndedComposition.epochProcess`. -/
theorem epochStep_upgrade_inv {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop} {anchored : Bool}
    {st st' : F.State} {e' : Epoch} {p' : Σ m, F.S e' m}
    (h : (epochProcess F AllowUpgrade anchored).step st (.upgrade e' p') st') :
    st' = (st.1, ⟨e', p'⟩) ∧ EpochHandoffGate F AllowUpgrade anchored st.1 st.2.1 e' p' := by
  cases h with
  | upgrade _ _ _ _ _ gate => exact ⟨rfl, gate⟩

/-- **Seam 2 → Seam 3 Same-Run Bridge (`detected_upgrade_preserves_epoch_kernel_on_run`):**
Transports an actual controller run `r : Run Ctrl` into `epochClosedProcess` via `RelSpan.mapTrace`:
a timely detected upgrade executing through `EpochHandoffGate` at `t_det` enters `Viability.Kernel`
for `epochClosedGuard F e_next` and preserves target floors and `AnchorStep` for all `t ≥ t_det + 1`. -/
theorem detected_upgrade_preserves_epoch_kernel_on_run
    {S A Obs Epoch Site Env : Type} {Ctrl : Process S A} (r : Run Ctrl)
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (π : S → F.State) (φ : A → EpochAct F)
    (hStep : ∀ x a y, Ctrl.step x a y → (epochClosedProcess F AllowUpgrade).step (π x) (φ a) (π y))
    (obs : S → Obs) (detect : List Obs → Bool)
    (t_det : Nat) (e_next : Epoch) (p_next : Σ m, F.S e_next m)
    (hFired : detect (tracePrefix (upStreamOf obs r.state) t_det) = true)
    (hTrigger : detect (tracePrefix (upStreamOf obs r.state) t_det) = true →
      φ (r.act t_det) = .upgrade e_next p_next) :
    Trace (epochClosedProcess F AllowUpgrade) (π (r.state 0)) ((r.window 0 t_det).map φ) (π (r.state t_det)) ∧
    F.AnchorStep (π (r.state t_det)).2.1 e_next ∧
    Viability.Kernel (epochClosedProcess F AllowUpgrade) (epochClosedGuard F e_next) (π (r.state (t_det + 1))) ∧
    (∀ k : Nat, Trace (epochClosedProcess F AllowUpgrade)
      (π (r.state (t_det + 1))) ((r.window (t_det + 1) k).map φ) (π (r.state (t_det + 1 + k)))) ∧
    (∀ t : Nat, t_det + 1 ≤ t →
      epochClosedGuard F e_next (π (r.state t)) ∧ F.AnchorStep e_next (π (r.state t)).2.1) := by
  have hPreTrace : Trace (epochClosedProcess F AllowUpgrade)
      (π (r.state 0)) ((r.window 0 t_det).map φ) (π (r.state t_det)) := by
    have h0 := RelSpan.mapTrace (r.window_trace t_det 0) hStep
    rw [Nat.zero_add] at h0; exact h0
  obtain ⟨hNextEq, gate⟩ := epochStep_upgrade_inv ((hTrigger hFired) ▸ hStep _ _ _ (r.step t_det))
  have hPostTrace : ∀ k : Nat, Trace (epochClosedProcess F AllowUpgrade)
      (π (r.state (t_det + 1))) ((r.window (t_det + 1) k).map φ) (π (r.state (t_det + 1 + k))) :=
    fun k => RelSpan.mapTrace (r.window_trace k (t_det + 1)) hStep
  have hKern0 := epochChain_viability_kernel_on_K F AllowUpgrade e_next p_next (π (r.state t_det)).1
    G_rises gate.cert gate.in_K gate.headroom
  have hKern : Viability.Kernel (epochClosedProcess F AllowUpgrade)
      (epochClosedGuard F e_next) (π (r.state (t_det + 1))) := hNextEq.symm ▸ hKern0
  refine ⟨hPreTrace, gate.anchor rfl, hKern, hPostTrace, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := le_dest ht
  have hReach : Reach (epochClosedProcess F AllowUpgrade) (π (r.state (t_det + 1))) (π (r.state t)) :=
    ⟨(r.window (t_det + 1) k).map φ, hk ▸ hPostTrace k⟩
  exact ⟨hKern _ hReach,
    epochChain_anchor_never_weakened F AllowUpgrade e_next p_next (π (r.state t_det)).1
      G_rises gate.cert gate.in_K gate.headroom _ (hNextEq ▸ hReach)⟩

abbrev DiscoveryCtrlState := Nat × EndogenousSiteDiscoveryWitness.family.State

/-- Concrete controller process executing `EndogenousSiteDiscoveryWitness.family` steps with clock. -/
def discoveryCtrl :
    Process DiscoveryCtrlState (EpochAct EndogenousSiteDiscoveryWitness.family) where
  step s a s' :=
    s'.1 = s.1 + 1 ∧
    (epochClosedProcess EndogenousSiteDiscoveryWitness.family EndogenousSiteDiscoveryWitness.allow).step s.2 a s'.2

/-- Post-upgrade epoch-`true` intra orbit starting from `xDrain 2` (zero `funext`). -/
def xSaved : Nat → EndogenousSiteDiscoveryWitness.Site2 → Nat
  | 0 => EndogenousSiteDiscoveryWitness.xDrain 2
  | t + 1 =>
    let F := EndogenousSiteDiscoveryWitness.family
    (PolyComposition.polyClosedStep (F.C true) (F.route true) (F.obs true)
      (F.channel true) F.G F.envDraw (xSaved t, ⟨(), (1 : Nat)⟩) ((), ())).1

theorem xSaved_vals : ∀ t, xSaved t .sOld = 7 ∧ xSaved t .sNew = 7
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hOld, hNew⟩ := xSaved_vals t
    exact ⟨by show (xSaved t .sOld - 1) + (if 2 ≤ xSaved t .sOld - 1 then 1 else 0) = 7; rw [hOld]; decide,
           by show (xSaved t .sNew - 1) + (if 2 ≤ xSaved t .sNew - 1 then 1 else 0) = 7; rw [hNew]; decide⟩

theorem xSaved_step (t : Nat) :
    (epochClosedProcess EndogenousSiteDiscoveryWitness.family EndogenousSiteDiscoveryWitness.allow).step
      (xSaved t, ⟨true, ⟨(), (1 : Nat)⟩⟩) (.intra () true () ())
      (xSaved (t + 1), ⟨true, ⟨(), (1 : Nat)⟩⟩) := by
  let F := EndogenousSiteDiscoveryWitness.family
  have hVals := xSaved_vals t
  have hObs : EndogenousSiteDiscoveryWitness.sensor true () (xSaved t) = false := by
    show (Nat.blt (xSaved t .sOld) 5 || Nat.blt (xSaved t .sNew) 5) = false
    rw [hVals.1, hVals.2]; rfl
  have hNext : (PolyComposition.polyClosedStep (F.C true) (F.route true) (F.obs true)
      (F.channel true) F.G F.envDraw (xSaved t, ⟨(), (1 : Nat)⟩) ((), ())).2 = ⟨(), (1 : Nat)⟩ := by
    show (⟨(), if EndogenousSiteDiscoveryWitness.sensor true () (xSaved t) then 0 else (1 : Nat)⟩ : Σ _ : Unit, Nat) =
      ⟨(), (1 : Nat)⟩
    rw [hObs]; rfl
  have hIntra := EpochStep.intra (F := F) (AllowUpgrade := EndogenousSiteDiscoveryWitness.allow)
    (anchored := true) (xSaved t) true () (1 : Nat) () () trivial (fun _ => trivial)
  rw [hNext] at hIntra; exact hIntra

def discoveryState : Nat → DiscoveryCtrlState
  | 0 => (0, (EndogenousSiteDiscoveryWitness.xDrain 0, ⟨false, ⟨(), (1 : Nat)⟩⟩))
  | 1 => (1, (EndogenousSiteDiscoveryWitness.xDrain 1, ⟨false, ⟨(), (1 : Nat)⟩⟩))
  | 2 => (2, (EndogenousSiteDiscoveryWitness.xDrain 2, ⟨false, ⟨(), (1 : Nat)⟩⟩))
  | t + 3 => (t + 3, (xSaved t, ⟨true, ⟨(), (1 : Nat)⟩⟩))

def discoveryAct : Nat → EpochAct EndogenousSiteDiscoveryWitness.family
  | 0 => .intra () false () ()
  | 1 => .intra () false () ()
  | 2 => .upgrade true ⟨(), (1 : Nat)⟩
  | _ + 3 => .intra () true () ()

/-- Concrete `Run` of `discoveryCtrl` whose step `t = 2` executes `.upgrade true ⟨(), 1⟩`. -/
def discoveryRun : Run discoveryCtrl where
  state := discoveryState
  act := discoveryAct
  step n := by
    cases n with
    | zero => exact ⟨rfl, EndogenousSiteDiscoveryWitness.xDrain_step 0⟩
    | succ n => cases n with
      | zero => exact ⟨rfl, EndogenousSiteDiscoveryWitness.xDrain_step 1⟩
      | succ n => cases n with
        | zero => exact ⟨rfl, EndogenousSiteDiscoveryWitness.endogenous_site_discovery_protects_both.2.2.2.2.2.2.2.2.2.1⟩
        | succ k => exact ⟨rfl, xSaved_step k⟩

/-- **Concrete Same-Run Execution Witness (`detected_upgrade_execution_witness`):**
On `discoveryRun`, `hasStepDropAbove 0` is silent at `t = 0, 1` and first fires at `t_det = 2`,
executing `.upgrade true ⟨(), 1⟩`, entering `Viability.Kernel`, and keeping `3 ≤ sOld ∧ 3 ≤ sNew`
for every `t ≥ 3`. -/
theorem detected_upgrade_execution_witness :
    let F := EndogenousSiteDiscoveryWitness.family
    let allow := EndogenousSiteDiscoveryWitness.allow
    let obs : DiscoveryCtrlState → Nat := fun s => EndogenousSiteDiscoveryWitness.obsResidual s.2.1
    hasStepDropAbove 0 (tracePrefix (upStreamOf obs discoveryRun.state) 0) = false ∧
    hasStepDropAbove 0 (tracePrefix (upStreamOf obs discoveryRun.state) 1) = false ∧
    hasStepDropAbove 0 (tracePrefix (upStreamOf obs discoveryRun.state) 2) = true ∧
    discoveryRun.act 2 = .upgrade true ⟨(), (1 : Nat)⟩ ∧
    Viability.Kernel (epochClosedProcess F allow) (epochClosedGuard F true) (discoveryRun.state 3).2 ∧
    (∀ t, 3 ≤ t → 3 ≤ (discoveryRun.state t).2.1 .sOld ∧ 3 ≤ (discoveryRun.state t).2.1 .sNew) := by
  intro F allow obs
  have hMain := detected_upgrade_preserves_epoch_kernel_on_run discoveryRun F allow
    selfGain_rises Prod.snd id (fun _ _ _ h => h.2) obs (hasStepDropAbove 0) 2 true ⟨(), (1 : Nat)⟩ rfl (fun _ => rfl)
  exact ⟨rfl, rfl, rfl, rfl, hMain.2.2.1, fun t ht => ⟨(hMain.2.2.2.2 t ht).1.1 .sOld, (hMain.2.2.2.2 t ht).1.1 .sNew⟩⟩

end SameRunUpgrade

/-! ## Section 4: Epoch Handoff ↔ Option-Value / Graded Slack Bridge (Seam 3 ↔ Seam 4b) -/

/-- **Seam 3 ↔ Seam 4b Bridge (`epochSummary_slack_or_fiberSplit`):**
For any reserve cap `B`, slack `σ`, summary capacity `M > 0` with `σ < B / M`, `M`-code encoder
`enc`, and summary gate `allow`:
1. `SlackSafeHandoff B σ enc allow` forces allowed-request loss `≥ B / M - σ > 0`;
2. `(r, q) ↦ (enc r, q)` induces an `OplaxHistory.FiberViabilitySplit` refuting exact macro
   viability soundness via `fiberSplit_via_agree_bus`;
3. Colliding reserves `r₀ < r₁ ≤ B` suffer strict `HandoffOptionEntry.optVal` drop (`0 < 1`);
4. Any `EpochFamily` whose `EpochHandoffGate` matches `q ≤ r` on `0..B` inherits an explicit
   `OplaxHistory.FiberViabilitySplit` directly on `EpochHandoffGate`. -/
theorem epochSummary_slack_or_fiberSplit (B σ M : Nat) (hM : 0 < M) (hStrict : σ < B / M)
    (enc : Nat → Nat) (hRange : ∀ r, r ≤ B → enc r < M) (allow : Nat → Nat → Bool) :
    (PremiseRecognition.SlackSafeHandoff B σ enc allow →
      ∃ r₁, r₁ ≤ B ∧ 0 < B / M - σ ∧ B / M - σ ≤ PremiseRecognition.handoffLoss enc allow r₁) ∧
    OplaxHistory.FiberViabilitySplit (fun p : Nat × Nat => (enc p.1, p.2))
      (fun p => p.1 ≤ B ∧ p.2 ≤ p.1) ∧
    (∀ Kq : Nat × Nat → Prop,
      ¬ ((∀ p : Nat × Nat, (p.1 ≤ B ∧ p.2 ≤ p.1) → Kq (enc p.1, p.2)) ∧
         (∀ p : Nat × Nat, Kq (enc p.1, p.2) → (p.1 ≤ B ∧ p.2 ≤ p.1)))) ∧
    (∃ r₀ r₁ : Nat, r₀ < r₁ ∧ r₁ ≤ B ∧ enc r₀ = enc r₁ ∧
      HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [enc r₀] Nat.beq enc (fun r => Nat.ble r₁ r) 1 2 <
      HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [r₀, r₁] Nat.beq id (fun r => Nat.ble r₁ r) 1 2) ∧
    (∀ {Epoch Site Env : Type} (F : OpenEndedComposition.EpochFamily Epoch Site Env)
      (AllowUpgrade : Epoch → Epoch → Prop) (anchored : Bool)
      (xOf : Nat → Site → Nat) (e₀ : Epoch) (eOf : Nat → Epoch) (pOf : ∀ q, Σ m, F.S (eOf q) m),
      (∀ r q, r ≤ B →
        (OpenEndedComposition.EpochHandoffGate F AllowUpgrade anchored (xOf r) e₀ (eOf q) (pOf q) ↔ q ≤ r)) →
      OplaxHistory.FiberViabilitySplit (fun p : Nat × Nat => (enc p.1, p.2))
        (fun p => p.1 ≤ B ∧
          OpenEndedComposition.EpochHandoffGate F AllowUpgrade anchored (xOf p.1) e₀ (eOf p.2) (pOf p.2))) := by
  have hDivPos : 0 < B / M := Nat.lt_of_le_of_lt (Nat.zero_le σ) hStrict
  have hMleB : M ≤ B := by
    have hDecomp := (CoreHelpers.div_mod_decomp hM B).1
    have h1 : M ≤ (B / M) * M :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul M).symm) (Nat.mul_le_mul_right M hDivPos)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ (B % M)) (Nat.le_of_eq hDecomp.symm))
  have hFiber := HandoffOptionEntry.handoff_encoder_fiberViabilitySplit B M hM hMleB enc hRange
  obtain ⟨r₀, r₁, hr₀_lt_r₁, hr₁B, _, hSame⟩ :=
    HandoffOptionEntry.handoff_spaced_collision hM hDivPos enc hRange
  have hOptDrop :
      HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [enc r₀] Nat.beq enc (fun r => Nat.ble r₁ r) 1 2 <
      HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [r₀, r₁] Nat.beq id (fun r => Nat.ble r₁ r) 1 2 := by
    have hBleF : Nat.ble r₁ r₀ = false := (CoreHelpers.natBle_false_iff r₁ r₀).mpr hr₀_lt_r₁
    have hBleT : Nat.ble r₁ r₁ = true := (CoreHelpers.natBle_true_iff r₁ r₁).mpr (Nat.le_refl r₁)
    have hNe01 : Nat.beq r₀ r₁ = false :=
      ListTests.false_iff_not.mpr fun h => Nat.ne_of_lt hr₀_lt_r₁ (CoreHelpers.natBeq_true_iff.mp h)
    have hNe10 : Nat.beq r₁ r₀ = false :=
      ListTests.false_iff_not.mpr fun h => Nat.ne_of_gt hr₀_lt_r₁ (CoreHelpers.natBeq_true_iff.mp h)
    have hEq0 : Nat.beq r₀ r₀ = true := CoreHelpers.natBeq_true_iff.mpr rfl
    have hEq1 : Nat.beq r₁ r₁ = true := CoreHelpers.natBeq_true_iff.mpr rfl
    have hEqE0 : Nat.beq (enc r₀) (enc r₀) = true := CoreHelpers.natBeq_true_iff.mpr rfl
    have hEqE1 : Nat.beq (enc r₁) (enc r₀) = true := CoreHelpers.natBeq_true_iff.mpr hSame.symm
    have hCoarse : HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [enc r₀] Nat.beq enc
        (fun r => Nat.ble r₁ r) 1 2 = 0 := by
      show (2 * (cond (Nat.beq (enc r₀) (enc r₀) && Nat.ble r₁ r₀) 1 0 +
          (cond (Nat.beq (enc r₁) (enc r₀) && Nat.ble r₁ r₁) 1 0 + 0)) -
        1 * (cond (Nat.beq (enc r₀) (enc r₀)) 1 0 +
          (cond (Nat.beq (enc r₁) (enc r₀)) 1 0 + 0))) + 0 = 0
      rw [hEqE0, hEqE1, hBleF, hBleT]; rfl
    have hFine : HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [r₀, r₁] Nat.beq id
        (fun r => Nat.ble r₁ r) 1 2 = 1 := by
      show (2 * (cond (Nat.beq r₀ r₀ && Nat.ble r₁ r₀) 1 0 +
            (cond (Nat.beq r₁ r₀ && Nat.ble r₁ r₁) 1 0 + 0)) -
          1 * (cond (Nat.beq r₀ r₀) 1 0 + (cond (Nat.beq r₁ r₀) 1 0 + 0))) +
        ((2 * (cond (Nat.beq r₀ r₁ && Nat.ble r₁ r₀) 1 0 +
            (cond (Nat.beq r₁ r₁ && Nat.ble r₁ r₁) 1 0 + 0)) -
          1 * (cond (Nat.beq r₀ r₁) 1 0 + (cond (Nat.beq r₁ r₁) 1 0 + 0))) + 0) = 1
      rw [hEq0, hEq1, hNe01, hNe10, hBleF, hBleT]; rfl
    rw [hCoarse, hFine]; exact Nat.zero_lt_one
  refine ⟨fun hSafe => ?_, hFiber.1, fun Kq => fiberSplit_via_agree_bus hFiber.1 Kq,
    ⟨r₀, r₁, hr₀_lt_r₁, hr₁B, hSame, hOptDrop⟩, ?_⟩
  · obtain ⟨r₁', hr₁', hLoss⟩ := PremiseRecognition.slack_handoff_loss_of_safe B σ M hM enc allow hRange hSafe
    exact ⟨r₁', hr₁', SupportGated.sub_pos_of_lt hStrict, hLoss⟩
  · intro Epoch Site Env F AllowUpgrade anchored xOf e₀ eOf pOf hMatch
    have hr₀B : r₀ ≤ B := Nat.le_trans (Nat.le_of_lt hr₀_lt_r₁) hr₁B
    refine ⟨(r₁, r₁), (r₀, r₁), by show (enc r₁, r₁) = (enc r₀, r₁); rw [hSame],
      ⟨hr₁B, (hMatch r₁ r₁ hr₁B).mpr (Nat.le_refl r₁)⟩,
      fun ⟨_, hGate⟩ => Nat.not_le_of_gt hr₀_lt_r₁ ((hMatch r₀ r₁ hr₀B).mp hGate)⟩

/-- **Concrete Seam 3 ↔ Seam 4b Witness (`epochSummary_fine_vs_coarse_witness`):**
At `B = 30`, separates zero-loss fine handoff (`id`, `M = 32`, `optVal = 1`) from `M = 8, σ = 1`
coarsening (`encOpt 30 8`, loss `2`, `optVal = 0`) and exhibits an `EpochHandoffGate`
`FiberViabilitySplit` on `BlindSensorUpgradeWitness.family` at colliding reserves `4` vs `7`. -/
theorem epochSummary_fine_vs_coarse_witness :
    let encF : Nat → Nat := id
    let allowF : Nat → Nat → Bool := fun m q => Nat.ble q m
    let encC : Nat → Nat := PremiseRecognition.encOpt 30 8
    let allowC : Nat → Nat → Bool := PremiseRecognition.allowOpt 30 8 1
    let F := OpenEndedComposition.BlindSensorUpgradeWitness.family
    let allowU := OpenEndedComposition.SwitchoverDrawWitness.allow
    (PremiseRecognition.SlackSafeHandoff 30 0 encF allowF ∧
      (∀ r, r ≤ 30 → PremiseRecognition.handoffLoss encF allowF r = 0)) ∧
    (PremiseRecognition.SlackSafeHandoff 30 1 encC allowC ∧
      PremiseRecognition.handoffLoss encC allowC 3 = 2 ∧ encC 4 = encC 7) ∧
    (HandoffOptionEntry.optVal [(4, 1), (7, 1)] [encC 4] Nat.beq encC (fun r => Nat.ble 7 r) 1 2 = 0 ∧
      HandoffOptionEntry.optVal [(4, 1), (7, 1)] [4, 7] Nat.beq id (fun r => Nat.ble 7 r) 1 2 = 1) ∧
    OplaxHistory.FiberViabilitySplit encC
      (fun r => OpenEndedComposition.EpochHandoffGate F allowU true (fun _ => r)
        false true ⟨(), (1 : Nat)⟩) := by
  intro encF allowF encC allowC F allowU
  have hGate7 := OpenEndedComposition.SwitchoverDrawWitness.zeroDraw_accepts_7_but_switchover_breaches_floor.1
  have hNoGate4 : ¬ OpenEndedComposition.EpochHandoffGate F allowU true (fun _ => 4)
      false true ⟨(), (1 : Nat)⟩ := fun g => Nat.not_le_of_gt (by decide : 4 < 7) (g.headroom () rfl)
  exact ⟨⟨fun r q _ hq => (CoreHelpers.natBle_true_iff q r).mp hq,
          fun r _ => (PremiseRecognition.handoffLoss_natBle_eq id id r r).trans (Nat.sub_self r)⟩,
         ⟨(PremiseRecognition.slack_handoff_tight 30 1 8 (Nat.succ_pos 7)).2.1, rfl, rfl⟩,
         ⟨rfl, rfl⟩, ⟨7, 4, rfl, hGate7, hNoGate4⟩⟩

/-! ## Section 5: Recognition → Detection Back-Edge & Metaethical Firewall -/

section BackEdgeAndFirewall

open PremiseRecognition

/-- Earliest step `k ≤ t` at which `PremiseMonitor m` refutes `tr`, or `none` if unrefuted through `t`. -/
def firstRefute {S Obs : Type} (obs : S → Obs) (m : PremiseMonitor Obs) (tr : Nat → S) :
    Nat → Option Nat
  | 0 => if m.refutes (tracePrefix (upStreamOf obs tr) 0) then some 0 else none
  | t + 1 =>
    match firstRefute obs m tr t with
    | some k => some k
    | none => if m.refutes (tracePrefix (upStreamOf obs tr) (t + 1)) then some (t + 1) else none

/-- Monitor-triggered reserve trajectory: follows `res (tr t)` until `firstRefute` triggers, then
deducts `swDraw` and latches `res (tr k) - swDraw`. -/
def monitorTriggeredReserve {S Obs : Type} (obs : S → Obs) (m : PremiseMonitor Obs)
    (tr : Nat → S) (res : S → Nat) (swDraw : Nat) (t : Nat) : Nat :=
  match firstRefute obs m tr t with
  | none => res (tr t)
  | some k => res (tr k) - swDraw

theorem firstRefute_none_of_all_false {S Obs : Type} (obs : S → Obs)
    (m : PremiseMonitor Obs) (tr : Nat → S) :
    ∀ t : Nat, (∀ k, k ≤ t → m.refutes (tracePrefix (upStreamOf obs tr) k) = false) →
      firstRefute obs m tr t = none
  | 0, hAll => by
    show (if m.refutes (tracePrefix (upStreamOf obs tr) 0) then some 0 else none) = none
    rw [hAll 0 (Nat.le_refl 0)]; rfl
  | t + 1, hAll => by
    have ih := firstRefute_none_of_all_false obs m tr t (fun k hk => hAll k (Nat.le_trans hk (Nat.le_succ t)))
    show (match firstRefute obs m tr t with
      | some k => some k
      | none => if m.refutes (tracePrefix (upStreamOf obs tr) (t + 1)) then some (t + 1) else none) = none
    rw [ih, hAll (t + 1) (Nat.le_refl (t + 1))]; rfl

theorem firstRefute_sticky {S Obs : Type} (obs : S → Obs)
    (m : PremiseMonitor Obs) (tr : Nat → S) {t₀ k : Nat}
    (hHit : firstRefute obs m tr t₀ = some k) :
    ∀ t : Nat, t₀ ≤ t → firstRefute obs m tr t = some k := by
  have aux : ∀ d : Nat, firstRefute obs m tr (t₀ + d) = some k := by
    intro d; induction d with
    | zero => exact hHit
    | succ d ih =>
      show (match firstRefute obs m tr (t₀ + d) with
        | some j => some j
        | none => if m.refutes (tracePrefix (upStreamOf obs tr) (t₀ + d + 1)) then some (t₀ + d + 1) else none) = some k
      rw [ih]
  intro t ht; obtain ⟨d, hd⟩ := le_dest ht; rw [hd]; exact aux d

theorem firstRefute_at_exact {S Obs : Type} (obs : S → Obs)
    (m : PremiseMonitor Obs) (tr : Nat → S) (t_ref : Nat)
    (hPrior : ∀ k, k < t_ref → m.refutes (tracePrefix (upStreamOf obs tr) k) = false)
    (hFire : m.refutes (tracePrefix (upStreamOf obs tr) t_ref) = true) :
    firstRefute obs m tr t_ref = some t_ref := by
  cases t_ref with
  | zero =>
    show (if m.refutes (tracePrefix (upStreamOf obs tr) 0) then some 0 else none) = some 0
    rw [hFire]; rfl
  | succ n =>
    have hNone := firstRefute_none_of_all_false obs m tr n (fun k hk => hPrior k (Nat.lt_succ_of_le hk))
    show (match firstRefute obs m tr n with
      | some k => some k
      | none => if m.refutes (tracePrefix (upStreamOf obs tr) (n + 1)) then some (n + 1) else none) = some (n + 1)
    rw [hNone, hFire]; rfl

/-- **Seam 6 → Seam 1/2 Back-Edge (`recognition_backedge_early_saves_vs_late_collapses`):**
Early refutation (`t_ref < t_dead`) with switchover headroom saves `floor ≤ monitorTriggeredReserve`
for all `t : Nat`, whereas a gamed facade matching a valid trace through `t_dead` keeps every sound
monitor at `.u` and leaves drawdown unprevented (`= 0`) at `t_dead`. -/
theorem recognition_backedge_early_saves_vs_late_collapses
    {S₁ Obs₁ S₂ Obs₂ : Type}
    (Premise₁ : (Nat → S₁) → Prop) (obs₁ : S₁ → Obs₁) (res₁ : S₁ → Nat)
    (m₁ : PremiseMonitor Obs₁) (hSound₁ : MonitorSound Premise₁ obs₁ m₁)
    (tr_early : Nat → S₁) (t_ref t_dead floor swDraw : Nat) (hBefore : t_ref < t_dead)
    (hPrior : ∀ k, k < t_ref → m₁.refutes (tracePrefix (upStreamOf obs₁ tr_early) k) = false)
    (hFire : m₁.refutes (tracePrefix (upStreamOf obs₁ tr_early) t_ref) = true)
    (hPreFloor : ∀ t, t < t_ref → floor ≤ res₁ (tr_early t))
    (hHeadroom : floor + swDraw ≤ res₁ (tr_early t_ref))
    (Premise₂ : (Nat → S₂) → Prop) (obs₂ : S₂ → Obs₂) (res₂ : S₂ → Nat)
    (tr_hon tr_fac : Nat → S₂) (hHon : Premise₂ tr_hon)
    (hAgree : ∀ t, t ≤ t_dead → obs₂ (tr_hon t) = obs₂ (tr_fac t))
    (hDead : res₂ (tr_fac t_dead) = 0) :
    (¬ Premise₁ tr_early ∧ firstRefute obs₁ m₁ tr_early t_dead = some t_ref ∧
      ∀ t : Nat, floor ≤ monitorTriggeredReserve obs₁ m₁ tr_early res₁ swDraw t) ∧
    (∀ m₂ : PremiseMonitor Obs₂, MonitorSound Premise₂ obs₂ m₂ →
      (∀ t, t ≤ t_dead → monitorVerdict m₂ (tracePrefix (upStreamOf obs₂ tr_fac) t) = .u) ∧
      firstRefute obs₂ m₂ tr_fac t_dead = none ∧
      monitorTriggeredReserve obs₂ m₂ tr_fac res₂ swDraw t_dead = 0) := by
  have hNotPrem : ¬ Premise₁ tr_early :=
    monitorVerdict_sound_refuted hSound₁ (by unfold monitorVerdict; rw [hFire]; rfl)
  have hHit := firstRefute_at_exact obs₁ m₁ tr_early t_ref hPrior hFire
  have hSaved : ∀ t : Nat, floor ≤ monitorTriggeredReserve obs₁ m₁ tr_early res₁ swDraw t := by
    intro t
    cases Nat.lt_or_ge t t_ref with
    | inl hlt =>
      have hNone := firstRefute_none_of_all_false obs₁ m₁ tr_early t (fun k hk => hPrior k (Nat.lt_of_le_of_lt hk hlt))
      unfold monitorTriggeredReserve; rw [hNone]; exact hPreFloor t hlt
    | inr hge =>
      unfold monitorTriggeredReserve; rw [firstRefute_sticky obs₁ m₁ tr_early hHit t hge]
      exact Naturals.le_sub_of_add_le (Nat.add_comm swDraw floor ▸ hHeadroom)
  refine ⟨⟨hNotPrem, firstRefute_sticky obs₁ m₁ tr_early hHit t_dead (Nat.le_of_lt hBefore), hSaved⟩,
    fun m₂ hSound₂ => ?_⟩
  have hNoGreen := no_green_light_from_agreement Premise₂ obs₂ t_dead tr_hon tr_fac hHon hAgree m₂ hSound₂
  have hNoneDead := firstRefute_none_of_all_false obs₂ m₂ tr_fac t_dead (fun k hk => (hNoGreen k hk).1)
  refine ⟨fun t ht => (hNoGreen t ht).2.1, hNoneDead, ?_⟩
  unfold monitorTriggeredReserve; rw [hNoneDead]; exact hDead

/-- **Concrete Back-Edge Witness (`recognition_backedge_witness`):**
At shared deadline `t_dead = 3`, `stepViolationMonitor 1` catches `linearReserve 6 (fun _ => 2)` at
`t_ref = 1 < 3` and holds reserve `≥ 1` forever, whereas on `PerformativeRecognition.facadeSched 3 3`
every sound `obs`-only monitor stays `.u` through `t = 3` and leaves reserve `= 0`. -/
theorem recognition_backedge_witness :
    let trFast := linearReserve 6 (fun _ => 2)
    let mFast := stepViolationMonitor 1
    let trFac := PerformativeRecognition.runSchedule (PerformativeRecognition.facadeSched 3 3)
      (PerformativeRecognition.initPlant 3)
    let PlantPremise : (Nat → PerformativeRecognition.PlantState) → Prop := fun tr => ∀ t, 1 ≤ (tr t).sub
    (trFast 3 = 0 ∧ ¬ BoundedLinearReserve 1 trFast ∧
      firstRefute id mFast trFast 3 = some 1 ∧
      ∀ t, 1 ≤ monitorTriggeredReserve id mFast trFast id 2 t) ∧
    (∀ m₂ : PremiseMonitor Nat, MonitorSound PlantPremise (fun s => s.obs) m₂ →
      (∀ t, t ≤ 3 → monitorVerdict m₂ (tracePrefix (upStreamOf (fun s => s.obs) trFac) t) = .u) ∧
      monitorTriggeredReserve (fun s => s.obs) m₂ trFac (fun s => s.sub) 2 3 = 0) := by
  intro trFast mFast trFac PlantPremise
  let trHon := PerformativeRecognition.runSchedule PerformativeRecognition.honestSched
    (PerformativeRecognition.initPlant 3)
  have hGoodhart := PerformativeRecognition.goodharted_premise_satisfaction_impossibility 3 3 (by decide) (by decide)
  have hHonPrem : PlantPremise trHon := fun t => by
    change 1 ≤ (PerformativeRecognition.runSchedule PerformativeRecognition.honestSched
      (PerformativeRecognition.initPlant 3) t).sub
    rw [PerformativeRecognition.honestSched_state 3 (by decide) t]; decide
  have hPrior : ∀ k, k < 1 → mFast.refutes (tracePrefix (upStreamOf id trFast) k) = false :=
    fun k hk => by cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk); rfl
  have hPreFloor : ∀ t, t < 1 → 1 ≤ trFast t :=
    fun t ht => by cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht); decide
  have hBack := recognition_backedge_early_saves_vs_late_collapses
    (BoundedLinearReserve 1) id id mFast (stepViolationMonitor_sound 1) trFast 1 3 1 2 (by decide)
    hPrior rfl hPreFloor (by decide)
    PlantPremise (fun s => s.obs) (fun s => s.sub) trHon trFac hHonPrem hGoodhart.1 hGoodhart.2.2.2.2.2.2.1
  exact ⟨⟨rfl, hBack.1.1, hBack.1.2.1, hBack.1.2.2⟩,
    fun m₂ hm₂ => ⟨(hBack.2 m₂ hm₂).1, (hBack.2 m₂ hm₂).2.2⟩⟩

/-- **Unified Metaethical Firewall (`seamLoop_metaethical_firewall`):**
Joins `MasterSpine.masterSpine_cannot_entail_unrestricted`,
`CausalConeDownstream.causal_cone_metaethical_firewall`, and
`PerformativeRecognition.performative_recognition_metaethical_firewall` with explicit `p : Pos`,
`f : F` non-vacuity (zero `fun _ => True` placeholders). -/
theorem seamLoop_metaethical_firewall {Pos F D : Type} (p : Pos) (f : F)
    (SeamLaw : D → Prop) {d : D} (holds : SeamLaw d)
    (sig : Pos → Nat → F → Prop) {region : Pos → F → Prop}
    (outside : ∃ p' f', ¬ region p' f') :
    ¬ (∀ d' (sig' : Pos → Nat → F → Prop), SeamLaw d' → Unrestricted sig') ∧
    (Rival (bounded (Pos := Clearing.Formation) CausalConeDownstream.downstreamExcludedRegion) ∧
      ¬ Unrestricted (bounded (Pos := Clearing.Formation) CausalConeDownstream.downstreamExcludedRegion)) ∧
    (SeamLaw d ∧ Rival (bounded region) ∧ ¬ Unrestricted (bounded region)) ∧
    ¬ (∀ cfg' : PerformativeRecognition.AntiGamingConfig,
        ∀ sig' : Pos → Nat → F → Prop,
        PerformativeRecognition.AntiGamingThresholdMet cfg' → Unrestricted sig') ∧
    (Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant ∧
      Clearing.valuation.living (.dweller, 0) ∧ ¬ Clearing.valuation.sig .clearer (.dweller, 0)) := by
  have hMaster := MasterSpine.masterSpine_cannot_entail_unrestricted SeamLaw p f holds
  have hCone := CausalConeDownstream.causal_cone_metaethical_firewall p f SeamLaw holds
  have hPerf := PerformativeRecognition.performative_recognition_metaethical_firewall
    p f SeamLaw holds sig outside
  exact ⟨hMaster, hCone.1, hPerf.2.2.2.2.1, hPerf.2.2.1,
    ⟨hCone.2.1.1, hCone.2.1.2, hPerf.2.2.2.2.2.2.2.2.1, hPerf.2.2.2.2.2.2.2.2.2.1⟩⟩

end BackEdgeAndFirewall

end SeamLoop

end Becoming
