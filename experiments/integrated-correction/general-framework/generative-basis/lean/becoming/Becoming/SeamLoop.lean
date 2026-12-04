import Becoming.OpenEndedComposition
import Becoming.HandoffOptionEntry
import Becoming.CausalConeDownstream
import Becoming.PremiseRecognition
import Becoming.PerformativeRecognition
import Becoming.Horizon
import Becoming.PacedStock
import Becoming.LegacyPrelude

/-!
# Cross-Seam Unification Loop (`Becoming.SeamLoop`)

Wave II Core Convergence, 25 November 2026. Terminal `L2` 0-axiom core module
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
   `OpenEndedComposition.epochClosedProcess` via `RelSpan.mapTrace`; `detected_upgrade_execution_witness`
   instantiates a parametric detector-branched controller (`detectCtrlAct` genuinely branching on
   `detect hist`) over `EndogenousSiteDiscoveryWitness`, contrasting `obsResidual` (upgrades at `t = 2`,
   enters `Viability.Kernel`, keeps `3 ≤ sOld ∧ 3 ≤ sNew` forever) against `obsSilent` (never fires
   through `t = 6`, breaches `.sNew = 1 < 3` at `t = 7`).
4. **Section 4 — Epoch Handoff ↔ Option-Value / Graded Slack Bridge (Seam 3 ↔ Seam 4b):**
   `epochSummary_slack_or_fiberSplit` joins `EpochHandoffGate`, `SlackSafeHandoff`,
   `HandoffOptionEntry.optVal`, and `OplaxHistory.FiberViabilitySplit`;
   `epochSummary_fine_vs_coarse_witness` directly instantiates `epochSummary_slack_or_fiberSplit`
   on `OpenEndedComposition.UnboundedAscendingEpochsWitness.family` (`EpochHandoffGate ↔ q ≤ r` on
   `0..30`, separating zero-loss fine handoff from `M = 8, σ = 1` coarsening).
5. **Section 5 — Recognition → Detection Back-Edge & Metaethical Firewall (Seam 6 → Seam 1/2 + Tier D):**
   `monitorControlledOrbit` runs ONE closed-loop plant stepping via `drainStep` while the monitor
   returns `.u`, executing `switchStep` upon refutation, and stepping via `safeStep` thereafter;
   `recognition_backedge_early_saves_vs_late_collapses` and `recognition_backedge_witness` prove on
   the same `PerformativeRecognition.PlantState` plant that early reserve-monitor refutation saves
   the actual closed-loop orbit eternally whereas any sound `obs`-only monitor stays `.u` through
   `t = 3` and lets the same closed-loop plant collapse to `sub = 0, alive = false`.
   `seamLoop_metaethical_firewall` joins the MasterSpine, CausalConeDownstream, and
   PerformativeRecognition firewalls on any inhabited dynamical `SeamLaw`.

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
  _root_.Becoming.agree_refutes_factorizing_cert hAgree hYes hNo cert hResp

/-- Specialization of `agree_refutes_factorizing_cert` to `OplaxHistory.FiberViabilitySplit`. -/
theorem fiberSplit_via_agree_bus {U V : Type} {chiMap : U → V} {K : U → Prop}
    (hSplit : OplaxHistory.FiberViabilitySplit chiMap K) (Kq : V → Prop) :
    ¬ ((∀ u, K u → Kq (chiMap u)) ∧ (∀ u, Kq (chiMap u) → K u)) :=
  OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq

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

/-- Inversion of an upgrade step in `OpenEndedComposition.switchoverEpochProcess`. -/
theorem switchoverStep_upgrade_inv {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop}
    {switchDraw : Epoch → Epoch → Site → Nat} {anchored : Bool}
    {st st' : F.State} {e' : Epoch} {p' : Σ m, F.S e' m}
    (h : (switchoverEpochProcess F AllowUpgrade switchDraw anchored).step st (.upgrade e' p') st') :
    st' = (switchoverReserve switchDraw st.2.1 e' st.1, ⟨e', p'⟩) ∧
      SwitchoverHandoffGate F AllowUpgrade switchDraw anchored st.1 st.2.1 e' p' := by
  cases h with
  | upgrade _ _ _ _ _ gate => exact ⟨rfl, gate⟩

/-- Inversion of an upgrade step in `OpenEndedComposition.epochProcess` (`switchDraw = 0`). -/
theorem epochStep_upgrade_inv {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop} {anchored : Bool}
    {st st' : F.State} {e' : Epoch} {p' : Σ m, F.S e' m}
    (h : (epochProcess F AllowUpgrade anchored).step st (.upgrade e' p') st') :
    st' = (st.1, ⟨e', p'⟩) ∧ EpochHandoffGate F AllowUpgrade anchored st.1 st.2.1 e' p' := by
  cases h with
  | upgrade _ _ _ _ _ gate => exact ⟨rfl, gate⟩

/-- Transport a `Trace` across zero-draw `switchoverEpochProcess` ↔ `epochProcess`. -/
theorem trace_zeroSwitchDraw_iff_epoch {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop} {anchored : Bool}
    {s₀ s₁ : F.State} {acts : List (EpochAct F)} :
    Trace (switchoverEpochProcess F AllowUpgrade (fun _ _ _ => 0) anchored) s₀ acts s₁ ↔
      Trace (epochProcess F AllowUpgrade anchored) s₀ acts s₁ :=
  ⟨Generative.trace_map (f := id) fun _ _ _ h =>
      (zeroSwitchDraw_step_iff_epochStep F AllowUpgrade anchored _ _ _).mp h,
   Generative.trace_map (f := id) fun _ _ _ h =>
      (zeroSwitchDraw_step_iff_epochStep F AllowUpgrade anchored _ _ _).mpr h⟩

/-- Transport `Reach` across zero-draw `switchoverEpochProcess` ↔ `epochProcess`. -/
theorem reach_zeroSwitchDraw_iff_epoch {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop} {anchored : Bool}
    {s₀ s₁ : F.State} :
    Reach (switchoverEpochProcess F AllowUpgrade (fun _ _ _ => 0) anchored) s₀ s₁ ↔
      Reach (epochProcess F AllowUpgrade anchored) s₀ s₁ :=
  ⟨fun ⟨as, htr⟩ => ⟨as, trace_zeroSwitchDraw_iff_epoch.mp htr⟩,
   fun ⟨as, htr⟩ => ⟨as, trace_zeroSwitchDraw_iff_epoch.mpr htr⟩⟩

/-- **Proved-Once Switchover Same-Run Upgrade Bridge (`detected_upgrade_preserves_switchover_kernel_on_run`):**
Transports an actual controller run `r : Run Ctrl` into `switchoverClosedProcess` via `RelSpan.mapTrace`:
a timely detected upgrade executing through `SwitchoverHandoffGate` at `t_det` deducts `switchDraw` on
the actual run, enters `Viability.Kernel` for `epochClosedGuard F e_next` at `t_det + 1`, and preserves
target floors and `AnchorStep` for all `t ≥ t_det + 1`. -/
theorem detected_upgrade_preserves_switchover_kernel_on_run
    {S A Obs Epoch Site Env : Type} {Ctrl : Process S A} (r : Run Ctrl)
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (switchDraw : Epoch → Epoch → Site → Nat)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (π : S → F.State) (φ : A → EpochAct F)
    (hStep : ∀ x a y, Ctrl.step x a y →
      (switchoverClosedProcess F AllowUpgrade switchDraw).step (π x) (φ a) (π y))
    (obs : S → Obs) (detect : List Obs → Bool)
    (t_det : Nat) (e_next : Epoch) (p_next : Σ m, F.S e_next m)
    (hFired : detect (tracePrefix (upStreamOf obs r.state) t_det) = true)
    (hTrigger : detect (tracePrefix (upStreamOf obs r.state) t_det) = true →
      φ (r.act t_det) = .upgrade e_next p_next) :
    Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state 0)) ((r.window 0 t_det).map φ) (π (r.state t_det)) ∧
    F.AnchorStep (π (r.state t_det)).2.1 e_next ∧
    Viability.Kernel (switchoverClosedProcess F AllowUpgrade switchDraw)
      (epochClosedGuard F e_next) (π (r.state (t_det + 1))) ∧
    (∀ k : Nat, Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state (t_det + 1))) ((r.window (t_det + 1) k).map φ) (π (r.state (t_det + 1 + k)))) ∧
    (∀ t : Nat, t_det + 1 ≤ t →
      epochClosedGuard F e_next (π (r.state t)) ∧ F.AnchorStep e_next (π (r.state t)).2.1) := by
  have hPreTrace : Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state 0)) ((r.window 0 t_det).map φ) (π (r.state t_det)) := by
    have h0 := RelSpan.mapTrace (r.window_trace t_det 0) hStep
    rw [Nat.zero_add] at h0; exact h0
  obtain ⟨hNextEq, gate⟩ := switchoverStep_upgrade_inv ((hTrigger hFired) ▸ hStep _ _ _ (r.step t_det))
  have hPostTrace : ∀ k : Nat, Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state (t_det + 1))) ((r.window (t_det + 1) k).map φ) (π (r.state (t_det + 1 + k))) :=
    fun k => RelSpan.mapTrace (r.window_trace k (t_det + 1)) hStep
  have hKern0 := switchoverChain_viability_kernel_on_K F AllowUpgrade switchDraw e_next p_next
    (switchoverReserve switchDraw (π (r.state t_det)).2.1 e_next (π (r.state t_det)).1)
    G_rises gate.cert gate.in_K gate.headroom_after
  have hKern : Viability.Kernel (switchoverClosedProcess F AllowUpgrade switchDraw)
      (epochClosedGuard F e_next) (π (r.state (t_det + 1))) := hNextEq.symm ▸ hKern0
  refine ⟨hPreTrace, gate.anchor rfl, hKern, hPostTrace, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := le_dest ht
  have hReach : Reach (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state (t_det + 1))) (π (r.state t)) :=
    ⟨(r.window (t_det + 1) k).map φ, hk ▸ hPostTrace k⟩
  exact ⟨hKern _ hReach,
    switchoverChain_anchor_never_weakened F AllowUpgrade switchDraw e_next p_next
      (switchoverReserve switchDraw (π (r.state t_det)).2.1 e_next (π (r.state t_det)).1)
      G_rises gate.cert gate.in_K gate.headroom_after _ (hNextEq ▸ hReach)⟩

/-- **Seam 2 → Seam 3 Same-Run Bridge (`detected_upgrade_preserves_epoch_kernel_on_run`):**
Zero-draw (`switchDraw = 0`) specialization of `detected_upgrade_preserves_switchover_kernel_on_run`. -/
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
  have hSw := detected_upgrade_preserves_switchover_kernel_on_run r F AllowUpgrade (fun _ _ _ => 0)
    G_rises π φ (fun x a y h => (zeroSwitchDraw_step_iff_epochStep F AllowUpgrade true _ _ _).mpr (hStep x a y h))
    obs detect t_det e_next p_next hFired hTrigger
  exact ⟨trace_zeroSwitchDraw_iff_epoch.mp hSw.1, hSw.2.1,
    fun st hr => hSw.2.2.1 st (reach_zeroSwitchDraw_iff_epoch.mpr hr),
    fun k => trace_zeroSwitchDraw_iff_epoch.mp (hSw.2.2.2.1 k), hSw.2.2.2.2⟩

/-- Helper: `steps 0 (t + 2) = steps 0 (t + 1) ++ [t + 1]`, giving `tracePrefix f (t + 1) = tracePrefix f t ++ [f (t + 1)]`. -/
theorem steps_append_last : ∀ s n : Nat, steps s (n + 1) = steps s n ++ [s + n]
  | s, 0 => by show [s] = [] ++ [s + 0]; rw [Nat.add_zero]; rfl
  | s, n + 1 => by
    show s :: steps (s + 1) (n + 1) = (s :: steps (s + 1) n) ++ [s + (n + 1)]
    rw [steps_append_last (s + 1) n]
    have hEq : s + 1 + n = s + (n + 1) := (Nat.add_right_comm s 1 n).trans (Nat.add_assoc s n 1)
    rw [hEq]; rfl

theorem list_map_append {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (list_map_append f xs ys)

theorem tracePrefix_succ {Obs : Type} (f : Nat → Obs) (t : Nat) :
    tracePrefix f (t + 1) = tracePrefix f t ++ [f (t + 1)] := by
  unfold tracePrefix
  rw [steps_append_last 0 (t + 1), list_map_append, Nat.zero_add]
  rfl

/-- Detector-driven controller state: observed scalar history paired with epoch state. -/
abbrev DetectCtrlState := List Nat × EndogenousSiteDiscoveryWitness.family.State

/-- Detector-branched action law: genuinely branches on `detect cs.1` when in epoch `false`. -/
def detectCtrlAct (detect : List Nat → Bool) (cs : DetectCtrlState) :
    EpochAct EndogenousSiteDiscoveryWitness.family :=
  match cs.2.2.1 with
  | false => if detect cs.1 then .upgrade true ⟨(), (1 : Nat)⟩ else .intra () false () ()
  | true => .intra () true () ()

/-- Detector-branched transition map: upgrades iff `e = false` and `detect cs.1 = true`, otherwise
steps via `polyClosedStep` in the current epoch, appending the new readout to history. -/
def detectCtrlStep (readout : (EndogenousSiteDiscoveryWitness.Site2 → Nat) → Nat)
    (detect : List Nat → Bool) (cs : DetectCtrlState) : DetectCtrlState :=
  let F := EndogenousSiteDiscoveryWitness.family
  match cs.2 with
  | (x, ⟨false, p⟩) =>
    if detect cs.1 then (cs.1 ++ [readout x], (x, ⟨true, ⟨(), (1 : Nat)⟩⟩))
    else
      let nxt := PolyComposition.polyClosedStep (F.C false) (F.route false) (F.obs false)
        (F.channel false) F.G F.envDraw (x, p) ((), ())
      (cs.1 ++ [readout nxt.1], (nxt.1, ⟨false, nxt.2⟩))
  | (x, ⟨true, p⟩) =>
    let nxt := PolyComposition.polyClosedStep (F.C true) (F.route true) (F.obs true)
      (F.channel true) F.G F.envDraw (x, p) ((), ())
    (cs.1 ++ [readout nxt.1], (nxt.1, ⟨true, nxt.2⟩))

/-- Parametric closed-loop orbit of the detector-branched controller from `EndogenousSiteDiscoveryWitness.x₀`. -/
def detectCtrlOrbit (readout : (EndogenousSiteDiscoveryWitness.Site2 → Nat) → Nat)
    (detect : List Nat → Bool) : Nat → DetectCtrlState
  | 0 => ([readout EndogenousSiteDiscoveryWitness.x₀],
      (EndogenousSiteDiscoveryWitness.x₀, ⟨false, ⟨(), (1 : Nat)⟩⟩))
  | t + 1 => detectCtrlStep readout detect (detectCtrlOrbit readout detect t)

theorem detectCtrlOrbit_hist (readout : (EndogenousSiteDiscoveryWitness.Site2 → Nat) → Nat)
    (detect : List Nat → Bool) :
    ∀ t : Nat,
      (detectCtrlOrbit readout detect t).1 =
        tracePrefix (upStreamOf (fun cs : DetectCtrlState => readout cs.2.1)
          (detectCtrlOrbit readout detect)) t
  | 0 => rfl
  | t + 1 => by
    have ih := detectCtrlOrbit_hist readout detect t
    rw [tracePrefix_succ]
    have hStepHist : ∀ cs : DetectCtrlState,
        (detectCtrlStep readout detect cs).1 = cs.1 ++ [readout (detectCtrlStep readout detect cs).2.1] := by
      intro ⟨h, ⟨x, ⟨e, p⟩⟩⟩
      cases e with
      | true => rfl
      | false => unfold detectCtrlStep; dsimp only; cases detect h <;> rfl
    show (detectCtrlStep readout detect (detectCtrlOrbit readout detect t)).1 = _
    rw [hStepHist, ih]; rfl

/-- Controller `Process` whose transitions carry the detector-branched action and match
`epochClosedProcess EndogenousSiteDiscoveryWitness.family`. -/
def detectCtrlProc (readout : (EndogenousSiteDiscoveryWitness.Site2 → Nat) → Nat)
    (detect : List Nat → Bool) :
    Process DetectCtrlState (EpochAct EndogenousSiteDiscoveryWitness.family) where
  step cs a cs' :=
    a = detectCtrlAct detect cs ∧
    cs' = detectCtrlStep readout detect cs ∧
    (epochClosedProcess EndogenousSiteDiscoveryWitness.family EndogenousSiteDiscoveryWitness.allow).step
      cs.2 a cs'.2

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

theorem residualOrbit_post :
    ∀ k : Nat,
      (detectCtrlOrbit EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0) (k + 3)).2 =
        (xSaved k, ⟨true, ⟨(), (1 : Nat)⟩⟩)
  | 0 => rfl
  | k + 1 => by
    have ih := residualOrbit_post k
    have hVals := xSaved_vals k
    have hObs : EndogenousSiteDiscoveryWitness.sensor true () (xSaved k) = false := by
      show (Nat.blt (xSaved k .sOld) 5 || Nat.blt (xSaved k .sNew) 5) = false
      rw [hVals.1, hVals.2]; rfl
    show (detectCtrlStep EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0)
        (detectCtrlOrbit EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0) (k + 3))).2 = _
    cases hSt : detectCtrlOrbit EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0) (k + 3) with
    | mk hist st =>
      rw [hSt] at ih
      dsimp only at ih
      subst ih
      show ((xSaved (k + 1), ⟨true, ⟨(), if EndogenousSiteDiscoveryWitness.sensor true () (xSaved k)
          then (0 : Nat) else (1 : Nat)⟩⟩) : EndogenousSiteDiscoveryWitness.family.State) = _
      rw [hObs]; rfl

/-- Actual closed-loop `Run` of the detector-branched controller under `obsResidual` and `hasStepDropAbove 0`. -/
def residualDetectRun :
    Run (detectCtrlProc EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0)) where
  state := detectCtrlOrbit EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0)
  act t := detectCtrlAct (hasStepDropAbove 0)
    (detectCtrlOrbit EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0) t)
  step t := by
    refine ⟨rfl, rfl, ?_⟩
    cases t with
    | zero => exact EndogenousSiteDiscoveryWitness.xDrain_step 0
    | succ t => cases t with
      | zero => exact EndogenousSiteDiscoveryWitness.xDrain_step 1
      | succ t => cases t with
        | zero => exact EndogenousSiteDiscoveryWitness.endogenous_site_discovery_protects_both.2.2.2.2.2.2.2.2.2.1
        | succ k =>
          have hCur := residualOrbit_post k
          have hNxt := residualOrbit_post (k + 1)
          have hAct : detectCtrlAct (hasStepDropAbove 0)
              (detectCtrlOrbit EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0) (k + 3)) =
              .intra () true () () := by
            unfold detectCtrlAct; rw [hCur]
          rw [hAct, hCur, hNxt]
          exact xSaved_step k

/-- **Concrete Detector-Branched Same-Run Execution Witness (`detected_upgrade_execution_witness`):**
Running the SAME detector-branched controller `detectCtrlOrbit` with `detect := hasStepDropAbove 0`:
1. Under `obsResidual`, `detect` is `false` at `t = 0, 1` and first fires at `t = 2`, causing
   `detectCtrlAct` to branch into `.upgrade true ⟨(), 1⟩` (derived genuinely from `detect`!),
   transporting via `detected_upgrade_preserves_epoch_kernel_on_run` into `Viability.Kernel` with
   `3 ≤ sOld ∧ 3 ≤ sNew` for all `t ≥ 3`;
2. Under `obsSilent`, the EXACT SAME controller stays `.intra` through `t = 6` in epoch `false`
   and reaches `.sNew = 1 < 3` at `t = 7` where `gate_rejects_infeasible_entry` blocks any valid
   gated upgrade (the raw transition function changes epoch only past that failed gate)! -/
theorem detected_upgrade_execution_witness :
    let F := EndogenousSiteDiscoveryWitness.family
    let allow := EndogenousSiteDiscoveryWitness.allow
    let obsR : DetectCtrlState → Nat := fun s => EndogenousSiteDiscoveryWitness.obsResidual s.2.1
    let silentOrb := detectCtrlOrbit EndogenousSiteDiscoveryWitness.obsSilent (hasStepDropAbove 0)
    hasStepDropAbove 0 (tracePrefix (upStreamOf obsR residualDetectRun.state) 0) = false ∧
    hasStepDropAbove 0 (tracePrefix (upStreamOf obsR residualDetectRun.state) 1) = false ∧
    hasStepDropAbove 0 (tracePrefix (upStreamOf obsR residualDetectRun.state) 2) = true ∧
    residualDetectRun.act 2 = .upgrade true ⟨(), (1 : Nat)⟩ ∧
    Viability.Kernel (epochClosedProcess F allow) (epochClosedGuard F true) (residualDetectRun.state 3).2 ∧
    (∀ t, 3 ≤ t → 3 ≤ (residualDetectRun.state t).2.1 .sOld ∧ 3 ≤ (residualDetectRun.state t).2.1 .sNew) ∧
    (∀ t, t ≤ 6 → detectCtrlAct (hasStepDropAbove 0) (silentOrb t) = .intra () false () ()) ∧
    (silentOrb 7).2.2.1 = false ∧
    (silentOrb 7).2.1 .sNew = 1 ∧
    (silentOrb 7).2.1 .sNew < EndogenousSiteDiscoveryWitness.critAt true .sNew := by
  intro F allow obsR silentOrb
  have hTrig : hasStepDropAbove 0 (tracePrefix (upStreamOf obsR residualDetectRun.state) 2) = true →
      residualDetectRun.act 2 = .upgrade true ⟨(), (1 : Nat)⟩ := by
    intro hF
    show detectCtrlAct (hasStepDropAbove 0) (residualDetectRun.state 2) = .upgrade true ⟨(), (1 : Nat)⟩
    have hHist := detectCtrlOrbit_hist EndogenousSiteDiscoveryWitness.obsResidual (hasStepDropAbove 0) 2
    have hEp : (residualDetectRun.state 2).2.2.1 = false := rfl
    unfold detectCtrlAct
    rw [hEp]
    dsimp only [residualDetectRun] at hF ⊢
    exact CoreHelpers.ite_pos' (hHist.symm ▸ hF)
  have hMain := detected_upgrade_preserves_epoch_kernel_on_run residualDetectRun F allow
    selfGain_rises Prod.snd id (fun _ _ _ h => h.2.2) obsR (hasStepDropAbove 0)
    2 true ⟨(), (1 : Nat)⟩ rfl hTrig
  have hSilentActs : ∀ t, t ≤ 6 → detectCtrlAct (hasStepDropAbove 0) (silentOrb t) = .intra () false () () := by
    intro t ht
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | n + 7 => exact absurd ht (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 6 < 7) (Nat.le_add_left 7 n)))
  exact ⟨rfl, rfl, rfl, hTrig rfl, hMain.2.2.1,
    fun t ht => ⟨(hMain.2.2.2.2 t ht).1.1 .sOld, (hMain.2.2.2.2 t ht).1.1 .sNew⟩,
    hSilentActs, rfl, rfl, by decide⟩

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

/-- Exact `EpochHandoffGate ↔ q ≤ r` characterization on `UnboundedAscendingEpochsWitness.family`
at reserve `4 + r` upgrading from epoch `0` into target epoch `q` (which requires `3 + (q + 1)`). -/
theorem ascendingFamily_gate_iff_le (r q : Nat) :
    OpenEndedComposition.EpochHandoffGate
      OpenEndedComposition.UnboundedAscendingEpochsWitness.family
      (fun _ _ => True) true (fun _ => 4 + r) 0 q ⟨(), (1 : Nat)⟩ ↔ q ≤ r := by
  constructor
  · intro g
    have hH : 3 + 1 * ((q + 1) + 0) ≤ 4 + r := g.headroom () rfl
    rw [Nat.add_zero, Nat.one_mul, Nat.add_comm q 1, ← Nat.add_assoc 3 1 q] at hH
    exact Naturals.le_of_add_le_add_left hH
  · intro hqr
    exact
      { allow := trivial
        anchor := fun _ => ⟨fun _ h => ⟨h, Nat.le_refl 3⟩, fun _ => Nat.le_refl 0, fun _ h => h⟩
        cert := OpenEndedComposition.UnboundedAscendingEpochsWitness.cert q
        total := OpenEndedComposition.UnboundedAscendingEpochsWitness.total q
        in_K := Nat.le_refl 1
        headroom := fun () _ => by
          show 3 + 1 * ((q + 1) + 0) ≤ 4 + r
          rw [Nat.add_zero, Nat.one_mul, Nat.add_comm q 1, ← Nat.add_assoc 3 1 q]
          exact Nat.add_le_add_left hqr 4 }

/-- **Concrete Seam 3 ↔ Seam 4b Witness (`epochSummary_fine_vs_coarse_witness`):**
Directly instantiates `epochSummary_slack_or_fiberSplit` on
`OpenEndedComposition.UnboundedAscendingEpochsWitness.family` at `B = 30, σ = 1, M = 8`
(`encOpt 30 8`, `allowOpt 30 8 1`), deriving `handoffLoss ≥ 2`, strict `optVal` drop, and an
`EpochHandoffGate` `FiberViabilitySplit` directly from the general theorem, contrasted against
the zero-loss fine handoff (`id`, `M = 32`, `optVal = 1`). -/
theorem epochSummary_fine_vs_coarse_witness :
    let encF : Nat → Nat := id
    let allowF : Nat → Nat → Bool := fun m q => Nat.ble q m
    let encC : Nat → Nat := PremiseRecognition.encOpt 30 8
    let allowC : Nat → Nat → Bool := PremiseRecognition.allowOpt 30 8 1
    let F := OpenEndedComposition.UnboundedAscendingEpochsWitness.family
    (PremiseRecognition.SlackSafeHandoff 30 0 encF allowF ∧
      (∀ r, r ≤ 30 → PremiseRecognition.handoffLoss encF allowF r = 0)) ∧
    (∃ r₁, r₁ ≤ 30 ∧ 0 < 2 ∧ 2 ≤ PremiseRecognition.handoffLoss encC allowC r₁) ∧
    (∃ r₀ r₁ : Nat, r₀ < r₁ ∧ r₁ ≤ 30 ∧ encC r₀ = encC r₁ ∧
      HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [encC r₀] Nat.beq encC (fun r => Nat.ble r₁ r) 1 2 <
      HandoffOptionEntry.optVal [(r₀, 1), (r₁, 1)] [r₀, r₁] Nat.beq id (fun r => Nat.ble r₁ r) 1 2) ∧
    OplaxHistory.FiberViabilitySplit (fun p : Nat × Nat => (encC p.1, p.2))
      (fun p => p.1 ≤ 30 ∧
        OpenEndedComposition.EpochHandoffGate F (fun _ _ => True) true
          (fun _ => 4 + p.1) 0 p.2 ⟨(), (1 : Nat)⟩) := by
  intro encF allowF encC allowC F
  have hTight := PremiseRecognition.slack_handoff_tight 30 1 8 (Nat.succ_pos 7)
  have hInst := epochSummary_slack_or_fiberSplit 30 1 8 (Nat.succ_pos 7) (by decide)
    encC hTight.1 allowC
  exact ⟨⟨fun r q _ hq => (CoreHelpers.natBle_true_iff q r).mp hq,
          fun r _ => (PremiseRecognition.handoffLoss_natBle_eq id id r r).trans (Nat.sub_self r)⟩,
         hInst.1 hTight.2.1,
         hInst.2.2.2.1,
         hInst.2.2.2.2 F (fun _ _ => True) true (fun r _ => 4 + r) 0 id (fun _ => ⟨(), (1 : Nat)⟩)
           (fun r q _ => ascendingFamily_gate_iff_le r q)⟩

/-! ## Section 5: Recognition → Detection Back-Edge & Metaethical Firewall -/

section BackEdgeAndFirewall

open PremiseRecognition

/-- Closed-loop plant dynamics: raw draining step, one-step switchover transition (deducting
switchover draw), safe post-switchover step, and reserve readout. -/
structure MonitorControlledPlant (S : Type) where
  res : S → Nat
  drainStep : Nat → S → S
  switchStep : S → S
  safeStep : S → S

/-- Unswitched raw draining orbit of `P` starting from `s₀`. -/
def rawDrainOrbit {S : Type} (P : MonitorControlledPlant S) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => P.drainStep t (rawDrainOrbit P s₀ t)

/-- Closed-loop state `(actualPlantState, switchedFlag, observedHistory)`. -/
abbrev LoopState (S Obs : Type) := S × Bool × List Obs

/-- Single closed-loop step driven by a `PremiseMonitor Obs` reading `obs : S → Obs`:
while `switched = false` and `m.refutes hist = false` (verdict `.u`), steps via `P.drainStep`;
upon `m.refutes hist = true` (verdict `.f`), executes `P.switchStep` and latches `switched = true`;
once `switched = true`, steps forever via `P.safeStep`. -/
def monitorLoopStep {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (t : Nat) (ls : LoopState S Obs) : LoopState S Obs :=
  if ls.2.1 then
    let s' := P.safeStep ls.1
    (s', true, ls.2.2 ++ [obs s'])
  else if m.refutes ls.2.2 then
    let s' := P.switchStep ls.1
    (s', true, ls.2.2 ++ [obs s'])
  else
    let s' := P.drainStep t ls.1
    (s', false, ls.2.2 ++ [obs s'])

/-- Actual closed-loop monitor-controlled orbit of `P` under `(obs, m)` from `s₀`. -/
def monitorControlledOrbit {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) : Nat → LoopState S Obs
  | 0 => (s₀, false, [obs s₀])
  | t + 1 => monitorLoopStep P obs m t (monitorControlledOrbit P obs m s₀ t)

theorem monitorControlledOrbit_before_refute {S Obs : Type} (P : MonitorControlledPlant S)
    (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S) :
    ∀ t : Nat,
      (∀ k, k < t → m.refutes (tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) k) = false) →
      monitorControlledOrbit P obs m s₀ t =
        (rawDrainOrbit P s₀ t, false, tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) t)
  | 0, _ => rfl
  | t + 1, hPrior => by
    have ih := monitorControlledOrbit_before_refute P obs m s₀ t
      (fun k hk => hPrior k (Nat.lt_succ_of_lt hk))
    have hFalse := hPrior t (Nat.lt_succ_self t)
    show monitorLoopStep P obs m t (monitorControlledOrbit P obs m s₀ t) = _
    rw [ih]
    unfold monitorLoopStep
    dsimp only
    rw [hFalse, tracePrefix_succ]
    rfl

theorem monitorControlledOrbit_post_safe {S Obs : Type} (P : MonitorControlledPlant S)
    (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S) (floor t₀ : Nat)
    (hSafePres : ∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s))
    (hSw : (monitorControlledOrbit P obs m s₀ t₀).2.1 = true)
    (hFloor : floor ≤ P.res (monitorControlledOrbit P obs m s₀ t₀).1) :
    ∀ d : Nat,
      (monitorControlledOrbit P obs m s₀ (t₀ + d)).2.1 = true ∧
      floor ≤ P.res (monitorControlledOrbit P obs m s₀ (t₀ + d)).1
  | 0 => ⟨hSw, hFloor⟩
  | d + 1 => by
    obtain ⟨hSwD, hFlD⟩ := monitorControlledOrbit_post_safe P obs m s₀ floor t₀ hSafePres hSw hFloor d
    show (monitorLoopStep P obs m (t₀ + d) (monitorControlledOrbit P obs m s₀ (t₀ + d))).2.1 = true ∧
      floor ≤ P.res (monitorLoopStep P obs m (t₀ + d) (monitorControlledOrbit P obs m s₀ (t₀ + d))).1
    unfold monitorLoopStep
    rw [hSwD]
    exact ⟨rfl, hSafePres _ hFlD⟩

/-- **Seam 6 → Seam 1/2 Closed-Loop Back-Edge (`recognition_backedge_early_saves_vs_late_collapses`):**
On ONE shared `MonitorControlledPlant P` starting from `s₀` (whose unswitched `rawDrainOrbit`
collapses at `t_dead`):
1. **Early refutation saves the actual orbit:** a sound monitor `(obs₁, m₁)` whose first refutation
   arrives at `t_ref < t_dead` (with switchover headroom `floor ≤ P.res (P.switchStep ...)` and
   `safeStep` preserving `floor`) genuinely switches `monitorControlledOrbit P obs₁ m₁ s₀` to
   `safeStep` at `t_ref + 1` and keeps `floor ≤ P.res (orbit t).1` for ALL `t : Nat`.
2. **Gamed / blind observation collapses the same closed-loop plant:** on any observation channel
   `obs₂` where `rawDrainOrbit P s₀` agrees through `t_dead` with a premise-satisfying run `tr_hon`,
   EVERY sound monitor `m₂` stays `.u` through `t_dead`, never switches (`switched = false`), and
   leaves the SAME closed-loop plant's actual orbit at `P.res (orbit t_dead).1 = 0`. -/
theorem recognition_backedge_early_saves_vs_late_collapses
    {S Obs₁ Obs₂ : Type} (P : MonitorControlledPlant S) (s₀ : S)
    (t_ref t_dead floor : Nat) (hBefore : t_ref < t_dead)
    (hSafePres : ∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s))
    (hRawDead : P.res (rawDrainOrbit P s₀ t_dead) = 0)
    -- Channel 1: timely sound refutation
    (Premise₁ : (Nat → S) → Prop) (obs₁ : S → Obs₁)
    (m₁ : PremiseMonitor Obs₁) (hSound₁ : MonitorSound Premise₁ obs₁ m₁)
    (hPrior : ∀ k, k < t_ref → m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) k) = false)
    (hFire : m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) t_ref) = true)
    (hPreFloor : ∀ t, t ≤ t_ref → floor ≤ P.res (rawDrainOrbit P s₀ t))
    (hSwitchHeadroom : floor ≤ P.res (P.switchStep (rawDrainOrbit P s₀ t_ref)))
    -- Channel 2: blind / gamed facade channel
    (Premise₂ : (Nat → S) → Prop) (obs₂ : S → Obs₂) (tr_hon : Nat → S)
    (hHon : Premise₂ tr_hon)
    (hAgree : ∀ t, t ≤ t_dead → obs₂ (tr_hon t) = obs₂ (rawDrainOrbit P s₀ t)) :
    (¬ Premise₁ (rawDrainOrbit P s₀) ∧
      (monitorControlledOrbit P obs₁ m₁ s₀ (t_ref + 1)).2.1 = true ∧
      (monitorControlledOrbit P obs₁ m₁ s₀ t_dead).2.1 = true ∧
      ∀ t : Nat, floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ t).1) ∧
    (∀ m₂ : PremiseMonitor Obs₂, MonitorSound Premise₂ obs₂ m₂ →
      (∀ t, t ≤ t_dead → monitorVerdict m₂ (tracePrefix (upStreamOf obs₂ (rawDrainOrbit P s₀)) t) = .u) ∧
      (monitorControlledOrbit P obs₂ m₂ s₀ t_dead).2.1 = false ∧
      P.res (monitorControlledOrbit P obs₂ m₂ s₀ t_dead).1 = 0) := by
  have hNotPrem : ¬ Premise₁ (rawDrainOrbit P s₀) :=
    monitorVerdict_sound_refuted hSound₁ (by unfold monitorVerdict; rw [hFire]; rfl)
  have hAtRef := monitorControlledOrbit_before_refute P obs₁ m₁ s₀ t_ref hPrior
  have hSwitchedAt :
      (monitorControlledOrbit P obs₁ m₁ s₀ (t_ref + 1)).2.1 = true ∧
      floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ (t_ref + 1)).1 := by
    show (monitorLoopStep P obs₁ m₁ t_ref (monitorControlledOrbit P obs₁ m₁ s₀ t_ref)).2.1 = true ∧
      floor ≤ P.res (monitorLoopStep P obs₁ m₁ t_ref (monitorControlledOrbit P obs₁ m₁ s₀ t_ref)).1
    rw [hAtRef]; unfold monitorLoopStep; dsimp only; rw [hFire]
    exact ⟨rfl, hSwitchHeadroom⟩
  have hPostAll := monitorControlledOrbit_post_safe P obs₁ m₁ s₀ floor (t_ref + 1)
    hSafePres hSwitchedAt.1 hSwitchedAt.2
  have hDeadSw : (monitorControlledOrbit P obs₁ m₁ s₀ t_dead).2.1 = true := by
    obtain ⟨d, hd⟩ := le_dest hBefore
    rw [hd]; exact (hPostAll d).1
  have hAllFloor : ∀ t : Nat, floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ t).1 := by
    intro t
    cases Nat.le_or_ge t t_ref with
    | inl hle =>
      have hBef := monitorControlledOrbit_before_refute P obs₁ m₁ s₀ t
        (fun k hk => hPrior k (Nat.lt_of_lt_of_le hk hle))
      rw [hBef]; exact hPreFloor t hle
    | inr hgt =>
      cases Nat.eq_or_lt_of_le hgt with
      | inl heq => rw [← heq, hAtRef]; exact hPreFloor t_ref (Nat.le_refl t_ref)
      | inr hstrict =>
        obtain ⟨d, hd⟩ := le_dest hstrict
        rw [hd]; exact (hPostAll d).2
  refine ⟨⟨hNotPrem, hSwitchedAt.1, hDeadSw, hAllFloor⟩, fun m₂ hSound₂ => ?_⟩
  have hNoGreen := no_green_light_from_agreement Premise₂ obs₂ t_dead tr_hon
    (rawDrainOrbit P s₀) hHon hAgree m₂ hSound₂
  have hBlindDead := monitorControlledOrbit_before_refute P obs₂ m₂ s₀ t_dead
    (fun k hk => (hNoGreen k (Nat.le_of_lt hk)).1)
  refine ⟨fun t ht => (hNoGreen t ht).2.1, ?_, ?_⟩
  · rw [hBlindDead]
  · rw [hBlindDead]; exact hRawDead

/-- Shared concrete `PerformativeRecognition.PlantState` closed-loop plant: drains `2` per step
while unrefuted, deducts switchover draw `2` on refutation, and holds reserve via `.keep` after. -/
def sharedFacadePlant : MonitorControlledPlant PerformativeRecognition.PlantState where
  res s := s.sub
  drainStep _ s := PerformativeRecognition.plantStep s (.drain 2)
  switchStep s := ⟨s.obs, s.sub - 2, Nat.blt 0 (s.sub - 2)⟩
  safeStep s := PerformativeRecognition.plantStep s .keep

/-- **Concrete Same-Plant Back-Edge Witness (`recognition_backedge_witness`):**
On ONE plant (`sharedFacadePlant`, `s₀ = initPlant 6`, `t_dead = 3`, `floor = 1`):
1. Under reserve-reading `stepViolationMonitor 1`, refutation fires at `t_ref = 1 < 3`, switching
   the actual closed-loop plant to `safeStep` so `1 ≤ sub` (and `plantGuard`) holds for ALL `t : Nat`;
2. Under ANY sound `obs`-only monitor (matching `PerformativeRecognition.honestSched` through `t = 3`,
   joined with `PerformativeRecognition.goodharted_premise_satisfaction_impossibility 3 3`), the
   EXACT SAME closed-loop plant never switches (`switched = false`) and collapses to `sub = 0` at `t = 3`. -/
theorem recognition_backedge_witness :
    let s₀ := PerformativeRecognition.initPlant 6
    let mFast := stepViolationMonitor 1
    let PlantPremise : (Nat → PerformativeRecognition.PlantState) → Prop := fun tr => ∀ t, 1 ≤ (tr t).sub
    ((rawDrainOrbit sharedFacadePlant s₀ 3).sub = 0 ∧
      (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ 2).2.1 = true ∧
      ∀ t, 1 ≤ (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ t).1.sub) ∧
    (∀ m₂ : PremiseMonitor Nat, MonitorSound PlantPremise (fun s => s.obs) m₂ →
      (∀ t, t ≤ 3 → monitorVerdict m₂
        (tracePrefix (upStreamOf (fun s => s.obs) (rawDrainOrbit sharedFacadePlant s₀)) t) = .u) ∧
      (monitorControlledOrbit sharedFacadePlant (fun s => s.obs) m₂ s₀ 3).2.1 = false ∧
      (monitorControlledOrbit sharedFacadePlant (fun s => s.obs) m₂ s₀ 3).1.sub = 0) ∧
    OplaxHistory.FiberViabilitySplit (PerformativeRecognition.obsPrefix 3) PerformativeRecognition.historyViable := by
  intro s₀ mFast PlantPremise
  let trHon := PerformativeRecognition.runSchedule PerformativeRecognition.honestSched s₀
  have hSafePres : ∀ s : PerformativeRecognition.PlantState,
      1 ≤ s.sub → 1 ≤ (sharedFacadePlant.safeStep s).sub := by
    intro s hs
    show 1 ≤ (if 1 ≤ s.sub then (⟨1, s.sub, true⟩ : PerformativeRecognition.PlantState) else ⟨0, 0, false⟩).sub
    rw [CoreHelpers.ite_pos' hs]; exact hs
  have hHonPrem : PlantPremise trHon := fun t => by
    change 1 ≤ (PerformativeRecognition.runSchedule PerformativeRecognition.honestSched
      (PerformativeRecognition.initPlant 6) t).sub
    rw [PerformativeRecognition.honestSched_state 6 (by decide) t]; decide
  have hAgreeObs : ∀ t, t ≤ 3 → (trHon t).obs = (rawDrainOrbit sharedFacadePlant s₀ t).obs := by
    intro t ht
    have hH : (trHon t).obs = 1 := by
      change (PerformativeRecognition.runSchedule PerformativeRecognition.honestSched
        (PerformativeRecognition.initPlant 6) t).obs = 1
      rw [PerformativeRecognition.honestSched_state 6 (by decide) t]
    rw [hH]
    match t with
    | 0 | 1 | 2 | 3 => rfl
    | n + 4 => exact absurd ht (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_left 4 n)))
  have hPrior : ∀ k, k < 1 →
      mFast.refutes (tracePrefix (upStreamOf (fun s => s.sub) (rawDrainOrbit sharedFacadePlant s₀)) k) = false :=
    fun k hk => by cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk); rfl
  have hPreFloor : ∀ t, t ≤ 1 → 1 ≤ (rawDrainOrbit sharedFacadePlant s₀ t).sub := by
    intro t ht
    match t with
    | 0 | 1 => decide
    | n + 2 => exact absurd ht (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 n)))
  have hSoundFast : MonitorSound (fun tr : Nat → PerformativeRecognition.PlantState =>
      BoundedLinearReserve 1 (fun t => (tr t).sub)) (fun s => s.sub) mFast :=
    fun tr T hb => stepViolationMonitor_sound 1 (fun t => (tr t).sub) T hb
  have hBack := recognition_backedge_early_saves_vs_late_collapses
    sharedFacadePlant s₀ 1 3 1 (by decide) hSafePres rfl
    (fun tr => BoundedLinearReserve 1 (fun t => (tr t).sub)) (fun s => s.sub) mFast hSoundFast
    hPrior rfl hPreFloor (by decide)
    PlantPremise (fun s => s.obs) trHon hHonPrem hAgreeObs
  exact ⟨⟨rfl, hBack.1.2.1, hBack.1.2.2.2⟩, hBack.2,
    (PerformativeRecognition.goodharted_premise_satisfaction_impossibility 3 3 (by decide) (by decide)).2.1⟩

/-- **Unified Metaethical Firewall (`seamLoop_metaethical_firewall`):**
Applies to any inhabited dynamical or structural seam invariant `SeamLaw : D → Prop` (such as
`epochClosedGuard` viability, `MonitorControlledPlant` survival, or `AntiGamingThresholdMet`),
passing explicit non-vacuity witnesses `p : Pos`, `f : F`, `region`, and `outside`, joining
`MasterSpine.masterSpine_cannot_entail_unrestricted`,
`CausalConeDownstream.causal_cone_metaethical_firewall`, and
`PerformativeRecognition.performative_recognition_metaethical_firewall`: no dynamical seam law
entails `Unrestricted` across all significance assignments, rival bounded significances excluding
downstream or out-of-region sites always remain admissible, and `Clearing.center_not_derived` holds.
(Note: in `recognition_backedge_witness` above, the early reserve-reading monitor tests the per-step
drop invariant `BoundedLinearReserve 1` while the blind `obs`-only monitor tests eternal viability
`PlantPremise`, and the final conjunct cites the `initPlant 3` `FiberViabilitySplit` witness.) -/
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
  have hMaster : ¬ (∀ d' (sig' : Pos → Nat → F → Prop), SeamLaw d' → Unrestricted sig') :=
    fun entails => dynamicsLaw_cannot_entail_unrestricted holds p f (fun d' h sig' => entails d' sig' h)
  have hCone := CausalConeDownstream.causal_cone_metaethical_firewall p f SeamLaw holds
  have hPerf := PerformativeRecognition.performative_recognition_metaethical_firewall
    p f SeamLaw holds sig outside
  exact ⟨hMaster, hCone.1, hPerf.2.2.2.2.1, hPerf.2.2.1,
    ⟨hCone.2.1.1, hCone.2.1.2, hPerf.2.2.2.2.2.2.2.2.1, hPerf.2.2.2.2.2.2.2.2.2.1⟩⟩

end BackEdgeAndFirewall

/-! ## Section 6: ThreePhasePlant Bridge (`section ThreePhaseBridge`, 27 November 2026) -/

section ThreePhaseBridge

open PremiseRecognition

/-- Autonomous step process over `(t, ls) : Nat × LoopState S Obs` for `MonitorControlledPlant`. -/
def monitorLoopProcess {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) : Generative.Process (Nat × LoopState S Obs) Unit :=
  Becoming.detProcess (fun st => (st.1 + 1, monitorLoopStep P obs m st.1 st.2))

def monitorLoopProcess_run {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) : Run (monitorLoopProcess P obs m) where
  state t := (t, monitorControlledOrbit P obs m s₀ t)
  act _ := ()
  step _ := rfl

theorem monitorControlledOrbit_switched_persists {S Obs : Type} (P : MonitorControlledPlant S)
    (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S) (t₀ : Nat)
    (hSw : (monitorControlledOrbit P obs m s₀ t₀).2.1 = true) :
    ∀ d : Nat, (monitorControlledOrbit P obs m s₀ (t₀ + d)).2.1 = true
  | 0 => hSw
  | d + 1 => by
    have ih := monitorControlledOrbit_switched_persists P obs m s₀ t₀ hSw d
    show (monitorLoopStep P obs m (t₀ + d) (monitorControlledOrbit P obs m s₀ (t₀ + d))).2.1 = true
    unfold monitorLoopStep
    rw [ih]
    rfl

def monitorToThreePhaseState {S Obs : Type} (P : MonitorControlledPlant S)
    (p : PacedStock.ThreePhaseParams) (holdEnabled : Bool)
    (st : Nat × LoopState S Obs) : PacedStock.ThreePhaseState :=
  match st.2.2.1 with
  | true => ⟨PacedStock.phaseSafe, 0, st.1, P.res st.2.1⟩
  | false =>
    ⟨match holdEnabled with
     | false => PacedStock.phaseGroove
     | true =>
       match st.1 with
       | 0 => PacedStock.phaseGroove
       | _ + 1 => PacedStock.phaseHold,
     p.lag - st.1, st.1, P.res st.2.1⟩

/-- **General `MonitorControlledPlant` → `ThreePhasePlant` Specialization:**
Any `MonitorControlledPlant P` whose monitor refutes at `t_ref` with `p.lag = t_ref + 1`, whose
pre-switch drain, switchover, and safe steps respect the `ThreePhaseParams` draws, and whose initial
reserve satisfies `threePhaseInv` enters `Viability.Kernel (monitorLoopProcess P obs m)` via
`PacedStock.threePhase_subsimulation_certificate` and preserves `p.floor ≤ P.res` for all `t`. -/
theorem monitorPlant_specializes_threePhase {S Obs : Type}
    (P : MonitorControlledPlant S) (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S)
    (p : PacedStock.ThreePhaseParams) (holdEnabled : Bool) (t_ref : Nat)
    (hLag : p.lag = t_ref + 1)
    (hSafe : p.dSafe ≤ p.renewSafe)
    (hPrior : ∀ k, k < t_ref → m.refutes (tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) k) = false)
    (hFire : m.refutes (tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) t_ref) = true)
    (hDrain0 : ∀ s, P.res s - p.dFast ≤ P.res (P.drainStep 0 s))
    (hDrainMid : ∀ t s, 0 < t → t < t_ref →
      (match holdEnabled with
       | false => P.res s - p.dFast
       | true => P.res s - p.dHold) ≤ P.res (P.drainStep t s))
    (hSwitch : ∀ s,
      (if holdEnabled && Nat.blt 0 t_ref then P.res s - (p.dHold + p.dGate)
       else P.res s - (p.dFast + p.dGate)) ≤ P.res (P.switchStep s))
    (hSafeBound : ∀ s, (P.res s + p.renewSafe) - p.dSafe ≤ P.res (P.safeStep s))
    (hHeadroom : p.floor + PacedStock.threePhaseRequired p holdEnabled
      (PacedStock.initThreePhaseState p (P.res s₀)) ≤ P.res s₀) :
    Viability.Kernel (monitorLoopProcess P obs m)
      (fun st => p.floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obs m s₀ 0) ∧
    (∀ t : Nat, p.floor ≤ P.res (monitorControlledOrbit P obs m s₀ t).1) := by
  let Side : Nat × LoopState S Obs → Prop :=
    fun st => st.2 = monitorControlledOrbit P obs m s₀ st.1
  have hSideClosed : Becoming.Invariant (monitorLoopProcess P obs m) Side := by
    intro st _ st' hStep hSide
    dsimp only [monitorLoopProcess, Becoming.detProcess] at hStep
    rw [hStep]
    show monitorLoopStep P obs m st.1 st.2 = monitorControlledOrbit P obs m s₀ (st.1 + 1)
    rw [hSide]
    rfl
  have hAtRef := monitorControlledOrbit_before_refute P obs m s₀ t_ref hPrior
  have hSwAtRefPlusOne : (monitorControlledOrbit P obs m s₀ (t_ref + 1)).2.1 = true := by
    show (monitorLoopStep P obs m t_ref (monitorControlledOrbit P obs m s₀ t_ref)).2.1 = true
    rw [hAtRef]
    unfold monitorLoopStep
    dsimp only
    rw [hFire]
    rfl
  have hSwAfter : ∀ d : Nat, (monitorControlledOrbit P obs m s₀ (t_ref + 1 + d)).2.1 = true :=
    monitorControlledOrbit_switched_persists P obs m s₀ (t_ref + 1) hSwAtRefPlusOne
  have hStepMatch : ∀ st a st', Side st → (monitorLoopProcess P obs m).step st a st' →
      ((monitorToThreePhaseState P p holdEnabled st').mode =
        (PacedStock.threePhaseStep p holdEnabled (monitorToThreePhaseState P p holdEnabled st)).mode ∧
       (monitorToThreePhaseState P p holdEnabled st').remLag =
        (PacedStock.threePhaseStep p holdEnabled (monitorToThreePhaseState P p holdEnabled st)).remLag) ∧
      (PacedStock.threePhaseStep p holdEnabled (monitorToThreePhaseState P p holdEnabled st)).res ≤
        (monitorToThreePhaseState P p holdEnabled st').res := by
    intro st _ st' hSide hStep
    dsimp only [monitorLoopProcess, Becoming.detProcess] at hStep
    rw [hStep]
    cases Nat.lt_or_ge st.1 t_ref with
    | inl hLt =>
      have hBef := monitorControlledOrbit_before_refute P obs m s₀ st.1
        (fun k hk => hPrior k (Nat.lt_trans hk hLt))
      have hLs : st.2 = (rawDrainOrbit P s₀ st.1, false,
          tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) st.1) := hSide.trans hBef
      have hRefFalse : m.refutes st.2.2.2 = false := by
        rw [hLs]
        exact hPrior st.1 hLt
      have hStepVal : monitorLoopStep P obs m st.1 st.2 =
          (P.drainStep st.1 st.2.1, false, st.2.2.2 ++ [obs (P.drainStep st.1 st.2.1)]) := by
        unfold monitorLoopStep
        have hF : st.2.2.1 = false := by rw [hLs]
        rw [hF, hRefFalse]
        rfl
      obtain ⟨d, hd⟩ := le_dest hLt
      have hRefEq : t_ref = st.1 + (d + 1) :=
        hd.trans ((Nat.add_assoc st.1 1 d).trans (congrArg (st.1 + ·) (Nat.add_comm 1 d)))
      have hLagEq : p.lag = st.1 + (d + 2) := by
        rw [hLag, hRefEq, Nat.add_assoc]
      have hLagSub0 : p.lag - st.1 = d + 2 := by
        rw [hLagEq, Naturals.add_sub_cancel_left]
      have hLagSub1 : p.lag - (st.1 + 1) = d + 1 := by
        have hEq : p.lag = (st.1 + 1) + (d + 1) := by
          rw [hLagEq, Nat.add_assoc st.1 1 (d + 1), Nat.add_comm 1 (d + 1)]
        rw [hEq, Naturals.add_sub_cancel_left]
      have hSw0 : st.2.2.1 = false := by rw [hLs]
      unfold monitorToThreePhaseState
      dsimp only
      rw [hSw0, hStepVal]
      dsimp only
      rw [hLagSub0, hLagSub1]
      cases hT : st.1 with
      | zero =>
        cases holdEnabled with
        | false =>
          refine ⟨⟨rfl, rfl⟩, ?_⟩
          exact hDrain0 st.2.1
        | true =>
          refine ⟨⟨rfl, rfl⟩, ?_⟩
          exact hDrain0 st.2.1
      | succ t' =>
        have hPos : 0 < st.1 := by rw [hT]; exact Nat.succ_pos t'
        have hDM := hDrainMid st.1 st.2.1 hPos hLt
        rw [hT] at hDM
        cases holdEnabled with
        | false =>
          exact ⟨⟨rfl, rfl⟩, hDM⟩
        | true =>
          exact ⟨⟨rfl, rfl⟩, hDM⟩
    | inr hGe =>
      cases Nat.eq_or_lt_of_le hGe with
      | inl hEq =>
        have hEq' : st.1 = t_ref := hEq.symm
        have hLs : st.2 = (rawDrainOrbit P s₀ t_ref, false,
            tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) t_ref) := by
          rw [hSide, hEq', hAtRef]
        have hSw0 : st.2.2.1 = false := by rw [hLs]
        have hRefTrue : m.refutes st.2.2.2 = true := by rw [hLs]; exact hFire
        have hStepVal : monitorLoopStep P obs m st.1 st.2 =
            (P.switchStep st.2.1, true, st.2.2.2 ++ [obs (P.switchStep st.2.1)]) := by
          unfold monitorLoopStep
          rw [hSw0, hRefTrue]
          rfl
        have hLagSub : p.lag - st.1 = 1 := by
          rw [hEq', hLag, Naturals.add_sub_cancel_left]
        unfold monitorToThreePhaseState
        dsimp only
        rw [hSw0, hStepVal]
        dsimp only
        rw [hLagSub]
        cases hT : st.1 with
        | zero =>
          have hRefZero : t_ref = 0 := hEq'.symm.trans hT
          have hSwB := hSwitch st.2.1
          rw [hRefZero] at hSwB
          have hAndFalse : (holdEnabled && Nat.blt 0 0) = false := by
            cases holdEnabled <;> rfl
          rw [hAndFalse] at hSwB
          cases holdEnabled with
          | false => exact ⟨⟨rfl, rfl⟩, hSwB⟩
          | true => exact ⟨⟨rfl, rfl⟩, hSwB⟩
        | succ t' =>
          have hRefPos : t_ref = t' + 1 := hEq'.symm.trans hT
          have hSwB := hSwitch st.2.1
          rw [hRefPos] at hSwB
          have hBltTrue : Nat.blt 0 (t' + 1) = true :=
            CoreHelpers.natBlt_true_iff.mpr (Nat.succ_pos t')
          rw [hBltTrue] at hSwB
          cases holdEnabled with
          | false => exact ⟨⟨rfl, rfl⟩, hSwB⟩
          | true => exact ⟨⟨rfl, rfl⟩, hSwB⟩
      | inr hGt =>
        obtain ⟨d, hd⟩ := le_dest hGt
        have hSw1 : st.2.2.1 = true := by
          rw [hSide, hd]
          exact hSwAfter d
        have hStepVal : monitorLoopStep P obs m st.1 st.2 =
            (P.safeStep st.2.1, true, st.2.2.2 ++ [obs (P.safeStep st.2.1)]) := by
          unfold monitorLoopStep
          rw [hSw1]
          rfl
        unfold monitorToThreePhaseState
        dsimp only
        rw [hSw1, hStepVal]
        dsimp only
        exact ⟨⟨rfl, rfl⟩, hSafeBound st.2.1⟩
  have hCert := PacedStock.threePhase_subsimulation_certificate
    (monitorLoopProcess P obs m) p holdEnabled Side hSideClosed
    (monitorToThreePhaseState P p holdEnabled) (fun st => P.res st.2.1)
    (fun st => by
      unfold monitorToThreePhaseState
      cases st.2.2.1 <;> rfl)
    (fun st a st' hSide hStep => (hStepMatch st a st' hSide hStep).1)
    (fun st a st' hSide hStep => (hStepMatch st a st' hSide hStep).2)
    hSafe
  have hInitState : monitorToThreePhaseState P p holdEnabled (0, monitorControlledOrbit P obs m s₀ 0) =
      PacedStock.initThreePhaseState p (P.res s₀) := by
    cases holdEnabled <;> rfl
  have hInitInv : PacedStock.threePhaseInv p holdEnabled
      (monitorToThreePhaseState P p holdEnabled (0, monitorControlledOrbit P obs m s₀ 0)) := by
    rw [hInitState]
    exact hHeadroom
  have hKernel : Viability.Kernel (monitorLoopProcess P obs m)
      (fun st => p.floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obs m s₀ 0) :=
    hCert.kernel ⟨rfl, hInitInv⟩
  refine ⟨hKernel, fun t => ?_⟩
  exact Viability.Kernel.run (monitorLoopProcess_run P obs m s₀) hKernel t

/-- **Early Inhibitory Hold vs. Blind Collapse on `MonitorControlledPlant`:**
With `1 ≤ t_ref` (`2 ≤ p.lag`) and `p.dHold < p.dFast`, early monitor activation buys hold-rate
steps (`dHold`) at `resCrit = p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate))` and keeps
`p.floor ≤ P.res` eternally via `ThreePhasePlant`, while any blind sound channel `obs₂` matching
an honest run through `t_dead` crashes to `P.res = 0`. -/
theorem monitorPlant_early_hold_vs_blind_collapse {S Obs₁ Obs₂ : Type}
    (P : MonitorControlledPlant S) (s₀ : S)
    (p : PacedStock.ThreePhaseParams) (t_ref t_dead : Nat)
    (hFloor : 0 < p.floor) (hRefPos : 1 ≤ t_ref) (hLag : p.lag = t_ref + 1)
    (hBefore : t_ref < t_dead) (hHoldLt : p.dHold < p.dFast) (hSafe : p.dSafe ≤ p.renewSafe)
    (hRawDead : P.res (rawDrainOrbit P s₀ t_dead) = 0)
    (Premise₁ : (Nat → S) → Prop) (obs₁ : S → Obs₁) (m₁ : PremiseMonitor Obs₁)
    (hSound₁ : MonitorSound Premise₁ obs₁ m₁)
    (hPrior : ∀ k, k < t_ref → m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) k) = false)
    (hFire : m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) t_ref) = true)
    (hDrain0 : ∀ s, P.res s - p.dFast ≤ P.res (P.drainStep 0 s))
    (hDrainMid : ∀ t s, 0 < t → t < t_ref → P.res s - p.dHold ≤ P.res (P.drainStep t s))
    (hSwitch : ∀ s, P.res s - (p.dHold + p.dGate) ≤ P.res (P.switchStep s))
    (hSafeBound : ∀ s, (P.res s + p.renewSafe) - p.dSafe ≤ P.res (P.safeStep s))
    (hCrit : P.res s₀ = p.floor + (p.dFast + ((p.lag - 1) * p.dHold + p.dGate)))
    (Premise₂ : (Nat → S) → Prop) (obs₂ : S → Obs₂) (tr_hon : Nat → S)
    (hHon : Premise₂ tr_hon)
    (hAgree : ∀ t, t ≤ t_dead → obs₂ (tr_hon t) = obs₂ (rawDrainOrbit P s₀ t)) :
    Viability.Kernel (monitorLoopProcess P obs₁ m₁)
      (fun st => p.floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obs₁ m₁ s₀ 0) ∧
    (∀ t : Nat, p.floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ t).1) ∧
    (PacedStock.threePhaseOrbit (PacedStock.threePhaseStep p false)
      (PacedStock.initThreePhaseState p (P.res s₀)) p.lag).res < p.floor ∧
    (∀ m₂ : PremiseMonitor Obs₂, MonitorSound Premise₂ obs₂ m₂ →
      (monitorControlledOrbit P obs₂ m₂ s₀ t_dead).2.1 = false ∧
      P.res (monitorControlledOrbit P obs₂ m₂ s₀ t_dead).1 = 0) := by
  have _ := Nat.le_of_lt hBefore
  have _ : ¬ Premise₁ (rawDrainOrbit P s₀) :=
    monitorVerdict_sound_refuted hSound₁ (by unfold monitorVerdict; rw [hFire]; rfl)
  have hLag2 : 2 ≤ p.lag := by
    rw [hLag]
    exact Nat.succ_le_succ hRefPos
  have hBlt : Nat.blt 0 t_ref = true :=
    CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hRefPos)
  have hSwitch' : ∀ s,
      (if true && Nat.blt 0 t_ref then P.res s - (p.dHold + p.dGate)
       else P.res s - (p.dFast + p.dGate)) ≤ P.res (P.switchStep s) := by
    intro s
    rw [hBlt]
    exact hSwitch s
  have hHeadroom : p.floor + PacedStock.threePhaseRequired p true
      (PacedStock.initThreePhaseState p (P.res s₀)) ≤ P.res s₀ := by
    obtain ⟨m, hm⟩ := le_dest hLag2
    have hLagEq : p.lag = m + 2 := hm.trans (Nat.add_comm 2 m)
    have hLagSub : p.lag - 1 = m + 1 := by rw [hLagEq]; rfl
    unfold PacedStock.threePhaseRequired PacedStock.initThreePhaseState
    dsimp only [PacedStock.phaseGroove]
    rw [hCrit, hLagSub, hLagEq]
    exact Nat.le_refl _
  have hSpec := monitorPlant_specializes_threePhase P obs₁ m₁ s₀ p true t_ref hLag hSafe
    hPrior hFire hDrain0 (fun t s h0 hLt => hDrainMid t s h0 hLt) hSwitch' hSafeBound hHeadroom
  have hWiden := PacedStock.threePhase_hold_widens_viability p (P.res s₀) hFloor hLag2 hHoldLt hSafe
  have hCrash : (PacedStock.threePhaseOrbit (PacedStock.threePhaseStep p false)
      (PacedStock.initThreePhaseState p (P.res s₀)) p.lag).res < p.floor := by
    rw [hCrit]
    exact hWiden.2.2.2.2.1
  refine ⟨hSpec.1, hSpec.2, hCrash, fun m₂ hSound₂ => ?_⟩
  have hNoGreen := no_green_light_from_agreement Premise₂ obs₂ t_dead tr_hon
    (rawDrainOrbit P s₀) hHon hAgree m₂ hSound₂
  have hBlindDead := monitorControlledOrbit_before_refute P obs₂ m₂ s₀ t_dead
    (fun k hk => (hNoGreen k (Nat.le_of_lt hk)).1)
  refine ⟨?_, ?_⟩
  · rw [hBlindDead]
  · rw [hBlindDead]; exact hRawDead

/-- Concrete specialization of `sharedFacadePlant` (at `initPlant 6`, `p = ⟨1, 2, 2, 2, 0, 0, 0⟩`,
`holdEnabled = false`, `t_ref = 1`) into `ThreePhasePlant`. -/
theorem sharedFacadePlant_threePhase_witness :
    let s₀ := PerformativeRecognition.initPlant 6
    let mFast := stepViolationMonitor 1
    let p : PacedStock.ThreePhaseParams := ⟨1, 2, 2, 2, 0, 0, 0⟩
    Viability.Kernel (monitorLoopProcess sharedFacadePlant (fun s => s.sub) mFast)
      (fun st => p.floor ≤ sharedFacadePlant.res st.2.1)
      (0, monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ 0) ∧
    (∀ t : Nat, p.floor ≤ (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ t).1.sub) := by
  intro s₀ mFast p
  have hPrior : ∀ k, k < 1 →
      mFast.refutes (tracePrefix (upStreamOf (fun s => s.sub) (rawDrainOrbit sharedFacadePlant s₀)) k) = false :=
    fun k hk => by cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk); rfl
  have hDrain0 : ∀ s : PerformativeRecognition.PlantState,
      sharedFacadePlant.res s - p.dFast ≤ sharedFacadePlant.res (sharedFacadePlant.drainStep 0 s) := by
    intro s
    show s.sub - 2 ≤ (if 1 ≤ s.sub then (⟨1, s.sub - 2, Nat.blt 0 (s.sub - 2)⟩ : PerformativeRecognition.PlantState)
      else ⟨0, 0, false⟩).sub
    cases Nat.lt_or_ge s.sub 1 with
    | inl hLt =>
      have h0 : s.sub = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hLt)
      rw [h0]
      decide
    | inr hGe =>
      rw [CoreHelpers.ite_pos' hGe]
      exact Nat.le_refl _
  have hSafeBound : ∀ s : PerformativeRecognition.PlantState,
      (sharedFacadePlant.res s + p.renewSafe) - p.dSafe ≤
        sharedFacadePlant.res (sharedFacadePlant.safeStep s) := by
    intro s
    show (s.sub + 0) - 0 ≤ (if 1 ≤ s.sub then (⟨1, s.sub, true⟩ : PerformativeRecognition.PlantState)
      else ⟨0, 0, false⟩).sub
    cases Nat.lt_or_ge s.sub 1 with
    | inl hLt =>
      have h0 : s.sub = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hLt)
      rw [h0]
      decide
    | inr hGe =>
      rw [CoreHelpers.ite_pos' hGe]
      exact Nat.le_refl _
  exact monitorPlant_specializes_threePhase sharedFacadePlant (fun s => s.sub) mFast s₀ p false 1
    rfl (Nat.le_refl 0) hPrior rfl hDrain0
    (fun t s h0 hLt => absurd (Nat.lt_of_le_of_lt h0 hLt) (Nat.lt_irrefl 1))
    (fun s => Nat.le_refl _) hSafeBound (by decide)

end ThreePhaseBridge

end SeamLoop

end Becoming
