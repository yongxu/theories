import SymbolicFlow.Core
import OverlappingBoundaries.StoppingConflictCore
import Becoming.Frame
import Becoming.Viability
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Native Symbolic-Flow Mechanisms (`SymbolicFlow.Mechanisms`)

3 December 2026 (Row `SF2`). Pure `0`-axiom (`Init` + `Becoming.*` + `OverlappingBoundaries.StoppingConflictCore`
+ `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`) L1 relational core establishing five
native first-principles theorems beyond simple bridge packaging:

1. **Coupled Active Immune Rejection of Correction (strictly stronger than passive blindness):**
   - `AffectiveJudge`, `acceptsSignal`, `valGatedStep`, `valGatedOrbit`,
     `active_immune_rejection_blocks_correction_and_drains`,
     and `active_rejection_vs_passive_blindness_witness`:
     BOTH trajectories execute the exact same signal-gated transition `valGatedStep emit val x_corr`.
     Even when corrective and draining signals remain completely distinguishable (`emit x_corr ≠ emit x_drain`),
     a hijacked valence mapping (`hijackedVal (emit x_corr) = false`) rejects correction inside
     `valGatedStep` and drains reserve to `0` in finite steps, whereas ground-contact bypass (`groundVal`)
     keeps the exact same signal and `valGatedStep` inside `Viability.Kernel` forever.

2. **Endogenous Trust–Audit Degradation Spiral (ONE Coupled Process):**
   - `TrustSpiralParams`, `TrustSpiralState`, `trustSpiralStep`, `trustSpiralOrbit`:
     one coupled process where trust determines whether the system runs at low `flowDraw` or defensive
     `auditDraw` (`if gate ≤ trust then headroom + flowDraw else headroom + auditDraw`).
   - `trust_spiral_honest_stays_in_kernel`: honest symbolic usage stays inside `Viability.Kernel` forever.
   - `trust_spiral_hijack_tips_into_audit_collapse`: symbolic extraction first erodes trust silently
     while reserves still appear healthy, then tips trust strictly below `gate` at `t_tip`, forcing
     audit fallback and driving reserve strictly below `floor` in finite steps.
   - `trust_spiral_two_phase_concrete_witness`: explicit two-phase witness (`reserve = 4` during `t = 0..2`
     while trust erodes `2 → 1 → 0`, then crash `4 → 1 → 0 < floor` at `t = 3..4`).

3. **Contextual Drift — Rigid Duality (`固化二元`) vs. Scheduled Switchover Margin (`活二元重校准窗口`):**
   - `ContextShiftPlant`, `rigid_duality_collapses_after_context_shift`,
     `live_duality_recalibration_survives_context_shift`, `context_shift_rigidity_vs_plasticity_witness`:
     when the world shifts at `t_flip`, freezing the old symbol–valence rule drains reserve below `floor`,
     whereas completing the mode switchover by step `t_flip + τ_recal` within headroom keeps `floor ≤ reserve`
     for ALL `t : Nat` (a scheduled-switchover reserve-margin theorem).

4. **Multi-Agent Benevolent Echo-Chamber Drift (`PeerNetwork`):**
   - `UnanimityPreserving`, `peerOrbit`, `peer_consensus_preserves_unanimous_symbol`,
     `echo_chamber_unanimous_drift_vs_anchored_dissent`, `echo_chamber_anchored_breaks_unanimity`,
     `echo_chamber_concrete_witness`:
     any peer-only unanimous network stays locked at `s₀` with zero internal disagreement while
     diverging from a drifting world `world t ≠ s₀`, whereas a single ground-coupled witness breaks
     unanimity (`anchored ... i₀ ≠ anchored ... j` for `n ≥ 2`) and tracks `world t`.

5. **Coupled Cross-Boundary Symbolic Mis-Trigger × 止戈 (`OverlappingBoundaries.StoppingConflictCore` join):**
   - `CrossBoundaryMismatch`, `valenceReactionProcess`, `valenceReactionProcess_clean_stays_peace`,
     `mismatchReactionProcess`, `cross_boundary_mistrigger_vs_zhige_reopening`,
     `cross_boundary_mismatch_concrete_witness`:
     models `DefenseMode` transitions parameterized by decoded benignity (`decodedBenign : Bool`):
     clean decoding (`true`) stays eternally at `.peace`, whereas misreading (`valB = false`) under
     `M.hMisreadB` bifurcates between grim-trigger escalation (permanently closing `OpenFuture` to
     `.peace`) and reopening **止戈** deterrence (keeping `OpenFuture` to `.peace` intact).

All declarations use strictly `0` axioms (`[]`), zero `sorry`/`admit`, zero `private`/`lemma`/`class`,
and zero disallowed market terms.
-/

namespace SymbolicFlow

open Becoming
open Generative
open GenerativeViability
open OverlappingBoundaries
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Active Immune Rejection of Correction vs. Ground-Contact Bypass -/

theorem nat_add_sub_eq_sub_diff (r a b : Nat) (h : a ≤ b) :
    (r + a) - b = r - (b - a) :=
  Eq.trans
    (congrArg (fun x => (r + a) - x) (Naturals.add_sub_of_le h).symm)
    (Eq.trans
      (Naturals.sub_sub (r + a) a (b - a)).symm
      (congrArg (fun x => x - (b - a)) (Naturals.add_sub_cancel r a)))

theorem nat_sub_le_pure : ∀ a b : Nat, a - b ≤ a
  | a, 0 => Nat.le_refl a
  | 0, b + 1 => Nat.le_of_eq (Nat.zero_sub (b + 1))
  | a + 1, b + 1 =>
    Nat.le_trans (Nat.le_of_eq (Naturals.succ_sub_succ a b))
      (Nat.le_trans (nat_sub_le_pure a b) (Nat.le_succ a))

theorem nat_succ_sub_pos_le (r d : Nat) (hd : 0 < d) : (r + 1) - d ≤ r :=
  match d with
  | 0 => absurd hd (Nat.lt_irrefl 0)
  | d' + 1 => Nat.le_trans (Nat.le_of_eq (Naturals.succ_sub_succ r d')) (nat_sub_le_pure r d')

theorem nat_le_sub_of_add_le_right {a b n : Nat} (h : b + a ≤ n) : b ≤ n - a :=
  Naturals.le_sub_of_add_le ((Nat.add_comm b a) ▸ h)

theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  obtain ⟨m, hm⟩ := le_dest h
  rw [hm, Nat.succ_add, ← Nat.add_succ a m, Naturals.add_sub_cancel_left]
  exact Nat.zero_lt_succ m

/-- An embedded affective evaluator mapping states `x : X` to symbols `emit x : Sym`, assigning
binary valence `valence : Sym → Bool`, and carrying an underlying corrective predicate `corrective : X → Prop`. -/
structure AffectiveJudge (X Sym : Type) where
  emit : X → Sym
  valence : Sym → Bool
  corrective : X → Prop

/-- Whether an embedded receiver accepts symbol `s` under valence assignment `val`. -/
def acceptsSignal {Sym : Type} (val : Sym → Bool) (s : Sym) : Bool :=
  val s

/-- Discrete reserve trajectory draining `netDrain` whenever corrective signals are rejected
and remaining at or above `safeFloor` once correction is accepted. -/
def rejectionDrainOrbit (r₀ netDrain : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => rejectionDrainOrbit r₀ netDrain t - netDrain

theorem rejectionDrainOrbit_shift (netDrain : Nat) :
    ∀ r₀ n : Nat,
      rejectionDrainOrbit r₀ netDrain (n + 1) =
        rejectionDrainOrbit (r₀ - netDrain) netDrain n
  | _, 0 => rfl
  | r₀, n + 1 =>
    congrArg (· - netDrain) (rejectionDrainOrbit_shift netDrain r₀ n)

theorem rejectionDrainOrbit_reaches_zero_fuel (netDrain : Nat) (hDrainPos : 0 < netDrain) :
    ∀ fuel r₀ : Nat, r₀ ≤ fuel → ∃ t : Nat, t ≤ r₀ ∧ rejectionDrainOrbit r₀ netDrain t = 0
  | 0, 0, _ => ⟨0, Nat.le_refl 0, rfl⟩
  | 0, _ + 1, hLe => absurd hLe (Nat.not_succ_le_zero _)
  | fuel + 1, 0, _ => ⟨0, Nat.le_refl 0, rfl⟩
  | fuel + 1, r₀ + 1, hLe => by
    have hNextLe : (r₀ + 1) - netDrain ≤ r₀ := nat_succ_sub_pos_le r₀ netDrain hDrainPos
    have hNextFuel : (r₀ + 1) - netDrain ≤ fuel := Nat.le_trans hNextLe (Nat.le_of_succ_le_succ hLe)
    obtain ⟨k, hkLe, hkZero⟩ := rejectionDrainOrbit_reaches_zero_fuel netDrain hDrainPos fuel ((r₀ + 1) - netDrain) hNextFuel
    refine ⟨k + 1, Nat.succ_le_succ (Nat.le_trans hkLe hNextLe), ?_⟩
    rw [rejectionDrainOrbit_shift netDrain (r₀ + 1) k, hkZero]

theorem rejectionDrainOrbit_reaches_zero (netDrain : Nat) (hDrainPos : 0 < netDrain) (r₀ : Nat) :
    ∃ t : Nat, t ≤ r₀ ∧ rejectionDrainOrbit r₀ netDrain t = 0 :=
  rejectionDrainOrbit_reaches_zero_fuel netDrain hDrainPos r₀ r₀ (Nat.le_refl r₀)

/-- Coupled signal-gated reserve transition: accepting `emit x` maintains viable reserve
(`if safeFloor ≤ r then r else 0`), whereas rejecting `emit x` drains reserve by `netDrain`. -/
def valGatedStep {X Sym : Type} (emit : X → Sym) (val : Sym → Bool)
    (x : X) (netDrain safeFloor : Nat) (r : Nat) : Nat :=
  if acceptsSignal val (emit x) then
    if Nat.ble safeFloor r then r else 0
  else
    r - netDrain

/-- Autonomous trajectory under `valGatedStep`. -/
def valGatedOrbit {X Sym : Type} (emit : X → Sym) (val : Sym → Bool)
    (x : X) (netDrain safeFloor r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => valGatedStep emit val x netDrain safeFloor (valGatedOrbit emit val x netDrain safeFloor r₀ t)

theorem valGatedOrbit_false_eq {X Sym : Type} (emit : X → Sym) (val : Sym → Bool)
    (x : X) (netDrain safeFloor r₀ : Nat) (hRej : acceptsSignal val (emit x) = false) :
    ∀ t : Nat, valGatedOrbit emit val x netDrain safeFloor r₀ t = rejectionDrainOrbit r₀ netDrain t
  | 0 => rfl
  | t + 1 => by
    have ih := valGatedOrbit_false_eq emit val x netDrain safeFloor r₀ hRej t
    show valGatedStep emit val x netDrain safeFloor (valGatedOrbit emit val x netDrain safeFloor r₀ t) =
        rejectionDrainOrbit r₀ netDrain t - netDrain
    unfold valGatedStep
    rw [hRej, ih]
    rfl

/-- **Coupled Active Immune Rejection Theorem (strictly stronger than passive blindness):**
Even when corrective and draining states produce completely distinguishable symbols
(`J.emit x_corr ≠ J.emit x_drain`), running the **exact same** `valGatedStep` on `x_corr` yields
opposite reserve fates strictly as a function of valuation:
1. Under hijacked valence (`hijackedVal (J.emit x_corr) = false`), `valGatedOrbit` rejects correction
   and hits `0` by step `≤ r₀`;
2. Under ground-coupled valence (`groundVal (J.emit x_corr) = true`), the exact same `valGatedStep`
   preserves `Viability.Kernel ... (fun r => safeFloor ≤ r) r₀` forever when `safeFloor ≤ r₀`. -/
theorem active_immune_rejection_blocks_correction_and_drains {X Sym : Type}
    (J : AffectiveJudge X Sym) (hijackedVal groundVal : Sym → Bool)
    (x_corr x_drain : X) (hDist : J.emit x_corr ≠ J.emit x_drain)
    (hCorr : J.corrective x_corr)
    (hHijack : ∀ x, J.corrective x → hijackedVal (J.emit x) = false)
    (hGround : groundVal (J.emit x_corr) = true)
    (r₀ netDrain safeFloor : Nat) (hDrainPos : 0 < netDrain) (hInitSafe : safeFloor ≤ r₀) :
    J.emit x_corr ≠ J.emit x_drain ∧
    (∀ x, J.corrective x → acceptsSignal hijackedVal (J.emit x) = false) ∧
    (∃ t : Nat, t ≤ r₀ ∧ valGatedOrbit J.emit hijackedVal x_corr netDrain safeFloor r₀ t = 0) ∧
    Viability.Kernel
      (detProcess (valGatedStep J.emit groundVal x_corr netDrain safeFloor))
      (fun r => safeFloor ≤ r) r₀ := by
  have hRejAt : acceptsSignal hijackedVal (J.emit x_corr) = false := hHijack x_corr hCorr
  obtain ⟨t, htLe, htZero⟩ := rejectionDrainOrbit_reaches_zero netDrain hDrainPos r₀
  have hEqOrb := valGatedOrbit_false_eq J.emit hijackedVal x_corr netDrain safeFloor r₀ hRejAt t
  have hInv : Invariant
      (detProcess (valGatedStep J.emit groundVal x_corr netDrain safeFloor))
      (fun r => safeFloor ≤ r) := by
    intro r _ r' hstep hr
    subst hstep
    unfold valGatedStep
    have hAcc : acceptsSignal groundVal (J.emit x_corr) = true := hGround
    rw [hAcc, (CoreHelpers.natBle_true_iff safeFloor r).mpr hr]
    exact hr
  refine ⟨hDist, hHijack, ⟨t, htLe, hEqOrb.trans htZero⟩, fun u hreach => hInv.reach hreach hInitSafe⟩

/-- **Concrete Coupled Active Rejection vs. Ground-Contact Bypass Witness:**
On `Bool` symbols (`true` = corrective, `false` = draining), both symbols are completely distinct
(`true ≠ false`). Under the exact same `valGatedStep J.emit · true 1 1`, hijacked valence `fun b => !b`
drains `r₀ = 3` to `0` at step `3`, whereas ground-coupled acceptance (`J.valence = fun b => b`)
preserves `1 ≤ reserve` eternally inside `Becoming.Viability.Kernel`. -/
theorem active_rejection_vs_passive_blindness_witness :
    let J : AffectiveJudge Bool Bool := ⟨fun b => b, fun b => b, fun b => b = true⟩
    let hijackedVal : Bool → Bool := fun b => !b
    J.emit true ≠ J.emit false ∧
    valGatedOrbit J.emit hijackedVal true 1 1 3 3 = 0 ∧
    Viability.Kernel (detProcess (valGatedStep J.emit J.valence true 1 1)) (fun r => 1 ≤ r) 3 := by
  refine ⟨Bool.noConfusion, rfl, ?_⟩
  exact (active_immune_rejection_blocks_correction_and_drains
    ⟨fun b => b, fun b => b, fun b => b = true⟩
    (fun b => !b) (fun b => b) true false Bool.noConfusion rfl
    (fun _ hx => by rw [hx]; rfl) rfl 3 1 1 (by decide) (by decide)).2.2.2

/-! ## 2. Endogenous Trust–Audit Degradation Spiral (ONE Coupled Process) -/

/-- Parameters for a single coupled trust–audit system: trust ≥ `gate` enables low-overhead
`flowDraw` (`headroom + flowDraw ≤ renewRes`), whereas trust `< gate` forces defensive
`auditDraw` (`renewRes < headroom + auditDraw`). -/
structure TrustSpiralParams where
  floor : Nat
  gate : Nat
  flowDraw : Nat
  auditDraw : Nat
  headroom : Nat
  renewRes : Nat
  trustGain : Nat
  trustDrain : Nat
  hFlowLtAudit : flowDraw < auditDraw
  hFlowViable : headroom + flowDraw ≤ renewRes
  hAuditDrains : renewRes < headroom + auditDraw

/-- Coupled state `(reserve, trust)`. -/
structure TrustSpiralState where
  reserve : Nat
  trust : Nat

/-- Endogenous coupled step: draw is determined by current trust relative to `p.gate`;
`hijacked = true` extracts trust by `p.trustDrain`, while `hijacked = false` renews trust by `p.trustGain`. -/
def trustSpiralStep (p : TrustSpiralParams) (hijacked : Bool) (st : TrustSpiralState) : TrustSpiralState where
  reserve :=
    let d := if Nat.ble p.gate st.trust then p.headroom + p.flowDraw else p.headroom + p.auditDraw
    (st.reserve + p.renewRes) - d
  trust := if hijacked then st.trust - p.trustDrain else st.trust + p.trustGain

/-- Autonomous single-mode trajectory of `trustSpiralStep`. -/
def trustSpiralOrbit (p : TrustSpiralParams) (hijacked : Bool) (st₀ : TrustSpiralState) : Nat → TrustSpiralState
  | 0 => st₀
  | t + 1 => trustSpiralStep p hijacked (trustSpiralOrbit p hijacked st₀ t)

theorem trustSpiralOrbit_trust_hijacked_sub (p : TrustSpiralParams) (st₀ : TrustSpiralState) :
    ∀ t : Nat, (trustSpiralOrbit p true st₀ t).trust = st₀.trust - t * p.trustDrain
  | 0 => by rw [Nat.zero_mul, Nat.sub_zero]; rfl
  | t + 1 => by
    have ih := trustSpiralOrbit_trust_hijacked_sub p st₀ t
    show (trustSpiralOrbit p true st₀ t).trust - p.trustDrain = st₀.trust - (t + 1) * p.trustDrain
    rw [ih, Naturals.sub_sub, add_mul_split, Nat.one_mul]

/-- **Honest Symbolic Usage Stays in `Viability.Kernel` Forever:**
When `hijacked = false` and `(p.floor ≤ st₀.reserve ∧ p.gate ≤ st₀.trust)`, every reachable
state keeps both `p.floor ≤ reserve` and `p.gate ≤ trust` eternally. -/
theorem trust_spiral_honest_stays_in_kernel (p : TrustSpiralParams) (st₀ : TrustSpiralState)
    (hFloor : p.floor ≤ st₀.reserve) (hGate : p.gate ≤ st₀.trust) :
    Viability.Kernel (detProcess (trustSpiralStep p false))
      (fun st => p.floor ≤ st.reserve ∧ p.gate ≤ st.trust) st₀ := by
  have hInv : Invariant (detProcess (trustSpiralStep p false))
      (fun st => p.floor ≤ st.reserve ∧ p.gate ≤ st.trust) := by
    intro st _ st' hstep ⟨hr, hg⟩
    subst hstep
    unfold trustSpiralStep
    dsimp only
    rw [(CoreHelpers.natBle_true_iff _ _).mpr hg]
    have hResStay : st.reserve ≤ (st.reserve + p.renewRes) - (p.headroom + p.flowDraw) :=
      nat_le_sub_of_add_le_right (Nat.add_le_add_left p.hFlowViable st.reserve)
    exact ⟨Nat.le_trans hr hResStay, Nat.le_trans hg (Nat.le_add_right st.trust p.trustGain)⟩
  exact fun t hreach => hInv.reach hreach ⟨hFloor, hGate⟩

theorem trustSpiralOrbit_reserve_drops_below_gate (p : TrustSpiralParams) (st₀ : TrustSpiralState)
    {t_tip : Nat} (hLow : ∀ k : Nat, (trustSpiralOrbit p true st₀ (t_tip + k)).trust < p.gate) :
    ∀ k : Nat,
      (trustSpiralOrbit p true st₀ (t_tip + k)).reserve ≤
        (trustSpiralOrbit p true st₀ t_tip).reserve - k * ((p.headroom + p.auditDraw) - p.renewRes)
  | 0 => by rw [Nat.zero_mul, Nat.sub_zero]; exact Nat.le_refl _
  | k + 1 => by
    have ih := trustSpiralOrbit_reserve_drops_below_gate p st₀ hLow k
    have hBleFalse : Nat.ble p.gate (trustSpiralOrbit p true st₀ (t_tip + k)).trust = false :=
      (CoreHelpers.natBle_false_iff _ _).mpr (hLow k)
    have hStepEq :
        (trustSpiralOrbit p true st₀ (t_tip + (k + 1))).reserve =
          ((trustSpiralOrbit p true st₀ (t_tip + k)).reserve + p.renewRes) - (p.headroom + p.auditDraw) := by
      show (trustSpiralStep p true (trustSpiralOrbit p true st₀ (t_tip + k))).reserve = _
      unfold trustSpiralStep
      dsimp only
      rw [hBleFalse]
      rfl
    rw [hStepEq, nat_add_sub_eq_sub_diff _ _ _ (Nat.le_of_lt p.hAuditDrains)]
    have hMon := Nat.sub_le_sub_right ih ((p.headroom + p.auditDraw) - p.renewRes)
    have hMul : k * ((p.headroom + p.auditDraw) - p.renewRes) +
        ((p.headroom + p.auditDraw) - p.renewRes) =
        (k + 1) * ((p.headroom + p.auditDraw) - p.renewRes) := by
      rw [add_mul_split, Nat.one_mul]
    rw [Naturals.sub_sub, hMul] at hMon
    exact hMon

/-- **Hijack Tips Trust into Audit-Fallback Collapse (`trust_spiral_hijack_tips_into_audit_collapse`):**
Under `hijacked = true` with `0 < p.trustDrain` and `0 < p.floor`:
1. There exists a tipping time `t_tip ≤ st₀.trust + 1` from which `trust < p.gate` holds forever;
2. From `t_tip` onward, every step switches endogenously to `auditDraw`, draining reserve by at
   least `(p.headroom + p.auditDraw) - p.renewRes ≥ 1` per step until `reserve < p.floor`. -/
theorem trust_spiral_hijack_tips_into_audit_collapse (p : TrustSpiralParams) (st₀ : TrustSpiralState)
    (hDrainPos : 0 < p.trustDrain) (hGatePos : 0 < p.gate) (hFloorPos : 0 < p.floor) :
    ∃ t_tip : Nat,
      (∀ k : Nat, (trustSpiralOrbit p true st₀ (t_tip + k)).trust < p.gate) ∧
      ∃ t_crash : Nat, (trustSpiralOrbit p true st₀ (t_tip + t_crash)).reserve < p.floor := by
  let t_tip := st₀.trust + 1
  have hLow : ∀ k : Nat, (trustSpiralOrbit p true st₀ (t_tip + k)).trust < p.gate := by
    intro k
    rw [trustSpiralOrbit_trust_hijacked_sub]
    have hGe : st₀.trust ≤ (t_tip + k) * p.trustDrain := by
      have h1 : st₀.trust ≤ t_tip + k := Nat.le_trans (Nat.le_succ st₀.trust) (Nat.le_add_right t_tip k)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right (t_tip + k) hDrainPos)
    rw [sub_eq_zero_of_le hGe]
    exact hGatePos
  have hDrop := trustSpiralOrbit_reserve_drops_below_gate p st₀ hLow
  let dNet := (p.headroom + p.auditDraw) - p.renewRes
  have hdPos : 0 < dNet := nat_sub_pos_of_lt p.hAuditDrains
  let k_crash := (trustSpiralOrbit p true st₀ t_tip).reserve + 1
  refine ⟨t_tip, hLow, k_crash, ?_⟩
  have hAt := hDrop k_crash
  have hGeRes : (trustSpiralOrbit p true st₀ t_tip).reserve ≤ k_crash * dNet :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right k_crash hdPos)
  rw [sub_eq_zero_of_le hGeRes] at hAt
  exact Nat.lt_of_le_of_lt hAt hFloorPos

theorem trustSpiralOrbit_reach (p : TrustSpiralParams) (hijacked : Bool) (st₀ : TrustSpiralState) :
    ∀ n : Nat, Reach (detProcess (trustSpiralStep p hijacked)) st₀ (trustSpiralOrbit p hijacked st₀ n)
  | 0 => Reach.refl _ _
  | n + 1 => (trustSpiralOrbit_reach p hijacked st₀ n).trans (Reach.of_step (a := ()) rfl)

/-- **Concrete Two-Phase Trust–Audit Spiral Witness:**
Start at `reserve = 4, trust = 2` (`floor = 1, gate = 1, flowDraw = 1, auditDraw = 4, headroom = 1,
renewRes = 2, trustDrain = 1`).
- Steps `0, 1, 2`: reserve stays completely green (`4, 4, 4`) while trust erodes `2 → 1 → 0 < 1`!
- Step `3`: audit fallback activates (`headroom + auditDraw = 5 > 2`), crashing reserve `4 → 1`;
- Step `4`: reserve hits `0 < floor`. -/
theorem trust_spiral_two_phase_concrete_witness :
    let p : TrustSpiralParams := ⟨1, 1, 1, 4, 1, 2, 1, 1, by decide, by decide, by decide⟩
    let st₀ : TrustSpiralState := ⟨4, 2⟩
    (trustSpiralOrbit p true st₀ 0).reserve = 4 ∧
    (trustSpiralOrbit p true st₀ 1).reserve = 4 ∧
    (trustSpiralOrbit p true st₀ 2).reserve = 4 ∧
    (trustSpiralOrbit p true st₀ 2).trust = 0 ∧
    (trustSpiralOrbit p true st₀ 3).reserve = 1 ∧
    (trustSpiralOrbit p true st₀ 4).reserve = 0 ∧
    (∀ t : Nat, 1 ≤ (trustSpiralOrbit p false st₀ t).reserve) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun t => ?_⟩
  let p : TrustSpiralParams := ⟨1, 1, 1, 4, 1, 2, 1, 1, by decide, by decide, by decide⟩
  let st₀ : TrustSpiralState := ⟨4, 2⟩
  have hK := trust_spiral_honest_stays_in_kernel p st₀ (by decide) (by decide)
  exact (hK _ (trustSpiralOrbit_reach p false st₀ t)).1

/-! ## 3. Contextual Drift: Rigid Duality (`固化二元`) vs. Live-Duality Plasticity -/

/-- State under contextual shift: `(tick, reserve, valMode)`. -/
structure ContextShiftState where
  tick : Nat
  reserve : Nat
  valMode : Bool

/-- Context-shifting plant: before `t_flip`, `valMode = false` is aligned (`dSafe ≤ renew`);
from `t_flip` onward, the context flips so `valMode = true` is aligned (`dSafe ≤ renew`) and
the old binding `valMode = false` drains (`renew < dBad`). -/
structure ContextShiftPlant where
  t_flip : Nat
  floor : Nat
  dSafe : Nat
  dBad : Nat
  renew : Nat
  switchDraw : Nat
  hSafe : dSafe ≤ renew
  hBad : renew < dBad

def contextDraw (P : ContextShiftPlant) (t : Nat) (valMode : Bool) : Nat :=
  if Nat.blt t P.t_flip then
    if valMode then P.dBad else P.dSafe
  else
    if valMode then P.dSafe else P.dBad

def rigidStep (P : ContextShiftPlant) (st : ContextShiftState) : ContextShiftState :=
  ⟨st.tick + 1, (st.reserve + P.renew) - contextDraw P st.tick st.valMode, st.valMode⟩

def rigidOrbit (P : ContextShiftPlant) (st₀ : ContextShiftState) : Nat → ContextShiftState
  | 0 => st₀
  | t + 1 => rigidStep P (rigidOrbit P st₀ t)

theorem rigidOrbit_tick_mode (P : ContextShiftPlant) (st₀ : ContextShiftState) (hTick0 : st₀.tick = 0) :
    ∀ t : Nat, (rigidOrbit P st₀ t).tick = t ∧ (rigidOrbit P st₀ t).valMode = st₀.valMode
  | 0 => ⟨hTick0, rfl⟩
  | t + 1 => by
    have ih := rigidOrbit_tick_mode P st₀ hTick0 t
    exact ⟨congrArg (· + 1) ih.1, ih.2⟩

/-- After `P.t_flip`, a rigid `valMode = false` system loses at least `P.dBad - P.renew ≥ 1` per step
and drops strictly below `P.floor` in finitely many steps. -/
theorem rigid_duality_collapses_after_context_shift (P : ContextShiftPlant) (r₀ : Nat)
    (hFloorPos : 0 < P.floor) :
    ∃ k : Nat, (rigidOrbit P ⟨0, r₀, false⟩ (P.t_flip + k)).reserve < P.floor := by
  have hDrop : ∀ k : Nat,
      (rigidOrbit P ⟨0, r₀, false⟩ (P.t_flip + k)).reserve ≤
        (rigidOrbit P ⟨0, r₀, false⟩ P.t_flip).reserve - k * (P.dBad - P.renew) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul, Nat.sub_zero]; exact Nat.le_refl _
    | succ k ih =>
      have hTM := rigidOrbit_tick_mode P ⟨0, r₀, false⟩ rfl (P.t_flip + k)
      have hNotLt : Nat.ble (P.t_flip + k + 1) P.t_flip = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_succ_of_le (Nat.le_add_right P.t_flip k))
      have hDrawEq : contextDraw P (rigidOrbit P ⟨0, r₀, false⟩ (P.t_flip + k)).tick
          (rigidOrbit P ⟨0, r₀, false⟩ (P.t_flip + k)).valMode = P.dBad := by
        rw [hTM.1, hTM.2]
        unfold contextDraw Nat.blt
        rw [hNotLt]
        rfl
      have hStepEq :
          (rigidOrbit P ⟨0, r₀, false⟩ (P.t_flip + (k + 1))).reserve =
            ((rigidOrbit P ⟨0, r₀, false⟩ (P.t_flip + k)).reserve + P.renew) - P.dBad := by
        show (rigidStep P (rigidOrbit P ⟨0, r₀, false⟩ (P.t_flip + k))).reserve = _
        unfold rigidStep
        dsimp only
        rw [hDrawEq]
      rw [hStepEq, nat_add_sub_eq_sub_diff _ _ _ (Nat.le_of_lt P.hBad)]
      have hMon := Nat.sub_le_sub_right ih (P.dBad - P.renew)
      have hMul : k * (P.dBad - P.renew) + (P.dBad - P.renew) = (k + 1) * (P.dBad - P.renew) := by
        rw [add_mul_split, Nat.one_mul]
      rw [Naturals.sub_sub, hMul] at hMon
      exact hMon
  let dNet := P.dBad - P.renew
  have hdPos : 0 < dNet := nat_sub_pos_of_lt P.hBad
  let k_crash := (rigidOrbit P ⟨0, r₀, false⟩ P.t_flip).reserve + 1
  refine ⟨k_crash, ?_⟩
  have hAt := hDrop k_crash
  have hGe : (rigidOrbit P ⟨0, r₀, false⟩ P.t_flip).reserve ≤ k_crash * dNet :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right k_crash hdPos)
  rw [sub_eq_zero_of_le hGe] at hAt
  exact Nat.lt_of_le_of_lt hAt hFloorPos

/-- Scheduled switchover step: switches `valMode` from `false` to `true` at tick `P.t_flip + τ_recal`
while paying `P.switchDraw`, then tracks the new context with `dSafe`.
*(Models the reserve-margin consequence of completing a recalibration switch by `t_flip + τ_recal`,
not empirical shift detection.)* -/
def plasticStep (P : ContextShiftPlant) (τ_recal : Nat) (st : ContextShiftState) : ContextShiftState :=
  if st.valMode = false ∧ st.tick = P.t_flip + τ_recal then
    ⟨st.tick + 1, (st.reserve + P.renew) - (contextDraw P st.tick false + P.switchDraw), true⟩
  else
    ⟨st.tick + 1, (st.reserve + P.renew) - contextDraw P st.tick st.valMode, st.valMode⟩

def plasticOrbit (P : ContextShiftPlant) (τ_recal : Nat) (st₀ : ContextShiftState) : Nat → ContextShiftState
  | 0 => st₀
  | t + 1 => plasticStep P τ_recal (plasticOrbit P τ_recal st₀ t)

theorem plasticOrbit_tick (P : ContextShiftPlant) (τ_recal : Nat) (st₀ : ContextShiftState)
    (hTick0 : st₀.tick = 0) : ∀ t : Nat, (plasticOrbit P τ_recal st₀ t).tick = t
  | 0 => hTick0
  | t + 1 => by
    have ih := plasticOrbit_tick P τ_recal st₀ hTick0 t
    show (plasticStep P τ_recal (plasticOrbit P τ_recal st₀ t)).tick = t + 1
    unfold plasticStep
    split <;> exact congrArg (· + 1) ih

/-- **Scheduled Switchover Reserve-Margin Bound (`live_duality_recalibration_survives_context_shift`):**
For any scheduled recalibration completed at `P.t_flip + τ_recal`, if initial reserve satisfies
`P.floor + (τ_recal + 1) * (P.dBad - P.renew) + P.switchDraw ≤ r₀`, `P.floor ≤ reserve` holds for ALL `t : Nat`! -/
theorem live_duality_recalibration_survives_context_shift (P : ContextShiftPlant)
    (τ_recal r₀ : Nat)
    (hMargin : P.floor + (τ_recal + 1) * (P.dBad - P.renew) + P.switchDraw ≤ r₀) :
    ∀ t : Nat, P.floor ≤ (plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).reserve := by
  let dNet := P.dBad - P.renew
  have hPre : ∀ t : Nat, t ≤ P.t_flip →
      r₀ ≤ (plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).reserve ∧
      (plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).valMode = false := by
    intro t ht
    induction t with
    | zero => exact ⟨Nat.le_refl r₀, rfl⟩
    | succ t ih =>
      have htLe : t ≤ P.t_flip := Nat.le_trans (Nat.le_succ t) ht
      have ih' := ih htLe
      have hTick := plasticOrbit_tick P τ_recal ⟨0, r₀, false⟩ rfl t
      have hLtFlip : t < P.t_flip := ht
      have hNeFlip : t ≠ P.t_flip + τ_recal :=
        Naturals.ne_of_lt (Nat.lt_of_lt_of_le hLtFlip (Nat.le_add_right P.t_flip τ_recal))
      have hCondFalse : ¬ ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).valMode = false ∧
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).tick = P.t_flip + τ_recal) := by
        rw [hTick]; exact fun h => hNeFlip h.2
      have hDrawSafe : contextDraw P t false = P.dSafe := by
        unfold contextDraw Nat.blt
        rw [(CoreHelpers.natBle_true_iff _ _).mpr (Nat.succ_le_of_lt hLtFlip)]
        rfl
      have hStepRes :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (t + 1)).reserve =
            ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).reserve + P.renew) - P.dSafe := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ t)).reserve = _
        unfold plasticStep
        rw [if_neg hCondFalse, hTick, ih'.2, hDrawSafe]
      have hStepMode :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (t + 1)).valMode = false := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ t)).valMode = false
        unfold plasticStep
        rw [if_neg hCondFalse]
        exact ih'.2
      have hKeep : (plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).reserve ≤
          ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ t).reserve + P.renew) - P.dSafe :=
        nat_le_sub_of_add_le_right (Nat.add_le_add_left P.hSafe _)
      exact ⟨Nat.le_trans ih'.1 (hStepRes ▸ hKeep), hStepMode⟩
  have hMid : ∀ k : Nat, k ≤ τ_recal →
      r₀ - k * dNet ≤ (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + k)).reserve ∧
      (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + k)).valMode = false := by
    intro k hk
    induction k with
    | zero =>
      have hF := hPre P.t_flip (Nat.le_refl P.t_flip)
      rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
      exact hF
    | succ k ih =>
      have hkLe : k ≤ τ_recal := Nat.le_trans (Nat.le_succ k) hk
      have ih' := ih hkLe
      have hTick := plasticOrbit_tick P τ_recal ⟨0, r₀, false⟩ rfl (P.t_flip + k)
      have hLtRecal : P.t_flip + k ≠ P.t_flip + τ_recal :=
        Naturals.ne_of_lt (Nat.add_lt_add_left hk P.t_flip)
      have hCondFalse : ¬ ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + k)).valMode = false ∧
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + k)).tick = P.t_flip + τ_recal) := by
        rw [hTick]; exact fun h => hLtRecal h.2
      have hNotLt : Nat.ble (P.t_flip + k + 1) P.t_flip = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_succ_of_le (Nat.le_add_right P.t_flip k))
      have hDrawBad : contextDraw P (P.t_flip + k) false = P.dBad := by
        unfold contextDraw Nat.blt
        rw [hNotLt]
        rfl
      have hStepRes :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + (k + 1))).reserve =
            ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + k)).reserve + P.renew) - P.dBad := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + k))).reserve = _
        unfold plasticStep
        rw [if_neg hCondFalse, hTick, ih'.2, hDrawBad]
      have hStepMode :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + (k + 1))).valMode = false := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + k))).valMode = false
        unfold plasticStep
        rw [if_neg hCondFalse]
        exact ih'.2
      rw [hStepRes, nat_add_sub_eq_sub_diff _ _ _ (Nat.le_of_lt P.hBad)]
      have hMon := Nat.sub_le_sub_right ih'.1 (P.dBad - P.renew)
      change r₀ - k * dNet - dNet ≤ _ at hMon
      have hMul : k * dNet + dNet = (k + 1) * dNet := by
        rw [add_mul_split, Nat.one_mul]
      rw [Naturals.sub_sub, hMul] at hMon
      exact ⟨hMon, hStepMode⟩
  have hPost : ∀ m : Nat,
      P.floor ≤ (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m)).reserve ∧
      (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m)).valMode = true := by
    intro m
    induction m with
    | zero =>
      have hAtSwitch := hMid τ_recal (Nat.le_refl τ_recal)
      have hTick := plasticOrbit_tick P τ_recal ⟨0, r₀, false⟩ rfl (P.t_flip + τ_recal)
      have hCondTrue : (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal)).valMode = false ∧
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal)).tick = P.t_flip + τ_recal :=
        ⟨hAtSwitch.2, hTick⟩
      have hNotLt : Nat.ble (P.t_flip + τ_recal + 1) P.t_flip = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_succ_of_le (Nat.le_add_right P.t_flip τ_recal))
      have hDrawBad : contextDraw P (P.t_flip + τ_recal) false = P.dBad := by
        unfold contextDraw Nat.blt
        rw [hNotLt]
        rfl
      have hStepRes :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1)).reserve =
            ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal)).reserve + P.renew) -
              (P.dBad + P.switchDraw) := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal))).reserve = _
        unfold plasticStep
        rw [if_pos hCondTrue, hTick, hDrawBad]
      have hStepMode :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1)).valMode = true := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal))).valMode = true
        unfold plasticStep
        rw [if_pos hCondTrue]
      have hCancel : P.renew + dNet = P.dBad := Naturals.add_sub_of_le (Nat.le_of_lt P.hBad)
      have hSubEq :
          ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal)).reserve + P.renew) -
              (P.dBad + P.switchDraw) =
            (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal)).reserve - (dNet + P.switchDraw) := by
        have h1 := nat_add_sub_eq_sub_diff
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal)).reserve P.renew (P.dBad + P.switchDraw)
          (Nat.le_trans (Nat.le_of_lt P.hBad) (Nat.le_add_right P.dBad P.switchDraw))
        have hDiff : (P.dBad + P.switchDraw) - P.renew = dNet + P.switchDraw := by
          rw [← hCancel, Nat.add_assoc, Naturals.add_sub_cancel_left]
        rw [hDiff] at h1
        exact h1
      have hFloorSwitch : P.floor ≤ (r₀ - τ_recal * dNet) - (dNet + P.switchDraw) := by
        rw [Naturals.sub_sub]
        apply nat_le_sub_of_add_le_right
        have hEqSum : P.floor + (τ_recal * dNet + (dNet + P.switchDraw)) =
            P.floor + (τ_recal + 1) * dNet + P.switchDraw := by
          have hMul : (τ_recal + 1) * dNet = τ_recal * dNet + dNet := by
            rw [add_mul_split, Nat.one_mul]
          rw [hMul, ← Nat.add_assoc (τ_recal * dNet) dNet P.switchDraw,
              ← Nat.add_assoc P.floor (τ_recal * dNet + dNet) P.switchDraw,
              ← Nat.add_assoc P.floor (τ_recal * dNet) dNet]
        rw [hEqSum]
        exact hMargin
      refine ⟨Nat.le_trans hFloorSwitch ?_, hStepMode⟩
      rw [Nat.add_zero, hStepRes, hSubEq]
      exact Nat.sub_le_sub_right hAtSwitch.1 (dNet + P.switchDraw)
    | succ m ih =>
      have ih' := ih
      have hTick := plasticOrbit_tick P τ_recal ⟨0, r₀, false⟩ rfl (P.t_flip + τ_recal + 1 + m)
      have hCondFalse : ¬ ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m)).valMode = false ∧
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m)).tick = P.t_flip + τ_recal) := by
        intro h
        rw [ih'.2] at h
        exact Bool.noConfusion h.1
      have hNotLt : Nat.ble (P.t_flip + τ_recal + 1 + m + 1) P.t_flip = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr
          (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right P.t_flip τ_recal)
            (Nat.le_trans (Nat.le_add_right (P.t_flip + τ_recal) 1)
              (Nat.le_add_right (P.t_flip + τ_recal + 1) m))))
      have hDrawSafe : contextDraw P (P.t_flip + τ_recal + 1 + m) true = P.dSafe := by
        unfold contextDraw Nat.blt
        rw [hNotLt]
        rfl
      have hStepRes :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + (m + 1))).reserve =
            ((plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m)).reserve + P.renew) - P.dSafe := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m))).reserve = _
        unfold plasticStep
        rw [if_neg hCondFalse, hTick, ih'.2, hDrawSafe]
      have hStepMode :
          (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + (m + 1))).valMode = true := by
        show (plasticStep P τ_recal (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m))).valMode = true
        unfold plasticStep
        rw [if_neg hCondFalse]
        exact ih'.2
      have hKeep := nat_le_sub_of_add_le_right
        (Nat.add_le_add_left P.hSafe (plasticOrbit P τ_recal ⟨0, r₀, false⟩ (P.t_flip + τ_recal + 1 + m)).reserve)
      exact ⟨Nat.le_trans ih'.1 (hStepRes ▸ hKeep), hStepMode⟩
  intro t
  cases Nat.le_or_ge t P.t_flip with
  | inl hLe =>
    have h1 := (hPre t hLe).1
    have hFloorLe : P.floor ≤ r₀ :=
      Nat.le_trans (Nat.le_add_right P.floor ((τ_recal + 1) * dNet))
        (Nat.le_trans (Nat.le_add_right _ P.switchDraw) hMargin)
    exact Nat.le_trans hFloorLe h1
  | inr hGe =>
    obtain ⟨k, hk⟩ := le_dest hGe
    cases Nat.lt_or_ge τ_recal k with
    | inr hkLe =>
      have hAt := (hMid k hkLe).1
      have hFloorMid : P.floor ≤ r₀ - k * dNet := by
        apply nat_le_sub_of_add_le_right
        have hKLe : k * dNet ≤ (τ_recal + 1) * dNet :=
          Nat.mul_le_mul_right dNet (Nat.le_trans hkLe (Nat.le_succ τ_recal))
        exact Nat.le_trans (Nat.add_le_add_left hKLe P.floor)
          (Nat.le_trans (Nat.le_add_right _ P.switchDraw) hMargin)
      rw [hk]
      exact Nat.le_trans hFloorMid hAt
    | inl hkGt =>
      obtain ⟨m, hm⟩ := le_dest hkGt
      have hPostEq : t = P.t_flip + τ_recal + 1 + m := by
        rw [hk, hm]
        change P.t_flip + ((τ_recal + 1) + m) = P.t_flip + τ_recal + 1 + m
        rw [← Nat.add_assoc P.t_flip (τ_recal + 1) m, ← Nat.add_assoc P.t_flip τ_recal 1]
      rw [hPostEq]
      exact (hPost m).1

/-- **Concrete Context-Shift Witness:**
With `t_flip = 2, floor = 1, dSafe = 1, dBad = 2, renew = 1, switchDraw = 1, τ_recal = 1`, from
`r₀ = 4`, rigid duality crashes to `0` at step `6`, whereas live duality switches at step `3` and
keeps `1 ≤ reserve` for every `t : Nat`. -/
theorem context_shift_rigidity_vs_plasticity_witness :
    let P : ContextShiftPlant := ⟨2, 1, 1, 2, 1, 1, by decide, by decide⟩
    (rigidOrbit P ⟨0, 4, false⟩ 6).reserve = 0 ∧
    (∀ t : Nat, 1 ≤ (plasticOrbit P 1 ⟨0, 4, false⟩ t).reserve) :=
  ⟨rfl, live_duality_recalibration_survives_context_shift
    ⟨2, 1, 1, 2, 1, 1, by decide, by decide⟩ 1 4 (by decide)⟩

/-! ## 4. Multi-Agent Benevolent Echo Chamber vs. Anchored Dissent -/

/-- A peer-only update rule preserves unanimity when unanimous profiles stay fixed at `s₀`. -/
def UnanimityPreserving (n : Nat) (peerStep : (Fin n → Nat) → (Fin n → Nat)) : Prop :=
  ∀ (s₀ : Nat) (b : Fin n → Nat), (∀ i : Fin n, b i = s₀) → ∀ i : Fin n, peerStep b i = s₀

def peerOrbit (n : Nat) (peerStep : (Fin n → Nat) → (Fin n → Nat)) (b₀ : Fin n → Nat) :
    Nat → (Fin n → Nat)
  | 0 => b₀
  | t + 1 => peerStep (peerOrbit n peerStep b₀ t)

/-- **Unanimous Peer Consensus Freezes at `s₀` Regardless of World Drift:** -/
theorem peer_consensus_preserves_unanimous_symbol {n : Nat}
    (peerStep : (Fin n → Nat) → (Fin n → Nat)) (hUnan : UnanimityPreserving n peerStep)
    (b₀ : Fin n → Nat) (s₀ : Nat) (hInit : ∀ i, b₀ i = s₀) :
    ∀ t i, peerOrbit n peerStep b₀ t i = s₀
  | 0, i => hInit i
  | t + 1, i => hUnan s₀ (peerOrbit n peerStep b₀ t) (peer_consensus_preserves_unanimous_symbol peerStep hUnan b₀ s₀ hInit t) i

/-- Network update where agent `i₀` reads the external world directly while peers copy peers. -/
def anchoredOrbit (n : Nat) (peerStep : (Fin n → Nat) → (Fin n → Nat))
    (world : Nat → Nat) (i₀ : Fin n) [DecidableEq (Fin n)] (b₀ : Fin n → Nat) :
    Nat → (Fin n → Nat)
  | 0 => b₀
  | t + 1 => fun i => if i = i₀ then world t else peerStep (anchoredOrbit n peerStep world i₀ b₀ t) i

/-- **Multi-Agent Echo Chamber vs. Anchored Witness:**
Whenever `world t ≠ s₀` for `t ≥ t_drift`:
1. In the peer-only unanimous network, peer disagreement is `0` everywhere (`b_t i = b_t j`), yet
   every agent errs against the world (`b_t i ≠ world t`) for all `t ≥ t_drift`;
2. The ground-coupled anchor `i₀` tracks `world t` exactly at `t + 1`. -/
theorem echo_chamber_unanimous_drift_vs_anchored_dissent {n : Nat} [DecidableEq (Fin n)]
    (peerStep : (Fin n → Nat) → (Fin n → Nat)) (hUnan : UnanimityPreserving n peerStep)
    (b₀ : Fin n → Nat) (s₀ : Nat) (hInit : ∀ i, b₀ i = s₀)
    (world : Nat → Nat) (t_drift : Nat) (hDrift : ∀ t, t_drift ≤ t → world t ≠ s₀)
    (i₀ : Fin n) :
    (∀ t i j, peerOrbit n peerStep b₀ t i = peerOrbit n peerStep b₀ t j) ∧
    (∀ t, t_drift ≤ t → ∀ i, peerOrbit n peerStep b₀ t i ≠ world t) ∧
    (∀ t, anchoredOrbit n peerStep world i₀ b₀ (t + 1) i₀ = world t) := by
  have hFix := peer_consensus_preserves_unanimous_symbol peerStep hUnan b₀ s₀ hInit
  refine ⟨fun t i j => (hFix t i).trans (hFix t j).symm, fun t ht i => ?_, fun t => ?_⟩
  · rw [hFix t i]; exact Ne.symm (hDrift t ht)
  · show (if i₀ = i₀ then world t else _) = world t
    rw [if_pos rfl]

/-- Whenever `n ≥ 2` admits another peer `j ≠ i₀` and `world 0 ≠ s₀`, anchoring `i₀` immediately
breaks unanimous false agreement (`anchoredOrbit ... 1 i₀ ≠ anchoredOrbit ... 1 j`). -/
theorem echo_chamber_anchored_breaks_unanimity {n : Nat} [DecidableEq (Fin n)]
    (peerStep : (Fin n → Nat) → (Fin n → Nat)) (hUnan : UnanimityPreserving n peerStep)
    (b₀ : Fin n → Nat) (s₀ : Nat) (hInit : ∀ i, b₀ i = s₀)
    (world : Nat → Nat) (hDrift0 : world 0 ≠ s₀) (i₀ j : Fin n) (hjNe : j ≠ i₀) :
    anchoredOrbit n peerStep world i₀ b₀ 1 i₀ = world 0 ∧
    anchoredOrbit n peerStep world i₀ b₀ 1 j = s₀ ∧
    anchoredOrbit n peerStep world i₀ b₀ 1 i₀ ≠ anchoredOrbit n peerStep world i₀ b₀ 1 j := by
  have hI0 : anchoredOrbit n peerStep world i₀ b₀ 1 i₀ = world 0 := by
    show (if i₀ = i₀ then world 0 else _) = world 0
    rw [if_pos rfl]
  have hPeer0 : peerStep b₀ j = s₀ := hUnan s₀ b₀ hInit j
  have hJ : anchoredOrbit n peerStep world i₀ b₀ 1 j = s₀ := by
    show (if j = i₀ then world 0 else peerStep (anchoredOrbit n peerStep world i₀ b₀ 0) j) = s₀
    rw [if_neg hjNe]
    exact hPeer0
  refine ⟨hI0, hJ, ?_⟩
  rw [hI0, hJ]
  exact hDrift0

/-- Concrete inhabited `2`-agent `UnanimityPreserving` echo chamber vs. anchored dissent witness. -/
theorem echo_chamber_concrete_witness :
    let copyFirst : (Fin 2 → Nat) → (Fin 2 → Nat) := fun b _ => b ⟨0, by decide⟩
    let i₀ : Fin 2 := ⟨0, by decide⟩
    let i₁ : Fin 2 := ⟨1, by decide⟩
    UnanimityPreserving 2 copyFirst ∧
    (∀ t i, peerOrbit 2 copyFirst (fun _ => 0) t i = 0) ∧
    anchoredOrbit 2 copyFirst (fun _ => 1) i₀ (fun _ => 0) 1 i₀ ≠
      anchoredOrbit 2 copyFirst (fun _ => 1) i₀ (fun _ => 0) 1 i₁ := by
  let copyFirst : (Fin 2 → Nat) → (Fin 2 → Nat) := fun b _ => b ⟨0, by decide⟩
  have hUnan : UnanimityPreserving 2 copyFirst := fun s₀ b hb _ => hb ⟨0, by decide⟩
  have hCons := peer_consensus_preserves_unanimous_symbol copyFirst hUnan (fun _ => 0) 0 (fun _ => rfl)
  have hBrk := echo_chamber_anchored_breaks_unanimity copyFirst hUnan (fun _ => 0) 0
    (fun _ => rfl) (fun _ => 1) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  exact ⟨hUnan, hCons, hBrk.2.2⟩

/-! ## 5. Coupled Cross-Boundary Symbolic Mis-Trigger × 止戈 (`StoppingConflictCore` Join) -/

/-- A cross-boundary symbolic mis-trigger: Org A emits a benign symbol `s_A` (`valA s_A = true`)
that Org B's threat detector misreads as hostile (`valB s_A = false`). -/
structure CrossBoundaryMismatch (SymA : Type) where
  benignSym : SymA
  valA : SymA → Bool
  valB : SymA → Bool
  hBenignA : valA benignSym = true
  hMisreadB : valB benignSym = false

/-- Two-branch symbolic reaction process parameterized by decoded benignity (`decodedBenign`):
if decoded cleanly (`true`), stay peaceful forever; under misreading (`false`), choosing `useZhige = true`
runs `zhigeReopeningProcess`, whereas `useZhige = false` runs `grimTriggerWarProcess`. -/
def valenceReactionProcess (decodedBenign : Bool) (useZhige : Bool) :
    Process DefenseMode Unit where
  step mode a next :=
    if decodedBenign then
      next = DefenseMode.peace
    else if useZhige then
      zhigeReopeningProcess.step mode a next
    else
      grimTriggerWarProcess.step mode a next

/-- When Org B decodes the benign symbol cleanly (`decodedBenign = true`), `valenceReactionProcess`
stays eternally in `.peace` regardless of `useZhige`. -/
theorem valenceReactionProcess_clean_stays_peace (useZhige : Bool) :
    Viability.Kernel (valenceReactionProcess true useZhige) (fun m => m = .peace) .peace :=
  Viability.Certificate.kernel ⟨fun _ h => h, fun _ _ _ h _ => h⟩ rfl

/-- Coupled defense transition driven directly by Org B's valence readout `M.valB M.benignSym` via
`valenceReactionProcess`: under misreading (`M.hMisreadB : valB benignSym = false`), `useZhige`
selects between grim-trigger war and reopening `止戈`. -/
def mismatchReactionProcess {SymA : Type} (M : CrossBoundaryMismatch SymA) (useZhige : Bool) :
    Process DefenseMode Unit :=
  valenceReactionProcess (M.valB M.benignSym) useZhige

/-- **Coupled Cross-Boundary Mis-Trigger vs. Reopening 止戈 (`StoppingConflictCore` join):**
Given a benign symbolic mis-trigger `M` where `M.valB M.benignSym = false ≠ true = M.valA M.benignSym`:
1. Driving `mismatchReactionProcess M false` under `M.hMisreadB` reproduces `grimTriggerWarProcess`,
   satisfying `grimWarStaticGuard` while permanently closing `OpenFuture` to `.peace`;
2. Driving `mismatchReactionProcess M true` under `M.hMisreadB` reproduces `zhigeReopeningProcess`,
   never entering `permanentWar` and preserving `OpenFuture` back to `.peace` from every
   reachable deterrence posture (`zhigeReopening_never_war`, `zhigeReopening_preserves_openFuture`). -/
theorem cross_boundary_mistrigger_vs_zhige_reopening {SymA : Type} (M : CrossBoundaryMismatch SymA) :
    M.valA M.benignSym ≠ M.valB M.benignSym ∧
    (Viability.Kernel (mismatchReactionProcess M false) grimWarStaticGuard .peace ∧
     ¬ OpenFuture (mismatchReactionProcess M false) peaceTarget .peace) ∧
    (Viability.Kernel (mismatchReactionProcess M true) (fun m => m = .peace ∨ m = .deterrenceHold) .peace ∧
     OpenFuture (mismatchReactionProcess M true) peaceTarget .peace) := by
  have hDiff : M.valA M.benignSym ≠ M.valB M.benignSym := by
    rw [M.hBenignA, M.hMisreadB]; exact Bool.noConfusion
  have hToGrim : ∀ s a t, (mismatchReactionProcess M false).step s a t → grimTriggerWarProcess.step s a t := by
    intro s a t h
    dsimp [mismatchReactionProcess, valenceReactionProcess] at h
    rw [M.hMisreadB] at h
    exact h
  have hFromGrim : ∀ s a t, grimTriggerWarProcess.step s a t → (mismatchReactionProcess M false).step s a t := by
    intro s a t h
    dsimp [mismatchReactionProcess, valenceReactionProcess]
    rw [M.hMisreadB]
    exact h
  have hToZhige : ∀ s a t, (mismatchReactionProcess M true).step s a t → zhigeReopeningProcess.step s a t := by
    intro s a t h
    dsimp [mismatchReactionProcess, valenceReactionProcess] at h
    rw [M.hMisreadB] at h
    exact h
  have hFromZhige : ∀ s a t, zhigeReopeningProcess.step s a t → (mismatchReactionProcess M true).step s a t := by
    intro s a t h
    dsimp [mismatchReactionProcess, valenceReactionProcess]
    rw [M.hMisreadB]
    exact h
  have hGrimK : Viability.Kernel (mismatchReactionProcess M false) grimWarStaticGuard .peace :=
    fun t hreach => grimTriggerWar_guard_inv.reach (Reach.map (f := id) hToGrim hreach) trivial
  have hGrimClosed : ¬ OpenFuture (mismatchReactionProcess M false) peaceTarget .peace := by
    intro hOpen
    apply grimTriggerWar_loses_openFuture.2
    intro t hreach g hg
    obtain ⟨u, huReach, huG⟩ := hOpen t (Reach.map (f := id) hFromGrim hreach) g hg
    exact ⟨u, Reach.map (f := id) hToGrim huReach, huG⟩
  have hZhigeSafe : Viability.Kernel (mismatchReactionProcess M true) (fun m => m = .peace ∨ m = .deterrenceHold) .peace :=
    fun t hreach => zhigeReopening_never_war.reach (Reach.map (f := id) hToZhige hreach) (Or.inl rfl)
  have hZhigeOpen : OpenFuture (mismatchReactionProcess M true) peaceTarget .peace := by
    intro t hreach g hg
    obtain ⟨u, huReach, huG⟩ := zhigeReopening_preserves_openFuture t (Reach.map (f := id) hToZhige hreach) g hg
    exact ⟨u, Reach.map (f := id) hFromZhige huReach, huG⟩
  exact ⟨hDiff, ⟨hGrimK, hGrimClosed⟩, ⟨hZhigeSafe, hZhigeOpen⟩⟩

/-- Inhabited concrete `CrossBoundaryMismatch Bool` witness invoking `cross_boundary_mistrigger_vs_zhige_reopening`. -/
theorem cross_boundary_mismatch_concrete_witness :
    let M : CrossBoundaryMismatch Bool :=
      ⟨true, fun b => b, fun b => !b, rfl, rfl⟩
    ¬ OpenFuture (mismatchReactionProcess M false) peaceTarget .peace ∧
    OpenFuture (mismatchReactionProcess M true) peaceTarget .peace :=
  let M : CrossBoundaryMismatch Bool := ⟨true, fun b => b, fun b => !b, rfl, rfl⟩
  let h := cross_boundary_mistrigger_vs_zhige_reopening M
  ⟨h.2.1.2, h.2.2.2⟩

end SymbolicFlow
