import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.DonskerVaradhan
import OperationalSpace.WillemsDissipative
import OperationalSpace.Models.ClassicalL2
import OperationalSpace.Models.QuantumL3

/-!
# Core Kernel II — Single Unified Periodic Table (`OperationalSpace.PeriodicTable`)

Core Kernel II, 28 November 2026. The single unified Periodic Table of Core Kernel II
uniting substrate-universal laws (`L0`–`L3`), Model A (Classical `L2` & continuous Donsker–Varadhan),
Model B (Quantum `L3` non-commutative operator breaks), exact downward recovery, boundary
counterexamples, and an extensible `PeriodicDomainRow` schema for downstream domain packages
(`ScaleIrreducibility`, `GenerativeViability`, `OpenOntology`, `ConstructiveSynthesis`) — with
zero upward imports into `UniversalKernel.*`:

1. **Extensible Domain Row Schema (`PeriodicDomainRow`, `PeriodicDomainRow.Holds`):**
   Records `(universalLaw, classicalShift, quantumBreak, downwardRecovery, firewallHolds : Prop)`
   so domain packages plug concisely into the unified table without duplicating master tables.
2. **Quadrant I (`QuadrantIUniversal`, `quadrantI_universal`) — Universal across `L0`–`L3`:**
   5-line universal base-norm DPI (`OperationalChannel.baseDist_dpi`), contractive tube viability
   (`ContractiveTube.certifies_kernel`), Willems cyclic network viability and division-free
   quadratic small-gain (`CyclicNetwork.sublevel_certifies_kernel`,
   `quadratic_small_gain_certifies_kernel`), Helstrom distinguishability & information-disturbance
   (`abs_effect_diff_le_baseDist`, `incompatible_implies_instrument_disturbs`), and Firewall 2
   (`metaethical_firewall_universal`).
3. **Quadrant II (`QuadrantIIClassical`, `quadrantII_classical`) — Model A Classical `L2` & Donsker–Varadhan:**
   Direct `L2` Markov-kernel TV-DPI from `baseDist_dpi` (zero quantum/Cholesky detour), all four
   matrix-free Tier +1 classicality laws holding (`l2_all_effects_joint_compatible`,
   `l2_projective_instrument_nondisturbing`, `l2_bipartite_chsh_bounded`,
   `l2_universal_broadcastable`), and single-parameter `θ ∈ (0, ∞]` Donsker–Varadhan unifying
   `θ → 0⁺` expected loss, `θ = 1` Bayesian variational free energy, and `θ → +∞` worst-case loss.
4. **Quadrant III (`QuadrantIIIQuantum`, `quadrantIII_quantum`) — Model B Quantum `L3` Breaks:**
   Direct `L3` CPTP trace-distance DPI from `baseDist_dpi`, all four matrix-free Tier +1 breaks
   (`l3_pauli_not_joint_effect_compatible`, `l3_pauliZ_instrument_disturbs`,
   `l3_chsh_separable_vs_entangled`, `l3_no_universal_broadcasting_via_operational_dpi`), plus
   Type I commutant-drain blindness & subalgebra-widening healing (`commutant_drain_blind_to_local`,
   `widening_subalgebra_heals_blindness`).
5. **Quadrant IV (`QuadrantIVRecovery`, `quadrantIV_recovery`) — Exact Downward Recovery & Boundaries:**
   Commutative `L3 → L2` isometry (`l3_commutative_recovers_l2`), separable & diagonal quantum
   CHSH recovery, `θ → +∞` Donsker–Varadhan recovery of `L1` `GenerativeViability.totalBurden`,
   discrete `Nat` reserve-headroom Willems bridge (`reserve_headroom_is_willems`), and the
   non-separated cone boundary counterexample (`strict_pos_not_implies_separated`).
6. **The four quadrants together (`four_quadrants_hold`, `coreKernelRow`, `coreKernelRow_holds`):**
   the conjunction of the four separately proved quadrant theorems, and the canonical
   `PeriodicDomainRow` for Core Kernel II.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace OperationalSpace.PeriodicTable

open scoped BigOperators
open OperationalSpace
open OperationalSpace.Models.ClassicalL2
open OperationalSpace.Models.QuantumL3

/-! ## Section 1: Extensible Domain Row Interface -/

/-- Extensible Periodic Table row allowing any downstream domain package (`ScaleIrreducibility`,
`GenerativeViability`, `OpenOntology`, `ConstructiveSynthesis`) to register its universal law,
classical shift, quantum break, exact downward recovery, and metaethical firewall witness without
creating another monolithic Periodic Table. -/
structure PeriodicDomainRow where
  universalLaw : Prop
  classicalShift : Prop
  quantumBreak : Prop
  downwardRecovery : Prop
  firewallHolds : Prop

/-- Conjunction asserting all five components of a `PeriodicDomainRow`. -/
def PeriodicDomainRow.Holds (row : PeriodicDomainRow) : Prop :=
  row.universalLaw ∧ row.classicalShift ∧ row.quantumBreak ∧
    row.downwardRecovery ∧ row.firewallHolds

/-! ## Section 2: The Four Quadrants of the Unified Periodic Table -/

/-- **Quadrant I (Universal across `L0`–`L3`):**
Base-norm DPI, contractive tube viability, Willems cyclic network viability & division-free
quadratic small-gain, Helstrom operational distinguishability & information-disturbance, and
the metaethical firewall (`metaethical_firewall_universal`). -/
abbrev QuadrantIUniversal : Prop :=
  -- (I.1) Universal 5-line base-norm state-distance DPI
  (∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
      {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
      (Φ : OperationalChannel B₁ B₂) (ρ σ : State B₁),
      B₂.baseDist (Φ.applyState ρ).val (Φ.applyState σ).val ≤ B₁.baseDist ρ.val σ.val) ∧
  -- (I.2) Real contractive tube certifies eternal L0 Becoming.Viability.Kernel
  (∀ {S : Type} (T : ContractiveTube S) {s : S},
      T.tubeSet s → Becoming.Viability.Kernel (detProcess T.step) T.viable s) ∧
  -- (I.3) Willems arbitrary cyclic network viability & division-free quadratic small-gain
  ((∀ {ι : Type} [Fintype ι] (N : Willems.CyclicNetwork.{0, 0, 0, 0} ι) (R : ℝ)
      {guard : (∀ i, N.X i) → Prop},
      (∀ x, N.totalStorage x ≤ R → guard x) →
      ∀ {x : ∀ i, N.X i}, N.totalStorage x ≤ R →
      Becoming.Viability.Kernel N.networkProcess guard x) ∧
   (∀ {X₁ X₂ : Type} (C₁ : Willems.RelDissipative X₁ ℝ ℝ) (C₂ : Willems.RelDissipative X₂ ℝ ℝ)
      (γ₁ γ₂ R : ℝ),
      0 ≤ γ₁ → 0 ≤ γ₂ → γ₁ * γ₂ ≤ 1 →
      (∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2) →
      (∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2) →
      ∀ {guard : X₁ × X₂ → Prop},
      (∀ x, Willems.smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x) →
      ∀ {x : X₁ × X₂}, Willems.smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R →
      Becoming.Viability.Kernel (Willems.crossFeedbackProcess C₁ C₂) guard x)) ∧
  -- (I.4) Universal Helstrom bound & matrix-free information-disturbance link
  ((∀ {V : Type} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
      (e : Effect B) (ρ σ : State B),
      |e.eval ρ - e.eval σ| ≤ B.baseDist ρ.val σ.val) ∧
   (∀ {V : Type} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
      {I : OperationalInstrument B Bool} {f : Effect B},
      ¬ JointEffectCompatible B (I.branchEffect true) f → ¬ InstrumentNonDisturbing B I)) ∧
  -- (I.5) Firewall 2: no inhabited descriptive/viability law entails Becoming.Unrestricted
  (∀ {Pos F D : Type} (w : MetaethicalFirewallWitness Pos F D),
      ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted w.adverseEval)

/-- **Quadrant II (Model A — Classical `L2` & Continuous Donsker–Varadhan):**
Direct `L2` Markov-kernel TV-DPI from `baseDist_dpi`, all four matrix-free Tier +1 classicality
predicates holding universally, and single-parameter `θ ∈ (0, ∞]` Donsker–Varadhan unifying
`θ → 0⁺` expected loss, `θ = 1` Bayesian variational free energy, and `θ → +∞` worst-case loss. -/
abbrev QuadrantIIClassical : Prop :=
  -- (II.1) Direct L2 TV-DPI via baseDist_dpi (zero quantum detour)
  (∀ {U V : Type} [Fintype U] [Fintype V]
      (K : ObservationalFidelity.FinKernel U V) (p q : ObservationalFidelity.FinDist U),
      ObservationalFidelity.tvDist (ObservationalFidelity.pushKernel K p)
        (ObservationalFidelity.pushKernel K q) ≤ ObservationalFidelity.tvDist p q) ∧
  -- (II.2) All four matrix-free Tier +1 classicality properties hold on L2
  ((∀ {U : Type} [Fintype U] (e f : Effect (classicalBaseNormSpace U)),
      JointEffectCompatible (classicalBaseNormSpace U) e f) ∧
   (∀ {U κ : Type} [Fintype U] [Fintype κ] [DecidableEq κ] (obs : U → κ),
      InstrumentNonDisturbing (classicalBaseNormSpace U) (classicalReadoutInstrument obs)) ∧
   (∀ (U V : Type) [Fintype U] [Fintype V],
      CHSHBounded (classicalBipartiteComposite U V) (fun _ => True)) ∧
   (∀ (U : Type) [Fintype U] [DecidableEq U],
      StateBroadcastable (classicalBipartiteComposite U U) (fun _ => True)
        (classicalBroadcastChannel U))) ∧
  -- (II.3) Single-parameter θ ∈ (0, ∞] Donsker–Varadhan unification
  ((∀ {U : Type} (S : Finset U) (π ℓ : U → ℝ),
      DonskerVaradhan.IsFullSupportPrior S π →
      Filter.Tendsto (fun θ => DonskerVaradhan.riskSensitiveValue S π ℓ θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ u ∈ S, π u * ℓ u))) ∧
   (∀ {U : Type} (S : Finset U) (π lik q : U → ℝ),
      DonskerVaradhan.IsFullSupportPrior S π → (∀ u ∈ S, 0 < lik u) →
      (-DonskerVaradhan.dvObjective S π (fun u => Real.log (lik u)) 1 q =
        Becoming.FreeEnergy.freeEnergy S q (fun u => π u * lik u)) ∧
      (-DonskerVaradhan.riskSensitiveValue S π (fun u => Real.log (lik u)) 1 =
        Becoming.FreeEnergy.surprisal (∑ u ∈ S, π u * lik u)) ∧
      (∀ u ∈ S, DonskerVaradhan.tiltedLaw S π (fun u => Real.log (lik u)) 1 u =
        Becoming.FreeEnergy.posterior S (fun u => π u * lik u) u)) ∧
   (∀ {U : Type} (S : Finset U) (hNe : S.Nonempty) (π ℓ : U → ℝ),
      DonskerVaradhan.IsFullSupportPrior S π →
      Filter.Tendsto (fun θ => DonskerVaradhan.riskSensitiveValue S π ℓ θ)
        Filter.atTop (nhds (S.sup' hNe ℓ))) ∧
   (let S : Finset Bool := Finset.univ
    let π : Bool → ℝ := fun _ => (1 / 2 : ℝ)
    let ℓ : Bool → ℝ := fun b => if b then 1 else 0
    have hNe : S.Nonempty := ⟨false, Finset.mem_univ false⟩
    DonskerVaradhan.IsFullSupportPrior S π ∧
      (∑ u ∈ S, π u * ℓ u) = (1 / 2 : ℝ) ∧
      S.sup' hNe ℓ = (1 : ℝ) ∧
      (∑ u ∈ S, π u * ℓ u) < DonskerVaradhan.riskSensitiveValue S π ℓ 1 ∧
      DonskerVaradhan.riskSensitiveValue S π ℓ 1 < S.sup' hNe ℓ))

/-- **Quadrant III (Model B — Quantum `L3` Non-Commutative Breaks):**
Direct `L3` CPTP trace-distance DPI from `baseDist_dpi`, all four matrix-free Tier +1 breaks
(incompatibility, disturbance, a CHSH value `2 * √2 > 2` at one Bell state, Barnum pure-state
no-broadcasting),
plus Type I commutant-drain blindness & subalgebra-widening healing. -/
abbrev QuadrantIIIQuantum : Prop :=
  -- (III.1) Direct L3 CPTP traceDist-DPI via baseDist_dpi
  (∀ {ι m n : Type} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (Φ : QuantumOperatorLayer.KrausChannel ι m n)
      (ρ σ : QuantumOperatorLayer.DensityState m),
      QuantumOperatorLayer.traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤
        QuantumOperatorLayer.traceDist ρ σ) ∧
  -- (III.2) All four matrix-free Tier +1 breaks on quantumBaseNormSpace (Fin 2)
  ((¬ JointEffectCompatible (quantumBaseNormSpace (Fin 2)) projZ0Effect projXPlusEffect) ∧
   (¬ InstrumentNonDisturbing (quantumBaseNormSpace (Fin 2)) pauliZLudersInstrument) ∧
   (CHSHBounded (quantumBipartiteComposite (Fin 2) (Fin 2)) QuantumSeparable ∧
     ¬ CHSHBounded (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True)) ∧
   (∀ {ι : Type} [Fintype ι]
      (Φ : QuantumOperatorLayer.KrausChannel ι (Fin 2) (Fin 2 × Fin 2)),
      ¬ StateBroadcastable (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True)
        (krausOperationalChannel Φ))) ∧
  -- (III.3) Type I commutant-drain blindness & boundary widening healing
  ((∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
      (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
      [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
      (κA : Type) [Fintype κA] [DecidableEq κA]
      (scale : ℕ)
      {HA : Matrix (QuantumOperatorLayer.SectorIdx I J) (QuantumOperatorLayer.SectorIdx I J) ℂ},
      HA ∈ QuantumOperatorLayer.localSubalgebra I J →
      ∀ (warnA : ℕ) (threshA : ℝ) (α₀ : Λ) {j₀ j₁ : J α₀}, j₀ ≠ j₁ →
      ∃ (B : Matrix (QuantumOperatorLayer.SectorIdx I J) (QuantumOperatorLayer.SectorIdx I J) ℂ)
        (ρ : QuantumOperatorLayer.DensityState (QuantumOperatorLayer.SectorIdx I J))
        (Ψ : QuantumOperatorLayer.DistA' I J ((α : Λ) × J α)),
        QuantumOperatorLayer.IsHermitian B ∧
        B ∈ QuantumOperatorLayer.commutantSubalgebra I J ∧
        B ∉ QuantumOperatorLayer.centerAlgebra I J ∧
        (∀ A ∈ QuantumOperatorLayer.localSubalgebra I J,
          (A * Ψ.val.apply ρ.mat).trace = (A * ρ.mat).trace) ∧
        (QuantumOperatorLayer.inducedLocalComponent I J κA scale HA warnA threshA).drawInt
          (Ψ.val.applyDensity ρ, 0) =
          (QuantumOperatorLayer.inducedLocalComponent I J κA scale HA warnA threshA).drawInt
            (ρ, 0) ∧
        (QuantumOperatorLayer.inducedLocalComponent I J κA scale HA warnA threshA).drawExt
          (Ψ.val.applyDensity ρ, 0) =
          (QuantumOperatorLayer.inducedLocalComponent I J κA scale HA warnA threshA).drawExt
            (ρ, 0) ∧
        ((QuantumOperatorLayer.inducedLocalComponent I J κA scale HA warnA threshA).favours
          (Ψ.val.applyDensity ρ, 0) ↔
          (QuantumOperatorLayer.inducedLocalComponent I J κA scale HA warnA threshA).favours
            (ρ, 0)) ∧
        (B * ρ.mat).trace.re = 1 ∧
        (B * Ψ.val.apply ρ.mat).trace.re = 0) ∧
   (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
      (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
      [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
      (κA κA' : Type) [Fintype κA] [DecidableEq κA] [Fintype κA'] [DecidableEq κA']
      (scale warnA' : ℕ) (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁),
      (∀ S₁ S₂ : StarSubalgebra ℂ
          (Matrix (QuantumOperatorLayer.SectorIdx I J) (QuantumOperatorLayer.SectorIdx I J) ℂ),
        S₁ ≤ S₂ →
        StarSubalgebra.centralizer ℂ
          (S₂ : Set (Matrix (QuantumOperatorLayer.SectorIdx I J)
            (QuantumOperatorLayer.SectorIdx I J) ℂ)) ≤
        StarSubalgebra.centralizer ℂ
          (S₁ : Set (Matrix (QuantumOperatorLayer.SectorIdx I J)
            (QuantumOperatorLayer.SectorIdx I J) ℂ))) ∧
      (let B := QuantumOperatorLayer.drainWitnessOp I J α₀ j₀ j₁
       let A₂ := QuantumOperatorLayer.localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
       let Ψ := QuantumOperatorLayer.commutantPinchChannel I J
       let ρ := QuantumOperatorLayer.drainWitnessState I J α₀ hne
       let safeState := Ψ.val.applyDensity ρ
       QuantumOperatorLayer.localSubalgebra I J ≤ A₂ ∧
       B ∈ A₂ ∧
       StarSubalgebra.centralizer ℂ (A₂ : Set _) ≤ QuantumOperatorLayer.commutantSubalgebra I J ∧
       Ψ.val.kraus ⟨α₀, j₀⟩ ∉ StarSubalgebra.centralizer ℂ (A₂ : Set _) ∧
       let Cw := QuantumOperatorLayer.widenedLocalComponent I J κA scale B safeState
       let C' := QuantumOperatorLayer.inducedCommutantComponent I J κA' scale 0 warnA' 1
       Cw.emitAlarm (Ψ.val.applyDensity ρ, 0) (Cw.drawInt (Ψ.val.applyDensity ρ, 0)) = true ∧
       Nonempty (Becoming.OpenComposition.InterfaceContract
         (Becoming.OpenComposition.OpenComponent.compose Cw C') ((ρ, 0), (ρ, 0))))))

/-- **Quadrant IV (Exact Downward Recovery & Boundary Separation):**
Commutative `L3 → L2` isometry (`l3_commutative_recovers_l2`), separable & diagonal quantum
CHSH recovery, `θ → +∞` Donsker–Varadhan recovery of `L1` `GenerativeViability.totalBurden`,
discrete `Nat` reserve-headroom Willems bridge (`reserve_headroom_is_willems`), and the
strict-positivity vs. separation cone counterexample (`strict_pos_not_implies_separated`). -/
abbrev QuadrantIVRecovery : Prop :=
  -- (IV.1) Commutative L3 → L2 vector and state isometry
  (∀ {U : Type} [Fintype U] [DecidableEq U],
      (∀ f : U → ℝ,
        (quantumBaseNormSpace U).baseNorm ((diagEmbedChannel U).map f) =
          (classicalBaseNormSpace U).baseNorm f) ∧
      (∀ p q : ObservationalFidelity.FinDist U,
        (quantumBaseNormSpace U).baseDist
          ((diagEmbedChannel U).applyState (finDistToState p)).val
          ((diagEmbedChannel U).applyState (finDistToState q)).val =
        (classicalBaseNormSpace U).baseDist
          (finDistToState p).val (finDistToState q).val) ∧
      (∀ p q : ObservationalFidelity.FinDist U,
        QuantumOperatorLayer.traceDist
          (QuantumOperatorLayer.diagState p) (QuantumOperatorLayer.diagState q) =
          ObservationalFidelity.tvDist p q)) ∧
  -- (IV.2) Separable quantum CHSH ≤ 2 recovery (including all diagonal bipartite states)
  (CHSHBounded (quantumBipartiteComposite (Fin 2) (Fin 2)) QuantumSeparable ∧
   (∀ p : ObservationalFidelity.FinDist (Fin 2 × Fin 2),
      QuantumSeparable (densityToState (QuantumOperatorLayer.diagState p)))) ∧
  -- (IV.3) θ → +∞ Donsker–Varadhan + finite action min recovers L1 GenerativeViability.totalBurden
  (∀ {U Act : Type} [DecidableEq U] [DecidableEq Act]
      (xs : List U) (acts : List Act) (hActs : acts ≠ [])
      (stepDraw : U → Act → Nat) (ifaceDraw : GenerativeViability.Partition U → Nat)
      (O : GenerativeViability.Partition U) (b : Nat)
      (_hFibNe : GenerativeViability.fiber xs O b ≠ [])
      (π : U → ℝ)
      (_hπ : DonskerVaradhan.IsFullSupportPrior (GenerativeViability.fiber xs O b).toFinset π),
      let F := (GenerativeViability.fiber xs O b).toFinset
      let hActsNe : acts.toFinset.Nonempty := DonskerVaradhan.listToFinset_nonempty hActs
      let actValue : ℝ → Act → ℝ := fun θ a =>
        DonskerVaradhan.riskSensitiveValue F π (fun u => (stepDraw u a : ℝ)) θ +
          (ifaceDraw O : ℝ)
      ∃ v : Nat,
        GenerativeViability.totalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O b =
          .fin v ∧
        Filter.Tendsto (fun θ => acts.toFinset.inf' hActsNe (actValue θ))
          Filter.atTop (nhds (v : ℝ))) ∧
  -- (IV.4) Discrete Nat reserve-headroom dynamics is an exact Willems dissipative component
  (∀ (res res' draw renewal floor : Nat),
      draw ≤ res + renewal → res' = res + renewal - draw →
      Willems.reserveComponent.step res (draw, renewal) res' ∧
      Willems.reserveComponent.storage res' - Willems.reserveComponent.storage res ≤
        Willems.reserveComponent.supplyRate (draw, renewal)
          (Willems.reserveComponent.out res (draw, renewal)) ∧
      (Willems.reserveComponent.storage res ≤ -(floor : ℝ) ↔ floor ≤ res)) ∧
  -- (IV.5) Boundary counterexample: strict positivity of unit on Pos \ {0} does not imply separation
  (∃ B : BaseNormSpace (ℝ × ℝ),
      (∀ v : ℝ × ℝ, B.Pos v → v ≠ 0 → 0 < B.unit v) ∧ ¬ B.IsSeparated)

/-! ## Section 3: Proofs of the Four Quadrants & Master Unified Periodic Table -/

theorem quadrantI_universal : QuadrantIUniversal :=
  ⟨fun Φ ρ σ => Φ.baseDist_dpi ρ σ,
   fun T _ hs => T.certifies_kernel hs,
   ⟨fun N R _ hGuard _ hx => N.sublevel_certifies_kernel R hGuard hx,
    fun C₁ C₂ γ₁ γ₂ R hγ₁ hγ₂ hProd hSup₁ hSup₂ _ hGuard _ hx =>
      Willems.quadratic_small_gain_certifies_kernel C₁ C₂ γ₁ γ₂ R
        hγ₁ hγ₂ hProd hSup₁ hSup₂ hGuard hx⟩,
   ⟨fun e ρ σ => abs_effect_diff_le_baseDist e ρ σ,
    fun hIncomp => incompatible_implies_instrument_disturbs hIncomp⟩,
   fun w => metaethical_firewall_universal w⟩

theorem quadrantII_classical : QuadrantIIClassical :=
  ⟨fun K p q => l2_kernel_tv_dpi_via_baseNorm K p q,
   ⟨fun e f => l2_all_effects_joint_compatible e f,
    fun obs => l2_projective_instrument_nondisturbing obs,
    fun U V => l2_bipartite_chsh_bounded U V,
    fun U => l2_universal_broadcastable U⟩,
   ⟨fun S π ℓ hπ => DonskerVaradhan.tendsto_riskSensitiveValue_zero_right S π ℓ hπ,
    fun S π lik q hπ hlik => DonskerVaradhan.dv_at_one_recovers_freeEnergy S π lik q hπ hlik,
    fun S hNe π ℓ hπ => DonskerVaradhan.tendsto_riskSensitiveValue_atTop S hNe π ℓ hπ,
    DonskerVaradhan.interpolation_strict_witness⟩⟩

theorem quadrantIII_quantum : QuadrantIIIQuantum :=
  ⟨fun Φ ρ σ => l3_kraus_traceDist_dpi_via_baseNorm Φ ρ σ,
   ⟨l3_pauli_not_joint_effect_compatible,
    l3_pauliZ_instrument_disturbs,
    l3_chsh_separable_vs_entangled,
    fun Φ => l3_no_universal_broadcasting_via_operational_dpi Φ⟩,
   ⟨fun I J _ _ _ _ _ _ κA _ _ scale _ hHA warnA threshA α₀ _ _ hne =>
      QuantumOperatorLayer.commutant_drain_blind_to_local I J κA scale hHA warnA threshA α₀ hne,
    fun I J _ _ _ _ _ _ κA κA' _ _ _ _ scale warnA' α₀ _ _ hne =>
      QuantumOperatorLayer.widening_subalgebra_heals_blindness I J κA κA' scale warnA' α₀ hne⟩⟩

theorem quadrantIV_recovery : QuadrantIVRecovery :=
  ⟨l3_commutative_recovers_l2,
   ⟨l3_chsh_separable_vs_entangled.1,
    fun p => by
      change QuantumOperatorLayer.IsSeparable
        (stateToDensity (densityToState (QuantumOperatorLayer.diagState p)))
      rw [stateToDensity_densityToState]
      exact QuantumOperatorLayer.diagState_prod_isSeparable p⟩,
   fun xs acts hActs stepDraw ifaceDraw O b hFibNe π hπ =>
     DonskerVaradhan.dv_atTop_min_act_recovers_totalBurden
       xs acts hActs stepDraw ifaceDraw O b hFibNe π hπ,
   fun res res' draw renewal floor hLe hStep =>
     Willems.reserve_headroom_is_willems res res' draw renewal floor hLe hStep,
   strict_pos_not_implies_separated⟩

/-- **The four quadrants of Core Kernel II hold (`four_quadrants_hold`):**
the conjunction of the four separately proved quadrant theorems:
- **Quadrant I:** Theorems across `L0`–`L3` (5-line base-norm DPI, contractive tubes,
  Willems cyclic networks & division-free small-gain, Helstrom & information-disturbance, Firewall 2).
- **Quadrant II:** Model A — Classical `L2` direct TV-DPI, all four Tier +1 classicality predicates,

  and single-parameter `θ ∈ (0, ∞]` Donsker–Varadhan unification.
- **Quadrant III:** Model B — Quantum `L3` direct trace-distance DPI, all four Tier +1 breaks,
  and Type I commutant-drain blindness & widening healing.
- **Quadrant IV:** Exact downward recovery (`L3 → L2` isometry, separable/diagonal CHSH recovery,
  `θ → +∞` Donsker–Varadhan `→ L1 totalBurden`, `Nat` reserve-headroom `→` Willems) and
  cone-separation boundary counterexample. -/
theorem four_quadrants_hold :
    QuadrantIUniversal ∧ QuadrantIIClassical ∧ QuadrantIIIQuantum ∧ QuadrantIVRecovery :=
  ⟨quadrantI_universal, quadrantII_classical, quadrantIII_quantum, quadrantIV_recovery⟩

/-- Canonical Core Kernel II row registered in the extensible `PeriodicDomainRow` schema. -/
def coreKernelRow : PeriodicDomainRow where
  universalLaw := QuadrantIUniversal
  classicalShift := QuadrantIIClassical
  quantumBreak := QuadrantIIIQuantum
  downwardRecovery := QuadrantIVRecovery
  firewallHolds :=
    ∀ {Pos F D : Type} (w : MetaethicalFirewallWitness Pos F D),
      ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted w.adverseEval

/-- Verification that `coreKernelRow` satisfies `PeriodicDomainRow.Holds`. -/
theorem coreKernelRow_holds : coreKernelRow.Holds :=
  ⟨quadrantI_universal, quadrantII_classical, quadrantIII_quantum, quadrantIV_recovery,
   fun w => metaethical_firewall_universal w⟩

end OperationalSpace.PeriodicTable
