import ScaleIrreducibility.Core
import ScaleIrreducibility.ContinuousMargin
import ScaleIrreducibility.OperatorBoundary
import UniversalKernel.ClassicalitySeparations
import UniversalKernel.Instances

/-!
# The Four Quadrants of Scale Irreducibility & the Constructive Hierarchy (`ScaleIrreducibility.FourQuadrants`)

27 November 2026; unified across `#22 ScaleIrreducibility` and `#20 UniversalKernel`.
Single canonical cross-layer conjunction uniting `L0`/`L1` (`Becoming.Viability`, `ScaleIrreducibility.Core`,
`0` axioms), `L2` (`ScaleIrreducibility.ContinuousMargin`), and `L3`
(`UniversalKernel.ClassicalitySeparations` + `ScaleIrreducibility.OperatorBoundary`) across four quadrants:
1. **Universal across `L0` / `L1` / `L2` / `L3`:** anti-ranking against crossed contexts (`L1`/`L2`/`L3`),
   unified `CatalyticRateLive` scale-lift hierarchy (`k → k + 1` + `catalyticRate_anti_ranking`),
   `ε < 1/2` summary cardinality/bit bounds `(m + 1) ^ k` (`k * bits (m + 1)`), greedy `Optimum.Room`
   drain directly blocking `separator k` on `scaleProfile k`, `ContractiveTube` viability kernel
   certification, and `not_entails`.
2. **`L1 → L2` continuous/probabilistic shifts:** convex randomization lifts worst-case `0 → 1 / 2`
   capped at `≤ 1 / 2 < 1`, zero-TV concealment at scale `k` vs `1` at `k + 1` (`CatalyticRateLive`),
   Dobrushin viability transfer, and exact classical state broadcasting
   (`UniversalKernel.l2_classical_universal_broadcastable`).
3. **`L2 → L3` non-commutative breaks (all 4 `UniversalKernel` Tier +1 predicates + scale-lift jumps):**
   `¬ JointPOVMCompatiblePair` and `¬ ProjectiveNonDisturbing` on `(Z, X)`, `¬ UniversalBellLocality`
   and entangled Bell `localAndBasisSummary` failure (`CHSH = 2 * √2 > 2`), no universal quantum
   cloning (`UniversalKernel.l3_no_universal_quantum_cloning`), and non-commutative Type I
   (`I = J = Fin 2`) edge-mode growth + commutant blindness healed by `1 ≤ scale` widening.
4. **Exact degeneration:** `ε = 0` approximate indicator summary recovers `L1` `ExactSummary`, and
   commutative/diagonal `L3` states recover `L2` `tvDist`, `UniversalBellLocality` (`CHSH ≤ 2`), and `A = A'`.
-/

namespace Becoming.ScaleIrreducibility.FourQuadrants

open scoped Matrix Kronecker BigOperators
open Becoming
open Becoming.ScaleIrreducibility
open Becoming.ScaleIrreducibility.ContinuousMargin
open Becoming.ScaleIrreducibility.OperatorBoundary
open QuantumOperatorLayer
open ObservationalFidelity

/-- **Unified `L0–L3` Master cross-layer conjunction (`scaleIrreducibility_four_quadrants_hold`):**
Synthesizes the universal `L0–L3` laws, the `L1 → L2` probabilistic shifts and classical broadcasting,
all four `UniversalKernel.ClassicalitySeparations` Tier +1 `L2 → L3` separations alongside recursive scale-lift
and Type I edge-mode breaks, and the exact downward recovery maps in one theorem. -/
theorem scaleIrreducibility_four_quadrants_hold :
    -- Quadrant I: Universal across L0, L1, L2, and L3
    ((∀ (α V : Type) (P : TotalPreorder V) (Viab : α → α → Prop) {a b : α},
        Viab a b → ¬ Viab a a → ¬ Viab b b →
        ∀ (J : α → V) (Cert : V → V → Prop), UpwardClosed P Cert →
        ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y))) ∧
      (∀ (C S : Type) [Fintype S] [DecidableEq S] (margin : C → S → ℝ)
          (le : FinDist S → FinDist S → Prop), (∀ μ ν, le μ ν ∨ le ν μ) →
        ∀ {c d : C} {a b : S}, margin c b < margin c a → margin d a < margin d b →
        ¬ (∀ x μ ν, le μ ν → expectedMargin margin x μ ≤ expectedMargin margin x ν)) ∧
      (∀ le : DensityState (Fin 2) → DensityState (Fin 2) → Prop, (∀ ρ σ, le ρ σ ∨ le σ ρ) →
        ¬ (∀ c ρ σ, le ρ σ →
          qMargin (fun b : Bool => if b then projXPlus else projZ0) c ρ ≤
            qMargin (fun b : Bool => if b then projXPlus else projZ0) c σ)) ∧
      (∀ (k m : Nat), ∀ {ε : ℝ}, ε < 1 / 2 →
          ∀ {Q : Type} [DecidableEq Q] (q : List Nat → Q) (codes : Finset Q),
        (∀ w, w ∈ allWords k m → q w ∈ codes) →
        ApproxSummary (catalyticRateMargin k m) q ε →
        (m + 1) ^ k ≤ codes.card ∧ (k : ℝ) * bits (m + 1 : ℝ) ≤ bits (codes.card : ℝ)) ∧
      (∀ k : Nat, AlikeWithinDepthSeparatedAtNext k) ∧
      (∀ (k : Nat), 2 ≤ k → ∀ le : List Nat → List Nat → Prop, (∀ u v, le u v ∨ le v u) →
        ¬ SafeOrder (fun ctx u => RateContextWithin k ctx ∧ CatalyticRateLive ctx u) le) ∧
      (∀ (k : Nat) {better : (Bool → Nat) → (Bool → Nat) → Prop} {eligible : (Bool → Nat) → Prop},
        Optimum.Rising [false] better → Optimum.Room [false] [true] eligible →
        ∀ {o0 oOpt : Bool → Nat}, eligible o0 → o0 true = 0 →
          Requirement.Frontier eligible better oOpt →
          oOpt true = 0 ∧
          (∀ q, 0 < q → ¬ CatalyticRateLive ((separator k, k + 1), q) (scaleProfile k oOpt)) ∧
          (∀ oAlt : Bool → Nat, 1 ≤ oAlt true →
            CatalyticRateLive ((separator k, k + 1), 1) (scaleProfile k oAlt))) ∧
      (∀ {S : Type} (T : UniversalKernel.ContractiveTube S) {s : S},
        T.tubeSet s → Becoming.Viability.Kernel (UniversalKernel.detProcess T.step) T.viable s) ∧
      (¬ (∀ k : Nat, ∀ sig : Bool → Nat → Bool → Prop,
        AlikeWithinDepthSeparatedAtNext k → Unrestricted sig))) ∧
    -- Quadrant II: L1 -> L2 shifts (convex hedging 0 -> 1/2 <= 1/2, zero-TV split, Dobrushin, classical broadcast)
    (((0 : ℝ) < min (expectedMargin twoContextMargin false fairBool)
        (expectedMargin twoContextMargin true fairBool) ∧
      (∀ μ : FinDist Bool,
        min (expectedMargin twoContextMargin false μ)
            (expectedMargin twoContextMargin true μ) ≤ 1 / 2)) ∧
      (∀ k : Nat,
        (∀ ctx, RateContextWithin k ctx →
          tvDist (catalyticObsDist ctx (leftSystem k)) (catalyticObsDist ctx (rightSystem k)) = 0) ∧
        tvDist (catalyticObsDist ((separator k, k + 1), 1) (leftSystem k))
          (catalyticObsDist ((separator k, k + 1), 1) (rightSystem k)) = 1) ∧
      (∀ {U O : Type} [Fintype U] [Fintype O] (f : U → O) (K : FinKernel U U) (L : FinKernel O O)
          {α ε : ℝ}, 0 ≤ α → α < 1 → 0 ≤ ε →
          (∀ o o', tvDist (L o) (L o') ≤ α) → (∀ u, rowDefect f K L u ≤ ε) →
          ∀ (h : U → ℝ) (b : O → ℝ) {γ : ℝ}, (∀ u, |h u - b (f u)| ≤ γ) →
          (∀ o, 0 ≤ b o ∧ b o ≤ 1) → ∀ (n : Nat) (p0 : FinDist U) (lam0 : FinDist O),
          |∑ u, (iterKernel K n p0).w u * h u - ∑ o, (iterKernel L n lam0).w o * b o| ≤
            γ + α ^ n * tvDist (pushforward f p0) lam0 + ε / (1 - α)) ∧
      (∀ (U : Type) [Fintype U] [DecidableEq U],
        UniversalKernel.UniversalBroadcastable
          (UniversalKernel.finDistMarginalFst U)
          (UniversalKernel.finDistMarginalSnd U)
          (UniversalKernel.classicalDiagBroadcast U))) ∧
    -- Quadrant III: L2 -> L3 non-commutative breaks (4 UniversalKernel Tier +1 predicates + scale-lift & Type I jumps)
    ((comm pauliX pauliZ ≠ 0 ∧
      ¬ UniversalKernel.JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus ∧
      ¬ UniversalKernel.ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily ∧
      (pauliX * plusState.mat).trace = 1 ∧
      (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0) ∧
      (localAndBasisSummary bellPhiPlus = localAndBasisSummary bellPhiMinus ∧
        traceDist bellPhiPlus bellPhiMinus = 1 ∧
        (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 →
          ¬ ApproxSummary (fun (_ : Unit) (ρ : DensityState (Fin 2 × Fin 2)) =>
              qMargin (fun _ : Unit => bellPauliX ⊗ₖ bellPauliX) () ρ)
            localAndBasisSummary ε) ∧
        (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
        (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
        ¬ UniversalKernel.UniversalBellLocality (fun _ => True) ∧
        ¬ IsSeparable bellPhiPlus) ∧
      (∀ {ι : Type} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)),
        ¬ (Φ.applyDensity UniversalKernel.zeroQubitState =
            UniversalKernel.prodDensity UniversalKernel.zeroQubitState UniversalKernel.zeroQubitState ∧
           Φ.applyDensity plusState = UniversalKernel.prodDensity plusState plusState)) ∧
      (∀ (k m : Nat), 1 ≤ m →
        Module.finrank ℂ (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
          Module.finrank ℂ (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2))) ∧
      (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
          (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
          [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
          (κA κA' : Type) [Fintype κA] [DecidableEq κA] [Fintype κA'] [DecidableEq κA']
          (scale : ℕ), 1 ≤ scale → ∀ (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁),
        let B := drainWitnessOp I J α₀ j₀ j₁
        let A₂ := localSubalgebra I J ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
        let Ψ := commutantPinchChannel I J
        let ρ := drainWitnessState I J α₀ hne
        let safeState := Ψ.val.applyDensity ρ
        localSubalgebra I J ≤ A₂ ∧
        B ∈ A₂ ∧
        Ψ.val.kraus ⟨α₀, j₀⟩ ∉ StarSubalgebra.centralizer ℂ (A₂ : Set _) ∧
        (widenedLocalComponent I J κA scale B safeState).emitAlarm (ρ, 0)
          ((widenedLocalComponent I J κA scale B safeState).drawInt (ρ, 0)) = false ∧
        (widenedLocalComponent I J κA scale B safeState).emitAlarm (safeState, 0)
          ((widenedLocalComponent I J κA scale B safeState).drawInt (safeState, 0)) = true)) ∧
    -- Quadrant IV: Exact downward recovery (L2 at epsilon = 0 -> L1; commutative/separable L3 -> L2 & A = A')
    ((∀ {C S Q : Type} (live : C → S → Prop) (q : S → Q),
        ApproxSummary (indMargin live) q 0 ↔ ExactSummary live q) ∧
      (∀ {U : Type} [Fintype U] [DecidableEq U] (p q : FinDist U),
        traceDist (diagState p) (diagState q) = tvDist p q) ∧
      UniversalKernel.UniversalBellLocality IsSeparable ∧
      (∀ (p : FinDist (Fin 2 × Fin 2)) (ρ : DensityState (Fin 2 × Fin 2)),
        IsSeparable (diagState p) ∧ |((diagState p).mat * bellChshOp).trace.re| ≤ 2 ∧
        IsSeparable (compBasisDiagState ρ) ∧ |((compBasisDiagState ρ).mat * bellChshOp).trace.re| ≤ 2) ∧
      (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
          (ρ : DensityState (SectorIdx (fun _ : Λ => Unit) (fun _ : Λ => Unit))),
        localSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) =
          commutantSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) ∧
        (condExpChannel (fun _ : Λ => Unit) (fun _ : Λ => Unit)).apply ρ.mat =
          Matrix.diagonal (fun p => ((edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) ρ).w p.1 : ℂ)))) :=
  ⟨⟨fun _ _ P Viab _ _ hComp hA hB J Cert hUp => monotone_scalar_collapse P Viab hComp hA hB J Cert hUp,
    fun _ _ _ _ margin le total _ _ _ _ hCA hDB => l2_probabilistic_anti_ranking margin le total hCA hDB,
    fun le total => quantum_noncommuting_anti_ranking le total,
    fun k m {_} hεHalf {_} _ q codes hCover hApprox =>
      catalytic_hierarchy_approx_card_and_bit_bound k m hεHalf q codes hCover hApprox,
    alikeWithinDepthSeparatedAtNext_holds,
    fun k hk le total => catalyticRate_anti_ranking k hk le total,
    fun k {_} {_} hRising hRoom {_} {_} hElig hZ hOpt =>
      greedy_scale_k_drain_blocks_lift k hRising hRoom hElig hZ hOpt,
    fun {_} T {_} hs => T.certifies_kernel hs,
    scaleIrreducibility_not_entails.1⟩,
   ⟨⟨convex_mixture_hedges_half_and_capped.2.2.2.2.1, convex_mixture_hedges_half_and_capped.2.2.2.2.2⟩,
    scale_k_zero_tv_hides_scale_k1_split,
    fun {_} {_} _ _ f K L {_} {_} hα0 hα1 hε0 hL hrow h b {_} hγ hb n p0 lam0 =>
      scale_lift_dobrushin_viability_transfer f K L hα0 hα1 hε0 hL hrow h b hγ hb n p0 lam0,
    fun U _ _ => UniversalKernel.l2_classical_universal_broadcastable U⟩,
   ⟨l3_simultaneous_readout_break.2,
    ⟨l3_entangled_scale_lift_strict_separation.1,
     l3_entangled_scale_lift_strict_separation.2.1,
     l3_entangled_scale_lift_strict_separation.2.2.1,
     l3_entangled_scale_lift_strict_separation.2.2.2.1,
     l3_entangled_scale_lift_strict_separation.2.2.2.2.1,
     UniversalKernel.l3_full_quantum_violates_bell_local,
     l3_entangled_scale_lift_strict_separation.2.2.2.2.2⟩,
    fun Φ => UniversalKernel.l3_no_universal_quantum_cloning Φ,
    fun k m hm => (l3_subalgebra_center_scale_jump k m hm).2.2.1,
    l3_commutant_blindness_and_widening.2⟩,
   ⟨fun live q => approxSummary_zero_recovers_exact live q,
    fun p q => l3_commutative_recovers_l2.1 p q,
    UniversalKernel.l3_separable_bell_local,
    fun p ρ => l3_commutative_recovers_l2.2.1 p ρ,
    fun ρ => l3_commutative_recovers_l2.2.2 ρ⟩⟩

end Becoming.ScaleIrreducibility.FourQuadrants
