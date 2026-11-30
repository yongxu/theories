import OpenOntology.Core
import OpenOntology.ScaleCondensation
import OpenOntology.ContinuousCondensation
import OpenOntology.OperatorTower
import UniversalKernel
import GenerativeViability.Core
import QuantumOperatorLayer.EvaluativeFirewallBridge

/-!
# The W1 Cross-Layer Condensation & Multi-Dimensional Firewall (`OpenOntology.CrossLayerCondensation`)

Track A `#23 OpenOntology`, 28 November 2026. cross-layer synthesis joining
`OpenOntology.Core` (`L1`, `0` authored axioms), `OpenOntology.ScaleCondensation` (`L1`, `0`
authored axioms), `OpenOntology.ContinuousCondensation` (`L2`, Mathlib),
`OpenOntology.OperatorTower` (`L3`, Mathlib), `UniversalKernel`,
`GenerativeViability.Core`, and `QuantumOperatorLayer.EvaluativeFirewallBridge`.

## Honest Per-Layer Scope Map (Rule 2 Discipline)
- **`L1` only (`Core` & `ScaleCondensation`, `0` authored axioms, `0` Mathlib imports):**
  unindexed `OpenChain` anchor pullback & additive switchover affordability, constructive
  headroom-derived viability (`headroom_renewal_derives_certificate`, `headroom_handoff_derives_kernel`),
  universal non-sealing with dynamic reachability (`open_ontology_universal_non_sealing` proving
  `Reach O'.proc (.inl s₀) (.inr PUnit.unit)`), reserve-coupled finite-carrier escape
  (`open_ontology_tower_exceeds_every_fixed_carrier`, `open_ontology_exceeds_every_fixed_plant` as
  a finite observation-partition / coding-capacity bound), infinite-carrier Lawvere/Cantor diagonal
  escape & guard-relevant split, endogenous behavioral congruence synthesis (`behavRefineEq`,
  `w1_endogenous_derives_eqLeft` multi-action vs `contextEq_core_matches_macroBlock` single-action
  `coneNext x false`), concrete reserve-coupled W1 micro-to-macro closed-loop commutation & kernel
  lift (`w1_micro_closedLoop_commutes_with_macroConeStage`,
  `w1_macro_kernel_lifts_to_micro_closedLoop`), W1 all-15-partition uniqueness under explicit
  monotone premise schedule `coneIface` (`0 / 1 / 4`), W1 reserve-coupled `4 → 2 → 3` (`6 → 3 → 3`)
  multi-scale loop, W2 unanchored wireheading rejection, and one-way specialization adapters from
  `OpenEndedComposition` and `GenerativeViability.Core`.
- **Cross-layer `L1 ↔ L2` bridge (`CrossLayerCondensation`):**
  exact Dirac-kernel `rowDefect = 0 ↔ ProjectedLaws.Commuting` equivalence
  (`openOntology_l1_to_l2_condensation_bridge`), instantiated concretely on W1's `MacroBlock dom4 eqLeft`
  via an explicit `Bool ≃ MacroBlock dom4 eqLeft` `Fintype`/`DecidableEq` witness
  (`w1_l1_to_l2_condensation_instantiation`) and W1's closed-loop `ApproxCondensation`
  (`w1ClosedApproxCondensation`, `lamMacro = 0`, `δ = 0`).
- **`L2` continuous/stochastic (`ContinuousCondensation` + `UniversalKernel`):**
  projected macro Dobrushin contraction `ApproxCondensation.lamMacro` (explicitly distinguished from
  intra-fiber micro mixing by `approxCondensation_allows_persistent_hidden_micro_identity`), `δ = 0`
  exact recovery, direct `ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim` viability
  transfer, fast-slow manifold convergence (`FastSlowManifold.lamFast < 1`, `δFast = 0` exact decay
  `exactLinearFastSlow_decays_and_certifies`), sharpness counterexamples
  (`noncontractive_fast_mode_never_decays_witness`, `leakage_excess_escapes_tube_witness`),
  quantitative headroom-gated dimension growth, and fixed-dimension linear & stochastic blindness walls.
- **`L3` non-commutative operator algebras (`OperatorTower` + `QuantumOperatorLayer`):**
  inductive Type I `⋆`-algebra tower `StageAlg k ↪ StageAlg (k + 1)` with strict center growth
  (`2 ^ k < 2 ^ (k + 1)` and `(m + 1) ^ k < (m + 1) ^ (k + 1)` vs `m = 0` flat collapse
  `l3_branching_zero_center_flat_witness`), edge-law condensation duality onto classical `L2`
  pushforwards (`tower_edgeLaw_condensation_compatibility`), commutant-blindness escape,
  tower-native `StageAlg k` non-commuting Pauli disturbance (`tower_stage_noncommuting_disturbance_wall`)
  contrasted against classical `L2` non-disturbance (`l2_classical_extension_nondisturbing`),
  qubit/Bell non-commutative walls (`Fin 2` / `Fin 2 × Fin 2`),
  and commutative classical recovery (`I = J = Unit`).
- **Normative boundary (`L0–L3`):**
  cross-layer-coupled 3-layer witness (`ThreeLayerOpenOntologyWitness` /
  `OpenOntologyCondensesAcrossThreeLayers`, `openOntologyCondensesAcrossThreeLayers_canonical`,
  `openOntology_three_layer_combined_firewall`), parametric 4-dimension firewall
  (`openOntology_multi_dim_firewall`), and coupled `Independent` firewall
  (`openOntology_coupled_firewall_of_independent`).

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `private`, zero `lemma`/`class`/unnamed `instance`,
and zero forbidden market words.
-/

namespace OpenOntology.CrossLayerCondensation

open scoped Matrix Kronecker BigOperators
open Becoming
open OpenOntology
open OpenOntology.ScaleCondensation
open OpenOntology.ContinuousCondensation
open OpenOntology.OperatorTower
open ObservationalFidelity
open QuantumOperatorLayer
open UniversalKernel

/-! ## Section 1: Exact `L1 ↔ L2` Condensation Bridge, W1 `Fintype` Instantiation, & `MetricLaxSim` -/

/-- Explicit constructive bijection `Bool ≃ MacroBlock dom4 eqLeft` witnessing that W1's
endogenously condensed `MacroBlock` carrier is finite of cardinality `2`. -/
def w1MacroBlockEquiv : Bool ≃ MacroBlock dom4 eqLeft where
  toFun b := if b then macroBlockTrue else macroBlockFalse
  invFun blk := blk.rep.1
  left_inv b := by cases b <;> rfl
  right_inv blk := by
    apply MacroBlock.ext
    rcases blk with ⟨⟨b1, b2⟩, _, hCan⟩
    cases b1 <;> cases b2 <;> exact hCan

/-- Named `Fintype` instance on W1's endogenous `MacroBlock dom4 eqLeft` carrier. -/
instance instFintypeW1MacroBlock : Fintype (MacroBlock dom4 eqLeft) :=
  Fintype.ofEquiv Bool w1MacroBlockEquiv

/-- Named `DecidableEq` instance on W1's endogenous `MacroBlock dom4 eqLeft` carrier. -/
instance instDecidableEqW1MacroBlock : DecidableEq (MacroBlock dom4 eqLeft) :=
  fun b₁ b₂ => decidable_of_iff (b₁.rep = b₂.rep) ⟨MacroBlock.ext, congrArg MacroBlock.rep⟩

/-- Canonical bijection `StageSector 1 ≃ MacroBlock dom4 eqLeft` identifying stage-`1`
central sectors (`Fin 1 → Bool`) directly with W1's emergent `MacroBlock dom4 eqLeft`. -/
def w1StageSectorEquiv : StageSector 1 ≃ MacroBlock dom4 eqLeft where
  toFun α := w1MacroBlockEquiv (α ⟨0, Nat.zero_lt_one⟩)
  invFun blk := fun _ => w1MacroBlockEquiv.symm blk
  left_inv α := by
    funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩
    subst hi
    exact w1MacroBlockEquiv.left_inv _
  right_inv blk := w1MacroBlockEquiv.right_inv blk

/-- Canonical W1 macro observable on `MacroBlock dom4 eqLeft` indicating the condensed relevant bit. -/
def w1MacroObs (b : MacroBlock dom4 eqLeft) : ℂ :=
  if b.rep.1 then 1 else 0

/-- **Exact `L1 ↔ L2` Condensation Bridge (`openOntology_l1_to_l2_condensation_bridge`):**
Zero `rowDefect` on Dirac micro/macro action kernels holds for every action `a` iff `condense`
commutes with `macroNext` (`ProjectedLaws.Commuting`); in particular, `MicroCongruent next eqB`
implies zero `rowDefect`, exact commutation, and `ProjectedLaws.FibreConsistent`. -/
theorem openOntology_l1_to_l2_condensation_bridge
    {S Act : Type} [Fintype S] [DecidableEq S]
    (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    [Fintype (MacroBlock dom eqB)] [DecidableEq (MacroBlock dom eqB)]
    (next : S → Act → S) :
    ((∀ a : Act, ∀ s : S,
        rowDefect (condense dom eqB hEq hCover)
          (diracKernel (fun x => next x a))
          (diracKernel (fun b => macroNext dom eqB hEq hCover next b a)) s = 0) ↔
      ProjectedLaws.Commuting next (macroNext dom eqB hEq hCover next)
        (condense dom eqB hEq hCover)) ∧
    (MicroCongruent next eqB →
      (∀ a : Act, ∀ s : S,
        rowDefect (condense dom eqB hEq hCover)
          (diracKernel (fun x => next x a))
          (diracKernel (fun b => macroNext dom eqB hEq hCover next b a)) s = 0) ∧
      ProjectedLaws.Commuting next (macroNext dom eqB hEq hCover next)
        (condense dom eqB hEq hCover) ∧
      ProjectedLaws.FibreConsistent next (condense dom eqB hEq hCover)) := by
  have hIff :
      (∀ a : Act, ∀ s : S,
        rowDefect (condense dom eqB hEq hCover)
          (diracKernel (fun x => next x a))
          (diracKernel (fun b => macroNext dom eqB hEq hCover next b a)) s = 0) ↔
      ProjectedLaws.Commuting next (macroNext dom eqB hEq hCover next)
        (condense dom eqB hEq hCover) := by
    constructor
    · intro hRow s a
      exact (approxCondensation_deterministic_iff_commutes
        (condense dom eqB hEq hCover)
        (fun x => next x a)
        (fun b => macroNext dom eqB hEq hCover next b a)).mp (hRow a) s
    · intro hComm a
      exact (approxCondensation_deterministic_iff_commutes
        (condense dom eqB hEq hCover)
        (fun x => next x a)
        (fun b => macroNext dom eqB hEq hCover next b a)).mpr (fun s => hComm s a)
  refine ⟨hIff, fun hCong => ?_⟩
  have hL1 := condense_commutes_macroNext dom eqB hEq hCover next hCong
  exact ⟨hIff.mpr hL1.1, hL1.1, hL1.2⟩

/-- **Concrete W1 `L1 ↔ L2` Instantiation (`w1_l1_to_l2_condensation_instantiation`):**
Instantiates `openOntology_l1_to_l2_condensation_bridge` concretely on W1's `dom4` / `eqLeft` /
`coneNext` using `instFintypeW1MacroBlock` and `instDecidableEqW1MacroBlock`, proving
`Fintype.card (MacroBlock dom4 eqLeft) = 2`, zero Dirac `rowDefect`, exact commutation, and
`ProjectedLaws.FibreConsistent`. -/
theorem w1_l1_to_l2_condensation_instantiation :
    Fintype.card (MacroBlock dom4 eqLeft) = 2 ∧
    (∀ a : Bool, ∀ s : Bool × Bool,
      rowDefect (condense dom4 eqLeft eqLeft_equiv mem_dom4)
        (diracKernel (fun x => coneNext x a))
        (diracKernel (fun b => macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext b a)) s = 0) ∧
    ProjectedLaws.Commuting coneNext
      (macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext)
      (condense dom4 eqLeft eqLeft_equiv mem_dom4) ∧
    ProjectedLaws.FibreConsistent coneNext
      (condense dom4 eqLeft eqLeft_equiv mem_dom4) := by
  have hBr := (openOntology_l1_to_l2_condensation_bridge dom4 eqLeft eqLeft_equiv mem_dom4 coneNext).2
    coneNext_congruent
  exact ⟨(Fintype.card_congr w1MacroBlockEquiv.symm).trans Fintype.card_bool,
    hBr.1, hBr.2.1, hBr.2.2⟩

/-- Closed-loop spatial micro step of W1 under the optimal `obs`-matching rule `a = x.1`
(`coneNext (x1, x2) x1 = (false, !x2)` — preserving non-trivial micro nuisance flips while
stabilizing the relevant bit). -/
def w1ClosedMicroStep (x : Bool × Bool) : Bool × Bool :=
  coneNext x x.1

/-- Closed-loop spatial macro step on W1's emergent `MacroBlock dom4 eqLeft` carrier under
`a = b.rep.1`. -/
def w1ClosedMacroStep (b : MacroBlock dom4 eqLeft) : MacroBlock dom4 eqLeft :=
  macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext b b.rep.1

/-- Concrete `L2` `ApproxCondensation` witness directly over W1's closed-loop micro/macro maps
(`lamMacro = 0`, `δ = 0`), coupling `L1` `MacroBlock dom4 eqLeft` condensation directly to `L2`
Dirac kernels. -/
noncomputable def w1ClosedApproxCondensation :
    ApproxCondensation (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (diracKernel w1ClosedMicroStep) (diracKernel w1ClosedMacroStep) where
  lamMacro := 0
  δ := 0
  hLamNonneg := le_rfl
  hLamLtOne := by norm_num
  hDeltaNonneg := le_rfl
  hMacroContract o o' := by
    have hConst : ∀ b : MacroBlock dom4 eqLeft, w1ClosedMacroStep b = macroBlockFalse := by
      intro ⟨⟨b1, b2⟩, _, _⟩
      apply MacroBlock.ext
      cases b1 <;> cases b2 <;> rfl
    rw [diracKernel, diracKernel, hConst o, hConst o', tvDist_self]
  hRowDefect u := by
    have hComm : ∀ s : Bool × Bool,
        condense dom4 eqLeft eqLeft_equiv mem_dom4 (w1ClosedMicroStep s) =
          w1ClosedMacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s) := by
      intro ⟨b1, b2⟩
      apply MacroBlock.ext
      cases b1 <;> cases b2 <;> rfl
    rw [(approxCondensation_deterministic_iff_commutes
      (condense dom4 eqLeft eqLeft_equiv mem_dom4) w1ClosedMicroStep w1ClosedMacroStep).mpr hComm u]

/-- **Direct `MetricLaxSim` Contraction Tube Transfer (`openOntology_l2_metricLaxSim_tube`):**
Instantiates `ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim` directly from
`ApproxCondensation`, upgrading any macro viability certificate on `pushKernel L` to eternal
`Becoming.Viability.Kernel` on `pushKernel K`. -/
theorem openOntology_l2_metricLaxSim_tube
    {U O : Type*} [Fintype U] [Fintype O]
    {f : U → O} {K : FinKernel U U} {L : FinKernel O O}
    (C : ApproxCondensation f K L)
    {guardQ invQ : FinDist O → Prop} {guardS : FinDist U → Prop}
    (cert : Viability.Certificate
      (Assurance.ofMap (fun lam (_ : Unit) => pushKernel L lam)) guardQ invQ)
    (d₀ : ℝ) (hd0 : 0 ≤ d₀)
    (hguard : ∀ lam p, guardQ lam →
      tvDist (pushforward f p) lam ≤ max d₀ (C.δ / (1 - C.lamMacro)) → guardS p)
    {p₀ : FinDist U} (lam₀ : FinDist O)
    (dist0 : tvDist (pushforward f p₀) lam₀ ≤ d₀) (init : invQ lam₀) :
    Viability.Kernel (Assurance.ofMap (fun p (_ : Unit) => pushKernel K p)) guardS p₀ :=
  ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim
    f K L C.hLamNonneg C.hLamLtOne C.hDeltaNonneg C.hMacroContract C.hRowDefect
    cert d₀ hd0 hguard lam₀ dist0 init

/-! ## Section 2: Cross-Layer-Coupled 3-Layer Witness & Multi-Dimensional Firewalls -/

/-- **Exact `L3 → L2 → L1` Distribution Compatibility on W1 (`w1_l3_edgeLaw_matches_w1_condensation`):**
Transporting the stage-`2 → 1` classical edge-law pushforward of `towerPlusState 2` along
`w1StageSectorEquiv : StageSector 1 ≃ MacroBlock dom4 eqLeft` yields the exact same
`FinDist (MacroBlock dom4 eqLeft)` as W1's `L1 → L2` closed-loop condensation pushforward
`pushforward condense (diracKernel w1ClosedMicroStep s)` and
`diracKernel w1ClosedMacroStep (condense s)` for every micro state `s : Bool × Bool`. -/
theorem w1_l3_edgeLaw_matches_w1_condensation (s : Bool × Bool) :
    pushforward w1StageSectorEquiv
      (pushforward dropLast
        (edgeLaw (StageI 2) (StageJ 2) (towerPlusState 2))) =
      pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
        (diracKernel w1ClosedMicroStep s) ∧
    pushforward w1StageSectorEquiv
      (pushforward dropLast
        (edgeLaw (StageI 2) (StageJ 2) (towerPlusState 2))) =
      diracKernel w1ClosedMacroStep
        (condense dom4 eqLeft eqLeft_equiv mem_dom4 s) := by
  have hEdge : edgeLaw (StageI 2) (StageJ 2) (towerPlusState 2) =
      diracDist (stageWitnessSector 2) := by
    refine FinDist.ext fun w => ?_
    change (centralProj (StageI 2) (StageJ 2) w * (towerPlusState 2).mat).trace.re =
      if w = stageWitnessSector 2 then 1 else 0
    have hVal : (centralProj (StageI 2) (StageJ 2) w * (towerPlusState 2).mat).trace =
        if w = stageWitnessSector 2 then 1 else 0 := by
      rw [towerPlusState, DensityState.pure_mul_trace]
      let p0 : StageIdx 2 := ⟨stageWitnessSector 2, ((0 : Fin 2), (0 : Fin 2))⟩
      let p1 : StageIdx 2 := ⟨stageWitnessSector 2, ((1 : Fin 2), (0 : Fin 2))⟩
      have hne : p0 ≠ p1 := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact Fin.zero_ne_one (congrArg Prod.fst hp)
      have hSplit : ∀ f : StageIdx 2 → ℂ,
          (∀ p, p ≠ p0 → p ≠ p1 → f p = 0) →
          ∑ p : StageIdx 2, f p = f p0 + f p1 := by
        intro f hf
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p0)]
        have hp1 : p1 ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p1⟩
        rw [← Finset.add_sum_erase _ f hp1]
        have hRest : ∑ p ∈ (Finset.univ.erase p0).erase p1, f p = 0 :=
          Finset.sum_eq_zero fun p hp =>
            hf p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1
        rw [hRest, add_zero]
      simp only [dotProduct, centralProj, Matrix.mulVec_diagonal]
      rw [hSplit]
      · by_cases hw : w = stageWitnessSector 2
        · rw [if_pos hw]
          simp only [p0, p1, hw, ↓reduceIte, one_mul, Pi.star_apply, towerPlusVec,
            true_or, or_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        · rw [if_neg hw]
          simp [p0, p1, Ne.symm hw]
      · intro p hp0 hp1
        simp [towerPlusVec, p0, p1, hp0, hp1]
    rw [hVal]
    split_ifs <;> simp
  have hDrop : pushforward dropLast (diracDist (stageWitnessSector 2)) =
      diracDist (stageWitnessSector 1) := by
    refine FinDist.ext fun α => ?_
    dsimp only [pushforward, FiniteProb.pushforward, diracDist, FiniteProb.diracDist]
    rw [Finset.sum_eq_single (stageWitnessSector 2)]
    · have hd : dropLast (stageWitnessSector 2) = stageWitnessSector 1 := rfl
      rw [hd]
      by_cases h : stageWitnessSector 1 = α
      · rw [if_pos h, if_pos rfl, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTrans : pushforward w1StageSectorEquiv (diracDist (stageWitnessSector 1)) =
      diracDist macroBlockFalse := by
    refine FinDist.ext fun b => ?_
    dsimp only [pushforward, FiniteProb.pushforward, diracDist, FiniteProb.diracDist]
    rw [Finset.sum_eq_single (stageWitnessSector 1)]
    · have hEq : w1StageSectorEquiv (stageWitnessSector 1) = macroBlockFalse := rfl
      rw [hEq]
      by_cases h : macroBlockFalse = b
      · rw [if_pos h, if_pos rfl, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    · intro α _ hα; simp [hα]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMicro : pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (diracKernel w1ClosedMicroStep s) = diracDist macroBlockFalse := by
    rw [diracKernel_pushforward]
    congr 1
    rcases s with ⟨b1, b2⟩
    apply MacroBlock.ext
    cases b1 <;> cases b2 <;> rfl
  have hMacro : diracKernel w1ClosedMacroStep
      (condense dom4 eqLeft eqLeft_equiv mem_dom4 s) = diracDist macroBlockFalse := by
    dsimp only [diracKernel]
    congr 1
    rcases s with ⟨b1, b2⟩
    apply MacroBlock.ext
    cases b1 <;> cases b2 <;> rfl
  rw [hEdge, hDrop, hTrans, hMicro, hMacro]
  exact ⟨rfl, rfl⟩

/-- Single cross-layer-coupled witness uniting `L1`, `L2`, and `L3`:
- **`L1`:** `l1Witness : OpenOntologyWitness`, micro/macro condensation maps
  `(l1MicroStep, l1MacroStep)`, and macro observable `l1MacroObs : MacroBlock dom4 eqLeft → ℂ`
  over W1's emergent `MacroBlock dom4 eqLeft`;
- **`L1 ↔ L2` coupling (dependent type lock):** `l2Cond` is typed directly as
  `ApproxCondensation (condense dom4 eqLeft eqLeft_equiv mem_dom4) (diracKernel l1MicroStep)
  (diracKernel l1MacroStep)`, binding `L2` stochastic condensation directly to `w`'s own `L1` maps;
- **`L2` continuous fast-slow manifold:** `l2Manifold : FastSlowManifold ℝ ℝ` with `(l2RFast, l2RSlow)`;
- **`L3 ↔ L2 ↔ L1` operator-to-W1-condensation coupling:** `l3Stage : ℕ`, explicit sector bijection
  `l3ToW1Equiv : StageSector l3Stage ≃ MacroBlock dom4 eqLeft`, stage-`(l3Stage + 1)` quantum state
  `l3State : DensityState (StageIdx (l3Stage + 1))`, and central observable
  `l3CentralObs : StageSector l3Stage → ℂ` (coupled in `OpenOntologyCondensesAcrossThreeLayers` by exact
  pushed-forward distribution equality and quantum-trace = W1-condensed-expectation equality), plus
  positive scale parameters `(l3Branching, l3DisturbScale)` (`≥ 1`). -/
structure ThreeLayerOpenOntologyWitness : Type 2 where
  l1Witness : OpenOntologyWitness
  l1MicroStep : (Bool × Bool) → (Bool × Bool)
  l1MacroStep : MacroBlock dom4 eqLeft → MacroBlock dom4 eqLeft
  l1MacroObs : MacroBlock dom4 eqLeft → ℂ
  l2Cond : ApproxCondensation (condense dom4 eqLeft eqLeft_equiv mem_dom4)
    (diracKernel l1MicroStep) (diracKernel l1MacroStep)
  l2Manifold : FastSlowManifold ℝ ℝ
  l2RFast : ℝ
  l2RSlow : ℝ
  l3Stage : ℕ
  l3ToW1Equiv : StageSector l3Stage ≃ MacroBlock dom4 eqLeft
  l3State : DensityState (StageIdx (l3Stage + 1))
  l3CentralObs : StageSector l3Stage → ℂ
  l3Branching : ℕ
  l3DisturbScale : ℕ

/-- At one `ThreeLayerOpenOntologyWitness`, the open-ontology statement at `L1` with the W1 maps
fixed, its exact condensation to `L2`, and the `L3` trace matching the condensed expectation:
1. **`L1`:** `OpenKeptNonSealingObsGrow w.l1Witness`, `w.l1MicroStep = w1ClosedMicroStep`,
   `w.l1MacroStep = w1ClosedMacroStep`, endogenous W1 `behavRefineEq` condensation, W1 concrete
   reserve-coupled micro-to-macro kernel lift (`w1_macro_kernel_lifts_to_micro_closedLoop`), and
   W1 all-15-partition uniqueness (`condensation_unique_viable_partition_of_dom4`);
2. **`L1 ↔ L2` coupling on `w.l2Cond`:** `w.l2Cond.δ = 0`, zero Dirac `rowDefect` across all
   micro states `s`, exact `L1` diagram commutation `condense (w.l1MicroStep s) =
   w.l1MacroStep (condense s)`, and `FiniteKrylov.FiberLumpable` directly on `w`'s own
   `diracKernel w.l1MicroStep`;
3. **`L2` continuous fast-slow manifold on `w.l2Manifold`:** `w.l2Manifold.δFast = 0`, closed
   fast/slow contractive tube bounds, asymptotic decay to `w.l2Manifold.manifold`, and eternal
   `Viability.Kernel` on `w.l2Manifold.condMacroStep`;
4. **`L3 ↔ L2 ↔ L1` operator-to-W1-condensation coupling on `(w.l3Stage, w.l3ToW1Equiv, w.l3State, w.l3CentralObs)`:**
   classical center sector cardinality matches W1's condensed block cardinality (`= 2`), the
   transported `L3` edge-law pushforward `pushforward w.l3ToW1Equiv (pushforward dropLast (edgeLaw ... w.l3State))`
   EQUALS BOTH W1's `L1 → L2` micro condensation pushforward `pushforward condense (diracKernel w.l1MicroStep s)`
   AND `diracKernel w.l1MacroStep (condense s)` for every `s`, `w.l3CentralObs` pulls back
   `w.l1MacroObs` along `w.l3ToW1Equiv`, the `L3` quantum trace of lifted `w.l3CentralObs` in
   `w.l3State` equals the classical W1-condensed expectation of `w.l1MacroObs` (and satisfies
   universal `tower_edgeLaw_condensation_compatibility` at `w.l3Stage`), injective
   `towerEmbedStep w.l3Stage`, strict Type I center growth (`2 ^ k < 2 ^ (k + 1)` and
   `(m + 1) ^ k < (m + 1) ^ (k + 1)` for `1 ≤ w.l3Branching`), and strictly positive tower-native
   `StageAlg w.l3Stage` Pauli Lüders disturbance (`0 < maxDisturbDraw` for `1 ≤ w.l3DisturbScale`). -/
def OpenOntologyCondensesAcrossThreeLayers (w : ThreeLayerOpenOntologyWitness) : Prop :=
  -- L1 open-ontology & W1 endogenous reserve-coupled condensation
  (OpenKeptNonSealingObsGrow w.l1Witness ∧
   w.l1MicroStep = w1ClosedMicroStep ∧
   w.l1MacroStep = w1ClosedMacroStep ∧
   (∀ x y : Bool × Bool, behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = eqLeft x y) ∧
   (∀ x : Bool × Bool, x ∈ dom4 →
     Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, 3)) ∧
   (∀ O : GenerativeViability.Partition (Bool × Bool),
     (∀ x, x ∈ dom4 →
       Becoming.EndogenousHeadroomDP.ExtLe
         (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
           (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)))
         (.fin 3)) →
     GenerativeViability.classCount dom4 O = 2 ∧
     (∀ x y, x ∈ dom4 → y ∈ dom4 → (O.obs x = O.obs y ↔ eqLeft x y = true)))) ∧
  -- L1 <-> L2 coupling on w's own ApproxCondensation w.l2Cond
  (w.l2Cond.δ = 0 ∧
   (∀ s : Bool × Bool,
     rowDefect (condense dom4 eqLeft eqLeft_equiv mem_dom4)
       (diracKernel w.l1MicroStep) (diracKernel w.l1MacroStep) s = 0) ∧
   (∀ s : Bool × Bool,
     condense dom4 eqLeft eqLeft_equiv mem_dom4 (w.l1MicroStep s) =
       w.l1MacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)) ∧
   FiniteKrylov.FiberLumpable (condense dom4 eqLeft eqLeft_equiv mem_dom4)
     (fun (_ : Unit) u v => (diracKernel w.l1MicroStep u).w v)) ∧
  -- L2 continuous fast-slow manifold
  (w.l2Manifold.δFast = 0 ∧
   0 ≤ w.l2RFast ∧
   w.l2Manifold.lamFast * w.l2RFast + w.l2Manifold.δFast ≤ w.l2RFast ∧
   w.l2Manifold.lamSlow * w.l2RSlow +
     (w.l2Manifold.δSlow + (1 + w.l2Manifold.lipRef) * w.l2Manifold.lipCouple * w.l2RFast) ≤ w.l2RSlow ∧
   (∀ x₀ y₀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
     w.l2Manifold.dFast.dist
       (w.l2Manifold.coupledOrbit x₀ y₀ n).2
       (w.l2Manifold.manifold (w.l2Manifold.coupledOrbit x₀ y₀ n).1) < ε) ∧
   (∀ x₀ : ℝ, w.l2Manifold.dMacro.dist x₀ (w.l2Manifold.macroRef x₀) ≤ w.l2RSlow →
     Viability.Kernel (UniversalKernel.detProcess w.l2Manifold.condMacroStep)
       (fun x => w.l2Manifold.dMacro.dist x (w.l2Manifold.macroRef x) ≤ w.l2RSlow) x₀)) ∧
  -- L3 <-> L2 <-> L1 operator-to-W1-condensation coupling on w's own (l3Stage, l3ToW1Equiv, l3State, l3CentralObs)
  (1 ≤ w.l3Branching ∧
   1 ≤ w.l3DisturbScale ∧
   Fintype.card (StageSector w.l3Stage) = Fintype.card (MacroBlock dom4 eqLeft) ∧
   Module.finrank ℂ (StageCenter w.l3Stage) = Fintype.card (MacroBlock dom4 eqLeft) ∧
   (∀ s : Bool × Bool,
     pushforward w.l3ToW1Equiv
       (pushforward dropLast
         (edgeLaw (StageI (w.l3Stage + 1)) (StageJ (w.l3Stage + 1)) w.l3State)) =
       pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
         (diracKernel w.l1MicroStep s)) ∧
   (∀ s : Bool × Bool,
     pushforward w.l3ToW1Equiv
       (pushforward dropLast
         (edgeLaw (StageI (w.l3Stage + 1)) (StageJ (w.l3Stage + 1)) w.l3State)) =
       diracKernel w.l1MacroStep
         (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)) ∧
   (∀ α : StageSector w.l3Stage, w.l3CentralObs α = w.l1MacroObs (w.l3ToW1Equiv α)) ∧
   (∀ s : Bool × Bool,
     (liftLocalMat (centerOp (StageI w.l3Stage) (StageJ w.l3Stage) w.l3CentralObs) * w.l3State.mat).trace =
       ∑ b : MacroBlock dom4 eqLeft,
         w.l1MacroObs b *
           ((pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
             (diracKernel w.l1MicroStep s)).w b : ℂ)) ∧
   (liftLocalMat (centerOp (StageI w.l3Stage) (StageJ w.l3Stage) w.l3CentralObs) * w.l3State.mat).trace =
     ∑ α : StageSector w.l3Stage,
       w.l3CentralObs α * ((pushforward dropLast
         (edgeLaw (StageI (w.l3Stage + 1)) (StageJ (w.l3Stage + 1)) w.l3State)).w α : ℂ) ∧
   (∀ (c : StageSector w.l3Stage → ℂ) (ρ : DensityState (StageIdx (w.l3Stage + 1))),
     (liftLocalMat (centerOp (StageI w.l3Stage) (StageJ w.l3Stage) c) * ρ.mat).trace =
       ∑ α : StageSector w.l3Stage,
         c α * ((pushforward dropLast
           (edgeLaw (StageI (w.l3Stage + 1)) (StageJ (w.l3Stage + 1)) ρ)).w α : ℂ)) ∧
   Function.Injective (towerEmbedStep w.l3Stage) ∧
   Module.finrank ℂ (StageCenter w.l3Stage) < Module.finrank ℂ (StageCenter (w.l3Stage + 1)) ∧
   Module.finrank ℂ
       (centerAlgebra (Λ := Fin ((w.l3Branching + 1) ^ w.l3Stage)) (fun _ => Fin 2) (fun _ => Fin 2)) <
     Module.finrank ℂ
       (centerAlgebra (Λ := Fin ((w.l3Branching + 1) ^ (w.l3Stage + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) ∧
   0 < GenerativeViability.maxDisturbDraw
     (towerLocalPauliZProj w.l3Stage)
     (towerLocalPauliZProj_isOrthoProjFamily w.l3Stage)
     (towerLocalPauliX w.l3Stage)
     [towerPlusState w.l3Stage]
     w.l3DisturbScale)

/-- Canonical cross-layer-coupled 3-layer witness:
- `L1`: `canonicalOpenWitness` (`towerStage 1 → 2`, `2` live states), W1 closed-loop maps
  `(w1ClosedMicroStep, w1ClosedMacroStep)`, and macro observable `w1MacroObs`;
- `L1 ↔ L2`: `w1ClosedApproxCondensation` (`δ = 0, lamMacro = 0` directly over W1 `MacroBlock dom4 eqLeft`,
  cardinality `2`);
- `L2`: `exactLinearFastSlowWitness` (`δFast = 0`, `RFast = 1`, `RSlow = 1/2`);
- `L3 ↔ L2 ↔ L1`: `StageAlg 1`, explicit bijection `w1StageSectorEquiv : StageSector 1 ≃ MacroBlock dom4 eqLeft`,
  `l3State := towerPlusState 2` whose transported classical edge-law pushforward equals W1's
  `L1 → L2` closed-loop condensed distribution identically, central observable pulling back `w1MacroObs`,
  plus positive scale parameters `l3Branching = 1` and `l3DisturbScale = 1`. -/
noncomputable def canonicalThreeLayerWitness : ThreeLayerOpenOntologyWitness where
  l1Witness := canonicalOpenWitness
  l1MicroStep := w1ClosedMicroStep
  l1MacroStep := w1ClosedMacroStep
  l1MacroObs := w1MacroObs
  l2Cond := w1ClosedApproxCondensation
  l2Manifold := exactLinearFastSlowWitness
  l2RFast := 1
  l2RSlow := 1 / 2
  l3Stage := 1
  l3ToW1Equiv := w1StageSectorEquiv
  l3State := towerPlusState 2
  l3CentralObs := fun α => w1MacroObs (w1StageSectorEquiv α)
  l3Branching := 1
  l3DisturbScale := 1

/-- `OpenOntologyCondensesAcrossThreeLayers` holds of `canonicalThreeLayerWitness`. -/
theorem openOntologyCondensesAcrossThreeLayers_canonical :
    OpenOntologyCondensesAcrossThreeLayers canonicalThreeLayerWitness := by
  have hL1L2 := approxCondensation_zero_recovers_exact w1ClosedApproxCondensation rfl
  have hCommL1L2 : ∀ s : Bool × Bool,
      condense dom4 eqLeft eqLeft_equiv mem_dom4 (w1ClosedMicroStep s) =
        w1ClosedMacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s) :=
    (approxCondensation_deterministic_iff_commutes
      (condense dom4 eqLeft eqLeft_equiv mem_dom4) w1ClosedMicroStep w1ClosedMacroStep).mp hL1L2.1
  have hRFast : (0 : ℝ) ≤ 1 := by norm_num
  have hFastClosed :
      exactLinearFastSlowWitness.lamFast * 1 + exactLinearFastSlowWitness.δFast ≤ 1 := by
    change (1 / 4 : ℝ) * 1 + 0 ≤ 1
    norm_num
  have hSlowClosed :
      exactLinearFastSlowWitness.lamSlow * (1 / 2 : ℝ) +
        (exactLinearFastSlowWitness.δSlow +
          (1 + exactLinearFastSlowWitness.lipRef) * exactLinearFastSlowWitness.lipCouple * 1) ≤
      (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) * (1 / 2) + (0 + (1 + 0) * (1 / 4) * 1) ≤ 1 / 2
    norm_num
  have hL2Tube := (fastSlow_induces_macro_contractive_tube exactLinearFastSlowWitness
    (fun x => exactLinearFastSlowWitness.dMacro.dist x (exactLinearFastSlowWitness.macroRef x) ≤ 1 / 2)
    1 (1 / 2) hRFast hFastClosed hSlowClosed (fun _ hx => hx)).1
  have hL3Ctr := tower_center_strict_growth 1
  have hL3Jump := l3_inductive_typeI_center_growth 1 1 (le_refl 1)
  have hL3Dist := tower_stage_noncommuting_disturbance_wall 1 1 (le_refl 1)
  have hCardW1 : Fintype.card (MacroBlock dom4 eqLeft) = 2 :=
    w1_l1_to_l2_condensation_instantiation.1
  have hCardSec : Fintype.card (StageSector 1) = Fintype.card (MacroBlock dom4 eqLeft) := by
    rw [hCardW1]
    simp [StageSector]
  have hFinrankSec : Module.finrank ℂ (StageCenter 1) = Fintype.card (MacroBlock dom4 eqLeft) := by
    rw [hL3Ctr.2.1, hCardW1]
    norm_num
  have hTraceW1 : ∀ s : Bool × Bool,
      (liftLocalMat (centerOp (StageI 1) (StageJ 1) canonicalThreeLayerWitness.l3CentralObs) *
          (towerPlusState 2).mat).trace =
        ∑ b : MacroBlock dom4 eqLeft,
          w1MacroObs b *
            ((pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
              (diracKernel w1ClosedMicroStep s)).w b : ℂ) := by
    intro s
    rw [tower_edgeLaw_condensation_compatibility 1]
    rw [← (w1_l3_edgeLaw_matches_w1_condensation s).1]
    refine Fintype.sum_equiv w1StageSectorEquiv _ _ fun α => ?_
    have hPushEq :
        (pushforward w1StageSectorEquiv
          (pushforward dropLast (edgeLaw (StageI 2) (StageJ 2) (towerPlusState 2)))).w
            (w1StageSectorEquiv α) =
          (pushforward dropLast (edgeLaw (StageI 2) (StageJ 2) (towerPlusState 2))).w α := by
      dsimp only [pushforward, FiniteProb.pushforward]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβ
        have hNe : w1StageSectorEquiv β ≠ w1StageSectorEquiv α :=
          fun h => hβ (w1StageSectorEquiv.injective h)
        simp [hNe]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [hPushEq]
    rfl
  exact ⟨⟨openKeptNonSealingObsGrow_towerStep,
      rfl, rfl,
      w1_endogenous_derives_eqLeft.2.1,
      w1_macro_kernel_lifts_to_micro_closedLoop.2.2,
      fun O hViab => condensation_unique_viable_partition_of_dom4 O hViab⟩,
    ⟨rfl, hL1L2.1, hCommL1L2, hL1L2.2.2⟩,
    ⟨rfl, hRFast, hFastClosed, hSlowClosed,
      fun x₀ y₀ ε hε => (fastSlow_exact_decay_to_manifold exactLinearFastSlowWitness rfl x₀ y₀).2 ε hε,
      hL2Tube⟩,
    ⟨le_refl 1, le_refl 1, hCardSec, hFinrankSec,
      fun s => (w1_l3_edgeLaw_matches_w1_condensation s).1,
      fun s => (w1_l3_edgeLaw_matches_w1_condensation s).2,
      fun _ => rfl,
      hTraceW1,
      tower_edgeLaw_condensation_compatibility 1
        canonicalThreeLayerWitness.l3CentralObs canonicalThreeLayerWitness.l3State,
      tower_edgeLaw_condensation_compatibility 1,
      towerEmbedStep_injective 1, hL3Ctr.2.2.2.1, hL3Jump.2.2,
      hL3Dist.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Combined Single-Witness 3-Layer Evaluative Firewall (`openOntology_three_layer_combined_firewall`):**
Proves all four evaluative dimensions (`Unrestricted`, `NonWindowMyopic` in `Nat` and `ℝ`,
`BothSupported` / mixed-course Pareto aggregation, and symmetric stochastic risk attitude in both
directions) plus coupled `EvaluativeIndependence.Independent` universal entailment directly over
the inhabited 3-layer statement `OpenOntologyCondensesAcrossThreeLayers`. -/

theorem openOntology_three_layer_combined_firewall
    {Pos F : Type} (p : Pos) (f : F)
    (T N K : Nat) (Kr : ℝ) (hKr : 0 < Kr) :
    OpenOntologyCondensesAcrossThreeLayers canonicalThreeLayerWitness ∧
    (∀ Target : (Pos → Nat → F → Prop) → Prop,
      (∀ (w : ThreeLayerOpenOntologyWitness) (sig : Pos → Nat → F → Prop),
        OpenOntologyCondensesAcrossThreeLayers w → Target sig) ↔ ∀ sig, Target sig) ∧
    ¬ (∀ (w : ThreeLayerOpenOntologyWitness) (sig : Pos → Nat → F → Prop),
        OpenOntologyCondensesAcrossThreeLayers w → Unrestricted sig) ∧
    ¬ (∀ (w : ThreeLayerOpenOntologyWitness) (wt : Pos → Nat → F → Nat),
        OpenOntologyCondensesAcrossThreeLayers w →
        EvaluativeIndependence.PositiveWeight wt →
        EvaluativeIndependence.NonWindowMyopic wt T N K) ∧
    ¬ (∀ (w : ThreeLayerOpenOntologyWitness) (wt : Nat → ℝ),
        OpenOntologyCondensesAcrossThreeLayers w →
        RealPositiveWeight wt →
        ∃ N' : Nat, 1 ≤ N' ∧ RealNonWindowMyopic wt T N' Kr) ∧
    ¬ (∀ (w : ThreeLayerOpenOntologyWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
        OpenOntologyCondensesAcrossThreeLayers w →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b →
          ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
    ¬ (∀ (w : ThreeLayerOpenOntologyWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
        OpenOntologyCondensesAcrossThreeLayers w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
    ¬ (∀ (w : ThreeLayerOpenOntologyWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
        OpenOntologyCondensesAcrossThreeLayers w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery) := by
  have hInh := openOntologyCondensesAcrossThreeLayers_canonical
  have hInd := EvaluativeIndependence.independent_of_dynamics
    (D := ThreeLayerOpenOntologyWitness) (V := Pos → Nat → F → Prop) OpenOntologyCondensesAcrossThreeLayers
  have hGeo := real_geometric_positive_yet_arbitrarily_myopic T Kr hKr
  have hNotReal : ¬ (∀ (w : ThreeLayerOpenOntologyWitness) (wt : Nat → ℝ),
      OpenOntologyCondensesAcrossThreeLayers w → RealPositiveWeight wt →
      ∃ N' : Nat, 1 ≤ N' ∧ RealNonWindowMyopic wt T N' Kr) := by
    intro hEnt
    rcases hEnt canonicalThreeLayerWitness (fun t => (1 / (Kr + 2)) ^ t) hInh hGeo.1 with ⟨N', _, hNM⟩
    exact hNM (hGeo.2 N')
  have hRisk := EvaluativeIndependence.risk_attitude_not_entails_both hInh
  exact ⟨hInh,
    fun Target => hInd.entails_iff_universal (v := fun _ _ _ => True) hInh,
    hInd.cannot_entail (Target := Unrestricted) (v := fun _ _ _ => True) hInh
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f)),
    EvaluativeIndependence.nonWindowMyopic_not_entails (Pos := Pos) (F := F) hInh T N K,
    hNotReal,
    (EvaluativeIndependence.bothSupported_preference_not_entails hInh).2,
    hRisk.1, hRisk.2⟩

/-- **Inhabited 4-Dimension Evaluative Firewall Across `L1`–`L3` (`openOntology_multi_dim_firewall`):**
For any inhabited predicate `law` on open-ontology witnesses (`hInhab : ∃ w, law w`) and inhabited
tower predicate `towerLaw` (`hTowerInhab : ∃ B, towerLaw B`), establishes non-entailment across all
four evaluative dimensions:
1. `Unrestricted` concern,
2. `NonWindowMyopic` time valuation (both `L1` `Nat` and `L2`/`L3` `ℝ` via `real_myopia_not_entails`),
3. `BothSupported` / mixed-course Pareto aggregation, and
4. Symmetric stochastic risk attitude (both directions, joined with `real_stochastic_expected_vs_floor_reversal`). -/
theorem openOntology_multi_dim_firewall
    {Pos F : Type} (p : Pos) (f : F)
    (law : OpenOntologyWitness → Prop)
    (towerLaw : Nat → Prop)
    (hInhab : ∃ w, law w)
    (hTowerInhab : ∃ B, towerLaw B)
    (T N K : Nat) (Kr : ℝ) (hKr : 0 < Kr) :
    (¬ (∀ (w : OpenOntologyWitness) (sig : Pos → Nat → F → Prop),
          law w → Unrestricted sig) ∧
     ¬ (∀ (B : Nat) (sig : Pos → Nat → F → Prop),
          towerLaw B → Unrestricted sig)) ∧
    (¬ (∀ (w : OpenOntologyWitness) (wt : Pos → Nat → F → Nat),
          law w →
          EvaluativeIndependence.PositiveWeight wt →
          EvaluativeIndependence.NonWindowMyopic wt T N K) ∧
     ¬ (∀ (B : Nat) (wt : Nat → ℝ),
          towerLaw B →
          RealPositiveWeight wt →
          ∃ N' : Nat, 1 ≤ N' ∧ RealNonWindowMyopic wt T N' Kr) ∧
     ¬ (∀ (w : OpenOntologyWitness) (wt : Nat → ℝ),
          law w →
          RealPositiveWeight wt →
          ∃ N' : Nat, 1 ≤ N' ∧ RealNonWindowMyopic wt T N' Kr)) ∧
    (¬ (∀ (w : OpenOntologyWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
          law w →
          EvaluativeIndependence.StrictOrder ord →
          EvaluativeIndependence.StrictParetoMonotone ord →
          ∀ a b, EvaluativeIndependence.BothSupported b →
            ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
     ¬ (∀ (w : OpenOntologyWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
          law w →
          EvaluativeIndependence.StrictOrder ord →
          EvaluativeIndependence.StrictParetoMonotone ord →
          ord EvaluativeIndependence.courseA EvaluativeIndependence.courseB) ∧
     ¬ (∀ (w : OpenOntologyWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
          law w →
          EvaluativeIndependence.StrictOrder ord →
          EvaluativeIndependence.StrictParetoMonotone ord →
          ord EvaluativeIndependence.courseB EvaluativeIndependence.courseA)) ∧
    ((¬ (∀ (w : OpenOntologyWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law w →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
      ¬ (∀ (w : OpenOntologyWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law w →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) ∧
     (¬ (∀ (B : Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          towerLaw B →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
      ¬ (∀ (B : Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          towerLaw B →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) ∧
     fairLotteryExpected EvaluativeIndependence.riskyLottery = 5 ∧
     fairLotteryExpected EvaluativeIndependence.safeLottery = 3 ∧
     fairLotteryFloor EvaluativeIndependence.riskyLottery <
       fairLotteryFloor EvaluativeIndependence.safeLottery) := by
  rcases hInhab with ⟨w₀, hw₀⟩
  rcases hTowerInhab with ⟨B₀, hB₀⟩
  have hNotUnrLaw : ¬ (∀ (w : OpenOntologyWitness) (sig : Pos → Nat → F → Prop),
      law w → Unrestricted sig) :=
    (EvaluativeIndependence.independent_of_dynamics
      (D := OpenOntologyWitness) (V := Pos → Nat → F → Prop) law).cannot_entail
      (Target := Unrestricted) (v := fun _ _ _ => True) hw₀
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f))
  have hNotUnrTow : ¬ (∀ (B : Nat) (sig : Pos → Nat → F → Prop),
      towerLaw B → Unrestricted sig) :=
    fun hEnt => Becoming.dynamicsLaw_cannot_entail_unrestricted hB₀ p f (fun B hB sig => hEnt B sig hB)
  have hNotNatMyop := EvaluativeIndependence.nonWindowMyopic_not_entails
    (Pos := Pos) (F := F) hw₀ T N K
  have hNotRealMyopTow := real_myopia_not_entails hB₀ T Kr hKr
  have hGeo := real_geometric_positive_yet_arbitrarily_myopic T Kr hKr
  have hNotRealMyopLaw : ¬ (∀ (w : OpenOntologyWitness) (wt : Nat → ℝ),
      law w → RealPositiveWeight wt →
      ∃ N' : Nat, 1 ≤ N' ∧ RealNonWindowMyopic wt T N' Kr) := by
    intro hEnt
    rcases hEnt w₀ (fun t => (1 / (Kr + 2)) ^ t) hw₀ hGeo.1 with ⟨N', _, hNM⟩
    exact hNM (hGeo.2 N')
  have hNotBoth := (EvaluativeIndependence.bothSupported_preference_not_entails hw₀).2
  have hNotAgg := EvaluativeIndependence.aggregation_rule_not_entails_both hw₀
  have hNotRiskLaw := EvaluativeIndependence.risk_attitude_not_entails_both hw₀
  have hRev := real_stochastic_expected_vs_floor_reversal
  have hNotRiskTow := hRev.2.2 towerLaw hB₀
  exact ⟨⟨hNotUnrLaw, hNotUnrTow⟩,
    ⟨hNotNatMyop, hNotRealMyopTow, hNotRealMyopLaw⟩,
    ⟨hNotBoth, hNotAgg.1, hNotAgg.2⟩,
    ⟨hNotRiskLaw, hNotRiskTow, hRev.2.1.1, hRev.2.1.2.1, hRev.2.1.2.2.1⟩⟩

/-- **Coupled Evaluative Firewall Under `EvaluativeIndependence.Independent`
(`openOntology_coupled_firewall_of_independent`):**
Any inhabited predicate `law` on open-ontology witnesses and significances satisfying
`EvaluativeIndependence.Independent law` entails `Target` iff `Target` holds universally, cannot
entail `Unrestricted`, and remains

compatible with every bounded rival significance. -/
theorem openOntology_coupled_firewall_of_independent
    {Pos F : Type} (p : Pos) (f : F)
    (law : OpenOntologyWitness → (Pos → Nat → F → Prop) → Prop)
    (hInd : EvaluativeIndependence.Independent law)
    (hInhab : ∃ w sig, law w sig) :
    (∀ Target : (Pos → Nat → F → Prop) → Prop,
      (∀ w sig, law w sig → Target sig) ↔ ∀ sig, Target sig) ∧
    ¬ (∀ w sig, law w sig → Unrestricted sig) ∧
    (∀ (region : Pos → F → Prop), (∃ p' f', ¬ region p' f') →
      ∃ w, law w (bounded region) ∧
        Rival (Pos := Pos) (F := F) (bounded region) ∧
        ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) := by
  rcases hInhab with ⟨w₀, sig₀, hHold⟩
  refine ⟨fun Target => hInd.entails_iff_universal hHold, ?_, ?_⟩
  · exact hInd.cannot_entail (Target := Unrestricted) hHold
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f))
  · intro region hOut
    have hHoldB : law w₀ (bounded region) := hInd w₀ sig₀ (bounded region) hHold
    have hRiv := Becoming.dynamicsLaw_admits_rival (law := fun _ : Unit => True) (d := ()) trivial hOut
    exact ⟨w₀, hHoldB, hRiv.2.1, hRiv.2.2⟩

end OpenOntology.CrossLayerCondensation
