import MultiObserverQRFGluing.RelationalGluingCore
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import CFP9AnalyticFrontiers.UnifiedMotherLaw
import Mathlib.Tactic

/-!
# Multi-Observer CLPW Crossed-Product Dressing & `MotherSystem` Bridge (`MultiObserverQRFGluing.CLPWMultiObserverBridge`)

Lifts the `0`-axiom relational Čech/holonomy gluing core (`MultiObserverQRFGluing.RelationalGluingCore`)
to concrete Hilbert-space operator algebras on `L2Real := lp (fun _ : ℝ => ℂ) 2` and CLPW
Type II crossed-product observer clocks (`QuantumFrontierFoundations.ObserverClockAlgebra`,
`CFP9AnalyticFrontiers.UnifiedMotherLaw.MotherSystem`):

1. **Concrete Multi-Observer CLPW Dressing on `L2Real`:**
   - `qrfShiftUnitary`, `qrfTriangleLoopOp`, `qrfDressedTriangleLoop`, `gravHolonomyGenerator`.
   - **(a) Flat Holonomy Recovery (`flat_holonomy_recovers_exact_clpw_gluing`):**
     At `G = 0` or vanishing gravitational holonomy flux `Phi_ABC = 0` (with flat bare shifts),
     `qrfDressedTriangleLoop = 1`, `gluingDefect = 0`, `CrossedProductDynamicsLaw` holds with
     `ParamIndep` shift invariance, and bare Čech covers glue globally.
   - **(b) Curved Dressing No-Go (`curved_gravitational_dressing_gluing_nogo`):**
     At `G > 0` and `Phi_ABC ≠ 0` (with flat bare shifts), `gluingDefect ≥ |G * Phi_ABC| > 0`,
     the `L2Real` holonomy loop unitary separates from `1` (`√2 ≤ ‖U_loop - 1‖`), the
     boost–holonomy gravitational commutator `[U_boost(t), V(G * Phi_ABC)]` is strictly nonzero
     for every `t ≠ 0`, and any approximate tolerance `eps_QRF < |G * Phi_ABC|` fails.
2. **Approximate `eps_QRF` Corridor Folded into `CFP9AnalyticFrontiers.MotherSystem`:**
   - `qrfCorridorMotherSystem` folds multi-observer modular dressing, Type II clock shifts
     (`ParamIndep`), and single-observer marginal projections into `CFP9AnalyticFrontiers.MotherSystem`.
   - `qrf_mother_system_corridor_and_fiber_split` inherits all 5 `MotherLawProperties` laws,
     certifies `gluingDefect ≤ eps_QRF` inside the perturbative corridor, and lifts
     `single_observer_blind_to_holonomy` into `MotherSystem` `FiberSplit` obstruction.

**Explicit Scope & Limitations (`Not proved`):**
- Does not construct continuum 4D interacting AQFT (`Wall 1`) or general non-perturbative
  quantum gravity beyond the semiclassical CLPW clock-dressing model (`Strong Wall 2`).
- Does not certify global flatness from finite-window logs (`验 ⊭`) or derive normative stances
  from descriptive dynamics (`独 ⊭`).
-/

namespace MultiObserverQRFGluing

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open QuantumOperatorLayer
open QuantumMultiBody
open CausalFlowPhysics
open ScaleRenormalization.RenormalizationCore
open QuantumFrontierFoundations
open TypeIIIQNEC
open CFP9AnalyticFrontiers

noncomputable section

/-! ## Section 1: Concrete Multi-Observer CLPW Dressing Operators on `L2Real` -/

/-- Observer-to-observer QRF shift unitary `V(shift) = affineTransOp shift` on `L2Real`. -/
def qrfShiftUnitary (shift : ℝ) : L2Real →L[ℂ] L2Real :=
  affineTransOp shift

theorem qrfShiftUnitary_isUnitary (shift : ℝ) :
    star (qrfShiftUnitary shift) * qrfShiftUnitary shift = 1 ∧
    qrfShiftUnitary shift * star (qrfShiftUnitary shift) = 1 :=
  permOp_unitary (transEquiv shift)

/-- Triangle holonomy loop unitary `U_CA * U_BC * U_AB` on `L2Real`. -/
def qrfTriangleLoopOp (sAB sBC sCA : ℝ) : L2Real →L[ℂ] L2Real :=
  qrfShiftUnitary sCA * qrfShiftUnitary sBC * qrfShiftUnitary sAB

theorem qrfTriangleLoopOp_eq (sAB sBC sCA : ℝ) :
    qrfTriangleLoopOp sAB sBC sCA = affineTransOp (sAB + sBC + sCA) := by
  unfold qrfTriangleLoopOp qrfShiftUnitary
  rw [← affineTransOp_add, ← affineTransOp_add]
  congr 1
  ring

/-- Gravitationally dressed triangle holonomy loop unitary on `L2Real`:
`V(s_CA + G * a_CA) * V(s_BC + G * a_BC) * V(s_AB + G * a_AB)`. -/
def qrfDressedTriangleLoop (sAB sBC sCA G aAB aBC aCA : ℝ) : L2Real →L[ℂ] L2Real :=
  qrfTriangleLoopOp (sAB + G * aAB) (sBC + G * aBC) (sCA + G * aCA)

theorem qrfDressedTriangleLoop_eq (sAB sBC sCA G aAB aBC aCA : ℝ) :
    qrfDressedTriangleLoop sAB sBC sCA G aAB aBC aCA =
      affineTransOp ((sAB + sBC + sCA) + G * (aAB + aBC + aCA)) := by
  unfold qrfDressedTriangleLoop
  rw [qrfTriangleLoopOp_eq]
  congr 1
  ring

/-- Clock-shift gravitational holonomy generator `(G * Phi_ABC : ℂ) • 1` on `L2Real`. -/
def gravHolonomyGenerator (G Phi_ABC : ℝ) : L2Real →L[ℂ] L2Real :=
  ((G * Phi_ABC : ℝ) : ℂ) • (1 : L2Real →L[ℂ] L2Real)

theorem l2RealBasis_zero_norm : ‖l2RealBasis 0‖ = 1 := by
  have hSq : ‖l2RealBasis 0‖ ^ 2 = 1 := by
    rw [l2Real_norm_sq_eq_tsum]
    have hEq : (fun x : ℝ => ‖(l2RealBasis 0) x‖ ^ 2) = fun x : ℝ => if x = 0 then (1 : ℝ) else 0 := by
      funext x
      change ‖if x = (0 : ℝ) then (1 : ℂ) else 0‖ ^ 2 = _
      split_ifs <;> simp
    rw [hEq, tsum_ite_eq]
  nlinarith [norm_nonneg (l2RealBasis 0)]

theorem gravHolonomyGenerator_norm (G Phi_ABC : ℝ) :
    ‖gravHolonomyGenerator G Phi_ABC‖ = |G * Phi_ABC| := by
  have hNontriv : Nontrivial L2Real := ⟨⟨l2RealBasis 0, 0, fun h => by
    have h1 := l2RealBasis_zero_norm
    rw [h, norm_zero] at h1
    norm_num at h1⟩⟩
  unfold gravHolonomyGenerator
  rw [norm_smul, show (1 : L2Real →L[ℂ] L2Real) = ContinuousLinearMap.id ℂ L2Real from rfl,
    ContinuousLinearMap.norm_id, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Lower bound `√2 ≤ ‖affineTransOp δ - 1‖` on `L2Real` whenever `δ ≠ 0`. -/
theorem affineTransOp_sub_one_norm_ge_sqrt_two {δ : ℝ} (hδ : δ ≠ 0) :
    Real.sqrt 2 ≤ ‖affineTransOp δ - (1 : L2Real →L[ℂ] L2Real)‖ := by
  let v : L2Real := (affineTransOp δ - (1 : L2Real →L[ℂ] L2Real)) (l2RealBasis 0)
  have hv0 : v 0 = (-1 : ℂ) := by
    change (affineTransOp δ (l2RealBasis 0)) 0 - (l2RealBasis 0) 0 = (-1 : ℂ)
    have hTrans : (affineTransOp δ (l2RealBasis 0)) 0 = (if (0 : ℝ) - δ = 0 then (1 : ℂ) else 0) := rfl
    have hZero : (l2RealBasis 0) 0 = (1 : ℂ) := by
      change (if (0 : ℝ) = 0 then (1 : ℂ) else 0) = 1
      simp
    have hNe : (0 : ℝ) - δ ≠ 0 := by intro h; apply hδ; linarith
    rw [hTrans, if_neg hNe, hZero]
    ring
  have hvδ : v δ = (1 : ℂ) := by
    change (affineTransOp δ (l2RealBasis 0)) δ - (l2RealBasis 0) δ = (1 : ℂ)
    have hTrans : (affineTransOp δ (l2RealBasis 0)) δ = (if δ - δ = 0 then (1 : ℂ) else 0) := rfl
    have hZero : (l2RealBasis 0) δ = (0 : ℂ) := by
      change (if δ = (0 : ℝ) then (1 : ℂ) else 0) = 0
      rw [if_neg hδ]
    rw [hTrans, sub_self, if_pos rfl, hZero, sub_zero]
  have hSumm : Summable (fun x : ℝ => ‖v x‖ ^ 2) := (memℓp_real_two_iff (v : ℝ → ℂ)).mp v.2
  have hFin : ∑ x ∈ ({0, δ} : Finset ℝ), ‖v x‖ ^ 2 ≤ ∑' x : ℝ, ‖v x‖ ^ 2 :=
    hSumm.sum_le_tsum {0, δ} (fun x _ => sq_nonneg _)
  have hSumEq : ∑ x ∈ ({0, δ} : Finset ℝ), ‖v x‖ ^ 2 = (2 : ℝ) := by
    rw [Finset.sum_pair hδ.symm, hv0, hvδ]
    norm_num
  have hvSq : (2 : ℝ) ≤ ‖v‖ ^ 2 := by
    rw [l2Real_norm_sq_eq_tsum]
    linarith
  have hOp : ‖v‖ ≤ ‖affineTransOp δ - (1 : L2Real →L[ℂ] L2Real)‖ := by
    have hLe := (affineTransOp δ - (1 : L2Real →L[ℂ] L2Real)).le_opNorm (l2RealBasis 0)
    rwa [l2RealBasis_zero_norm, mul_one] at hLe
  have hSqOp : (2 : ℝ) ≤ ‖affineTransOp δ - (1 : L2Real →L[ℂ] L2Real)‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (affineTransOp δ - (1 : L2Real →L[ℂ] L2Real))]
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hSqOp⟩

/-- Nonzero boost–holonomy commutator `[affineBoostOp t, affineTransOp δ] ≠ 0` on `L2Real`
whenever `t ≠ 0` and `δ ≠ 0`. -/
theorem affineBoost_trans_commutator_ne_zero {t δ : ℝ} (ht : t ≠ 0) (hδ : δ ≠ 0) :
    affineBoostOp t * affineTransOp δ - affineTransOp δ * affineBoostOp t ≠ 0 := by
  intro hZero
  have hComm : affineBoostOp t * affineTransOp δ = affineTransOp δ * affineBoostOp t :=
    sub_eq_zero.mp hZero
  have hConj : affineBoostOp t * affineTransOp δ * affineBoostOp (-t) = affineTransOp δ := by
    have hSwap : affineBoostOp t * affineTransOp δ * affineBoostOp (-t) =
        affineTransOp δ * (affineBoostOp t * affineBoostOp (-t)) := by
      rw [hComm, mul_assoc]
    rw [hSwap, ← affineBoostOp_add, add_neg_cancel, affineBoostOp_zero, mul_one]
  rw [affine_borchers_wiesbrock] at hConj
  have hApp := congrArg (fun op : L2Real →L[ℂ] L2Real => (op (l2RealBasis 0)) δ) hConj
  dsimp only at hApp
  have hExpNe : Real.exp (-2 * Real.pi * t) ≠ 1 := by
    intro hOne
    rw [← Real.exp_zero] at hOne
    have hArg : -2 * Real.pi * t = 0 := Real.exp_injective hOne
    have hProd : (-2 * Real.pi) * t = 0 := by linarith
    rcases mul_eq_zero.mp hProd with h2pi | ht0
    · linarith [Real.pi_pos]
    · exact ht ht0
  have hShiftNe : δ - Real.exp (-2 * Real.pi * t) * δ ≠ 0 := by
    intro h0
    have hEq : (1 - Real.exp (-2 * Real.pi * t)) * δ = 0 := by linarith
    rcases mul_eq_zero.mp hEq with h1 | hd
    · apply hExpNe; linarith
    · exact hδ hd
  have hL : (affineTransOp (Real.exp (-2 * Real.pi * t) * δ) (l2RealBasis 0)) δ = (0 : ℂ) := by
    change (if δ - Real.exp (-2 * Real.pi * t) * δ = 0 then (1 : ℂ) else 0) = 0
    rw [if_neg hShiftNe]
  have hR : (affineTransOp δ (l2RealBasis 0)) δ = (1 : ℂ) := by
    change (if δ - δ = 0 then (1 : ℂ) else 0) = 1
    rw [sub_self, if_pos rfl]
  rw [hL, hR] at hApp
  exact zero_ne_one hApp

/-! ## Section 2: Multi-Observer CLPW Configuration, Recovery, No-Go, and `MotherSystem` -/

set_option genSizeOfSpec false in
/-- Multi-observer CLPW crossed-product configuration pairing Newton coupling `G`, bare observer
shifts `(sAB, sBC, sCA)`, gravitational holonomy flux `(aAB, aBC, aCA)`, approximate gluing
corridor `eps_QRF`, modular/dressing residual `loopResidual`, and CLPW observer-clock data. -/
structure MultiObserverCLPWConfig where
  G : ℝ
  hG : 0 ≤ G
  sAB : ℝ
  sBC : ℝ
  sCA : ℝ
  aAB : ℝ
  aBC : ℝ
  aCA : ℝ
  eps_QRF : ℝ
  heps : 0 ≤ eps_QRF
  loopResidual : ℝ
  hRes : 0 ≤ loopResidual
  alg : ObserverClockAlgebra (Fin 2)
  crossedData : CrossedProductStateData
  cShift : ℝ

def MultiObserverCLPWConfig.triangleFlux (cfg : MultiObserverCLPWConfig) : ℝ :=
  cfg.aAB + cfg.aBC + cfg.aCA

def MultiObserverCLPWConfig.dressedTriangleHolonomy (cfg : MultiObserverCLPWConfig) : ℝ :=
  (cfg.sAB + cfg.G * cfg.aAB) + (cfg.sBC + cfg.G * cfg.aBC) + (cfg.sCA + cfg.G * cfg.aCA)

def MultiObserverCLPWConfig.gluingDefect (cfg : MultiObserverCLPWConfig) : ℝ :=
  |cfg.dressedTriangleHolonomy| + cfg.loopResidual

theorem MultiObserverCLPWConfig.dressedTriangleHolonomy_eq (cfg : MultiObserverCLPWConfig) :
    cfg.dressedTriangleHolonomy =
      (cfg.sAB + cfg.sBC + cfg.sCA) + cfg.G * cfg.triangleFlux := by
  unfold dressedTriangleHolonomy triangleFlux
  ring

theorem MultiObserverCLPWConfig.gluingDefect_ge_holonomy_of_bare_flat
    (cfg : MultiObserverCLPWConfig) (hBare : cfg.sAB + cfg.sBC + cfg.sCA = 0) :
    |cfg.G * cfg.triangleFlux| ≤ cfg.gluingDefect := by
  unfold gluingDefect
  rw [cfg.dressedTriangleHolonomy_eq, hBare, zero_add]
  linarith [cfg.hRes]

/-- **(a) Flat Holonomy Exact CLPW Gluing Recovery (`flat_holonomy_recovers_exact_clpw_gluing`):**
When `G = 0` or `triangleFlux = 0` (with flat bare shifts and zero modular loop residual):
1. On `L2Real`, `qrfDressedTriangleLoop = 1` (`‖... - 1‖ = 0`) and `gluingDefect = 0`.
2. `CrossedProductDynamicsLaw cfg.crossedData cfg.cShift` holds and is `ParamIndep` across
   clock zero-point shifts `cShift`.
3. Any integer Čech cover with vanishing cycle holonomy glues globally (`GluesToGlobalFrame`). -/
theorem flat_holonomy_recovers_exact_clpw_gluing (cfg : MultiObserverCLPWConfig)
    (hFlatGrav : cfg.G = 0 ∨ cfg.triangleFlux = 0)
    (hBare : cfg.sAB + cfg.sBC + cfg.sCA = 0) (hRes0 : cfg.loopResidual = 0) :
    (‖qrfDressedTriangleLoop cfg.sAB cfg.sBC cfg.sCA cfg.G cfg.aAB cfg.aBC cfg.aCA -
        (1 : L2Real →L[ℂ] L2Real)‖ = 0 ∧
      cfg.gluingDefect = 0) ∧
    (CrossedProductDynamicsLaw cfg.crossedData cfg.cShift ∧
      ParamIndep CrossedProductDynamicsLaw) ∧
    (∀ {Obs : Type}, Obs → ∀ (cover : QRFPatchCover Obs Int intQRFGroup),
      cover.CycleHolonomyVanishes → cover.GluesToGlobalFrame) := by
  have hZeroProd : cfg.G * cfg.triangleFlux = 0 := by
    rcases hFlatGrav with hG0 | hPhi0
    · simp [hG0]
    · simp [hPhi0]
  have hOp : qrfDressedTriangleLoop cfg.sAB cfg.sBC cfg.sCA cfg.G cfg.aAB cfg.aBC cfg.aCA = 1 := by
    rw [qrfDressedTriangleLoop_eq, hBare, zero_add]
    change affineTransOp (cfg.G * cfg.triangleFlux) = 1
    rw [hZeroProd, affineTransOp_zero]
  have hNorm : ‖qrfDressedTriangleLoop cfg.sAB cfg.sBC cfg.sCA cfg.G cfg.aAB cfg.aBC cfg.aCA -
      (1 : L2Real →L[ℂ] L2Real)‖ = 0 := by
    rw [hOp, sub_self, norm_zero]
  have hDef : cfg.gluingDefect = 0 := by
    unfold MultiObserverCLPWConfig.gluingDefect
    rw [cfg.dressedTriangleHolonomy_eq, hBare, zero_add, hZeroProd, abs_zero, hRes0, add_zero]
  exact ⟨⟨hNorm, hDef⟩,
    ⟨crossed_product_law_holds cfg.crossedData cfg.cShift, crossed_product_law_paramIndep⟩,
    fun base cover hCyc => (QRFPatchCover.qrf_cech_cocycle_gluing_iff base cover).mpr hCyc⟩

/-- **(b) Curved Gravitational Dressing Lower-Bound No-Go (`curved_gravitational_dressing_gluing_nogo`):**
Whenever `0 < cfg.G`, `cfg.triangleFlux ≠ 0`, and bare shifts are flat (`sAB + sBC + sCA = 0`):
1. `0 < |cfg.G * cfg.triangleFlux| = ‖gravHolonomyGenerator cfg.G cfg.triangleFlux‖ ≤ cfg.gluingDefect`.
2. On `L2Real`, `√2 ≤ ‖qrfDressedTriangleLoop - 1‖` and the boost–holonomy commutator
   `[affineBoostOp t, affineTransOp (G * Phi_ABC)]` is nonzero for every `t ≠ 0`.
3. Every corridor tolerance `cfg.eps_QRF < |cfg.G * cfg.triangleFlux|` (in particular exact gluing
   `eps_QRF = 0`) is strictly violated (`cfg.eps_QRF < cfg.gluingDefect`). -/
theorem curved_gravitational_dressing_gluing_nogo (cfg : MultiObserverCLPWConfig)
    (hGPos : 0 < cfg.G) (hFlux : cfg.triangleFlux ≠ 0) (hBare : cfg.sAB + cfg.sBC + cfg.sCA = 0) :
    (0 < |cfg.G * cfg.triangleFlux| ∧
      ‖gravHolonomyGenerator cfg.G cfg.triangleFlux‖ = |cfg.G * cfg.triangleFlux| ∧
      |cfg.G * cfg.triangleFlux| ≤ cfg.gluingDefect) ∧
    (Real.sqrt 2 ≤ ‖qrfDressedTriangleLoop cfg.sAB cfg.sBC cfg.sCA cfg.G cfg.aAB cfg.aBC cfg.aCA -
        (1 : L2Real →L[ℂ] L2Real)‖ ∧
      ∀ {t : ℝ}, t ≠ 0 →
        affineBoostOp t * affineTransOp (cfg.G * cfg.triangleFlux) -
          affineTransOp (cfg.G * cfg.triangleFlux) * affineBoostOp t ≠ 0) ∧
    (cfg.eps_QRF < |cfg.G * cfg.triangleFlux| → cfg.eps_QRF < cfg.gluingDefect) := by
  have hProdNe : cfg.G * cfg.triangleFlux ≠ 0 := mul_ne_zero hGPos.ne' hFlux
  have hAbsPos : 0 < |cfg.G * cfg.triangleFlux| := abs_pos.mpr hProdNe
  have hGenNorm : ‖gravHolonomyGenerator cfg.G cfg.triangleFlux‖ = |cfg.G * cfg.triangleFlux| :=
    gravHolonomyGenerator_norm cfg.G cfg.triangleFlux
  have hDefLe := cfg.gluingDefect_ge_holonomy_of_bare_flat hBare
  have hOpEq : qrfDressedTriangleLoop cfg.sAB cfg.sBC cfg.sCA cfg.G cfg.aAB cfg.aBC cfg.aCA =
      affineTransOp (cfg.G * cfg.triangleFlux) := by
    rw [qrfDressedTriangleLoop_eq, hBare, zero_add]
    rfl
  have hSqrt2 : Real.sqrt 2 ≤ ‖qrfDressedTriangleLoop cfg.sAB cfg.sBC cfg.sCA cfg.G cfg.aAB cfg.aBC cfg.aCA -
      (1 : L2Real →L[ℂ] L2Real)‖ := by
    rw [hOpEq]
    exact affineTransOp_sub_one_norm_ge_sqrt_two hProdNe
  have hComm : ∀ {t : ℝ}, t ≠ 0 →
      affineBoostOp t * affineTransOp (cfg.G * cfg.triangleFlux) -
        affineTransOp (cfg.G * cfg.triangleFlux) * affineBoostOp t ≠ 0 :=
    fun ht => affineBoost_trans_commutator_ne_zero ht hProdNe
  have hEpsBreak : cfg.eps_QRF < |cfg.G * cfg.triangleFlux| → cfg.eps_QRF < cfg.gluingDefect :=
    fun hLt => lt_of_lt_of_le hLt hDefLe
  exact ⟨⟨hAbsPos, hGenNorm, hDefLe⟩, ⟨hSqrt2, @hComm⟩, hEpsBreak⟩

/-- **(c) Folded `CFP9AnalyticFrontiers.UnifiedMotherLaw.MotherSystem` for Multi-Observer QRF:**
Pairs CLPW Type II modular-dressed states `DensityState (Fin 2)` with 3-observer Čech overlap
patches `TrianglePatchState`, projected onto `(vonNeumannEnt ρ, singleObserverProj patch)`. -/
def qrfCorridorMotherSystem (cfg : MultiObserverCLPWConfig) : MotherSystem where
  State := DensityState (Fin 2) × TrianglePatchState
  Summary := ℝ × Int
  Anchor := ℝ
  proj s := (vonNeumannEnt s.1, singleObserverProj s.2)
  microStep s₁ s₂ :=
    (∃ p : ℝ,
      s₂.1 = (unitaryKrausChannel
        (modularDressingUnitary (SpectralWitness.ofHermitian cfg.alg.hH_mod) p)
        (modularDressingUnitary_isUnitary (SpectralWitness.ofHermitian cfg.alg.hH_mod) p).1).applyDensity s₁.1) ∧
    singleObserverProj s₁.2 = singleObserverProj s₂.2
  macroStep q₁ q₂ := q₁ = q₂
  live s := 0 ≤ vonNeumannEnt s.1 ∧ triangleGlues s.2
  forward_sound := by
    intro s₁ s₂ ⟨⟨p, hp⟩, hPatch⟩
    ext
    · rw [hp]
      exact (vonNeumannEnt_unitary_invariant _
        (modularDressingUnitary_isUnitary (SpectralWitness.ofHermitian cfg.alg.hH_mod) p) s₁.1).symm
    · exact hPatch
  backward_lift := by
    intro s₁ q' hEq
    let w := SpectralWitness.ofHermitian cfg.alg.hH_mod
    let U := modularDressingUnitary w 0
    let hU := modularDressingUnitary_isUnitary w 0
    refine ⟨((unitaryKrausChannel U hU.1).applyDensity s₁.1, s₁.2), ⟨⟨0, rfl⟩, rfl⟩, ?_⟩
    rw [← hEq]
    ext
    · exact vonNeumannEnt_unitary_invariant U hU s₁.1
    · rfl
  deltaInvariant s₁ s₂ c :=
    typeIIRenormalizedEntropy c s₂.1 cfg.alg.clockTerm -
      typeIIRenormalizedEntropy c s₁.1 cfg.alg.clockTerm
  anchor_invariant s₁ s₂ c₁ c₂ :=
    typeIIRenormalizedEntropy_diff_invariant c₁ c₂ s₁.1 s₂.1 cfg.alg.clockTerm cfg.alg.clockTerm
  anchorLaw _ c := CrossedProductDynamicsLaw cfg.crossedData c
  anchor_law_indep _ c₁ c₂ h := crossed_product_law_paramIndep cfg.crossedData c₁ c₂ h

/-- Named `Prop`-valued bundle for `qrf_mother_system_corridor_and_fiber_split` (Gate 3b). -/
structure QRFMotherCorridorSummary (cfg : MultiObserverCLPWConfig) : Prop where
  motherHolds : MotherLawProperties (qrfCorridorMotherSystem cfg)
  corridorBound :
    cfg.sAB + cfg.sBC + cfg.sCA = 0 →
    |cfg.G * cfg.triangleFlux| + cfg.loopResidual ≤ cfg.eps_QRF →
    cfg.gluingDefect ≤ cfg.eps_QRF
  singleObserverFiberSplit :
    FiberSplit (qrfCorridorMotherSystem cfg).proj (qrfCorridorMotherSystem cfg).live
  noClosedCert :
    ∀ cert : (DensityState (Fin 2) × TrianglePatchState) → Prop,
      Closed (FiberRel (qrfCorridorMotherSystem cfg).proj) cert →
      ¬ ((∀ s, (qrfCorridorMotherSystem cfg).live s → cert s) ∧
         (∀ s, cert s → (qrfCorridorMotherSystem cfg).live s))
  anchorNonEntails :
    ∀ c₀ : ℝ, ¬ (∀ s c, (qrfCorridorMotherSystem cfg).anchorLaw s c → c = c₀)

theorem qrf_mother_system_corridor_and_fiber_split (cfg : MultiObserverCLPWConfig) :
    QRFMotherCorridorSummary cfg where
  motherHolds := motherLawProperties_holds (qrfCorridorMotherSystem cfg)
  corridorBound hBare hCorr := by
    unfold MultiObserverCLPWConfig.gluingDefect
    rw [cfg.dressedTriangleHolonomy_eq, hBare, zero_add]
    exact hCorr
  singleObserverFiberSplit := by
    refine ⟨(DensityState.maxMixed (Fin 2), flatTrianglePatch),
      (DensityState.maxMixed (Fin 2), frustratedTrianglePatch), rfl,
      ⟨vonNeumannEnt_nonneg _, rfl⟩, ?_⟩
    rintro ⟨_, hBad⟩
    exact Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 2 = Int.ofNat 0 from hBad))
  noClosedCert cert hClosed := by
    have hSplit : FiberSplit (qrfCorridorMotherSystem cfg).proj (qrfCorridorMotherSystem cfg).live := by
      refine ⟨(DensityState.maxMixed (Fin 2), flatTrianglePatch),
        (DensityState.maxMixed (Fin 2), frustratedTrianglePatch), rfl,
        ⟨vonNeumannEnt_nonneg _, rfl⟩, ?_⟩
      rintro ⟨_, hBad⟩
      exact Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 2 = Int.ofNat 0 from hBad))
    exact mother_fiber_split_refutes_global_cert (qrfCorridorMotherSystem cfg) hSplit cert hClosed
  anchorNonEntails c₀ :=
    (mother_anchor_non_entails_target (qrfCorridorMotherSystem cfg)
      (s₀ := (DensityState.maxMixed (Fin 2), flatTrianglePatch)) (a₀ := cfg.cShift)
      (crossed_product_law_holds cfg.crossedData cfg.cShift)
      (fun c : ℝ => c = c₀) (a₁ := c₀ + 1)
      (fun h => one_ne_zero ((add_sub_cancel_left c₀ 1).symm.trans ((congrArg (· - c₀) h).trans (sub_self c₀))))).2

end

end MultiObserverQRFGluing
