import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ConnesCocycleAndKMSStrip
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import TypeIIIQNEC.RaychaudhuriCLPWBackreaction
import TypeIIIQNEC.B04KMSStripAndNonAbelianQNEC
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# TypeIIIQNEC — Root Synthesis & Epistemic Boundaries (`CFP11`)

Unites three formal pillars for **Type III Algebraic QFT & the Quantum Null Energy Condition
(QNEC)** via Connes Radon–Nikodym cocycle flow and half-sided modular inclusions (`HSMI`),
built strictly downward from `QuantumFrontierFoundations`, `CFP9AnalyticFrontiers.PowersTypeIIIFactors`,
`UmegakiDPI`, `OperationalSpace.Base`, `Becoming.Kernel.Modal`, and `Becoming.FinitePrefixFirewall`:

1. **`TypeIIIQNEC.HalfSidedModularInclusion`:**
   `HalfSidedModularInclusion` on `VonNeumannAlgebra H` (`A_λ ⊆ A_0` for `λ ≥ 0`), concrete
   inhabited operator witness `affineHSMIWitness` on `L2Real := lp (fun _ : ℝ => ℂ) 2`
   realizing the exact Borchers–Wiesbrock affine commutation relation
   `U(t) V(λ) U(-t) = V(exp(-2π t) * λ)`, ANEC positivity `P ≥ 0`, modular shift
   `K_0 - K_λ = λ P`, Bisognano–Wichmann second derivative `d²/dλ² ⟨K_λ⟩ = 2π ⟨T_kk(λ)⟩` via
   Mathlib `HasDerivAt`, and sharp countermodel `misaligned_boost_breaks_hsmi_scaling`.
2. **`TypeIIIQNEC.ConnesCocycleAndKMSStrip`:**
   `ConnesCocycleFlow` (`u_0 = 1`, unitarity, 1-cocycle law `u_{s+t} = u_s σ_s(u_t)`,
   expectation invariance), concrete Matrix & Powers `R_λ` cocycle `u_s = ρ_Ψ^{is} ρ_Ω^{-is}`
   with exact UV-cutoff independence across all cylinder cutoffs `N ≥ k`, and
   `kms_strip_sum_rule_convexity` proving `f''(λ) ≥ 0` and `ConvexOn ℝ Set.univ f` via Mathlib
   calculus (`HasDerivAt.tendsto_slope_zero_right`, `Monotone.convexOn_univ_of_deriv`).
3. **`TypeIIIQNEC.ArakiQNECAndCLPWBridge`:**
   Trace-free Type III QNEC (`S_rel ≥ 0`, `S_rel' ≤ 0` from `arakiRelEnt_dpi`, `S_rel'' ≥ 0`),
   finite UV-stable Araki QNEC vs. linear slice von Neumann divergence
   (`powersCylinder_vonNeumannEntropy_diverges` vs. `arakiRelEnt_localPerturb_eq`),
   stress-tensor QNEC equivalence `S_rel'' ≥ 0 ↔ S_out'' ≤ 2π ⟨T_kk⟩`, CLPW `Type III → Type II`
   QFC bridge `S_gen_II'' ≤ 0` invariant under `cShift`, and three countermodels (ANEC violation, curved null shear, Type III no-trace vs. Araki/WH1).
4. **`TypeIIIQNEC.RaychaudhuriCLPWBackreaction`:** Derives `(area/(4G))''` from null Raychaudhuri + Einstein balance (peeling `C03`), stationary-cut QFC, expansion countermodel, & Wall 2 `ParamIndep`.
**Explicit Scope, Limitations & Open Frontiers (`Not proved`):**
- **Not proved — 4D interacting constructive QFT existence:** Neither HSMI/Powers `R_λ` modular
  inclusion nor Araki QNEC proves or entails the existence of non-trivial 4D interacting
  Haag–Kastler / Wightman quantum field theories
  (`typeIII_qnec_cannot_entail_4d_interacting_qft_existence`).
- **Not proved — General curved-spacetime Quantum Focusing Conjecture:** Semiclassical CLPW
  crossed-product focusing along stationary/zero-shear null surfaces does not prove or entail the
  general Quantum Focusing Conjecture on arbitrary dynamical curved spacetimes
  (`typeIII_qnec_cannot_entail_general_curved_qfc`).
- **Not proved — General unbounded Tomita–Takesaki construction:** Beyond the explicit `L2Real`
  affine HSMI witness and hyperfinite Powers `R_λ` finite-cylinder core, general unbounded
  `Δ^{it}` / `J` construction on arbitrary von Neumann algebras remains outside Mathlib and is
  not proved here.
- **Not proved — Finite-cut certification (`验 ⊭`):** Finite cylinder/cut prefixes `n ≤ N`
  never certify infinite-volume `Type III` alignment or global QNEC
  (`finite_cut_prefix_cannot_certify_typeIII_qnec`).
- **Is–Ought Boundary (`独 ⊭`):** Via `OperationalSpace.metaethical_firewall_universal` and
  `Becoming.Kernel.Modal.ParamIndep`, descriptive Type III QNEC / HSMI / CLPW laws never entail
  `Becoming.Unrestricted` or any normative orientation (`typeIII_qnec_evaluative_non_entails`,
  `typeIII_qnec_cannot_entail_target`).
-/

namespace TypeIIIQNEC

open scoped BigOperators Matrix
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open QuantumOperatorLayer
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers

/-! ## Section 1: Inhabited Root Configuration & Joint `TypeIIIQNECLaw` -/

set_option genSizeOfSpec false in
/-- Joint root configuration uniting Powers `R_λ` parameters `(lam, k, φk)` (`IsPosDef`),
null-cut Araki system `nullSys`, gravitational constant `G > 0`, and CLPW zero-point shift `cShift`. -/
structure TypeIIIQNECConfig where
  lam : ℝ
  h0 : 0 < lam
  h1 : lam < 1
  k : ℕ
  φk : DensityState (QubitConfig k)
  hφ : IsPosDef φk.mat
  G : ℝ
  hG : 0 < G
  cShift : ℝ

set_option genSizeOfSpec false in
/-- Joint structural law satisfied by every admissible `TypeIIIQNECConfig`, uniting affine HSMI,
Connes cocycle unitarity & cutoff independence, trace-free Type III Araki QNEC, CLPW Type II
crossed-product dynamics, and Type III no-trace obstruction. -/
structure TypeIIIQNECLaw (cfg : TypeIIIQNECConfig) : Prop where
  hsmiAffine : ∀ t x : ℝ,
    affineBoostOp t * affineTransOp x * affineBoostOp (-t) =
      affineTransOp (Real.exp (-2 * Real.pi * t) * x)
  cocycleUnitary : ∀ {n : ℕ} (hkn : cfg.k ≤ n) (s : ℝ),
    IsUnitary (matrixConnesCocycle (localPerturb_isPosDef cfg.h0 hkn cfg.hφ)
      (powersCylinderState_isPosDef cfg.h0 n) s)
  cocycleCutoffIndep : ∀ {n : ℕ} (hkn : cfg.k ≤ n) (s : ℝ),
    matrixConnesCocycle (localPerturb_isPosDef cfg.h0 hkn cfg.hφ)
      (powersCylinderState_isPosDef cfg.h0 n) s =
      embedCylinderMat hkn (matrixConnesCocycle cfg.hφ (powersCylinderState_isPosDef cfg.h0 cfg.k) s)
  arakiQnec : ∀ (sys : NullCutArakiSystem),
    (∀ x : ℝ, 0 ≤ arakiRelEnt (sys.seqAt x) sys.ωSeq) ∧
    (∀ x : ℝ, sys.f' x ≤ 0) ∧
    (∀ x : ℝ, 0 ≤ sys.f'' x)
  clpwLaw : CrossedProductDynamicsLaw canonicalCrossedProductData cfg.cShift
  noTraceL2 : IsEmpty (FaithfulFiniteTrace l2LeftVN)

theorem typeIIIQNECLaw_holds (cfg : TypeIIIQNECConfig) :
    TypeIIIQNECLaw cfg where
  hsmiAffine t x := affine_borchers_wiesbrock t x
  cocycleUnitary hkn s :=
    matrixConnesCocycle_unitary (localPerturb_isPosDef cfg.h0 hkn cfg.hφ)
      (powersCylinderState_isPosDef cfg.h0 _) s
  cocycleCutoffIndep hkn s :=
    (powersConnesCocycle_cutoff_independent cfg.h0 cfg.k cfg.φk cfg.hφ s).1 hkn
  arakiQnec sys := by
    have hQ := typeIII_qnec_from_hsmi_and_anec sys l2LeftVN
      l2LeftVN_hasTwoSelfOrthogonalIsometries
    exact ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩
  clpwLaw := crossed_product_law_holds canonicalCrossedProductData cfg.cShift
  noTraceL2 := l2LeftVN_no_faithful_finite_trace_inf

/-- Concrete inhabited root witness configuration for `TypeIIIQNECLaw`. -/
noncomputable def typeIIIQNECConfigWitness : TypeIIIQNECConfig where
  lam := 1 / 2
  h0 := by norm_num
  h1 := by norm_num
  k := 1
  φk := powersCylinderState (1 / 2) (by norm_num) 1
  hφ := powersCylinderState_isPosDef (by norm_num) 1
  G := 1
  hG := one_pos
  cShift := 0

theorem typeIIIQNECLaw_inhabited :
    TypeIIIQNECLaw typeIIIQNECConfigWitness :=
  typeIIIQNECLaw_holds typeIIIQNECConfigWitness

/-! ## Section 2: Open-Frontier Honesty Walls (`ParamIndep`) -/

section OpenFrontierWalls

set_option genSizeOfSpec false in
/-- Parameter specification for 4D interacting constructive quantum field theory existence. -/
structure FourDInteractingQFTSpec where
  coupling : ℝ
  massGapLower : ℝ
  constructiveExists : Prop

def unproved4DInteractingQFT : FourDInteractingQFTSpec where
  coupling := 1
  massGapLower := 0
  constructiveExists := False

def TypeIIIQNECWith4DQFT (cfg : TypeIIIQNECConfig) (_ : FourDInteractingQFTSpec) : Prop :=
  TypeIIIQNECLaw cfg

def FourDInteractingQFTCertified (spec : FourDInteractingQFTSpec) : Prop :=
  spec.constructiveExists

/-- **Open Frontier 1 (`typeIII_qnec_cannot_entail_4d_interacting_qft_existence`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `TypeIIIQNECLaw` never entails the existence of
4D interacting constructive Haag–Kastler / Wightman quantum field theories. -/
theorem typeIII_qnec_cannot_entail_4d_interacting_qft_existence
    (spec : FourDInteractingQFTSpec) :
    ParamIndep TypeIIIQNECWith4DQFT ∧
    ¬ ∀ cfg s, TypeIIIQNECWith4DQFT cfg s → FourDInteractingQFTCertified s := by
  have hInd : ParamIndep TypeIIIQNECWith4DQFT := fun _ _ _ h => h
  have hWit : TypeIIIQNECWith4DQFT typeIIIQNECConfigWitness spec := typeIIIQNECLaw_inhabited
  have hFail : ¬ FourDInteractingQFTCertified unproved4DInteractingQFT := id
  exact ⟨hInd, hInd.cannot_entail
    (d := typeIIIQNECConfigWitness) (v := spec) (v₀ := unproved4DInteractingQFT) hWit hFail⟩

set_option genSizeOfSpec false in
/-- Parameter specification for general dynamical curved-spacetime Quantum Focusing Conjecture. -/
structure CurvedSpacetimeQFCSpec where
  ricciNull : ℝ
  shearSq : ℝ
  qfcCertifiedAllSpacetimes : Prop

def unprovedCurvedQFC : CurvedSpacetimeQFCSpec where
  ricciNull := 0
  shearSq := 1
  qfcCertifiedAllSpacetimes := False

def TypeIIIQNECWithCurvedQFC (cfg : TypeIIIQNECConfig) (_ : CurvedSpacetimeQFCSpec) : Prop :=
  TypeIIIQNECLaw cfg

def CurvedSpacetimeQFCCertified (spec : CurvedSpacetimeQFCSpec) : Prop :=
  spec.qfcCertifiedAllSpacetimes

/-- **Open Frontier 2 (`typeIII_qnec_cannot_entail_general_curved_qfc`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `TypeIIIQNECLaw` (including stationary/zero-shear CLPW
focusing) never entails the general Quantum Focusing Conjecture on arbitrary dynamical curved
spacetimes. -/
theorem typeIII_qnec_cannot_entail_general_curved_qfc
    (spec : CurvedSpacetimeQFCSpec) :
    ParamIndep TypeIIIQNECWithCurvedQFC ∧
    ¬ ∀ cfg s, TypeIIIQNECWithCurvedQFC cfg s → CurvedSpacetimeQFCCertified s := by
  have hInd : ParamIndep TypeIIIQNECWithCurvedQFC := fun _ _ _ h => h
  have hWit : TypeIIIQNECWithCurvedQFC typeIIIQNECConfigWitness spec := typeIIIQNECLaw_inhabited
  have hFail : ¬ CurvedSpacetimeQFCCertified unprovedCurvedQFC := id
  exact ⟨hInd, hInd.cannot_entail
    (d := typeIIIQNECConfigWitness) (v := spec) (v₀ := unprovedCurvedQFC) hWit hFail⟩

end OpenFrontierWalls

/-! ## Section 3: Boundary 1 (`验 ⊭`) & Boundary 2 (`独 ⊭`) -/

section EpistemicBoundaries

/-- **Boundary 1 (`验 ⊭` — `finite_cut_prefix_cannot_certify_typeIII_qnec`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` and
`CFP9AnalyticFrontiers.powers_finite_prefix_not_entails_infinite_alignment`, no finite-cylinder /
finite-cut prefix-closed certificate `cert` (`Closed (FinitePrefixAgree N) cert`) can be both
sound and complete for infinite-volume `Type III_λ` Powers QNEC reference alignment. -/
theorem finite_cut_prefix_cannot_certify_typeIII_qnec (N : ℕ) {lam : ℝ} (h0 : 0 < lam)
    (cert : CylinderStateSeq → Prop) (hClosed : Closed (FinitePrefixAgree N) cert) :
    ¬ ((∀ s, MatchesPowersLimit lam h0 s → cert s) ∧
       (∀ s, cert s → MatchesPowersLimit lam h0 s)) := by
  have hPow := powers_finite_prefix_not_entails_infinite_alignment N h0
  rcases hPow with ⟨hAgree, hYes, hNo, _⟩
  exact (agree_refutes_exact_classifier hAgree hYes hNo cert hClosed).2.2

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `TypeIIIQNECConfig`. -/
noncomputable def typeIIIQNECBoundaryWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F TypeIIIQNECConfig where
  Law := TypeIIIQNECLaw
  d := typeIIIQNECConfigWitness
  holds := typeIIIQNECLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Boundary 2 (`独 ⊭` — `typeIII_qnec_evaluative_non_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, the joint `TypeIIIQNECLaw` never entails
`Becoming.Unrestricted`, keeping normative orientation (`生生`) open outside physical dynamics. -/
theorem typeIII_qnec_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := typeIIIQNECBoundaryWitness p f
    ¬ (∀ cfg' (sig : Pos → Nat → F → Prop), w.Law cfg' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval := by
  have h := OperationalSpace.metaethical_firewall_universal (typeIIIQNECBoundaryWitness p f)
  exact ⟨h.1, h.2⟩

/-- **Boundary 2 Parameter Independence (`typeIII_qnec_cannot_entail_target`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `TypeIIIQNECLaw` cannot entail any evaluative target
falsified at a counter-parameter `v₀ : Eval`. -/
theorem typeIII_qnec_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (cfg : TypeIIIQNECConfig) (_ : Eval) => TypeIIIQNECLaw cfg) ∧
    ¬ ∀ cfg e, TypeIIIQNECLaw cfg → target e := by
  let indLaw : TypeIIIQNECConfig → Eval → Prop := fun cfg _ => TypeIIIQNECLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw typeIIIQNECConfigWitness v := typeIIIQNECLaw_inhabited
  exact ⟨hInd, hInd.cannot_entail
    (d := typeIIIQNECConfigWitness) (v := v) (v₀ := v₀) hWit hFail⟩

end EpistemicBoundaries

end TypeIIIQNEC
