import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import UmegakiDPI.Corollaries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# `B04` KMS-Strip Modular Peel & Non-Abelian Edge-Mode QNEC (`TypeIIIQNEC.B04KMSStripAndNonAbelianQNEC`)

Formalizes two extensions of `TypeIIIQNEC` (`PF4` Track 3 Part 2):
1. **`B04` Peel (`KMSModularGeneratorData`, `kmsModular_to_nullCutArakiSystem`,
   `b04_qnec_from_kms_modular`, `expNullCutModularWitness`):**
   Replaces `NullCutArakiSystem`'s verbatim `hStripPos`, `hSumRule`, and `nonneg_at` fields with a
   positive modular energy-density generator `T_kk ≥ 0`, KMS-strip analytic weight `kmsWeight ≥ 0`,
   and Bisognano–Wichmann modular second-variation inequality `2π T_kk ≤ f''`, deriving
   `NullCutArakiSystem` via Mathlib's Mean Value Theorem (`exists_hasDerivAt_eq_slope`) and
   `UmegakiDPI.umegakiRelEnt_nonneg` and directly invoking
   `TypeIIIQNEC.typeIII_qnec_from_hsmi_and_anec`. Constructs a genuine non-trivial (`f'' > 0`)
   analytic Powers `R_{1/2}` cylinder witness (`f(x) = Real.exp (-x)`, `f''(x) = Real.exp (-x) > 0`)
   via horizontal slicing and sitewise depolarizing `CylinderChannel`s, plus the finite-window
   strictly positive sum-rule theorem (`kmsModular_local_window_sum_rule`).
2. **Donnelly–Wall / Soni–Trivedi 3-Term Non-Abelian Edge-Mode Entropy Theorem (`NonAbelianEdgeModeData`,
   `donnelly_wall_soni_trivedi_three_term_entropy`, `nonabelian_edge_entropy_pos_iff`,
   `center_choice_fiber_split_distillable_invariant`):**
   Constructs the block-diagonal extended gauge-sector density state
   `extendedEdgeDensity` on `⨁_r (ℂ^{d_r} ⊗ ℂ^{m_r})`, proves the exact 3-term Mathlib `Real.log`
   decomposition `S_ext = H_center + ∑_r p_r log(d_r) + S_distill`, proves strict positivity
   `0 < ∑_r p_r log(d_r) ↔ ∃ r, 0 < p_r ∧ 2 ≤ d_r`, constructs the center-choice
   `Becoming.Kernel.Modal.FiberSplit` leaving `S_distill` and classical sector weights invariant,
   and establishes `FinitePrefixFirewall` (`验 ⊭`, `edge_mode_cutoff_prefix_cannot_certify`) and
   `ParamIndep` (`独 ⊭`, `b04_kms_nonabelian_not_entails_normative`).

Scope & Limitations (`Not proved`): the `B04` peel derives `NullCutArakiSystem` from modular-flow
second-variation bounds and exhibits an explicit product witness in `R_{1/2}`, without constructing
unbounded Tomita–Takesaki `Δ^{it}` on general interacting 4D QFTs; finite Casimir/irrep cutoffs
never certify exact infinite-rank edge-mode entropy (`验 ⊭`), and descriptive QNEC/edge-mode
laws never entail `Becoming.Unrestricted` or normative choice (`独 ⊭`).
-/

namespace TypeIIIQNEC

open scoped BigOperators Matrix Topology
open Filter Topology Real
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open OperationalSpace.InfiniteDim
open InfiniteDimOperational
open QuantumOperatorLayer
open UmegakiDPI
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers

noncomputable section

/-! ## Section 1: `B04` Peel — Deriving `NullCutArakiSystem` from KMS Modular Flow -/

section B04KMSModularPeel

set_option genSizeOfSpec false in
/-- Modular-flow / KMS-strip energy-density generator bundle peeling `NullCutArakiSystem`'s
assumed `nonneg_at`, `hStripPos`, and `hSumRule` fields. -/
structure KMSModularGeneratorData where
  seqAt : ℝ → CylinderStateSeq
  ωSeq : CylinderStateSeq
  resChannel : ∀ {lam₁ lam₂ : ℝ}, lam₁ ≤ lam₂ → CylinderChannel
  res_state : ∀ {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂),
    (resChannel h).applySeq (seqAt lam₁) = seqAt lam₂
  res_ref : ∀ {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂),
    (resChannel h).applySeq ωSeq = ωSeq
  supp : ∀ lam m, SupportLe ((seqAt lam).state m).mat (ωSeq.state m).mat
  bdd : ∀ lam, BddAbove (Set.range fun m => umegakiRelEnt ((seqAt lam).state m) (ωSeq.state m))
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  hasDeriv1 : ∀ lam, HasDerivAt (fun x => arakiRelEnt (seqAt x) ωSeq) (f' lam) lam
  hasDeriv2 : ∀ lam, HasDerivAt f' (f'' lam) lam
  T_kk : ℝ → ℝ
  hT_nonneg : ∀ x : ℝ, 0 ≤ T_kk x
  kmsWeight : ℝ → ℝ
  hKms_nonneg : ∀ y : ℝ, -1 / 2 ≤ y → y ≤ 0 → 0 ≤ kmsWeight y
  hKms_end : kmsWeight (-1 / 2) = 1
  hModularSecond : ∀ x : ℝ, 2 * Real.pi * T_kk x ≤ f'' x
  stripFloor : ℝ → ℝ
  hFloor_nonneg : ∀ lam : ℝ, 0 ≤ stripFloor lam
  hFloor_le : ∀ lam x : ℝ, lam ≤ x → stripFloor lam ≤ 2 * Real.pi * T_kk x

/-- **Deriving `NullCutArakiSystem` (`kmsModular_to_nullCutArakiSystem`):**
Discharges `nonneg_at` via `umegakiRelEnt_nonneg` + `le_ciSup`, discharges `hStripPos` from
`kmsWeight` + `stripFloor` nonnegativity, and discharges `hSumRule` via Mathlib's Mean Value
Theorem (`exists_hasDerivAt_eq_slope`) from `hasDeriv2` + `hModularSecond` + `hFloor_le`. -/
def kmsModular_to_nullCutArakiSystem (K : KMSModularGeneratorData) :
    NullCutArakiSystem where
  seqAt := K.seqAt
  ωSeq := K.ωSeq
  resChannel := K.resChannel
  res_state := K.res_state
  res_ref := K.res_ref
  supp := K.supp
  bdd := K.bdd
  nonneg_at lam :=
    (umegakiRelEnt_nonneg ((K.seqAt lam).state 0) (K.ωSeq.state 0) (K.supp lam 0)).trans
      (le_ciSup (K.bdd lam) 0)
  f' := K.f'
  f'' := K.f''
  hasDeriv1 := K.hasDeriv1
  hasDeriv2 := K.hasDeriv2
  w := 1
  hw := zero_le_one
  stripANEC y lam := K.kmsWeight y * K.stripFloor lam
  hStripPos y hyLo hyHi lam :=
    mul_nonneg (K.hKms_nonneg y hyLo hyHi) (K.hFloor_nonneg lam)
  hSumRule lam h hh := by
    have hCont : ContinuousOn K.f' (Set.Icc lam (lam + h)) := fun x _ =>
      (K.hasDeriv2 x).continuousAt.continuousWithinAt
    have hDeriv : ∀ x ∈ Set.Ioo lam (lam + h), HasDerivAt K.f' (K.f'' x) x := fun x _ =>
      K.hasDeriv2 x
    obtain ⟨c, hcMem, hcSlope⟩ := exists_hasDerivAt_eq_slope K.f' K.f'' (by linarith) hCont hDeriv
    have hDiff : K.f' (lam + h) - K.f' lam = K.f'' c * h := by
      have hSub : (lam + h) - lam = h := by ring
      rw [hSub] at hcSlope
      have hMul := congrArg (· * h) hcSlope
      have hCancel : (K.f' (lam + h) - K.f' lam) / h * h = K.f' (lam + h) - K.f' lam :=
        div_mul_cancel₀ _ hh.ne'
      linarith
    have hFloorC : K.stripFloor lam ≤ K.f'' c :=
      (K.hFloor_le lam c hcMem.1.le).trans (K.hModularSecond c)
    rw [hDiff, one_mul, K.hKms_end, one_mul]
    exact mul_le_mul_of_nonneg_right hFloorC hh.le

/-- **Direct Invocation of `TypeIIIQNEC.typeIII_qnec_from_hsmi_and_anec` (`b04_qnec_from_kms_modular`):**
Routes any `KMSModularGeneratorData` through `kmsModular_to_nullCutArakiSystem` directly into
`TypeIIIQNEC.typeIII_qnec_from_hsmi_and_anec`. -/
theorem b04_qnec_from_kms_modular (K : KMSModularGeneratorData)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hIso : HasTwoSelfOrthogonalIsometries M) :
    let f : ℝ → ℝ := fun x => arakiRelEnt (K.seqAt x) K.ωSeq
    (∀ x : ℝ, 0 ≤ f x) ∧
    (∀ x : ℝ, K.f' x ≤ 0) ∧
    (∀ x : ℝ, 0 ≤ K.f'' x) ∧
    ConvexOn ℝ Set.univ f ∧
    IsEmpty (FaithfulFiniteTrace M) ∧
    (letI : CStarAlgebra M.toStarSubalgebra := vonNeumannCStarAlgebra M
    ∀ (T : UnitalPositiveMap M.toStarSubalgebra M.toStarSubalgebra)
        (ρ σ : CStarHermSpan M.toStarSubalgebra),
      (cstarBaseNormSpace M.toStarSubalgebra).baseDist
          (T.pullbackUnitMap.map ρ) (T.pullbackUnitMap.map σ) ≤
        (cstarBaseNormSpace M.toStarSubalgebra).baseDist ρ σ) :=
  typeIII_qnec_from_hsmi_and_anec (kmsModular_to_nullCutArakiSystem K) M hIso

/-- **Finite-Window Positive Energy-Density Sum Rule (`kmsModular_local_window_sum_rule`):**
On any finite null-cut interval `[a, b]` (`a < b`), any positive lower bound `E₀ ≤ 2π T_kk(x)` on
`[a, b]` yields `E₀ * (b - a) ≤ f'(b) - f'(a)` (strictly positive when `0 < E₀`), explaining why
global `f' ≤ 0` on `ℝ` forces the global `[lam, ∞)` floor to vanish even when `0 < T_kk x` and
`0 < f'' x` everywhere on `ℝ`. -/
theorem kmsModular_local_window_sum_rule (K : KMSModularGeneratorData)
    {a b E₀ : ℝ} (hab : a < b)
    (hE : ∀ x ∈ Set.Icc a b, E₀ ≤ 2 * Real.pi * K.T_kk x) :
    E₀ * (b - a) ≤ K.f' b - K.f' a ∧
    (0 < E₀ → 0 < K.f' b - K.f' a) := by
  have hCont : ContinuousOn K.f' (Set.Icc a b) := fun x _ =>
    (K.hasDeriv2 x).continuousAt.continuousWithinAt
  have hDeriv : ∀ x ∈ Set.Ioo a b, HasDerivAt K.f' (K.f'' x) x := fun x _ =>
    K.hasDeriv2 x
  obtain ⟨c, hcMem, hcSlope⟩ := exists_hasDerivAt_eq_slope K.f' K.f'' hab hCont hDeriv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hDiff : K.f' b - K.f' a = K.f'' c * (b - a) := by
    have hMul := congrArg (· * (b - a)) hcSlope
    have hCancel : (K.f' b - K.f' a) / (b - a) * (b - a) = K.f' b - K.f' a :=
      div_mul_cancel₀ _ hba.ne'
    linarith
  have hcLe : E₀ ≤ K.f'' c :=
    (hE c ⟨hcMem.1.le, hcMem.2.le⟩).trans (K.hModularSecond c)
  have hIneq : E₀ * (b - a) ≤ K.f' b - K.f' a := by
    rw [hDiff]
    exact mul_le_mul_of_nonneg_right hcLe hba.le
  exact ⟨hIneq, fun hEpos => lt_of_lt_of_le (mul_pos hEpos hba) hIneq⟩

end B04KMSModularPeel

/-! ## Section 2: Concrete Non-Trivial (`f'' > 0`) Analytic Powers `R_{1/2}` Witness -/

section ConcreteExpWitness

theorem lamHalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num

/-- Single-qubit Powers `R_{1/2}` probability distribution `(2/3, 1/3)`. -/
noncomputable def powersHalfSingleDist : ObservationalFidelity.FinDist (Fin 2) where
  w := powersWeight (1 / 2)
  nonneg i := (powersWeight_pos lamHalf_pos i).le
  sum_eq_one := powersWeight_sum lamHalf_pos

/-- Binary distribution `(p, 1 - p)` on `Fin 2` for `p ∈ [0, 1]`. -/
noncomputable def qubitBinDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ObservationalFidelity.FinDist (Fin 2) where
  w i := if i = 0 then p else 1 - p
  nonneg i := by
    fin_cases i
    · simpa using hp0
    · simpa using sub_nonneg.mpr hp1
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    simp

/-- Product `FinDist` on `QubitConfig n = Fin n → Fin 2` of independent single-qubit distributions. -/
noncomputable def prodQubitDist {n : ℕ}
    (dists : Fin n → ObservationalFidelity.FinDist (Fin 2)) :
    ObservationalFidelity.FinDist (QubitConfig n) where
  w x := ∏ i : Fin n, (dists i).w (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (dists i).nonneg (x i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i (s : Fin 2) => (dists i).w s)]
    exact Finset.prod_eq_one fun i _ => (dists i).sum_eq_one

theorem diagState_prodQubitDist_mat {n : ℕ}
    (dists : Fin n → ObservationalFidelity.FinDist (Fin 2)) :
    (diagState (prodQubitDist dists)).mat =
      tensorProdMat (fun i : Fin n => (diagState (dists i)).mat) := by
  rw [diagState_mat]
  have hDiag : (fun i : Fin n => (diagState (dists i)).mat) =
      fun i : Fin n => Matrix.diagonal fun s : Fin 2 => ((dists i).w s : ℂ) := rfl
  rw [hDiag, tensorProdMat_diagonal]
  congr 1
  funext x
  change ((∏ i : Fin n, (dists i).w (x i) : ℝ) : ℂ) = ∏ i : Fin n, ((dists i).w (x i) : ℂ)
  rw [Complex.ofReal_prod]

theorem klDiv_prodQubitDist :
    ∀ (n : ℕ) (p q : Fin n → ObservationalFidelity.FinDist (Fin 2)),
      (∀ i s, 0 < (p i).w s → 0 < (q i).w s) →
      klDiv (prodQubitDist p) (prodQubitDist q) = ∑ i : Fin n, klDiv (p i) (q i)
  | 0, _, _, _ => by
    unfold klDiv prodQubitDist
    simp
  | n + 1, p, q, hac => by
    let e : Fin 2 × QubitConfig n ≃ QubitConfig (n + 1) :=
      { toFun := fun pair => Fin.cons pair.1 pair.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun x => by funext i; exact Fin.cases rfl (fun _ => rfl) i }
    have hProdSplit : ∀ (r : Fin (n + 1) → ObservationalFidelity.FinDist (Fin 2))
        (s : Fin 2) (x : QubitConfig n),
        (prodQubitDist r).w (Fin.cons s x) =
          (r 0).w s * (prodQubitDist (fun i => r i.succ)).w x := by
      intro r s x
      dsimp only [prodQubitDist]
      rw [Fin.prod_univ_succ]
      rfl
    unfold klDiv
    rw [← e.sum_comp, Fintype.sum_prod_type]
    dsimp only [e, Equiv.coe_fn_mk]
    have hTerm : ∀ (s : Fin 2) (x : QubitConfig n),
        (if (prodQubitDist p).w (Fin.cons s x) = 0 then (0 : ℝ)
          else (prodQubitDist p).w (Fin.cons s x) *
            Real.log ((prodQubitDist p).w (Fin.cons s x) / (prodQubitDist q).w (Fin.cons s x))) =
          (if (p 0).w s = 0 then 0 else (p 0).w s * Real.log ((p 0).w s / (q 0).w s)) *
            (prodQubitDist (fun i => p i.succ)).w x +
          (p 0).w s *
            (if (prodQubitDist (fun i => p i.succ)).w x = 0 then 0
              else (prodQubitDist (fun i => p i.succ)).w x *
                Real.log ((prodQubitDist (fun i => p i.succ)).w x /
                  (prodQubitDist (fun i => q i.succ)).w x)) := by
      intro s x
      rw [hProdSplit p s x, hProdSplit q s x]
      by_cases hp0 : (p 0).w s = 0
      · simp [hp0]
      · by_cases hpx : (prodQubitDist (fun i => p i.succ)).w x = 0
        · simp [hpx]
        · have hp0_pos : 0 < (p 0).w s := lt_of_le_of_ne ((p 0).nonneg s) (Ne.symm hp0)
          have hpx_pos : 0 < (prodQubitDist (fun i => p i.succ)).w x :=
            lt_of_le_of_ne ((prodQubitDist _).nonneg x) (Ne.symm hpx)
          have hq0_pos : 0 < (q 0).w s := hac 0 s hp0_pos
          have hqx_pos : 0 < (prodQubitDist (fun i => q i.succ)).w x := by
            dsimp only [prodQubitDist]
            refine Finset.prod_pos fun i _ => hac i.succ (x i) ?_
            have hne : (p i.succ).w (x i) ≠ 0 := by
              intro hz
              apply hpx
              exact Finset.prod_eq_zero (Finset.mem_univ i) hz
            exact lt_of_le_of_ne ((p i.succ).nonneg (x i)) (Ne.symm hne)
          have hMulNe : (p 0).w s * (prodQubitDist (fun i => p i.succ)).w x ≠ 0 :=
            mul_ne_zero hp0 hpx
          rw [if_neg hMulNe, if_neg hp0, if_neg hpx]
          have hDiv : ((p 0).w s * (prodQubitDist (fun i => p i.succ)).w x) /
              ((q 0).w s * (prodQubitDist (fun i => q i.succ)).w x) =
              ((p 0).w s / (q 0).w s) *
                ((prodQubitDist (fun i => p i.succ)).w x /
                  (prodQubitDist (fun i => q i.succ)).w x) := by ring
          rw [hDiv, Real.log_mul (div_pos hp0_pos hq0_pos).ne' (div_pos hpx_pos hqx_pos).ne']
          ring
    simp_rw [hTerm, Finset.sum_add_distrib]
    have hSum1 : (∑ s : Fin 2, ∑ x : QubitConfig n,
        (if (p 0).w s = 0 then (0 : ℝ) else (p 0).w s * Real.log ((p 0).w s / (q 0).w s)) *
          (prodQubitDist (fun i => p i.succ)).w x) =
        ∑ s : Fin 2, if (p 0).w s = 0 then (0 : ℝ)
          else (p 0).w s * Real.log ((p 0).w s / (q 0).w s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, (prodQubitDist (fun i => p i.succ)).sum_eq_one, mul_one]
    have hSum2 : (∑ s : Fin 2, ∑ x : QubitConfig n,
        (p 0).w s *
          (if (prodQubitDist (fun i => p i.succ)).w x = 0 then (0 : ℝ)
            else (prodQubitDist (fun i => p i.succ)).w x *
              Real.log ((prodQubitDist (fun i => p i.succ)).w x /
                (prodQubitDist (fun i => q i.succ)).w x))) =
        klDiv (prodQubitDist (fun i => p i.succ)) (prodQubitDist (fun i => q i.succ)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, (p 0).sum_eq_one, one_mul]
      rfl
    have ih := klDiv_prodQubitDist n (fun i => p i.succ) (fun i => q i.succ) fun i s hs =>
      hac i.succ s hs
    rw [hSum1, hSum2, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [klDiv]

/-- Single-qubit KL divergence `D((p, 1-p) ‖ (2/3, 1/3))`. -/
noncomputable def singleSiteHalfKL (p : ℝ) : ℝ :=
  p * Real.log (p / (2 / 3)) + (1 - p) * Real.log ((1 - p) / (1 / 3))

/-- Single-qubit KL capacity at `p = 5 / 6` (strictly inside `(2/3, 1)`). -/
noncomputable def singleSiteHalfCap : ℝ :=
  singleSiteHalfKL (5 / 6)

theorem singleSiteHalfKL_at_two_thirds : singleSiteHalfKL (2 / 3) = 0 := by
  unfold singleSiteHalfKL
  norm_num

theorem singleSiteHalfCap_pos : 0 < singleSiteHalfCap := by
  unfold singleSiteHalfCap singleSiteHalfKL
  have h6 : 6 * ((5 / 6 : ℝ) * Real.log ((5 / 6) / (2 / 3)) +
      (1 - 5 / 6) * Real.log ((1 - 5 / 6) / (1 / 3))) =
      Real.log (3125 / 2048) := by
    have hEq1 : (5 / 6 : ℝ) / (2 / 3) = 5 / 4 := by norm_num
    have hEq2 : (1 - 5 / 6 : ℝ) / (1 / 3) = 1 / 2 := by norm_num
    rw [hEq1, hEq2]
    calc 6 * ((5 / 6 : ℝ) * Real.log (5 / 4) + (1 - 5 / 6) * Real.log (1 / 2))
        = (5 : ℝ) * Real.log (5 / 4) + Real.log (1 / 2) := by ring
      _ = Real.log ((5 / 4 : ℝ) ^ (5 : ℕ)) + Real.log (1 / 2) := by
          rw [Real.log_pow]
          norm_num
      _ = Real.log ((5 / 4 : ℝ) ^ (5 : ℕ) * (1 / 2)) := by
          rw [← Real.log_mul (pow_pos (by norm_num) 5).ne' (by norm_num)]
      _ = Real.log (3125 / 2048) := by norm_num
  have hLogPos : 0 < Real.log (3125 / 2048) := Real.log_pos (by norm_num)
  linarith

theorem singleSiteHalfKL_continuousOn :
    ContinuousOn singleSiteHalfKL (Set.Icc (2 / 3) (5 / 6)) := by
  unfold singleSiteHalfKL
  have h1 : ContinuousOn (fun p : ℝ => p * Real.log (p / (2 / 3))) (Set.Icc (2 / 3) (5 / 6)) := by
    refine continuousOn_id.mul (Real.continuousOn_log.comp (continuousOn_id.div_const _) ?_)
    intro p hp
    have : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
    exact (div_pos this (by norm_num)).ne'
  have h2 : ContinuousOn (fun p : ℝ => (1 - p) * Real.log ((1 - p) / (1 / 3)))
      (Set.Icc (2 / 3) (5 / 6)) := by
    have hSub : ContinuousOn (fun p : ℝ => 1 - p) (Set.Icc (2 / 3) (5 / 6)) :=
      continuousOn_const.sub continuousOn_id
    refine hSub.mul (Real.continuousOn_log.comp (hSub.div_const _) ?_)
    intro p hp
    have : 0 < 1 - p := by linarith [hp.2]
    exact (div_pos this (by norm_num)).ne'
  exact h1.add h2

theorem singleSiteHalfKL_strictMonoOn :
    StrictMonoOn singleSiteHalfKL (Set.Icc (2 / 3) (5 / 6)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (2 / 3) (5 / 6)) singleSiteHalfKL_continuousOn ?_
  intro p hp
  rw [interior_Icc] at hp
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1.le
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hD1 : HasDerivAt (fun x : ℝ => x * Real.log (x / (2 / 3)))
      (Real.log (p / (2 / 3)) + 1) p := by
    have hMul : (fun x : ℝ => x * Real.log (x / (2 / 3))) =
        fun x => x * Real.log ((3 / 2 : ℝ) * x) := by
      funext x
      rw [show x / (2 / 3 : ℝ) = (3 / 2) * x by ring]
    rw [hMul]
    have hArg : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * x) (3 / 2) p := by
      simpa using (hasDerivAt_id p).const_mul (3 / 2 : ℝ)
    have hLog := hArg.log (mul_pos (by norm_num) hp0).ne'
    have hProd := (hasDerivAt_id p).mul hLog
    convert hProd using 1
    dsimp only [id_eq]
    rw [show (3 / 2 : ℝ) * p = p / (2 / 3) by ring]
    field_simp [hp0.ne']
  have hD2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 / 3)))
      (-Real.log ((1 - p) / (1 / 3)) - 1) p := by
    have hSub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
    have hArg : HasDerivAt (fun x : ℝ => (1 - x) / (1 / 3)) (-3) p := by
      have h := hSub.div_const (1 / 3 : ℝ)
      convert h using 1
      norm_num
    have hLog := hArg.log (div_pos hp1 (by norm_num)).ne'
    have hProd := hSub.mul hLog
    convert hProd using 1
    field_simp [hp1.ne']
    ring
  have hDeriv : HasDerivAt singleSiteHalfKL
      (Real.log (p / (2 / 3)) - Real.log ((1 - p) / (1 / 3))) p := by
    convert hD1.add hD2 using 1
    ring
  rw [hDeriv.deriv]
  have hLog1 : 0 < Real.log (p / (2 / 3)) := Real.log_pos (by linarith [hp.1])
  have hLog2 : Real.log ((1 - p) / (1 / 3)) < 0 :=
    Real.log_neg (div_pos hp1 (by norm_num)) (by linarith [hp.1])
  linarith

/-- Inverse map `y ∈ [0, singleSiteHalfCap] ↦ p ∈ [2/3, 5/6]` with `singleSiteHalfKL p = y`. -/
noncomputable def invSingleSiteHalfKL (y : ℝ) : ℝ :=
  if hy : y ∈ Set.Icc 0 singleSiteHalfCap then
    Classical.choose (intermediate_value_Icc (by norm_num : (2 / 3 : ℝ) ≤ 5 / 6)
      singleSiteHalfKL_continuousOn
      ⟨by rw [singleSiteHalfKL_at_two_thirds]; exact hy.1, hy.2⟩)
  else 2 / 3

theorem invSingleSiteHalfKL_spec {y : ℝ} (hy : y ∈ Set.Icc 0 singleSiteHalfCap) :
    invSingleSiteHalfKL y ∈ Set.Icc (2 / 3) (5 / 6) ∧
    singleSiteHalfKL (invSingleSiteHalfKL y) = y := by
  have hex := intermediate_value_Icc (by norm_num : (2 / 3 : ℝ) ≤ 5 / 6)
    singleSiteHalfKL_continuousOn
    ⟨by rw [singleSiteHalfKL_at_two_thirds]; exact hy.1, hy.2⟩
  unfold invSingleSiteHalfKL
  rw [dif_pos hy]
  exact Classical.choose_spec hex

theorem invSingleSiteHalfKL_mono {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc 0 singleSiteHalfCap) (hy₂ : y₂ ∈ Set.Icc 0 singleSiteHalfCap)
    (hle : y₁ ≤ y₂) :
    invSingleSiteHalfKL y₁ ≤ invSingleSiteHalfKL y₂ := by
  obtain ⟨hm₁, hk₁⟩ := invSingleSiteHalfKL_spec hy₁
  obtain ⟨hm₂, hk₂⟩ := invSingleSiteHalfKL_spec hy₂
  by_contra hlt
  have hgt : invSingleSiteHalfKL y₂ < invSingleSiteHalfKL y₁ := lt_of_not_ge hlt
  have hStrict := singleSiteHalfKL_strictMonoOn hm₂ hm₁ hgt
  rw [hk₁, hk₂] at hStrict
  linarith

/-- Horizontal layer-cake slice `d_n(x)` for `f(x) = exp(-x)` at capacity `singleSiteHalfCap`. -/
noncomputable def expSliceCap (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min singleSiteHalfCap (Real.exp (-x) - (n : ℝ) * singleSiteHalfCap))

theorem expSliceCap_mem (n : ℕ) (x : ℝ) :
    expSliceCap n x ∈ Set.Icc 0 singleSiteHalfCap := by
  unfold expSliceCap
  refine ⟨le_max_left _ _, max_le singleSiteHalfCap_pos.le (min_le_left _ _)⟩

theorem expSliceCap_antitone (n : ℕ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    expSliceCap n x₂ ≤ expSliceCap n x₁ := by
  unfold expSliceCap
  have hExp : Real.exp (-x₂) ≤ Real.exp (-x₁) := Real.exp_le_exp.mpr (neg_le_neg h)
  exact max_le_max_left 0 (min_le_min_left _ (sub_le_sub_right hExp _))

theorem expSliceCap_sum_eq_min :
    ∀ (n : ℕ) (x : ℝ),
      (∑ i : Fin n, expSliceCap i.1 x) =
        min ((n : ℝ) * singleSiteHalfCap) (Real.exp (-x))
  | 0, x => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
    exact (min_eq_left (Real.exp_pos _).le).symm
  | n + 1, x => by
    rw [Fin.sum_univ_castSucc]
    have ih := expSliceCap_sum_eq_min n x
    dsimp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hCap := singleSiteHalfCap_pos
    unfold expSliceCap
    push_cast
    by_cases h1 : Real.exp (-x) ≤ (n : ℝ) * singleSiteHalfCap
    · have hSub : min singleSiteHalfCap (Real.exp (-x) - (n : ℝ) * singleSiteHalfCap) ≤ 0 :=
        min_le_of_right_le (sub_nonpos.mpr h1)
      rw [min_eq_right h1, max_eq_left hSub, add_zero]
      exact (min_eq_right (by linarith)).symm
    · have hGt : (n : ℝ) * singleSiteHalfCap < Real.exp (-x) := lt_of_not_ge h1
      rw [min_eq_left hGt.le]
      by_cases h2 : Real.exp (-x) ≤ ((n : ℝ) + 1) * singleSiteHalfCap
      · have hDiffLe : Real.exp (-x) - (n : ℝ) * singleSiteHalfCap ≤ singleSiteHalfCap := by
          linarith
        have hDiffNn : 0 ≤ Real.exp (-x) - (n : ℝ) * singleSiteHalfCap := sub_nonneg.mpr hGt.le
        rw [min_eq_right hDiffLe, max_eq_right hDiffNn, min_eq_right h2]
        ring
      · have hGt2 : ((n : ℝ) + 1) * singleSiteHalfCap < Real.exp (-x) := lt_of_not_ge h2
        have hDiffGe : singleSiteHalfCap ≤ Real.exp (-x) - (n : ℝ) * singleSiteHalfCap := by
          linarith
        rw [min_eq_left hDiffGe, max_eq_right hCap.le, min_eq_left hGt2.le]
        ring

/-- Single-qubit bias parameter `p_j(x) ∈ [2/3, 5/6]` at site `j` and cut `x`. -/
noncomputable def expSiteProb (j : ℕ) (x : ℝ) : ℝ :=
  invSingleSiteHalfKL (expSliceCap j x)

theorem expSiteProb_mem (j : ℕ) (x : ℝ) :
    expSiteProb j x ∈ Set.Icc (2 / 3) (5 / 6) :=
  (invSingleSiteHalfKL_spec (expSliceCap_mem j x)).1

noncomputable def expSiteProb_dist_at (j : ℕ) (x : ℝ) :
    ObservationalFidelity.FinDist (Fin 2) :=
  qubitBinDist (expSiteProb j x)
    (le_trans (by norm_num) (expSiteProb_mem j x).1)
    (le_trans (expSiteProb_mem j x).2 (by norm_num))

theorem expSiteProb_antitone (j : ℕ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    expSiteProb j x₂ ≤ expSiteProb j x₁ :=
  invSingleSiteHalfKL_mono (expSliceCap_mem j x₂) (expSliceCap_mem j x₁)
    (expSliceCap_antitone j h)

theorem expSiteProb_kl (j : ℕ) (x : ℝ) :
    klDiv (expSiteProb_dist_at j x) powersHalfSingleDist = expSliceCap j x := by
  have hpMem := expSiteProb_mem j x
  have hpPos0 : 0 < expSiteProb j x := lt_of_lt_of_le (by norm_num) hpMem.1
  have hpPos1 : 0 < 1 - expSiteProb j x := by linarith [hpMem.2]
  unfold klDiv expSiteProb_dist_at qubitBinDist powersHalfSingleDist
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, powersWeight_zero, powersWeight_one]
  rw [if_neg hpPos0.ne', if_neg hpPos1.ne']
  have hEq0 : (1 : ℝ) / (1 + 1 / 2) = 2 / 3 := by norm_num
  have hEq2 : (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 := by norm_num
  rw [hEq0, hEq2]
  exact (invSingleSiteHalfKL_spec (expSliceCap_mem j x)).2

/-- `n`-qubit product state sequence for `expNullCutModularWitness`. -/
noncomputable def expSliceState (x : ℝ) (n : ℕ) : DensityState (QubitConfig n) :=
  diagState (prodQubitDist fun i : Fin n => expSiteProb_dist_at i.1 x)

theorem powersCylinderState_eq_diagState (n : ℕ) :
    powersCylinderState (1 / 2) lamHalf_pos n =
      diagState (prodQubitDist fun _ : Fin n => powersHalfSingleDist) := by
  apply DensityState.ext
  change powersCylinderMat (1 / 2) n = (diagState (prodQubitDist fun _ : Fin n => powersHalfSingleDist)).mat
  rw [powersCylinderMat_eq_diagonal, diagState_mat]
  exact congrArg Matrix.diagonal (funext fun _ => rfl)

/-- Tensor product of `n` single-qubit Kraus channels acting on `QubitConfig n`. -/
noncomputable def tensorQubitKraus {ι : Type*} [Fintype ι] {n : ℕ}
    (ch : Fin n → KrausChannel ι (Fin 2) (Fin 2)) :
    KrausChannel (Fin n → ι) (QubitConfig n) (QubitConfig n) where
  kraus f := tensorProdMat fun i => (ch i).kraus (f i)
  tp := by
    have hTerm : ∀ f : Fin n → ι,
        (tensorProdMat fun i => (ch i).kraus (f i))ᴴ *
          tensorProdMat (fun i => (ch i).kraus (f i)) =
          tensorProdMat fun i => ((ch i).kraus (f i))ᴴ * (ch i).kraus (f i) := by
      intro f
      rw [tensorProdMat_conjTranspose, tensorProdMat_mul]
    simp_rw [hTerm]
    ext y₁ y₂
    simp only [Matrix.sum_apply, tensorProdMat, Matrix.of_apply]
    rw [← Fintype.prod_sum (fun i (k : ι) => (((ch i).kraus k)ᴴ * (ch i).kraus k) (y₁ i) (y₂ i))]
    have hId : ∀ i : Fin n,
        (∑ k : ι, (((ch i).kraus k)ᴴ * (ch i).kraus k) (y₁ i) (y₂ i)) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (y₁ i) (y₂ i) := by
      intro i
      have htp := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (y₁ i) (y₂ i)) (ch i).tp
      simpa only [Matrix.sum_apply] using htp
    simp_rw [hId]
    have hOne := congrArg (fun M : Matrix (QubitConfig n) (QubitConfig n) ℂ => M y₁ y₂)
      (tensorProdMat_one n)
    simpa [tensorProdMat] using hOne

theorem tensorQubitKraus_apply_tensorProdMat {ι : Type*} [Fintype ι] {n : ℕ}
    (ch : Fin n → KrausChannel ι (Fin 2) (Fin 2))
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorQubitKraus ch).apply (tensorProdMat A) =
      tensorProdMat fun i => (ch i).apply (A i) := by
  have hStep : ∀ f : Fin n → ι,
      tensorProdMat (fun i => (ch i).kraus (f i)) * tensorProdMat A *
        (tensorProdMat fun i => (ch i).kraus (f i))ᴴ =
        tensorProdMat fun i => (ch i).kraus (f i) * A i * ((ch i).kraus (f i))ᴴ := by
    intro f
    rw [tensorProdMat_conjTranspose, tensorProdMat_mul, tensorProdMat_mul]
  unfold KrausChannel.apply
  dsimp only [tensorQubitKraus]
  simp_rw [hStep]
  ext y₁ y₂
  simp only [Matrix.sum_apply, tensorProdMat, Matrix.of_apply]
  rw [← Fintype.prod_sum
    (fun i (k : ι) => ((ch i).kraus k * A i * ((ch i).kraus k)ᴴ) (y₁ i) (y₂ i))]

theorem partialTrace_tensorQubitKraus {ι : Type*} [Fintype ι] {n m : ℕ} (hnm : n ≤ m)
    (ch : Fin m → KrausChannel ι (Fin 2) (Fin 2))
    (M : Matrix (QubitConfig m) (QubitConfig m) ℂ) :
    (partialTraceCylinderChannel hnm).apply ((tensorQubitKraus ch).apply M) =
      (tensorQubitKraus (fun i : Fin n => ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩)).apply
        ((partialTraceCylinderChannel hnm).apply M) := by
  ext x₁ x₂
  rw [partialTraceCylinderChannel_apply]
  simp only [KrausChannel.apply, tensorQubitKraus, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, tensorProdMat, Matrix.of_apply]
  let eF : (Fin n → ι) × (TailIdx n m → ι) ≃ (Fin m → ι) :=
    { toFun := fun pair j =>
        match (splitFinEquiv hnm).symm j with
        | Sum.inl i => pair.1 i
        | Sum.inr t => pair.2 t
      invFun := fun f =>
        (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩, fun t => f t.1)
      left_inv := fun ⟨f₁, f₂⟩ => by
        ext i
        · dsimp only
          have hSymm : (splitFinEquiv hnm).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ = Sum.inl i := by
            change (splitFinEquiv hnm).symm (splitFinEquiv hnm (Sum.inl i)) = Sum.inl i
            exact (splitFinEquiv hnm).left_inv (Sum.inl i)
          rw [hSymm]
        · dsimp only
          have hSymm : (splitFinEquiv hnm).symm i.1 = Sum.inr i := by
            change (splitFinEquiv hnm).symm (splitFinEquiv hnm (Sum.inr i)) = Sum.inr i
            exact (splitFinEquiv hnm).left_inv (Sum.inr i)
          rw [hSymm]
      right_inv := fun f => by
        funext j
        cases h : (splitFinEquiv hnm).symm j with
        | inl i =>
          dsimp only
          rw [h]
          have hj : j = splitFinEquiv hnm (Sum.inl i) :=
            (Equiv.symm_apply_eq (splitFinEquiv hnm)).mp h
          rw [hj]
          rfl
        | inr t =>
          dsimp only
          rw [h]
          have hj : j = splitFinEquiv hnm (Sum.inr t) :=
            (Equiv.symm_apply_eq (splitFinEquiv hnm)).mp h
          rw [hj]
          rfl }
  have hLHS : ∀ (t : TailIdx n m → Fin 2) (f : Fin m → ι) (y₂ y₁ : QubitConfig m),
      (∏ j : Fin m, (ch j).kraus (f j) (joinConfig (x₁, t) j) (y₁ j)) * M y₁ y₂ *
        star (∏ j : Fin m, (ch j).kraus (f j) (joinConfig (x₂, t) j) (y₂ j)) =
      ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus
          (f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩) (x₁ i) (restrictConfig hnm y₁ i)) *
        star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus
          (f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩) (x₂ i) (restrictConfig hnm y₂ i))) *
      (M y₁ y₂ *
        ∏ r : TailIdx n m,
          star ((ch r.1).kraus (f r.1) (t r) (tailConfig y₂ r)) *
            (ch r.1).kraus (f r.1) (t r) (tailConfig y₁ r)) := by
    intro t f y₂ y₁
    have hP1 : (∏ j : Fin m, (ch j).kraus (f j) (joinConfig (x₁, t) j) (y₁ j)) =
        (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus
          (f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩) (x₁ i) (restrictConfig hnm y₁ i)) *
        (∏ r : TailIdx n m, (ch r.1).kraus (f r.1) (t r) (tailConfig y₁ r)) := by
      rw [← (splitFinEquiv hnm).prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [splitFinEquiv, restrictConfig]
        rw [joinConfig, dif_pos i.2]
      · refine Finset.prod_congr rfl fun r _ => ?_
        dsimp [splitFinEquiv, tailConfig]
        rw [joinConfig, dif_neg (Nat.not_lt.mpr r.2)]
    have hP2 : (∏ j : Fin m, (ch j).kraus (f j) (joinConfig (x₂, t) j) (y₂ j)) =
        (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus
          (f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩) (x₂ i) (restrictConfig hnm y₂ i)) *
        (∏ r : TailIdx n m, (ch r.1).kraus (f r.1) (t r) (tailConfig y₂ r)) := by
      rw [← (splitFinEquiv hnm).prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [splitFinEquiv, restrictConfig]
        rw [joinConfig, dif_pos i.2]
      · refine Finset.prod_congr rfl fun r _ => ?_
        dsimp [splitFinEquiv, tailConfig]
        rw [joinConfig, dif_neg (Nat.not_lt.mpr r.2)]
    have hProdR : (∏ r : TailIdx n m,
        star ((ch r.1).kraus (f r.1) (t r) (tailConfig y₂ r)) *
          (ch r.1).kraus (f r.1) (t r) (tailConfig y₁ r)) =
      (∏ r : TailIdx n m, star ((ch r.1).kraus (f r.1) (t r) (tailConfig y₂ r))) *
        (∏ r : TailIdx n m, (ch r.1).kraus (f r.1) (t r) (tailConfig y₁ r)) :=
      Finset.prod_mul_distrib
    rw [hP1, hP2, star_mul, star_prod, star_prod, hProdR]
    ring
  simp_rw [Finset.sum_mul, hLHS]
  rw [Finset.sum_comm]
  have hStep1 : (∑ f : Fin m → ι, ∑ t : TailIdx n m → Fin 2, ∑ y₂ : QubitConfig m,
      ∑ y₁ : QubitConfig m,
        ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus
            (f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩) (x₁ i) (restrictConfig hnm y₁ i)) *
          star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus
            (f ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩) (x₂ i) (restrictConfig hnm y₂ i))) *
        (M y₁ y₂ *
          ∏ r : TailIdx n m,
            star ((ch r.1).kraus (f r.1) (t r) (tailConfig y₂ r)) *
              (ch r.1).kraus (f r.1) (t r) (tailConfig y₁ r))) =
      ∑ f₁ : Fin n → ι, ∑ f₂ : TailIdx n m → ι, ∑ t : TailIdx n m → Fin 2,
        ∑ z₂ : QubitConfig n, ∑ u₂ : TailIdx n m → Fin 2,
          ∑ z₁ : QubitConfig n, ∑ u₁ : TailIdx n m → Fin 2,
            ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
              star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i))) *
            (M (joinConfig (z₁, u₁)) (joinConfig (z₂, u₂)) *
              ∏ r : TailIdx n m,
                star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
                  (ch r.1).kraus (f₂ r) (t r) (u₁ r)) := by
    rw [← eF.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun f₂ _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [← (splitConfigEquiv hnm).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun u₂ _ => ?_
    rw [← (splitConfigEquiv hnm).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun u₁ _ => ?_
    have hf1 : ∀ i : Fin n, eF (f₁, f₂) ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ = f₁ i := fun i => by
      dsimp [eF]
      have hSymm : (splitFinEquiv hnm).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ = Sum.inl i := by
        change (splitFinEquiv hnm).symm (splitFinEquiv hnm (Sum.inl i)) = Sum.inl i
        exact (splitFinEquiv hnm).left_inv (Sum.inl i)
      rw [hSymm]
    have hf2 : ∀ r : TailIdx n m, eF (f₁, f₂) r.1 = f₂ r := fun r => by
      dsimp [eF]
      have hSymm : (splitFinEquiv hnm).symm r.1 = Sum.inr r := by
        change (splitFinEquiv hnm).symm (splitFinEquiv hnm (Sum.inr r)) = Sum.inr r
        exact (splitFinEquiv hnm).left_inv (Sum.inr r)
      rw [hSymm]
    have hJoinEq : ∀ p : QubitConfig n × (TailIdx n m → Fin 2),
        (splitConfigEquiv hnm).symm p = joinConfig p := fun _ => rfl
    simp_rw [hJoinEq, hf1, hf2, joinConfig_restrict _ _ hnm, joinConfig_tail _ _ hnm]
  rw [hStep1]
  have hTailCollapse : ∀ (u₁ u₂ : TailIdx n m → Fin 2),
      (∑ f₂ : TailIdx n m → ι, ∑ t : TailIdx n m → Fin 2,
        ∏ r : TailIdx n m,
          star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
            (ch r.1).kraus (f₂ r) (t r) (u₁ r)) =
        if u₁ = u₂ then 1 else 0 := by
    intro u₁ u₂
    have hFactor :
        (∑ f₂ : TailIdx n m → ι, ∑ t : TailIdx n m → Fin 2,
          ∏ r : TailIdx n m,
            star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
              (ch r.1).kraus (f₂ r) (t r) (u₁ r)) =
          ∏ r : TailIdx n m,
            (∑ k : ι, ∑ s : Fin 2,
              star ((ch r.1).kraus k s (u₂ r)) * (ch r.1).kraus k s (u₁ r)) := by
      rw [Finset.sum_congr rfl fun f₂ _ =>
        (Fintype.prod_sum (fun (r : TailIdx n m) (s : Fin 2) =>
          star ((ch r.1).kraus (f₂ r) s (u₂ r)) * (ch r.1).kraus (f₂ r) s (u₁ r))).symm]
      rw [← Fintype.prod_sum (fun (r : TailIdx n m) (k : ι) =>
        ∑ s : Fin 2, star ((ch r.1).kraus k s (u₂ r)) * (ch r.1).kraus k s (u₁ r))]
    rw [hFactor]
    have hSite : ∀ r : TailIdx n m,
        (∑ k : ι, ∑ s : Fin 2,
          star ((ch r.1).kraus k s (u₂ r)) * (ch r.1).kraus k s (u₁ r)) =
          if u₁ r = u₂ r then 1 else 0 := by
      intro r
      have htp := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A (u₂ r) (u₁ r)) (ch r.1).tp
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] at htp
      rw [eq_comm] at htp
      convert htp.symm using 2
      exact eq_comm
    simp_rw [hSite]
    by_cases hu : u₁ = u₂
    · subst hu
      simp
    · rw [if_neg hu]
      have hex : ∃ r : TailIdx n m, u₁ r ≠ u₂ r := by
        by_contra hall
        apply hu
        funext r
        by_contra hne
        exact hall ⟨r, hne⟩
      obtain ⟨r₀, hr₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hr₀)
  refine Finset.sum_congr rfl fun f₁ _ => ?_
  calc
      (∑ f₂ : TailIdx n m → ι, ∑ t : TailIdx n m → Fin 2,
        ∑ z₂ : QubitConfig n, ∑ u₂ : TailIdx n m → Fin 2,
          ∑ z₁ : QubitConfig n, ∑ u₁ : TailIdx n m → Fin 2,
            ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
              star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i))) *
            (M (joinConfig (z₁, u₁)) (joinConfig (z₂, u₂)) *
              ∏ r : TailIdx n m,
                star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
                  (ch r.1).kraus (f₂ r) (t r) (u₁ r)))
        = ∑ z₂ : QubitConfig n, ∑ u₂ : TailIdx n m → Fin 2,
            ∑ z₁ : QubitConfig n, ∑ u₁ : TailIdx n m → Fin 2,
              ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
                star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i))) *
              (M (joinConfig (z₁, u₁)) (joinConfig (z₂, u₂)) *
                (∑ f₂ : TailIdx n m → ι, ∑ t : TailIdx n m → Fin 2,
                  ∏ r : TailIdx n m,
                    star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
                      (ch r.1).kraus (f₂ r) (t r) (u₁ r))) := by
          let g : (TailIdx n m → ι) → (TailIdx n m → Fin 2) → QubitConfig n → (TailIdx n m → Fin 2) →
              QubitConfig n → (TailIdx n m → Fin 2) → ℂ :=
            fun f₂ t z₂ u₂ z₁ u₁ =>
              ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
                star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i))) *
              (M (joinConfig (z₁, u₁)) (joinConfig (z₂, u₂)) *
                ∏ r : TailIdx n m,
                  star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
                    (ch r.1).kraus (f₂ r) (t r) (u₁ r))
          have hSwapT : ∀ f₂, (∑ t, ∑ z₂, ∑ u₂, ∑ z₁, ∑ u₁, g f₂ t z₂ u₂ z₁ u₁) =
              ∑ z₂, ∑ u₂, ∑ z₁, ∑ u₁, ∑ t, g f₂ t z₂ u₂ z₁ u₁ := by
            intro f₂
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            exact Finset.sum_comm
          change (∑ f₂, ∑ t, ∑ z₂, ∑ u₂, ∑ z₁, ∑ u₁, g f₂ t z₂ u₂ z₁ u₁) = _
          simp_rw [hSwapT]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          dsimp only [g]
          have hIn : ∀ f₂ : TailIdx n m → ι,
              (∑ t : TailIdx n m → Fin 2,
                ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
                  star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i))) *
                (M (joinConfig (z₁, u₁)) (joinConfig (z₂, u₂)) *
                  ∏ r : TailIdx n m,
                    star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
                      (ch r.1).kraus (f₂ r) (t r) (u₁ r))) =
                ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
                  star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i))) *
                (M (joinConfig (z₁, u₁)) (joinConfig (z₂, u₂)) *
                  ∑ t : TailIdx n m → Fin 2,
                    ∏ r : TailIdx n m,
                      star ((ch r.1).kraus (f₂ r) (t r) (u₂ r)) *
                        (ch r.1).kraus (f₂ r) (t r) (u₁ r)) := fun f₂ => by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl fun f₂ _ => hIn f₂, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ z₂ : QubitConfig n, ∑ u₂ : TailIdx n m → Fin 2,
            ∑ z₁ : QubitConfig n, ∑ u₁ : TailIdx n m → Fin 2,
              ((∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
                star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i))) *
              (M (joinConfig (z₁, u₁)) (joinConfig (z₂, u₂)) *
                (if u₁ = u₂ then (1 : ℂ) else 0)) := by
          simp_rw [hTailCollapse]
      _ = ∑ z₂ : QubitConfig n, ∑ z₁ : QubitConfig n,
            (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₁ i) (z₁ i)) *
              ((∑ u₂ : TailIdx n m → Fin 2, M (joinConfig (z₁, u₂)) (joinConfig (z₂, u₂)))) *
                star (∏ i : Fin n, (ch ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩).kraus (f₁ i) (x₂ i) (z₂ i)) := by
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [← Finset.mul_sum]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ => ?_
          have hUnfold : (partialTraceCylinderChannel hnm).apply M z₁ z₂ =
              ∑ k : TailIdx n m → Fin 2, ∑ u₁ : QubitConfig m, ∑ u₂ : QubitConfig m,
                (partialTraceCylinderChannel hnm).kraus k z₁ u₂ * M u₂ u₁ *
                  star ((partialTraceCylinderChannel hnm).kraus k z₂ u₁) := by
            simp only [KrausChannel.apply, Matrix.sum_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Finset.sum_mul]
          rw [← hUnfold, partialTraceCylinderChannel_apply]

/-- Consistent product `CylinderStateSeq` for `expNullCutModularWitness`. -/
noncomputable def expSliceSeq (x : ℝ) : CylinderStateSeq where
  state := expSliceState x
  consistent {n m} hnm := by
    apply DensityState.ext
    ext x₁ x₂
    change (partialTraceCylinderChannel hnm).apply (expSliceState x m).mat x₁ x₂ =
      (expSliceState x n).mat x₁ x₂
    rw [partialTraceCylinderChannel_apply]
    simp only [expSliceState, diagState_mat]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [Matrix.diagonal_apply_eq]
      have hTerm : ∀ t : TailIdx n m → Fin 2,
          ((prodQubitDist fun i : Fin m => expSiteProb_dist_at i.1 x).w (joinConfig (x₁, t)) : ℂ) =
            (∏ r : TailIdx n m, ((expSiteProb_dist_at r.1.1 x).w (t r) : ℂ)) *
              ((prodQubitDist fun i : Fin n => expSiteProb_dist_at i.1 x).w x₁ : ℂ) := by
        intro t
        dsimp only [prodQubitDist]
        rw [← (splitFinEquiv hnm).prod_comp, Fintype.prod_sum_type, Complex.ofReal_mul,
          Complex.ofReal_prod, Complex.ofReal_prod]
        have hPre : (∏ i : Fin n, ((expSiteProb_dist_at ((splitFinEquiv hnm (Sum.inl i)).1) x).w
            (joinConfig (x₁, t) (splitFinEquiv hnm (Sum.inl i))) : ℂ)) =
            ((∏ i : Fin n, (expSiteProb_dist_at i.1 x).w (x₁ i) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp [splitFinEquiv]
          have hJoin : joinConfig (x₁, t) ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ = x₁ i := by
            rw [joinConfig, dif_pos i.2]
          rw [hJoin]
        have hPost : (∏ r : TailIdx n m, ((expSiteProb_dist_at ((splitFinEquiv hnm (Sum.inr r)).1) x).w
            (joinConfig (x₁, t) (splitFinEquiv hnm (Sum.inr r))) : ℂ)) =
            ∏ r : TailIdx n m, ((expSiteProb_dist_at r.1.1 x).w (t r) : ℂ) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          dsimp [splitFinEquiv]
          have hJoin : joinConfig (x₁, t) r.1 = t r := by
            rw [joinConfig, dif_neg (Nat.not_lt.mpr r.2)]
          rw [hJoin]
        rw [hPre, hPost]
        ring
      simp_rw [hTerm, ← Finset.sum_mul]
      have hOne : (∑ t : TailIdx n m → Fin 2,
          ∏ r : TailIdx n m, ((expSiteProb_dist_at r.1.1 x).w (t r) : ℂ)) = 1 := by
        rw [← Fintype.prod_sum (fun (r : TailIdx n m) (s : Fin 2) =>
          ((expSiteProb_dist_at r.1.1 x).w s : ℂ))]
        refine Finset.prod_eq_one fun r _ => ?_
        rw [← Complex.ofReal_sum, (expSiteProb_dist_at r.1.1 x).sum_eq_one, Complex.ofReal_one]
      rw [hOne, one_mul]
    · rw [Matrix.diagonal_apply_ne _ hx]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : joinConfig (x₁, t) ≠ joinConfig (x₂, t) := by
        intro hEq
        apply hx
        have h1 := congrArg (restrictConfig hnm) hEq
        rwa [joinConfig_restrict _ _ hnm, joinConfig_restrict _ _ hnm] at h1
      simp [Matrix.diagonal_apply_ne _ hne]

/-- Single-qubit depolarizing Kraus channel `T_α(ρ) = (1 - α) ρ + α Tr(ρ) ω_{1/2}`. -/
noncomputable def qubitDepolarizeToPowers (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    KrausChannel (Option (Fin 2 × Fin 2)) (Fin 2) (Fin 2) where
  kraus
    | none => Matrix.of fun a b => if a = b then (Real.sqrt (1 - α) : ℂ) else 0
    | some (i, j) => Matrix.of fun a b =>
        if a = i ∧ b = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0
  tp := by
    ext b₁ b₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_option, Fintype.sum_prod_type]
    have hNone : (∑ a : Fin 2,
        star (if a = b₁ then (Real.sqrt (1 - α) : ℂ) else 0) *
          (if a = b₂ then (Real.sqrt (1 - α) : ℂ) else 0)) =
        if b₁ = b₂ then (1 - α : ℂ) else 0 := by
      by_cases hb : b₁ = b₂
      · subst hb
        rw [if_pos rfl, Finset.sum_eq_single b₁]
        · rw [if_pos rfl, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (sub_nonneg.mpr h1), Complex.ofReal_sub, Complex.ofReal_one]
        · intro a _ ha; simp [ha]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hb]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases h1a : a = b₁
        · simp [h1a, hb]
        · simp [h1a]
    have hSome : (∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin 2,
        star (if a = i ∧ b₁ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0) *
          (if a = i ∧ b₂ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0)) =
        if b₁ = b₂ then (α : ℂ) else 0 := by
      by_cases hb : b₁ = b₂
      · subst hb
        rw [if_pos rfl]
        have hTerm : ∀ i j : Fin 2,
            (∑ a : Fin 2,
              star (if a = i ∧ b₁ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0) *
                (if a = i ∧ b₁ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0)) =
              if b₁ = j then (α * powersWeight (1 / 2) i : ℂ) else 0 := by
          intro i j
          by_cases hj : b₁ = j
          · subst hj
            rw [if_pos rfl, Finset.sum_eq_single i]
            · simp only [true_and, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul, Real.mul_self_sqrt
                  (mul_nonneg h0 (powersWeight_pos lamHalf_pos i).le)]
            · intro a _ ha; simp [ha]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hj]
            refine Finset.sum_eq_zero fun a _ => ?_
            simp [hj]
        simp_rw [hTerm]
        have hSumJ : ∀ i : Fin 2, (∑ j : Fin 2, if b₁ = j then (α * powersWeight (1 / 2) i : ℂ) else 0) =
            (α * powersWeight (1 / 2) i : ℂ) := fun i => by
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hSumJ, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
          powersWeight_sum lamHalf_pos, mul_one]
      · rw [if_neg hb]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun a _ => ?_
        by_cases hj : b₁ = j
        · have hj2 : b₂ ≠ j := fun h2 => hb (hj.trans h2.symm)
          simp [hj, hj2]
        · simp [hj]
    rw [hNone, hSome]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte]
      norm_cast
      ring
    · simp [hb]

theorem qubitDepolarizeToPowers_apply_diag (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (p : ℝ) :
    (qubitDepolarizeToPowers α h0 h1).apply
        (Matrix.diagonal fun s : Fin 2 => (if s = 0 then p else 1 - p : ℂ)) =
      Matrix.diagonal fun s : Fin 2 =>
        (if s = 0 then (1 - α) * p + α * powersWeight (1 / 2) 0
         else (1 - α) * (1 - p) + α * powersWeight (1 / 2) 1 : ℂ) := by
  ext a₁ a₂
  simp only [KrausChannel.apply, qubitDepolarizeToPowers, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_option, Fintype.sum_prod_type]
  have hNone : (∑ b₂ : Fin 2, (∑ b₁ : Fin 2,
      (if a₁ = b₁ then (Real.sqrt (1 - α) : ℂ) else 0) *
        (Matrix.diagonal fun s : Fin 2 => if s = 0 then (p : ℂ) else 1 - p) b₁ b₂) *
      star (if a₂ = b₂ then (Real.sqrt (1 - α) : ℂ) else 0)) =
      if a₁ = a₂ then ((1 - α : ℝ) : ℂ) * (if a₁ = 0 then p else 1 - p) else 0 := by
    by_cases ha : a₁ = a₂
    · subst ha
      rw [if_pos rfl, Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₁]
        · simp only [↓reduceIte, Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
          have hSq : (Real.sqrt (1 - α) : ℂ) * (if a₁ = 0 then (p : ℂ) else 1 - p) *
              (Real.sqrt (1 - α) : ℂ) =
              ((Real.sqrt (1 - α) * Real.sqrt (1 - α) : ℝ) : ℂ) *
                (if a₁ = 0 then (p : ℂ) else 1 - p) := by
            push_cast
            ring
          rw [hSq, Real.mul_self_sqrt (sub_nonneg.mpr h1)]
          split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_one]
        · intro b₁ _ hb₁; simp [hb₁.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b₂ _ hb₂; simp [hb₂.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      by_cases hb2 : a₂ = b₂
      · subst hb2
        rw [Finset.sum_eq_single a₁]
        · simp [Matrix.diagonal_apply_ne _ ha]
        · intro b₁ _ hb1; simp [hb1.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hb2]
  have hSome : (∑ i : Fin 2, ∑ j : Fin 2, ∑ b₂ : Fin 2,
      (∑ b₁ : Fin 2,
        (if a₁ = i ∧ b₁ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0) *
          (Matrix.diagonal fun s : Fin 2 => if s = 0 then (p : ℂ) else 1 - p) b₁ b₂) *
        star (if a₂ = i ∧ b₂ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0)) =
      if a₁ = a₂ then (α * powersWeight (1 / 2) a₁ : ℂ) else 0 := by
    by_cases ha : a₁ = a₂
    · subst ha
      rw [if_pos rfl, Finset.sum_eq_single a₁]
      · have hInner : ∀ j : Fin 2, (∑ b₂ : Fin 2,
            (∑ b₁ : Fin 2,
              (if a₁ = a₁ ∧ b₁ = j then (Real.sqrt (α * powersWeight (1 / 2) a₁) : ℂ) else 0) *
                (Matrix.diagonal fun s : Fin 2 => if s = 0 then (p : ℂ) else 1 - p) b₁ b₂) *
              star (if a₁ = a₁ ∧ b₂ = j then
                (Real.sqrt (α * powersWeight (1 / 2) a₁) : ℂ) else 0)) =
            (α * powersWeight (1 / 2) a₁ : ℂ) * (if j = 0 then (p : ℂ) else 1 - p) := by
          intro j
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single j]
            · simp only [true_and, ↓reduceIte, Matrix.diagonal_apply_eq, Complex.star_def,
                Complex.conj_ofReal]
              have hSq : (Real.sqrt (α * powersWeight (1 / 2) a₁) : ℂ) *
                  (if j = 0 then (p : ℂ) else 1 - p) *
                  (Real.sqrt (α * powersWeight (1 / 2) a₁) : ℂ) =
                  ((Real.sqrt (α * powersWeight (1 / 2) a₁) *
                    Real.sqrt (α * powersWeight (1 / 2) a₁) : ℝ) : ℂ) *
                    (if j = 0 then (p : ℂ) else 1 - p) := by
                push_cast
                ring
              rw [hSq, Real.mul_self_sqrt (mul_nonneg h0 (powersWeight_pos lamHalf_pos a₁).le)]
              push_cast
              rfl
            · intro b₁ _ hb1; simp [hb1]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro b₂ _ hb2; simp [hb2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Finset.sum_congr rfl fun j _ => hInner j, ← Finset.mul_sum, Fin.sum_univ_two]
        rw [if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        ring
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b₂ _ => ?_
        have hZero : (∑ b₁ : Fin 2,
            (if a₁ = i ∧ b₁ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0) *
              (Matrix.diagonal fun s : Fin 2 => if s = 0 then (p : ℂ) else 1 - p) b₁ b₂) = 0 :=
          Finset.sum_eq_zero fun b₁ _ => by simp [hi.symm]
        rw [hZero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg ha]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun b₂ _ => ?_
      by_cases hi : a₁ = i
      · have hi2 : a₂ ≠ i := fun h2 => ha (hi.trans h2.symm)
        simp [hi, hi2]
      · have hZero : (∑ b₁ : Fin 2,
            (if a₁ = i ∧ b₁ = j then (Real.sqrt (α * powersWeight (1 / 2) i) : ℂ) else 0) *
              (Matrix.diagonal fun s : Fin 2 => if s = 0 then (p : ℂ) else 1 - p) b₁ b₂) = 0 :=
          Finset.sum_eq_zero fun b₁ _ => by simp [hi]
        rw [hZero, zero_mul]
  rw [hNone, hSome]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    fin_cases a₁ <;> simp
  · rw [if_neg ha, if_neg ha, add_zero, Matrix.diagonal_apply_ne _ ha]

/-- Sitewise depolarizing fraction sending `expSiteProb j x₁` to `expSiteProb j x₂` (`x₁ ≤ x₂`). -/
noncomputable def expDepolFraction {x₁ x₂ : ℝ} (_ : x₁ ≤ x₂) (j : ℕ) : ℝ :=
  if expSiteProb j x₁ = 2 / 3 then 0
  else (expSiteProb j x₁ - expSiteProb j x₂) / (expSiteProb j x₁ - 2 / 3)

theorem expDepolFraction_bounds {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (j : ℕ) :
    0 ≤ expDepolFraction h j ∧ expDepolFraction h j ≤ 1 := by
  unfold expDepolFraction
  split_ifs with hp
  · exact ⟨le_rfl, zero_le_one⟩
  · have hm1 := expSiteProb_mem j x₁
    have hm2 := expSiteProb_mem j x₂
    have hle := expSiteProb_antitone j h
    have hden : 0 < expSiteProb j x₁ - 2 / 3 :=
      lt_of_le_of_ne (sub_nonneg.mpr hm1.1) (Ne.symm (sub_ne_zero.mpr hp))
    refine ⟨div_nonneg (sub_nonneg.mpr hle) hden.le, ?_⟩
    rw [div_le_one hden]
    linarith [hm2.1]

/-- Single-qubit channel at site `j` mapping `expSliceSeq x₁` to `expSliceSeq x₂` and preserving `ω_{1/2}`. -/
noncomputable def expSiteDepolChannel {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (j : ℕ) :
    KrausChannel (Option (Fin 2 × Fin 2)) (Fin 2) (Fin 2) :=
  qubitDepolarizeToPowers (expDepolFraction h j)
    (expDepolFraction_bounds h j).1 (expDepolFraction_bounds h j).2

theorem expSiteDepolChannel_apply_expSite {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (j : ℕ) :
    (expSiteDepolChannel h j).apply (diagState (expSiteProb_dist_at j x₁)).mat =
      (diagState (expSiteProb_dist_at j x₂)).mat := by
  unfold expSiteDepolChannel
  have hMat : ∀ x, (diagState (expSiteProb_dist_at j x)).mat =
      Matrix.diagonal fun s : Fin 2 =>
        (if s = 0 then expSiteProb j x else 1 - expSiteProb j x : ℂ) := fun x => by
    rw [diagState_mat]
    congr 1
    funext u
    dsimp [expSiteProb_dist_at, qubitBinDist]
    split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_one]
  rw [hMat x₁, hMat x₂, qubitDepolarizeToPowers_apply_diag]
  congr 1
  funext s
  have hw0 : powersWeight (1 / 2) 0 = 2 / 3 := by rw [powersWeight_zero]; norm_num
  have hw1 : powersWeight (1 / 2) 1 = 1 / 3 := by rw [powersWeight_one]; norm_num
  by_cases hp : expSiteProb j x₁ = 2 / 3
  · have hα : expDepolFraction h j = 0 := by unfold expDepolFraction; rw [if_pos hp]
    have h2 : expSiteProb j x₂ = 2 / 3 :=
      le_antisymm (hp ▸ expSiteProb_antitone j h) (expSiteProb_mem j x₂).1
    rw [hα, hp, h2]
    fin_cases s <;> norm_num
  · have hα : expDepolFraction h j =
        (expSiteProb j x₁ - expSiteProb j x₂) / (expSiteProb j x₁ - 2 / 3) := by
      unfold expDepolFraction
      rw [if_neg hp]
    have hden : expSiteProb j x₁ - 2 / 3 ≠ 0 := sub_ne_zero.mpr hp
    have hScale : (1 - expDepolFraction h j) * expSiteProb j x₁ +
        expDepolFraction h j * (2 / 3) = expSiteProb j x₂ := by
      rw [hα]
      calc (1 - (expSiteProb j x₁ - expSiteProb j x₂) / (expSiteProb j x₁ - 2 / 3)) *
              expSiteProb j x₁ +
            ((expSiteProb j x₁ - expSiteProb j x₂) / (expSiteProb j x₁ - 2 / 3)) * (2 / 3)
          = expSiteProb j x₁ -
              ((expSiteProb j x₁ - expSiteProb j x₂) / (expSiteProb j x₁ - 2 / 3)) *
                (expSiteProb j x₁ - 2 / 3) := by ring
        _ = expSiteProb j x₁ - (expSiteProb j x₁ - expSiteProb j x₂) := by
              rw [div_mul_cancel₀ _ hden]
        _ = expSiteProb j x₂ := by ring
    fin_cases s
    · split_ifs with hs
      · norm_cast
        rw [hw0]
        exact hScale
      · exact absurd rfl hs
    · split_ifs with hs
      · exact absurd hs (by decide)
      · norm_cast
        rw [hw1]
        linarith

theorem expSiteDepolChannel_apply_powers {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (j : ℕ) :
    (expSiteDepolChannel h j).apply (diagState powersHalfSingleDist).mat =
      (diagState powersHalfSingleDist).mat := by
  unfold expSiteDepolChannel
  have hMat : (diagState powersHalfSingleDist).mat =
      Matrix.diagonal fun s : Fin 2 =>
        (if s = 0 then (2 / 3 : ℝ) else 1 - (2 / 3 : ℝ) : ℂ) := by
    rw [diagState_mat]
    congr 1
    funext s
    fin_cases s <;> simp [powersHalfSingleDist, powersWeight_zero, powersWeight_one] <;> norm_num
  rw [hMat, qubitDepolarizeToPowers_apply_diag]
  congr 1
  funext s
  have hw0 : powersWeight (1 / 2) 0 = 2 / 3 := by rw [powersWeight_zero]; norm_num
  have hw1 : powersWeight (1 / 2) 1 = 1 / 3 := by rw [powersWeight_one]; norm_num
  fin_cases s
  · split_ifs with hs
    · norm_cast
      rw [hw0]
      ring
    · exact absurd rfl hs
  · split_ifs with hs
    · exact absurd hs (by decide)
    · norm_cast
      rw [hw1]
      ring

/-- Sitewise depolarizing `CylinderChannel` from `expSliceSeq x₁` to `expSliceSeq x₂` (`x₁ ≤ x₂`). -/
noncomputable def expResChannel {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) : CylinderChannel where
  ι n := (Fin n → Option (Fin 2 × Fin 2))
  fintypeI _ := inferInstance
  src n := n
  chan n := tensorQubitKraus fun i : Fin n => expSiteDepolChannel h i.1
  applySeq φ :=
    { state := fun n =>
        (tensorQubitKraus fun i : Fin n => expSiteDepolChannel h i.1).applyDensity (φ.state n)
      consistent := fun {n m} hnm => by
        apply DensityState.ext
        change (partialTraceCylinderChannel hnm).apply
            ((tensorQubitKraus fun i : Fin m => expSiteDepolChannel h i.1).apply (φ.state m).mat) =
          (tensorQubitKraus fun i : Fin n => expSiteDepolChannel h i.1).apply (φ.state n).mat
        rw [partialTrace_tensorQubitKraus hnm]
        congr 1
        exact congrArg DensityState.mat (φ.consistent hnm) }
  apply_level _ _ := rfl

theorem cylinderStateSeq_ext {φ ψ : CylinderStateSeq}
    (h : ∀ n : ℕ, φ.state n = ψ.state n) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  funext n
  exact h n

theorem expResChannel_apply_state {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    (expResChannel h).applySeq (expSliceSeq x₁) = expSliceSeq x₂ := by
  apply cylinderStateSeq_ext
  intro n
  apply DensityState.ext
  dsimp only [expResChannel, KrausChannel.applyDensity, expSliceSeq]
  unfold expSliceState
  rw [diagState_prodQubitDist_mat, diagState_prodQubitDist_mat, tensorQubitKraus_apply_tensorProdMat]
  congr 1
  funext i
  exact expSiteDepolChannel_apply_expSite h i.1

theorem expResChannel_apply_ref {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    (expResChannel h).applySeq (powersCylinderSeq (1 / 2) lamHalf_pos) =
      powersCylinderSeq (1 / 2) lamHalf_pos := by
  apply cylinderStateSeq_ext
  intro n
  apply DensityState.ext
  dsimp only [expResChannel, KrausChannel.applyDensity, powersCylinderSeq]
  rw [powersCylinderState_eq_diagState, diagState_prodQubitDist_mat,
    tensorQubitKraus_apply_tensorProdMat]
  congr 1
  funext i
  exact expSiteDepolChannel_apply_powers h i.1

theorem expSliceSeq_bddAbove (x : ℝ) :
    BddAbove (Set.range fun n =>
      umegakiRelEnt ((expSliceSeq x).state n)
        ((powersCylinderSeq (1 / 2) lamHalf_pos).state n)) := by
  refine ⟨Real.exp (-x), ?_⟩
  rintro _ ⟨n, rfl⟩
  change umegakiRelEnt (expSliceState x n) (powersCylinderState (1 / 2) lamHalf_pos n) ≤ Real.exp (-x)
  rw [expSliceState, powersCylinderState_eq_diagState, umegakiRelEnt_diagState_eq_klDiv]
  · rw [klDiv_prodQubitDist]
    · simp_rw [expSiteProb_kl]
      rw [expSliceCap_sum_eq_min n x]
      exact min_le_right _ _
    · intro _ s _
      exact powersWeight_pos lamHalf_pos s
  · intro y _
    dsimp only [prodQubitDist, powersHalfSingleDist]
    exact Finset.prod_pos fun i _ => powersWeight_pos lamHalf_pos (y i)

theorem expSliceSeq_relEnt_eq (x : ℝ) :
    arakiRelEnt (expSliceSeq x) (powersCylinderSeq (1 / 2) lamHalf_pos) = Real.exp (-x) := by
  have hLevel : ∀ n : ℕ,
      umegakiRelEnt ((expSliceSeq x).state n)
          ((powersCylinderSeq (1 / 2) lamHalf_pos).state n) =
        min ((n : ℝ) * singleSiteHalfCap) (Real.exp (-x)) := by
    intro n
    change umegakiRelEnt (expSliceState x n) (powersCylinderState (1 / 2) lamHalf_pos n) = _
    rw [expSliceState, powersCylinderState_eq_diagState, umegakiRelEnt_diagState_eq_klDiv]
    · rw [klDiv_prodQubitDist]
      · simp_rw [expSiteProb_kl]
        exact expSliceCap_sum_eq_min n x
      · intro i s _
        exact powersWeight_pos lamHalf_pos s
    · intro y _
      dsimp only [prodQubitDist, powersHalfSingleDist]
      exact Finset.prod_pos fun i _ => powersWeight_pos lamHalf_pos (y i)
  have hBdd := expSliceSeq_bddAbove x
  apply le_antisymm
  · refine ciSup_le fun n => ?_
    rw [hLevel n]
    exact min_le_right _ _
  · obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (-x) / singleSiteHalfCap)
    have hNCap : Real.exp (-x) ≤ (N : ℝ) * singleSiteHalfCap := by
      have hMul := mul_lt_mul_of_pos_right hN singleSiteHalfCap_pos
      have hEq : Real.exp (-x) / singleSiteHalfCap * singleSiteHalfCap = Real.exp (-x) :=
        div_mul_cancel₀ _ singleSiteHalfCap_pos.ne'
      linarith
    have hAtN : umegakiRelEnt ((expSliceSeq x).state N)
        ((powersCylinderSeq (1 / 2) lamHalf_pos).state N) = Real.exp (-x) := by
      rw [hLevel N, min_eq_right hNCap]
    calc Real.exp (-x)
        = umegakiRelEnt ((expSliceSeq x).state N)
            ((powersCylinderSeq (1 / 2) lamHalf_pos).state N) := hAtN.symm
      _ ≤ arakiRelEnt (expSliceSeq x) (powersCylinderSeq (1 / 2) lamHalf_pos) :=
          le_ciSup hBdd N

/-- **Concrete Non-Trivial (`f'' > 0`) Analytic `KMSModularGeneratorData` Witness (`expNullCutModularWitness`):**
Realizes `f(x) = Real.exp (-x)`, `f'(x) = -Real.exp (-x) < 0`, `f''(x) = Real.exp (-x) > 0`, and
`T_kk(x) = Real.exp (-x) / (2 * π) > 0` on actual `CylinderStateSeq`s over `R_{1/2}`. -/
noncomputable def expNullCutModularWitness : KMSModularGeneratorData where
  seqAt := expSliceSeq
  ωSeq := powersCylinderSeq (1 / 2) lamHalf_pos
  resChannel h := expResChannel h
  res_state h := expResChannel_apply_state h
  res_ref h := expResChannel_apply_ref h
  supp lam m := supportLe_of_posDef _ (powersCylinderMat_isPosDef lamHalf_pos m)
  bdd := expSliceSeq_bddAbove
  f' x := -Real.exp (-x)
  f'' x := Real.exp (-x)
  hasDeriv1 lam := by
    have hFun : (fun x => arakiRelEnt (expSliceSeq x) (powersCylinderSeq (1 / 2) lamHalf_pos)) =
        fun x => Real.exp (-x) := funext expSliceSeq_relEnt_eq
    rw [hFun]
    have hD := (Real.hasDerivAt_exp (-lam)).comp lam (hasDerivAt_id lam).neg
    convert hD using 1
    ring
  hasDeriv2 lam := by
    have hD := ((Real.hasDerivAt_exp (-lam)).comp lam (hasDerivAt_id lam).neg).neg
    convert hD using 1
    ring
  T_kk x := Real.exp (-x) / (2 * Real.pi)
  hT_nonneg x := div_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) Real.pi_pos.le)
  kmsWeight _ := 1
  hKms_nonneg _ _ _ := zero_le_one
  hKms_end := rfl
  hModularSecond x := by
    have hEq : 2 * Real.pi * (Real.exp (-x) / (2 * Real.pi)) = Real.exp (-x) := by
      field_simp [Real.pi_ne_zero]
    rw [hEq]
  stripFloor _ := 0
  hFloor_nonneg _ := le_rfl
  hFloor_le _ x _ := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
    (div_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) Real.pi_pos.le))

/-- Confirms `expNullCutModularWitness` has strictly positive second derivative `f''(x) > 0` and
strictly positive local energy density `T_kk(x) > 0` everywhere on `ℝ`, while satisfying
`TypeIIIQNEC.typeIII_qnec_from_hsmi_and_anec` and the finite-window positive sum rule. -/
theorem expNullCut_second_deriv_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hIso : HasTwoSelfOrthogonalIsometries M) :
    (∀ x : ℝ, 0 < expNullCutModularWitness.f'' x ∧ 0 < expNullCutModularWitness.T_kk x) ∧
    (∀ x : ℝ, expNullCutModularWitness.f' x ≤ 0) ∧
    ConvexOn ℝ Set.univ (fun x => arakiRelEnt (expNullCutModularWitness.seqAt x)
      expNullCutModularWitness.ωSeq) := by
  have hQ := b04_qnec_from_kms_modular expNullCutModularWitness M hIso
  refine ⟨fun x => ⟨Real.exp_pos (-x), div_pos (Real.exp_pos (-x))
      (mul_pos (by norm_num) Real.pi_pos)⟩, hQ.2.1, hQ.2.2.2.1⟩

end ConcreteExpWitness

/-! ## Section 3: Donnelly–Wall / Soni–Trivedi 3-Term Non-Abelian Edge-Mode Entropy -/

section NonAbelianEdgeModeEntropy

/-- Block-diagonal matrix over a finite sector index `R` with block types `α r`. -/
def blockMat {R : Type*} [DecidableEq R] {α : R → Type*}
    (M : ∀ r : R, Matrix (α r) (α r) ℂ) :
    Matrix ((r : R) × α r) ((r : R) × α r) ℂ :=
  Matrix.of fun x y => if h : x.1 = y.1 then M x.1 x.2 (h ▸ y.2) else 0

theorem blockMat_mul {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)]
    (A B : ∀ r : R, Matrix (α r) (α r) ℂ) :
    blockMat A * blockMat B = blockMat fun r => A r * B r := by
  ext ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
  simp only [Matrix.mul_apply, blockMat, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single r₁]
  · by_cases h : r₁ = r₂
    · subst h
      simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  · intro r _ hr
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hr.symm]
  · intro hm; exact absurd (Finset.mem_univ r₁) hm

theorem blockMat_conjTranspose {R : Type*} [DecidableEq R] {α : R → Type*}
    (A : ∀ r : R, Matrix (α r) (α r) ℂ) :
    (blockMat A)ᴴ = blockMat fun r => (A r)ᴴ := by
  ext ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
  simp only [Matrix.conjTranspose_apply, blockMat, Matrix.of_apply]
  by_cases h : r₁ = r₂
  · subst h
    simp
  · have h' : r₂ ≠ r₁ := Ne.symm h
    simp [h, h']

theorem blockMat_one {R : Type*} [DecidableEq R] {α : R → Type*} [∀ r, DecidableEq (α r)] :
    blockMat (fun r : R => (1 : Matrix (α r) (α r) ℂ)) = 1 := by
  ext ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
  simp only [blockMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r₁ = r₂
  · subst h
    simp
  · have hne : (⟨r₁, u₁⟩ : (r : R) × α r) ≠ ⟨r₂, u₂⟩ := fun heq =>
      h (congrArg Sigma.fst heq)
    simp [h, hne]

theorem blockMat_diagonal {R : Type*} [DecidableEq R] {α : R → Type*} [∀ r, DecidableEq (α r)]
    (d : ∀ r : R, α r → ℂ) :
    blockMat (fun r : R => Matrix.diagonal (d r)) =
      Matrix.diagonal (fun x : (r : R) × α r => d x.1 x.2) := by
  ext ⟨r₁, u₁⟩ ⟨r₂, u₂⟩
  simp only [blockMat, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : r₁ = r₂
  · subst h
    simp
  · have hne : (⟨r₁, u₁⟩ : (r : R) × α r) ≠ ⟨r₂, u₂⟩ := fun heq =>
      h (congrArg Sigma.fst heq)
    simp [h, hne]

theorem blockMat_trace {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)]
    (A : ∀ r : R, Matrix (α r) (α r) ℂ) :
    (blockMat A).trace = ∑ r : R, (A r).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, blockMat, Matrix.of_apply, Fintype.sum_sigma]
  simp

theorem blockMat_isPosSemidef {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)]
    {A : ∀ r : R, Matrix (α r) (α r) ℂ} (hA : ∀ r, IsPosSemidef (A r)) :
    IsPosSemidef (blockMat A) := by
  refine ⟨?_, fun v => ?_⟩
  · change (blockMat A)ᴴ = blockMat A
    rw [blockMat_conjTranspose]
    congr 1
    funext r
    exact (hA r).1
  · have hQuad : star v ⬝ᵥ (blockMat A *ᵥ v) =
        ∑ r : R, star (fun u => v ⟨r, u⟩) ⬝ᵥ (A r *ᵥ fun u => v ⟨r, u⟩) := by
      simp only [dotProduct, Matrix.mulVec, blockMat, Matrix.of_apply, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun u' _ => ?_
        simp [hr'.symm]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [hQuad, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => (hA r).2 (fun u => v ⟨r, u⟩)

/-- Kronecker embedding `I_d ⊗ M` on `Fin d × Fin m`. -/
def kronId (d : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then M x.2 y.2 else 0

theorem kronId_mul (d m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    kronId d A * kronId d B = kronId d (A * B) := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  simp only [Matrix.mul_apply, kronId, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₁]
  · by_cases ha : a₁ = a₂
    · subst ha
      simp
    · simp [ha]
  · intro a _ ha
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [ha.symm]
  · intro hm; exact absurd (Finset.mem_univ a₁) hm

theorem kronId_conjTranspose (d m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    (kronId d A)ᴴ = kronId d Aᴴ := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  simp only [Matrix.conjTranspose_apply, kronId, Matrix.of_apply]
  by_cases ha : a₁ = a₂
  · subst ha; simp
  · simp [ha, Ne.symm ha]

theorem kronId_one (d m : ℕ) :
    kronId d (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  simp only [kronId, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    simp [Prod.ext_iff]
  · have hne : (a₁, i₁) ≠ (a₂, i₂) := fun h => ha (congrArg Prod.fst h)
    simp [ha, hne]

theorem kronId_diagonal (d m : ℕ) (f : Fin m → ℂ) :
    kronId d (Matrix.diagonal f) = Matrix.diagonal (fun x : Fin d × Fin m => f x.2) := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  simp only [kronId, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    simp [Prod.ext_iff]
  · have hne : (a₁, i₁) ≠ (a₂, i₂) := fun h => ha (congrArg Prod.fst h)
    simp [ha, hne]

theorem kronId_trace (d m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    (kronId d A).trace = (d : ℂ) * A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kronId, Matrix.of_apply, Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem kronId_isPosSemidef (d m : ℕ) {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsPosSemidef A) :
    IsPosSemidef (kronId d A) := by
  refine ⟨?_, fun v => ?_⟩
  · change (kronId d A)ᴴ = kronId d A
    rw [kronId_conjTranspose, hA.1]
  · have hQuad : star v ⬝ᵥ (kronId d A *ᵥ v) =
        ∑ a : Fin d, star (fun i => v (a, i)) ⬝ᵥ (A *ᵥ fun i => v (a, i)) := by
      simp only [dotProduct, Matrix.mulVec, kronId, Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [ha'.symm]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hQuad, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ => hA.2 (fun i => v (a, i))

theorem isPosSemidef_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℂ} (hA : IsPosSemidef A) :
    IsPosSemidef ((c : ℂ) • A) := by
  refine ⟨?_, fun v => ?_⟩
  · change ((c : ℂ) • A)ᴴ = (c : ℂ) • A
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (hA.2 v)

theorem vonNeumannEntropy_eq_sum_spectralWitness {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (w : SpectralWitness ρ.mat) :
    vonNeumannEntropy ρ = ∑ i : n, -(w.eigs i * Real.log (w.eigs i)) := by
  have hLog : matLog ρ.isHermitian =
      w.U * Matrix.diagonal (fun i => (Real.log (w.eigs i) : ℂ)) * w.Uᴴ := by
    rw [matLog, matFunc_eq_spectralWitness ρ.isHermitian w Real.log]
    rfl
  have hProd : ρ.mat * matLog ρ.isHermitian =
      w.U * Matrix.diagonal (fun i => (w.eigs i * Real.log (w.eigs i) : ℂ)) * w.Uᴴ := by
    rw [hLog]
    conv_lhs =>
      lhs
      rw [w.decomp]
    calc w.U * Matrix.diagonal (fun i => (w.eigs i : ℂ)) * w.Uᴴ *
          (w.U * Matrix.diagonal (fun i => (Real.log (w.eigs i) : ℂ)) * w.Uᴴ)
        = w.U * Matrix.diagonal (fun i => (w.eigs i : ℂ)) * (w.Uᴴ * w.U) *
            Matrix.diagonal (fun i => (Real.log (w.eigs i) : ℂ)) * w.Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = w.U * (Matrix.diagonal (fun i => (w.eigs i : ℂ)) *
            Matrix.diagonal (fun i => (Real.log (w.eigs i) : ℂ))) * w.Uᴴ := by
          rw [w.unitary.1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.diagonal_mul_diagonal]
  unfold vonNeumannEntropy
  rw [hProd, Matrix.trace_mul_cycle, w.unitary.1, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem spectralWitness_eigs_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (w : SpectralWitness ρ.mat) :
    (∑ i : n, w.eigs i) = 1 := by
  have hTr := congrArg (fun M : Matrix n n ℂ => M.trace.re) w.decomp
  dsimp only at hTr
  rw [Matrix.trace_mul_cycle, w.unitary.1, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum] at hTr
  simp only [Complex.ofReal_re] at hTr
  have hOne : ρ.mat.trace.re = 1 := by rw [ρ.trace_one, Complex.one_re]
  linarith

set_option genSizeOfSpec false in
/-- Gauge-sector center-decomposition data over a finite set of irreps `R`, carrying classical
probabilities `p_r`, irrep dimensions `d_r ≥ 1`, and sector bulk density states `ρ_bulk r`. -/
structure NonAbelianEdgeModeData (R : Type) [Fintype R] [DecidableEq R] where
  p : R → ℝ
  hp_nonneg : ∀ r, 0 ≤ p r
  hp_sum : (∑ r : R, p r) = 1
  d : R → ℕ
  hd_pos : ∀ r, 1 ≤ d r
  m : R → ℕ
  hm_pos : ∀ r, 1 ≤ m r
  ρ_bulk : ∀ r : R, DensityState (Fin (m r))

/-- Index type `⨁_r (Fin (d_r) × Fin (m_r))` of the extended gauge-theory Hilbert space. -/
abbrev EdgeExtIdx (R : Type) (d m : R → ℕ) : Type :=
  (r : R) × (Fin (d r) × Fin (m r))

/-- Classical Shannon entropy of the gauge-center probability distribution `p_r`. -/
def centerShannonEntropy {R : Type} [Fintype R] (p : R → ℝ) : ℝ :=
  ∑ r : R, -(p r * Real.log (p r))

/-- Irreducible non-Abelian edge-mode entropy `∑_r p_r * Real.log (d_r)`. -/
def nonAbelianEdgeEntropy {R : Type} [Fintype R] (p : R → ℝ) (d : R → ℕ) : ℝ :=
  ∑ r : R, p r * Real.log (d r : ℝ)

/-- Distillable bulk entanglement entropy `∑_r p_r * S(ρ_bulk r)`. -/
def distillableEdgeEntropy {R : Type} [Fintype R] [DecidableEq R]
    (E : NonAbelianEdgeModeData R) : ℝ :=
  ∑ r : R, E.p r * vonNeumannEntropy (E.ρ_bulk r)

/-- Extended-Hilbert-space block-diagonal density state
`ρ_ext = ⨁_r (p_r / d_r) (I_{d_r} ⊗ ρ_bulk r)`. -/
def extendedEdgeDensity {R : Type} [Fintype R] [DecidableEq R]
    (E : NonAbelianEdgeModeData R) : DensityState (EdgeExtIdx R E.d E.m) where
  mat := blockMat fun r => ((E.p r / (E.d r : ℝ) : ℝ) : ℂ) • kronId (E.d r) (E.ρ_bulk r).mat
  psd := blockMat_isPosSemidef fun r =>
    isPosSemidef_real_smul (div_nonneg (E.hp_nonneg r) (Nat.cast_nonneg _))
      (kronId_isPosSemidef (E.d r) (E.m r) (E.ρ_bulk r).psd)
  trace_one := by
    rw [blockMat_trace]
    have hTerm : ∀ r : R,
        (((E.p r / (E.d r : ℝ) : ℝ) : ℂ) • kronId (E.d r) (E.ρ_bulk r).mat).trace =
          (E.p r : ℂ) := by
      intro r
      rw [Matrix.trace_smul, smul_eq_mul, kronId_trace, (E.ρ_bulk r).trace_one, mul_one]
      have hdNe : (E.d r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (E.hd_pos r))
      push_cast
      field_simp [hdNe]
    simp_rw [hTerm, ← Complex.ofReal_sum, E.hp_sum, Complex.ofReal_one]

/-- **Donnelly–Wall / Soni–Trivedi 3-Term Non-Abelian Edge-Mode Entropy Theorem (`donnelly_wall_soni_trivedi_three_term_entropy`):**
In Mathlib `Real.log`, the von Neumann entropy of `extendedEdgeDensity E` decomposes exactly as
`S(ρ_ext) = H_center(p) + ∑_r p_r * Real.log(d_r) + S_distill`. -/
theorem donnelly_wall_soni_trivedi_three_term_entropy
    {R : Type} [Fintype R] [DecidableEq R] (E : NonAbelianEdgeModeData R) :
    vonNeumannEntropy (extendedEdgeDensity E) =
      centerShannonEntropy E.p + nonAbelianEdgeEntropy E.p E.d + distillableEdgeEntropy E := by
  let wBulk : ∀ r : R, SpectralWitness (E.ρ_bulk r).mat := fun r =>
    spectralWitnessOfHermitian (E.ρ_bulk r).isHermitian
  let wExt : SpectralWitness (extendedEdgeDensity E).mat :=
    { U := blockMat fun r => kronId (E.d r) (wBulk r).U
      unitary := by
        refine ⟨?_, ?_⟩
        · rw [blockMat_conjTranspose, blockMat_mul]
          have hId : (fun r : R => (kronId (E.d r) (wBulk r).U)ᴴ * kronId (E.d r) (wBulk r).U) =
              fun r : R => (1 : Matrix (Fin (E.d r) × Fin (E.m r)) (Fin (E.d r) × Fin (E.m r)) ℂ) := by
            funext r
            rw [kronId_conjTranspose, kronId_mul, (wBulk r).unitary.1, kronId_one]
          rw [hId, blockMat_one]
        · rw [blockMat_conjTranspose, blockMat_mul]
          have hId : (fun r : R => kronId (E.d r) (wBulk r).U * (kronId (E.d r) (wBulk r).U)ᴴ) =
              fun r : R => (1 : Matrix (Fin (E.d r) × Fin (E.m r)) (Fin (E.d r) × Fin (E.m r)) ℂ) := by
            funext r
            rw [kronId_conjTranspose, kronId_mul, (wBulk r).unitary.2, kronId_one]
          rw [hId, blockMat_one]
      eigs := fun x => (E.p x.1 / (E.d x.1 : ℝ)) * (wBulk x.1).eigs x.2.2
      decomp := by
        rw [blockMat_conjTranspose, ← blockMat_diagonal (fun r (y : Fin (E.d r) × Fin (E.m r)) =>
          ((E.p r / (E.d r : ℝ) * (wBulk r).eigs y.2 : ℝ) : ℂ))]
        rw [blockMat_mul, blockMat_mul]
        dsimp only [extendedEdgeDensity]
        congr 1
        funext r
        have hDiag : Matrix.diagonal (fun y : Fin (E.d r) × Fin (E.m r) =>
            ((E.p r / (E.d r : ℝ) * (wBulk r).eigs y.2 : ℝ) : ℂ)) =
            ((E.p r / (E.d r : ℝ) : ℝ) : ℂ) •
              kronId (E.d r) (Matrix.diagonal fun i : Fin (E.m r) => ((wBulk r).eigs i : ℂ)) := by
          rw [kronId_diagonal]
          ext y₁ y₂
          by_cases hy : y₁ = y₂
          · subst hy; simp [Complex.ofReal_mul]
          · simp [hy]
        rw [hDiag, Matrix.mul_smul, Matrix.smul_mul, kronId_conjTranspose, kronId_mul, kronId_mul,
          ← (wBulk r).decomp] }
  rw [vonNeumannEntropy_eq_sum_spectralWitness (extendedEdgeDensity E) wExt]
  simp only [wExt]
  rw [Fintype.sum_sigma]
  have hSector : ∀ r : R,
      (∑ y : Fin (E.d r) × Fin (E.m r),
        -((E.p r / (E.d r : ℝ) * (wBulk r).eigs y.2) *
          Real.log (E.p r / (E.d r : ℝ) * (wBulk r).eigs y.2))) =
        -(E.p r * Real.log (E.p r)) +
        E.p r * Real.log (E.d r : ℝ) +
        E.p r * vonNeumannEntropy (E.ρ_bulk r) := by
    intro r
    rw [Fintype.sum_prod_type]
    have hdPos : (0 : ℝ) < (E.d r : ℝ) := Nat.cast_pos.mpr (E.hd_pos r)
    by_cases hp0 : E.p r = 0
    · simp [hp0]
    · have hpPos : 0 < E.p r := lt_of_le_of_ne (E.hp_nonneg r) (Ne.symm hp0)
      have hInner : ∀ i : Fin (E.m r),
          -((E.p r / (E.d r : ℝ) * (wBulk r).eigs i) *
            Real.log (E.p r / (E.d r : ℝ) * (wBulk r).eigs i)) =
            ((wBulk r).eigs i * -(E.p r * Real.log (E.p r)) +
             (wBulk r).eigs i * (E.p r * Real.log (E.d r : ℝ)) +
             E.p r * -((wBulk r).eigs i * Real.log ((wBulk r).eigs i))) / (E.d r : ℝ) := by
        intro i
        by_cases hμ0 : (wBulk r).eigs i = 0
        · simp [hμ0]
        · have hμPos : 0 < (wBulk r).eigs i :=
            lt_of_le_of_ne ((wBulk r).eigs_nonneg (E.ρ_bulk r).psd i) (Ne.symm hμ0)
          have hDivPos : 0 < E.p r / (E.d r : ℝ) := div_pos hpPos hdPos
          rw [Real.log_mul hDivPos.ne' hμPos.ne', Real.log_div hpPos.ne' hdPos.ne']
          field_simp [hdPos.ne']
          ring
      have hInnerSum :
          (∑ i : Fin (E.m r),
            -((E.p r / (E.d r : ℝ) * (wBulk r).eigs i) *
              Real.log (E.p r / (E.d r : ℝ) * (wBulk r).eigs i))) =
          (-(E.p r * Real.log (E.p r)) + E.p r * Real.log (E.d r : ℝ) +
            E.p r * vonNeumannEntropy (E.ρ_bulk r)) / (E.d r : ℝ) := by
        simp_rw [hInner]
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
          spectralWitness_eigs_sum (E.ρ_bulk r) (wBulk r), one_mul, one_mul,
          ← vonNeumannEntropy_eq_sum_spectralWitness (E.ρ_bulk r) (wBulk r)]
      simp_rw [hInnerSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hdPos.ne']
  simp_rw [hSector, Finset.sum_add_distrib]
  rfl

/-- **Strict Positivity Biconditional (`nonabelian_edge_entropy_pos_iff`):**
The irreducible edge-mode entropy `∑_r p_r * Real.log (d_r)` is strictly positive if and only if
there exists a positively weighted non-Abelian sector (`0 < p_r` and `2 ≤ d_r`). -/
theorem nonabelian_edge_entropy_pos_iff
    {R : Type} [Fintype R] [DecidableEq R] (E : NonAbelianEdgeModeData R) :
    0 < nonAbelianEdgeEntropy E.p E.d ↔ ∃ r : R, 0 < E.p r ∧ 2 ≤ E.d r := by
  have hTermNN : ∀ r : R, 0 ≤ E.p r * Real.log (E.d r : ℝ) := fun r =>
    mul_nonneg (E.hp_nonneg r) (Real.log_nonneg (Nat.one_le_cast.mpr (E.hd_pos r)))
  constructor
  · intro hPos
    by_contra hNo
    push Not at hNo
    have hZero : nonAbelianEdgeEntropy E.p E.d = 0 := by
      unfold nonAbelianEdgeEntropy
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hp0 : E.p r = 0
      · simp [hp0]
      · have hpPos : 0 < E.p r := lt_of_le_of_ne (E.hp_nonneg r) (Ne.symm hp0)
        have hdLt : E.d r < 2 := hNo r hpPos
        have hdEq : E.d r = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hdLt) (E.hd_pos r)
        simp [hdEq]
    linarith
  · rintro ⟨r₀, hp0, hd2⟩
    unfold nonAbelianEdgeEntropy
    have hdCast : (1 : ℝ) < (E.d r₀ : ℝ) := by exact_mod_cast (by omega : 1 < E.d r₀)
    have hTermPos : 0 < E.p r₀ * Real.log (E.d r₀ : ℝ) :=
      mul_pos hp0 (Real.log_pos hdCast)
    exact Finset.sum_pos' (fun r _ => hTermNN r) ⟨r₀, Finset.mem_univ r₀, hTermPos⟩

/-- Canonical 1-dimensional `DensityState (Fin 1)`. -/
def trivialOneDimDensity : DensityState (Fin 1) where
  mat := 1
  psd := isPosSemidef_one
  trace_one := by simp

/-- Abelian center witness (`d = ![1, 1]`, `p = ![1/2, 1/2]`, `S_distill = 0`). -/
def abelianCenterEdgeWitness : NonAbelianEdgeModeData (Fin 2) where
  p _ := 1 / 2
  hp_nonneg _ := by norm_num
  hp_sum := by rw [Fin.sum_univ_two]; norm_num
  d _ := 1
  hd_pos _ := le_rfl
  m _ := 1
  hm_pos _ := le_rfl
  ρ_bulk _ := trivialOneDimDensity

/-- Non-Abelian `SU(2)`/`S_3` center witness (`d = ![1, 2]`, `p = ![1/2, 1/2]`, `S_distill = 0`). -/
def nonAbelianCenterEdgeWitness : NonAbelianEdgeModeData (Fin 2) where
  p _ := 1 / 2
  hp_nonneg _ := by norm_num
  hp_sum := by rw [Fin.sum_univ_two]; norm_num
  d i := if i = 0 then 1 else 2
  hd_pos i := by fin_cases i <;> decide
  m _ := 1
  hm_pos _ := le_rfl
  ρ_bulk _ := trivialOneDimDensity

/-- **Center-Choice `FiberSplit` Leaving `S_distill` Invariant (`center_choice_fiber_split_distillable_invariant`):**
Two gauge-center choices with identical sector probabilities `p = ![1/2, 1/2]` and identical
distillable entanglement `S_distill` (`abelianCenterEdgeWitness` vs `nonAbelianCenterEdgeWitness`)
split strict positivity of `nonAbelianEdgeEntropy` (`0` vs `(1/2) * Real.log 2 > 0`). -/
theorem center_choice_fiber_split_distillable_invariant :
    FiberSplit
      (fun E : NonAbelianEdgeModeData (Fin 2) => (E.p, distillableEdgeEntropy E))
      (fun E : NonAbelianEdgeModeData (Fin 2) => 0 < nonAbelianEdgeEntropy E.p E.d) := by
  have hProj :
      (nonAbelianCenterEdgeWitness.p, distillableEdgeEntropy nonAbelianCenterEdgeWitness) =
      (abelianCenterEdgeWitness.p, distillableEdgeEntropy abelianCenterEdgeWitness) := by
    ext <;> rfl
  have hYes : 0 < nonAbelianEdgeEntropy nonAbelianCenterEdgeWitness.p
      nonAbelianCenterEdgeWitness.d :=
    (nonabelian_edge_entropy_pos_iff nonAbelianCenterEdgeWitness).mpr
      ⟨1, by dsimp [nonAbelianCenterEdgeWitness]; norm_num, by decide⟩
  have hNo : ¬ 0 < nonAbelianEdgeEntropy abelianCenterEdgeWitness.p
      abelianCenterEdgeWitness.d := by
    intro hPos
    obtain ⟨r, _, hd⟩ := (nonabelian_edge_entropy_pos_iff abelianCenterEdgeWitness).mp hPos
    change 2 ≤ (1 : ℕ) at hd
    omega
  exact ⟨nonAbelianCenterEdgeWitness, abelianCenterEdgeWitness, hProj, hYes, hNo⟩

end NonAbelianEdgeModeEntropy

/-! ## Section 4: `验 ⊭` Finite-Cutoff Edge-Mode Wall & `独 ⊭` Evaluative Independence -/

section B04EpistemicWalls

/-- Finite irrep-cutoff projection retaining only the first `J` sector weights `(p_k, d_k)`. -/
def edgeCutoffPrefix (J : ℕ) (seq : ℕ → ℝ × ℕ) (k : ℕ) : ℝ × ℕ :=
  if k < J then seq k else (0, 1)

/-- Infinite sector sequence carries a positively weighted non-Abelian irrep (`p_k > 0, d_k ≥ 2`). -/
def HasHighSpinNonAbelianEdgeMode (seq : ℕ → ℝ × ℕ) : Prop :=
  ∃ k : ℕ, 0 < (seq k).1 ∧ 2 ≤ (seq k).2

/-- **Boundary 1 (`验 ⊭`, `edge_mode_cutoff_prefix_cannot_certify`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, no finite irrep-cutoff
certificate closed under `edgeCutoffPrefix J` can be both sound and complete for
`HasHighSpinNonAbelianEdgeMode`. -/
theorem edge_mode_cutoff_prefix_cannot_certify (J : ℕ)
    (cert : (ℕ → ℝ × ℕ) → Prop)
    (hClosed : Closed (fun s₁ s₂ => edgeCutoffPrefix J s₁ = edgeCutoffPrefix J s₂) cert) :
    ¬ ((∀ s, HasHighSpinNonAbelianEdgeMode s → cert s) ∧
       (∀ s, cert s → HasHighSpinNonAbelianEdgeMode s)) := by
  let sAbelian : ℕ → ℝ × ℕ := fun _ => (0, 1)
  let sHighSpin : ℕ → ℝ × ℕ := fun k => if k = J then (1 / 2, 2) else (0, 1)
  have hAgree : edgeCutoffPrefix J sAbelian = edgeCutoffPrefix J sHighSpin := by
    funext k
    dsimp [edgeCutoffPrefix, sAbelian, sHighSpin]
    split_ifs with hk hEq
    · subst hEq
      exact absurd hk (lt_irrefl _)
    · rfl
    · rfl
  have hYes : HasHighSpinNonAbelianEdgeMode sHighSpin := ⟨J, by norm_num [sHighSpin], by simp [sHighSpin]⟩
  have hNo : ¬ HasHighSpinNonAbelianEdgeMode sAbelian := by
    intro ⟨_, _, hd⟩
    change 2 ≤ (1 : ℕ) at hd
    omega
  have hFS : FiberSplit (edgeCutoffPrefix J) HasHighSpinNonAbelianEdgeMode :=
    ⟨sHighSpin, sAbelian, hAgree.symm, hYes, hNo⟩
  exact fiberSplit_refutes_closed_cert hFS cert hClosed

/-- **Boundary 2 (`独 ⊭`, `b04_kms_nonabelian_not_entails_normative`):**
Via `Becoming.Kernel.Modal.ParamIndep`, KMS-strip QNEC (`KMSModularGeneratorData`) and
non-Abelian edge-mode entropy laws (`NonAbelianEdgeModeData`) never entail `Becoming.Unrestricted`
or any evaluative target falsified at `v₀ : Eval`. -/
theorem b04_kms_nonabelian_not_entails_normative
    {Eval : Type} (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (K : KMSModularGeneratorData) (_ : Eval) =>
      ∃ r : Fin 2, 0 < nonAbelianCenterEdgeWitness.p r ∧
        2 ≤ nonAbelianCenterEdgeWitness.d r ∧ 0 < K.f'' 0) ∧
    ¬ ∀ (K : KMSModularGeneratorData) (e : Eval),
      (∃ r : Fin 2, 0 < nonAbelianCenterEdgeWitness.p r ∧
        2 ≤ nonAbelianCenterEdgeWitness.d r ∧ 0 < K.f'' 0) → target e := by
  let law : KMSModularGeneratorData → Eval → Prop := fun K _ =>
    ∃ r : Fin 2, 0 < nonAbelianCenterEdgeWitness.p r ∧
      2 ≤ nonAbelianCenterEdgeWitness.d r ∧ 0 < K.f'' 0
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hWit : law expNullCutModularWitness v :=
    ⟨1, by dsimp [nonAbelianCenterEdgeWitness]; norm_num, by decide,
      by simp [expNullCutModularWitness]⟩
  exact ⟨hInd, hInd.cannot_entail (v := v) (v₀ := v₀) hWit hFail⟩

end B04EpistemicWalls

end

end TypeIIIQNEC

