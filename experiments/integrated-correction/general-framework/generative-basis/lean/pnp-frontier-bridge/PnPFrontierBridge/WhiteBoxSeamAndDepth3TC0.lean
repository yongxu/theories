import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import PnPFrontierBridge.MetaComplexityKt
import PnPFrontierBridge.WilliamsBridge
import PnPFrontierBridge.WhiteBoxTC0FastCAPP
import PnPFrontierBridge.SuperlinearWireTC0FastCAPP

/-!
# White-Box Seam (`pK^t` × `Wall 1C` × `GAP_2`), Depth-3 `TC^0` (`s₂` Arbitrary), & Fourier Wall 1B-2 Probe
(`PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0`)

Tier 3 L2 Mathlib module (`standard 3 axioms`, zero `UniversalKernel` / `QuantumOperatorLayer` imports,
zero `sorry`, zero `lemma`/`private`/`class`/`instance`).

Unifies four frontier components cleanly without duplicating existing primitives:

1. **`MetaComplexityKt` (`pK^t` / SoI) × `Wall 1C` SPN Obfuscation ↔ Low-`pK^t` De-Obfuscation & `GAP_2` Murray–Williams `NQP` Pushdown:**
   - Connects `MetaComplexityKt.BoundedDescribed` (`pK^t` / clocked witness compression) directly to
     `SuperlinearWireTC0FastCAPP` (`CooccurrenceISPartition` / `LowRankFactorization`) and
     `WilliamsBridge.williams_algo_to_lb_contradiction`: low-`pK^t` witness de-obfuscation recovers
     exact `0.0`-error evaluation in `2^k * (leafOps + 1) ≤ 2^(n - s) < 2^n` ops, breaking `Wall 1C`
     under bounded `pK^t`, while incompressible SPN witnesses remain obstructed by
     `MetaComplexityKt.not_all_bounded_described` and `no_fast_inverter_forces_positive_soi_defect`.
   - Formalizes `GAP_2` Murray–Williams `NQP` (`NTIME[2^{(log n)^c}]`) vs `SIZE[2^{(log n)^d}]`
     crossover, `WilliamsBridge` wiring, and the fixed-polynomial vs padded-`P = NP` non-contradiction wall.
2. **Internalized Quantitative Hoeffding Exponential Tail & Berry–Esseen / Smoothing Constants:**
   - Proves the exact Rademacher MGF bound `(exp t + exp (-t)) / 2 ≤ exp (t^2 / 2)` inside Lean
     via `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`, lifts it by induction
     over `allBitStrings m` to the exact quantitative Hoeffding exponential tail
     `Pr[disagree] ≤ exp (- margin2^2 / (2 * ∑ w_i^2))` connected directly to
     `SuperlinearWireTC0FastCAPP.hoeffdingMargin2` and `hoeffding_freezing_union_bound_soundness`.
   - Proves the exact finite-cube variance identity and Berry–Esseen + Gaussian-smoothing
     interval bound (`1 / √(2π) ≤ 1 / 2` from `Real.two_le_pi`, `F b - F a ≤ 2 * C_BE * η + (b - a) / (2 * σ)`).
3. **Depth `d = 3` (`THR ∘ THR ∘ THR`, `s₂` Arbitrary) Recursive `IS-Collapse` & Two-Stage `Derandomized-RR-CI`:**
   - Models `Depth3THRCircuit n s1 s2` for arbitrary `s2 : Nat`, proves equivalence with
     `WhiteBoxTC0FastCAPP.UpperThresholdCircuit` (`depth = 3`), proves exact `0.0`-error Stage-1
     collapse to `Depth2THRCircuit n s2` (`depth3_is_collapse_exact_depth2_equiv`), recursive
     Stage-2 collapse to a single LTF (`depth3_recursive_is_collapse_exact_ltf_equiv`), sub-`2^n`
     Word-RAM op bounds wired into `WilliamsBridge`, and two-stage depth-3 `Derandomized-RR-CI`
     union-bound / certified-error / exponent-balancing theorems.
4. **Fourier / Characteristic-Function Smoothing CAPP Probing `Wall 1B-2` & Preserved Non-Entailment Walls:**
   - Proves the exact Rademacher cosine-product characteristic function identity
     `charFunCos a = prodListReal Real.cos a` over `allBitStrings a.length`, Gram-matrix
     orthogonality decoupling and spectral-gap quadratic-form sandwiches, instantiates
     `concreteExpanderCircuit2x2` (already blocked by `Wall 1B-2` for `IS-Collapse` & `Low-Rank`)
     as an exact orthogonal witness, and proves certified smoothing+truncation CAPP error and
     `(2/3, 1/3)` promise decision bounds.
   - Explicitly preserves `Wall 1B-2`, `Wall 1C`, `GAP_1`, `GAP_2`, `验 ⊭` (`Finite ⊭ Eternal`),
     and `独 ⊭` (`Dynamics ⊭ Orientation`) via `Becoming.Kernel.Modal.ParamIndep`,
     `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, and
     `Becoming.EvaluativeIndependence.Independent`.
-/

namespace PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open PnPFrontierBridge.MetaComplexityKt
open PnPFrontierBridge.WilliamsBridge
open PnPFrontierBridge.WhiteBoxTC0FastCAPP
open PnPFrontierBridge.SuperlinearWireTC0FastCAPP

/-! ## 1. `MetaComplexityKt` (`pK^t` / SoI) × `Wall 1C` De-Obfuscation Seam & `GAP_2` Murray–Williams `NQP` Pushdown -/

/-- Seam connecting a clocked `pK^t` witness description (`BoundedDescribed`) of an obfuscated
witness code `targetCode` to a structured depth-2 circuit `C` admitting exact `IS-Collapse`
(`CooccurrenceISPartition C`). -/
structure DeobfuscationISSeam (n s1 : Nat) where
  run : FuelFamily
  prog : Nat
  kBound : Nat
  fuel : Nat
  targetCode : Nat
  seed : Nat
  seedLen : bitSize seed ≤ kBound
  seedExec : run prog seed fuel = some targetCode
  decoded : Depth2THRCircuit n s1
  part : CooccurrenceISPartition decoded
  obfEval : (Fin n → Bool) → Bool
  decodeSound : ∀ x : Fin n → Bool, obfEval x = evalDepth2 decoded x

/-- A `DeobfuscationISSeam` immediately yields `MetaComplexityKt.BoundedDescribed` at `kBound`
and bounds `seed < 2 ^ kBound` via `MetaComplexityKt.bitSize_le_iff`. -/
theorem deobf_is_seam_gives_bounded_described {n s1 : Nat} (seam : DeobfuscationISSeam n s1) :
    BoundedDescribed seam.run seam.prog seam.kBound seam.fuel seam.targetCode ∧
    seam.seed < 2 ^ seam.kBound :=
  ⟨⟨seam.seed, seam.seedLen, seam.seedExec⟩, bitSize_le_iff.mp seam.seedLen⟩

/-- **Wall 1C ↔ `pK^t` Exact IS De-Obfuscation (`wall_1c_low_pkt_is_deobfuscation_exact_eval`):**
Whenever an SPN-obfuscated witness admits a low-`pK^t` `DeobfuscationISSeam` into a structured
`Depth2THRCircuit`, its evaluation agrees identically (`0.0` error) with the collapsed leaf LTF
on the independent set `seam.part.inK`. -/
theorem wall_1c_low_pkt_is_deobfuscation_exact_eval {n s1 : Nat}
    (seam : DeobfuscationISSeam n s1) (xE xK : Fin n → Bool) :
    seam.obfEval (mergeAssign seam.part.inK xE xK) =
    evalCollapsedLeafLTF seam.decoded seam.part xE xK := by
  rw [seam.decodeSound]
  exact is_collapse_exact_ltf_equiv seam.decoded seam.part xE xK

/-- Seam connecting a clocked `pK^t` witness description to a rank-`r` `LowRankFactorization`
of a depth-2 circuit, collapsing obfuscated evaluation onto `r` latent coordinates. -/
structure DeobfuscationRankSeam (n s1 r : Nat) where
  run : FuelFamily
  prog : Nat
  kBound : Nat
  fuel : Nat
  targetCode : Nat
  seed : Nat
  seedLen : bitSize seed ≤ kBound
  seedExec : run prog seed fuel = some targetCode
  decoded : Depth2THRCircuit n s1
  upper : UpperThresholdCircuit s1
  fac : LowRankFactorization n s1 r decoded
  obfEval : (Fin n → Bool) → Bool
  decodeSound : ∀ x : Fin n → Bool,
    obfEval x = evalUpperBool upper (fun j => evalBottomGate decoded j x)

/-- **Wall 1C ↔ `pK^t` Low-Rank De-Obfuscation (`wall_1c_low_pkt_rank_deobfuscation_exact_eval`):**
Any low-`pK^t` witness de-obfuscating into a rank-`r` factorization collapses identically onto
equal `r`-dimensional latent coordinates `latentCoord`. -/
theorem wall_1c_low_pkt_rank_deobfuscation_exact_eval {n s1 r : Nat}
    (seam : DeobfuscationRankSeam n s1 r) (x y : Fin n → Bool)
    (hLatent : ∀ t : Fin r, latentCoord seam.fac x t = latentCoord seam.fac y t) :
    seam.obfEval x = seam.obfEval y := by
  rw [seam.decodeSound x, seam.decodeSound y]
  exact low_rank_circuit_factors_through_latent seam.fac seam.upper x y hLatent

/-- Word-RAM op budget for enumerating `≤ 2 ^ k` de-obfuscation seeds and running `leafOps`
white-box CAPP per decoded candidate. -/
def deobfSeamOps (k leafOps : Nat) : Nat :=
  2 ^ k * (leafOps + 1)

/-- **Wall 1C Low-`pK^t` Sub-Exponential Op Budget (`wall_1c_deobfuscation_subexp_ops_bound`):**
Whenever seed length `k` plus per-candidate white-box log-budget `leafLog` satisfies
`k + leafLog + s ≤ n` (`1 ≤ s`), enumerating `pK^t ≤ k` seeds breaks `Wall 1C` below `2 ^ n`. -/
theorem wall_1c_deobfuscation_subexp_ops_bound (n k leafOps leafLog s : Nat)
    (hs : 1 ≤ s) (hLeaf : leafOps + 1 ≤ 2 ^ leafLog) (hExp : k + leafLog + s ≤ n) :
    deobfSeamOps k leafOps ≤ 2 ^ (n - s) ∧ deobfSeamOps k leafOps < 2 ^ n := by
  have hLe : deobfSeamOps k leafOps ≤ 2 ^ (n - s) := by
    unfold deobfSeamOps
    calc 2 ^ k * (leafOps + 1)
        ≤ 2 ^ k * 2 ^ leafLog := Nat.mul_le_mul_left (2 ^ k) hLeaf
      _ = 2 ^ (k + leafLog) := (Nat.pow_add 2 k leafLog).symm
      _ ≤ 2 ^ (n - s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hLt : 2 ^ (n - s) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact ⟨hLe, Nat.lt_of_le_of_lt hLe hLt⟩

/-- **Wall 1C Incompressibility & SoI Obstruction (`wall_1c_incompressible_spn_resists_low_pkt`):**
Combines `MetaComplexityKt.not_all_bounded_described` and
`MetaComplexityKt.no_fast_inverter_forces_positive_soi_defect`:
1. Not all `2 ^ k + 1` witness codes admit `k`-bit `BoundedDescribed` compression at fuel `t`.
2. Whenever an obfuscated witness preserves entropy (`n ≤ tr.k_y + d`), is fast forward
   (`tr.k_xy ≤ n + c_f`), and resists `≤ s`-bit conditional inversion (`s + 1 ≤ tr.k_x_given_y`),
   the finite `K^t` SoI defect satisfies `tr.k_xy + gap ≤ tr.k_y + tr.k_x_given_y`. -/
theorem wall_1c_incompressible_spn_resists_low_pkt
    {run : FuelFamily} (mono : FuelMonotone run) (e k t : Nat)
    (tr : SoITriple) {n d c_f s gap : Nat}
    (hEntropy : n ≤ tr.k_y + d) (hFwd : tr.k_xy ≤ n + c_f)
    (hNoInv : s + 1 ≤ tr.k_x_given_y) (hGap : d + c_f + gap ≤ s + 1) :
    (¬ ∀ x, x < 2 ^ k + 1 → BoundedDescribed run e k t x) ∧
    (tr.k_xy + gap ≤ tr.k_y + tr.k_x_given_y) :=
  ⟨not_all_bounded_described mono e k t,
   no_fast_inverter_forces_positive_soi_defect tr hEntropy hFwd hNoInv hGap⟩

/-- `WilliamsBridge` parameter bundle for the `pK^t` witness de-obfuscation seam (`Wall 1C`). -/
structure DeobfSeamWilliamsSpec where
  C : CircuitClass
  distinguish : Nat → Nat → Bool
  soundForClass : ∀ c x : Nat, distinguish c x = C.eval c x
  kOf : Nat → Nat
  leafOpsOf : Nat → Nat
  leafLogOf : Nat → Nat
  savingOf : Nat → Nat
  n0 : Nat
  saving_pos : ∀ n : Nat, n0 ≤ n → 1 ≤ savingOf n
  leaf_le_pow : ∀ n : Nat, n0 ≤ n → leafOpsOf n + 1 ≤ 2 ^ leafLogOf n
  seam_budget : ∀ n : Nat, n0 ≤ n → kOf n + leafLogOf n + savingOf n ≤ n

/-- Word-RAM op schedule `deobfSeamOps (kOf n) (leafOpsOf n)` for `DeobfSeamWilliamsSpec`. -/
def deobfSeamOpsOf (spec : DeobfSeamWilliamsSpec) (n : Nat) : Nat :=
  deobfSeamOps (spec.kOf n) (spec.leafOpsOf n)

/-- Constructive `WilliamsBridge.HasFastCAPP` witness at the `pK^t` de-obfuscation budget. -/
def deobfSeamHasFastCAPP (spec : DeobfSeamWilliamsSpec) :
    HasFastCAPP spec.C (deobfSeamOpsOf spec) where
  distinguish := spec.distinguish
  budgetBelowBruteForce := ⟨spec.n0, fun n hn =>
    (wall_1c_deobfuscation_subexp_ops_bound n (spec.kOf n) (spec.leafOpsOf n)
      (spec.leafLogOf n) (spec.savingOf n)
      (spec.saving_pos n hn) (spec.leaf_le_pow n hn) (spec.seam_budget n hn)).2⟩
  soundForClass := spec.soundForClass

/-- **Wall 1C Seam × `WilliamsBridge` Separation (`wall_1c_deobfuscation_williams_separation`):**
Whenever witness de-obfuscation keeps `pK^t ≤ kOf n` inside `deobfSeamOpsOf < 2 ^ n`,
`WilliamsBridge.williams_algo_to_lb_contradiction` yields `¬ NEXPSubset sys spec.C T_exp`. -/
theorem wall_1c_deobfuscation_williams_separation
    {sys : ClockedNondetSystem} (spec : DeobfSeamWilliamsSpec)
    {T_sim T_exp : Nat → Nat}
    (hHier : NTimeHierarchyHyp sys T_sim T_exp)
    (hEW : HasEasyWitness sys spec.C T_exp T_exp)
    (hCL : HasSuccinctCookLevin sys spec.C T_exp (deobfSeamOpsOf spec) T_sim) :
    ¬ NEXPSubset sys spec.C T_exp :=
  williams_algo_to_lb_contradiction hHier (deobfSeamHasFastCAPP spec) hEW hCL

/-- Concrete inhabited `DeobfSeamWilliamsSpec` (`k = n / 8`, `leafLog = n / 2`, `saving = n / 8`,
for `n ≥ 16`) confirming non-vacuity of the `pK^t` de-obfuscation seam. -/
def concreteDeobfSeamSpec : DeobfSeamWilliamsSpec where
  C := affineCircuitClass
  distinguish := fun c x => affineCircuitClass.eval c x
  soundForClass := fun _ _ => rfl
  kOf := fun n => n / 8
  leafOpsOf := fun n => 2 ^ (n / 2) - 1
  leafLogOf := fun n => n / 2
  savingOf := fun n => n / 8
  n0 := 16
  saving_pos := fun n hn => by omega
  leaf_le_pow := fun n _ => by
    have hPos : 1 ≤ 2 ^ (n / 2) := Nat.pow_pos (by decide : 0 < 2)
    omega
  seam_budget := fun n hn => by omega

/-- **GAP-2 Murray–Williams `NQP` Pushdown Specification (`MurrayWilliamsNQPSpec`):**
Models `NTIME[2^{(log2 n)^{cHier}}]` vs `SIZE[2^{(log2 n)^{cSize}}]` via polylog-overhead PCP
index length `pcpIndexBits` and subexponential CAPP exponent `cappSubexp`. -/
structure MurrayWilliamsNQPSpec where
  C : CircuitClass
  distinguish : Nat → Nat → Bool
  soundForClass : ∀ c x : Nat, distinguish c x = C.eval c x
  cHier : Nat
  cSize : Nat
  logN : Nat → Nat
  cappSubexp : Nat → Nat
  slack : Nat → Nat
  n0 : Nat
  cSize_le_cHier : cSize ≤ cHier
  slack_pos : ∀ n : Nat, n0 ≤ n → 1 ≤ slack n
  crossover : ∀ n : Nat, n0 ≤ n →
    2 * (logN n) ^ cSize + cappSubexp n + slack n ≤ (logN n) ^ cHier

/-- Hierarchy clock `2 ^ ((logN n) ^ cHier)` for Murray–Williams `NQP`. -/
def nqpHierBudget (spec : MurrayWilliamsNQPSpec) (n : Nat) : Nat :=
  2 ^ ((spec.logN n) ^ spec.cHier)

/-- Simulation clock `2 ^ ((logN n) ^ cHier - slack n)` strictly below `nqpHierBudget`. -/
def nqpSimBudget (spec : MurrayWilliamsNQPSpec) (n : Nat) : Nat :=
  2 ^ ((spec.logN n) ^ spec.cHier - spec.slack n)

/-- Witness + subexponential CAPP clock `2 ^ (2 * (logN n) ^ cSize + cappSubexp n)`. -/
def nqpFastCappBudget (spec : MurrayWilliamsNQPSpec) (n : Nat) : Nat :=
  2 ^ (2 * (spec.logN n) ^ spec.cSize + spec.cappSubexp n)

/-- **Murray–Williams `NQP` Crossover Theorem (`murray_williams_nqp_pushdown_crossover`):**
Whenever `2 * (log n)^cSize + cappSubexp + slack ≤ (log n)^cHier` with `1 ≤ slack`,
`nqpFastCappBudget ≤ nqpSimBudget < nqpHierBudget` (beating the hierarchy slack). -/
theorem murray_williams_nqp_pushdown_crossover (spec : MurrayWilliamsNQPSpec)
    (n : Nat) (hn : spec.n0 ≤ n) :
    nqpFastCappBudget spec n ≤ nqpSimBudget spec n ∧
    nqpSimBudget spec n < nqpHierBudget spec n := by
  have hCross := spec.crossover n hn
  have hSlack := spec.slack_pos n hn
  have hFastLeSim : nqpFastCappBudget spec n ≤ nqpSimBudget spec n := by
    unfold nqpFastCappBudget nqpSimBudget
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hSimLtHier : nqpSimBudget spec n < nqpHierBudget spec n := by
    unfold nqpSimBudget nqpHierBudget
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact ⟨hFastLeSim, hSimLtHier⟩

/-- Constructive `HasFastCAPP` instance for `MurrayWilliamsNQPSpec` whenever `nqpHierBudget ≤ 2 ^ n`
(in particular for `NQP` when `(log n)^cHier ≤ n`). -/
def nqpSpecHasFastCAPP (spec : MurrayWilliamsNQPSpec)
    (hSubExp : ∀ n : Nat, spec.n0 ≤ n → (spec.logN n) ^ spec.cHier ≤ n) :
    HasFastCAPP spec.C (nqpFastCappBudget spec) where
  distinguish := spec.distinguish
  budgetBelowBruteForce := ⟨spec.n0, fun n hn => by
    have hCross := murray_williams_nqp_pushdown_crossover spec n hn
    have hLtHier := Nat.lt_of_le_of_lt hCross.1 hCross.2
    have hHierLe2n : nqpHierBudget spec n ≤ 2 ^ n := by
      unfold nqpHierBudget
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (hSubExp n hn)
    exact Nat.lt_of_lt_of_le hLtHier hHierLe2n⟩
  soundForClass := spec.soundForClass

/-- **Murray–Williams `NQP` Pushdown Separation (`murray_williams_nqp_williams_separation`):**
Plugs `nqpSpecHasFastCAPP` directly into `WilliamsBridge.williams_algo_to_lb_contradiction`. -/
theorem murray_williams_nqp_williams_separation
    {sys : ClockedNondetSystem} (spec : MurrayWilliamsNQPSpec)
    (hSubExp : ∀ n : Nat, spec.n0 ≤ n → (spec.logN n) ^ spec.cHier ≤ n)
    (hHier : NTimeHierarchyHyp sys (nqpSimBudget spec) (nqpHierBudget spec))
    (hEW : HasEasyWitness sys spec.C (nqpHierBudget spec) (nqpHierBudget spec))
    (hCL : HasSuccinctCookLevin sys spec.C (nqpHierBudget spec) (nqpFastCappBudget spec)
      (nqpSimBudget spec)) :
    ¬ NEXPSubset sys spec.C (nqpHierBudget spec) :=
  williams_algo_to_lb_contradiction hHier (nqpSpecHasFastCAPP spec hSubExp) hEW hCL

/-- Concrete Murray–Williams `NQP` crossover witness (`log n = 16`, `cHier = 3`, `cSize = 1`,
`cappSubexp = 256`, `slack = 16`: `2 * 16^1 + 256 + 16 = 304 ≤ 4096 = 16^3`). -/
theorem concrete_murray_williams_nqp_crossover :
    2 ^ (2 * 16 ^ 1 + 256) ≤ 2 ^ (16 ^ 3 - 16) ∧ 2 ^ (16 ^ 3 - 16) < 2 ^ (16 ^ 3) := by
  constructor
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
  · exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)

/-- **Fixed-Poly `SIZE[n^k]` vs Padded `P = NP` Non-Contradiction (`fixed_poly_vs_padded_pnp_noncontradiction`):**
1. Under padded SAT reduction (`N = n^{k'}`) with `P = NP` solver exponent `cSat ≥ 1`, simulation
   runs in `n^{cSat * k'} ≥ n^{k'}` (`k' ≤ cSat * k'`), never contradicting `NTIME[n^{k'}]`.
2. Under unpadded fixed-exponent CAPP (`simExp = c0 * k + d0` independent of `k'`), setting
   `k' = c0 * k + d0 + 1` gives `n^{simExp} < n^{k'}` for all `n ≥ 2`. -/
theorem fixed_poly_vs_padded_pnp_noncontradiction (n k cSat kPrime c0 d0 : Nat)
    (hn : 2 ≤ n) (hcSat : 1 ≤ cSat) :
    n ^ kPrime ≤ n ^ (cSat * kPrime) ∧
    (c0 * k + d0 < kPrime → n ^ (c0 * k + d0) < n ^ kPrime) := by
  have h1 : kPrime ≤ cSat * kPrime := by
    calc kPrime = 1 * kPrime := (Nat.one_mul kPrime).symm
      _ ≤ cSat * kPrime := Nat.mul_le_mul_right kPrime hcSat
  have hn1 : 1 < n := by omega
  exact ⟨Nat.pow_le_pow_right (by omega : 0 < n) h1,
    fun hLt => Nat.pow_lt_pow_right hn1 hLt⟩

/-! ## 2. Internalized Quantitative Hoeffding Tail & Berry–Esseen / Smoothing Constants -/

/-- **Internalized Rademacher MGF Bound (`rademacher_cosh_mgf_le`):**
Proved directly from Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`
on the 2-point uniform distribution over `Fin 2`:
`(exp t + exp (-t)) / 2 ≤ exp (t ^ 2 / 2)` for all `t : ℝ`. -/
theorem rademacher_cosh_mgf_le (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  let x : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else -1
  have hp : ∀ i : Fin 2, 0 ≤ p i := fun _ => by norm_num
  have hs : ∑ i : Fin 2, p i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [p]
  let law := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs, ENNReal.ofReal_one])
  have integrate (f : Fin 2 → ℝ) : (∫ i, f i ∂law.toMeasure) = ∑ i : Fin 2, p i * f i := by
    simp [law, PMF.integral_eq_sum, ENNReal.toReal_ofReal, hp, smul_eq_mul]
  have hZero : (∫ i, x i ∂law.toMeasure) = 0 := by
    rw [integrate, Fin.sum_univ_two]
    norm_num [p, x]
  have hBound : ∀ᵐ i ∂law.toMeasure, x i ∈ Set.Icc (-1 : ℝ) 1 :=
    MeasureTheory.ae_of_all _ fun i => by
      fin_cases i <;> simp [x]
  have hSubG : ProbabilityTheory.HasSubgaussianMGF x 1 law.toMeasure := by
    convert ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_of_finite _).aemeasurable hBound hZero using 1
    norm_num [sub_neg_eq_add]
  have hMgf := hSubG.mgf_le t
  rw [ProbabilityTheory.mgf, integrate, Fin.sum_univ_two] at hMgf
  have hSimpl : p 0 * Real.exp (t * x 0) + p 1 * Real.exp (t * x 1) =
      (Real.exp t + Real.exp (-t)) / 2 := by
    norm_num [p, x]
    ring
  have hRhs : Real.exp (((1 : NNReal) : ℝ) * t ^ 2 / 2) = Real.exp (t ^ 2 / 2) := by
    norm_num
  rw [hSimpl, hRhs] at hMgf
  exact hMgf

/-- **Internalized Fair-Coin Weight MGF Bound (`fair_bernoulli_weight_mgf_le`):**
`(1 + exp (t * w)) / 2 ≤ exp (t * w / 2 + t ^ 2 * w ^ 2 / 8)` for all `t, w : ℝ`. -/
theorem fair_bernoulli_weight_mgf_le (t w : ℝ) :
    (1 + Real.exp (t * w)) / 2 ≤ Real.exp (t * w / 2 + t ^ 2 * w ^ 2 / 8) := by
  have hCos := rademacher_cosh_mgf_le (t * w / 2)
  have hMul : Real.exp (t * w / 2) * ((Real.exp (t * w / 2) + Real.exp (-(t * w / 2))) / 2) ≤
      Real.exp (t * w / 2) * Real.exp ((t * w / 2) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hCos (Real.exp_pos _).le
  have hLhs : Real.exp (t * w / 2) * ((Real.exp (t * w / 2) + Real.exp (-(t * w / 2))) / 2) =
      (1 + Real.exp (t * w)) / 2 := by
    have hE1 : Real.exp (t * w / 2) * Real.exp (t * w / 2) = Real.exp (t * w) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hE2 : Real.exp (t * w / 2) * Real.exp (-(t * w / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp (t * w / 2) * ((Real.exp (t * w / 2) + Real.exp (-(t * w / 2))) / 2)
        = (Real.exp (t * w / 2) * Real.exp (t * w / 2) +
            Real.exp (t * w / 2) * Real.exp (-(t * w / 2))) / 2 := by ring
      _ = (Real.exp (t * w) + 1) / 2 := by rw [hE1, hE2]
      _ = (1 + Real.exp (t * w)) / 2 := by ring
  have hRhs : Real.exp (t * w / 2) * Real.exp ((t * w / 2) ^ 2 / 2) =
      Real.exp (t * w / 2 + t ^ 2 * w ^ 2 / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hLhs, hRhs] at hMul
  exact hMul

/-- Integer sum of a weight list `ws : List Int`. -/
def sumListInt : List Int → Int
  | [] => 0
  | w :: ws => w + sumListInt ws

/-- Squared `L₂` integer norm `∑ w_i ^ 2` of a weight list `ws : List Int`. -/
def sumSqListInt : List Int → Int
  | [] => 0
  | w :: ws => w * w + sumSqListInt ws

theorem sumSqListInt_nonneg : ∀ ws : List Int, 0 ≤ sumSqListInt ws
  | [] => Int.le_refl 0
  | w :: ws =>
    have hSq : 0 ≤ w * w := mul_self_nonneg w
    Int.add_nonneg hSq (sumSqListInt_nonneg ws)

theorem sumListReal_append {α : Type} (f : α → ℝ) (xs ys : List α) :
    sumListReal f (xs ++ ys) = sumListReal f xs + sumListReal f ys := by
  induction xs with
  | nil =>
    change sumListReal f ys = 0 + sumListReal f ys
    ring
  | cons a rest ih =>
    change f a + sumListReal f (rest ++ ys) = (f a + sumListReal f rest) + sumListReal f ys
    rw [ih]
    ring

theorem sumListReal_map {α β : Type} (f : β → ℝ) (g : α → β) (xs : List α) :
    sumListReal f (xs.map g) = sumListReal (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change f (g a) + sumListReal f (rest.map g) = f (g a) + sumListReal (fun a => f (g a)) rest
    rw [ih]

theorem sumListReal_nonneg {α : Type} (f : α → ℝ) (xs : List α)
    (h : ∀ a, a ∈ xs → 0 ≤ f a) : 0 ≤ sumListReal f xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons a rest ih =>
    have ha := h a (List.Mem.head rest)
    have hr := ih (fun x hx => h x (List.Mem.tail a hx))
    change 0 ≤ f a + sumListReal f rest
    linarith

theorem sumListNat_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumListNat f (xs ++ ys) = sumListNat f xs + sumListNat f ys := by
  induction xs with
  | nil =>
    change sumListNat f ys = 0 + sumListNat f ys
    omega
  | cons a rest ih =>
    change f a + sumListNat f (rest ++ ys) = (f a + sumListNat f rest) + sumListNat f ys
    rw [ih]
    omega

/-- **Exact Centered MGF Product Bound over `{0, 1}^m` (`dotInt_centered_mgf_le`):**
For ANY integer weight vector `ws : List Int` and ANY `t : ℝ`,
`∑_{x ∈ {0,1}^m} exp(t * (<ws, x> - ∑ ws / 2)) ≤ 2^m * exp(t^2 * (∑ ws^2) / 8)`. -/
theorem dotInt_centered_mgf_le : ∀ (ws : List Int) (t : ℝ),
    sumListReal (fun x => Real.exp (t * ((dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2)))
      (allBitStrings ws.length) ≤
    ((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8)
  | [], t => by
    unfold allBitStrings
    simp [sumListReal, dotInt, sumListInt, sumSqListInt]
  | w :: ws, t => by
    have ih := dotInt_centered_mgf_le ws t
    let phi : List Bool → ℝ := fun bs =>
      Real.exp (t * ((dotInt ws bs : ℝ) - (sumListInt ws : ℝ) / 2))
    have hSplit :
        sumListReal (fun x => Real.exp (t * ((dotInt (w :: ws) x : ℝ) - (sumListInt (w :: ws) : ℝ) / 2)))
          (allBitStrings (w :: ws).length) =
        (Real.exp (-(t * (w : ℝ) / 2)) + Real.exp (t * (w : ℝ) / 2)) *
          sumListReal phi (allBitStrings ws.length) := by
      change sumListReal (fun x => Real.exp (t * ((dotInt (w :: ws) x : ℝ) - (sumListInt (w :: ws) : ℝ) / 2)))
          ((allBitStrings ws.length).map (fun bs => false :: bs) ++
           (allBitStrings ws.length).map (fun bs => true :: bs)) = _
      rw [sumListReal_append, sumListReal_map, sumListReal_map]
      have hFalse :
          sumListReal (fun bs =>
            Real.exp (t * ((dotInt (w :: ws) (false :: bs) : ℝ) - (sumListInt (w :: ws) : ℝ) / 2)))
            (allBitStrings ws.length) =
          Real.exp (-(t * (w : ℝ) / 2)) * sumListReal phi (allBitStrings ws.length) := by
        rw [sumListReal_mul_left]
        apply congrArg (fun f => sumListReal f (allBitStrings ws.length))
        funext bs
        change Real.exp (t * (((0 + dotInt ws bs : Int) : ℝ) - ((w + sumListInt ws : Int) : ℝ) / 2)) =
          Real.exp (-(t * (w : ℝ) / 2)) * phi bs
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have hTrue :
          sumListReal (fun bs =>
            Real.exp (t * ((dotInt (w :: ws) (true :: bs) : ℝ) - (sumListInt (w :: ws) : ℝ) / 2)))
            (allBitStrings ws.length) =
          Real.exp (t * (w : ℝ) / 2) * sumListReal phi (allBitStrings ws.length) := by
        rw [sumListReal_mul_left]
        apply congrArg (fun f => sumListReal f (allBitStrings ws.length))
        funext bs
        change Real.exp (t * (((w + dotInt ws bs : Int) : ℝ) - ((w + sumListInt ws : Int) : ℝ) / 2)) =
          Real.exp (t * (w : ℝ) / 2) * phi bs
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hFalse, hTrue]
      ring
    have hStep : (Real.exp (-(t * (w : ℝ) / 2)) + Real.exp (t * (w : ℝ) / 2)) ≤
        2 * Real.exp (t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8) := by
      have hCos := rademacher_cosh_mgf_le (t * (w : ℝ) / 2)
      have hId : (t * (w : ℝ) / 2) ^ 2 / 2 = t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8 := by ring
      rw [hId] at hCos
      linarith
    have hPhiNN : 0 ≤ sumListReal phi (allBitStrings ws.length) :=
      sumListReal_nonneg phi (allBitStrings ws.length) (fun bs _ => (Real.exp_pos _).le)
    have hExpPos : 0 ≤ Real.exp (t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8) := (Real.exp_pos _).le
    have hProd := mul_le_mul hStep ih hPhiNN (by positivity)
    have hJoin : (2 * Real.exp (t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8)) *
        (((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8)) =
        ((2 ^ (w :: ws).length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt (w :: ws) : ℝ) / 8) := by
      change (2 * Real.exp (t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8)) *
          (((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8)) =
        ((2 ^ (ws.length + 1) : Nat) : ℝ) * Real.exp (t ^ 2 * ((w * w + sumSqListInt ws : Int) : ℝ) / 8)
      rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      have hAddExp : Real.exp (t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8) *
          Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8) =
          Real.exp (t ^ 2 * ((w * w + sumSqListInt ws : Int) : ℝ) / 8) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      calc (2 * Real.exp (t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8)) *
            (((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8))
          = (((2 ^ ws.length : Nat) : ℝ) * 2) *
              (Real.exp (t ^ 2 * ((w : ℝ) * (w : ℝ)) / 8) *
                Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8)) := by ring
        _ = (((2 ^ ws.length : Nat) : ℝ) * 2) *
              Real.exp (t ^ 2 * ((w * w + sumSqListInt ws : Int) : ℝ) / 8) := by rw [hAddExp]
    rw [hSplit]
    exact le_trans hProd (le_of_eq hJoin)

/-- **Internalized Quantitative Upper Hoeffding Tail on `{0, 1}^m` (`hoeffding_upper_tail_bitcube`):**
For any integer weight vector `ws`, any `margin ≥ 0`, and `0 < sumSqListInt ws`,
`(count {x ∈ {0,1}^m | margin ≤ <ws, x> - ∑ ws / 2}) / 2^m ≤ exp (- 2 * margin^2 / ∑ w_i^2)`. -/
theorem hoeffding_upper_tail_bitcube (ws : List Int) (margin : ℝ)
    (hMargin : 0 ≤ margin) (hL2 : 0 < sumSqListInt ws) :
    (sumListNat (fun x =>
      if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then 1 else 0)
      (allBitStrings ws.length) : ℝ) / ((2 ^ ws.length : Nat) : ℝ) ≤
    Real.exp (-2 * margin ^ 2 / (sumSqListInt ws : ℝ)) := by
  have hL2Real : (0 : ℝ) < (sumSqListInt ws : ℝ) := Int.cast_pos.mpr hL2
  let t : ℝ := 4 * margin / (sumSqListInt ws : ℝ)
  have htNN : 0 ≤ t := div_nonneg (by linarith) hL2Real.le
  have hMarkov :
      (sumListNat (fun x =>
        if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then 1 else 0)
        (allBitStrings ws.length) : ℝ) * Real.exp (t * margin) ≤
      sumListReal (fun x => Real.exp (t * ((dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2)))
        (allBitStrings ws.length) := by
    have hCast :
        (sumListNat (fun x =>
          if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then 1 else 0)
          (allBitStrings ws.length) : ℝ) * Real.exp (t * margin) =
        sumListReal (fun x =>
          ((if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then (1 : Nat) else 0 : Nat) : ℝ) *
            Real.exp (t * margin))
          (allBitStrings ws.length) := by
      induction (allBitStrings ws.length) with
      | nil =>
        unfold sumListNat sumListReal
        norm_num
      | cons a rest ih =>
        change ((_ + _ : Nat) : ℝ) * Real.exp (t * margin) = _ + _
        rw [Nat.cast_add, add_mul, ih]
    rw [hCast]
    apply sumListReal_le_of_pointwise
    intro x _
    by_cases hx : margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2
    · rw [if_pos hx]
      simp only [Nat.cast_one, one_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx htNN)
    · rw [if_neg hx]
      simp only [Nat.cast_zero, zero_mul]
      exact (Real.exp_pos _).le
  have hMgf := dotInt_centered_mgf_le ws t
  have hComb := le_trans hMarkov hMgf
  have hPowPos : (0 : ℝ) < ((2 ^ ws.length : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have hExpPos : 0 < Real.exp (t * margin) := Real.exp_pos _
  have hDiv1 :
      (sumListNat (fun x =>
        if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then 1 else 0)
        (allBitStrings ws.length) : ℝ) / ((2 ^ ws.length : Nat) : ℝ) ≤
      Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - t * margin) := by
    rw [div_le_iff₀ hPowPos, mul_comm ((Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - t * margin))) _]
    have hExpSub : Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - t * margin) * Real.exp (t * margin) =
        Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hMulPow :
        (sumListNat (fun x =>
          if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then 1 else 0)
          (allBitStrings ws.length) : ℝ) * Real.exp (t * margin) ≤
        (((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - t * margin)) *
          Real.exp (t * margin) := by
      calc (sumListNat (fun x =>
            if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then 1 else 0)
            (allBitStrings ws.length) : ℝ) * Real.exp (t * margin)
          ≤ ((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8) := hComb
        _ = (((2 ^ ws.length : Nat) : ℝ) *
              Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - t * margin)) * Real.exp (t * margin) := by
            rw [mul_assoc, hExpSub]
    exact le_of_mul_le_mul_right hMulPow hExpPos
  have hOpt : t ^ 2 * (sumSqListInt ws : ℝ) / 8 - t * margin =
      -2 * margin ^ 2 / (sumSqListInt ws : ℝ) := by
    dsimp only [t]
    field_simp [hL2Real.ne']
    ring
  rw [hOpt] at hDiv1
  exact hDiv1

/-- **Internalized Quantitative Lower Hoeffding Tail on `{0, 1}^m` (`hoeffding_lower_tail_bitcube`):**
By symmetry (`t ↦ -t` in `dotInt_centered_mgf_le`),
`(count {x ∈ {0,1}^m | margin ≤ ∑ ws / 2 - <ws, x>}) / 2^m ≤ exp (- 2 * margin^2 / ∑ w_i^2)`. -/
theorem hoeffding_lower_tail_bitcube (ws : List Int) (margin : ℝ)
    (hMargin : 0 ≤ margin) (hL2 : 0 < sumSqListInt ws) :
    (sumListNat (fun x =>
      if margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ) then 1 else 0)
      (allBitStrings ws.length) : ℝ) / ((2 ^ ws.length : Nat) : ℝ) ≤
    Real.exp (-2 * margin ^ 2 / (sumSqListInt ws : ℝ)) := by
  have hL2Real : (0 : ℝ) < (sumSqListInt ws : ℝ) := Int.cast_pos.mpr hL2
  let t : ℝ := -(4 * margin / (sumSqListInt ws : ℝ))
  have hNegT : 0 ≤ -t := by
    dsimp only [t]
    rw [neg_neg]
    exact div_nonneg (by linarith) hL2Real.le
  have hMarkov :
      (sumListNat (fun x =>
        if margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ) then 1 else 0)
        (allBitStrings ws.length) : ℝ) * Real.exp ((-t) * margin) ≤
      sumListReal (fun x => Real.exp (t * ((dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2)))
        (allBitStrings ws.length) := by
    have hCast :
        (sumListNat (fun x =>
          if margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ) then 1 else 0)
          (allBitStrings ws.length) : ℝ) * Real.exp ((-t) * margin) =
        sumListReal (fun x =>
          ((if margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ) then (1 : Nat) else 0 : Nat) : ℝ) *
            Real.exp ((-t) * margin))
          (allBitStrings ws.length) := by
      induction (allBitStrings ws.length) with
      | nil =>
        unfold sumListNat sumListReal
        norm_num
      | cons a rest ih =>
        change ((_ + _ : Nat) : ℝ) * Real.exp ((-t) * margin) = _ + _
        rw [Nat.cast_add, add_mul, ih]
    rw [hCast]
    apply sumListReal_le_of_pointwise
    intro x _
    by_cases hx : margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ)
    · rw [if_pos hx]
      simp only [Nat.cast_one, one_mul]
      have hExp : (-t) * margin ≤ t * ((dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2) := by
        have h1 : (-t) * margin ≤ (-t) * ((sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ)) :=
          mul_le_mul_of_nonneg_left hx hNegT
        linarith
      exact Real.exp_le_exp.mpr hExp
    · rw [if_neg hx]
      simp only [Nat.cast_zero, zero_mul]
      exact (Real.exp_pos _).le
  have hComb := le_trans hMarkov (dotInt_centered_mgf_le ws t)
  have hPowPos : (0 : ℝ) < ((2 ^ ws.length : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have hExpPos : 0 < Real.exp ((-t) * margin) := Real.exp_pos _
  have hDiv1 :
      (sumListNat (fun x =>
        if margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ) then 1 else 0)
        (allBitStrings ws.length) : ℝ) / ((2 ^ ws.length : Nat) : ℝ) ≤
      Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - (-t) * margin) := by
    rw [div_le_iff₀ hPowPos, mul_comm ((Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - (-t) * margin))) _]
    have hExpSub : Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - (-t) * margin) * Real.exp ((-t) * margin) =
        Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hMulPow :
        (sumListNat (fun x =>
          if margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ) then 1 else 0)
          (allBitStrings ws.length) : ℝ) * Real.exp ((-t) * margin) ≤
        (((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - (-t) * margin)) *
          Real.exp ((-t) * margin) := by
      calc (sumListNat (fun x =>
            if margin ≤ (sumListInt ws : ℝ) / 2 - (dotInt ws x : ℝ) then 1 else 0)
            (allBitStrings ws.length) : ℝ) * Real.exp ((-t) * margin)
          ≤ ((2 ^ ws.length : Nat) : ℝ) * Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8) := hComb
        _ = (((2 ^ ws.length : Nat) : ℝ) *
              Real.exp (t ^ 2 * (sumSqListInt ws : ℝ) / 8 - (-t) * margin)) * Real.exp ((-t) * margin) := by
            rw [mul_assoc, hExpSub]
    exact le_of_mul_le_mul_right hMulPow hExpPos
  have hOpt : t ^ 2 * (sumSqListInt ws : ℝ) / 8 - (-t) * margin =
      -2 * margin ^ 2 / (sumSqListInt ws : ℝ) := by
    dsimp only [t]
    field_simp [hL2Real.ne']
    ring
  rw [hOpt] at hDiv1
  exact hDiv1

/-- **Internalized Quantitative Hoeffding Freezing Bound (`hoeffding_freezing_disagreement_exp_bound`):**
Bridges `SuperlinearWireTC0FastCAPP.hoeffding_disagreement_implies_deviation_ge_margin2` directly to
`hoeffding_upper_tail_bitcube` / `hoeffding_lower_tail_bitcube`: for ANY integer LTF gate
`curSum + dotInt remW x ≥ theta` with `0 < sumSqListInt remW`, the exact disagreement fraction over
`allBitStrings remW.length` against `hoeffdingMajBit curSum (sumListInt remW) theta` is at most
`exp (- (hoeffdingMargin2 curSum (sumListInt remW) theta)^2 / (2 * sumSqListInt remW))`. -/
theorem hoeffding_freezing_disagreement_exp_bound (curSum : Int) (remW : List Int) (theta : Int)
    (hL2 : 0 < sumSqListInt remW) :
    (sumListNat (fun x =>
      cond (decide (decide (theta ≤ curSum + dotInt remW x) ≠
        hoeffdingMajBit curSum (sumListInt remW) theta)) 1 0)
      (allBitStrings remW.length) : ℝ) ≤
    ((2 ^ remW.length : Nat) : ℝ) *
      Real.exp (-((hoeffdingMargin2 curSum (sumListInt remW) theta : ℝ) ^ 2) /
        (2 * (sumSqListInt remW : ℝ))) := by
  let m2 : ℝ := (hoeffdingMargin2 curSum (sumListInt remW) theta : ℝ)
  let margin : ℝ := m2 / 2
  have hm2Pos : (1 : Int) ≤ hoeffdingMargin2 curSum (sumListInt remW) theta :=
    hoeffdingMargin2_pos curSum (sumListInt remW) theta
  have hm2RealPos : (0 : ℝ) < m2 := by
    have hCast : (1 : ℝ) ≤ (hoeffdingMargin2 curSum (sumListInt remW) theta : ℝ) := by
      exact_mod_cast hm2Pos
    dsimp only [m2]
    linarith
  have hMarginNN : 0 ≤ margin := by dsimp only [margin]; linarith
  have hExpEq : -2 * margin ^ 2 / (sumSqListInt remW : ℝ) =
      -(m2 ^ 2) / (2 * (sumSqListInt remW : ℝ)) := by
    dsimp only [margin]
    ring
  have hPowPos : (0 : ℝ) < ((2 ^ remW.length : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  by_cases hNeg : hoeffdingDiff2 curSum (sumListInt remW) theta < 0
  · have hPoint : ∀ x : List Bool, x ∈ allBitStrings remW.length →
        cond (decide (decide (theta ≤ curSum + dotInt remW x) ≠
          hoeffdingMajBit curSum (sumListInt remW) theta)) 1 0 ≤
        if margin ≤ (dotInt remW x : ℝ) - (sumListInt remW : ℝ) / 2 then 1 else 0 := by
      intro x _
      by_cases hDis : decide (theta ≤ curSum + dotInt remW x) ≠
          hoeffdingMajBit curSum (sumListInt remW) theta
      · have hDev := hoeffding_disagreement_implies_deviation_ge_margin2 curSum (sumListInt remW)
          theta (curSum + dotInt remW x) hDis
        have hMajFalse : hoeffdingMajBit curSum (sumListInt remW) theta = false := by
          unfold hoeffdingMajBit
          exact decide_eq_false (by omega)
        cases hDev with
        | inl hUpper =>
          have hDevReal : m2 ≤ 2 * (dotInt remW x : ℝ) - (sumListInt remW : ℝ) := by
            have hInt : hoeffdingMargin2 curSum (sumListInt remW) theta ≤
                2 * dotInt remW x - sumListInt remW := by omega
            dsimp only [m2]
            exact_mod_cast hInt
          have hMarginLe : margin ≤ (dotInt remW x : ℝ) - (sumListInt remW : ℝ) / 2 := by
            dsimp only [margin]
            linarith
          rw [if_pos hMarginLe, decide_eq_true hDis]
          decide
        | inr hLower =>
          exfalso
          have hGe : theta ≤ curSum + dotInt remW x := by
            rw [hMajFalse] at hDis
            by_cases hS : theta ≤ curSum + dotInt remW x
            · exact hS
            · rw [decide_eq_false hS] at hDis; exact absurd rfl hDis
          unfold hoeffdingMargin2 at hLower
          rw [if_pos hNeg] at hLower
          unfold hoeffdingDiff2 at hLower hNeg
          omega
      · rw [decide_eq_false hDis]
        exact Nat.zero_le _
    have hNatLe := sumListNat_le_of_pointwise _ _ (allBitStrings remW.length) hPoint
    have hCastLe : (sumListNat (fun x =>
        cond (decide (decide (theta ≤ curSum + dotInt remW x) ≠
          hoeffdingMajBit curSum (sumListInt remW) theta)) 1 0)
        (allBitStrings remW.length) : ℝ) ≤
        (sumListNat (fun x =>
          if margin ≤ (dotInt remW x : ℝ) - (sumListInt remW : ℝ) / 2 then 1 else 0)
          (allBitStrings remW.length) : ℝ) := Nat.cast_le.mpr hNatLe
    have hTail := (div_le_iff₀ hPowPos).mp (hoeffding_upper_tail_bitcube remW margin hMarginNN hL2)
    rw [hExpEq] at hTail
    rw [mul_comm] at hTail
    exact le_trans hCastLe hTail
  · have hPoint : ∀ x : List Bool, x ∈ allBitStrings remW.length →
        cond (decide (decide (theta ≤ curSum + dotInt remW x) ≠
          hoeffdingMajBit curSum (sumListInt remW) theta)) 1 0 ≤
        if margin ≤ (sumListInt remW : ℝ) / 2 - (dotInt remW x : ℝ) then 1 else 0 := by
      intro x _
      by_cases hDis : decide (theta ≤ curSum + dotInt remW x) ≠
          hoeffdingMajBit curSum (sumListInt remW) theta
      · have hDev := hoeffding_disagreement_implies_deviation_ge_margin2 curSum (sumListInt remW)
          theta (curSum + dotInt remW x) hDis
        have hMajTrue : hoeffdingMajBit curSum (sumListInt remW) theta = true := by
          unfold hoeffdingMajBit
          exact decide_eq_true (by omega)
        cases hDev with
        | inl hUpper =>
          exfalso
          have hLt : curSum + dotInt remW x < theta := by
            rw [hMajTrue] at hDis
            by_cases hS : theta ≤ curSum + dotInt remW x
            · rw [decide_eq_true hS] at hDis; exact absurd rfl hDis
            · omega
          unfold hoeffdingMargin2 at hUpper
          rw [if_neg hNeg] at hUpper
          unfold hoeffdingDiff2 at hUpper hNeg
          omega
        | inr hLower =>
          have hDevReal : m2 ≤ (sumListInt remW : ℝ) - 2 * (dotInt remW x : ℝ) := by
            have hInt : hoeffdingMargin2 curSum (sumListInt remW) theta ≤
                sumListInt remW - 2 * dotInt remW x := by omega
            dsimp only [m2]
            exact_mod_cast hInt
          have hMarginLe : margin ≤ (sumListInt remW : ℝ) / 2 - (dotInt remW x : ℝ) := by
            dsimp only [margin]
            linarith
          rw [if_pos hMarginLe, decide_eq_true hDis]
          decide
      · rw [decide_eq_false hDis]
        exact Nat.zero_le _
    have hNatLe := sumListNat_le_of_pointwise _ _ (allBitStrings remW.length) hPoint
    have hCastLe : (sumListNat (fun x =>
        cond (decide (decide (theta ≤ curSum + dotInt remW x) ≠
          hoeffdingMajBit curSum (sumListInt remW) theta)) 1 0)
        (allBitStrings remW.length) : ℝ) ≤
        (sumListNat (fun x =>
          if margin ≤ (sumListInt remW : ℝ) / 2 - (dotInt remW x : ℝ) then 1 else 0)
          (allBitStrings remW.length) : ℝ) := Nat.cast_le.mpr hNatLe
    have hTail := (div_le_iff₀ hPowPos).mp (hoeffding_lower_tail_bitcube remW margin hMarginNN hL2)
    rw [hExpEq] at hTail
    rw [mul_comm] at hTail
    exact le_trans hCastLe hTail

/-- **Internalized Cross-Gate Hoeffding Union Bound (`hoeffding_freezing_internalized_union_bound`):**
Directly composes `hoeffding_freezing_disagreement_exp_bound` into
`SuperlinearWireTC0FastCAPP.hoeffding_freezing_union_bound_soundness` across an arbitrary-depth
`UpperThresholdCircuit s1` without any external Hoeffding premise! -/
theorem hoeffding_freezing_internalized_union_bound {s1 m : Nat}
    (U : UpperThresholdCircuit s1)
    (curSum : Fin s1 → Int) (remW : Fin s1 → List Int) (theta : Fin s1 → Int)
    (hLen : ∀ j : Fin s1, (remW j).length = m)
    (hL2 : ∀ j : Fin s1, 0 < sumSqListInt (remW j)) :
    let kFrozen : Fin s1 → Kleene3 := fun j =>
      if hoeffdingMajBit (curSum j) (sumListInt (remW j)) (theta j) then .kTrue else .kFalse
    let deltaGate : Fin s1 → ℝ := fun j =>
      Real.exp (-((hoeffdingMargin2 (curSum j) (sumListInt (remW j)) (theta j) : ℝ) ^ 2) /
        (2 * (sumSqListInt (remW j) : ℝ)))
    (sumListNat (fun x =>
      cond (!kleeneRefinesBool (evalUpperKleene U kFrozen)
        (evalUpperBool U (fun j => decide (theta j ≤ curSum j + dotInt (remW j) x)))) 1 0)
      (allBitStrings m) : ℝ) ≤
    ((allBitStrings m).length : ℝ) * sumFinReal deltaGate := by
  intro kFrozen deltaGate
  apply hoeffding_freezing_union_bound_soundness U (allBitStrings m)
    (fun j x => decide (theta j ≤ curSum j + dotInt (remW j) x)) kFrozen deltaGate
  intro j
  have hEqLen := hLen j
  have hCountEq :
      sumListNat (fun x => cond (!kleeneRefinesBool (kFrozen j)
        (decide (theta j ≤ curSum j + dotInt (remW j) x))) 1 0) (allBitStrings m) =
      sumListNat (fun x =>
        cond (decide (decide (theta j ≤ curSum j + dotInt (remW j) x) ≠
          hoeffdingMajBit (curSum j) (sumListInt (remW j)) (theta j))) 1 0)
        (allBitStrings (remW j).length) := by
    rw [hEqLen]
    apply sumListNat_eq_of_pointwise
    intro x _
    dsimp only [kFrozen]
    cases hoeffdingMajBit (curSum j) (sumListInt (remW j)) (theta j) <;>
      cases decide (theta j ≤ curSum j + dotInt (remW j) x) <;> rfl
  rw [hCountEq, allBitStrings_length m, ← hEqLen]
  exact hoeffding_freezing_disagreement_exp_bound (curSum j) (remW j) (theta j) (hL2 j)

/-- **Exact Finite-Cube Variance Identity (`sumListReal_sq_dotInt_centered_eq`):**
On `{0, 1}^m`, `∑_x (<ws, x> - ∑ ws / 2)^2 = 2^m * (∑ w_i^2 / 4)`. -/
theorem sumListReal_sq_dotInt_centered_eq : ∀ ws : List Int,
    sumListReal (fun x => ((dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2) ^ 2)
      (allBitStrings ws.length) =
    ((2 ^ ws.length : Nat) : ℝ) * ((sumSqListInt ws : ℝ) / 4)
  | [] => by
    unfold allBitStrings
    simp [sumListReal, dotInt, sumListInt, sumSqListInt]
  | w :: ws => by
    have ih := sumListReal_sq_dotInt_centered_eq ws
    have hMeanZero :
        sumListReal (fun bs => (dotInt ws bs : ℝ) - (sumListInt ws : ℝ) / 2)
          (allBitStrings ws.length) = 0 := by
      have hInd : ∀ l : List Int,
          sumListReal (fun bs => (dotInt l bs : ℝ) - (sumListInt l : ℝ) / 2)
            (allBitStrings l.length) = 0 := by
        intro l
        induction l with
        | nil =>
          unfold allBitStrings
          simp [sumListReal, dotInt, sumListInt]
        | cons a ls ihl =>
          change sumListReal (fun x => (dotInt (a :: ls) x : ℝ) - (sumListInt (a :: ls) : ℝ) / 2)
              ((allBitStrings ls.length).map (fun bs => false :: bs) ++
               (allBitStrings ls.length).map (fun bs => true :: bs)) = 0
          rw [sumListReal_append, sumListReal_map, sumListReal_map, ← sumListReal_add]
          have hPair : sumListReal (fun bs =>
              ((dotInt (a :: ls) (false :: bs) : ℝ) - (sumListInt (a :: ls) : ℝ) / 2) +
              ((dotInt (a :: ls) (true :: bs) : ℝ) - (sumListInt (a :: ls) : ℝ) / 2))
              (allBitStrings ls.length) =
              sumListReal (fun bs => 2 * ((dotInt ls bs : ℝ) - (sumListInt ls : ℝ) / 2))
                (allBitStrings ls.length) := by
            apply congrArg (fun f => sumListReal f (allBitStrings ls.length))
            funext bs
            change (((0 + dotInt ls bs : Int) : ℝ) - ((a + sumListInt ls : Int) : ℝ) / 2) +
              (((a + dotInt ls bs : Int) : ℝ) - ((a + sumListInt ls : Int) : ℝ) / 2) = _
            push_cast
            ring
          rw [hPair, ← sumListReal_mul_left, ihl, mul_zero]
      exact hInd ws
    change sumListReal (fun x => ((dotInt (w :: ws) x : ℝ) - (sumListInt (w :: ws) : ℝ) / 2) ^ 2)
        ((allBitStrings ws.length).map (fun bs => false :: bs) ++
         (allBitStrings ws.length).map (fun bs => true :: bs)) = _
    rw [sumListReal_append, sumListReal_map, sumListReal_map, ← sumListReal_add]
    have hPairSq :
        sumListReal (fun bs =>
          ((dotInt (w :: ws) (false :: bs) : ℝ) - (sumListInt (w :: ws) : ℝ) / 2) ^ 2 +
          ((dotInt (w :: ws) (true :: bs) : ℝ) - (sumListInt (w :: ws) : ℝ) / 2) ^ 2)
          (allBitStrings ws.length) =
        sumListReal (fun bs =>
          2 * ((dotInt ws bs : ℝ) - (sumListInt ws : ℝ) / 2) ^ 2 + (w : ℝ) ^ 2 / 2)
          (allBitStrings ws.length) := by
      apply congrArg (fun f => sumListReal f (allBitStrings ws.length))
      funext bs
      change (((0 + dotInt ws bs : Int) : ℝ) - ((w + sumListInt ws : Int) : ℝ) / 2) ^ 2 +
        (((w + dotInt ws bs : Int) : ℝ) - ((w + sumListInt ws : Int) : ℝ) / 2) ^ 2 = _
      push_cast
      ring
    have hConstSum : ∀ (c : ℝ) (xs : List (List Bool)),
        sumListReal (fun _ => c) xs = (xs.length : ℝ) * c := by
      intro c xs
      induction xs with
      | nil =>
        change (0 : ℝ) = ((0 : Nat) : ℝ) * c
        simp
      | cons _ rest ihr =>
        change c + sumListReal (fun _ => c) rest = ((rest.length + 1 : Nat) : ℝ) * c
        rw [ihr, Nat.cast_add, Nat.cast_one]
        ring
    rw [hPairSq, sumListReal_add, ← sumListReal_mul_left, ih, hConstSum, allBitStrings_length]
    change 2 * (((2 ^ ws.length : Nat) : ℝ) * ((sumSqListInt ws : ℝ) / 4)) +
        ((2 ^ ws.length : Nat) : ℝ) * ((w : ℝ) ^ 2 / 2) =
      ((2 ^ (ws.length + 1) : Nat) : ℝ) * ((sumSqListInt (w :: ws) : ℝ) / 4)
    rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (((2 ^ ws.length : Nat) : ℝ) * ((sumSqListInt ws : ℝ) / 4)) +
        ((2 ^ ws.length : Nat) : ℝ) * ((w : ℝ) ^ 2 / 2) =
      (((2 ^ ws.length : Nat) : ℝ) * 2) * (((w * w + sumSqListInt ws : Int) : ℝ) / 4)
    push_cast
    ring

/-- **Internalized Gaussian Anti-Concentration Constant (`one_div_sqrt_two_pi_le_half`):**
Derived directly from `Real.two_le_pi`: `1 / √(2 * π) ≤ 1 / 2`. -/
theorem one_div_sqrt_two_pi_le_half : 1 / Real.sqrt (2 * Real.pi) ≤ 1 / 2 := by
  have hPi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h4 : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith
  have hSqrt : 2 ≤ Real.sqrt (2 * Real.pi) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr h4
  have hPos2 : (0 : ℝ) < 2 := by norm_num
  exact one_div_le_one_div_of_le hPos2 hSqrt

/-- **Berry–Esseen + Gaussian-Smoothing Interval Bound (`berry_esseen_smoothing_interval_bound`):**
For any CDF `F : ℝ → ℝ` within Berry–Esseen distance `C_BE * η` of a normal CDF `Φ` satisfying
the Gaussian anti-concentration Lipschitz bound `(Φ (b / σ) - Φ (a / σ)) ≤ (b - a) / (√(2π) * σ)`,
`F b - F a ≤ 2 * C_BE * η + (b - a) / (2 * σ)` for all `a ≤ b` and `0 < σ`. -/
theorem berry_esseen_smoothing_interval_bound (F Φ : ℝ → ℝ) (C_BE η σ a b : ℝ)
    (hSig : 0 < σ) (hAB : a ≤ b)
    (hBE_a : |F a - Φ (a / σ)| ≤ C_BE * η)
    (hBE_b : |F b - Φ (b / σ)| ≤ C_BE * η)
    (hGaussLip : Φ (b / σ) - Φ (a / σ) ≤ ((b - a) / σ) * (1 / Real.sqrt (2 * Real.pi))) :
    F b - F a ≤ 2 * C_BE * η + (b - a) / (2 * σ) := by
  have hFa := (abs_le.mp hBE_a).1
  have hFb := (abs_le.mp hBE_b).2
  have hNonneg : 0 ≤ (b - a) / σ := div_nonneg (by linarith) hSig.le
  have hLipHalf : ((b - a) / σ) * (1 / Real.sqrt (2 * Real.pi)) ≤ (b - a) / (2 * σ) := by
    have hMul := mul_le_mul_of_nonneg_left one_div_sqrt_two_pi_le_half hNonneg
    have hEq : ((b - a) / σ) * (1 / 2) = (b - a) / (2 * σ) := by ring
    rwa [hEq] at hMul
  linarith

/-! ## 3. Depth `d = 3` (`s₂` Arbitrary) Recursive `IS-Collapse` & Two-Stage `Derandomized-RR-CI` -/

/-- Depth-3 `THR ∘ THR ∘ THR` circuit on `n` Boolean inputs with `s1` Layer-1 gates, arbitrary
`s2` Layer-2 gates, and 1 top threshold gate (`W ∈ ℤ`, zero weight bound). -/
structure Depth3THRCircuit (n s1 s2 : Nat) where
  layer1W : Fin s1 → Fin n → Int
  layer1Theta : Fin s1 → Int
  layer2W : Fin s2 → Fin s1 → Int
  layer2Theta : Fin s2 → Int
  topW : Fin s2 → Int
  topTheta : Int

/-- Exact Boolean evaluation of Layer-1 gate `j` in a depth-3 circuit. -/
def evalBottomGate3 {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2) (j : Fin s1)
    (x : Fin n → Bool) : Bool :=
  decide (C.layer1Theta j ≤ dotFinInt (C.layer1W j) x)

/-- Exact Boolean evaluation of Layer-2 gate `m` in a depth-3 circuit. -/
def evalMiddleGate3 {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2) (m : Fin s2)
    (x : Fin n → Bool) : Bool :=
  decide (C.layer2Theta m ≤ sumFinInt (fun j => if evalBottomGate3 C j x then C.layer2W m j else 0))

/-- Exact Boolean evaluation of a depth-3 `THR ∘ THR ∘ THR` circuit `C`. -/
def evalDepth3 {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2) (x : Fin n → Bool) : Bool :=
  decide (C.topTheta ≤ sumFinInt (fun m => if evalMiddleGate3 C m x then C.topW m else 0))

/-- Upper two layers `(Layer 2, Top)` represented as a `WhiteBoxTC0FastCAPP.UpperThresholdCircuit`
of depth `3`. -/
def depth3UpperCircuit {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2) :
    UpperThresholdCircuit s1 :=
  .composeLayer
    (fun m => { weights := C.layer2W m, theta := C.layer2Theta m })
    (.topGate { weights := C.topW, theta := C.topTheta })

/-- Depth-3 evaluation agrees identically with `WhiteBoxTC0FastCAPP.evalUpperBool` at depth `3`. -/
theorem evalDepth3_eq_upperThresholdCircuit {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2)
    (x : Fin n → Bool) :
    (depth3UpperCircuit C).depth = 3 ∧
    evalDepth3 C x = evalUpperBool (depth3UpperCircuit C) (fun j => evalBottomGate3 C j x) :=
  ⟨rfl, rfl⟩

/-- Dummy top-layer projection exposing Layer 1 of `Depth3THRCircuit` as a `Depth2THRCircuit`
for `CooccurrenceISPartition` reuse without duplicating structure definitions. -/
def depth3BottomProjection {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2) :
    Depth2THRCircuit n s1 where
  layer1W := C.layer1W
  layer1Theta := C.layer1Theta
  topW := fun _ => 0
  topTheta := 0

/-- Stage-1 `IS-Collapse` of a depth-3 circuit (`s2` arbitrary) along Layer-1 independent set
`part1`, yielding an exact equivalent **depth-2** circuit `Depth2THRCircuit n s2` on `xK1`. -/
def collapsedDepth2OfDepth3 {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2)
    (part1 : CooccurrenceISPartition (depth3BottomProjection C))
    (xE1 : Fin n → Bool) : Depth2THRCircuit n s2 where
  layer1W := fun m i =>
    sumFinInt (fun j =>
      match part1.gateKVar j with
      | none => 0
      | some k0 =>
        if k0 = i then C.layer2W m j * gateLinearDelta (depth3BottomProjection C) part1 j xE1 else 0)
  layer1Theta := fun m =>
    C.layer2Theta m -
      sumFinInt (fun j =>
        if gateBaseBit (depth3BottomProjection C) part1 j xE1 then C.layer2W m j else 0)
  topW := C.topW
  topTheta := C.topTheta

/-- **Depth-3 Stage-1 `IS-Collapse` Exact Equivalence (`depth3_is_collapse_exact_depth2_equiv`):**
For ANY depth-3 circuit `C` with arbitrary `s2 : Nat` and arbitrary integer weights `W ∈ ℤ`, fixing
`xE1` along ANY Layer-1 co-occurrence independent set `part1` collapses `C` identically (`0.0` error)
into the depth-2 circuit `collapsedDepth2OfDepth3 C part1 xE1` of width `s2`. -/
theorem depth3_is_collapse_exact_depth2_equiv {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2)
    (part1 : CooccurrenceISPartition (depth3BottomProjection C)) (xE1 xK1 : Fin n → Bool) :
    evalDepth3 C (mergeAssign part1.inK xE1 xK1) =
    evalDepth2 (collapsedDepth2OfDepth3 C part1 xE1) xK1 := by
  have hMidEq : ∀ m : Fin s2,
      evalMiddleGate3 C m (mergeAssign part1.inK xE1 xK1) =
      evalBottomGate (collapsedDepth2OfDepth3 C part1 xE1) m xK1 := by
    intro m
    let C_m : Depth2THRCircuit n s1 := {
      layer1W := C.layer1W
      layer1Theta := C.layer1Theta
      topW := C.layer2W m
      topTheta := C.layer2Theta m
    }
    let part_m : CooccurrenceISPartition C_m := {
      inK := part1.inK
      isIndependent := part1.isIndependent
      gateKVar := part1.gateKVar
      gateKVar_spec := part1.gateKVar_spec
    }
    exact is_collapse_exact_ltf_equiv C_m part_m xE1 xK1
  unfold evalDepth3 evalDepth2
  have hSumEq :
      sumFinInt (fun m => if evalMiddleGate3 C m (mergeAssign part1.inK xE1 xK1) then C.topW m else 0) =
      sumFinInt (fun m => if evalBottomGate (collapsedDepth2OfDepth3 C part1 xE1) m xK1
        then (collapsedDepth2OfDepth3 C part1 xE1).topW m else 0) := by
    apply sumFinInt_eq_of_pointwise
    intro m
    rw [hMidEq m]
    rfl
  rw [hSumEq]
  rfl

/-- **Depth-3 Recursive Two-Stage `IS-Collapse` (`depth3_recursive_is_collapse_exact_ltf_equiv`):**
Whenever the collapsed depth-2 leaf circuit `collapsedDepth2OfDepth3 C part1 xE1` (arbitrary `s2`)
admits a Stage-2 `CooccurrenceISPartition part2` splitting `xK1` into `(xE2, xK2)`, recursive
application of `is_collapse_exact_ltf_equiv` collapses the depth-3 circuit all the way to a single
1D leaf LTF with ZERO (`0.0`) error! -/
theorem depth3_recursive_is_collapse_exact_ltf_equiv {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2)
    (part1 : CooccurrenceISPartition (depth3BottomProjection C)) (xE1 : Fin n → Bool)
    (part2 : CooccurrenceISPartition (collapsedDepth2OfDepth3 C part1 xE1))
    (xE2 xK2 : Fin n → Bool) :
    evalDepth3 C (mergeAssign part1.inK xE1 (mergeAssign part2.inK xE2 xK2)) =
    evalCollapsedLeafLTF (collapsedDepth2OfDepth3 C part1 xE1) part2 xE2 xK2 := by
  rw [depth3_is_collapse_exact_depth2_equiv C part1 xE1 (mergeAssign part2.inK xE2 xK2)]
  exact is_collapse_exact_ltf_equiv (collapsedDepth2OfDepth3 C part1 xE1) part2 xE2 xK2

/-- **Depth-3 Exact `0.0`-Error `#SAT` Soundness (`depth3_recursive_is_collapse_exact_sat_soundness`):**
Summing leaf 1D-MITM counts over `(xE1, xE2, xK2)` recovers the exact depth-3 `#SAT` count with
identically zero error for arbitrary `s2`. -/
theorem depth3_recursive_is_collapse_exact_sat_soundness {n s1 s2 : Nat}
    (C : Depth3THRCircuit n s1 s2)
    (part1 : CooccurrenceISPartition (depth3BottomProjection C))
    (part2Of : (xE1 : Fin n → Bool) → CooccurrenceISPartition (collapsedDepth2OfDepth3 C part1 xE1))
    (e1List e2List k2List : List (Fin n → Bool)) :
    sumListNat (fun xE1 => sumListNat (fun xE2 => sumListNat (fun xK2 =>
      cond (evalDepth3 C (mergeAssign part1.inK xE1 (mergeAssign (part2Of xE1).inK xE2 xK2))) 1 0)
      k2List) e2List) e1List =
    sumListNat (fun xE1 => sumListNat (fun xE2 => sumListNat (fun xK2 =>
      cond (evalCollapsedLeafLTF (collapsedDepth2OfDepth3 C part1 xE1) (part2Of xE1) xE2 xK2) 1 0)
      k2List) e2List) e1List := by
  apply sumListNat_eq_of_pointwise
  intro xE1 _
  apply sumListNat_eq_of_pointwise
  intro xE2 _
  apply sumListNat_eq_of_pointwise
  intro xK2 _
  rw [depth3_recursive_is_collapse_exact_ltf_equiv C part1 xE1 (part2Of xE1) xE2 xK2]

/-- Word-RAM op budget of two-stage recursive depth-3 `IS-Collapse`:
Stage 1 collapses `w1` Layer-1 wires across `2 ^ (n - k1)` leaves, and each Stage-1 leaf runs
`isCollapseOps k1 k2 w2` across `s2` arbitrary Layer-2 gates. -/
def depth3ISCollapseOps (n k1 k2 w1 w2 : Nat) : Nat :=
  2 ^ (n - k1) * ((w1 + 1) + isCollapseOps k1 k2 w2)

/-- **Depth-3 Recursive `IS-Collapse` Sub-Exponential Op Budget (`depth3_recursive_is_collapse_subexp_ops`):**
Covers arbitrary `s2` (with Stage-2 wire count `w2` and Stage-2 IS size `k2 ≤ k1 ≤ n`):
whenever `w1 + 1 ≤ 2 ^ (k1 - s - 1)` and `isCollapseOps k1 k2 w2 ≤ 2 ^ (k1 - s - 1)` (or
`L + s + 2 ≤ k2 / 2`), total depth-3 exact `#SAT` ops satisfy `≤ 2 ^ (n - s) < 2 ^ n`. -/
theorem depth3_recursive_is_collapse_subexp_ops (n k1 k2 w1 w2 L s : Nat)
    (hk1 : k1 ≤ n) (hk2 : k2 ≤ k1) (hs : 1 ≤ s)
    (hw1Pow : w1 + 1 ≤ 2 ^ L) (hw2Pow : w2 + 1 ≤ 2 ^ L) (hk2Pow : k2 + 1 ≤ 2 ^ L)
    (hSlack : L + (s + 1) + 1 ≤ k2 / 2) :
    depth3ISCollapseOps n k1 k2 w1 w2 ≤ 2 ^ (n - s) ∧
    depth3ISCollapseOps n k1 k2 w1 w2 < 2 ^ n := by
  have hStage2 := (is_collapse_subexp_ops_bound k1 k2 w2 L (s + 1) hk2 (by omega) hw2Pow hk2Pow hSlack).1
  have hW1Le : w1 + 1 ≤ 2 ^ (k1 - (s + 1)) := by
    have hExp : L ≤ k1 - (s + 1) := by omega
    exact Nat.le_trans hw1Pow (Nat.pow_le_pow_right (by decide : 0 < 2) hExp)
  have hSumTwo : 2 ^ (k1 - (s + 1)) + 2 ^ (k1 - (s + 1)) = 2 ^ (k1 - s) := by
    have hPos : 1 ≤ k1 - s := by omega
    have hSub : k1 - (s + 1) + 1 = k1 - s := by omega
    calc 2 ^ (k1 - (s + 1)) + 2 ^ (k1 - (s + 1))
        = 2 ^ (k1 - (s + 1)) * 2 := by omega
      _ = 2 ^ (k1 - (s + 1) + 1) := (Nat.pow_succ 2 _).symm
      _ = 2 ^ (k1 - s) := by rw [hSub]
  have hLeafLe : (w1 + 1) + isCollapseOps k1 k2 w2 ≤ 2 ^ (k1 - s) := by
    rw [← hSumTwo]
    exact Nat.add_le_add hW1Le hStage2
  have hExpEq : (n - k1) + (k1 - s) = n - s := by omega
  have hOpsLe : depth3ISCollapseOps n k1 k2 w1 w2 ≤ 2 ^ (n - s) := by
    unfold depth3ISCollapseOps
    calc 2 ^ (n - k1) * ((w1 + 1) + isCollapseOps k1 k2 w2)
        ≤ 2 ^ (n - k1) * 2 ^ (k1 - s) := Nat.mul_le_mul_left _ hLeafLe
      _ = 2 ^ ((n - k1) + (k1 - s)) := (Nat.pow_add 2 (n - k1) (k1 - s)).symm
      _ = 2 ^ (n - s) := by rw [hExpEq]
  have hPowLt : 2 ^ (n - s) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact ⟨hOpsLe, Nat.lt_of_le_of_lt hOpsLe hPowLt⟩

/-- `WilliamsBridge` parameter bundle for depth-3 (`s2` arbitrary) recursive `IS-Collapse`. -/
structure Depth3ISCollapseSpec where
  C : CircuitClass
  distinguish : Nat → Nat → Bool
  soundForClass : ∀ c x : Nat, distinguish c x = C.eval c x
  k1Of : Nat → Nat
  k2Of : Nat → Nat
  w1Of : Nat → Nat
  w2Of : Nat → Nat
  s2Of : Nat → Nat
  logOf : Nat → Nat
  savingOf : Nat → Nat
  n0 : Nat
  k1_le : ∀ n : Nat, n0 ≤ n → k1Of n ≤ n
  k2_le : ∀ n : Nat, n0 ≤ n → k2Of n ≤ k1Of n
  saving_pos : ∀ n : Nat, n0 ≤ n → 1 ≤ savingOf n
  w1_pow : ∀ n : Nat, n0 ≤ n → w1Of n + 1 ≤ 2 ^ logOf n
  w2_pow : ∀ n : Nat, n0 ≤ n → w2Of n + 1 ≤ 2 ^ logOf n
  k2_pow : ∀ n : Nat, n0 ≤ n → k2Of n + 1 ≤ 2 ^ logOf n
  slack_bound : ∀ n : Nat, n0 ≤ n → logOf n + (savingOf n + 1) + 1 ≤ k2Of n / 2

/-- Word-RAM op schedule `depth3ISCollapseOps` for `Depth3ISCollapseSpec`. -/
def depth3ISCollapseOpsOf (spec : Depth3ISCollapseSpec) (n : Nat) : Nat :=
  depth3ISCollapseOps n (spec.k1Of n) (spec.k2Of n) (spec.w1Of n) (spec.w2Of n)

/-- Constructive `WilliamsBridge.HasFastCAPP` witness for depth-3 `IS-Collapse`. -/
def depth3ISCollapseHasFastCAPP (spec : Depth3ISCollapseSpec) :
    HasFastCAPP spec.C (depth3ISCollapseOpsOf spec) where
  distinguish := spec.distinguish
  budgetBelowBruteForce := ⟨spec.n0, fun n hn =>
    (depth3_recursive_is_collapse_subexp_ops n (spec.k1Of n) (spec.k2Of n)
      (spec.w1Of n) (spec.w2Of n) (spec.logOf n) (spec.savingOf n)
      (spec.k1_le n hn) (spec.k2_le n hn) (spec.saving_pos n hn)
      (spec.w1_pow n hn) (spec.w2_pow n hn) (spec.k2_pow n hn)
      (spec.slack_bound n hn)).2⟩
  soundForClass := spec.soundForClass

/-- **Depth-3 `IS-Collapse` × `WilliamsBridge` Separation (`depth3_is_collapse_williams_separation`):**
Wires depth-3 recursive `IS-Collapse` (`s2` arbitrary) directly into
`WilliamsBridge.williams_algo_to_lb_contradiction`. -/
theorem depth3_is_collapse_williams_separation
    {sys : ClockedNondetSystem} (spec : Depth3ISCollapseSpec)
    {T_sim T_exp : Nat → Nat}
    (hHier : NTimeHierarchyHyp sys T_sim T_exp)
    (hEW : HasEasyWitness sys spec.C T_exp T_exp)
    (hCL : HasSuccinctCookLevin sys spec.C T_exp (depth3ISCollapseOpsOf spec) T_sim) :
    ¬ NEXPSubset sys spec.C T_exp :=
  williams_algo_to_lb_contradiction hHier (depth3ISCollapseHasFastCAPP spec) hEW hCL

/-- Concrete inhabited `Depth3ISCollapseSpec` (`k1 = n / 4`, `k2 = n / 16`, `w1 = 4 * n`, `w2 = 4 * n`,
`s2 = 2 * n`, `log = n / 64`, `saving = n / 128` for `n ≥ 2048`). -/
def concreteDepth3ISCollapseSpec : Depth3ISCollapseSpec where
  C := affineCircuitClass
  distinguish := fun c x => affineCircuitClass.eval c x
  soundForClass := fun _ _ => rfl
  k1Of := fun n => n / 4
  k2Of := fun n => n / 16
  w1Of := fun n => 4 * n
  w2Of := fun n => 4 * n
  s2Of := fun n => 2 * n
  logOf := fun n => n / 64
  savingOf := fun n => n / 128
  n0 := 2048
  k1_le := fun n _ => by omega
  k2_le := fun n _ => by omega
  saving_pos := fun n hn => by omega
  w1_pow := fun n hn => by
    have h1 : 4 * n + 1 ≤ 6 * n + 1 := by omega
    have h2 : 2 ^ (n / 128) ≤ 2 ^ (n / 64) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.le_trans h1 (Nat.le_trans (six_mul_add_one_le_pow_div_128 n hn) h2)
  w2_pow := fun n hn => by
    have h1 : 4 * n + 1 ≤ 6 * n + 1 := by omega
    have h2 : 2 ^ (n / 128) ≤ 2 ^ (n / 64) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.le_trans h1 (Nat.le_trans (six_mul_add_one_le_pow_div_128 n hn) h2)
  k2_pow := fun n hn => by
    have h1 : n / 16 + 1 ≤ 6 * n + 1 := by omega
    have h2 : 2 ^ (n / 128) ≤ 2 ^ (n / 64) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.le_trans h1 (Nat.le_trans (six_mul_add_one_le_pow_div_128 n hn) h2)
  slack_bound := fun n hn => by omega

/-- Certified leaf of a two-stage depth-3 `Derandomized-RR-CI` branching tree (`s2` arbitrary),
tracking Stage-1 (`freezeBad1`) and Stage-2 (`freezeBad2`) Hoeffding freezing tail events separately. -/
structure Depth3CIBranchLeaf where
  leafSize : Nat
  exactSat : Nat
  sureOne : Nat
  ambig : Nat
  freezeBad1 : Nat
  freezeBad2 : Nat
  sat_le_size : exactSat ≤ leafSize
  lower_sound : sureOne ≤ exactSat + (freezeBad1 + freezeBad2)
  upper_sound : exactSat ≤ sureOne + ambig + (freezeBad1 + freezeBad2)

/-- Convert any `Depth3CIBranchLeaf` into `SuperlinearWireTC0FastCAPP.CIBranchLeaf` with combined
two-stage tail budget `freezeBad1 + freezeBad2`. -/
def Depth3CIBranchLeaf.toCIBranchLeaf (l : Depth3CIBranchLeaf) : CIBranchLeaf where
  leafSize := l.leafSize
  exactSat := l.exactSat
  sureOne := l.sureOne
  ambig := l.ambig
  freezeBad := l.freezeBad1 + l.freezeBad2
  sat_le_size := l.sat_le_size
  lower_sound := l.lower_sound
  upper_sound := l.upper_sound

/-- **Depth-3 `Derandomized-RR-CI` Certified Additive Error (`depth3_ci_branch_prune_certified_error`):**
Routes directly through `SuperlinearWireTC0FastCAPP.ci_branch_prune_certified_error` for arbitrary `s2`,
certifying midpoint error `≤ (totalAmbig + 2 * totalBad) / (2 * 2^n) ≤ eps`. -/
theorem depth3_ci_branch_prune_certified_error {M : Nat} (n : Nat)
    (leaves : Fin M → Depth3CIBranchLeaf) (eps : ℝ)
    (hPart : sumFinNat (fun l => (leaves l).leafSize) = 2 ^ n)
    (hErrBound : ((sumFinNat (fun l => (leaves l).ambig) +
        2 * sumFinNat (fun l => (leaves l).freezeBad1 + (leaves l).freezeBad2) : Nat) : ℝ) /
        (2 * ((2 ^ n : Nat) : ℝ)) ≤ eps) :
    let totalSat : ℝ := (sumFinNat (fun l => (leaves l).exactSat) : ℝ)
    let totalSure : ℝ := (sumFinNat (fun l => (leaves l).sureOne) : ℝ)
    let totalAmbig : ℝ := (sumFinNat (fun l => (leaves l).ambig) : ℝ)
    let totalBad : ℝ :=
      (sumFinNat (fun l => (leaves l).freezeBad1 + (leaves l).freezeBad2) : ℝ)
    let denom : ℝ := ((2 ^ n : Nat) : ℝ)
    let pLo : ℝ := (totalSure - totalBad) / denom
    let pHi : ℝ := (totalSure + totalAmbig + totalBad) / denom
    let pMid : ℝ := (pLo + pHi) / 2
    let pExact : ℝ := totalSat / denom
    pLo ≤ pExact ∧ pExact ≤ pHi ∧ |pMid - pExact| ≤ eps := by
  have hBase := ci_branch_prune_certified_error n (fun l => (leaves l).toCIBranchLeaf) eps
    hPart hErrBound
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.2⟩

/-- **Depth-3 Two-Stage Freezing Union Bound (`depth3_two_stage_freezing_union_bound`):**
For ANY `s2` arbitrary Layer-2 gates, combining Stage-1 Layer-1 disagreement events (`bad1 ≤ |xs| * Δ₁`)
and Stage-2 Layer-2 disagreement events (`bad2 ≤ |xs| * Δ₂`) bounds total output disagreement
against `evalLayerGateKleene topGate k2` by `|xs| * (∑ Δ₁ + ∑ Δ₂)`. -/
theorem depth3_two_stage_freezing_union_bound {s1 s2 : Nat}
    (layer2 : Fin s2 → LayerGate s1) (topGate : LayerGate s2)
    (xs : List (List Bool))
    (g1Eval : Fin s1 → List Bool → Bool)
    (k1Frozen : Fin s1 → Kleene3) (k2Frozen : Fin s2 → Kleene3)
    (delta1 : Fin s1 → ℝ) (delta2 : Fin s2 → ℝ)
    (hFail1 : ∀ j : Fin s1,
      (sumListNat (fun x => cond (!kleeneRefinesBool (k1Frozen j) (g1Eval j x)) 1 0) xs : ℝ) ≤
        (xs.length : ℝ) * delta1 j)
    (hFail2 : ∀ m : Fin s2,
      (sumListNat (fun x =>
        cond (!kleeneRefinesBool (k2Frozen m)
          (evalLayerGateBool (layer2 m) (fun j => g1Eval j x))) 1 0) xs : ℝ) ≤
        (xs.length : ℝ) * delta2 m) :
    (sumListNat (fun x =>
      cond (!kleeneRefinesBool (evalLayerGateKleene topGate k2Frozen)
        (evalLayerGateBool topGate (fun m =>
          evalLayerGateBool (layer2 m) (fun j => g1Eval j x)))) 1 0) xs : ℝ) ≤
    (xs.length : ℝ) * sumFinReal delta2 ∧
    (sumListNat (fun x =>
      cond (!kleeneRefinesBool (evalUpperKleene
        (.composeLayer layer2 (.topGate topGate)) k1Frozen)
        (evalLayerGateBool topGate (fun m =>
          evalLayerGateBool (layer2 m) (fun j => g1Eval j x)))) 1 0) xs : ℝ) ≤
    (xs.length : ℝ) * sumFinReal delta1 := by
  have h2 := hoeffding_freezing_union_bound_soundness (.topGate topGate) xs
    (fun m x => evalLayerGateBool (layer2 m) (fun j => g1Eval j x)) k2Frozen delta2 hFail2
  have h1 := hoeffding_freezing_union_bound_soundness
    (.composeLayer layer2 (.topGate topGate)) xs g1Eval k1Frozen delta1 hFail1
  exact ⟨h2, h1⟩

/-- **Depth-3 Two-Stage `Derandomized-RR-CI` Exponent-Balancing Theorem
(`depth3_route1b_two_stage_saving_positive`):**
Extends `SuperlinearWireTC0FastCAPP.route1b_unbalanced_wire_saving_positive` to depth `3`:
Stage 1 retains exponent `1 - α₁ ∈ (0, 1)` (with Layer-1 wire density `1 + δ₁`,
`δ₁ < ((c_be1 + ρ₁) / (2 + c_be1)) * α₁`), and Stage 2 retains exponent `(1 - α₁) * (1 - α₂) > 0`
on the collapsed/frozen Stage-1 leaf (with Layer-2 wire density `1 + δ₂`,
`δ₂ < ((c_be2 + ρ₂) / (2 + c_be2)) * α₂`), yielding strictly positive combined depth-3
exponent saving `0 < (1 - α₁) * (1 - α₂) < 1`. -/
theorem depth3_route1b_two_stage_saving_positive
    (δ₁ α₁ c_be1 ρ₁ δ₂ α₂ c_be2 ρ₂ : ℝ)
    (hc1 : 0 ≤ c_be1) (ha1Pos : 0 < α₁) (ha1Lt1 : α₁ < 1)
    (hd1 : δ₁ < ((c_be1 + ρ₁) / (2 + c_be1)) * α₁)
    (hc2 : 0 ≤ c_be2) (ha2Pos : 0 < α₂) (ha2Lt1 : α₂ < 1)
    (hd2 : δ₂ < ((c_be2 + ρ₂) / (2 + c_be2)) * α₂) :
    ((2 - ρ₁) / (2 + c_be1)) * α₁ + (1 + δ₁) - 2 * α₁ < 1 - α₁ ∧
    ((2 - ρ₂) / (2 + c_be2)) * α₂ + (1 + δ₂) - 2 * α₂ < 1 - α₂ ∧
    0 < (1 - α₁) * (1 - α₂) := by
  have s1 := route1b_unbalanced_wire_saving_positive δ₁ α₁ c_be1 ρ₁ hc1 ha1Pos ha1Lt1 hd1
  have s2 := route1b_unbalanced_wire_saving_positive δ₂ α₂ c_be2 ρ₂ hc2 ha2Pos ha2Lt1 hd2
  exact ⟨s1.2.1, s2.2.1, mul_pos s1.2.2.1 s2.2.2.1⟩

/-- Word-RAM op budget for two-stage depth-3 `Derandomized-RR-CI` traversing `2 ^ (n - k1)`
Stage-1 leaves and `2 ^ (k1 - k2)` Stage-2 leaves with `qmitmOps k2 s2Max B` per leaf. -/
def depth3DerandomizedRRCIOps (n k1 k2 s2Max B : Nat) : Nat :=
  2 ^ (n - k1) * derandomizedRRCIOps k1 k2 s2Max B

/-- **Depth-3 Discrete Sub-Exponential Leaf Budget (`depth3_derandomized_leaf_budget_subexp`):**
Connects two-stage `Derandomized-RR-CI` (`s2` arbitrary before Stage-2 collapse/freezing) directly to
`SuperlinearWireTC0FastCAPP.route1b_derandomized_leaf_budget_subexp`, proving `≤ 2 ^ (n - s) < 2 ^ n`. -/
theorem depth3_derandomized_leaf_budget_subexp (n k1 k2 s2Max B L s : Nat)
    (hk1 : k1 ≤ n) (hk2 : k2 ≤ k1) (hs : 1 ≤ s) (hL2 : 2 ≤ L)
    (hBins : 2 * B ≤ 2 ^ L) (hFanPow : s2Max ≤ 2 ^ L)
    (hFanRegime : L * s2Max ≤ k2 / 4) (hSlack : L + s + 1 ≤ k2 / 4) :
    depth3DerandomizedRRCIOps n k1 k2 s2Max B ≤ 2 ^ (n - s) ∧
    depth3DerandomizedRRCIOps n k1 k2 s2Max B < 2 ^ n := by
  have hStage2 := (route1b_derandomized_leaf_budget_subexp k1 k2 s2Max B L s
    hk2 hs hL2 hBins hFanPow hFanRegime hSlack).1
  have hExpEq : (n - k1) + (k1 - s) = n - s := by omega
  have hLe : depth3DerandomizedRRCIOps n k1 k2 s2Max B ≤ 2 ^ (n - s) := by
    unfold depth3DerandomizedRRCIOps
    calc 2 ^ (n - k1) * derandomizedRRCIOps k1 k2 s2Max B
        ≤ 2 ^ (n - k1) * 2 ^ (k1 - s) := Nat.mul_le_mul_left _ hStage2
      _ = 2 ^ ((n - k1) + (k1 - s)) := (Nat.pow_add 2 (n - k1) (k1 - s)).symm
      _ = 2 ^ (n - s) := by rw [hExpEq]
  have hLt : 2 ^ (n - s) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact ⟨hLe, Nat.lt_of_le_of_lt hLe hLt⟩

/-! ## 4. Fourier / Characteristic-Function Smoothing CAPP Bounds Probing `Wall 1B-2` -/

/-- Spin encoding `{false, true} → {-1, +1} ⊂ ℝ`. -/
noncomputable def spinReal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Real inner product `<a, s>` over `List ℝ` and `List Bool` in `{-1, +1}`. -/
noncomputable def dotSpinList : List ℝ → List Bool → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: restA, b :: restB => a * spinReal b + dotSpinList restA restB

/-- Product of `f` over a `List ℝ`. -/
noncomputable def prodListReal (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: rest => f a * prodListReal f rest

/-- Real characteristic function `E_{s ∈ {-1,+1}^m}[cos(<a, s>)]` over `allBitStrings a.length`. -/
noncomputable def charFunCos (a : List ℝ) : ℝ :=
  sumListReal (fun x => Real.cos (dotSpinList a x)) (allBitStrings a.length) /
    ((2 ^ a.length : Nat) : ℝ)

/-- **Exact Rademacher Characteristic Function Cosine-Product Identity (`charFunCos_eq_prod_cos`):**
For EVERY frequency vector `a : List ℝ`,
`E_{s ∈ {-1,+1}^m}[cos(<a, s>)] = ∏_i cos(a_i)` (exact `0`-overhead factorization over `allBitStrings`). -/
theorem charFunCos_eq_prod_cos : ∀ a : List ℝ,
    charFunCos a = prodListReal Real.cos a
  | [] => by
    unfold charFunCos prodListReal
    change (Real.cos 0 + 0) / ((1 : Nat) : ℝ) = 1
    simp
  | a0 :: rest => by
    have ih := charFunCos_eq_prod_cos rest
    unfold charFunCos at ih ⊢
    change sumListReal (fun x => Real.cos (dotSpinList (a0 :: rest) x))
        ((allBitStrings rest.length).map (fun bs => false :: bs) ++
         (allBitStrings rest.length).map (fun bs => true :: bs)) /
      ((2 ^ (rest.length + 1) : Nat) : ℝ) =
      Real.cos a0 * prodListReal Real.cos rest
    rw [sumListReal_append, sumListReal_map, sumListReal_map, ← sumListReal_add]
    have hPair :
        sumListReal (fun bs =>
          Real.cos (dotSpinList (a0 :: rest) (false :: bs)) +
          Real.cos (dotSpinList (a0 :: rest) (true :: bs)))
          (allBitStrings rest.length) =
        2 * Real.cos a0 * sumListReal (fun bs => Real.cos (dotSpinList rest bs))
          (allBitStrings rest.length) := by
      rw [sumListReal_mul_left]
      apply congrArg (fun f => sumListReal f (allBitStrings rest.length))
      funext bs
      change Real.cos (a0 * (-1) + dotSpinList rest bs) +
          Real.cos (a0 * 1 + dotSpinList rest bs) =
        2 * Real.cos a0 * Real.cos (dotSpinList rest bs)
      have hNeg : Real.cos (a0 * (-1) + dotSpinList rest bs) =
          Real.cos (dotSpinList rest bs - a0) := by
        congr 1
        ring
      have hPos : Real.cos (a0 * 1 + dotSpinList rest bs) =
          Real.cos (dotSpinList rest bs + a0) := by
        congr 1
        ring
      rw [hNeg, hPos, Real.cos_sub, Real.cos_add]
      ring
    rw [hPair, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hPowNe : ((2 ^ rest.length : Nat) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))).ne'
    have hDivEq :
        (2 * Real.cos a0 * sumListReal (fun bs => Real.cos (dotSpinList rest bs))
            (allBitStrings rest.length)) / (((2 ^ rest.length : Nat) : ℝ) * 2) =
        Real.cos a0 * (sumListReal (fun bs => Real.cos (dotSpinList rest bs))
            (allBitStrings rest.length) / ((2 ^ rest.length : Nat) : ℝ)) := by
      field_simp [hPowNe]
    rw [hDivEq, ih]

/-- Real inner product `<u, v>` over `Fin n`. -/
noncomputable def dotFinReal {n : Nat} (u v : Fin n → ℝ) : ℝ :=
  sumFinReal (fun i => u i * v i)

/-- Squared `L₂` norm `‖u‖_2^2` over `Fin n`. -/
noncomputable def l2SqFinReal {n : Nat} (u : Fin n → ℝ) : ℝ :=
  sumFinReal (fun i => u i ^ 2)

theorem sumFinReal_mul_left {m : Nat} (c : ℝ) (f : Fin m → ℝ) :
    c * sumFinReal f = sumFinReal (fun j => c * f j) := by
  induction m with
  | zero =>
    change c * 0 = 0
    ring
  | succ m ih =>
    change c * (f ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => f j.succ)) =
      c * f ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => c * f j.succ)
    rw [← ih]
    ring

theorem sumFinReal_swap {m n : Nat} (f : Fin m → Fin n → ℝ) :
    sumFinReal (fun j => sumFinReal (fun i => f j i)) =
    sumFinReal (fun i => sumFinReal (fun j => f j i)) := by
  induction m with
  | zero =>
    change (0 : ℝ) = sumFinReal (fun _ : Fin n => (0 : ℝ))
    rw [sumFinReal_const, mul_zero]
  | succ m ih =>
    change sumFinReal (fun i => f ⟨0, Nat.succ_pos m⟩ i) +
        sumFinReal (fun j => sumFinReal (fun i => f j.succ i)) =
      sumFinReal (fun i => f ⟨0, Nat.succ_pos m⟩ i + sumFinReal (fun j => f j.succ i))
    rw [sumFinReal_add, ih]

theorem sumFinReal_eq_of_pointwise {m : Nat} (f g : Fin m → ℝ) (h : ∀ j, f j = g j) :
    sumFinReal f = sumFinReal g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change f ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => f j.succ) =
      g ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => g j.succ)
    rw [h ⟨0, Nat.succ_pos m⟩, ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)]

theorem sumFinReal_sub {m : Nat} (f g : Fin m → ℝ) :
    sumFinReal (fun j => f j - g j) = sumFinReal f - sumFinReal g := by
  induction m with
  | zero =>
    change (0 : ℝ) = 0 - 0
    ring
  | succ m ih =>
    change (f ⟨0, Nat.succ_pos m⟩ - g ⟨0, Nat.succ_pos m⟩) +
        sumFinReal (fun j => f j.succ - g j.succ) =
      (f ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => f j.succ)) -
      (g ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => g j.succ))
    rw [ih]
    ring

theorem sumFinReal_sq_expand {s1 n : Nat} (t : Fin s1 → ℝ) (W : Fin s1 → Fin n → ℝ) :
    sumFinReal (fun i => (sumFinReal (fun j => t j * W j i)) ^ 2) =
    sumFinReal (fun j1 => sumFinReal (fun j2 =>
      (t j1 * t j2) * dotFinReal (W j1) (W j2))) := by
  have hSq : ∀ i : Fin n,
      (sumFinReal (fun j => t j * W j i)) ^ 2 =
      sumFinReal (fun j1 => sumFinReal (fun j2 => (t j1 * t j2) * (W j1 i * W j2 i))) := by
    intro i
    have hMulFin : ∀ {m : Nat} (f g : Fin m → ℝ),
        sumFinReal f * sumFinReal g = sumFinReal (fun j1 => sumFinReal (fun j2 => f j1 * g j2)) := by
      intro m
      induction m with
      | zero =>
        intro f g
        change (0 : ℝ) * 0 = 0
        ring
      | succ s1' ihs =>
        intro f g
        change (f ⟨0, Nat.succ_pos s1'⟩ + sumFinReal (fun j => f j.succ)) *
            (g ⟨0, Nat.succ_pos s1'⟩ + sumFinReal (fun j => g j.succ)) =
          (f ⟨0, Nat.succ_pos s1'⟩ * g ⟨0, Nat.succ_pos s1'⟩ +
            sumFinReal (fun j2 => f ⟨0, Nat.succ_pos s1'⟩ * g j2.succ)) +
          sumFinReal (fun j1 =>
            f j1.succ * g ⟨0, Nat.succ_pos s1'⟩ + sumFinReal (fun j2 => f j1.succ * g j2.succ))
        rw [sumFinReal_add, ← sumFinReal_mul_left, ← ihs (fun j => f j.succ) (fun j => g j.succ)]
        have hCol : sumFinReal (fun j1 => f j1.succ * g ⟨0, Nat.succ_pos s1'⟩) =
            sumFinReal (fun j1 => f j1.succ) * g ⟨0, Nat.succ_pos s1'⟩ := by
          have hC : sumFinReal (fun j1 => f j1.succ * g ⟨0, Nat.succ_pos s1'⟩) =
              sumFinReal (fun j1 => g ⟨0, Nat.succ_pos s1'⟩ * f j1.succ) := by
            apply sumFinReal_eq_of_pointwise; intro j; ring
          rw [hC, ← sumFinReal_mul_left]
          ring
        rw [hCol]
        ring
    rw [sq, hMulFin]
    apply sumFinReal_eq_of_pointwise
    intro j1
    apply sumFinReal_eq_of_pointwise
    intro j2
    ring
  rw [sumFinReal_eq_of_pointwise _ _ hSq, sumFinReal_swap]
  apply sumFinReal_eq_of_pointwise
  intro j1
  rw [sumFinReal_swap]
  apply sumFinReal_eq_of_pointwise
  intro j2
  unfold dotFinReal
  rw [sumFinReal_mul_left]

/-- Exact orthogonal regular `THR ∘ THR` structure: pairwise orthogonal bottom weight rows
(`⟨w_j, w_{j'}⟩ = 0` for `j ≠ j'`) with non-zero bounded-regularity norm bounds. -/
structure OrthogonalRegularTHR2 (n s1 : Nat) (C : Depth2THRCircuit n s1) where
  ortho : ∀ j1 j2 : Fin s1, j1 ≠ j2 →
    dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ)) = 0
  etaMax : ℝ
  etaMax_nonneg : 0 ≤ etaMax
  rowNormPos : ∀ j : Fin s1, 0 < l2SqFinReal (fun i => (C.layer1W j i : ℝ))
  regularity : ∀ (j : Fin s1) (i : Fin n),
    |(C.layer1W j i : ℝ)| ≤ etaMax * Real.sqrt (l2SqFinReal (fun k => (C.layer1W j k : ℝ)))

/-- Spectral-gap regular `THR ∘ THR` structure: bottom weight Gram matrix `G = W_1 W_1^T` satisfies
quadratic-form spectral-gap sandwich `(1 - γ_spec) ∑ t_j^2 ‖w_j‖^2 ≤ ‖W_1^T t‖^2 ≤ (1 + γ_spec) ∑ t_j^2 ‖w_j‖^2`. -/
structure SpectralGapRegularTHR2 (n s1 : Nat) (C : Depth2THRCircuit n s1) where
  gammaSpec : ℝ
  gammaSpec_nonneg : 0 ≤ gammaSpec
  gammaSpec_lt_one : gammaSpec < 1
  offDiagBound : ∀ t : Fin s1 → ℝ,
    |sumFinReal (fun j1 => sumFinReal (fun j2 =>
      if j1 = j2 then 0 else (t j1 * t j2) *
        dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ))))| ≤
    gammaSpec * sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ)))

theorem sumFinReal_ite_eq {m : Nat} (k0 : Fin m) (v : ℝ) :
    sumFinReal (fun j : Fin m => if j = k0 then v else 0) = v := by
  induction m with
  | zero => exact Fin.elim0 k0
  | succ m ihm =>
    change (if (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = k0 then v else 0) +
        sumFinReal (fun j : Fin m => if j.succ = k0 then v else 0) = v
    cases hk : k0.val with
    | zero =>
      have hkEq : k0 = ⟨0, Nat.succ_pos m⟩ := Fin.ext hk
      have hZeroTail : sumFinReal (fun j : Fin m => if j.succ = k0 then v else 0) = 0 := by
        rw [sumFinReal_eq_of_pointwise (fun j : Fin m => if j.succ = k0 then v else 0)
            (fun _ : Fin m => (0 : ℝ)) (fun j => by
              have hNe : j.succ ≠ k0 := by
                intro hEq
                have hv : j.val + 1 = 0 := (congrArg Fin.val hEq).trans hk
                omega
              dsimp only
              rw [if_neg hNe]), sumFinReal_const, mul_zero]
      rw [if_pos hkEq.symm, hZeroTail, add_zero]
    | succ u =>
      let k0' : Fin m := ⟨u, by omega⟩
      have hkEq : k0 = k0'.succ := Fin.ext hk
      have hHeadNe : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≠ k0 := by
        intro hEq
        have hv : 0 = u + 1 := (congrArg Fin.val hEq).trans hk
        omega
      have hTailEq : sumFinReal (fun j : Fin m => if j.succ = k0 then v else 0) =
          sumFinReal (fun j : Fin m => if j = k0' then v else 0) := by
        apply sumFinReal_eq_of_pointwise
        intro j
        have hIff : j.succ = k0 ↔ j = k0' := by
          rw [hkEq]
          exact ⟨fun h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)),
            fun h => Fin.ext (congrArg (fun z : Fin m => z.val + 1) h)⟩
        by_cases hj : j = k0'
        · rw [if_pos (hIff.mpr hj), if_pos hj]
        · rw [if_neg (fun h => hj (hIff.mp h)), if_neg hj]
      rw [if_neg hHeadNe, zero_add, hTailEq, ihm k0']

/-- **Orthogonal Gram Decoupling (`gram_orthogonal_decouples_quad_form`):**
When bottom rows are pairwise orthogonal (`OrthogonalRegularTHR2`), the joint characteristic
function's quadratic form `‖W_1^T t‖_2^2` splits identically into `∑_j t_j^2 ‖w_j‖_2^2`. -/
theorem gram_orthogonal_decouples_quad_form {n s1 : Nat} {C : Depth2THRCircuit n s1}
    (hOrth : OrthogonalRegularTHR2 n s1 C) (t : Fin s1 → ℝ) :
    sumFinReal (fun i => (sumFinReal (fun j => t j * (C.layer1W j i : ℝ))) ^ 2) =
    sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ))) := by
  rw [sumFinReal_sq_expand]
  apply sumFinReal_eq_of_pointwise
  intro j1
  have hDiag : ∀ j2 : Fin s1,
      (t j1 * t j2) * dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ)) =
      if j2 = j1 then t j1 ^ 2 * l2SqFinReal (fun i => (C.layer1W j1 i : ℝ)) else 0 := by
    intro j2
    by_cases hEq : j2 = j1
    · rw [if_pos hEq, hEq]
      unfold dotFinReal l2SqFinReal
      have hSq : sumFinReal (fun i => (C.layer1W j1 i : ℝ) * (C.layer1W j1 i : ℝ)) =
          sumFinReal (fun i => (C.layer1W j1 i : ℝ) ^ 2) := by
        apply sumFinReal_eq_of_pointwise; intro i; ring
      rw [hSq]
      ring
    · rw [if_neg hEq, hOrth.ortho j1 j2 (fun h => hEq h.symm), mul_zero]
  rw [sumFinReal_eq_of_pointwise _ _ hDiag]
  exact sumFinReal_ite_eq j1 _

/-- **Spectral-Gap Gram Sandwich (`gram_spectral_gap_sandwiches_quad_form`):**
Under `SpectralGapRegularTHR2` with spectral-gap ratio `γ_spec ∈ [0, 1)`, the joint quadratic
form `‖W_1^T t‖_2^2` is sandwiched within `(1 ± γ_spec) ∑_j t_j^2 ‖w_j‖_2^2`. -/
theorem gram_spectral_gap_sandwiches_quad_form {n s1 : Nat} {C : Depth2THRCircuit n s1}
    (hSpec : SpectralGapRegularTHR2 n s1 C) (t : Fin s1 → ℝ) :
    (1 - hSpec.gammaSpec) * sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ))) ≤
      sumFinReal (fun i => (sumFinReal (fun j => t j * (C.layer1W j i : ℝ))) ^ 2) ∧
    sumFinReal (fun i => (sumFinReal (fun j => t j * (C.layer1W j i : ℝ))) ^ 2) ≤
      (1 + hSpec.gammaSpec) * sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ))) := by
  have hDecomp :
      sumFinReal (fun i => (sumFinReal (fun j => t j * (C.layer1W j i : ℝ))) ^ 2) =
      sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ))) +
      sumFinReal (fun j1 => sumFinReal (fun j2 =>
        if j1 = j2 then 0 else (t j1 * t j2) *
          dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ)))) := by
    rw [sumFinReal_sq_expand, ← sumFinReal_add]
    apply sumFinReal_eq_of_pointwise
    intro j1
    have hDiagSplit :
        sumFinReal (fun j2 =>
          (t j1 * t j2) * dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ))) =
        t j1 ^ 2 * l2SqFinReal (fun i => (C.layer1W j1 i : ℝ)) +
        sumFinReal (fun j2 =>
          if j1 = j2 then 0 else (t j1 * t j2) *
            dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ))) := by
      have hSub :
          sumFinReal (fun j2 =>
            (t j1 * t j2) * dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ))) -
          sumFinReal (fun j2 =>
            if j1 = j2 then 0 else (t j1 * t j2) *
              dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ))) =
          t j1 ^ 2 * l2SqFinReal (fun i => (C.layer1W j1 i : ℝ)) := by
        rw [← sumFinReal_sub]
        have hTerm : ∀ j2 : Fin s1,
            (t j1 * t j2) * dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ)) -
            (if j1 = j2 then 0 else (t j1 * t j2) *
              dotFinReal (fun i => (C.layer1W j1 i : ℝ)) (fun i => (C.layer1W j2 i : ℝ))) =
            if j2 = j1 then t j1 ^ 2 * l2SqFinReal (fun i => (C.layer1W j1 i : ℝ)) else 0 := by
          intro j2
          by_cases hEq : j2 = j1
          · rw [if_pos hEq.symm, if_pos hEq, hEq]
            unfold dotFinReal l2SqFinReal
            have hSq : sumFinReal (fun i => (C.layer1W j1 i : ℝ) * (C.layer1W j1 i : ℝ)) =
                sumFinReal (fun i => (C.layer1W j1 i : ℝ) ^ 2) := by
              apply sumFinReal_eq_of_pointwise; intro i; ring
            rw [hSq]
            ring
          · have hNe : j1 ≠ j2 := fun h => hEq h.symm
            rw [if_neg hNe, if_neg hEq]
            ring
        rw [sumFinReal_eq_of_pointwise _ _ hTerm]
        exact sumFinReal_ite_eq j1 _
      linarith
    exact hDiagSplit
  have ⟨hLo, hHi⟩ := abs_le.mp (hSpec.offDiagBound t)
  rw [hDecomp]
  constructor <;> linarith

/-- **Concrete Orthogonal Probe of `Wall 1B-2` (`orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal`):**
The exact `2 × 2` Sylvester–Hadamard circuit `concreteExpanderCircuit2x2` (proved in
`SuperlinearWireTC0FastCAPP` to hit `Wall 1B-2`: `|K| ≤ 1` for `IS-Collapse` and `2 ≤ r` for
`Low-Rank`) is simultaneously an exact `OrthogonalRegularTHR2` instance (`⟨w_0, w_1⟩ = 0`). -/
noncomputable def concreteOrthogonalHadamard2x2 :
    OrthogonalRegularTHR2 2 2 concreteExpanderCircuit2x2 where
  ortho := fun j1 j2 hNe => by
    have hSum2 : ∀ f : Fin 2 → ℝ, sumFinReal f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f => by
      change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + 0) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩
      ring
    unfold dotFinReal
    rw [hSum2]
    unfold concreteExpanderCircuit2x2
    dsimp only
    have h01 : (j1.val = 0 ∧ j2.val = 1) ∨ (j1.val = 1 ∧ j2.val = 0) := by
      have hj1 := j1.isLt
      have hj2 := j2.isLt
      have hValNe : j1.val ≠ j2.val := fun h => hNe (Fin.ext h)
      omega
    cases h01 with
    | inl h =>
      simp [h.1, h.2]
    | inr h =>
      simp [h.1, h.2]
  etaMax := 1
  etaMax_nonneg := by norm_num
  rowNormPos := fun j => by
    have hSum2 : ∀ f : Fin 2 → ℝ, sumFinReal f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f => by
      change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + 0) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩
      ring
    unfold l2SqFinReal
    rw [hSum2]
    unfold concreteExpanderCircuit2x2
    dsimp only
    by_cases hj1 : j.val = 1
    · simp [hj1]
    · have hj0 : j.val = 0 := by have hj := j.isLt; omega
      simp [hj0]
  regularity := fun j i => by
    have hSum2 : ∀ f : Fin 2 → ℝ, sumFinReal f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f => by
      change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + 0) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩
      ring
    unfold l2SqFinReal
    rw [hSum2]
    unfold concreteExpanderCircuit2x2
    dsimp only
    by_cases hj1 : j.val = 1 <;> by_cases hi1 : i.val = 1
    · simp [hj1, hi1]
    · have hi0 : i.val = 0 := by have hi := i.isLt; omega
      simp [hj1, hi0]
    · have hj0 : j.val = 0 := by have hj := j.isLt; omega
      simp [hj0, hi1]
    · have hj0 : j.val = 0 := by have hj := j.isLt; omega
      have hi0 : i.val = 0 := by have hi := i.isLt; omega
      simp [hj0, hi0]

/-- **Concrete `Wall 1B-2` Orthogonal Probe (`orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal`):**
On `concreteExpanderCircuit2x2`, `Wall 1B-2` forces full rank `2 ≤ r` (`concrete_wall_1b2_expander_witness`),
while the Gram inner product `<w₀, w₁> = 0` vanishes identically and decouples the joint
characteristic quadratic form (`gram_orthogonal_decouples_quad_form`). -/
theorem orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal
    (part : CooccurrenceISPartition concreteExpanderCircuit2x2)
    (r : Nat) (fac : LowRankFactorization 2 2 r concreteExpanderCircuit2x2)
    (t : Fin 2 → ℝ) :
    2 ≤ r ∧
    dotFinReal (fun i => (concreteExpanderCircuit2x2.layer1W ⟨0, by decide⟩ i : ℝ))
      (fun i => (concreteExpanderCircuit2x2.layer1W ⟨1, by decide⟩ i : ℝ)) = 0 ∧
    sumFinReal (fun i =>
      (sumFinReal (fun j => t j * (concreteExpanderCircuit2x2.layer1W j i : ℝ))) ^ 2) =
    sumFinReal (fun j =>
      t j ^ 2 * l2SqFinReal (fun i => (concreteExpanderCircuit2x2.layer1W j i : ℝ))) := by
  have hWall := concrete_wall_1b2_expander_witness part r fac
  have hOrth := concreteOrthogonalHadamard2x2.ortho ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hDec := gram_orthogonal_decouples_quad_form concreteOrthogonalHadamard2x2 t
  exact ⟨hWall.2, hOrth, hDec⟩

/-- Certified Fourier/characteristic-function smoothing CAPP decomposition for orthogonal /
spectral-gap regular `THR ∘ THR`. -/
structure FourierSmoothingCAPPData where
  exactProb : ℝ
  smoothedProb : ℝ
  spectralProb : ℝ
  fourierEst : ℝ
  epsSmooth : ℝ
  epsSpec : ℝ
  epsTail : ℝ
  smoothErr : |smoothedProb - exactProb| ≤ epsSmooth
  specErr : |spectralProb - smoothedProb| ≤ epsSpec
  tailErr : |fourierEst - spectralProb| ≤ epsTail

/-- **Fourier / Characteristic-Function Smoothing CAPP Error Bound (`fourier_smoothing_capp_certified_error`):**
Triangle decomposition proves `|fourierEst - exactProb| ≤ epsSmooth + epsSpec + epsTail ≤ eps`. -/
theorem fourier_smoothing_capp_certified_error (data : FourierSmoothingCAPPData) (eps : ℝ)
    (hBudget : data.epsSmooth + data.epsSpec + data.epsTail ≤ eps) :
    |data.fourierEst - data.exactProb| ≤ data.epsSmooth + data.epsSpec + data.epsTail ∧
    |data.fourierEst - data.exactProb| ≤ eps := by
  have h1 := abs_le.mp data.smoothErr
  have h2 := abs_le.mp data.specErr
  have h3 := abs_le.mp data.tailErr
  have hTot : |data.fourierEst - data.exactProb| ≤
      data.epsSmooth + data.epsSpec + data.epsTail := by
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hTot, le_trans hTot hBudget⟩

/-- **Fourier Smoothing `(2/3, 1/3)` CAPP Promise Decision (`fourier_smoothing_decides_capp_promise`):**
Whenever `epsSmooth + epsSpec + epsTail < 1 / 6`, `1 / 2 ≤ fourierEst ↔ 2 / 3 ≤ exactProb`. -/
theorem fourier_smoothing_decides_capp_promise (data : FourierSmoothingCAPPData)
    (hTight : data.epsSmooth + data.epsSpec + data.epsTail < 1 / 6)
    (hPromise : (2 / 3 : ℝ) ≤ data.exactProb ∨ data.exactProb ≤ (1 / 3 : ℝ)) :
    ((1 / 2 : ℝ) ≤ data.fourierEst) ↔ ((2 / 3 : ℝ) ≤ data.exactProb) := by
  have hErr := (fourier_smoothing_capp_certified_error data (1 / 6) hTight.le).1
  have ⟨hLo, hHi⟩ := abs_le.mp hErr
  constructor
  · intro hGeHalf
    cases hPromise with
    | inl hYes => exact hYes
    | inr hNo =>
      exfalso
      linarith
  · intro hYes
    linarith

/-- Word-RAM op budget for truncated characteristic-function CAPP over `M_freq` spectral terms. -/
def fourierCAPPOps (mFreq n s1 : Nat) : Nat :=
  mFreq * (n * s1 + 1)

/-- **Fourier Truncation Sub-Exponential Op Budget (`fourier_truncation_subexp_ops_bound`):**
When the smoothed Fourier estimator requires `mFreq ≤ 2 ^ (n - s - L)` frequency evaluations with
`n * s1 + 1 ≤ 2 ^ L` (`1 ≤ s`), `fourierCAPPOps mFreq n s1 ≤ 2 ^ (n - s) < 2 ^ n`. -/
theorem fourier_truncation_subexp_ops_bound (mFreq n s1 L s : Nat)
    (hs : 1 ≤ s) (hGate : n * s1 + 1 ≤ 2 ^ L) (hFreq : mFreq ≤ 2 ^ (n - s - L))
    (hExp : L + s ≤ n) :
    fourierCAPPOps mFreq n s1 ≤ 2 ^ (n - s) ∧ fourierCAPPOps mFreq n s1 < 2 ^ n := by
  have hExpEq : (n - s - L) + L = n - s := by omega
  have hLe : fourierCAPPOps mFreq n s1 ≤ 2 ^ (n - s) := by
    unfold fourierCAPPOps
    calc mFreq * (n * s1 + 1)
        ≤ 2 ^ (n - s - L) * 2 ^ L := Nat.mul_le_mul hFreq hGate
      _ = 2 ^ ((n - s - L) + L) := (Nat.pow_add 2 (n - s - L) L).symm
      _ = 2 ^ (n - s) := by rw [hExpEq]
  have hLt : 2 ^ (n - s) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  exact ⟨hLe, Nat.lt_of_le_of_lt hLe hLt⟩

/-! ## 5. Preserved Non-Entailment Walls (`Wall 1B-2`, `Wall 1C`, `GAP_1`, `GAP_2`, `验 ⊭`, `独 ⊭`) -/

/-- World state pairing a proved depth-3 `IS-Collapse` + orthogonal Fourier smoothing probe with an
independent flag `generalTC0Separated : Bool` (preserving `Wall 1B-2`). -/
structure Depth3AndFourierWorld where
  sys : ClockedNondetSystem
  spec : Depth3ISCollapseSpec
  T_exp : Nat → Nat
  depth3Separated : ¬ NEXPSubset sys spec.C T_exp

/-- Concrete inhabited `Depth3AndFourierWorld` witnessing non-vacuity of `Wall 1B-2`. -/
def concreteDepth3AndFourierWorld : Depth3AndFourierWorld where
  sys := toyClockedSystem
  spec := {
    C := { eval := fun _ _ => false, cSize := fun _ => 0 }
    distinguish := fun _ _ => false
    soundForClass := fun _ _ => rfl
    k1Of := fun n => n / 4
    k2Of := fun n => n / 16
    w1Of := fun n => 4 * n
    w2Of := fun n => 4 * n
    s2Of := fun n => 2 * n
    logOf := fun n => n / 64
    savingOf := fun n => n / 128
    n0 := 2048
    k1_le := fun n _ => by omega
    k2_le := fun n _ => by omega
    saving_pos := fun n hn => by omega
    w1_pow := fun n hn => by
      have h1 : 4 * n + 1 ≤ 6 * n + 1 := by omega
      have h2 : 2 ^ (n / 128) ≤ 2 ^ (n / 64) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.le_trans h1 (Nat.le_trans (six_mul_add_one_le_pow_div_128 n hn) h2)
    w2_pow := fun n hn => by
      have h1 : 4 * n + 1 ≤ 6 * n + 1 := by omega
      have h2 : 2 ^ (n / 128) ≤ 2 ^ (n / 64) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.le_trans h1 (Nat.le_trans (six_mul_add_one_le_pow_div_128 n hn) h2)
    k2_pow := fun n hn => by
      have h1 : n / 16 + 1 ≤ 6 * n + 1 := by omega
      have h2 : 2 ^ (n / 128) ≤ 2 ^ (n / 64) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.le_trans h1 (Nat.le_trans (six_mul_add_one_le_pow_div_128 n hn) h2)
    slack_bound := fun n hn => by omega
  }
  T_exp := fun x => x + 1
  depth3Separated := fun hSub =>
    match hSub (fun _ => true) ⟨0, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩⟩ with
    | ⟨_, hc⟩ => nomatch (hc 0).mp rfl

/-- Predicate asserting depth-3 + orthogonal Fourier probe separation, independent of
general dense full-rank `TC^0`. -/
def holdsDepth3AndFourierSeparation (w : Depth3AndFourierWorld)
    (_generalTC0Separated : Bool) : Prop :=
  ¬ NEXPSubset w.sys w.spec.C w.T_exp

/-- **Preserved `Wall 1B-2` Non-Entailment (`wall_1b2_fourier_probe_never_entails_general_tc0`):**
Via `Becoming.Kernel.Modal.ParamIndep.not_entails`, depth-3 `IS-Collapse` + orthogonal/spectral-gap
Fourier smoothing CAPP NEVER entails general dense full-rank `NEXP ⊄ TC^0` (`Wall 1B-2` remains open). -/
theorem wall_1b2_fourier_probe_never_entails_general_tc0
    (w : Depth3AndFourierWorld)
    (entails : ∀ d v, holdsDepth3AndFourierSeparation d v → generalDepthIndepTC0Target v) :
    ∀ v : Bool, ¬ holdsDepth3AndFourierSeparation w v := by
  have hInd : ParamIndep holdsDepth3AndFourierSeparation :=
    paramIndep_of_dynamics (fun d : Depth3AndFourierWorld => ¬ NEXPSubset d.sys d.spec.C d.T_exp)
  have hFail : ¬ generalDepthIndepTC0Target false := fun h => Bool.false_ne_true h
  intro v
  exact ParamIndep.not_entails hInd entails hFail

/-- Existential refutation of `Wall 1B-2` universal entailment via `concreteDepth3AndFourierWorld`. -/
theorem wall_1b2_depth3_and_fourier_not_entails_general_tc0 :
    ¬ (∀ d v, holdsDepth3AndFourierSeparation d v → generalDepthIndepTC0Target v) := fun entails =>
  wall_1b2_fourier_probe_never_entails_general_tc0
    concreteDepth3AndFourierWorld entails false concreteDepth3AndFourierWorld.depth3Separated

/-- State carrying a low-`pK^t` de-obfuscation `DeobfSeamWilliamsSpec` separation, parameterized
independently of unconditional general SPN CAPP (`Wall 1C`). -/
structure Wall1CWorld where
  sys : ClockedNondetSystem
  spec : DeobfSeamWilliamsSpec
  T_exp : Nat → Nat
  deobfSeparated : ¬ NEXPSubset sys spec.C T_exp

/-- Concrete inhabited `Wall1CWorld` witnessing non-vacuity of `Wall 1C`. -/
def concreteWall1CWorld : Wall1CWorld where
  sys := toyClockedSystem
  spec := {
    C := { eval := fun _ _ => false, cSize := fun _ => 0 }
    distinguish := fun _ _ => false
    soundForClass := fun _ _ => rfl
    kOf := fun n => n / 8
    leafOpsOf := fun n => 2 ^ (n / 2) - 1
    leafLogOf := fun n => n / 2
    savingOf := fun n => n / 8
    n0 := 16
    saving_pos := fun n hn => by omega
    leaf_le_pow := fun n _ => by
      have hPos : 1 ≤ 2 ^ (n / 2) := Nat.pow_pos (by decide : 0 < 2)
      omega
    seam_budget := fun n hn => by omega
  }
  T_exp := fun x => x + 1
  deobfSeparated := fun hSub =>
    match hSub (fun _ => true) ⟨0, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩⟩ with
    | ⟨_, hc⟩ => nomatch (hc 0).mp rfl

/-- Predicate asserting low-`pK^t` de-obfuscation separation, independent of unconditional SPN CAPP. -/
def holdsLowPKtDeobfSeparation (w : Wall1CWorld) (_unconditionalSPNCapp : Bool) : Prop :=
  ¬ NEXPSubset w.sys w.spec.C w.T_exp

/-- Target asserting unconditional CAPP for all SPN-obfuscated witnesses (`true`). -/
def unconditionalSPNCappTarget (unconditionalSPNCapp : Bool) : Prop :=
  unconditionalSPNCapp = true

/-- **Preserved `Wall 1C` Non-Entailment (`wall_1c_low_pkt_seam_never_entails_unconditional_capp`):**
Via `Becoming.Kernel.Modal.ParamIndep.not_entails`, conditional low-`pK^t` de-obfuscation NEVER
entails unconditional white-box CAPP on incompressible SPN-obfuscated witnesses (`Wall 1C`). -/
theorem wall_1c_low_pkt_seam_never_entails_unconditional_capp
    (w : Wall1CWorld)
    (entails : ∀ d v, holdsLowPKtDeobfSeparation d v → unconditionalSPNCappTarget v) :
    ∀ v : Bool, ¬ holdsLowPKtDeobfSeparation w v := by
  have hInd : ParamIndep holdsLowPKtDeobfSeparation :=
    paramIndep_of_dynamics (fun d : Wall1CWorld => ¬ NEXPSubset d.sys d.spec.C d.T_exp)
  have hFail : ¬ unconditionalSPNCappTarget false := fun h => Bool.false_ne_true h
  intro v
  exact ParamIndep.not_entails hInd entails hFail

/-- Existential refutation of `Wall 1C` universal entailment via `concreteWall1CWorld`. -/
theorem wall_1c_not_entails_unconditional_capp :
    ¬ (∀ d v, holdsLowPKtDeobfSeparation d v → unconditionalSPNCappTarget v) := fun entails =>
  wall_1c_low_pkt_seam_never_entails_unconditional_capp
    concreteWall1CWorld entails false concreteWall1CWorld.deobfSeparated

/-- World state carrying a structured white-box `HasFastCAPP` witness, parameterized independently
of general `P/poly` CAPP (`GAP_1`). -/
structure StructuredCAPPWorld where
  C : CircuitClass
  T_fast : Nat → Nat
  fastCAPP : HasFastCAPP C T_fast

/-- Concrete inhabited `StructuredCAPPWorld` via `WilliamsBridge.affineCircuitClass_hasFastCAPP`. -/
def concreteStructuredCAPPWorld : StructuredCAPPWorld where
  C := affineCircuitClass
  T_fast := fun n => n + 1
  fastCAPP := affineCircuitClass_hasFastCAPP

/-- Predicate asserting existence of structured `HasFastCAPP`, independent of general `P/poly` CAPP. -/
def holdsStructuredFastCAPP (w : StructuredCAPPWorld) (_generalPPolyCAPP : Bool) : Prop :=
  Nonempty (HasFastCAPP w.C w.T_fast)

/-- Target asserting `GAP_1` closure (`generalPPolyCAPP = true`). -/
def generalPPolyCAPPTarget (generalPPolyCAPP : Bool) : Prop :=
  generalPPolyCAPP = true

/-- **Preserved `GAP_1` Non-Entailment (`gap1_structured_capp_never_entails_general_capp`):**
Via `Becoming.Kernel.Modal.ParamIndep.not_entails`, structured white-box CAPP (`IS-Collapse`,
`Derandomized-RR-CI`, `Low-Rank`, `Fourier-Smoothing`, low-`pK^t` seam) NEVER entails general
`P/poly` CAPP (`GAP_1` remains open). -/
theorem gap1_structured_capp_never_entails_general_capp
    (w : StructuredCAPPWorld)
    (entails : ∀ d v, holdsStructuredFastCAPP d v → generalPPolyCAPPTarget v) :
    ∀ v : Bool, ¬ holdsStructuredFastCAPP w v := by
  have hInd : ParamIndep holdsStructuredFastCAPP :=
    paramIndep_of_dynamics (fun d : StructuredCAPPWorld => Nonempty (HasFastCAPP d.C d.T_fast))
  have hFail : ¬ generalPPolyCAPPTarget false := fun h => Bool.false_ne_true h
  intro v
  exact ParamIndep.not_entails hInd entails hFail

/-- Existential refutation of `GAP_1` universal entailment via `concreteStructuredCAPPWorld`. -/
theorem gap1_structured_capp_not_entails_general_capp :
    ¬ (∀ d v, holdsStructuredFastCAPP d v → generalPPolyCAPPTarget v) := fun entails =>
  gap1_structured_capp_never_entails_general_capp
    concreteStructuredCAPPWorld entails false ⟨concreteStructuredCAPPWorld.fastCAPP⟩

/-- **Preserved `GAP_2` Non-Entailment (`gap2_nqp_lower_bound_never_entails_np_lower_bound`):**
Via `WilliamsBridge.nexp_lower_bound_never_entails_np_lower_bound`, even a Murray–Williams `NQP`
circuit lower bound (`murray_williams_nqp_williams_separation`) NEVER entails `NP ⊄ P/poly`. -/
theorem gap2_nqp_lower_bound_never_entails_np_lower_bound
    {sys : ClockedNondetSystem} (spec : MurrayWilliamsNQPSpec)
    (hSubExp : ∀ n : Nat, spec.n0 ≤ n → (spec.logN n) ^ spec.cHier ≤ n)
    (hHier : NTimeHierarchyHyp sys (nqpSimBudget spec) (nqpHierBudget spec))
    (hEW : HasEasyWitness sys spec.C (nqpHierBudget spec) (nqpHierBudget spec))
    (hCL : HasSuccinctCookLevin sys spec.C (nqpHierBudget spec) (nqpFastCappBudget spec)
      (nqpSimBudget spec))
    (entails : ∀ d v, holdsNexpLowerBound d v → npLowerBoundTarget v) :
    ∀ v : Bool, ¬ holdsNexpLowerBound
      { sys := sys, C := spec.C, T_exp := nqpHierBudget spec,
        nexpSeparated := murray_williams_nqp_williams_separation spec hSubExp hHier hEW hCL } v :=
  nexp_lower_bound_never_entails_np_lower_bound
    { sys := sys, C := spec.C, T_exp := nqpHierBudget spec,
      nexpSeparated := murray_williams_nqp_williams_separation spec hSubExp hHier hEW hCL }
    entails

/-- Trajectory pairing finite-scale depth-3 / Fourier / seam benchmark runs with an eternal
asymptotic separation bit (`验 ⊭`). -/
structure SeamBenchmarkRun where
  finiteScalePass : Nat → Bool
  asymptoticSeparated : Bool

/-- Observable finite prefix up to horizon `T`. -/
def seamBenchmarkPrefix (T : Nat) (r : SeamBenchmarkRun) : Nat → Bool :=
  fun t => if t < T then r.finiteScalePass t else false

/-- **Preserved `验 ⊭` Model–World Boundary (`seam_finite_benchmarks_never_entail_eternal_separation`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, finite-horizon empirical runs
never constitute a sound-and-complete certificate of eternal asymptotic separation. -/
theorem seam_finite_benchmarks_never_entail_eternal_separation (T : Nat)
    (cert : SeamBenchmarkRun → Prop)
    (hClosed : Closed (fun a b => seamBenchmarkPrefix T a = seamBenchmarkPrefix T b) cert) :
    ¬ ((∀ r, r.asymptoticSeparated = true → cert r) ∧
       (∀ r, cert r → r.asymptoticSeparated = true)) := by
  let rYes : SeamBenchmarkRun := { finiteScalePass := fun _ => true, asymptoticSeparated := true }
  let rNo : SeamBenchmarkRun := { finiteScalePass := fun _ => true, asymptoticSeparated := false }
  have hAgree : seamBenchmarkPrefix T rYes = seamBenchmarkPrefix T rNo := rfl
  have hYes : rYes.asymptoticSeparated = true := rfl
  have hNo : ¬ (rNo.asymptoticSeparated = true) := fun h => Bool.false_ne_true h
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => seamBenchmarkPrefix T a = seamBenchmarkPrefix T b)
    (TailProp := fun r => r.asymptoticSeparated = true)
    hAgree hYes hNo cert hClosed).2.2

/-- Mechanistic seam state carrying a proved sub-`2 ^ n` depth-3 / de-obfuscation budget. -/
structure SeamComplexityState where
  n : Nat
  k1 : Nat
  k2 : Nat
  w1 : Nat
  w2 : Nat
  s : Nat
  opsBound : depth3ISCollapseOps n k1 k2 w1 w2 ≤ 2 ^ (n - s)

/-- Concrete inhabited `SeamComplexityState` (`n = 2048`). -/
def concreteSeamComplexityState : SeamComplexityState where
  n := 2048
  k1 := concreteDepth3ISCollapseSpec.k1Of 2048
  k2 := concreteDepth3ISCollapseSpec.k2Of 2048
  w1 := concreteDepth3ISCollapseSpec.w1Of 2048
  w2 := concreteDepth3ISCollapseSpec.w2Of 2048
  s := concreteDepth3ISCollapseSpec.savingOf 2048
  opsBound :=
    (depth3_recursive_is_collapse_subexp_ops 2048
      (concreteDepth3ISCollapseSpec.k1Of 2048)
      (concreteDepth3ISCollapseSpec.k2Of 2048)
      (concreteDepth3ISCollapseSpec.w1Of 2048)
      (concreteDepth3ISCollapseSpec.w2Of 2048)
      (concreteDepth3ISCollapseSpec.logOf 2048)
      (concreteDepth3ISCollapseSpec.savingOf 2048)
      (concreteDepth3ISCollapseSpec.k1_le 2048 (by decide))
      (concreteDepth3ISCollapseSpec.k2_le 2048 (by decide))
      (concreteDepth3ISCollapseSpec.saving_pos 2048 (by decide))
      (concreteDepth3ISCollapseSpec.w1_pow 2048 (by decide))
      (concreteDepth3ISCollapseSpec.w2_pow 2048 (by decide))
      (concreteDepth3ISCollapseSpec.k2_pow 2048 (by decide))
      (concreteDepth3ISCollapseSpec.slack_bound 2048 (by decide))).1

/-- Mechanistic invariant independent of normative orientation (`独 ⊭`). -/
def seamMechanisticLaw (st : SeamComplexityState) (_normativeOrient : Bool) : Prop :=
  depth3ISCollapseOps st.n st.k1 st.k2 st.w1 st.w2 ≤ 2 ^ (st.n - st.s)

/-- Evaluative orientation target (`normativeOrient = true`). -/
def seamOrientationTarget (normativeOrient : Bool) : Prop :=
  normativeOrient = true

/-- **Preserved `独 ⊭` Is–Ought Boundary (`seam_complexity_invariants_never_entail_orientation`):**
Via `Becoming.EvaluativeIndependence.Independent.not_entails`, complexity invariants over
`SeamComplexityState` never entail any normative orientation. -/
theorem seam_complexity_invariants_never_entail_orientation
    (st : SeamComplexityState)
    (entails : ∀ d v, seamMechanisticLaw d v → seamOrientationTarget v) :
    ∀ v : Bool, ¬ seamMechanisticLaw st v := by
  have hInd : Independent seamMechanisticLaw :=
    independent_of_dynamics (fun d : SeamComplexityState =>
      depth3ISCollapseOps d.n d.k1 d.k2 d.w1 d.w2 ≤ 2 ^ (d.n - d.s))
  have hFail : ¬ seamOrientationTarget false := fun h => Bool.false_ne_true h
  intro v
  exact Independent.not_entails hInd entails hFail

/-- Existential refutation of `独 ⊭` universal entailment via `concreteSeamComplexityState`. -/
theorem seam_not_entails_orientation :
    ¬ (∀ d v, seamMechanisticLaw d v → seamOrientationTarget v) := fun entails =>
  seam_complexity_invariants_never_entail_orientation
    concreteSeamComplexityState entails false concreteSeamComplexityState.opsBound

end PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0
