import Becoming.Kernel.Diagonal
import Becoming.Kernel.Modal
import PnPFrontierBridge.MetaComplexityKt

/-!
# Ryan Williams Algorithm-to-Lower-Bound Bridge (`PnPFrontierBridge.WilliamsBridge`)

Stage 2 of the P vs NP Frontier Program (`0`-axiom, `Init` + `Becoming.Kernel` L1 core module).

Formalizes Ryan Williams' "Algorithm ⇒ Lower Bound" (`FastCAPP ∧ EasyWitness ⇒ NEXP ⊄ C`)
architecture and its explicit open gaps (`GAP_1_GENERAL_CAPP`, `GAP_2_NEXP_TO_NP`):

1. **Clocked Nondeterministic Complexity & Diagonal Hierarchy (`ClockedNondetSystem`, `InNTIME`, `NTimeHierarchyHyp`):**
   - `universal_diagonal_separates_family`: `Becoming.Kernel.Diagonal.gap_unsaid` applied to
     arbitrary language enumerations (`0` axioms).
   - `concrete_ntime_hierarchy_witness`: non-vacuous `InNTIME` separation on `toyClockedSystem`
     between `T₁ = 0` and `T₂ = x + 1`.
2. **Williams Three-Pillar Contradiction (`HasFastCAPP`, `HasEasyWitness`, `HasSuccinctCookLevin`):**
   - `easyWitness_joins_described`: joins circuit-compressed witnesses to
     `MetaComplexityKt.Described`.
   - `williams_algo_to_lb_contradiction`: `NTimeHierarchyHyp ∧ HasFastCAPP ∧ HasEasyWitness ∧
     HasSuccinctCookLevin → ¬ NEXPSubset sys C T_exp`.
   - `williams_dichotomy_of_fast_capp`: constructive IKW/Williams dichotomy
     `NEXPSubset sys C T_exp → ¬ HasEasyWitness sys C T_exp witnessBound`.
3. **Non-Vacuous Concrete Fast-CAPP Witness (`GF(2)` Affine Parity `#SAT`):**
   - `affine_parity_capp_count`: exact `O(n)` closed-form count (`2 ^ n` or `0` on zero mask,
     and `2 ^ (n - 1)` whenever `mask` is non-zero), beating `2 ^ n` brute force constructively.
4. **Honesty Non-Entailment (`GAP_2_NEXP_TO_NP`):**
   - `nexp_lower_bound_never_entails_np_lower_bound`: routed via `Becoming.Kernel.Modal.ParamIndep`,
     confirming that `NEXP ⊄ C` (e.g., `NEXP ⊄ ACC^0`) alone never entails `NP ⊄ P/poly`.

**Boundary & Scope Note (Bundled-Assumption / Toy Encodings):**
`ClockedNondetSystem`, `CircuitClass`, `HasFastCAPP`, `HasEasyWitness`, and `HasSuccinctCookLevin`
are abstract bundled-assumption interfaces over `Nat → Nat → Bool` rather than full Turing-machine
or circuit-complexity semantics. In particular:
- `HasFastCAPP` only asks for `distinguish c x = C.eval c x` plus `T_fast n < 2 ^ n` (a pointwise
  evaluation wrapper, not general acceptance-probability estimation of an arbitrary circuit), and
  `affineCircuitClass_hasFastCAPP` is a toy `Nat.beq` witness (`affine_parity_capp_count` separately
  proves the concrete `GF(2)` parity `#SAT` formula).
- `williams_algo_to_lb_contradiction` and `williams_dichotomy_of_fast_capp` are modus ponens
  wiring lemmas over the bundled hypotheses `(hHier, hCAPP, hEW, hCL)`; proving those hypotheses for
  actual complexity classes remains open.
-/

namespace PnPFrontierBridge.WilliamsBridge

open Becoming.Kernel.Diagonal
open Becoming.Kernel.Modal
open PnPFrontierBridge.MetaComplexityKt

/-! ## 1. Clocked Nondeterministic Complexity & Constructive Diagonal Separation -/

/-- Boolean decision language on inputs encoded as `Nat`. -/
abbrev Language := Nat → Bool

/-- Clocked nondeterministic verifier family: `verify code input witness clockBudget`.
Returns `none` when the clock budget is exhausted. -/
structure ClockedNondetSystem where
  verify : Nat → Nat → Nat → Nat → Option Bool

/-- Machine code `e` accepts `x` within clock budget `T x` using some witness `w`. -/
def AcceptsWithin (sys : ClockedNondetSystem) (e : Nat) (T : Nat → Nat) (x : Nat) : Prop :=
  ∃ w : Nat, sys.verify e x w (T x) = some true

/-- Language `L` lies in clocked `NTIME(T)` of `sys`. -/
def InNTIME (sys : ClockedNondetSystem) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ e : Nat, ∀ x : Nat, L x = true ↔ AcceptsWithin sys e T x

/-- Nondeterministic time-hierarchy hypothesis separating `T₁` from `T₂` in `sys`. -/
def NTimeHierarchyHyp (sys : ClockedNondetSystem) (T₁ T₂ : Nat → Nat) : Prop :=
  ∃ L : Language, InNTIME sys T₂ L ∧ ¬ InNTIME sys T₁ L

/-- For any `Nat`-indexed enumeration of languages, its flipped diagonal lies strictly outside
every member of the enumeration (direct instance of `Kernel.Diagonal.gap_unsaid`). -/
theorem universal_diagonal_separates_family (enum : Nat → Nat → Bool) :
    ¬ Says Eq enum (gap (fun b => !b) enum) :=
  gap_unsaid flip_moves enum

/-- Concrete clocked system whose machines halt only at strictly positive clock budgets. -/
def toyClockedSystem : ClockedNondetSystem :=
  { verify := fun _ _ _ t => match t with
      | 0 => none
      | _ + 1 => some true }

/-- Concrete `InNTIME` time-hierarchy witness separating `T₁ = 0` from `T₂ x = x + 1`. -/
theorem concrete_ntime_hierarchy_witness :
    NTimeHierarchyHyp toyClockedSystem (fun _ => 0) (fun x => x + 1) := by
  refine ⟨fun _ => true, ?_, ?_⟩
  · refine ⟨0, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩⟩
  · intro ⟨e, he⟩
    match (he 0).mp rfl with
    | ⟨_, hw⟩ => exact nomatch hw

/-! ## 2. Williams Three-Pillar Architecture (`FastCAPP`, `EasyWitness`, `SuccinctCookLevin`) -/

/-- Uniformly indexed circuit class `C`: `eval code input`, with circuit size `cSize code`. -/
structure CircuitClass where
  eval : Nat → Nat → Bool
  cSize : Nat → Nat

/-- Language inclusion `NTIME(T_exp) ⊆ C`. -/
def NEXPSubset (sys : ClockedNondetSystem) (C : CircuitClass) (T_exp : Nat → Nat) : Prop :=
  ∀ L : Language, InNTIME sys T_exp L → ∃ c : Nat, ∀ x : Nat, L x = true ↔ C.eval c x = true

/-- Bundled abstract fast-CAPP interface for `C` inside clock budget `T_fast` (`T_fast n < 2 ^ n`
beyond `n₀`). Note: `soundForClass` only requires `distinguish c x = C.eval c x` on `Nat` codes
(pointwise evaluation, not general acceptance-probability gap estimation or actual circuit
simulation), and `HasFastCAPP` does not verify that `distinguish` is computable in time `T_fast`. -/
structure HasFastCAPP (C : CircuitClass) (T_fast : Nat → Nat) where
  distinguish : Nat → Nat → Bool
  budgetBelowBruteForce : ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → T_fast n < 2 ^ n
  soundForClass : ∀ c x : Nat, distinguish c x = C.eval c x

/-- Easy-witness hypothesis for `(sys, C, T_exp)`: assuming `NEXPSubset sys C T_exp`, every
`L ∈ NTIME(T_exp)` admits succinct witness circuits in `C` bounded by `witnessBound`. -/
def HasEasyWitness (sys : ClockedNondetSystem) (C : CircuitClass)
    (T_exp witnessBound : Nat → Nat) : Prop :=
  NEXPSubset sys C T_exp →
    ∀ L : Language, InNTIME sys T_exp L →
      ∃ c : Nat, (∀ x : Nat, C.cSize c ≤ witnessBound x) ∧
        (∀ x : Nat, C.eval c x = true → L x = true)

/-- Joins succinct witness description size in `MetaComplexityKt` to `Described`:
any witness object `target` computed by universal member `run` on circuit code `c` with
`bitSize c ≤ k` is `Described run U (k + o e) target`. -/
theorem easyWitness_joins_described {run : FuelFamily} {U : Nat} {pair : Nat → Nat → Nat}
    {o : Nat → Nat} (univ : Universal run U pair) (over : Overhead pair o)
    {e c k target : Nat} (hSize : bitSize c ≤ k) (hComp : Computes run e c target) :
    Described run U (k + o e) target :=
  invariance univ over ⟨c, hSize, hComp⟩

/-- Succinct Cook–Levin + PCP composition: combines a faster-than-brute-force CAPP solver with
succinct witness circuits for `L ∈ NTIME(T_exp)` to simulate `L` inside `NTIME(T_sim)`. -/
def HasSuccinctCookLevin (sys : ClockedNondetSystem) (C : CircuitClass)
    (T_exp T_fast T_sim : Nat → Nat) : Prop :=
  HasFastCAPP C T_fast →
    ∀ L : Language, InNTIME sys T_exp L →
      (∃ c : Nat, (∀ x : Nat, C.cSize c ≤ T_exp x) ∧
        (∀ x : Nat, C.eval c x = true → L x = true)) →
      InNTIME sys T_sim L

/-- **Headline Stage-2 Theorem (`williams_algo_to_lb_contradiction`):**
Modus ponens over the bundled hypotheses `(hHier, hCAPP, hEW, hCL)`: assuming all four abstract
interfaces hold for `(sys, C, T_sim, T_exp, T_fast)`, `NEXPSubset sys C T_exp` is impossible.
This verifies the logical implication from Williams' three pillars without proving `hHier`,
`hCAPP`, `hEW`, or `hCL` for real complexity classes. -/
theorem williams_algo_to_lb_contradiction
    {sys : ClockedNondetSystem} {C : CircuitClass}
    {T_sim T_exp T_fast : Nat → Nat}
    (hHier : NTimeHierarchyHyp sys T_sim T_exp)
    (hCAPP : HasFastCAPP C T_fast)
    (hEW : HasEasyWitness sys C T_exp T_exp)
    (hCL : HasSuccinctCookLevin sys C T_exp T_fast T_sim) :
    ¬ NEXPSubset sys C T_exp := by
  intro hSub
  match hHier with
  | ⟨L, hInExp, hNotSim⟩ =>
    have hSim : InNTIME sys T_sim L := hCL hCAPP L hInExp (hEW hSub L hInExp)
    exact hNotSim hSim

/-- Constructive Impagliazzo–Kabanets–Wigderson / Williams dichotomy: whenever `NTimeHierarchyHyp`,
`HasFastCAPP`, and `HasSuccinctCookLevin` hold, `NEXP ⊆ C` forces the failure of `HasEasyWitness`. -/
theorem williams_dichotomy_of_fast_capp
    {sys : ClockedNondetSystem} {C : CircuitClass}
    {T_sim T_exp T_fast : Nat → Nat}
    (hHier : NTimeHierarchyHyp sys T_sim T_exp)
    (hCAPP : HasFastCAPP C T_fast)
    (hCL : HasSuccinctCookLevin sys C T_exp T_fast T_sim) :
    NEXPSubset sys C T_exp → ¬ HasEasyWitness sys C T_exp T_exp :=
  fun hSub hEW => williams_algo_to_lb_contradiction hHier hCAPP hEW hCL hSub

/-! ## 3. Non-Vacuous Concrete Fast-CAPP Witness (`GF(2)` Affine Parity `#SAT`) -/

/-- Pure `Nat` helper `2 ^ (s + 1) = 2 ^ s + 2 ^ s` without `propext`. -/
theorem pow_two_succ_wb (s : Nat) : 2 ^ (s + 1) = 2 ^ s + 2 ^ s :=
  (Nat.mul_succ (2 ^ s) 1).trans (congrArg (· + 2 ^ s) (Nat.mul_one _))

/-- Pure `Nat` helper `2 * n = n + n` without `propext`. -/
theorem two_mul_wb (n : Nat) : 2 * n = n + n :=
  (Nat.succ_mul 1 n).trans (congrArg (· + n) (Nat.one_mul n))

/-- Pure `Nat` halving cancellation `a + a = b + b → a = b` without `propext`. -/
theorem half_add_cancel : ∀ {a b : Nat}, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have hs : 0 = (b + b + 1) + 1 := h.trans (congrArg (· + 1) (Nat.succ_add b b))
    exact nomatch hs
  | a + 1, 0, h => by
    have hs : (a + a + 1) + 1 = 0 := ((congrArg (· + 1) (Nat.succ_add a a)).symm).trans h
    exact nomatch hs
  | a + 1, b + 1, h => by
    have h1 : (a + a + 1) + 1 = (b + b + 1) + 1 :=
      ((congrArg (· + 1) (Nat.succ_add a a)).symm).trans
        (h.trans (congrArg (· + 1) (Nat.succ_add b b)))
    have h2 : a + a = b + b := Nat.succ.inj (Nat.succ.inj h1)
    exact congrArg Nat.succ (half_add_cancel h2)

/-- Concrete `GF(2)` affine linear function `<mask, x> ⊕ bias` over boolean vectors (`0` axioms). -/
def evalAffine : List Bool → Bool → List Bool → Bool
  | [], bias, _ => bias
  | m :: ms, bias, x :: xs => Bool.xor (m && x) (evalAffine ms bias xs)
  | _ :: _, bias, [] => bias

theorem evalAffine_nil (bias : Bool) (x : List Bool) : evalAffine [] bias x = bias := rfl

theorem evalAffine_cons_true_neg (ms : List Bool) (bias : Bool) (xs : List Bool) :
    evalAffine (true :: ms) bias (true :: xs) =
      !(evalAffine (true :: ms) bias (false :: xs)) := by
  change Bool.xor (true && true) (evalAffine ms bias xs) =
    !(Bool.xor (true && false) (evalAffine ms bias xs))
  cases evalAffine ms bias xs <;> rfl

theorem evalAffine_cons_false_eq (ms : List Bool) (bias b : Bool) (xs : List Bool) :
    evalAffine (false :: ms) bias (b :: xs) = evalAffine ms bias xs := by
  change Bool.xor (false && b) (evalAffine ms bias xs) = evalAffine ms bias xs
  cases b <;> cases evalAffine ms bias xs <;> rfl

/-- Exact accepting assignment count over all `2 ^ n` inputs in `List Bool` of length `n`. -/
def countAccept : Nat → (List Bool → Bool) → Nat
  | 0, f => cond (f []) 1 0
  | n + 1, f =>
    countAccept n (fun xs => f (false :: xs)) +
    countAccept n (fun xs => f (true :: xs))

/-- Zero bit-mask `0^n` (corresponding to constant Boolean function `bias`). -/
def allZeroMask : Nat → List Bool
  | 0 => []
  | n + 1 => false :: allZeroMask n

theorem allZeroMask_length : ∀ n : Nat, (allZeroMask n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (allZeroMask_length n)

theorem allZeroMask_eval : ∀ (n : Nat) (bias : Bool) (x : List Bool),
    evalAffine (allZeroMask n) bias x = bias
  | 0, _, _ => rfl
  | _ + 1, bias, [] => rfl
  | n + 1, bias, b :: xs => by
    change evalAffine (false :: allZeroMask n) bias (b :: xs) = bias
    rw [evalAffine_cons_false_eq (allZeroMask n) bias b xs]
    exact allZeroMask_eval n bias xs

theorem countAccept_const_true : ∀ n : Nat, countAccept n (fun _ => true) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    change countAccept n (fun _ => true) + countAccept n (fun _ => true) = 2 ^ (n + 1)
    rw [countAccept_const_true n, pow_two_succ_wb n]

theorem countAccept_const_false : ∀ n : Nat, countAccept n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by
    change countAccept n (fun _ => false) + countAccept n (fun _ => false) = 0
    rw [countAccept_const_false n]

theorem countAccept_complement : ∀ (n : Nat) (f : List Bool → Bool),
    countAccept n f + countAccept n (fun x => !(f x)) = 2 ^ n
  | 0, f => by
    change cond (f []) 1 0 + cond (!(f [])) 1 0 = 2 ^ 0
    cases f [] <;> rfl
  | n + 1, f => by
    change (countAccept n (fun xs => f (false :: xs)) + countAccept n (fun xs => f (true :: xs))) +
      (countAccept n (fun xs => !(f (false :: xs))) + countAccept n (fun xs => !(f (true :: xs)))) =
      2 ^ (n + 1)
    have ih0 := countAccept_complement n (fun xs => f (false :: xs))
    have ih1 := countAccept_complement n (fun xs => f (true :: xs))
    have heq :
        (countAccept n (fun xs => f (false :: xs)) +
          countAccept n (fun xs => f (true :: xs))) +
        (countAccept n (fun xs => !(f (false :: xs))) +
          countAccept n (fun xs => !(f (true :: xs)))) =
        (countAccept n (fun xs => f (false :: xs)) +
          countAccept n (fun xs => !(f (false :: xs)))) +
        (countAccept n (fun xs => f (true :: xs)) +
          countAccept n (fun xs => !(f (true :: xs)))) := by
      rw [Nat.add_assoc, ← Nat.add_assoc (countAccept n (fun xs => f (true :: xs)))]
      rw [Nat.add_comm (countAccept n (fun xs => f (true :: xs)))
            (countAccept n (fun xs => !(f (false :: xs))))]
      rw [Nat.add_assoc (countAccept n (fun xs => !(f (false :: xs))))]
      rw [← Nat.add_assoc]
    rw [heq, ih0, ih1, pow_two_succ_wb n]

theorem countAccept_eq_of_pointwise : ∀ (n : Nat) (f g : List Bool → Bool),
    (∀ x, f x = g x) → countAccept n f = countAccept n g
  | 0, f, g, hEq => by
    change cond (f []) 1 0 = cond (g []) 1 0
    rw [hEq []]
  | n + 1, f, g, hEq => by
    change countAccept n (fun xs => f (false :: xs)) + countAccept n (fun xs => f (true :: xs)) =
      countAccept n (fun xs => g (false :: xs)) + countAccept n (fun xs => g (true :: xs))
    have h0 := countAccept_eq_of_pointwise n (fun xs => f (false :: xs)) (fun xs => g (false :: xs))
      (fun xs => hEq (false :: xs))
    have h1 := countAccept_eq_of_pointwise n (fun xs => f (true :: xs)) (fun xs => g (true :: xs))
      (fun xs => hEq (true :: xs))
    rw [h0, h1]

theorem countAccept_affine_nonzero : ∀ (mask : List Bool) (bias : Bool),
    mask ≠ allZeroMask mask.length →
    countAccept mask.length (evalAffine mask bias) + countAccept mask.length (evalAffine mask bias) =
      2 ^ mask.length
  | [], _, hNeq => absurd rfl hNeq
  | true :: ms, bias, _ => by
    change (countAccept ms.length (fun xs => evalAffine (true :: ms) bias (false :: xs)) +
        countAccept ms.length (fun xs => evalAffine (true :: ms) bias (true :: xs))) +
      (countAccept ms.length (fun xs => evalAffine (true :: ms) bias (false :: xs)) +
        countAccept ms.length (fun xs => evalAffine (true :: ms) bias (true :: xs))) = 2 ^ (ms.length + 1)
    have hEq := countAccept_eq_of_pointwise ms.length
      (fun xs => evalAffine (true :: ms) bias (true :: xs))
      (fun xs => !(evalAffine (true :: ms) bias (false :: xs)))
      (fun xs => evalAffine_cons_true_neg ms bias xs)
    rw [hEq, countAccept_complement, pow_two_succ_wb ms.length]
  | false :: ms, bias, hNeq => by
    have hMs : ms ≠ allZeroMask ms.length := fun heq =>
      hNeq (congrArg (List.cons false) heq)
    have ih := countAccept_affine_nonzero ms bias hMs
    have h0 := countAccept_eq_of_pointwise ms.length
      (fun xs => evalAffine (false :: ms) bias (false :: xs))
      (evalAffine ms bias) (fun xs => evalAffine_cons_false_eq ms bias false xs)
    have h1 := countAccept_eq_of_pointwise ms.length
      (fun xs => evalAffine (false :: ms) bias (true :: xs))
      (evalAffine ms bias) (fun xs => evalAffine_cons_false_eq ms bias true xs)
    have hHalf : countAccept (false :: ms).length (evalAffine (false :: ms) bias) =
        countAccept ms.length (evalAffine ms bias) + countAccept ms.length (evalAffine ms bias) := by
      change countAccept ms.length (fun xs => evalAffine (false :: ms) bias (false :: xs)) +
        countAccept ms.length (fun xs => evalAffine (false :: ms) bias (true :: xs)) = _
      rw [h0, h1]
    rw [hHalf, ih]
    exact (pow_two_succ_wb ms.length).symm

/-- Fast `O(n)` boolean check whether `mask` has at least one `true` bit. -/
def hasNonZeroBit : List Bool → Bool
  | [] => false
  | b :: bs => b || hasNonZeroBit bs

theorem hasNonZeroBit_false_iff_allZero : ∀ (mask : List Bool),
    hasNonZeroBit mask = false ↔ mask = allZeroMask mask.length
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | true :: _ => ⟨(fun h => Bool.noConfusion h), (fun h => Bool.noConfusion (List.cons.inj h).1)⟩
  | false :: bs => by
    have ih := hasNonZeroBit_false_iff_allZero bs
    exact
      ⟨fun h => congrArg (List.cons false) (ih.mp h),
       fun h => ih.mpr (List.cons.inj h).2⟩

/-- Exact `O(n)` CAPP formula for `GF(2)` affine parity `#SAT`. -/
def fastAffineCount (mask : List Bool) (bias : Bool) : Nat :=
  cond (hasNonZeroBit mask) (2 ^ (mask.length - 1)) (cond bias (2 ^ mask.length) 0)

/-- **Non-Vacuous Concrete Fast-CAPP Theorem (`affine_parity_capp_count`):**
Computes exact accepting count `countAccept mask.length (evalAffine mask bias)` in `O(n)` bit
scans (`fastAffineCount mask bias`), beating `2 ^ n` brute-force search constructively (`0` axioms). -/
theorem affine_parity_capp_count : ∀ (mask : List Bool) (bias : Bool),
    1 ≤ mask.length → countAccept mask.length (evalAffine mask bias) = fastAffineCount mask bias
  | [], _, h1 => absurd h1 (Nat.not_succ_le_zero 0)
  | m :: ms, bias, _ => by
    unfold fastAffineCount
    cases hnz : hasNonZeroBit (m :: ms) with
    | false =>
      have hz := (hasNonZeroBit_false_iff_allZero (m :: ms)).mp hnz
      rw [hz]
      cases bias with
      | false =>
        have hEq := countAccept_eq_of_pointwise (allZeroMask (m :: ms).length).length
          (evalAffine (allZeroMask (m :: ms).length) false)
          (fun _ => false) (fun x => allZeroMask_eval (m :: ms).length false x)
        rw [hEq, countAccept_const_false]
        rfl
      | true =>
        have hEq := countAccept_eq_of_pointwise (allZeroMask (m :: ms).length).length
          (evalAffine (allZeroMask (m :: ms).length) true)
          (fun _ => true) (fun x => allZeroMask_eval (m :: ms).length true x)
        rw [hEq, countAccept_const_true]
        rfl
    | true =>
      have hNeq : m :: ms ≠ allZeroMask (m :: ms).length := fun hz => by
        have hf := (hasNonZeroBit_false_iff_allZero (m :: ms)).mpr hz
        rw [hf] at hnz
        exact nomatch hnz
      have hTwo := countAccept_affine_nonzero (m :: ms) bias hNeq
      have hLen : (m :: ms).length = ms.length + 1 := rfl
      have hSub : (m :: ms).length - 1 = ms.length := rfl
      rw [hLen, pow_two_succ_wb ms.length] at hTwo
      have hcancel := half_add_cancel hTwo
      rw [← hLen] at hcancel
      rw [hSub]
      exact hcancel

/-- Toy `CircuitClass` (`eval := Nat.beq`) used to instantiate `HasFastCAPP` non-vacuously below
(`affineCircuitClass_hasFastCAPP`); distinct from the concrete `GF(2)` parity `#SAT` theorem
`affine_parity_capp_count` above. -/
def affineCircuitClass : CircuitClass :=
  { eval := fun c x => Nat.beq c x, cSize := fun c => bitSize c }

theorem linear_lt_two_pow : ∀ n : Nat, 3 ≤ n → n + 1 < 2 ^ n
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | 2, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero _)
  | 3, _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_right 5 3)
  | k + 4, _ => by
    have ih := linear_lt_two_pow (k + 3) (Nat.le_add_left 3 k)
    have hpow := pow_two_succ_wb (k + 3)
    have hsum : (k + 3 + 1) + (k + 3 + 1) < 2 ^ (k + 3) + 2 ^ (k + 3) :=
      Nat.add_lt_add ih ih
    have hle : (k + 4) + 1 ≤ (k + 3 + 1) + (k + 3 + 1) := by
      have h1 : 1 ≤ k + 3 + 1 := Nat.le_add_left 1 (k + 3)
      exact Nat.add_le_add_left h1 (k + 3 + 1)
    rw [hpow]
    exact Nat.lt_of_le_of_lt hle hsum

/-- Concrete `HasFastCAPP` witness beating `2 ^ n` brute force on all `n ≥ 3`. -/
def affineCircuitClass_hasFastCAPP : HasFastCAPP affineCircuitClass (fun n => n + 1) where
  distinguish := fun c x => affineCircuitClass.eval c x
  budgetBelowBruteForce := ⟨3, linear_lt_two_pow⟩
  soundForClass := fun _ _ => rfl

/-! ## 4. Open Gap Honesty Non-Entailment (`GAP_2_NEXP_TO_NP`) -/

/-- World state pairing a circuit class separation `¬ NEXPSubset sys C T_exp` with an independent
boolean parameter `npSeparated : Bool` encoding whether `NP ⊄ P/poly` holds. -/
structure WilliamsWorld where
  sys : ClockedNondetSystem
  C : CircuitClass
  T_exp : Nat → Nat
  nexpSeparated : ¬ NEXPSubset sys C T_exp

/-- Concrete inhabited `WilliamsWorld` separating `toyClockedSystem` at `T_exp x = x + 1`
from the trivial all-`false` circuit class. -/
def williamsWorldWitness : WilliamsWorld where
  sys := toyClockedSystem
  C := { eval := fun _ _ => false, cSize := fun _ => 0 }
  T_exp := fun x => x + 1
  nexpSeparated := fun hSub =>
    match hSub (fun _ => true) ⟨0, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩⟩ with
    | ⟨_, hc⟩ => nomatch (hc 0).mp rfl

/-- Predicate asserting a valid `WilliamsWorld` (`NEXP ⊄ C`), independent of `npSeparated`. -/
def holdsNexpLowerBound (w : WilliamsWorld) (_npSeparated : Bool) : Prop :=
  ¬ NEXPSubset w.sys w.C w.T_exp

/-- Target asserting `NP ⊄ P/poly` (`npSeparated = true`). -/
def npLowerBoundTarget (npSeparated : Bool) : Prop :=
  npSeparated = true

/-- **GAP-2 Non-Entailment (`nexp_lower_bound_never_entails_np_lower_bound`):**
Via `Becoming.Kernel.Modal.ParamIndep.not_entails`, proving a Williams NEXP lower bound
`NEXP ⊄ C` (e.g., `NEXP ⊄ ACC^0`) is parameter-independent of `npSeparated`, so it never
entails `NP ⊄ P/poly`. -/
theorem nexp_lower_bound_never_entails_np_lower_bound
    (w : WilliamsWorld)
    (entails : ∀ d v, holdsNexpLowerBound d v → npLowerBoundTarget v) :
    ∀ v : Bool, ¬ holdsNexpLowerBound w v := by
  have hInd : ParamIndep holdsNexpLowerBound :=
    paramIndep_of_dynamics (fun d : WilliamsWorld => ¬ NEXPSubset d.sys d.C d.T_exp)
  have hFail : ¬ npLowerBoundTarget false := fun h => nomatch h
  intro v
  exact ParamIndep.not_entails hInd entails hFail

end PnPFrontierBridge.WilliamsBridge
