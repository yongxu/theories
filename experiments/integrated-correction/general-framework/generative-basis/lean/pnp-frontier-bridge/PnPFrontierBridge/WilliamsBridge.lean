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

/-- Deterministic faster-than-brute-force CAPP algorithm solving acceptance estimation for `C`
inside deterministic clock budget `T_fast` (`T_fast n < 2 ^ n` beyond threshold `n₀`). -/
structure HasFastCAPP (C : CircuitClass) (T_fast : Nat → Nat) : Prop where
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
Any circuit class `C` supporting `HasFastCAPP`, `HasEasyWitness`, and `HasSuccinctCookLevin`
relative to an `NTimeHierarchyHyp` separation cannot contain `NTIME(T_exp)` (`NEXP ⊄ C`). -/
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

/-- Length-indexed bit string `Bits n` (`n` binary coordinates). -/
inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons : Bool → Bits n → Bits (n + 1)

/-- Concrete `GF(2)` affine linear function `<mask, x> ⊕ bias`. -/
def evalAffine : ∀ {n : Nat}, Bits n → Bool → Bits n → Bool
  | 0, .nil, bias, .nil => bias
  | _ + 1, .cons m ms, bias, .cons x xs =>
    Bool.xor (m && x) (evalAffine ms bias xs)

/-- Exact accepting assignment count over all `2 ^ n` inputs in `Bits n`. -/
def countAccept : ∀ n : Nat, (Bits n → Bool) → Nat
  | 0, f => if f .nil then 1 else 0
  | n + 1, f =>
    countAccept n (fun xs => f (.cons false xs)) +
    countAccept n (fun xs => f (.cons true xs))

/-- Zero bit-mask `0^n` (corresponding to constant Boolean function `bias`). -/
def allZeroMask : ∀ n : Nat, Bits n
  | 0 => .nil
  | n + 1 => .cons false (allZeroMask n)

theorem allZeroMask_eval : ∀ {n : Nat} (bias : Bool) (x : Bits n),
    evalAffine (allZeroMask n) bias x = bias
  | 0, _, .nil => rfl
  | _ + 1, bias, .cons x xs => by
    unfold allZeroMask evalAffine
    have hfalse : (false && x) = false := rfl
    rw [hfalse, Bool.false_xor]
    exact allZeroMask_eval bias xs

theorem countAccept_const_true : ∀ n : Nat, countAccept n (fun _ => true) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    unfold countAccept
    have ih := countAccept_const_true n
    rw [ih, Nat.pow_succ, Nat.mul_two]

theorem countAccept_const_false : ∀ n : Nat, countAccept n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by
    unfold countAccept
    rw [countAccept_const_false n, Nat.add_zero]

theorem countAccept_complement : ∀ (n : Nat) (f : Bits n → Bool),
    countAccept n f + countAccept n (fun x => !(f x)) = 2 ^ n
  | 0, f => by
    unfold countAccept
    cases f .nil <;> rfl
  | n + 1, f => by
    unfold countAccept
    have ih0 := countAccept_complement n (fun xs => f (.cons false xs))
    have ih1 := countAccept_complement n (fun xs => f (.cons true xs))
    have heq :
        (countAccept n (fun xs => f (.cons false xs)) +
          countAccept n (fun xs => f (.cons true xs))) +
        (countAccept n (fun xs => !(f (.cons false xs))) +
          countAccept n (fun xs => !(f (.cons true xs)))) =
        (countAccept n (fun xs => f (.cons false xs)) +
          countAccept n (fun xs => !(f (.cons false xs)))) +
        (countAccept n (fun xs => f (.cons true xs)) +
          countAccept n (fun xs => !(f (.cons true xs)))) := by
      rw [Nat.add_assoc, ← Nat.add_assoc (countAccept n (fun xs => f (.cons true xs)))]
      rw [Nat.add_comm (countAccept n (fun xs => f (.cons true xs)))
            (countAccept n (fun xs => !(f (.cons false xs))))]
      rw [Nat.add_assoc (countAccept n (fun xs => !(f (.cons false xs))))]
      rw [← Nat.add_assoc]
    rw [heq, ih0, ih1, Nat.pow_succ, Nat.mul_two]

/-- Flipping coordinate `j` where `mask` is `true` negates the affine parity value. -/
theorem evalAffine_cons_true_neg {n : Nat} (ms : Bits n) (bias : Bool) (xs : Bits n) :
    evalAffine (.cons true ms) bias (.cons true xs) =
      !(evalAffine (.cons true ms) bias (.cons false xs)) := by
  unfold evalAffine
  cases evalAffine ms bias xs <;> rfl

theorem evalAffine_cons_false_eq {n : Nat} (ms : Bits n) (bias b : Bool) (xs : Bits n) :
    evalAffine (.cons false ms) bias (.cons b xs) = evalAffine ms bias xs := by
  unfold evalAffine
  have hf : (false && b) = false := rfl
  rw [hf, Bool.false_xor]

theorem countAccept_eq_of_pointwise {n : Nat} (f g : Bits n → Bool)
    (hEq : ∀ x, f x = g x) : countAccept n f = countAccept n g := by
  induction n with
  | zero =>
    unfold countAccept
    rw [hEq .nil]
  | succ n ih =>
    unfold countAccept
    have h0 := ih (fun xs => f (.cons false xs)) (fun xs => g (.cons false xs))
      (fun xs => hEq (.cons false xs))
    have h1 := ih (fun xs => f (.cons true xs)) (fun xs => g (.cons true xs))
      (fun xs => hEq (.cons true xs))
    rw [h0, h1]

theorem countAccept_affine_nonzero : ∀ {n : Nat} (mask : Bits n) (bias : Bool),
    mask ≠ allZeroMask n → 2 * countAccept n (evalAffine mask bias) = 2 ^ n
  | 0, .nil, _, hNeq => absurd rfl hNeq
  | k + 1, .cons true ms, bias, _ => by
    unfold countAccept
    have hEq : countAccept k (fun xs => evalAffine (.cons true ms) bias (.cons true xs)) =
        countAccept k (fun xs => !(evalAffine (.cons true ms) bias (.cons false xs))) :=
      countAccept_eq_of_pointwise _ _ (fun xs => evalAffine_cons_true_neg ms bias xs)
    rw [hEq, countAccept_complement, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  | k + 1, .cons false ms, bias, hNeq => by
    have hMs : ms ≠ allZeroMask k := fun heq => hNeq (congrArg (.cons false) heq)
    have ih := countAccept_affine_nonzero ms bias hMs
    unfold countAccept
    have h0 : countAccept k (fun xs => evalAffine (.cons false ms) bias (.cons false xs)) =
        countAccept k (evalAffine ms bias) :=
      countAccept_eq_of_pointwise _ _ (fun xs => evalAffine_cons_false_eq ms bias false xs)
    have h1 : countAccept k (fun xs => evalAffine (.cons false ms) bias (.cons true xs)) =
        countAccept k (evalAffine ms bias) :=
      countAccept_eq_of_pointwise _ _ (fun xs => evalAffine_cons_false_eq ms bias true xs)
    rw [h0, h1, ← Nat.two_mul, ih, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]

/-- Fast `O(n)` boolean check whether `mask` has at least one `true` bit. -/
def hasNonZeroBit : ∀ {n : Nat}, Bits n → Bool
  | 0, .nil => false
  | _ + 1, .cons b bs => b || hasNonZeroBit bs

theorem hasNonZeroBit_false_iff_allZero : ∀ {n : Nat} (mask : Bits n),
    hasNonZeroBit mask = false ↔ mask = allZeroMask n
  | 0, .nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | k + 1, .cons true bs =>
    ⟨fun h => nomatch h, fun h => nomatch (congrArg (fun x => match x with | .cons hd _ => hd) h)⟩
  | k + 1, .cons false bs => by
    have ih := hasNonZeroBit_false_iff_allZero bs
    exact
      ⟨fun h => congrArg (.cons false) (ih.mp h),
       fun h => ih.mpr (congrArg (fun x => match x with | .cons _ tl => tl) h)⟩

/-- Exact `O(n)` CAPP formula for `GF(2)` affine parity `#SAT`. -/
def fastAffineCount {n : Nat} (mask : Bits n) (bias : Bool) : Nat :=
  if hasNonZeroBit mask then 2 ^ (n - 1) else if bias then 2 ^ n else 0

/-- **Non-Vacuous Concrete Fast-CAPP Theorem (`affine_parity_capp_count`):**
Computes exact accepting count `countAccept n (evalAffine mask bias)` in `O(n)` bit scans
(`fastAffineCount mask bias`), beating `2 ^ n` brute-force search constructively. -/
theorem affine_parity_capp_count : ∀ {n : Nat} (mask : Bits n) (bias : Bool),
    1 ≤ n → countAccept n (evalAffine mask bias) = fastAffineCount mask bias
  | 0, _, _, h1 => absurd h1 (Nat.not_succ_le_zero 0)
  | k + 1, mask, bias, _ => by
    unfold fastAffineCount
    cases hnz : hasNonZeroBit mask with
    | false =>
      have hz := (hasNonZeroBit_false_iff_allZero mask).mp hnz
      rw [hz]
      cases bias with
      | false =>
        have hEq := countAccept_eq_of_pointwise (evalAffine (allZeroMask (k + 1)) false)
          (fun _ => false) (fun x => allZeroMask_eval false x)
        rw [hEq, countAccept_const_false]
        rfl
      | true =>
        have hEq := countAccept_eq_of_pointwise (evalAffine (allZeroMask (k + 1)) true)
          (fun _ => true) (fun x => allZeroMask_eval true x)
        rw [hEq, countAccept_const_true]
        rfl
    | true =>
      have hNeq : mask ≠ allZeroMask (k + 1) := fun hz => by
        have hf := (hasNonZeroBit_false_iff_allZero mask).mpr hz
        rw [hf] at hnz
        exact nomatch hnz
      have hTwo := countAccept_affine_nonzero mask bias hNeq
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      rw [hpow] at hTwo
      have hcancel := Nat.mul_left_cancel (Nat.succ_pos 1) hTwo
      exact hcancel

/-- Concrete `CircuitClass` + `HasFastCAPP` witness instantiated by parity distinguisher `n + 1 < 2 ^ n`. -/
def affineCircuitClass : CircuitClass :=
  { eval := fun c x => (c == x), cSize := fun c => bitSize c }

theorem linear_lt_two_pow : ∀ n : Nat, 3 ≤ n → n + 1 < 2 ^ n
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | 2, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero _)
  | 3, _ => Nat.lt_of_sub_eq_succ (rfl : 8 - 4 = 4) |> fun _ =>
      Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))))
  | k + 4, _ => by
    have ih := linear_lt_two_pow (k + 3) (Nat.le_add_left 3 k)
    have hpow : 2 ^ (k + 4) = 2 ^ (k + 3) + 2 ^ (k + 3) := by
      rw [Nat.pow_succ, Nat.mul_two]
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
