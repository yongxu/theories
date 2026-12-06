import ObservationalChannels.ObservationalFidelity
import OperationalSpace.Base
import ObservationalChannels.ClassicalL2
import Becoming.Kernel.Modal
import CryptoClosure.CommitmentAndAntiRewrite
import Mathlib.Tactic

/-!
# Cryptography Closure Module 3 — Resource-Bounded Computational Indistinguishability (`CryptoClosure.ComputationalIndistinguishability`)

`FPC3` Layer `L2` (Mathlib Std 3 axioms only: `Classical.choice`, `Quot.sound`, `propext`;
zero `UniversalKernel` imports).

Closes the **Resource-Bounded / Computational Indistinguishability (`CompIndist`)** boundary and
separates it cleanly from information-theoretic distinguishability (`ObservationalFidelity.tvDist` /
`OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace.baseDist`):

1. **Distinguishing Advantage & `CompIndist` Algebra:**
   - `acceptProb`, `distAdv`, `CompIndist 𝒟 ε μ ν`;
   - Anti-monotonicity in observer class (`compIndist_anti_class`), hybrid triangle inequality
     (`compIndist_triangle`), and budget-preserving post-processing / computational DPI
     (`compIndist_postprocess`).
2. **Exact Information-Theoretic Ceiling & Scheffé Attainment (Aligned with `FPC2`):**
   - `distAdv_le_tvDist` & `distAdv_le_baseDist` (every distinguisher's advantage is bounded by `tvDist`
     and `OperationalSpace` base distance);
   - `distAdv_optimalDistinguisher_eq_tvDist` (exact attainment by `optimalDistinguisher`);
   - `unbounded_compIndist_iff_tvDist_le` (`CompIndist Set.univ ε μ ν ↔ tvDist μ ν ≤ ε`).
3. **Steganographic / Deceptive Facade Wall (`parity_steganography_wall`):**
   - Over `Fin n → Bool` (`1 ≤ n`), `parityDist n hn false` and `parityDist n hn true` have maximal
     information-theoretic distance `tvDist = 1` (disjoint supports), yet EVERY `< n`-coordinate
     resource-bounded observer (`D ∈ QueryBounded n (n - 1)`) has exact distinguishing advantage `0`
     (`CompIndist (QueryBounded n (n - 1)) 0`), while widening budget to `n` achieves advantage `1`.
4. **Resolving Module 1's Commitment Trade-Off via Bounded Hiding (`bounded_hiding_and_perfect_binding_coexist`):**
   - `parityBoundedCommit n` satisfies BOTH `PerfectBinding` AND exact `0`-advantage computational
     hiding against every `n`-query observer (`CompHiding ... (QueryBounded (n + 1) n) 0`), while
     an unbounded `(n + 1)`-query observer separates commitments with `tvDist = 1`.

Rule 2 boundary: `QueryBounded` models an exact finite query-complexity restriction; whether real
adversaries (e.g., polynomial-time circuits or trained neural models) fall inside a given class `𝒟`
is an empirical/complexity premise outside the theorem.
-/

namespace CryptoClosure

open scoped BigOperators
open Classical
open ObservationalFidelity

/-! ## Section 1: Resource-Bounded Distinguishing Advantage & `CompIndist` Algebra -/

/-- Acceptance probability `Pr_{y ∼ μ}[D y = true]` of a Boolean distinguisher `D` on finite `Y`. -/
noncomputable def acceptProb {Y : Type*} [Fintype Y]
    (μ : FinDist Y) (D : Y → Bool) : ℝ :=
  ∑ y : Y, if D y then μ.w y else 0

/-- Distinguishing advantage `|Pr_μ[D = true] - Pr_ν[D = true]|`. -/
noncomputable def distAdv {Y : Type*} [Fintype Y]
    (μ ν : FinDist Y) (D : Y → Bool) : ℝ :=
  |acceptProb μ D - acceptProb ν D|

/-- **Resource-Bounded / Computational Indistinguishability (`CompIndist`):**
`μ` and `ν` are `(𝒟, ε)`-indistinguishable iff every distinguisher `D ∈ 𝒟` achieves advantage `≤ ε`. -/
def CompIndist {Y : Type*} [Fintype Y]
    (𝒟 : Set (Y → Bool)) (ε : ℝ) (μ ν : FinDist Y) : Prop :=
  ∀ D ∈ 𝒟, distAdv μ ν D ≤ ε

theorem distAdv_nonneg {Y : Type*} [Fintype Y] (μ ν : FinDist Y) (D : Y → Bool) :
    0 ≤ distAdv μ ν D :=
  abs_nonneg _

theorem distAdv_self {Y : Type*} [Fintype Y] (μ : FinDist Y) (D : Y → Bool) :
    distAdv μ μ D = 0 := by
  simp [distAdv]

theorem distAdv_symm {Y : Type*} [Fintype Y] (μ ν : FinDist Y) (D : Y → Bool) :
    distAdv μ ν D = distAdv ν μ D := by
  unfold distAdv
  rw [abs_sub_comm]

theorem distAdv_triangle {Y : Type*} [Fintype Y] (μ ρ ν : FinDist Y) (D : Y → Bool) :
    distAdv μ ν D ≤ distAdv μ ρ D + distAdv ρ ν D := by
  unfold distAdv
  exact abs_sub_le (acceptProb μ D) (acceptProb ρ D) (acceptProb ν D)

/-- Tightening the observer resource class preserves `CompIndist`. -/
theorem compIndist_anti_class {Y : Type*} [Fintype Y]
    {𝒟₁ 𝒟₂ : Set (Y → Bool)} (hSub : 𝒟₁ ⊆ 𝒟₂) {ε : ℝ} {μ ν : FinDist Y}
    (hInd : CompIndist 𝒟₂ ε μ ν) : CompIndist 𝒟₁ ε μ ν :=
  fun D hD => hInd D (hSub hD)

/-- **Hybrid Triangle Inequality (`compIndist_triangle`):** advantages add across hybrid steps. -/
theorem compIndist_triangle {Y : Type*} [Fintype Y]
    {𝒟 : Set (Y → Bool)} {ε₁ ε₂ : ℝ} {μ ρ ν : FinDist Y}
    (h₁ : CompIndist 𝒟 ε₁ μ ρ) (h₂ : CompIndist 𝒟 ε₂ ρ ν) :
    CompIndist 𝒟 (ε₁ + ε₂) μ ν :=
  fun D hD => le_trans (distAdv_triangle μ ρ ν D) (add_le_add (h₁ D hD) (h₂ D hD))

/-- Pushforward acceptance probability identity: `Pr_{f_* μ}[D] = Pr_μ[D ∘ f]`. -/
theorem acceptProb_pushforward {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (μ : FinDist X) (D : Y → Bool) :
    acceptProb (pushforward f μ) D = acceptProb μ (fun x => D (f x)) := by
  unfold acceptProb pushforward FiniteProb.pushforward
  dsimp only
  calc ∑ y : Y, (if D y then ∑ x : X, if f x = y then μ.w x else 0 else 0)
      = ∑ y : Y, ∑ x : X, if D y ∧ f x = y then μ.w x else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with hD
          · refine Finset.sum_congr rfl fun x _ => ?_
            simp [hD]
          · symm
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [hD]
    _ = ∑ x : X, ∑ y : Y, if D y ∧ f x = y then μ.w x else 0 := Finset.sum_comm
    _ = ∑ x : X, if D (f x) then μ.w x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hEq : (∑ y : Y, if D y ∧ f x = y then μ.w x else 0) =
              ∑ y : Y, if y = f x then (if D (f x) then μ.w x else 0) else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hfy : y = f x
            · subst hfy; simp
            · have hne : f x ≠ y := fun h => hfy h.symm
              simp [hfy, hne]
          rw [hEq, Finset.sum_ite_eq' Finset.univ (f x)]
          simp

/-- **Computational Data-Processing Inequality (`compIndist_postprocess`):**
any post-processing map `f : X → Y` whose pullback maps `𝒟'` into `𝒟` preserves `CompIndist`. -/
theorem compIndist_postprocess {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) {𝒟 : Set (X → Bool)} {𝒟' : Set (Y → Bool)}
    (hPull : ∀ D ∈ 𝒟', (fun x => D (f x)) ∈ 𝒟)
    {ε : ℝ} {μ ν : FinDist X} (hInd : CompIndist 𝒟 ε μ ν) :
    CompIndist 𝒟' ε (pushforward f μ) (pushforward f ν) := by
  intro D hD
  unfold distAdv
  rw [acceptProb_pushforward, acceptProb_pushforward]
  exact hInd (fun x => D (f x)) (hPull D hD)

/-! ## Section 2: Exact Information-Theoretic Ceiling & Scheffé Attainment -/

/-- Signed difference sum on the accepting region `{y | D y = true}` equals negative signed sum
on the rejecting region `{y | D y = false}`. -/
theorem accept_diff_add_reject_diff {Y : Type*} [Fintype Y]
    (μ ν : FinDist Y) (D : Y → Bool) :
    (∑ y : Y, if D y then (μ.w y - ν.w y) else 0) +
    (∑ y : Y, if !D y then (μ.w y - ν.w y) else 0) = 0 := by
  rw [← Finset.sum_add_distrib]
  have hPoint : ∀ y : Y,
      (if D y then (μ.w y - ν.w y) else 0) + (if !D y then (μ.w y - ν.w y) else 0) =
      μ.w y - ν.w y := by
    intro y
    cases D y <;> simp
  simp_rw [hPoint, Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]

/-- **Universal Information-Theoretic Upper Bound (`distAdv_le_tvDist`):**
Every distinguisher `D : Y → Bool` (regardless of computational resources) obeys
`distAdv μ ν D ≤ tvDist μ ν`. -/
theorem distAdv_le_tvDist {Y : Type*} [Fintype Y]
    (μ ν : FinDist Y) (D : Y → Bool) :
    distAdv μ ν D ≤ tvDist μ ν := by
  have hDiff : acceptProb μ D - acceptProb ν D =
      ∑ y : Y, if D y then (μ.w y - ν.w y) else 0 := by
    unfold acceptProb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases D y <;> simp
  have hZero := accept_diff_add_reject_diff μ ν D
  have hNeg : ∑ y : Y, (if !D y then (μ.w y - ν.w y) else 0) =
      -(∑ y : Y, if D y then (μ.w y - ν.w y) else 0) := by linarith
  have hAbsPos : |∑ y : Y, if D y then (μ.w y - ν.w y) else 0| ≤
      ∑ y : Y, if D y then |μ.w y - ν.w y| else 0 := by
    calc |∑ y : Y, if D y then (μ.w y - ν.w y) else 0|
        ≤ ∑ y : Y, |if D y then (μ.w y - ν.w y) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Y, if D y then |μ.w y - ν.w y| else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          cases D y <;> simp
  have hAbsNeg : |∑ y : Y, if D y then (μ.w y - ν.w y) else 0| ≤
      ∑ y : Y, if !D y then |μ.w y - ν.w y| else 0 := by
    rw [← abs_neg, ← hNeg]
    calc |∑ y : Y, if !D y then (μ.w y - ν.w y) else 0|
        ≤ ∑ y : Y, |if !D y then (μ.w y - ν.w y) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Y, if !D y then |μ.w y - ν.w y| else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          cases D y <;> simp
  have hSum : (∑ y : Y, if D y then |μ.w y - ν.w y| else 0) +
      (∑ y : Y, if !D y then |μ.w y - ν.w y| else 0) = ∑ y : Y, |μ.w y - ν.w y| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases D y <;> simp
  unfold distAdv tvDist FiniteProb.tvDist
  rw [hDiff]
  linarith

/-- Join onto Core Kernel II (`OperationalSpace.Models.ClassicalL2`): distinguishing advantage is
bounded above by the intrinsic operational `baseDist`. -/
theorem distAdv_le_baseDist {Y : Type*} [Fintype Y]
    (μ ν : FinDist Y) (D : Y → Bool) :
    distAdv μ ν D ≤
      (OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Y).baseDist
        (OperationalSpace.Models.ClassicalL2.finDistToState μ).val
        (OperationalSpace.Models.ClassicalL2.finDistToState ν).val := by
  rw [OperationalSpace.Models.ClassicalL2.classical_baseDist_eq_tvDist]
  exact distAdv_le_tvDist μ ν D

/-- Scheffé / Neyman–Pearson optimal unbounded distinguisher `D*(y) := (ν y ≤ μ y)`. -/
noncomputable def optimalDistinguisher {Y : Type*} [Fintype Y]
    (μ ν : FinDist Y) : Y → Bool :=
  fun y => decide (ν.w y ≤ μ.w y)

/-- **Exact Scheffé Attainment (`distAdv_optimalDistinguisher_eq_tvDist`):**
`optimalDistinguisher μ ν` achieves `distAdv = tvDist μ ν` exactly. -/
theorem distAdv_optimalDistinguisher_eq_tvDist {Y : Type*} [Fintype Y]
    (μ ν : FinDist Y) :
    distAdv μ ν (optimalDistinguisher μ ν) = tvDist μ ν := by
  let D := optimalDistinguisher μ ν
  have hDiff : acceptProb μ D - acceptProb ν D =
      ∑ y : Y, if D y then (μ.w y - ν.w y) else 0 := by
    unfold acceptProb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases D y <;> simp
  have hPos : ∑ y : Y, (if D y then (μ.w y - ν.w y) else 0) =
      ∑ y : Y, if D y then |μ.w y - ν.w y| else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : ν.w y ≤ μ.w y
    · have hD : D y = true := decide_eq_true h
      simp [hD, abs_of_nonneg (sub_nonneg.mpr h)]
    · have hD : D y = false := decide_eq_false h
      simp [hD]
  have hNeg : -(∑ y : Y, if !D y then (μ.w y - ν.w y) else 0) =
      ∑ y : Y, if !D y then |μ.w y - ν.w y| else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : ν.w y ≤ μ.w y
    · have hD : D y = true := decide_eq_true h
      simp [hD]
    · have hD : D y = false := decide_eq_false h
      have hlt : μ.w y - ν.w y < 0 := sub_neg.mpr (lt_of_not_ge h)
      simp [hD, abs_of_neg hlt]
  have hZero := accept_diff_add_reject_diff μ ν D
  have hSum : (∑ y : Y, if D y then |μ.w y - ν.w y| else 0) +
      (∑ y : Y, if !D y then |μ.w y - ν.w y| else 0) = ∑ y : Y, |μ.w y - ν.w y| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases D y <;> simp
  have hNonneg : 0 ≤ ∑ y : Y, if D y then (μ.w y - ν.w y) else 0 := by
    rw [hPos]
    exact Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  unfold distAdv tvDist FiniteProb.tvDist
  rw [hDiff, abs_of_nonneg hNonneg]
  linarith

/-- **Unbounded Equivalence (`unbounded_compIndist_iff_tvDist_le`):**
Against ALL unbounded distinguishers (`Set.univ`), `CompIndist` coincides identically with
`tvDist μ ν ≤ ε`. -/
theorem unbounded_compIndist_iff_tvDist_le {Y : Type*} [Fintype Y]
    (ε : ℝ) (μ ν : FinDist Y) :
    CompIndist Set.univ ε μ ν ↔ tvDist μ ν ≤ ε := by
  constructor
  · intro h
    rw [← distAdv_optimalDistinguisher_eq_tvDist μ ν]
    exact h (optimalDistinguisher μ ν) (Set.mem_univ _)
  · intro h D _
    exact le_trans (distAdv_le_tvDist μ ν D) h

/-! ## Section 3: Resource-Bounded Query Class & Steganographic Facade Separation Wall -/

/-- A distinguisher `D : (Fin n → Bool) → Bool` depends only on coordinates in `S : Finset (Fin n)`. -/
def DependsOn {n : ℕ} (S : Finset (Fin n)) (D : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → D x = D y

/-- Resource-bounded observer class `QueryBounded n k`: Boolean distinguishers reading at most
`k` of the `n` coordinates (juntas of size `≤ k`). -/
def QueryBounded (n k : ℕ) : Set ((Fin n → Bool) → Bool) :=
  { D | ∃ S : Finset (Fin n), S.card ≤ k ∧ DependsOn S D }

/-- Bitwise parity of an `n`-bit string `x : Fin n → Bool`. -/
def bitParity {n : ℕ} (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- Flip coordinate `j` of an `n`-bit string `x`. -/
def flipBit {n : ℕ} (j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x j (!(x j))

theorem flipBit_involutive {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    flipBit j (flipBit j x) = x := by
  funext i
  by_cases h : i = j
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem flipBit_other {n : ℕ} {j i : Fin n} (hNe : i ≠ j) (x : Fin n → Bool) :
    flipBit j x i = x i :=
  Function.update_of_ne hNe _ x

theorem foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (b : Bool) :
    l.foldl (fun acc a => xor acc (f a)) b =
    xor b (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor b (f a)), ih (f a), Bool.xor_assoc]

theorem foldl_xor_eq_of_not_mem {α : Type*} [DecidableEq α] (l : List α)
    (j : α) (hj : j ∉ l) (f : α → Bool) (b : Bool) :
    l.foldl (fun acc x => xor acc (if x = j then !(f x) else f x)) b =
    l.foldl (fun acc x => xor acc (f x)) b := by
  induction l generalizing b with
  | nil => rfl
  | cons u us ih =>
    have hu : u ≠ j := fun h => hj (h ▸ List.mem_cons_self)
    have hNot : j ∉ us := fun h => hj (List.mem_cons_of_mem u h)
    simp only [List.foldl_cons, if_neg hu]
    exact ih hNot _

theorem foldl_xor_flip_mem {α : Type*} [DecidableEq α] (l : List α) (hNodup : l.Nodup)
    (j : α) (hj : j ∈ l) (f : α → Bool) :
    l.foldl (fun acc a => xor acc (if a = j then !(f a) else f a)) false =
    !(l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l with
  | nil => simp at hj
  | cons a t ih =>
    rw [List.nodup_cons] at hNodup
    simp only [List.foldl_cons, Bool.false_xor]
    by_cases haj : a = j
    · subst haj
      have hRest := foldl_xor_eq_of_not_mem t a hNodup.1 f (!(f a))
      rw [if_pos rfl, hRest, foldl_xor_init t f (!(f a)), foldl_xor_init t f (f a)]
      cases f a <;> cases t.foldl (fun acc x => xor acc (f x)) false <;> rfl
    · have hj' : j ∈ t := by
        rcases List.mem_cons.mp hj with rfl | ht
        · exact absurd rfl haj
        · exact ht
      rw [if_neg haj, foldl_xor_init t _ (f a), foldl_xor_init t f (f a), ih hNodup.2 hj']
      cases f a <;> cases t.foldl (fun acc x => xor acc (f x)) false <;> rfl

/-- Flipping any coordinate `j : Fin n` strictly flips `bitParity`. -/
theorem bitParity_flipBit {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    bitParity (flipBit j x) = !(bitParity x) := by
  unfold bitParity
  have hFun : (fun i : Fin n => flipBit j x i) = fun i => if i = j then !(x i) else x i := by
    funext i
    by_cases h : i = j
    · subst h; simp [flipBit]
    · simp [flipBit, h]
  simp_rw [hFun]
  exact foldl_xor_flip_mem (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j) x

/-- Number of `n`-bit strings of parity `b` equals `2 ^ (n - 1)` for every `1 ≤ n`. -/
theorem card_parity_eq {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => bitParity x = b)).card = 2 ^ (n - 1) := by
  let j₀ : Fin n := ⟨0, hn⟩
  let S_b := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => bitParity x = b)
  let S_nb := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => bitParity x = !b)
  have hSame : S_b.card = S_nb.card := by
    refine Finset.card_bij (fun x _ => flipBit j₀ x) ?_ ?_ ?_
    · intro x hx
      simp only [S_b, S_nb, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [bitParity_flipBit, hx]
    · intro x₁ _ x₂ _ hEq
      have := congrArg (flipBit j₀) hEq
      rwa [flipBit_involutive, flipBit_involutive] at this
    · intro y hy
      refine ⟨flipBit j₀ y, ?_, flipBit_involutive j₀ y⟩
      simp only [S_b, S_nb, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [bitParity_flipBit, hy, Bool.not_not]
  have hDisj : Disjoint S_b S_nb := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S_b, S_nb, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hEq : b = !b := hx1.symm.trans hx2
    cases b <;> exact Bool.noConfusion hEq
  have hUnion : S_b ∪ S_nb = Finset.univ := by
    ext x
    simp only [S_b, S_nb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases h : bitParity x <;> cases b <;> simp
  have hTot : S_b.card + S_nb.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hPow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have hEq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hEq, pow_succ]
    omega
  rw [← hSame, hPow] at hTot
  change S_b.card = 2 ^ (n - 1)
  omega

/-- Uniform distribution over all `n`-bit strings of fixed parity `b : Bool` (`1 ≤ n`). -/
noncomputable def parityDist (n : ℕ) (hn : 1 ≤ n) (b : Bool) : FinDist (Fin n → Bool) where
  w x := if bitParity x = b then (1 : ℝ) / (2 ^ (n - 1) : ℝ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_eq_one := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, card_parity_eq hn b]
    have hPos : (2 ^ (n - 1) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- **Information-Theoretic Separation:** `parityDist n hn false` and `parityDist n hn true` have
maximal total variation distance `1` (disjoint supports). -/
theorem tvDist_parityDist_eq_one {n : ℕ} (hn : 1 ≤ n) :
    tvDist (parityDist n hn false) (parityDist n hn true) = 1 := by
  unfold tvDist FiniteProb.tvDist
  have hPoint : ∀ x : Fin n → Bool,
      |(parityDist n hn false).w x - (parityDist n hn true).w x| =
      (parityDist n hn false).w x + (parityDist n hn true).w x := by
    intro x
    unfold parityDist
    dsimp only
    cases h : bitParity x
    · simp only [↓reduceIte, Bool.false_eq_true, sub_zero, add_zero]
      exact abs_of_nonneg (by positivity)
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_sub, zero_add, abs_neg]
      exact abs_of_nonneg (by positivity)
  simp_rw [hPoint, Finset.sum_add_distrib, (parityDist n hn false).sum_eq_one,
    (parityDist n hn true).sum_eq_one]
  norm_num

/-- **Steganographic / Deceptive Facade Wall (`parity_steganography_wall`):**
For EVERY `n ≥ 1`:
1. Information-theoretic distance is maximal: `tvDist (parityDist n hn false) (parityDist n hn true) = 1`;
2. Every resource-bounded observer reading at most `n - 1` coordinates (`QueryBounded n (n - 1)`)
   has EXACT distinguishing advantage `0` (`CompIndist (QueryBounded n (n - 1)) 0`);
3. Widening the observer budget to `n` (`bitParity ∈ QueryBounded n n`) recovers maximal advantage `1`. -/
theorem parity_steganography_wall {n : ℕ} (hn : 1 ≤ n) :
    tvDist (parityDist n hn false) (parityDist n hn true) = 1 ∧
    CompIndist (QueryBounded n (n - 1)) 0 (parityDist n hn false) (parityDist n hn true) ∧
    (bitParity ∈ QueryBounded n n ∧
      distAdv (parityDist n hn false) (parityDist n hn true) bitParity = 1) := by
  refine ⟨tvDist_parityDist_eq_one hn, ?_, ?_, ?_⟩
  · intro D ⟨S, hCard, hDep⟩
    have hLt : S.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hSub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, fun hEq => by rw [hEq] at hLt; exact lt_irrefl _ hLt⟩
    obtain ⟨j, _, hjNot⟩ := Finset.exists_of_ssubset hSub
    have hDFlip : ∀ x, D (flipBit j x) = D x := fun x =>
      hDep (flipBit j x) x fun i hi => flipBit_other (fun hEq => by subst hEq; exact hjNot hi) x
    have hAcc : acceptProb (parityDist n hn false) D = acceptProb (parityDist n hn true) D := by
      unfold acceptProb
      refine Finset.sum_bij (fun x _ => flipBit j x) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq
        have := congrArg (flipBit j) hEq
        rwa [flipBit_involutive, flipBit_involutive] at this
      · intro y _; exact ⟨flipBit j y, Finset.mem_univ _, flipBit_involutive j y⟩
      · intro x _
        rw [hDFlip x]
        unfold parityDist
        dsimp only
        rw [bitParity_flipBit]
        cases bitParity x <;> simp
    unfold distAdv
    rw [hAcc, sub_self, abs_zero]
  · refine ⟨Finset.univ, by simp, fun x y hxy => ?_⟩
    have hEq : x = y := funext fun i => hxy i (Finset.mem_univ i)
    rw [hEq]
  · have hAccFalse : acceptProb (parityDist n hn false) bitParity = 0 := by
      unfold acceptProb parityDist
      dsimp only
      refine Finset.sum_eq_zero fun x _ => ?_
      cases bitParity x <;> simp
    have hAccTrue : acceptProb (parityDist n hn true) bitParity = 1 := by
      unfold acceptProb
      have hEq : (∑ x : Fin n → Bool, if bitParity x then (parityDist n hn true).w x else 0) =
          ∑ x : Fin n → Bool, (parityDist n hn true).w x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold parityDist; dsimp only
        cases bitParity x <;> simp
      rw [hEq, (parityDist n hn true).sum_eq_one]
    unfold distAdv
    rw [hAccFalse, hAccTrue]
    norm_num

/-! ## Section 4: Computational Hiding + Perfect Binding Coexistence Witness -/

/-- Uniform distribution on any nonempty finite type `R`. -/
noncomputable def unifDist (R : Type*) [Fintype R] [Nonempty R] : FinDist R where
  w _ := (1 : ℝ) / (Fintype.card R : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hPos : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp

/-- Commitment distribution induced by committing `m` with uniform randomness `r ∼ unifDist R`. -/
noncomputable def commitDist {M R C : Type*} [Fintype R] [Nonempty R] [Fintype C]
    (S : CommitScheme M R C) (m : M) : FinDist C :=
  pushforward (S.commit m) (unifDist R)

/-- **Resource-Bounded Computational Hiding (`CompHiding`):**
commitments of any two messages `m₁, m₂` are `(𝒟, ε)`-indistinguishable. -/
def CompHiding {M R C : Type*} [Fintype R] [Nonempty R] [Fintype C]
    (S : CommitScheme M R C) (𝒟 : Set (C → Bool)) (ε : ℝ) : Prop :=
  ∀ m₁ m₂ : M, CompIndist 𝒟 ε (commitDist S m₁) (commitDist S m₂)

/-- Parity-masked commitment `Bool → (Fin n → Bool) → (Fin (n + 1) → Bool)`:
coordinate `0` stores `m ⊕ bitParity r`, coordinates `i + 1` store `r i`. -/
def parityBoundedCommit (n : ℕ) : CommitScheme Bool (Fin n → Bool) (Fin (n + 1) → Bool) where
  commit m r i := if h : i.val = 0 then xor m (bitParity r) else r ⟨i.val - 1, by omega⟩
  verify c m r :=
    decide (c = fun i => if h : i.val = 0 then xor m (bitParity r) else r ⟨i.val - 1, by omega⟩)
  correct m r := decide_eq_true rfl

theorem bitParity_parityBoundedCommit {n : ℕ} (m : Bool) (r : Fin n → Bool) :
    bitParity ((parityBoundedCommit n).commit m r) = m := by
  unfold bitParity parityBoundedCommit
  dsimp only
  have hRange : List.finRange (n + 1) =
      (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) :: (List.finRange n).map Fin.succ :=
    List.finRange_succ
  rw [hRange, List.foldl_cons, Bool.false_xor]
  simp only [↓reduceDIte]
  rw [List.foldl_map]
  have hStep : (fun (acc : Bool) (i : Fin n) =>
      xor acc (if h : i.succ.val = 0 then xor m (bitParity r)
               else r ⟨i.succ.val - 1, by omega⟩)) =
      (fun (acc : Bool) (i : Fin n) => xor acc (r i)) := by
    funext acc i
    simp
  rw [hStep, foldl_xor_init (List.finRange n) r (xor m (bitParity r))]
  change xor (xor m (bitParity r)) (bitParity r) = m
  cases m <;> cases bitParity r <;> rfl

/-- `parityBoundedCommit n` is `PerfectBinding`: the committed bit `m` is uniquely determined
as `bitParity c`. -/
theorem parityBoundedCommit_perfectBinding (n : ℕ) :
    PerfectBinding (parityBoundedCommit n) := by
  intro c m₁ r₁ m₂ r₂ h₁ h₂
  have e₁ : c = (parityBoundedCommit n).commit m₁ r₁ := of_decide_eq_true h₁
  have e₂ : c = (parityBoundedCommit n).commit m₂ r₂ := of_decide_eq_true h₂
  have hP₁ : bitParity c = m₁ := e₁ ▸ bitParity_parityBoundedCommit m₁ r₁
  have hP₂ : bitParity c = m₂ := e₂ ▸ bitParity_parityBoundedCommit m₂ r₂
  exact hP₁.symm.trans hP₂

/-- Pushforward distribution of `parityBoundedCommit n` on message `m` equals `parityDist (n + 1)`. -/
theorem commitDist_parityBoundedCommit_eq (n : ℕ) (m : Bool) :
    commitDist (parityBoundedCommit n) m = parityDist (n + 1) (Nat.succ_pos n) m := by
  apply FinDist.ext
  intro c
  unfold commitDist pushforward FiniteProb.pushforward unifDist parityDist
  dsimp only
  have hCard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  by_cases hPar : bitParity c = m
  · rw [if_pos hPar]
    let r₀ : Fin n → Bool := fun i => c i.succ
    have hUnique : ∀ r : Fin n → Bool,
        (parityBoundedCommit n).commit m r = c ↔ r = r₀ := by
      intro r
      constructor
      · intro hEq
        funext i
        have hi := congrFun hEq i.succ
        simp only [parityBoundedCommit, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel] at hi
        exact hi
      · intro hr
        subst hr
        have hPar0 : bitParity ((parityBoundedCommit n).commit m r₀) = bitParity c := by
          rw [bitParity_parityBoundedCommit, hPar]
        funext i
        cases i using Fin.cases with
        | zero =>
          by_contra hNe
          have hFlip : c = flipBit 0 ((parityBoundedCommit n).commit m r₀) := by
            funext j
            cases j using Fin.cases with
            | zero =>
              simp only [flipBit, Function.update_self]
              cases hA : c 0 <;> cases hB : (parityBoundedCommit n).commit m r₀ 0 <;> simp_all
            | succ k =>
              simp only [flipBit, parityBoundedCommit, r₀, Function.update_of_ne (Fin.succ_ne_zero k),
                Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          rw [hFlip, bitParity_flipBit] at hPar0
          cases hPB : bitParity ((parityBoundedCommit n).commit m r₀) <;>
            rw [hPB] at hPar0 <;> exact Bool.noConfusion hPar0
        | succ k =>
          simp only [parityBoundedCommit, r₀, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
            Nat.add_sub_cancel]
    trans (∑ u : Fin n → Bool, if u = r₀ then (1 : ℝ) / (2 ^ n : ℝ) else 0)
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = r₀
      · rw [if_pos ((hUnique u).mpr hu), if_pos hu, hCard]
      · rw [if_neg (fun h => hu ((hUnique u).mp h)), if_neg hu]
    · rw [Finset.sum_ite_eq' Finset.univ r₀]
      simp
  · rw [if_neg hPar]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hNe : (parityBoundedCommit n).commit m r ≠ c := fun hEq => by
      apply hPar
      rw [← hEq, bitParity_parityBoundedCommit]
    simp [hNe]

/-- **Bounded Hiding + Perfect Binding Coexistence (`bounded_hiding_and_perfect_binding_coexist`):**
Resolving Module 1's `perfect_hiding_and_binding_incompatible`: for every `n ≥ 1`,
`parityBoundedCommit n` simultaneously satisfies:
1. Unconditional `PerfectBinding`;
2. Exact `0`-advantage computational hiding against every `n`-query observer
   (`CompHiding (parityBoundedCommit n) (QueryBounded (n + 1) n) 0`);
3. Maximal unbounded separation `tvDist = 1` (so `PerfectHiding` fails as required by Module 1). -/
theorem bounded_hiding_and_perfect_binding_coexist (n : ℕ) :
    PerfectBinding (parityBoundedCommit n) ∧
    CompHiding (parityBoundedCommit n) (QueryBounded (n + 1) n) 0 ∧
    tvDist (commitDist (parityBoundedCommit n) false)
           (commitDist (parityBoundedCommit n) true) = 1 ∧
    ¬ PerfectHiding (parityBoundedCommit n) := by
  have hBind := parityBoundedCommit_perfectBinding n
  have hWall := parity_steganography_wall (n := n + 1) (Nat.succ_pos n)
  have hHide : CompHiding (parityBoundedCommit n) (QueryBounded (n + 1) n) 0 := by
    intro m₁ m₂ D hD
    rw [commitDist_parityBoundedCommit_eq, commitDist_parityBoundedCommit_eq]
    cases m₁ <;> cases m₂
    · simp [distAdv_self]
    · exact hWall.2.1 D hD
    · rw [distAdv_symm]; exact hWall.2.1 D hD
    · simp [distAdv_self]
  have hTV : tvDist (commitDist (parityBoundedCommit n) false)
      (commitDist (parityBoundedCommit n) true) = 1 := by
    rw [commitDist_parityBoundedCommit_eq, commitDist_parityBoundedCommit_eq]
    exact hWall.1
  have hNotPerf : ¬ PerfectHiding (parityBoundedCommit n) := fun hP =>
    perfect_hiding_and_binding_incompatible (parityBoundedCommit n)
      (m₁ := false) (m₂ := true) Bool.noConfusion (fun _ => false) ⟨hP, hBind⟩
  exact ⟨hBind, hHide, hTV, hNotPerf⟩

end CryptoClosure
