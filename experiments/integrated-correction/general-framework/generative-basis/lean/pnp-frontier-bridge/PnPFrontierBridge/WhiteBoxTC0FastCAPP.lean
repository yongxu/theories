import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import PnPFrontierBridge.WilliamsBridge

/-!
# White-Box `TC^0[s₁ = O(n / log n)]` `FastCAPP`, `WilliamsBridge`, Wall 1B & `Theorem A4`
(`PnPFrontierBridge.WhiteBoxTC0FastCAPP`)

Tier 1.3 (`PNP4`) L2 Mathlib module (`standard 3 axioms`, zero `QuantumOperatorLayer` /
`UniversalKernel` imports, zero `sorry`).

Formalizes the machine-checked mathematical core discovered in `TC0-1` and bridges it into
`PnPFrontierBridge.WilliamsBridge`:

1. **Arbitrary-Weight Split-Half LTF Quantile/Boundary-Refinement Soundness (Zero Weight Bound `W`):**
   - Arbitrary integer weights `wLeft, wRight : List Int` and thresholds `theta : Int` (no weight
     ceiling `W`, admitting `W = 2 ^ (n / 2)` or even `W = 2 ^ (2 ^ n)`), linked to the full-input
     inner product via `dotInt_split_half` and `evalIntLTF_eq_full_dotInt`.
   - Arbitrary-depth (`d ≥ 2`) layered threshold upper circuits `UpperThresholdCircuit s1`
     evaluated via sound 3-valued Kleene propagation (`Kleene3`, exact per gate and sound across
     arbitrary depth `d ≥ 2` by `upper_threshold_kleene_sound` and `upper_threshold_kleene_definite`).
   - One-sided strictly disjoint quantile packing (`GateQuantilePartition`, with non-vacuous
     concrete inhabitant `trivialSingleBinPartition`), pure-`Nat` greedy bin-count bound
     (`greedy_quantile_bin_count_le_two_B`, proving `h + nLight + 1 ≤ 2 * B`),
     at-most-one-ambiguous-bin lemma (`disjoint_bins_at_most_one_ambiguous`), exact boundary-cell
     refinement identity (`exact_boundary_refinement_soundness`), weight-independent certified
     additive error `≤ s₁ / (2 * B) ≤ eps` (`quantile_mitm_certified_additive_error`), and CAPP
     promise decision soundness (`quantile_mitm_capp_promise_iff`,
     `quantile_mitm_capp_decides_two_thirds_one_third`).
2. **Sub-`2 ^ n` White-Box `FastCAPP` Unit-Op Budget & Conditional `WilliamsBridge` Wrapper:**
   - Unit-integer-operation and working-space models `qmitmOps` / `qmitmSpace` (using `2 ^ ((n + 1) / 2)`
     for both even and odd `n`, never materializing a `2 ^ n` truth table; bit-level arithmetic adds
     `O(log W)` per integer op for super-exponential `W`, and upper-table precomputation adds
     `O(3 ^ s₁ · S_up + s₁ · n_R)`). Proves sub-exponential saving `≤ 2 ^ (n - k) < 2 ^ n`
     (`quantile_mitm_subexp_ops_bound`), linear-saving `2 ^ (n - n / 16)`
     (`quantile_mitm_linear_saving`), and cube-root saving `k ^ 3 ≤ n`
     (`quantile_mitm_cube_root_saving`) whenever `L * s₁ ≤ n / 4` (`s₁ = O(n / log₂(n / eps))`).
   - Conditional `WilliamsBridge` wrapper (`tc0SparseBottomHasFastCAPP`,
     `tc0_sparse_bottom_williams_separation`, `tc0_sparse_bottom_williams_dichotomy`): wires the
     proved `qmitmOps < 2 ^ n` budget (with CAPP accuracy `3 * s₁ + 1 ≤ B`) into
     `WilliamsBridge.HasFastCAPP` and `WilliamsBridge.williams_algo_to_lb_contradiction` for any
     supplied `spec : TC0SparseBottomSpec`, with explicit `hHier`, `hEW`, `hCL` premises (noting
     that `WilliamsBridge.HasFastCAPP` abstracts CAPP as an exact circuit distinguisher with budget
     `T_fast n < 2 ^ n` rather than a step-counted Turing-machine semantics).
3. **Quantile-Tensor-MITM Wall 1B Budget Boundary & `Theorem A4` Anti-CHOPRS Conservation:**
   - Budget boundary of `Quantile-Tensor-MITM` (`wall_1b_tensor_blowup_above_threshold`,
     `wall_1b_superlinear_tc0_exceeds_brute_force`, `wall_1b_sharp_phase_dichotomy`) contrasting
     sub-`2 ^ n` ops at `L * s₁ ≤ n / 4` against `> 2 ^ n` prefix-sum tensor blowup at
     `n ≤ L_lo * s₁` or `s₁ ≥ n + 1` (leaving general `TC^0` `s₁ = n ^ (1 + δ)` open).
   - `Theorem A4a` exact `t`-wise blindness obstruction over arbitrary nonlinear distributions:
     zero low-degree polynomial advantage (`theorem_a4a_low_deg_poly_zero_advantage`),
     `L_∞` approximation lower bound `γ / 2 ≤ err` (`theorem_a4a_linf_approx_lower_bound`), and
     sandwiching gap `γ ≤ E_0[P_hi - P_lo]` (`theorem_a4a_sandwiching_gap_lower_bound`).
   - Arithmetic cores of `Theorem A4b` (`theorem_a4b_planted_tribe_coupling_tv_bound`,
     `theorem_a4b_noisy_repetition_hellinger_tv_bound`) and `Theorem A4c`
     (`theorem_a4c_dnf_grouping_lower_bound`, `theorem_a4c_magnification_padding_collapse`),
     with probabilistic coupling, Hellinger tensorization, and group union-bound premises supplied
     explicitly as hypotheses.
4. **Explicit Non-Vacuous Honesty Boundaries (`NEXP ⊭ NP`, `Sparse TC^0 ⊭ General TC^0`,
   `Finite ⊭ Eternal`, `Dynamics ⊭ Orientation`):**
   - Preserves `WilliamsBridge.nexp_lower_bound_never_entails_np_lower_bound`, Wall 1B `ParamIndep`
     separation (inhabited by `concreteSparseTC0World`), Model–World boundary, and Is–Ought
     boundary (inhabited by `concreteWhiteBoxTC0State`).
-/

namespace PnPFrontierBridge.WhiteBoxTC0FastCAPP

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open PnPFrontierBridge.WilliamsBridge

/-! ## 1. Finite Boolean Hypercube Enumeration & Elementary Sums -/

/-- Exact enumeration of all `2 ^ n` binary strings of length `n` in `List Bool`. -/
def allBitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (allBitStrings n).map (fun bs => false :: bs) ++
    (allBitStrings n).map (fun bs => true :: bs)

/-- Every bit-string enumeration has exact cardinality `2 ^ n`. -/
theorem allBitStrings_length (n : Nat) : (allBitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allBitStrings, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

/-- Natural-number sum over a `List`. -/
def sumListNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: rest => f a + sumListNat f rest

theorem sumListNat_le_of_pointwise {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ a, a ∈ xs → f a ≤ g a) :
    sumListNat f xs ≤ sumListNat g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have ha : f a ≤ g a := h a (List.Mem.head rest)
    have hrest : sumListNat f rest ≤ sumListNat g rest :=
      ih (fun x hx => h x (List.Mem.tail a hx))
    exact Nat.add_le_add ha hrest

theorem sumListNat_eq_of_pointwise {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ a, a ∈ xs → f a = g a) :
    sumListNat f xs = sumListNat g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha : f a = g a := h a (List.Mem.head rest)
    have hrest : sumListNat f rest = sumListNat g rest :=
      ih (fun x hx => h x (List.Mem.tail a hx))
    change f a + sumListNat f rest = g a + sumListNat g rest
    rw [ha, hrest]

theorem sumListNat_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumListNat (fun a => f a + g a) xs = sumListNat f xs + sumListNat g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (f a + g a) + sumListNat (fun x => f x + g x) rest =
      (f a + sumListNat f rest) + (g a + sumListNat g rest)
    rw [ih]
    omega

theorem sumListNat_mul_left {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    c * sumListNat f xs = sumListNat (fun a => c * f a) xs := by
  induction xs with
  | nil => exact Nat.mul_zero c
  | cons a rest ih =>
    change c * (f a + sumListNat f rest) = c * f a + sumListNat (fun x => c * f x) rest
    rw [Nat.mul_add, ih]

theorem sumListNat_const {α : Type} (c : Nat) (xs : List α) :
    sumListNat (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    change c + sumListNat (fun _ => c) rest = (rest.length + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul]
    omega

theorem sumListNat_zero {α : Type} (xs : List α) :
    sumListNat (fun _ => 0) xs = 0 := by
  rw [sumListNat_const, Nat.mul_zero]

/-- Natural-number sum over `Fin m`. -/
def sumFinNat : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.succ_pos _⟩ + sumFinNat (fun j => f j.succ)

theorem sumFinNat_le_of_pointwise {m : Nat} (f g : Fin m → Nat) (h : ∀ j, f j ≤ g j) :
    sumFinNat f ≤ sumFinNat g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    exact Nat.add_le_add (h ⟨0, Nat.succ_pos m⟩)
      (ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ))

theorem sumFinNat_const (m c : Nat) :
    sumFinNat (fun _ : Fin m => c) = m * c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change c + sumFinNat (fun _ : Fin m => c) = (m + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul]
    omega

theorem sumFinNat_mul_left {m : Nat} (c : Nat) (f : Fin m → Nat) :
    c * sumFinNat f = sumFinNat (fun j => c * f j) := by
  induction m with
  | zero => exact Nat.mul_zero c
  | succ m ih =>
    change c * (f ⟨0, Nat.succ_pos m⟩ + sumFinNat (fun j => f j.succ)) =
      c * f ⟨0, Nat.succ_pos m⟩ + sumFinNat (fun j => c * f j.succ)
    rw [Nat.mul_add, ih]

theorem sumListNat_sumFinNat_swap {α : Type} {m : Nat} (f : α → Fin m → Nat) (xs : List α) :
    sumListNat (fun a => sumFinNat (f a)) xs = sumFinNat (fun j => sumListNat (fun a => f a j) xs) := by
  induction m with
  | zero => exact sumListNat_zero xs
  | succ m ih =>
    change sumListNat (fun a => f a ⟨0, Nat.succ_pos m⟩ + sumFinNat (fun j => f a j.succ)) xs =
      sumListNat (fun a => f a ⟨0, Nat.succ_pos m⟩) xs +
      sumFinNat (fun j => sumListNat (fun a => f a j.succ) xs)
    rw [sumListNat_add, ih (fun a j => f a j.succ)]

theorem one_le_sumFinNat_of_witness : ∀ {m : Nat} (q : Fin m → Bool) (j : Fin m),
    q j = true → 1 ≤ sumFinNat (fun i => cond (q i) 1 0)
  | 0, _, j, _ => Fin.elim0 j
  | m + 1, q, ⟨0, _⟩, hj => by
    change 1 ≤ cond (q ⟨0, Nat.succ_pos m⟩) 1 0 + sumFinNat (fun i => cond (q i.succ) 1 0)
    rw [hj]
    exact Nat.le_add_right 1 _
  | m + 1, q, ⟨k + 1, hk⟩, hj => by
    have hrec := one_le_sumFinNat_of_witness (fun i => q i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hj
    change 1 ≤ cond (q ⟨0, Nat.succ_pos m⟩) 1 0 + sumFinNat (fun i => cond (q i.succ) 1 0)
    omega

theorem indicator_le_sumFinNat_of_exists {m : Nat} (p : Bool) (q : Fin m → Bool)
    (h : p = true → ∃ j : Fin m, q j = true) :
    cond p 1 0 ≤ sumFinNat (fun j => cond (q j) 1 0) := by
  cases p with
  | false => exact Nat.zero_le _
  | true =>
    match h rfl with
    | ⟨j, hj⟩ => exact one_le_sumFinNat_of_witness q j hj

/-- Integer sum over `Fin m`. -/
def sumFinInt : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.succ_pos _⟩ + sumFinInt (fun j => f j.succ)

theorem sumFinInt_le_of_pointwise {m : Nat} (f g : Fin m → Int) (h : ∀ j, f j ≤ g j) :
    sumFinInt f ≤ sumFinInt g := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    have h0 : f ⟨0, Nat.succ_pos m⟩ ≤ g ⟨0, Nat.succ_pos m⟩ := h ⟨0, Nat.succ_pos m⟩
    have hrest : sumFinInt (fun j => f j.succ) ≤ sumFinInt (fun j => g j.succ) :=
      ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)
    change f ⟨0, Nat.succ_pos m⟩ + sumFinInt (fun j => f j.succ) ≤
      g ⟨0, Nat.succ_pos m⟩ + sumFinInt (fun j => g j.succ)
    omega

theorem sumFinInt_eq_of_pointwise {m : Nat} (f g : Fin m → Int) (h : ∀ j, f j = g j) :
    sumFinInt f = sumFinInt g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change f ⟨0, Nat.succ_pos m⟩ + sumFinInt (fun j => f j.succ) =
      g ⟨0, Nat.succ_pos m⟩ + sumFinInt (fun j => g j.succ)
    rw [h ⟨0, Nat.succ_pos m⟩, ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)]

/-- Real-valued sum over a `List`. -/
noncomputable def sumListReal {α : Type} (f : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: rest => f a + sumListReal f rest

theorem sumListReal_add {α : Type} (f g : α → ℝ) (xs : List α) :
    sumListReal (fun a => f a + g a) xs = sumListReal f xs + sumListReal g xs := by
  induction xs with
  | nil =>
    change (0 : ℝ) = 0 + 0
    ring
  | cons a rest ih =>
    change (f a + g a) + sumListReal (fun x => f x + g x) rest =
      (f a + sumListReal f rest) + (g a + sumListReal g rest)
    rw [ih]
    ring

theorem sumListReal_sub {α : Type} (f g : α → ℝ) (xs : List α) :
    sumListReal (fun a => f a - g a) xs = sumListReal f xs - sumListReal g xs := by
  induction xs with
  | nil =>
    change (0 : ℝ) = 0 - 0
    ring
  | cons a rest ih =>
    change (f a - g a) + sumListReal (fun x => f x - g x) rest =
      (f a + sumListReal f rest) - (g a + sumListReal g rest)
    rw [ih]
    ring

theorem sumListReal_mul_left {α : Type} (c : ℝ) (f : α → ℝ) (xs : List α) :
    c * sumListReal f xs = sumListReal (fun a => c * f a) xs := by
  induction xs with
  | nil =>
    change c * 0 = 0
    ring
  | cons a rest ih =>
    change c * (f a + sumListReal f rest) = c * f a + sumListReal (fun x => c * f x) rest
    rw [mul_add, ih]

theorem sumListReal_le_of_pointwise {α : Type} (f g : α → ℝ) (xs : List α)
    (h : ∀ a, a ∈ xs → f a ≤ g a) :
    sumListReal f xs ≤ sumListReal g xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons a rest ih =>
    have ha : f a ≤ g a := h a (List.Mem.head rest)
    have hrest : sumListReal f rest ≤ sumListReal g rest :=
      ih (fun x hx => h x (List.Mem.tail a hx))
    change f a + sumListReal f rest ≤ g a + sumListReal g rest
    linarith

theorem abs_sumListReal_le {α : Type} (f : α → ℝ) (xs : List α) :
    |sumListReal f xs| ≤ sumListReal (fun a => |f a|) xs := by
  induction xs with
  | nil =>
    change |(0 : ℝ)| ≤ 0
    norm_num
  | cons a rest ih =>
    change |f a + sumListReal f rest| ≤ |f a| + sumListReal (fun x => |f x|) rest
    exact le_trans (abs_add_le (f a) (sumListReal f rest)) (by linarith)

/-- Real-valued sum over `Fin m`. -/
noncomputable def sumFinReal : {m : Nat} → (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.succ_pos _⟩ + sumFinReal (fun j => f j.succ)

theorem sumFinReal_add {m : Nat} (f g : Fin m → ℝ) :
    sumFinReal (fun j => f j + g j) = sumFinReal f + sumFinReal g := by
  induction m with
  | zero =>
    change (0 : ℝ) = 0 + 0
    ring
  | succ m ih =>
    change (f ⟨0, Nat.succ_pos m⟩ + g ⟨0, Nat.succ_pos m⟩) +
        sumFinReal (fun j => f j.succ + g j.succ) =
      (f ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => f j.succ)) +
      (g ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => g j.succ))
    rw [ih]
    ring

theorem sumFinReal_le_of_pointwise {m : Nat} (f g : Fin m → ℝ) (h : ∀ j, f j ≤ g j) :
    sumFinReal f ≤ sumFinReal g := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih =>
    have h0 : f ⟨0, Nat.succ_pos m⟩ ≤ g ⟨0, Nat.succ_pos m⟩ := h ⟨0, Nat.succ_pos m⟩
    have hrest : sumFinReal (fun j => f j.succ) ≤ sumFinReal (fun j => g j.succ) :=
      ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)
    change f ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => f j.succ) ≤
      g ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => g j.succ)
    linarith

theorem sumFinReal_const (m : Nat) (c : ℝ) :
    sumFinReal (fun _ : Fin m => c) = (m : ℝ) * c := by
  induction m with
  | zero =>
    change (0 : ℝ) = ((0 : Nat) : ℝ) * c
    simp
  | succ m ih =>
    change c + sumFinReal (fun _ : Fin m => c) = ((m + 1 : Nat) : ℝ) * c
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

theorem sumFinReal_div_const {m : Nat} (f : Fin m → ℝ) (d : ℝ) :
    sumFinReal (fun j => f j / d) = sumFinReal f / d := by
  induction m with
  | zero =>
    change (0 : ℝ) = 0 / d
    ring
  | succ m ih =>
    change f ⟨0, Nat.succ_pos m⟩ / d + sumFinReal (fun j => f j.succ / d) =
      (f ⟨0, Nat.succ_pos m⟩ + sumFinReal (fun j => f j.succ)) / d
    rw [ih, add_div]

theorem sumFinReal_cast_nat {m : Nat} (f : Fin m → Nat) :
    sumFinReal (fun j => (f j : ℝ)) = (sumFinNat f : ℝ) := by
  induction m with
  | zero =>
    change (0 : ℝ) = ((0 : Nat) : ℝ)
    simp
  | succ m ih =>
    change (f ⟨0, Nat.succ_pos m⟩ : ℝ) + sumFinReal (fun j => (f j.succ : ℝ)) =
      ((f ⟨0, Nat.succ_pos m⟩ + sumFinNat (fun j => f j.succ) : Nat) : ℝ)
    rw [ih, Nat.cast_add]

/-! ## 2. Arbitrary-Weight Integer LTFs & Arbitrary-Depth (`d ≥ 2`) Threshold Circuits -/

/-- Exact integer inner product `<w, x>` for arbitrary unbounded integer weights `w : List Int`. -/
def dotInt : List Int → List Bool → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, b :: bs => (if b then w else 0) + dotInt ws bs

/-- Split-half additive decomposition `dotInt (wL ++ wR) (u ++ v) = dotInt wL u + dotInt wR v`. -/
theorem dotInt_split_half (wL wR : List Int) (u v : List Bool) (hLen : wL.length = u.length) :
    dotInt (wL ++ wR) (u ++ v) = dotInt wL u + dotInt wR v := by
  induction wL generalizing u with
  | nil =>
    cases u with
    | nil =>
      change dotInt wR v = 0 + dotInt wR v
      omega
    | cons _ _ =>
      simp at hLen
  | cons w ws ih =>
    cases u with
    | nil =>
      simp at hLen
    | cons b bs =>
      have hSub : ws.length = bs.length := Nat.succ.inj hLen
      change (if b then w else 0) + dotInt (ws ++ wR) (bs ++ v) =
        ((if b then w else 0) + dotInt ws bs) + dotInt wR v
      rw [ih bs hSub]
      omega

/-- Sum of integer absolute values `∑ |w_i|`, bounding `|dotInt w u|` without a fixed weight cap. -/
def absSumInt : List Int → Int
  | [] => 0
  | w :: ws => (if 0 ≤ w then w else -w) + absSumInt ws

theorem absSumInt_nonneg : ∀ ws : List Int, 0 ≤ absSumInt ws
  | [] => Int.le_refl 0
  | w :: ws => by
    have ih := absSumInt_nonneg ws
    change 0 ≤ (if 0 ≤ w then w else -w) + absSumInt ws
    by_cases hw : 0 ≤ w
    · rw [if_pos hw]; omega
    · rw [if_neg hw]; omega

theorem term_bounds_abs (w : Int) (b : Bool) :
    -(if 0 ≤ w then w else -w) ≤ (if b then w else 0) ∧
    (if b then w else 0) ≤ (if 0 ≤ w then w else -w) := by
  cases b with
  | false =>
    change -(if 0 ≤ w then w else -w) ≤ 0 ∧ 0 ≤ (if 0 ≤ w then w else -w)
    by_cases hw : 0 ≤ w
    · rw [if_pos hw]; omega
    · rw [if_neg hw]; omega
  | true =>
    change -(if 0 ≤ w then w else -w) ≤ w ∧ w ≤ (if 0 ≤ w then w else -w)
    by_cases hw : 0 ≤ w
    · rw [if_pos hw]; omega
    · rw [if_neg hw]; omega

theorem dotInt_bounds_absSumInt : ∀ (ws : List Int) (u : List Bool),
    -(absSumInt ws) ≤ dotInt ws u ∧ dotInt ws u ≤ absSumInt ws
  | [], _ => ⟨Int.le_refl 0, Int.le_refl 0⟩
  | w :: ws, [] => by
    have hnn := absSumInt_nonneg (w :: ws)
    change -(absSumInt (w :: ws)) ≤ 0 ∧ 0 ≤ absSumInt (w :: ws)
    omega
  | w :: ws, b :: bs => by
    have ⟨hLo, hHi⟩ := dotInt_bounds_absSumInt ws bs
    have ⟨htLo, htHi⟩ := term_bounds_abs w b
    change -((if 0 ≤ w then w else -w) + absSumInt ws) ≤ (if b then w else 0) + dotInt ws bs ∧
      (if b then w else 0) + dotInt ws bs ≤ (if 0 ≤ w then w else -w) + absSumInt ws
    omega

/-- Bottom-layer linear threshold gate with **arbitrary unbounded integer weights** (`wLeft, wRight`)
and threshold `theta : Int` (zero weight bound `W` required). -/
structure IntLTFGate where
  wLeft : List Int
  wRight : List Int
  theta : Int

/-- Exact Boolean evaluation of split-half integer LTF gate `1[L(u) + R(v) ≥ theta]`. -/
def evalIntLTF (g : IntLTFGate) (u v : List Bool) : Bool :=
  decide (g.theta ≤ dotInt g.wLeft u + dotInt g.wRight v)

/-- Split-half evaluation agrees identically with full-vector inner product `<wL ++ wR, u ++ v>`
whenever `g.wLeft.length = u.length`. -/
theorem evalIntLTF_eq_full_dotInt (g : IntLTFGate) (u v : List Bool)
    (hLen : g.wLeft.length = u.length) :
    evalIntLTF g u v = decide (g.theta ≤ dotInt (g.wLeft ++ g.wRight) (u ++ v)) := by
  unfold evalIntLTF
  rw [dotInt_split_half g.wLeft g.wRight u v hLen]

/-- Kleene 3-valued logic state `{0, 1, ⊥}` for sound white-box interval pass-through. -/
inductive Kleene3 where
  | kFalse : Kleene3
  | kTrue : Kleene3
  | kBot : Kleene3
  deriving DecidableEq

/-- Soundness refinement relation: `k` soundly over-approximates exact Boolean `b`. -/
def Kleene3.refines : Kleene3 → Bool → Prop
  | .kFalse, b => b = false
  | .kTrue, b => b = true
  | .kBot, _ => True

/-- Arbitrary-weight upper-layer threshold gate over `m` binary/Kleene inputs. -/
structure LayerGate (m : Nat) where
  weights : Fin m → Int
  theta : Int

/-- Exact Boolean evaluation of an upper-layer threshold gate. -/
def evalLayerGateBool {m : Nat} (g : LayerGate m) (x : Fin m → Bool) : Bool :=
  decide (g.theta ≤ sumFinInt (fun j => if x j then g.weights j else 0))

/-- Sound lower bound on `<w, x>` under 3-valued Kleene input `k`. -/
def evalLayerGateLo {m : Nat} (g : LayerGate m) (k : Fin m → Kleene3) : Int :=
  sumFinInt (fun j =>
    match k j with
    | .kTrue => g.weights j
    | .kFalse => 0
    | .kBot => if g.weights j < 0 then g.weights j else 0)

/-- Sound upper bound on `<w, x>` under 3-valued Kleene input `k`. -/
def evalLayerGateHi {m : Nat} (g : LayerGate m) (k : Fin m → Kleene3) : Int :=
  sumFinInt (fun j =>
    match k j with
    | .kTrue => g.weights j
    | .kFalse => 0
    | .kBot => if 0 < g.weights j then g.weights j else 0)

/-- Exact single-gate 3-valued Kleene propagation through an arbitrary-weight threshold gate. -/
def evalLayerGateKleene {m : Nat} (g : LayerGate m) (k : Fin m → Kleene3) : Kleene3 :=
  if g.theta ≤ evalLayerGateLo g k then .kTrue
  else if evalLayerGateHi g k < g.theta then .kFalse
  else .kBot

theorem lo_bot_le (w : Int) (b : Bool) :
    (if w < 0 then w else 0) ≤ (if b then w else 0) := by
  cases b with
  | false =>
    change (if w < 0 then w else 0) ≤ 0
    by_cases hw : w < 0
    · rw [if_pos hw]; omega
    · rw [if_neg hw]; omega
  | true =>
    change (if w < 0 then w else 0) ≤ w
    by_cases hw : w < 0
    · rw [if_pos hw]; omega
    · rw [if_neg hw]; omega

theorem le_hi_bot (w : Int) (b : Bool) :
    (if b then w else 0) ≤ (if 0 < w then w else 0) := by
  cases b with
  | false =>
    change 0 ≤ (if 0 < w then w else 0)
    by_cases hw : 0 < w
    · rw [if_pos hw]; omega
    · rw [if_neg hw]; omega
  | true =>
    change w ≤ (if 0 < w then w else 0)
    by_cases hw : 0 < w
    · rw [if_pos hw]; omega
    · rw [if_neg hw]; omega

theorem evalLayerGate_sandwich {m : Nat} (g : LayerGate m) (k : Fin m → Kleene3) (x : Fin m → Bool)
    (hRef : ∀ j : Fin m, (k j).refines (x j)) :
    evalLayerGateLo g k ≤ sumFinInt (fun j => if x j then g.weights j else 0) ∧
    sumFinInt (fun j => if x j then g.weights j else 0) ≤ evalLayerGateHi g k := by
  constructor
  · apply sumFinInt_le_of_pointwise
    intro j
    have hj := hRef j
    cases hk : k j with
    | kFalse =>
      rw [hk] at hj
      have hx : x j = false := hj
      rw [hx]
      exact Int.le_refl 0
    | kTrue =>
      rw [hk] at hj
      have hx : x j = true := hj
      rw [hx]
      exact Int.le_refl (g.weights j)
    | kBot =>
      exact lo_bot_le (g.weights j) (x j)
  · apply sumFinInt_le_of_pointwise
    intro j
    have hj := hRef j
    cases hk : k j with
    | kFalse =>
      rw [hk] at hj
      have hx : x j = false := hj
      rw [hx]
      exact Int.le_refl 0
    | kTrue =>
      rw [hk] at hj
      have hx : x j = true := hj
      rw [hx]
      exact Int.le_refl (g.weights j)
    | kBot =>
      exact le_hi_bot (g.weights j) (x j)

theorem evalLayerGateKleene_sound {m : Nat} (g : LayerGate m) (k : Fin m → Kleene3) (x : Fin m → Bool)
    (hRef : ∀ j : Fin m, (k j).refines (x j)) :
    (evalLayerGateKleene g k).refines (evalLayerGateBool g x) := by
  have ⟨hLo, hHi⟩ := evalLayerGate_sandwich g k x hRef
  unfold evalLayerGateKleene evalLayerGateBool
  by_cases h1 : g.theta ≤ evalLayerGateLo g k
  · rw [if_pos h1]
    show decide (g.theta ≤ sumFinInt (fun j => if x j then g.weights j else 0)) = true
    exact decide_eq_true (Int.le_trans h1 hLo)
  · rw [if_neg h1]
    by_cases h2 : evalLayerGateHi g k < g.theta
    · rw [if_pos h2]
      show decide (g.theta ≤ sumFinInt (fun j => if x j then g.weights j else 0)) = false
      exact decide_eq_false (by omega)
    · rw [if_neg h2]
      trivial

theorem evalLayerGateKleene_definite {m : Nat} (g : LayerGate m) (k : Fin m → Kleene3)
    (hDef : ∀ j : Fin m, k j ≠ .kBot) :
    evalLayerGateKleene g k ≠ .kBot := by
  have hEq : evalLayerGateLo g k = evalLayerGateHi g k := by
    apply sumFinInt_eq_of_pointwise
    intro j
    cases hk : k j with
    | kFalse => rfl
    | kTrue => rfl
    | kBot => exact absurd hk (hDef j)
  unfold evalLayerGateKleene
  rw [hEq]
  by_cases h1 : g.theta ≤ evalLayerGateHi g k
  · rw [if_pos h1]
    decide
  · have h2 : evalLayerGateHi g k < g.theta := by omega
    rw [if_neg h1, if_pos h2]
    decide

/-- Arbitrary-depth (`d ≥ 2`) layered threshold circuit above bottom layer of width `m`.
`topGate` gives depth `2` (`THR ∘ THR`); each `composeLayer` adds one arbitrary-width,
arbitrary-weight threshold layer (`THR ∘ ... ∘ THR` of any depth `d ≥ 2`). -/
inductive UpperThresholdCircuit : Nat → Type where
  | topGate {m : Nat} (g : LayerGate m) : UpperThresholdCircuit m
  | composeLayer {m mNext : Nat} (layer : Fin mNext → LayerGate m)
      (upper : UpperThresholdCircuit mNext) : UpperThresholdCircuit m

/-- Total circuit depth (counting bottom Layer 1 plus all upper threshold layers, always `≥ 2`). -/
def UpperThresholdCircuit.depth : {m : Nat} → UpperThresholdCircuit m → Nat
  | _, .topGate _ => 2
  | _, .composeLayer _ upper => upper.depth + 1

theorem UpperThresholdCircuit.depth_ge_two {m : Nat} (U : UpperThresholdCircuit m) :
    2 ≤ U.depth := by
  induction U with
  | topGate _ => exact Nat.le_refl 2
  | composeLayer _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)

/-- Exact Boolean evaluation of an arbitrary-depth upper threshold circuit. -/
def evalUpperBool : {m : Nat} → UpperThresholdCircuit m → (Fin m → Bool) → Bool
  | _, .topGate g, x => evalLayerGateBool g x
  | _, .composeLayer layer upper, x =>
    evalUpperBool upper (fun j => evalLayerGateBool (layer j) x)

/-- Sound layer-by-layer 3-valued Kleene evaluation of an arbitrary-depth upper threshold circuit. -/
def evalUpperKleene : {m : Nat} → UpperThresholdCircuit m → (Fin m → Kleene3) → Kleene3
  | _, .topGate g, k => evalLayerGateKleene g k
  | _, .composeLayer layer upper, k =>
    evalUpperKleene upper (fun j => evalLayerGateKleene (layer j) k)

/-- **Arbitrary-Depth Kleene Soundness (`upper_threshold_kleene_sound`):**
For EVERY upper threshold circuit of arbitrary depth `d ≥ 2` and arbitrary integer weights,
3-valued Kleene propagation soundly refines exact Boolean evaluation. -/
theorem upper_threshold_kleene_sound {m : Nat} (U : UpperThresholdCircuit m)
    (k : Fin m → Kleene3) (x : Fin m → Bool)
    (hRef : ∀ j : Fin m, (k j).refines (x j)) :
    (evalUpperKleene U k).refines (evalUpperBool U x) := by
  induction U with
  | topGate g =>
    exact evalLayerGateKleene_sound g k x hRef
  | composeLayer layer upper ih =>
    exact ih (fun j => evalLayerGateKleene (layer j) k)
      (fun j => evalLayerGateBool (layer j) x)
      (fun j => evalLayerGateKleene_sound (layer j) k x hRef)

/-- Definite bottom inputs always produce a definite (`≠ kBot`) output at any depth `d ≥ 2`. -/
theorem upper_threshold_kleene_definite {m : Nat} (U : UpperThresholdCircuit m)
    (k : Fin m → Kleene3) (hDef : ∀ j : Fin m, k j ≠ .kBot) :
    evalUpperKleene U k ≠ .kBot := by
  induction U with
  | topGate g =>
    exact evalLayerGateKleene_definite g k hDef
  | composeLayer layer upper ih =>
    exact ih (fun j => evalLayerGateKleene (layer j) k)
      (fun j => evalLayerGateKleene_definite (layer j) k hDef)

/-- Contrapositive: an ambiguous (`kBot`) circuit output forces at least one bottom gate to be `kBot`. -/
theorem upper_bot_implies_some_gate_bot {m : Nat} (U : UpperThresholdCircuit m)
    (k : Fin m → Kleene3) (hBot : evalUpperKleene U k = .kBot) :
    ∃ j : Fin m, k j = .kBot :=
  Classical.byContradiction fun hNone =>
    upper_threshold_kleene_definite U k (fun j hj => hNone ⟨j, hj⟩) hBot

/-! ## 3. Strictly Disjoint Quantile Packing, Exact Boundary Refinement & Certified Error `≤ eps` -/

/-- Closed integer interval `[lo, hi]` representing one quantile bin of left partial sums `L_j(u)`. -/
structure QuantileBin where
  lo : Int
  hi : Int
  lo_le_hi : lo ≤ hi

/-- Exact 3-valued classification of left-sum interval `[lo, hi]` against right cut `need = theta - R(v)`. -/
def classifyBin (b : QuantileBin) (need : Int) : Kleene3 :=
  if b.hi < need then .kFalse
  else if need ≤ b.lo then .kTrue
  else .kBot

/-- **Weight-Independent Bin Classification Soundness (`classifyBin_sound`):**
Holds for ANY `lVal, rVal, theta : Int` with ZERO weight bound `W`. -/
theorem classifyBin_sound (b : QuantileBin) (lVal rVal theta : Int)
    (hLo : b.lo ≤ lVal) (hHi : lVal ≤ b.hi) :
    (classifyBin b (theta - rVal)).refines (decide (theta ≤ lVal + rVal)) := by
  unfold classifyBin
  by_cases h1 : b.hi < theta - rVal
  · rw [if_pos h1]
    show decide (theta ≤ lVal + rVal) = false
    exact decide_eq_false (by omega)
  · rw [if_neg h1]
    by_cases h2 : theta - rVal ≤ b.lo
    · rw [if_pos h2]
      show decide (theta ≤ lVal + rVal) = true
      exact decide_eq_true (by omega)
    · rw [if_neg h2]
      trivial

/-- Exact singleton bins (`lo = hi`, used for heavy/tied values) NEVER produce `kBot`. -/
theorem singleton_bin_never_ambiguous (b : QuantileBin) (need : Int) (hSing : b.lo = b.hi) :
    classifyBin b need ≠ .kBot := by
  unfold classifyBin
  by_cases h1 : b.hi < need
  · rw [if_pos h1]
    decide
  · have h2 : need ≤ b.lo := by omega
    rw [if_neg h1, if_pos h2]
    decide

/-- Strictly disjoint intervals (`b1.hi < b2.lo`) CANNOT both straddle the same cut `need`. -/
theorem disjoint_bins_at_most_one_ambiguous (b1 b2 : QuantileBin) (need : Int)
    (hDisj : b1.hi < b2.lo) :
    ¬ (classifyBin b1 need = .kBot ∧ classifyBin b2 need = .kBot) := by
  intro ⟨h1, h2⟩
  unfold classifyBin at h1 h2
  by_cases c11 : b1.hi < need
  · rw [if_pos c11] at h1
    exact Kleene3.noConfusion h1
  · rw [if_neg c11] at h1
    by_cases c12 : need ≤ b1.lo
    · rw [if_pos c12] at h1
      exact Kleene3.noConfusion h1
    · by_cases c21 : b2.hi < need
      · rw [if_pos c21] at h2
        exact Kleene3.noConfusion h2
      · have c22 : need ≤ b2.lo := by omega
        rw [if_neg c21, if_pos c22] at h2
        exact Kleene3.noConfusion h2

/-- **Pure-`Nat` Greedy Quantile Packing Bin-Count Bound (`greedy_quantile_bin_count_le_two_B`):**
If `h` heavy singleton bins have combined mass `H` with `h * (N + 1) ≤ B * H`, and the `G ≤ h + 1`
inter-heavy gaps contain `nLight` light bins with `qPairs` disjoint adjacent pairs satisfying
`nLight ≤ 2 * qPairs + G` and `qPairs * (N + 1) ≤ B * (N - H)`, then the total bin count satisfies
`h + nLight + 1 ≤ 2 * B` (and hence `h + nLight ≤ 2 * B`) for every `B ≥ 1` and `H ≤ N`. -/
theorem greedy_quantile_bin_count_le_two_B (N B h H G nLight qPairs : Nat)
    (hB : 1 ≤ B) (hHle : H ≤ N) (hG : G ≤ h + 1)
    (hHeavy : h * (N + 1) ≤ B * H)
    (hPairs : qPairs * (N + 1) ≤ B * (N - H))
    (hLight : nLight ≤ 2 * qPairs + G) :
    h + nLight + 1 ≤ 2 * B := by
  have hSum : (h + qPairs) * (N + 1) ≤ B * N := by
    calc (h + qPairs) * (N + 1)
        = h * (N + 1) + qPairs * (N + 1) := Nat.add_mul h qPairs (N + 1)
      _ ≤ B * H + B * (N - H) := Nat.add_le_add hHeavy hPairs
      _ = B * (H + (N - H)) := (Nat.mul_add B H (N - H)).symm
      _ = B * N := by rw [Nat.add_sub_of_le hHle]
  have hLtB : h + qPairs < B :=
    Classical.byContradiction fun hGe => by
      have hBLe : B ≤ h + qPairs := Nat.le_of_not_lt hGe
      have hContra : B * (N + 1) ≤ B * N :=
        Nat.le_trans (Nat.mul_le_mul_right (N + 1) hBLe) hSum
      rw [Nat.mul_add, Nat.mul_one] at hContra
      omega
  omega

/-- Strictly disjoint one-sided quantile partition of left partial sums `L(u)` for a bottom gate `g`. -/
structure GateQuantilePartition (nL B : Nat) (g : IntLTFGate) where
  numBins : Nat
  binData : Fin numBins → QuantileBin
  strictlyDisjoint : ∀ i j : Fin numBins, i.val < j.val → (binData i).hi < (binData j).lo
  binOf : List Bool → Fin numBins
  contains : ∀ u : List Bool, u ∈ allBitStrings nL →
    (binData (binOf u)).lo ≤ dotInt g.wLeft u ∧ dotInt g.wLeft u ≤ (binData (binOf u)).hi
  lightBinMassBound : ∀ i : Fin numBins, (binData i).lo < (binData i).hi →
    B * sumListNat (fun u => cond (decide (binOf u = i)) 1 0) (allBitStrings nL) ≤ 2 ^ nL
  binCountBound : numBins ≤ 2 * B

/-- Concrete non-vacuous `GateQuantilePartition` witness for ANY arbitrary-weight `IntLTFGate`
at `B = 1` (single covering interval `[-∑|w_i|, ∑|w_i|]`), confirming non-emptiness without any
weight bound `W`. -/
def trivialSingleBinPartition (nL : Nat) (g : IntLTFGate) : GateQuantilePartition nL 1 g where
  numBins := 1
  binData := fun _ =>
    { lo := -(absSumInt g.wLeft)
      hi := absSumInt g.wLeft
      lo_le_hi := by
        have hnn := absSumInt_nonneg g.wLeft
        omega }
  strictlyDisjoint := fun i j hlt => by omega
  binOf := fun _ => ⟨0, Nat.succ_pos 0⟩
  contains := fun u _ => dotInt_bounds_absSumInt g.wLeft u
  lightBinMassBound := fun i _ => by
    have hLe : sumListNat (fun _ => cond (decide ((⟨0, Nat.succ_pos 0⟩ : Fin 1) = i)) 1 0)
        (allBitStrings nL) ≤ sumListNat (fun _ => 1) (allBitStrings nL) := by
      apply sumListNat_le_of_pointwise
      intro _ _
      cases decide ((⟨0, Nat.succ_pos 0⟩ : Fin 1) = i) <;> decide
    rw [sumListNat_const, allBitStrings_length, Nat.mul_one] at hLe
    rw [Nat.one_mul]
    exact hLe
  binCountBound := by decide

/-- For ANY gate partition and ANY right half `v`, at most one non-singleton bin is ambiguous,
so `B * #{u | bin(u) is kBot} ≤ 2 ^ nL` completely independent of weight magnitude `W`. -/
theorem gate_ambiguous_left_count_bound {nL B : Nat} {g : IntLTFGate}
    (part : GateQuantilePartition nL B g) (v : List Bool) :
    B * sumListNat
      (fun u => cond (decide (classifyBin (part.binData (part.binOf u))
        (g.theta - dotInt g.wRight v) = .kBot)) 1 0)
      (allBitStrings nL) ≤ 2 ^ nL := by
  by_cases hEx : ∃ i : Fin part.numBins,
      classifyBin (part.binData i) (g.theta - dotInt g.wRight v) = .kBot
  · match hEx with
    | ⟨i0, hi0⟩ =>
      have hStrict : (part.binData i0).lo < (part.binData i0).hi :=
        Classical.byContradiction fun hNotLt => by
          have hLe := (part.binData i0).lo_le_hi
          have hEq : (part.binData i0).lo = (part.binData i0).hi := by omega
          exact singleton_bin_never_ambiguous (part.binData i0) (g.theta - dotInt g.wRight v) hEq hi0
      have hPoint : ∀ u : List Bool, u ∈ allBitStrings nL →
          cond (decide (classifyBin (part.binData (part.binOf u))
            (g.theta - dotInt g.wRight v) = .kBot)) 1 0 ≤
          cond (decide (part.binOf u = i0)) 1 0 := by
        intro u _
        by_cases hAmb : classifyBin (part.binData (part.binOf u))
            (g.theta - dotInt g.wRight v) = .kBot
        · have hEqIdx : part.binOf u = i0 :=
            Classical.byContradiction fun hNe => by
              have hValNe : (part.binOf u).val ≠ i0.val := fun h => hNe (Fin.ext h)
              cases Nat.lt_or_gt_of_ne hValNe with
              | inl hLt =>
                exact disjoint_bins_at_most_one_ambiguous
                  (part.binData (part.binOf u)) (part.binData i0) (g.theta - dotInt g.wRight v)
                  (part.strictlyDisjoint (part.binOf u) i0 hLt) ⟨hAmb, hi0⟩
              | inr hGt =>
                exact disjoint_bins_at_most_one_ambiguous
                  (part.binData i0) (part.binData (part.binOf u)) (g.theta - dotInt g.wRight v)
                  (part.strictlyDisjoint i0 (part.binOf u) hGt) ⟨hi0, hAmb⟩
          rw [decide_eq_true hAmb, decide_eq_true hEqIdx]
        · rw [decide_eq_false hAmb]
          exact Nat.zero_le _
      have hSumLe := sumListNat_le_of_pointwise _ _ (allBitStrings nL) hPoint
      exact Nat.le_trans (Nat.mul_le_mul_left B hSumLe) (part.lightBinMassBound i0 hStrict)
  · have hAllZero : ∀ u : List Bool, u ∈ allBitStrings nL →
        cond (decide (classifyBin (part.binData (part.binOf u))
          (g.theta - dotInt g.wRight v) = .kBot)) 1 0 = 0 := by
      intro u _
      have hNot : classifyBin (part.binData (part.binOf u))
          (g.theta - dotInt g.wRight v) ≠ .kBot :=
        fun h => hEx ⟨part.binOf u, h⟩
      rw [decide_eq_false hNot]
      rfl
    have hZero : sumListNat
        (fun u => cond (decide (classifyBin (part.binData (part.binOf u))
          (g.theta - dotInt g.wRight v) = .kBot)) 1 0)
        (allBitStrings nL) = 0 := by
      rw [sumListNat_eq_of_pointwise _ (fun _ => 0) (allBitStrings nL) hAllZero, sumListNat_zero]
    rw [hZero, Nat.mul_zero]
    exact Nat.zero_le _

/-- Full split-half arbitrary-weight, arbitrary-depth (`d ≥ 2`) `TC^0` circuit:
`s1` bottom integer LTF gates feeding into an `UpperThresholdCircuit s1` of any depth `d ≥ 2`. -/
structure WhiteBoxTC0Circuit (nL nR s1 : Nat) where
  layer1 : Fin s1 → IntLTFGate
  upper : UpperThresholdCircuit s1

/-- Well-formedness predicate linking `nL` and `nR` to every bottom gate's weight-vector lengths. -/
def WhiteBoxTC0Circuit.wellFormed {nL nR s1 : Nat} (C : WhiteBoxTC0Circuit nL nR s1) : Prop :=
  ∀ j : Fin s1, (C.layer1 j).wLeft.length = nL ∧ (C.layer1 j).wRight.length = nR

/-- Exact Boolean evaluation of `WhiteBoxTC0Circuit` on split input `(u, v)`. -/
def evalWhiteBoxCircuit {nL nR s1 : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (u v : List Bool) : Bool :=
  evalUpperBool C.upper (fun j => evalIntLTF (C.layer1 j) u v)

/-- White-box quantile-tensor Kleene evaluation of `WhiteBoxTC0Circuit` on `(u, v)`. -/
def evalQuantileKleene {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
    (u v : List Bool) : Kleene3 :=
  evalUpperKleene C.upper (fun j =>
    classifyBin ((parts j).binData ((parts j).binOf u))
      ((C.layer1 j).theta - dotInt (C.layer1 j).wRight v))

/-- Soundness of quantile-tensor Kleene evaluation for arbitrary weights and arbitrary depth `d ≥ 2`. -/
theorem evalQuantileKleene_sound {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
    (u v : List Bool) (hu : u ∈ allBitStrings nL) :
    (evalQuantileKleene C parts u v).refines (evalWhiteBoxCircuit C u v) := by
  apply upper_threshold_kleene_sound
  intro j
  have ⟨hLo, hHi⟩ := (parts j).contains u hu
  exact classifyBin_sound ((parts j).binData ((parts j).binOf u))
    (dotInt (C.layer1 j).wLeft u) (dotInt (C.layer1 j).wRight v) (C.layer1 j).theta hLo hHi

/-- Exact accepting assignment count `#SAT` over `{0,1}^{nL} × {0,1}^{nR}`. -/
def exactSatCount {nL nR s1 : Nat} (C : WhiteBoxTC0Circuit nL nR s1) : Nat :=
  sumListNat (fun v =>
    sumListNat (fun u => cond (evalWhiteBoxCircuit C u v) 1 0) (allBitStrings nL))
    (allBitStrings nR)

/-- Certified sure-one count (`kOut = kTrue`) accumulated by `Quantile-Tensor-MITM`. -/
def sureOneCount {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) : Nat :=
  sumListNat (fun v =>
    sumListNat (fun u => cond (decide (evalQuantileKleene C parts u v = .kTrue)) 1 0)
      (allBitStrings nL))
    (allBitStrings nR)

/-- Ambiguous boundary count (`kOut = kBot`) accumulated by `Quantile-Tensor-MITM`. -/
def ambigCount {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) : Nat :=
  sumListNat (fun v =>
    sumListNat (fun u => cond (decide (evalQuantileKleene C parts u v = .kBot)) 1 0)
      (allBitStrings nL))
    (allBitStrings nR)

/-- Exact boundary-cell refinement count: accepting inputs inside unabsorbed `kBot` boundary cells. -/
def refinedBoundarySatCount {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) : Nat :=
  sumListNat (fun v =>
    sumListNat (fun u =>
      cond (decide (evalQuantileKleene C parts u v = .kBot) && evalWhiteBoxCircuit C u v) 1 0)
      (allBitStrings nL))
    (allBitStrings nR)

/-- **Exact Boundary-Cell Refinement Soundness (`exact_boundary_refinement_soundness`):**
Expanding only unabsorbed `kBot` boundary cells recovers exact `#SAT` bit-for-bit for arbitrary
integer weights and arbitrary circuit depth `d ≥ 2`. -/
theorem exact_boundary_refinement_soundness {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) :
    exactSatCount C = sureOneCount C parts + refinedBoundarySatCount C parts := by
  unfold exactSatCount sureOneCount refinedBoundarySatCount
  rw [← sumListNat_add]
  apply sumListNat_eq_of_pointwise
  intro v _
  rw [← sumListNat_add]
  apply sumListNat_eq_of_pointwise
  intro u hu
  have hRef := evalQuantileKleene_sound C parts u v hu
  cases hk : evalQuantileKleene C parts u v with
  | kFalse =>
    rw [hk] at hRef
    have hb : evalWhiteBoxCircuit C u v = false := hRef
    rw [hb]
    rfl
  | kTrue =>
    rw [hk] at hRef
    have hb : evalWhiteBoxCircuit C u v = true := hRef
    rw [hb]
    rfl
  | kBot =>
    cases evalWhiteBoxCircuit C u v <;> rfl

/-- Exact integer count sandwich `sureOneCount ≤ exactSatCount ≤ sureOneCount + ambigCount`. -/
theorem quantile_mitm_exact_count_sandwich {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) :
    sureOneCount C parts ≤ exactSatCount C ∧
    exactSatCount C ≤ sureOneCount C parts + ambigCount C parts := by
  have hRef := exact_boundary_refinement_soundness C parts
  have hRefLe : refinedBoundarySatCount C parts ≤ ambigCount C parts := by
    unfold refinedBoundarySatCount ambigCount
    apply sumListNat_le_of_pointwise
    intro v _
    apply sumListNat_le_of_pointwise
    intro u _
    cases decide (evalQuantileKleene C parts u v = .kBot) <;>
      cases evalWhiteBoxCircuit C u v <;> decide
  omega

/-- **Weight-Independent Ambiguity Union Bound (`quantile_mitm_ambig_count_union_bound`):**
`B * ambigCount C parts ≤ s1 * 2 ^ (nL + nR)` for ARBITRARY integer weights `w ∈ ℤ` and
ARBITRARY upper depth `d ≥ 2`. -/
theorem quantile_mitm_ambig_count_union_bound {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) :
    B * ambigCount C parts ≤ s1 * 2 ^ (nL + nR) := by
  unfold ambigCount
  rw [sumListNat_mul_left]
  have hPerV : ∀ v : List Bool, v ∈ allBitStrings nR →
      B * sumListNat (fun u => cond (decide (evalQuantileKleene C parts u v = .kBot)) 1 0)
        (allBitStrings nL) ≤ s1 * 2 ^ nL := by
    intro v _
    have hPoint : ∀ u : List Bool, u ∈ allBitStrings nL →
        cond (decide (evalQuantileKleene C parts u v = .kBot)) 1 0 ≤
        sumFinNat (fun j : Fin s1 =>
          cond (decide (classifyBin ((parts j).binData ((parts j).binOf u))
            ((C.layer1 j).theta - dotInt (C.layer1 j).wRight v) = .kBot)) 1 0) := by
      intro u _
      apply indicator_le_sumFinNat_of_exists
      intro hEq
      have hBot : evalQuantileKleene C parts u v = .kBot := of_decide_eq_true hEq
      match upper_bot_implies_some_gate_bot C.upper _ hBot with
      | ⟨j, hj⟩ => exact ⟨j, decide_eq_true hj⟩
    have hSumU := sumListNat_le_of_pointwise _ _ (allBitStrings nL) hPoint
    rw [sumListNat_sumFinNat_swap] at hSumU
    have hMul := Nat.mul_le_mul_left B hSumU
    rw [sumFinNat_mul_left] at hMul
    have hFinBound : sumFinNat (fun j : Fin s1 =>
        B * sumListNat (fun u =>
          cond (decide (classifyBin ((parts j).binData ((parts j).binOf u))
            ((C.layer1 j).theta - dotInt (C.layer1 j).wRight v) = .kBot)) 1 0)
          (allBitStrings nL)) ≤ sumFinNat (fun _ : Fin s1 => 2 ^ nL) := by
      apply sumFinNat_le_of_pointwise
      intro j
      exact gate_ambiguous_left_count_bound (parts j) v
    rw [sumFinNat_const] at hFinBound
    exact Nat.le_trans hMul hFinBound
  have hSumV := sumListNat_le_of_pointwise _ (fun _ => s1 * 2 ^ nL) (allBitStrings nR) hPerV
  rw [sumListNat_const, allBitStrings_length] at hSumV
  have hPow : 2 ^ nR * (s1 * 2 ^ nL) = s1 * 2 ^ (nL + nR) := by
    rw [Nat.pow_add]
    ring
  rw [hPow] at hSumV
  exact hSumV

/-- Real-valued exact acceptance probability `exactSatCount / 2 ^ (nL + nR)`. -/
noncomputable def exactAcceptProb {nL nR s1 : Nat} (C : WhiteBoxTC0Circuit nL nR s1) : ℝ :=
  (exactSatCount C : ℝ) / ((2 ^ (nL + nR) : Nat) : ℝ)

/-- Real-valued certified lower probability `sureOneCount / 2 ^ (nL + nR)`. -/
noncomputable def quantileProbLo {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) : ℝ :=
  (sureOneCount C parts : ℝ) / ((2 ^ (nL + nR) : Nat) : ℝ)

/-- Real-valued certified upper probability `(sureOneCount + ambigCount) / 2 ^ (nL + nR)`. -/
noncomputable def quantileProbHi {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) : ℝ :=
  ((sureOneCount C parts + ambigCount C parts : Nat) : ℝ) / ((2 ^ (nL + nR) : Nat) : ℝ)

/-- Deterministic midpoint estimator `(pLo + pHi) / 2` achieving worst-case error `≤ s₁ / (2 * B)`. -/
noncomputable def quantileProbMid {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)) : ℝ :=
  (quantileProbLo C parts + quantileProbHi C parts) / 2

/-- Interval width bound `pHi - pLo ≤ s₁ / B` independent of weight magnitude `W`. -/
theorem quantile_mitm_width_le {nL nR s1 B : Nat}
    (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
    (hB : 1 ≤ B) :
    quantileProbHi C parts - quantileProbLo C parts ≤ (s1 : ℝ) / (B : ℝ) := by
  have hDenPos : (0 : ℝ) < ((2 ^ (nL + nR) : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have hBPos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hB)
  have hAmbigReal : (B : ℝ) * (ambigCount C parts : ℝ) ≤ (s1 : ℝ) * ((2 ^ (nL + nR) : Nat) : ℝ) := by
    have hCast : ((B * ambigCount C parts : Nat) : ℝ) ≤ ((s1 * 2 ^ (nL + nR) : Nat) : ℝ) :=
      Nat.cast_le.mpr (quantile_mitm_ambig_count_union_bound C parts)
    simpa [Nat.cast_mul] using hCast
  have hDiff : quantileProbHi C parts - quantileProbLo C parts =
      (ambigCount C parts : ℝ) / ((2 ^ (nL + nR) : Nat) : ℝ) := by
    unfold quantileProbHi quantileProbLo
    rw [Nat.cast_add]
    ring
  rw [hDiff, div_le_div_iff₀ hDenPos hBPos]
  linarith

/-- **Headline Deliverable 1 (`quantile_mitm_certified_additive_error`):**
For ARBITRARY unbounded integer weights `w ∈ ℤ`, ARBITRARY upper depth `d ≥ 2`, `1 ≤ B`, and any
`eps : ℝ` with `(s1 : ℝ) / (2 * (B : ℝ)) ≤ eps`, deterministic `Quantile-Tensor-MITM` certifies:
`pLo ≤ pExact ≤ pHi` and `|pMid - pExact| ≤ s₁ / (2 * B) ≤ eps`. -/
theorem quantile_mitm_certified_additive_error {nL nR s1 B : Nat}
    (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
    (eps : ℝ) (hB : 1 ≤ B) (hEps : (s1 : ℝ) / (2 * (B : ℝ)) ≤ eps) :
    quantileProbLo C parts ≤ exactAcceptProb C ∧
    exactAcceptProb C ≤ quantileProbHi C parts ∧
    |quantileProbMid C parts - exactAcceptProb C| ≤ (s1 : ℝ) / (2 * (B : ℝ)) ∧
    |quantileProbMid C parts - exactAcceptProb C| ≤ eps := by
  have hDenPos : (0 : ℝ) < ((2 ^ (nL + nR) : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  have ⟨hLoNat, hHiNat⟩ := quantile_mitm_exact_count_sandwich C parts
  have hLo : quantileProbLo C parts ≤ exactAcceptProb C :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hLoNat) hDenPos.le
  have hHi : exactAcceptProb C ≤ quantileProbHi C parts :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hHiNat) hDenPos.le
  have hWidth := quantile_mitm_width_le C parts hB
  have hMidErrHalf : |quantileProbMid C parts - exactAcceptProb C| ≤
      (quantileProbHi C parts - quantileProbLo C parts) / 2 := by
    unfold quantileProbMid
    rw [abs_le]
    constructor <;> linarith
  have hMidErrSB : |quantileProbMid C parts - exactAcceptProb C| ≤ (s1 : ℝ) / (2 * (B : ℝ)) := by
    have hHalf : (quantileProbHi C parts - quantileProbLo C parts) / 2 ≤ (s1 : ℝ) / (2 * (B : ℝ)) := by
      have h1 : (quantileProbHi C parts - quantileProbLo C parts) / 2 ≤ ((s1 : ℝ) / (B : ℝ)) / 2 :=
        div_le_div_of_nonneg_right hWidth (by norm_num)
      have hEq : ((s1 : ℝ) / (B : ℝ)) / 2 = (s1 : ℝ) / (2 * (B : ℝ)) := by ring
      linarith
    exact le_trans hMidErrHalf hHalf
  exact ⟨hLo, hHi, hMidErrSB, le_trans hMidErrSB hEps⟩

/-- **White-Box CAPP Promise Decision Soundness (`quantile_mitm_capp_promise_iff`):**
Whenever the exact acceptance probability stays bounded away from `1 / 2` by more than `s₁ / (2 * B)`,
thresholding `quantileProbMid` at `1 / 2` decides `1 / 2 ≤ exactAcceptProb C` identically. -/
theorem quantile_mitm_capp_promise_iff {nL nR s1 B : Nat}
    (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
    (hB : 1 ≤ B)
    (hPromise : (s1 : ℝ) / (2 * (B : ℝ)) < |exactAcceptProb C - (1 / 2 : ℝ)|) :
    ((1 / 2 : ℝ) ≤ quantileProbMid C parts) ↔ ((1 / 2 : ℝ) ≤ exactAcceptProb C) := by
  have hErr := (quantile_mitm_certified_additive_error C parts
    ((s1 : ℝ) / (2 * (B : ℝ))) hB (le_refl _)).2.2.1
  have ⟨hErrLo, hErrHi⟩ := abs_le.mp hErr
  by_cases hGe : (1 / 2 : ℝ) ≤ exactAcceptProb C
  · have hAbs : |exactAcceptProb C - (1 / 2 : ℝ)| = exactAcceptProb C - (1 / 2 : ℝ) :=
      abs_of_nonneg (by linarith)
    rw [hAbs] at hPromise
    constructor
    · intro _; exact hGe
    · intro _; linarith
  · have hAbs : |exactAcceptProb C - (1 / 2 : ℝ)| = (1 / 2 : ℝ) - exactAcceptProb C := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [hAbs] at hPromise
    constructor
    · intro hMid; linarith
    · intro hEx; exact absurd hEx hGe

/-- Standard Williams `(2/3, 1/3)` CAPP promise corollary: for any `3 * s₁ + 1 ≤ B`, thresholding
`quantileProbMid` at `1 / 2` decides `2 / 3 ≤ exactAcceptProb C` identically on every circuit
meeting the `(2/3, 1/3)` promise, completely independent of integer weight magnitude `W`. -/
theorem quantile_mitm_capp_decides_two_thirds_one_third {nL nR s1 B : Nat}
    (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
    (hAcc : 3 * s1 + 1 ≤ B)
    (hPromise : (2 / 3 : ℝ) ≤ exactAcceptProb C ∨ exactAcceptProb C ≤ (1 / 3 : ℝ)) :
    ((1 / 2 : ℝ) ≤ quantileProbMid C parts) ↔ ((2 / 3 : ℝ) ≤ exactAcceptProb C) := by
  have hB : 1 ≤ B := by omega
  have h2BPos : (0 : ℝ) < 2 * (B : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hAccReal : 3 * (s1 : ℝ) + 1 ≤ (B : ℝ) := by
    have hCast : ((3 * s1 + 1 : Nat) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hAcc
    simpa [Nat.cast_add, Nat.cast_mul] using hCast
  have hErrLtSixth : (s1 : ℝ) / (2 * (B : ℝ)) < (1 / 6 : ℝ) :=
    (div_lt_iff₀ h2BPos).mpr (by linarith)
  have hGapGeSixth : (1 / 6 : ℝ) ≤ |exactAcceptProb C - (1 / 2 : ℝ)| := by
    cases hPromise with
    | inl hHi =>
      rw [abs_of_nonneg (by linarith)]
      linarith
    | inr hLo =>
      rw [abs_of_neg (by linarith)]
      linarith
  have hIff := quantile_mitm_capp_promise_iff C parts hB (lt_of_lt_of_le hErrLtSixth hGapGeSixth)
  rw [hIff]
  cases hPromise with
  | inl hHi =>
    exact ⟨fun _ => hHi, fun _ => by linarith⟩
  | inr hLo =>
    exact ⟨fun hGe => by linarith, fun hHi => by linarith⟩

/-- Any Pass-Through smooth estimate staying inside `[pLo, pHi]` inherits certified error `≤ s₁ / B`. -/
theorem quantile_mitm_smooth_passthrough_error {nL nR s1 B : Nat}
    (C : WhiteBoxTC0Circuit nL nR s1)
    (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
    (pSmooth : ℝ) (hB : 1 ≤ B)
    (hSmoothLo : quantileProbLo C parts ≤ pSmooth)
    (hSmoothHi : pSmooth ≤ quantileProbHi C parts) :
    |pSmooth - exactAcceptProb C| ≤ (s1 : ℝ) / (B : ℝ) := by
  have hCert := quantile_mitm_certified_additive_error C parts ((s1 : ℝ) / (2 * (B : ℝ))) hB (le_refl _)
  have hWidth := quantile_mitm_width_le C parts hB
  rw [abs_le]
  constructor <;> linarith [hCert.1, hCert.2.1]

theorem one_le_int_two_pow : ∀ k : Nat, (1 : Int) ≤ (2 : Int) ^ k
  | 0 => Int.le_refl 1
  | k + 1 => by
    have ih := one_le_int_two_pow k
    have hStep : (2 : Int) ^ (k + 1) = (2 : Int) ^ k * 2 := pow_succ (2 : Int) k
    omega

/-- Concrete exponential-weight (`W = 2 ^ (n / 2)`) LTF witness confirming zero weight bound `W`. -/
theorem exponential_weight_ltf_witness (n : Nat) :
    ∃ g : IntLTFGate,
      g.wLeft = [(2 : Int) ^ (n / 2)] ∧
      g.wRight = [-((2 : Int) ^ (n / 2))] ∧
      evalIntLTF g [true] [false] = true ∧
      evalIntLTF g [false] [true] = false := by
  let W : Int := (2 : Int) ^ (n / 2)
  let g : IntLTFGate := { wLeft := [W], wRight := [-W], theta := 1 }
  have hWpos : (1 : Int) ≤ W := one_le_int_two_pow (n / 2)
  refine ⟨g, rfl, rfl, ?_, ?_⟩
  · show decide ((1 : Int) ≤ (W + 0) + (0 + 0)) = true
    exact decide_eq_true (by omega)
  · show decide ((1 : Int) ≤ (0 + 0) + (-W + 0)) = false
    exact decide_eq_false (by omega)

/-! ## 4. Sub-`2 ^ n` White-Box `FastCAPP` Unit-Op Budget & Conditional `WilliamsBridge` Wrapper -/

/-- Unit-cost integer operation model of `Quantile-Tensor-MITM`:
`s₁ * 3 ^ s₁ * 2 ^ ((n + 1) / 2) + s₁ * (2 * B) ^ s₁`, handling both even and odd `n`
(`n_R = ⌈n / 2⌉ = (n + 1) / 2`). Counts unit-cost integer additions/comparisons; bit-level
complexity adds `O(log W)` per integer op for super-exponential `W`, and upper-table setup adds
`O(3 ^ s₁ · S_up + s₁ · n_R)`. -/
def qmitmOps (n s1 B : Nat) : Nat :=
  s1 * 3 ^ s1 * 2 ^ ((n + 1) / 2) + s1 * (2 * B) ^ s1

/-- Working memory model of `Quantile-Tensor-MITM`: `2 ^ ((n + 1) / 2) + (2 * B) ^ s₁`
(strictly `< 2 ^ n`, never materializing a `2 ^ n` truth table). -/
def qmitmSpace (n s1 B : Nat) : Nat :=
  2 ^ ((n + 1) / 2) + (2 * B) ^ s1

theorem pow_three_le_pow_two_double (s1 : Nat) : 3 ^ s1 ≤ 2 ^ (2 * s1) := by
  induction s1 with
  | zero => exact Nat.le_refl 1
  | succ s1 ih =>
    have hExp : 2 * (s1 + 1) = 2 * s1 + 2 := by omega
    rw [Nat.pow_succ, hExp, Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := by decide
    rw [h4]
    have hStep : 3 ^ s1 * 3 ≤ 2 ^ (2 * s1) * 3 := Nat.mul_le_mul_right 3 ih
    have hStep2 : 2 ^ (2 * s1) * 3 ≤ 2 ^ (2 * s1) * 4 := Nat.mul_le_mul_left _ (by decide)
    exact Nat.le_trans hStep hStep2

/-- Cube-root linear slack: any `k ≥ 4` with `k ^ 3 ≤ n` satisfies `16 * k ≤ n`. -/
theorem cube_root_linear_slack (n k : Nat) (hk4 : 4 ≤ k) (hCube : k ^ 3 ≤ n) :
    16 * k ≤ n := by
  have hSq : 16 ≤ k * k := Nat.mul_le_mul hk4 hk4
  have hMul : 16 * k ≤ (k * k) * k := Nat.mul_le_mul_right k hSq
  have hPow : (k * k) * k = k ^ 3 := by ring
  rw [hPow] at hMul
  exact Nat.le_trans hMul hCube

/-- **Sub-Exponential White-Box `FastCAPP` Unit-Op Bound (`quantile_mitm_subexp_ops_bound`):**
Whenever `2 ≤ L`, `2 * B ≤ 2 ^ L`, `s1 ≤ 2 ^ L`, `L * s1 ≤ n / 4`, and `L + k + 1 ≤ n / 4`,
both `qmitmOps` and `qmitmSpace` are bounded by `2 ^ (n - k)` (strictly `< 2 ^ n` when `1 ≤ k ≤ n`)
for every even or odd `n`, without materializing a `2 ^ n` truth table. -/
theorem quantile_mitm_subexp_ops_bound (n s1 B L k : Nat)
    (hL2 : 2 ≤ L) (hBins : 2 * B ≤ 2 ^ L) (hFanPow : s1 ≤ 2 ^ L)
    (hFanRegime : L * s1 ≤ n / 4) (hSlack : L + k + 1 ≤ n / 4) :
    qmitmOps n s1 B ≤ 2 ^ (n - k) ∧ qmitmSpace n s1 B ≤ 2 ^ (n - k) := by
  have hTwoS1 : 2 * s1 ≤ L * s1 := Nat.mul_le_mul_right s1 hL2
  have hExp1 : L + 2 * s1 + (n + 1) / 2 ≤ n - k - 1 := by omega
  have hExp2 : L + L * s1 ≤ n - k - 1 := by omega
  have hHalfTerm : s1 * 3 ^ s1 * 2 ^ ((n + 1) / 2) ≤ 2 ^ (n - k - 1) := by
    calc s1 * 3 ^ s1 * 2 ^ ((n + 1) / 2)
        ≤ 2 ^ L * 2 ^ (2 * s1) * 2 ^ ((n + 1) / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hFanPow (pow_three_le_pow_two_double s1))
      _ = 2 ^ (L + 2 * s1 + (n + 1) / 2) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 2 ^ (n - k - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hExp1
  have hTensorTerm : s1 * (2 * B) ^ s1 ≤ 2 ^ (n - k - 1) := by
    calc s1 * (2 * B) ^ s1
        ≤ 2 ^ L * (2 ^ L) ^ s1 := Nat.mul_le_mul hFanPow (Nat.pow_le_pow_left hBins s1)
      _ = 2 ^ (L + L * s1) := by rw [Nat.pow_add, Nat.pow_mul]
      _ ≤ 2 ^ (n - k - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hExp2
  have hSumTwo : 2 ^ (n - k - 1) + 2 ^ (n - k - 1) = 2 ^ (n - k) := by
    have hPos : 1 ≤ n - k := by omega
    have hSub : (n - k - 1) + 1 = n - k := Nat.sub_add_cancel hPos
    calc 2 ^ (n - k - 1) + 2 ^ (n - k - 1)
        = 2 ^ (n - k - 1) * 2 := by omega
      _ = 2 ^ ((n - k - 1) + 1) := by rw [Nat.pow_succ]
      _ = 2 ^ (n - k) := by rw [hSub]
  have hOps : qmitmOps n s1 B ≤ 2 ^ (n - k) := by
    unfold qmitmOps
    rw [← hSumTwo]
    exact Nat.add_le_add hHalfTerm hTensorTerm
  have hSpace : qmitmSpace n s1 B ≤ 2 ^ (n - k) := by
    unfold qmitmSpace
    have hSpace1 : 2 ^ ((n + 1) / 2) ≤ 2 ^ (n - k - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hSpace2 : (2 * B) ^ s1 ≤ 2 ^ (n - k - 1) := by
      calc (2 * B) ^ s1
          ≤ (2 ^ L) ^ s1 := Nat.pow_le_pow_left hBins s1
        _ = 2 ^ (L * s1) := by rw [Nat.pow_mul]
        _ ≤ 2 ^ (n - k - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [← hSumTwo]
    exact Nat.add_le_add hSpace1 hSpace2
  exact ⟨hOps, hSpace⟩

/-- **Linear-Saving White-Box `FastCAPP` Bound (`quantile_mitm_linear_saving`):**
For `n ≥ 16`, `2 ≤ L ≤ n / 8`, `2 * B ≤ 2 ^ L`, `s1 ≤ 2 ^ L`, and `L * s1 ≤ n / 4`
(`s1 = O(n / log₂(n / eps))`), both `qmitmOps` and `qmitmSpace` achieve a full linear saving
`≤ 2 ^ (n - n / 16) < 2 ^ n` (strictly stronger than `2 ^ (n - Ω(n ^ (1 / 3)))`). -/
theorem quantile_mitm_linear_saving (n s1 B L : Nat)
    (hn : 16 ≤ n) (hL2 : 2 ≤ L) (hLle : L ≤ n / 8)
    (hBins : 2 * B ≤ 2 ^ L) (hFanPow : s1 ≤ 2 ^ L) (hFanRegime : L * s1 ≤ n / 4) :
    qmitmOps n s1 B ≤ 2 ^ (n - n / 16) ∧ qmitmOps n s1 B < 2 ^ n ∧ qmitmSpace n s1 B < 2 ^ n := by
  have hSlack : L + n / 16 + 1 ≤ n / 4 := by omega
  have ⟨hOps, hSpace⟩ := quantile_mitm_subexp_ops_bound n s1 B L (n / 16) hL2 hBins hFanPow hFanRegime hSlack
  have hLtExp : n - n / 16 < n := by omega
  have hPowLt : 2 ^ (n - n / 16) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hLtExp
  exact ⟨hOps, Nat.lt_of_le_of_lt hOps hPowLt, Nat.lt_of_le_of_lt hSpace hPowLt⟩

/-- **Cube-Root `2 ^ (n - k)` (`k ^ 3 ≤ n`) White-Box `FastCAPP` Corollary (`quantile_mitm_cube_root_saving`):**
Immediate specialization of `quantile_mitm_subexp_ops_bound` to any cube-root saving `4 ≤ k`, `k ^ 3 ≤ n`
for `n ≥ 64`. -/
theorem quantile_mitm_cube_root_saving (n s1 B L k : Nat)
    (hn : 64 ≤ n) (hk4 : 4 ≤ k) (hCube : k ^ 3 ≤ n)
    (hL2 : 2 ≤ L) (hLle : L ≤ n / 8)
    (hBins : 2 * B ≤ 2 ^ L) (hFanPow : s1 ≤ 2 ^ L) (hFanRegime : L * s1 ≤ n / 4) :
    qmitmOps n s1 B ≤ 2 ^ (n - k) ∧ qmitmOps n s1 B < 2 ^ n ∧ qmitmSpace n s1 B < 2 ^ n := by
  have h16k : 16 * k ≤ n := cube_root_linear_slack n k hk4 hCube
  have hSlack : L + k + 1 ≤ n / 4 := by omega
  have ⟨hOps, hSpace⟩ := quantile_mitm_subexp_ops_bound n s1 B L k hL2 hBins hFanPow hFanRegime hSlack
  have hLtExp : n - k < n := by omega
  have hPowLt : 2 ^ (n - k) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hLtExp
  exact ⟨hOps, Nat.lt_of_le_of_lt hOps hPowLt, Nat.lt_of_le_of_lt hSpace hPowLt⟩

/-- Conditional `WilliamsBridge` parameter bundle coupling a supplied circuit class `C` and exact
distinguisher to a `TC^0[s₁ = O(n / log n)]` `Quantile-Tensor-MITM` schedule satisfying both the
`(2/3, 1/3)` CAPP accuracy threshold (`3 * s1Of n + 1 ≤ binOf n`) and the sub-exponential
`qmitmOps < 2 ^ n` budget. -/
structure TC0SparseBottomSpec where
  C : CircuitClass
  distinguish : Nat → Nat → Bool
  soundForClass : ∀ c x : Nat, distinguish c x = C.eval c x
  s1Of : Nat → Nat
  binOf : Nat → Nat
  logWidthOf : Nat → Nat
  savingOf : Nat → Nat
  n0 : Nat
  n0_ge_64 : 64 ≤ n0
  saving_ge_4 : ∀ n : Nat, n0 ≤ n → 4 ≤ savingOf n
  saving_cube_le : ∀ n : Nat, n0 ≤ n → (savingOf n) ^ 3 ≤ n
  logWidth_ge_2 : ∀ n : Nat, n0 ≤ n → 2 ≤ logWidthOf n
  logWidth_le : ∀ n : Nat, n0 ≤ n → logWidthOf n ≤ n / 8
  bins_le_pow : ∀ n : Nat, n0 ≤ n → 2 * binOf n ≤ 2 ^ logWidthOf n
  fanin_le_pow : ∀ n : Nat, n0 ≤ n → s1Of n ≤ 2 ^ logWidthOf n
  fanin_regime : ∀ n : Nat, n0 ≤ n → logWidthOf n * s1Of n ≤ n / 4
  accuracy : ∀ n : Nat, n0 ≤ n → 3 * s1Of n + 1 ≤ binOf n

/-- Operation-count schedule `T_fast(n) = qmitmOps n (s1Of n) (binOf n)` for `TC0SparseBottomSpec`. -/
def tc0SparseBottomOps (spec : TC0SparseBottomSpec) (n : Nat) : Nat :=
  qmitmOps n (spec.s1Of n) (spec.binOf n)

/-- Conditional construction of `WilliamsBridge.HasFastCAPP` at the proved sub-`2 ^ n` budget
`tc0SparseBottomOps spec`. -/
def tc0SparseBottomHasFastCAPP (spec : TC0SparseBottomSpec) :
    HasFastCAPP spec.C (tc0SparseBottomOps spec) where
  distinguish := spec.distinguish
  budgetBelowBruteForce := ⟨spec.n0, fun n hn =>
    (quantile_mitm_cube_root_saving n (spec.s1Of n) (spec.binOf n)
      (spec.logWidthOf n) (spec.savingOf n)
      (Nat.le_trans spec.n0_ge_64 hn)
      (spec.saving_ge_4 n hn)
      (spec.saving_cube_le n hn)
      (spec.logWidth_ge_2 n hn)
      (spec.logWidth_le n hn)
      (spec.bins_le_pow n hn)
      (spec.fanin_le_pow n hn)
      (spec.fanin_regime n hn)).2.1⟩
  soundForClass := spec.soundForClass

/-- **Headline Deliverable 2 (`tc0_sparse_bottom_williams_separation`):**
Conditional `WilliamsBridge` separation wrapper at the proved sub-`2 ^ n` `Quantile-Tensor-MITM`
budget `tc0SparseBottomOps spec`: plugging `tc0SparseBottomHasFastCAPP spec` into
`WilliamsBridge.williams_algo_to_lb_contradiction` yields `¬ NEXPSubset sys spec.C T_exp`
for any `spec`, `hHier`, `hEW`, and `hCL`. -/
theorem tc0_sparse_bottom_williams_separation
    {sys : ClockedNondetSystem} (spec : TC0SparseBottomSpec)
    {T_sim T_exp : Nat → Nat}
    (hHier : NTimeHierarchyHyp sys T_sim T_exp)
    (hEW : HasEasyWitness sys spec.C T_exp T_exp)
    (hCL : HasSuccinctCookLevin sys spec.C T_exp (tc0SparseBottomOps spec) T_sim) :
    ¬ NEXPSubset sys spec.C T_exp :=
  williams_algo_to_lb_contradiction hHier (tc0SparseBottomHasFastCAPP spec) hEW hCL

/-- Constructive Williams/IKW dichotomy at budget `tc0SparseBottomOps spec`:
`NEXPSubset sys spec.C T_exp → ¬ HasEasyWitness sys spec.C T_exp T_exp`. -/
theorem tc0_sparse_bottom_williams_dichotomy
    {sys : ClockedNondetSystem} (spec : TC0SparseBottomSpec)
    {T_sim T_exp : Nat → Nat}
    (hHier : NTimeHierarchyHyp sys T_sim T_exp)
    (hCL : HasSuccinctCookLevin sys spec.C T_exp (tc0SparseBottomOps spec) T_sim) :
    NEXPSubset sys spec.C T_exp → ¬ HasEasyWitness sys spec.C T_exp T_exp :=
  williams_dichotomy_of_fast_capp hHier (tc0SparseBottomHasFastCAPP spec) hCL

/-- Non-vacuous concrete `TC0SparseBottomSpec` witness (`s₁ = 3, B = 16, L = 5, k = 4, n₀ = 64`),
confirming every schedule and accuracy inequality is jointly satisfiable for all `n ≥ 64`. -/
def concreteTC0SparseBottomSpec : TC0SparseBottomSpec where
  C := affineCircuitClass
  distinguish := fun c x => affineCircuitClass.eval c x
  soundForClass := fun _ _ => rfl
  s1Of := fun _ => 3
  binOf := fun _ => 16
  logWidthOf := fun _ => 5
  savingOf := fun _ => 4
  n0 := 64
  n0_ge_64 := Nat.le_refl 64
  saving_ge_4 := fun _ _ => Nat.le_refl 4
  saving_cube_le := fun n hn => by
    show 4 ^ 3 ≤ n
    omega
  logWidth_ge_2 := fun _ _ => by
    show 2 ≤ 5
    decide
  logWidth_le := fun n hn => by
    show 5 ≤ n / 8
    omega
  bins_le_pow := fun _ _ => by
    show 2 * 16 ≤ 2 ^ 5
    decide
  fanin_le_pow := fun _ _ => by
    show 3 ≤ 2 ^ 5
    decide
  fanin_regime := fun n hn => by
    show 5 * 3 ≤ n / 4
    omega
  accuracy := fun _ _ => by
    show 3 * 3 + 1 ≤ 16
    decide

/-! ## 5. Wall 1B Budget Boundary of `Quantile-Tensor-MITM` (`s₁ = O(n / log n)` vs `s₁ ≥ n + 1`) -/

/-- **Wall 1B Converse (`wall_1b_tensor_blowup_above_threshold`):**
Once `n ≤ L_lo * s₁` with `2 ^ L_lo ≤ 2 * B` and `1 ≤ s₁`, the prefix-sum tensor cardinality
`(2 * B) ^ s₁` meets or exceeds `2 ^ n`, defeating sub-`2 ^ n` operation count for `qmitmOps`. -/
theorem wall_1b_tensor_blowup_above_threshold (n s1 B L_lo : Nat)
    (hs1 : 1 ≤ s1) (hBinsLo : 2 ^ L_lo ≤ 2 * B) (hAbove : n ≤ L_lo * s1) :
    2 ^ n ≤ (2 * B) ^ s1 ∧ 2 ^ n ≤ qmitmOps n s1 B := by
  have hTensor : 2 ^ n ≤ (2 * B) ^ s1 := by
    calc 2 ^ n
        ≤ 2 ^ (L_lo * s1) := Nat.pow_le_pow_right (by decide : 0 < 2) hAbove
      _ = (2 ^ L_lo) ^ s1 := by rw [Nat.pow_mul]
      _ ≤ (2 * B) ^ s1 := Nat.pow_le_pow_left hBinsLo s1
  have hOps : 2 ^ n ≤ qmitmOps n s1 B := by
    unfold qmitmOps
    have hMul : (2 * B) ^ s1 ≤ s1 * (2 * B) ^ s1 := by
      calc (2 * B) ^ s1
          = 1 * (2 * B) ^ s1 := (Nat.one_mul _).symm
        _ ≤ s1 * (2 * B) ^ s1 := Nat.mul_le_mul_right _ hs1
    exact Nat.le_trans hTensor (Nat.le_trans hMul (Nat.le_add_left _ _))
  exact ⟨hTensor, hOps⟩

/-- **General `TC^0` Superlinear Fan-In Blowup (`wall_1b_superlinear_tc0_exceeds_brute_force`):**
For general `TC^0` circuits with superlinear bottom-layer fan-in `s₁ ≥ n + 1` (e.g., `s₁ = n ^ (1 + δ)`)
and ANY `B ≥ 1`, `(2 * B) ^ s₁` strictly exceeds `2 ^ n` in `qmitmOps` (Wall 1B remains open). -/
theorem wall_1b_superlinear_tc0_exceeds_brute_force (n s1 B : Nat)
    (hB : 1 ≤ B) (hSuper : n + 1 ≤ s1) :
    2 ^ n < (2 * B) ^ s1 ∧ 2 ^ n < qmitmOps n s1 B := by
  have hTwoLe : 2 ≤ 2 * B := by omega
  have hStrict : 2 ^ n < (2 * B) ^ s1 := by
    calc 2 ^ n
        < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)
      _ ≤ 2 ^ s1 := Nat.pow_le_pow_right (by decide : 0 < 2) hSuper
      _ ≤ (2 * B) ^ s1 := Nat.pow_le_pow_left hTwoLe s1
  have hOps : 2 ^ n < qmitmOps n s1 B := by
    unfold qmitmOps
    have hs1 : 1 ≤ s1 := by omega
    have hMul : (2 * B) ^ s1 ≤ s1 * (2 * B) ^ s1 := by
      calc (2 * B) ^ s1
          = 1 * (2 * B) ^ s1 := (Nat.one_mul _).symm
        _ ≤ s1 * (2 * B) ^ s1 := Nat.mul_le_mul_right _ hs1
    exact Nat.lt_of_lt_of_le hStrict (Nat.le_trans hMul (Nat.le_add_left _ _))
  exact ⟨hStrict, hOps⟩

/-- **Wall 1B Budget Boundary of `Quantile-Tensor-MITM` (`wall_1b_sharp_phase_dichotomy`):**
Simultaneously certifies sub-exponential `qmitmOps ≤ 2 ^ (n - k) < 2 ^ n` in the `L * s₁ ≤ n / 4`
sparse-bottom regime and strict `2 ^ n < qmitmOps` blowup at superlinear fan-in `s₁ ≥ n + 1`
(characterizing the method's own budget boundary, not an unconditional lower bound on general `TC^0`). -/
theorem wall_1b_sharp_phase_dichotomy (n s1Sparse s1General B L k : Nat)
    (hn : 64 ≤ n) (hk4 : 4 ≤ k) (hCube : k ^ 3 ≤ n)
    (hB : 1 ≤ B) (hL2 : 2 ≤ L) (hLle : L ≤ n / 8)
    (hBins : 2 * B ≤ 2 ^ L) (hFanPow : s1Sparse ≤ 2 ^ L) (hFanRegime : L * s1Sparse ≤ n / 4)
    (hSuper : n + 1 ≤ s1General) :
    qmitmOps n s1Sparse B ≤ 2 ^ (n - k) ∧
    qmitmOps n s1Sparse B < 2 ^ n ∧
    2 ^ n < qmitmOps n s1General B := by
  have hSub := quantile_mitm_cube_root_saving n s1Sparse B L k hn hk4 hCube hL2 hLle hBins hFanPow hFanRegime
  have hWall := wall_1b_superlinear_tc0_exceeds_brute_force n s1General B hB hSuper
  exact ⟨hSub.1, hSub.2.1, hWall.2⟩

/-! ## 6. `Theorem A4` Anti-CHOPRS Parity/Threshold Conservation (`A4a`, `A4b`, `A4c`) -/

/-- `GF(2)` inner product `<S, y> mod 2` for Walsh–Hadamard character evaluation. -/
def xorDot : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | s :: ss, y :: ys => Bool.xor (s && y) (xorDot ss ys)

/-- Hamming weight `|S|` of a coordinate subset bitmask `S : List Bool`. -/
def hammingWeight : List Bool → Nat
  | [] => 0
  | b :: rest => cond b 1 0 + hammingWeight rest

/-- Real Walsh–Hadamard parity character `χ_S(y) = (-1) ^ <S, y>`. -/
noncomputable def walshChi (S y : List Bool) : ℝ :=
  if xorDot S y then -1 else 1

/-- Probability distribution over `{0,1} ^ N` (linear, nonlinear, or arbitrary randomized channel). -/
structure DistOnBits (N : Nat) where
  prob : List Bool → ℝ
  nonneg : ∀ y : List Bool, y ∈ allBitStrings N → 0 ≤ prob y
  sumOne : sumListReal prob (allBitStrings N) = 1

/-- Exact expectation `E_{y ~ P}[f(y)]` over `{0,1} ^ N`. -/
noncomputable def expectDist {N : Nat} (P : DistOnBits N) (f : List Bool → ℝ) : ℝ :=
  sumListReal (fun y => P.prob y * f y) (allBitStrings N)

theorem expectDist_sub {N : Nat} (P : DistOnBits N) (f g : List Bool → ℝ) :
    expectDist P (fun y => f y - g y) = expectDist P f - expectDist P g := by
  unfold expectDist
  rw [← sumListReal_sub]
  have hEq : ∀ xs : List (List Bool),
      sumListReal (fun y => P.prob y * (f y - g y)) xs =
      sumListReal (fun y => P.prob y * f y - P.prob y * g y) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      change P.prob a * (f a - g a) + sumListReal (fun y => P.prob y * (f y - g y)) rest =
        (P.prob a * f a - P.prob a * g a) + sumListReal (fun y => P.prob y * f y - P.prob y * g y) rest
      rw [ih]
      ring
  exact hEq (allBitStrings N)

theorem expectDist_mono {N : Nat} (P : DistOnBits N) (f g : List Bool → ℝ)
    (hLe : ∀ y : List Bool, y ∈ allBitStrings N → f y ≤ g y) :
    expectDist P f ≤ expectDist P g := by
  unfold expectDist
  apply sumListReal_le_of_pointwise
  intro y hy
  exact mul_le_mul_of_nonneg_left (hLe y hy) (P.nonneg y hy)

theorem abs_expectDist_le {N : Nat} (P : DistOnBits N) (f : List Bool → ℝ) (bound : ℝ)
    (hB : ∀ y : List Bool, y ∈ allBitStrings N → |f y| ≤ bound) :
    |expectDist P f| ≤ bound := by
  unfold expectDist
  have h1 := abs_sumListReal_le (fun y => P.prob y * f y) (allBitStrings N)
  have h2 : sumListReal (fun y => |P.prob y * f y|) (allBitStrings N) ≤
      sumListReal (fun y => P.prob y * bound) (allBitStrings N) := by
    apply sumListReal_le_of_pointwise
    intro y hy
    rw [abs_mul, abs_of_nonneg (P.nonneg y hy)]
    exact mul_le_mul_of_nonneg_left (hB y hy) (P.nonneg y hy)
  have h3 : sumListReal (fun y => P.prob y * bound) (allBitStrings N) = bound := by
    have hComm : ∀ xs : List (List Bool),
        sumListReal (fun y => P.prob y * bound) xs =
        sumListReal (fun y => bound * P.prob y) xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        change P.prob a * bound + sumListReal (fun y => P.prob y * bound) rest =
          bound * P.prob a + sumListReal (fun y => bound * P.prob y) rest
        rw [ih]
        ring
    rw [hComm, ← sumListReal_mul_left, P.sumOne, mul_one]
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

/-- Real multilinear polynomial on `{0,1} ^ N` represented in the Walsh–Hadamard Fourier basis. -/
abbrev WalshPoly := List (List Bool × ℝ)

/-- Degree bound `deg_ℝ(Q) ≤ t`: every active Walsh character has weight `|S| ≤ t`. -/
def WalshPoly.degLe (t : Nat) (Q : WalshPoly) : Prop :=
  ∀ term : List Bool × ℝ, term ∈ Q → hammingWeight term.1 ≤ t

/-- Evaluation of a Walsh–Fourier polynomial at `y ∈ {0,1} ^ N`. -/
noncomputable def WalshPoly.eval (Q : WalshPoly) (y : List Bool) : ℝ :=
  sumListReal (fun term => term.2 * walshChi term.1 y) Q

/-- Exact `t`-wise local indistinguishability (zero low-degree Fourier difference `∀ |S| ≤ t`). -/
def ExactTWiseIndist {N : Nat} (t : Nat) (P1 P0 : DistOnBits N) : Prop :=
  ∀ S : List Bool, hammingWeight S ≤ t → expectDist P1 (walshChi S) = expectDist P0 (walshChi S)

/-- **`Theorem A4a` Core (`theorem_a4a_low_deg_poly_zero_advantage`):**
Under exact `t`-wise local blindness (linear OR nonlinear!), EVERY real polynomial of degree `≤ t`
has identically zero distinguishing advantage between `P1` and `P0`. -/
theorem theorem_a4a_low_deg_poly_zero_advantage {N t : Nat} (P1 P0 : DistOnBits N)
    (Q : WalshPoly) (hBlind : ExactTWiseIndist t P1 P0) (hDeg : Q.degLe t) :
    expectDist P1 (WalshPoly.eval Q) = expectDist P0 (WalshPoly.eval Q) := by
  induction Q with
  | nil =>
    have hZ : ∀ (P : DistOnBits N) (xs : List (List Bool)),
        sumListReal (fun y => P.prob y * (0 : ℝ)) xs = 0 := by
      intro P xs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        change P.prob a * 0 + sumListReal (fun y => P.prob y * 0) rest = 0
        rw [ih]
        ring
    change sumListReal (fun y => P1.prob y * (0 : ℝ)) (allBitStrings N) =
      sumListReal (fun y => P0.prob y * (0 : ℝ)) (allBitStrings N)
    rw [hZ P1 (allBitStrings N), hZ P0 (allBitStrings N)]
  | cons hd tl ih =>
    have hHdDeg : hammingWeight hd.1 ≤ t := hDeg hd (List.Mem.head tl)
    have hTlDeg : WalshPoly.degLe t tl := fun term ht => hDeg term (List.Mem.tail hd ht)
    have hSplit : ∀ (P : DistOnBits N),
        expectDist P (WalshPoly.eval (hd :: tl)) =
        hd.2 * expectDist P (walshChi hd.1) + expectDist P (WalshPoly.eval tl) := by
      intro P
      unfold expectDist WalshPoly.eval
      have hDist : ∀ xs : List (List Bool),
          sumListReal (fun y => P.prob y * (hd.2 * walshChi hd.1 y +
            sumListReal (fun term => term.2 * walshChi term.1 y) tl)) xs =
          hd.2 * sumListReal (fun y => P.prob y * walshChi hd.1 y) xs +
          sumListReal (fun y => P.prob y * sumListReal (fun term => term.2 * walshChi term.1 y) tl) xs := by
        intro xs
        induction xs with
        | nil =>
          change (0 : ℝ) = hd.2 * 0 + 0
          ring
        | cons a rest ihr =>
          change P.prob a * (hd.2 * walshChi hd.1 a +
              sumListReal (fun term => term.2 * walshChi term.1 a) tl) +
            sumListReal (fun y => P.prob y * (hd.2 * walshChi hd.1 y +
              sumListReal (fun term => term.2 * walshChi term.1 y) tl)) rest =
            hd.2 * (P.prob a * walshChi hd.1 a +
              sumListReal (fun y => P.prob y * walshChi hd.1 y) rest) +
            (P.prob a * sumListReal (fun term => term.2 * walshChi term.1 a) tl +
              sumListReal (fun y => P.prob y * sumListReal (fun term => term.2 * walshChi term.1 y) tl) rest)
          rw [ihr]
          ring
      exact hDist (allBitStrings N)
    rw [hSplit P1, hSplit P0, hBlind hd.1 hHdDeg, ih hTlDeg]

/-- **`Theorem A4a` `L_∞` Approximation Lower Bound (`theorem_a4a_linf_approx_lower_bound`):**
Any global distinguisher `D` achieving advantage `≥ γ` against exact `t`-wise blind distributions
cannot be uniformly approximated by ANY degree-`≤ t` polynomial within error `< γ / 2`. -/
theorem theorem_a4a_linf_approx_lower_bound {N t : Nat} (P1 P0 : DistOnBits N)
    (D : List Bool → ℝ) (Q : WalshPoly) (γ err : ℝ)
    (hBlind : ExactTWiseIndist t P1 P0) (hDeg : Q.degLe t)
    (hAdv : γ ≤ |expectDist P1 D - expectDist P0 D|)
    (hApprox : ∀ y : List Bool, y ∈ allBitStrings N → |D y - WalshPoly.eval Q y| ≤ err) :
    γ / 2 ≤ err := by
  have hQEq := theorem_a4a_low_deg_poly_zero_advantage P1 P0 Q hBlind hDeg
  have hRewrite : expectDist P1 D - expectDist P0 D =
      expectDist P1 (fun y => D y - WalshPoly.eval Q y) -
      expectDist P0 (fun y => D y - WalshPoly.eval Q y) := by
    rw [expectDist_sub, expectDist_sub, hQEq]
    ring
  have hE1 : |expectDist P1 (fun y => D y - WalshPoly.eval Q y)| ≤ err :=
    abs_expectDist_le P1 (fun y => D y - WalshPoly.eval Q y) err hApprox
  have hE0 : |expectDist P0 (fun y => D y - WalshPoly.eval Q y)| ≤ err :=
    abs_expectDist_le P0 (fun y => D y - WalshPoly.eval Q y) err hApprox
  have ⟨h1Lo, h1Hi⟩ := abs_le.mp hE1
  have ⟨h0Lo, h0Hi⟩ := abs_le.mp hE0
  have hDiffBound : |expectDist P1 D - expectDist P0 D| ≤ 2 * err := by
    rw [hRewrite, abs_le]
    constructor <;> linarith
  linarith

/-- **`Theorem A4a` Sandwiching Gap Lower Bound (`theorem_a4a_sandwiching_gap_lower_bound`):**
For any upper-sandwiching polynomial `P_hi` of degree `≤ t` and any lower bound `P_lo`
(`P_lo ≤ D ≤ P_hi` on `{0,1} ^ N`), exact `t`-wise blindness forces `E_{P0}[P_hi - P_lo] ≥ γ`
(note only `P_hi` needs degree `≤ t`). -/
theorem theorem_a4a_sandwiching_gap_lower_bound {N t : Nat} (P1 P0 : DistOnBits N)
    (D : List Bool → ℝ) (P_lo P_hi : WalshPoly) (γ : ℝ)
    (hBlind : ExactTWiseIndist t P1 P0) (hHiDeg : P_hi.degLe t)
    (hSand : ∀ y : List Bool, y ∈ allBitStrings N →
      WalshPoly.eval P_lo y ≤ D y ∧ D y ≤ WalshPoly.eval P_hi y)
    (hAdv : γ ≤ expectDist P1 D - expectDist P0 D) :
    γ ≤ expectDist P0 (fun y => WalshPoly.eval P_hi y - WalshPoly.eval P_lo y) := by
  have hHiEq := theorem_a4a_low_deg_poly_zero_advantage P1 P0 P_hi hBlind hHiDeg
  have hUpper : expectDist P1 D ≤ expectDist P1 (WalshPoly.eval P_hi) :=
    expectDist_mono P1 D (WalshPoly.eval P_hi) (fun y hy => (hSand y hy).2)
  have hLower : expectDist P0 (WalshPoly.eval P_lo) ≤ expectDist P0 D :=
    expectDist_mono P0 (WalshPoly.eval P_lo) D (fun y hy => (hSand y hy).1)
  rw [expectDist_sub]
  linarith

/-- **Arithmetic Core of `Theorem A4b` (`Planted-Tribe` Coupling Union Bound):**
With the block-level planted-tribe hit probabilities `alloc_i / m` supplied as hypotheses,
any `t`-query allocation `∑ alloc_i ≤ t` across `k` blocks satisfies `∑ alloc_i / m ≤ t / m ≤ δ`. -/
theorem theorem_a4b_planted_tribe_coupling_tv_bound {k : Nat} (m t : Nat) (δ : ℝ)
    (alloc : Fin k → Nat) (hm : 1 ≤ m) (hBudget : sumFinNat alloc ≤ t)
    (hDelta : (t : ℝ) / (m : ℝ) ≤ δ) :
    sumFinReal (fun i => (alloc i : ℝ) / (m : ℝ)) ≤ (t : ℝ) / (m : ℝ) ∧
    sumFinReal (fun i => (alloc i : ℝ) / (m : ℝ)) ≤ δ := by
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hm)
  rw [sumFinReal_div_const, sumFinReal_cast_nat]
  have h1 : (sumFinNat alloc : ℝ) / (m : ℝ) ≤ (t : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hBudget) hmPos.le
  exact ⟨h1, le_trans h1 hDelta⟩

/-- Elementary Bernoulli inequality `1 - t * x ≤ (1 - x) ^ t` for `0 ≤ x ≤ 1`. -/
theorem bernoulli_one_sub_pow_ge (x : ℝ) (t : Nat) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (t : ℝ) * x ≤ (1 - x) ^ t := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hOneSub : 0 ≤ 1 - x := by linarith
    have hMul : (1 - (t : ℝ) * x) * (1 - x) ≤ (1 - x) ^ t * (1 - x) :=
      mul_le_mul_of_nonneg_right ih hOneSub
    have hSq : 0 ≤ (t : ℝ) * x ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hExp : (1 - (t : ℝ) * x) * (1 - x) = 1 - ((t : ℝ) + 1) * x + (t : ℝ) * x ^ 2 := by ring
    linarith

/-- **Arithmetic Core of `Theorem A4b` (`Noisy-Repetition` Hellinger Step):**
With per-coordinate squared-Hellinger step `4 * η ^ 2 ≤ 1` supplied as hypothesis, Bernoulli's
inequality bounds `1 - (1 - 4 * η ^ 2) ^ t ≤ 4 * t * η ^ 2 ≤ δ ^ 2`. -/
theorem theorem_a4b_noisy_repetition_hellinger_tv_bound (t : Nat) (η δ : ℝ)
    (hStep : 4 * η ^ 2 ≤ 1) (hTarget : 4 * (t : ℝ) * η ^ 2 ≤ δ ^ 2) :
    1 - (1 - 4 * η ^ 2) ^ t ≤ 4 * (t : ℝ) * η ^ 2 ∧
    1 - (1 - 4 * η ^ 2) ^ t ≤ δ ^ 2 := by
  have hx0 : 0 ≤ 4 * η ^ 2 := by positivity
  have hBern := bernoulli_one_sub_pow_ge (4 * η ^ 2) t hx0 hStep
  have h1 : 1 - (1 - 4 * η ^ 2) ^ t ≤ 4 * (t : ℝ) * η ^ 2 := by linarith
  exact ⟨h1, le_trans h1 hTarget⟩

/-- **Arithmetic Core of `Theorem A4c` (DNF Grouping Lower Bound):**
Given the group union bound (`pD ≤ ∑ p1_j`), per-group `δ`-approximate blindness (`p1_j ≤ pU_j + δ`),
and base-mass bound (`∑ pU_j ≤ μU`) as explicit hypotheses across `L ≥ 1` groups, any advantage
`γ ≤ pD - μU` forces `γ ≤ L * δ` and `γ / L ≤ δ`. -/
theorem theorem_a4c_dnf_grouping_lower_bound {L : Nat} (hL : 1 ≤ L)
    (pD μU δ γ : ℝ) (p1 pU : Fin L → ℝ)
    (hUnion : pD ≤ sumFinReal p1)
    (hBlindGroup : ∀ j : Fin L, p1 j ≤ pU j + δ)
    (hBaseMass : sumFinReal pU ≤ μU)
    (hAdv : γ ≤ pD - μU) :
    γ ≤ (L : ℝ) * δ ∧ γ / (L : ℝ) ≤ δ := by
  have hLPos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hL)
  have hSum1 : sumFinReal p1 ≤ sumFinReal (fun j => pU j + δ) :=
    sumFinReal_le_of_pointwise p1 (fun j => pU j + δ) hBlindGroup
  rw [sumFinReal_add, sumFinReal_const] at hSum1
  have hGamma : γ ≤ (L : ℝ) * δ := by linarith
  have hDiv : γ / (L : ℝ) ≤ δ := (div_le_iff₀ hLPos).mpr (by linarith)
  exact ⟨hGamma, hDiv⟩

/-- **`Theorem A4c` Hardness-Magnification Padding Collapse (`theorem_a4c_magnification_padding_collapse`):**
Whenever parity-free approximate blindness pads input length `N → N' = N ^ (1 + α + β)` with
`epsMag < α + β`, a barely-superlinear lower bound `N ^ (1 + epsMag)` collapses strictly below
linear size `(N') ^ ((1 + epsMag) / (1 + α + β)) < N'`. -/
theorem theorem_a4c_magnification_padding_collapse (epsMag α β : ℝ)
    (hAlpha : 0 ≤ α) (hBeta : 0 ≤ β) (hGap : epsMag < α + β) :
    (1 + epsMag) / (1 + α + β) < 1 := by
  have hDenPos : 0 < 1 + α + β := by linarith
  exact (div_lt_one hDenPos).mpr (by linarith)

/-- Concrete TC0-1 padding-collapse witness (`epsMag = 0.05, α = 0.10, β = 0.05`):
effective exponents collapse to `1.05 / 1.15 < 1` (`Planted-Tribe`) and `1.05 / 1.20 < 1`
(`Noisy-Repetition`). -/
theorem theorem_a4c_concrete_padding_collapse_witness :
    (1 + (5 / 100 : ℝ)) / (1 + (10 / 100 : ℝ) + (5 / 100 : ℝ)) < 1 ∧
    (1 + (5 / 100 : ℝ)) / (1 + (10 / 100 : ℝ) + 2 * (5 / 100 : ℝ)) < 1 := by
  constructor
  · exact theorem_a4c_magnification_padding_collapse (5 / 100) (10 / 100) (5 / 100)
      (by norm_num) (by norm_num) (by norm_num)
  · exact theorem_a4c_magnification_padding_collapse (5 / 100) (10 / 100) (2 * (5 / 100))
      (by norm_num) (by norm_num) (by norm_num)

/-! ## 7. Explicit Non-Vacuous Honesty Boundaries (`NEXP ⊭ NP`, Wall 1B, Model–World & Is–Ought) -/

/-- **Preserved `GAP_2` Honesty Boundary (`tc0_nexp_separation_never_entails_np_separation`):**
Even after proving `NEXP ⊄ spec.C` via `tc0_sparse_bottom_williams_separation`,
`WilliamsBridge.nexp_lower_bound_never_entails_np_lower_bound` proves this NEVER entails `NP ⊄ P/poly`. -/
theorem tc0_nexp_separation_never_entails_np_separation
    {sys : ClockedNondetSystem} (spec : TC0SparseBottomSpec)
    {T_sim T_exp : Nat → Nat}
    (hHier : NTimeHierarchyHyp sys T_sim T_exp)
    (hEW : HasEasyWitness sys spec.C T_exp T_exp)
    (hCL : HasSuccinctCookLevin sys spec.C T_exp (tc0SparseBottomOps spec) T_sim)
    (entails : ∀ d v, holdsNexpLowerBound d v → npLowerBoundTarget v) :
    ∀ v : Bool, ¬ holdsNexpLowerBound
      { sys := sys, C := spec.C, T_exp := T_exp,
        nexpSeparated := tc0_sparse_bottom_williams_separation spec hHier hEW hCL } v :=
  nexp_lower_bound_never_entails_np_lower_bound
    { sys := sys, C := spec.C, T_exp := T_exp,
      nexpSeparated := tc0_sparse_bottom_williams_separation spec hHier hEW hCL }
    entails

/-- State carrying a proved sparse-bottom `TC^0[s₁ = O(n / log n)]` separation, parameterized
independently of whether general `TC^0` (`s₁ = n ^ (1 + δ)`) is separated (Wall 1B open). -/
structure SparseTC0World where
  sys : ClockedNondetSystem
  spec : TC0SparseBottomSpec
  T_exp : Nat → Nat
  sparseSeparated : ¬ NEXPSubset sys spec.C T_exp

/-- Concrete spec on the all-`false` circuit class inhabiting `SparseTC0World` non-vacuously. -/
def concreteFalseTC0Spec : TC0SparseBottomSpec where
  C := { eval := fun _ _ => false, cSize := fun _ => 0 }
  distinguish := fun _ _ => false
  soundForClass := fun _ _ => rfl
  s1Of := fun _ => 3
  binOf := fun _ => 16
  logWidthOf := fun _ => 5
  savingOf := fun _ => 4
  n0 := 64
  n0_ge_64 := Nat.le_refl 64
  saving_ge_4 := fun _ _ => Nat.le_refl 4
  saving_cube_le := fun n hn => by
    show 4 ^ 3 ≤ n
    omega
  logWidth_ge_2 := fun _ _ => by
    show 2 ≤ 5
    decide
  logWidth_le := fun n hn => by
    show 5 ≤ n / 8
    omega
  bins_le_pow := fun _ _ => by
    show 2 * 16 ≤ 2 ^ 5
    decide
  fanin_le_pow := fun _ _ => by
    show 3 ≤ 2 ^ 5
    decide
  fanin_regime := fun n hn => by
    show 5 * 3 ≤ n / 4
    omega
  accuracy := fun _ _ => by
    show 3 * 3 + 1 ≤ 16
    decide

/-- Concrete inhabited `SparseTC0World` witnessing non-vacuity of Wall 1B non-entailment. -/
def concreteSparseTC0World : SparseTC0World where
  sys := toyClockedSystem
  spec := concreteFalseTC0Spec
  T_exp := fun x => x + 1
  sparseSeparated := fun hSub =>
    match hSub (fun _ => true) ⟨0, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩⟩ with
    | ⟨_, hc⟩ => nomatch (hc 0).mp rfl

/-- Predicate asserting sparse-bottom `TC^0` separation, independent of `generalTC0Separated`. -/
def holdsSparseTC0Separation (w : SparseTC0World) (_generalTC0Separated : Bool) : Prop :=
  ¬ NEXPSubset w.sys w.spec.C w.T_exp

/-- Target asserting general polynomial-size `TC^0` separation (`generalTC0Separated = true`). -/
def generalTC0SeparationTarget (generalTC0Separated : Bool) : Prop :=
  generalTC0Separated = true

/-- **Wall 1B Non-Entailment (`sparse_tc0_separation_never_entails_general_tc0_separation`):**
Via `Becoming.Kernel.Modal.ParamIndep.not_entails`, separating `TC^0[s₁ = O(n / log n)]`
never entails separating general `TC^0[s₁ = n ^ (1 + δ)]` (Wall 1B remains open). -/
theorem sparse_tc0_separation_never_entails_general_tc0_separation
    (w : SparseTC0World)
    (entails : ∀ d v, holdsSparseTC0Separation d v → generalTC0SeparationTarget v) :
    ∀ v : Bool, ¬ holdsSparseTC0Separation w v := by
  have hInd : ParamIndep holdsSparseTC0Separation :=
    paramIndep_of_dynamics (fun d : SparseTC0World => ¬ NEXPSubset d.sys d.spec.C d.T_exp)
  have hFail : ¬ generalTC0SeparationTarget false := fun h => Bool.false_ne_true h
  intro v
  exact ParamIndep.not_entails hInd entails hFail

/-- Direct existential refutation using `concreteSparseTC0World`: no universal entailment from
`holdsSparseTC0Separation` to `generalTC0SeparationTarget` exists. -/
theorem sparse_tc0_not_entails_general_tc0 :
    ¬ (∀ d v, holdsSparseTC0Separation d v → generalTC0SeparationTarget v) := fun entails =>
  sparse_tc0_separation_never_entails_general_tc0_separation
    concreteSparseTC0World entails false concreteSparseTC0World.sparseSeparated

/-- Trajectory pairing finite-scale white-box `TC^0` benchmark outcomes with an eternal asymptotic
circuit separation bit. -/
structure WhiteBoxBenchmarkRun where
  finiteScalePass : Nat → Bool
  asymptoticSeparated : Bool

/-- Observable finite benchmark prefix up to horizon `T`. -/
def whiteBoxBenchmarkPrefix (T : Nat) (r : WhiteBoxBenchmarkRun) : Nat → Bool :=
  fun t => if t < T then r.finiteScalePass t else false

/-- **Model–World Boundary (`whitebox_finite_benchmarks_never_entail_asymptotic_separation`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, finite-horizon benchmark
prefixes never constitute a sound-and-complete certificate of eternal asymptotic separation
(`Finite ⊭ Eternal`). -/
theorem whitebox_finite_benchmarks_never_entail_asymptotic_separation (T : Nat)
    (cert : WhiteBoxBenchmarkRun → Prop)
    (hClosed : Closed (fun a b => whiteBoxBenchmarkPrefix T a = whiteBoxBenchmarkPrefix T b) cert) :
    ¬ ((∀ r, r.asymptoticSeparated = true → cert r) ∧
       (∀ r, cert r → r.asymptoticSeparated = true)) := by
  let rYes : WhiteBoxBenchmarkRun := { finiteScalePass := fun _ => true, asymptoticSeparated := true }
  let rNo : WhiteBoxBenchmarkRun := { finiteScalePass := fun _ => true, asymptoticSeparated := false }
  have hAgree : whiteBoxBenchmarkPrefix T rYes = whiteBoxBenchmarkPrefix T rNo := rfl
  have hYes : rYes.asymptoticSeparated = true := rfl
  have hNo : ¬ (rNo.asymptoticSeparated = true) := fun h => Bool.false_ne_true h
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => whiteBoxBenchmarkPrefix T a = whiteBoxBenchmarkPrefix T b)
    (TailProp := fun r => r.asymptoticSeparated = true)
    hAgree hYes hNo cert hClosed).2.2

/-- White-box `TC^0` mechanistic state carrying a proved `qmitmOps ≤ 2 ^ (n - k)` bound. -/
structure WhiteBoxTC0State where
  n : Nat
  s1 : Nat
  B : Nat
  k : Nat
  opsBound : qmitmOps n s1 B ≤ 2 ^ (n - k)

/-- Concrete inhabited `WhiteBoxTC0State` (`n = 64, s₁ = 3, B = 16, k = 4`), witnessing non-vacuity. -/
def concreteWhiteBoxTC0State : WhiteBoxTC0State where
  n := 64
  s1 := 3
  B := 16
  k := 4
  opsBound :=
    (quantile_mitm_cube_root_saving 64 3 16 5 4
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).1

/-- Mechanistic invariant independent of any normative orientation. -/
def whiteBoxMechanisticLaw (s : WhiteBoxTC0State) (_normativeOrient : Bool) : Prop :=
  qmitmOps s.n s.s1 s.B ≤ 2 ^ (s.n - s.k)

/-- Evaluative orientation target (`normativeOrient = true`). -/
def whiteBoxOrientationTarget (normativeOrient : Bool) : Prop :=
  normativeOrient = true

/-- **Is–Ought Boundary (`whitebox_tc0_bounds_never_entail_orientation`):**
Via `Becoming.EvaluativeIndependence.Independent.not_entails`, white-box `TC^0` complexity and
anti-CHOPRS bounds never entail any normative orientation (`Dynamics ⊭ Orientation`). -/
theorem whitebox_tc0_bounds_never_entail_orientation
    (s : WhiteBoxTC0State)
    (entails : ∀ d v, whiteBoxMechanisticLaw d v → whiteBoxOrientationTarget v) :
    ∀ v : Bool, ¬ whiteBoxMechanisticLaw s v := by
  have hInd : Independent whiteBoxMechanisticLaw :=
    independent_of_dynamics (fun d : WhiteBoxTC0State => qmitmOps d.n d.s1 d.B ≤ 2 ^ (d.n - d.k))
  have hFail : ¬ whiteBoxOrientationTarget false := fun h => Bool.false_ne_true h
  intro v
  exact Independent.not_entails hInd entails hFail

/-- Direct existential refutation using `concreteWhiteBoxTC0State`: no universal entailment from
`whiteBoxMechanisticLaw` to `whiteBoxOrientationTarget` exists. -/
theorem whitebox_tc0_not_entails_orientation :
    ¬ (∀ d v, whiteBoxMechanisticLaw d v → whiteBoxOrientationTarget v) := fun entails =>
  whitebox_tc0_bounds_never_entail_orientation
    concreteWhiteBoxTC0State entails false concreteWhiteBoxTC0State.opsBound

end PnPFrontierBridge.WhiteBoxTC0FastCAPP
