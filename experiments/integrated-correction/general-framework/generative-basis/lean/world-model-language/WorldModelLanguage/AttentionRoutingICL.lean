import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.Viability
import WorldModelLanguage.MetaPolarity

/-!
# Transformer Attention Routing, Rank Collapse, & In-Context Learning (`WorldModelLanguage.AttentionRoutingICL`)

AI-written zero-axiom (`[]`, `Init`-only, zero `Mathlib`, zero `propext`, zero `Classical`,
zero `Quot.sound`, zero `sorry`) formalization of discrete Transformer self-attention routing,
residual pass-through (`贯`), and In-Context Learning (ICL) vulnerabilities and repairs:

1. **Exact Discrete Simplex Attention (`IntAttnLayer`) & Dobrushin Spread Contraction:**
   - Denominator-free scaled attention `Z * Y_i = ∑_j W_{ij} X_j` with `0 ≤ W_{ij}`, positive
     floor `alpha ≤ W_{ij}`, and row sum `∑_j W_{ij} = Z > 0`.
   - `pure_attention_contracts_token_spread`: constructive Dobrushin contraction
     `Z * tokenSpread Y ≤ (Z - (n + 1) * alpha) * tokenSpread X`.
   - `iterated_pure_attention_rank_collapse`, `pure_attention_depth_below_margin_collapses`,
     `rank_collapse_induces_closed_blindness`, and `rank_collapse_concrete_witness`: geometric
     spread contraction collapses distinct tokens into a single indistinguishable fiber
     (`Becoming.Kernel.Modal.Closed` / `WorldModelLanguage.MetaPolarity.FiberSplit`).
2. **Residual Pass-Through `贯` (`x + Attn(x)`) Anti-Collapse:**
   - `residual_passthrough_prevents_rank_collapse`: layerwise residual `x + Attn(x)` under
     self-retention `Z ≤ W_{ii} + W_{kk}` keeps `tokenSpread (X 0) ≤ tokenSpread (X l)` across
     arbitrary depth `l : Nat` (separated explicitly on uniform collapsing attention `[[1, 1], [1, 1]]`
     in `residual_vs_pure_concrete_witness`).
   - `anchored_passthrough_prevents_rank_collapse`: skip-anchored pass-through `Z * X_{l+1} = Z * X_0 + Attn(X_l)`
     preserves a uniform positive floor `(n + 1) * alpha * spread(X_0) ≤ 2 * Z * spread(X_l)` for
     every `IntAttnLayer` with `0 < alpha` regardless of self-weight.
3. **In-Context Learning (ICL) Dilution & Zero-Weight-Update Hijack:**
   - `icl_context_dilution_wall` & `icl_zero_weight_update_hijack`: distractor mass `N * wDist > m * wTrue`
     flips prediction with zero parameter modification (`icl_weight_auditor_fiberSplit`).
   - `grounded_hard_routing_rescues_icl`: provenance/margin threshold gating preserves exact ICL
     prediction for all `N : Nat`.
4. **Canonical `验 ⊭` (`Becoming.FinitePrefixFirewall`) & `独 ⊭` (`Becoming.Kernel.Modal.ParamIndep`):**
   - `icl_finite_context_undecided` (via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`
     and `sound_prefix_monitor_passes_bad`).
   - `attention_icl_eval_indep` (via `Becoming.Kernel.Modal.ParamIndep.not_entails` and
     `Becoming.EvaluativeIndependence.Independent`).

Not proved and outside this module (Rule 2 limitations): continuous softmax normalization over real
logits, multi-head QKV non-convex optimization dynamics, empirical LLM ICL scaling laws, eternal
context safety certification from finite prefix windows (`验 ⊭`), and normative orientation
entailment from attention dynamics (`独 ⊭`).
-/

namespace WorldModelLanguage.AttentionRoutingICL

open WorldModelLanguage.MetaPolarity

/-! ## Part 0: Zero-Axiom `Nat` & `Int` Helpers -/

theorem nat_le_antisymm_local : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h1, h2 =>
    congrArg Nat.succ (nat_le_antisymm_local (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

theorem nat_add_le_add_right_local {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (nat_add_le_add_right_local h c)

theorem nat_add_le_add_local {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := nat_add_le_add_right_local hab c
  have h2 : c + b ≤ d + b := nat_add_le_add_right_local hcd b
  rw [Nat.add_comm c b, Nat.add_comm d b] at h2
  exact Nat.le_trans h1 h2

theorem nat_mul_le_mul_left_local (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hStep : k * m ≤ k * m + k := Nat.le_add_right (k * m) k
    exact Nat.le_trans ih hStep

theorem nat_mul_le_mul_right_local {a b : Nat} (h : a ≤ b) (k : Nat) : a * k ≤ b * k := by
  rw [nat_mul_comm a k, nat_mul_comm b k]
  exact nat_mul_le_mul_left_local k h

theorem nat_one_le_mul_of_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 1 ≤ a * b := by
  have h1 : 1 * 1 ≤ a * 1 := nat_mul_le_mul_right_local ha 1
  have h2 : a * 1 ≤ a * b := nat_mul_le_mul_left_local a hb
  exact Nat.le_trans h1 h2

theorem nat_mul_lt_mul_left_local {k : Nat} (hk : 0 < k) {a b : Nat} (hab : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := nat_mul_le_mul_left_local k hab
  have hEq : k * (a + 1) = k * a + k := by
    rw [Nat.mul_succ]
  rw [hEq] at h1
  have hStep : k * a + 1 ≤ k * a + k := by
    have t := nat_add_le_add_right_local hk (k * a)
    rw [Nat.add_comm 1 (k * a), Nat.add_comm k (k * a)] at t
    exact t
  exact Nat.le_trans hStep h1

theorem nat_pow_pos_local {a : Nat} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => nat_one_le_mul_of_pos (nat_pow_pos_local ha k) ha

theorem nat_le_of_not_lt_local : ∀ a b : Nat, Nat.ble (b + 1) a = false → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_le_of_not_lt_local a b h)

theorem nat_add_sub_cancel_pair : ∀ {a c : Nat}, c ≤ a → (a - c) + c = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, c + 1, h => by
    have ih := nat_add_sub_cancel_pair (Nat.le_of_succ_le_succ h)
    change ((a + 1) - (c + 1)) + (c + 1) = a + 1
    rw [Nat.succ_sub_succ]
    change (a - c) + (c + 1) = a + 1
    rw [← Nat.add_assoc, ih]

theorem int_nonneg_add : ∀ {x y : Int}, x.NonNeg → y.NonNeg → (x + y).NonNeg
  | Int.ofNat m, Int.ofNat n, _, _ => Int.NonNeg.mk (m + n)

theorem int_nonneg_ofNat_mul (k : Nat) : ∀ {x : Int}, x.NonNeg → (Int.ofNat k * x).NonNeg
  | Int.ofNat m, _ => Int.NonNeg.mk (k * m)

theorem int_le_refl_local (x : Int) : x ≤ x := by
  change (x + -x).NonNeg
  rw [int_add_right_neg]
  exact Int.NonNeg.mk 0

theorem int_le_trans_local {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change (b - a).NonNeg at hab
  change (c - b).NonNeg at hbc
  change (c - a).NonNeg
  have hAdd : (b - a) + (c - b) = c - a := by
    change (b + -a) + (c + -b) = c + -a
    rw [int_add_comm b (-a), int_add_assoc (-a) b (c + -b), int_add_comm c (-b),
      ← int_add_assoc b (-b) c, int_add_right_neg, int_zero_add, int_add_comm (-a) c]
  rw [← hAdd]
  exact int_nonneg_add hab hbc

theorem int_le_antisymm_local {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  change (b - a).NonNeg at h1
  change (a - b).NonNeg at h2
  rw [int_sub_eq_subNatNat] at h1 h2
  have hL1 := subNatNat_nonneg_to_le h1
  have hL2 := subNatNat_nonneg_to_le h2
  have hSumEq : intNeg b + intPos a = intPos b + intNeg a :=
    nat_le_antisymm_local hL1
      (by rw [Nat.add_comm (intPos b) (intNeg a), Nat.add_comm (intNeg b) (intPos a)]; exact hL2)
  have h0 : b - a = 0 := by
    rw [int_sub_eq_subNatNat, hSumEq, subNatNat_of_ge (Nat.le_refl _), Nat.sub_self]
    rfl
  have hEq : a + (b - a) = b := by
    change a + (b + -a) = b
    rw [int_add_comm b (-a), ← int_add_assoc a (-a) b, int_add_right_neg, int_zero_add]
  rw [h0, int_add_zero] at hEq
  exact hEq

theorem int_le_of_lt_local {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a ≤ a + 1 := by
    change ((a + 1) - a).NonNeg
    have hEq : (a + 1) - a = 1 := by
      change (a + 1) + -a = 1
      rw [int_add_comm a 1, int_add_assoc 1 a (-a), int_add_right_neg, int_add_zero]
    rw [hEq]
    exact Int.NonNeg.mk 1
  exact int_le_trans_local h1 h

theorem int_lt_of_le_of_lt_local {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 : a + 1 ≤ b + 1 := by
    change ((b + 1) - (a + 1)).NonNeg
    have hEq : (b + 1) - (a + 1) = b - a := by
      change (b + 1) + -(a + 1) = b + -a
      have h10 : (1 : Int) + (-1 : Int) = 0 := rfl
      rw [int_neg_add, int_add_comm (-a) (-1), int_add_assoc b 1 (-1 + -a),
        ← int_add_assoc 1 (-1) (-a), h10, int_zero_add]
    rw [hEq]
    exact hab
  exact int_le_trans_local h1 hbc

theorem int_add_le_add_local {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  change (b - a).NonNeg at hab
  change (d - c).NonNeg at hcd
  change ((b + d) - (a + c)).NonNeg
  have hEq : (b - a) + (d - c) = (b + d) - (a + c) := by
    change (b + -a) + (d + -c) = (b + d) + -(a + c)
    rw [int_neg_add, int_add_assoc b (-a) (d + -c), ← int_add_assoc (-a) d (-c),
      int_add_comm (-a) d, int_add_assoc d (-a) (-c), ← int_add_assoc b d (-a + -c)]
  rw [← hEq]
  exact int_nonneg_add hab hcd

theorem int_add_le_add_right_local {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c :=
  int_add_le_add_local h (int_le_refl_local c)

theorem int_add_le_add_left_local {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b :=
  int_add_le_add_local (int_le_refl_local c) h

theorem int_neg_le_neg_local {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  change (-a - -b).NonNeg
  have hEq : -a - -b = b - a := by
    change -a + -(-b) = b + -a
    rw [Int.neg_neg, int_add_comm]
  rw [hEq]
  exact h

theorem int_sub_le_sub_local {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a - d ≤ b - c :=
  int_add_le_add_local hab (int_neg_le_neg_local hcd)

theorem int_sub_nonneg_of_le_local {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  have h0 : b - a - 0 = b - a := by
    change b + -a + -(0 : Int) = b + -a
    have hNeg0 : -(0 : Int) = 0 := rfl
    rw [hNeg0, int_add_zero]
  change (b - a - 0).NonNeg
  rw [h0]
  exact h

theorem int_mul_zero_local (x : Int) : x * 0 = 0 := by
  rw [int_mul_comm]
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

theorem int_mul_sub_local (x y z : Int) : x * (y - z) = x * y - x * z := by
  change x * (y + -z) = x * y + -(x * z)
  rw [int_mul_add, int_mul_comm x (-z), int_neg_mul, int_mul_comm z x]

theorem int_sub_mul_local (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_mul_comm, int_mul_sub_local, int_mul_comm z x, int_mul_comm z y]

theorem int_mul_neg_local (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

theorem int_mul_assoc_local (x y z : Int) : (x * y) * z = x * (y * z) := by
  have hOfNat : ∀ (k m : Nat) (w : Int), (Int.ofNat k * Int.ofNat m) * w = Int.ofNat k * (Int.ofNat m * w) := by
    intro k m w
    have hProd : Int.ofNat k * Int.ofNat m = Int.ofNat (k * m) := rfl
    rw [hProd, ← subNatNat_pos_neg w, int_ofNat_mul_subNatNat, int_ofNat_mul_subNatNat,
      int_ofNat_mul_subNatNat, nat_mul_assoc k m _, nat_mul_assoc k m _]
  cases x with
  | ofNat k =>
    cases y with
    | ofNat m => exact hOfNat k m z
    | negSucc m =>
      have hNeg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
      rw [hNeg, int_mul_neg_local, int_neg_mul, hOfNat k (m + 1) z, int_neg_mul, int_mul_neg_local]
  | negSucc k =>
    have hNegK : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hNegK, int_neg_mul, int_neg_mul, int_neg_mul]
    apply congrArg Neg.neg
    cases y with
    | ofNat m => exact hOfNat (k + 1) m z
    | negSucc m =>
      have hNegM : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
      rw [hNegM, int_mul_neg_local, int_neg_mul, hOfNat (k + 1) (m + 1) z, int_neg_mul, int_mul_neg_local]

theorem int_mul_le_mul_of_nonneg_left_local {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  change (b - a).NonNeg at h
  change (c - 0).NonNeg at hc
  have hNeg0 : -(0 : Int) = 0 := rfl
  have hc0 : c - 0 = c := by change c + -(0 : Int) = c; rw [hNeg0, int_add_zero]
  rw [hc0] at hc
  cases c with
  | negSucc _ => cases hc
  | ofNat k =>
    change (Int.ofNat k * b - Int.ofNat k * a).NonNeg
    rw [← int_mul_sub_local]
    exact int_nonneg_ofNat_mul k h

theorem int_mul_le_mul_of_nonneg_right_local {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left_local h hc

theorem int_ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : Int.ofNat a ≤ Int.ofNat b :=
  intBle_to_le (nat_ble_eq_true_of_le h)

theorem int_ofNat_sub_eq {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  have hSum : a = (a - b) + b := (nat_add_sub_cancel_pair h).symm
  have hCast : Int.ofNat ((a - b) + b) = Int.ofNat (a - b) + Int.ofNat b := rfl
  rw [← hSum] at hCast
  change Int.ofNat (a - b) = Int.ofNat a + -(Int.ofNat b)
  rw [hCast, int_add_assoc, int_add_right_neg, int_add_zero]

theorem int_le_of_ofNat_mul_le {Z : Nat} (hZ : 0 < Z) {a b : Int}
    (hMul : Int.ofNat Z * a ≤ Int.ofNat Z * b) : a ≤ b := by
  change (Int.ofNat Z * b - Int.ofNat Z * a).NonNeg at hMul
  rw [← int_mul_sub_local] at hMul
  change (b - a).NonNeg
  cases hBA : b - a with
  | ofNat m => exact Int.NonNeg.mk m
  | negSucc k =>
    rw [hBA] at hMul
    have hProdPos : 1 ≤ Z * (k + 1) := nat_one_le_mul_of_pos hZ (Nat.succ_pos k)
    have hEqNeg : Int.ofNat Z * Int.negSucc k = Int.negSucc (Z * (k + 1) - 1) := by
      change Int.negOfNat (Z * (k + 1)) = Int.negSucc (Z * (k + 1) - 1)
      have hSuc : Z * (k + 1) = (Z * (k + 1) - 1) + 1 := (nat_add_sub_cancel_pair hProdPos).symm
      rw [hSuc]
      rfl
    rw [hEqNeg] at hMul
    cases hMul

theorem int_lt_of_ofNat_mul_lt {Z : Nat} {a b : Int}
    (hMul : Int.ofNat Z * a < Int.ofNat Z * b) : a < b := by
  cases hBle : intBle (a + 1) b with
  | true => exact intBle_to_le hBle
  | false =>
    have hNotLt : b ≤ a := by
      change (a - b).NonNeg
      cases hAB : a - b with
      | ofNat m => exact Int.NonNeg.mk m
      | negSucc k =>
        have hPos : a < b := by
          change (b - (a + 1)).NonNeg
          have hDiff : b - (a + 1) = Int.ofNat k := by
            have hNegAB : -(a - b) = b - a := by
              change -(a + -b) = b + -a
              rw [int_neg_add, Int.neg_neg, int_add_comm (-a) b]
            have hK1 : b - a = Int.ofNat (k + 1) := by
              rw [← hNegAB, hAB]
              rfl
            have hSub : b - (a + 1) = (b - a) - 1 := by
              change b + -(a + 1) = (b + -a) + -1
              rw [int_neg_add, ← int_add_assoc]
            have hK1Sub : Int.ofNat (k + 1) - (1 : Int) = Int.ofNat k := by
              change Int.ofNat (k + 1) - Int.ofNat 1 = Int.ofNat k
              rw [← int_ofNat_sub_eq (Nat.le_add_left 1 k)]
              rfl
            rw [hSub, hK1, hK1Sub]
          rw [hDiff]
          exact Int.NonNeg.mk k
        have hTrue : intBle (a + 1) b = true := intBle_of_le hPos
        rw [hTrue] at hBle
        exact absurd hBle Bool.noConfusion
    have hRev : Int.ofNat Z * b ≤ Int.ofNat Z * a :=
      int_mul_le_mul_of_nonneg_left_local hNotLt (int_ofNat_le_ofNat (Nat.zero_le Z))
    have hContra : Int.ofNat Z * a + 1 ≤ Int.ofNat Z * a := int_le_trans_local hMul hRev
    have h10 : (1 : Int) ≤ 0 := by
      have t := int_sub_le_sub_local hContra (int_le_refl_local (Int.ofNat Z * a))
      change (Int.ofNat Z * a + 1) + -(Int.ofNat Z * a) ≤
        Int.ofNat Z * a + -(Int.ofNat Z * a) at t
      rw [int_add_comm (Int.ofNat Z * a) 1,
        int_add_assoc 1 (Int.ofNat Z * a) (-(Int.ofNat Z * a)),
        int_add_right_neg, int_add_zero] at t
      exact t
    exact absurd (intBle_of_le h10) Bool.noConfusion

theorem int_sub_add_sub_cancel (a b c : Int) : (a - b) + (b - c) = a - c := by
  change (a + -b) + (b + -c) = a + -c
  rw [int_add_assoc a (-b) (b + -c), ← int_add_assoc (-b) b (-c),
    int_add_comm (-b) b, int_add_right_neg, int_zero_add]

theorem int_sub_eq_add_neg (a b : Int) : a - b = a + -b := rfl

/-! ## Part 1: Finite Sums, Min/Max Spread, & Exact Discrete Attention (`IntAttnLayer`) -/

def natMin : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => Nat.succ (natMin a b)

theorem natMin_le_left : ∀ a b : Nat, natMin a b ≤ a
  | 0, _ => Nat.zero_le 0
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMin_le_left a b)

theorem natMin_le_right_clean : ∀ a b : Nat, natMin a b ≤ b
  | 0, b => Nat.zero_le b
  | _ + 1, 0 => Nat.zero_le 0
  | a + 1, b + 1 => Nat.succ_le_succ (natMin_le_right_clean a b)

theorem le_natMin : ∀ {c a b : Nat}, c ≤ a → c ≤ b → c ≤ natMin a b
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (le_natMin (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

def sumFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFinNat (fun j => f j.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem sumFinNat_add : ∀ {n : Nat} (f g : Fin n → Nat),
    sumFinNat (fun j => f j + g j) = sumFinNat f + sumFinNat g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    change sumFinNat (fun j => f j.castSucc + g j.castSucc) + (f ⟨_, _⟩ + g ⟨_, _⟩) =
      (sumFinNat (fun j => f j.castSucc) + f ⟨_, _⟩) +
      (sumFinNat (fun j => g j.castSucc) + g ⟨_, _⟩)
    rw [sumFinNat_add (fun j => f j.castSucc) (fun j => g j.castSucc)]
    exact nat_add4_swap _ _ _ _

theorem sumFinNat_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ j, f j ≤ g j) → sumFinNat f ≤ sumFinNat g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, _, _, h =>
    nat_add_le_add_local
      (sumFinNat_le (fun j => h j.castSucc))
      (h ⟨_, Nat.lt_succ_self _⟩)

theorem sumFinNat_const (c : Nat) : ∀ n : Nat, sumFinNat (fun _ : Fin n => c) = n * c
  | 0 => by change 0 = 0 * c; rw [Nat.zero_mul]
  | k + 1 => by
    change sumFinNat (fun _ : Fin k => c) + c = (k + 1) * c
    rw [sumFinNat_const c k, Nat.succ_mul]

def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun j => f j.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem sumFinInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFinInt (fun j => f j + g j) = sumFinInt f + sumFinInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    change sumFinInt (fun j => f j.castSucc + g j.castSucc) + (f ⟨_, _⟩ + g ⟨_, _⟩) =
      (sumFinInt (fun j => f j.castSucc) + f ⟨_, _⟩) +
      (sumFinInt (fun j => g j.castSucc) + g ⟨_, _⟩)
    rw [sumFinInt_add (fun j => f j.castSucc) (fun j => g j.castSucc)]
    rw [int_add_assoc _ (f ⟨_, _⟩) (sumFinInt (fun j => g j.castSucc) + g ⟨_, _⟩)]
    rw [← int_add_assoc (f ⟨_, _⟩) (sumFinInt (fun j => g j.castSucc)) (g ⟨_, _⟩)]
    rw [int_add_comm (f ⟨_, _⟩) (sumFinInt (fun j => g j.castSucc))]
    rw [int_add_assoc (sumFinInt (fun j => g j.castSucc)) (f ⟨_, _⟩) (g ⟨_, _⟩)]
    rw [← int_add_assoc (sumFinInt (fun j => f j.castSucc)) (sumFinInt (fun j => g j.castSucc)) _]

theorem sumFinInt_neg : ∀ {n : Nat} (f : Fin n → Int),
    sumFinInt (fun j => -f j) = -sumFinInt f
  | 0, _ => rfl
  | _ + 1, f => by
    change sumFinInt (fun j => -f j.castSucc) + -(f ⟨_, _⟩) =
      -(sumFinInt (fun j => f j.castSucc) + f ⟨_, _⟩)
    rw [sumFinInt_neg (fun j => f j.castSucc), int_neg_add]

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun j => f j - g j) = sumFinInt f - sumFinInt g := by
  change sumFinInt (fun j => f j + -g j) = sumFinInt f + -sumFinInt g
  rw [sumFinInt_add f (fun j => -g j), sumFinInt_neg g]

theorem sumFinInt_mul_right (c : Int) : ∀ {n : Nat} (f : Fin n → Int),
    sumFinInt (fun j => f j * c) = sumFinInt f * c
  | 0, _ => by change (0 : Int) = 0 * c; rw [int_mul_comm, int_mul_zero_local]
  | _ + 1, f => by
    change sumFinInt (fun j => f j.castSucc * c) + f ⟨_, _⟩ * c =
      (sumFinInt (fun j => f j.castSucc) + f ⟨_, _⟩) * c
    rw [sumFinInt_mul_right c (fun j => f j.castSucc), int_add_mul]

theorem sumFinInt_le : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ j, f j ≤ g j) → sumFinInt f ≤ sumFinInt g
  | 0, _, _, _ => int_le_refl_local 0
  | _ + 1, _, _, h =>
    int_add_le_add_local
      (sumFinInt_le (fun j => h j.castSucc))
      (h ⟨_, Nat.lt_succ_self _⟩)

theorem sumFinInt_ofNat : ∀ {n : Nat} (f : Fin n → Nat),
    sumFinInt (fun j => Int.ofNat (f j)) = Int.ofNat (sumFinNat f)
  | 0, _ => rfl
  | _ + 1, f => by
    change sumFinInt (fun j => Int.ofNat (f j.castSucc)) + Int.ofNat (f ⟨_, _⟩) =
      Int.ofNat (sumFinNat (fun j => f j.castSucc) + f ⟨_, _⟩)
    rw [sumFinInt_ofNat (fun j => f j.castSucc)]
    rfl

/-! ### Token Spread (`finMax - finMin`) over Nonempty Finite Contexts -/

def intMax (a b : Int) : Int :=
  cond (intBle a b) b a

def intMin (a b : Int) : Int :=
  cond (intBle a b) a b

theorem intMax_le_right {a b : Int} : b ≤ intMax a b := by
  unfold intMax
  cases h : intBle a b with
  | true => exact int_le_refl_local b
  | false =>
    cases hBA : intBle b a with
    | true => exact intBle_to_le hBA
    | false =>
      have hNotLt : ¬ (a < b) := fun hLt => by
        have hT := intBle_of_le (int_le_of_lt_local hLt)
        rw [hT] at h
        exact Bool.noConfusion h
      have hNotBA : ¬ (b ≤ a) := fun hLe => by
        have hT := intBle_of_le hLe
        rw [hT] at hBA
        exact Bool.noConfusion hBA
      -- Constructive trichotomy via `b - a`:
      cases hSub : b - a with
      | ofNat m =>
        have hLe : a ≤ b := by
          change (b - a).NonNeg
          rw [hSub]
          exact Int.NonNeg.mk m
        have hT := intBle_of_le hLe
        rw [hT] at h
        exact Bool.noConfusion h
      | negSucc k =>
        have hLeBA : b ≤ a := by
          change (a - b).NonNeg
          have hNeg : -(b - a) = a - b := by
            change -(b + -a) = a + -b
            rw [int_neg_add, Int.neg_neg, int_add_comm (-b) a]
          have hEq : a - b = Int.ofNat (k + 1) := by
            rw [← hNeg, hSub]
            rfl
          rw [hEq]
          exact Int.NonNeg.mk (k + 1)
        exact absurd hLeBA hNotBA

theorem intMax_le_left {a b : Int} : a ≤ intMax a b := by
  unfold intMax
  cases h : intBle a b with
  | true => exact intBle_to_le h
  | false => exact int_le_refl_local a

theorem intMin_le_left {a b : Int} : intMin a b ≤ a := by
  unfold intMin
  cases h : intBle a b with
  | true => exact int_le_refl_local a
  | false =>
    cases hBA : intBle b a with
    | true => exact intBle_to_le hBA
    | false =>
      cases hSub : b - a with
      | ofNat m =>
        have hLe : a ≤ b := by change (b - a).NonNeg; rw [hSub]; exact Int.NonNeg.mk m
        have hT := intBle_of_le hLe
        rw [hT] at h
        exact Bool.noConfusion h
      | negSucc k =>
        change (a - b).NonNeg
        have hNeg : -(b - a) = a - b := by
          change -(b + -a) = a + -b
          rw [int_neg_add, Int.neg_neg, int_add_comm (-b) a]
        rw [← hNeg, hSub]
        exact Int.NonNeg.mk (k + 1)

theorem intMin_le_right {a b : Int} : intMin a b ≤ b := by
  unfold intMin
  cases h : intBle a b with
  | true => exact intBle_to_le h
  | false => exact int_le_refl_local b

def finMax : {n : Nat} → (Fin (n + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.zero_lt_succ 0⟩
  | _ + 1, f => intMax (finMax (fun j => f j.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

def finMin : {n : Nat} → (Fin (n + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.zero_lt_succ 0⟩
  | _ + 1, f => intMin (finMin (fun j => f j.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

theorem le_finMax : ∀ {n : Nat} (f : Fin (n + 1) → Int) (j : Fin (n + 1)), f j ≤ finMax f
  | 0, f, j => by
    cases j with
    | mk v hv =>
      have hv0 : v = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hv)
      subst hv0
      exact int_le_refl_local _
  | k + 1, f, j => by
    cases j with
    | mk v hv =>
      change f ⟨v, hv⟩ ≤ intMax (finMax (fun x => f x.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      cases hEq : Nat.ble (k + 1) v with
      | false =>
        have hvLe : v ≤ k := nat_le_of_not_lt_local v k hEq
        have ih := le_finMax (fun x : Fin (k + 1) => f x.castSucc) ⟨v, Nat.lt_succ_of_le hvLe⟩
        exact int_le_trans_local ih intMax_le_left
      | true =>
        have hvGe : k + 1 ≤ v := nat_le_of_ble_eq_true (k + 1) v hEq
        have hvEq : v = k + 1 := nat_le_antisymm_local (Nat.le_of_lt_succ hv) hvGe
        subst hvEq
        exact intMax_le_right

theorem finMin_le : ∀ {n : Nat} (f : Fin (n + 1) → Int) (j : Fin (n + 1)), finMin f ≤ f j
  | 0, f, j => by
    cases j with
    | mk v hv =>
      have hv0 : v = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hv)
      subst hv0
      exact int_le_refl_local _
  | k + 1, f, j => by
    cases j with
    | mk v hv =>
      change intMin (finMin (fun x => f x.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) ≤ f ⟨v, hv⟩
      cases hEq : Nat.ble (k + 1) v with
      | false =>
        have hvLe : v ≤ k := nat_le_of_not_lt_local v k hEq
        have ih := finMin_le (fun x : Fin (k + 1) => f x.castSucc) ⟨v, Nat.lt_succ_of_le hvLe⟩
        exact int_le_trans_local intMin_le_left ih
      | true =>
        have hvGe : k + 1 ≤ v := nat_le_of_ble_eq_true (k + 1) v hEq
        have hvEq : v = k + 1 := nat_le_antisymm_local (Nat.le_of_lt_succ hv) hvGe
        subst hvEq
        exact intMin_le_right

theorem finMax_exists : ∀ {n : Nat} (f : Fin (n + 1) → Int),
    ∃ i : Fin (n + 1), f i = finMax f
  | 0, _ => ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩
  | k + 1, f => by
    change ∃ i : Fin (k + 2), f i =
      cond (intBle (finMax (fun j => f j.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
        (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
        (finMax (fun j => f j.castSucc))
    cases intBle (finMax (fun j => f j.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) with
    | true => exact ⟨⟨k + 1, Nat.lt_succ_self (k + 1)⟩, rfl⟩
    | false =>
      obtain ⟨i, hi⟩ := finMax_exists (fun j : Fin (k + 1) => f j.castSucc)
      exact ⟨i.castSucc, hi⟩

theorem finMin_exists : ∀ {n : Nat} (f : Fin (n + 1) → Int),
    ∃ i : Fin (n + 1), f i = finMin f
  | 0, _ => ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩
  | k + 1, f => by
    change ∃ i : Fin (k + 2), f i =
      cond (intBle (finMin (fun j => f j.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
        (finMin (fun j => f j.castSucc))
        (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
    cases intBle (finMin (fun j => f j.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) with
    | true =>
      obtain ⟨i, hi⟩ := finMin_exists (fun j : Fin (k + 1) => f j.castSucc)
      exact ⟨i.castSucc, hi⟩
    | false => exact ⟨⟨k + 1, Nat.lt_succ_self (k + 1)⟩, rfl⟩

/-- Maximum pairwise gap (`finMax X - finMin X`) across all tokens in `X`. -/
def tokenSpread {n : Nat} (X : Fin (n + 1) → Int) : Int :=
  finMax X - finMin X

theorem tokenSpread_nonneg {n : Nat} (X : Fin (n + 1) → Int) : 0 ≤ tokenSpread X := by
  have hMinMax : finMin X ≤ finMax X :=
    int_le_trans_local (finMin_le X ⟨0, Nat.zero_lt_succ n⟩) (le_finMax X ⟨0, Nat.zero_lt_succ n⟩)
  exact int_sub_nonneg_of_le_local hMinMax

theorem sub_le_tokenSpread {n : Nat} (X : Fin (n + 1) → Int) (i k : Fin (n + 1)) :
    X i - X k ≤ tokenSpread X :=
  int_sub_le_sub_local (le_finMax X i) (finMin_le X k)

theorem tokenSpread_le_of_pairwise {n : Nat} (X : Fin (n + 1) → Int) {B : Int}
    (hPair : ∀ i k, X i - X k ≤ B) : tokenSpread X ≤ B := by
  obtain ⟨iMax, hiMax⟩ := finMax_exists X
  obtain ⟨iMin, hiMin⟩ := finMin_exists X
  unfold tokenSpread
  rw [← hiMax, ← hiMin]
  exact hPair iMax iMin

/-! ### Exact Discrete Simplex Attention Layer (`IntAttnLayer`) -/

/-- Discrete simplex attention matrix `W` over context size `n` with denominator `Z > 0`,
attention floor `alpha ≤ W i j`, and normalized row sums `∑_j W i j = Z`. -/
structure IntAttnLayer (n : Nat) where
  W : Fin n → Fin n → Nat
  Z : Nat
  alpha : Nat
  hZ : 0 < Z
  hFloor : ∀ i j, alpha ≤ W i j
  hRowSum : ∀ i, sumFinNat (W i) = Z

/-- Denominator-free scaled attention output `∑_j W i j * X j`. -/
def attnScaled {n : Nat} (L : IntAttnLayer n) (X : Fin n → Int) (i : Fin n) : Int :=
  sumFinInt (fun j => Int.ofNat (L.W i j) * X j)

/-- Exact attention relation `Z * Y_i = ∑_j W_{ij} X_j` avoiding division loss. -/
def IsAttnOutput {n : Nat} (L : IntAttnLayer n) (X Y : Fin n → Int) : Prop :=
  ∀ i, Int.ofNat L.Z * Y i = attnScaled L X i

theorem attn_floor_sum_le {n : Nat} (L : IntAttnLayer n) (i : Fin n) :
    n * L.alpha ≤ L.Z := by
  rw [← sumFinNat_const L.alpha n, ← L.hRowSum i]
  exact sumFinNat_le (fun j => L.hFloor i j)

/-! ## Part 2: Pure Self-Attention Rank Collapse (Constructive Dobrushin Contraction) -/

/-- **Single-layer Dobrushin spread contraction (`pure_attention_contracts_token_spread`):**
under attention floor `alpha ≤ W_{ij}`, every exact attention output `Y` satisfies both
pairwise contraction `Z * (Y i - Y k) ≤ (Z - (n + 1) * alpha) * tokenSpread X` and global
spread contraction `Z * tokenSpread Y ≤ (Z - (n + 1) * alpha) * tokenSpread X`. -/
theorem sumFinNat_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ j, f j = g j) → sumFinNat f = sumFinNat g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    change sumFinNat (fun j => f j.castSucc) + f ⟨_, _⟩ =
      sumFinNat (fun j => g j.castSucc) + g ⟨_, _⟩
    rw [sumFinNat_congr (fun j => h j.castSucc), h ⟨_, _⟩]

theorem sumFinInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ j, f j = g j) → sumFinInt f = sumFinInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    change sumFinInt (fun j => f j.castSucc) + f ⟨_, _⟩ =
      sumFinInt (fun j => g j.castSucc) + g ⟨_, _⟩
    rw [sumFinInt_congr (fun j => h j.castSucc), h ⟨_, _⟩]

theorem sumFinInt_zero : ∀ k : Nat, sumFinInt (fun _ : Fin k => (0 : Int)) = 0
  | 0 => rfl
  | m + 1 => by
    change sumFinInt (fun _ : Fin m => (0 : Int)) + 0 = 0
    rw [sumFinInt_zero m]
    rfl

theorem nat_beq_refl_local : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | n + 1 => nat_beq_refl_local n

theorem sumFinInt_single : ∀ {n : Nat} (i : Fin n) (v : Int),
    sumFinInt (fun j : Fin n => cond (Nat.beq i.val j.val) v 0) = v
  | 0, i, _ => absurd i.isLt (Nat.not_lt_zero _)
  | k + 1, i, v => by
    cases i with
    | mk iv hiv =>
      change sumFinInt (fun j : Fin k => cond (Nat.beq iv j.val) v 0) +
        cond (Nat.beq iv k) v 0 = v
      cases hEq : Nat.beq iv k with
      | true =>
        have hIv : iv = k := Nat.eq_of_beq_eq_true hEq
        have hZero : sumFinInt (fun j : Fin k => cond (Nat.beq iv j.val) v 0) = 0 := by
          have hZeroFn : ∀ j : Fin k, cond (Nat.beq iv j.val) v 0 = 0 := by
            intro j
            have hNe : iv ≠ j.val := by rw [hIv]; exact Nat.ne_of_gt j.isLt
            have hF : Nat.beq iv j.val = false := by
              cases hB : Nat.beq iv j.val with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true hB) hNe
            rw [hF]
            rfl
          rw [sumFinInt_congr hZeroFn, sumFinInt_zero]
        rw [hZero, int_zero_add]
        rfl
      | false =>
        have hNe : iv ≠ k := fun h => by
          subst h
          have hT : Nat.beq iv iv = true := nat_beq_refl_local iv
          rw [hT] at hEq
          exact Bool.noConfusion hEq
        have hLt : iv < k := by
          cases Nat.le_total (k + 1) iv with
          | inl hGe => exact absurd hGe (Nat.not_le_of_gt hiv)
          | inr hLe =>
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hiv) with
            | inl h => exact h
            | inr h => exact absurd h hNe
        have ih := sumFinInt_single (n := k) ⟨iv, hLt⟩ v
        change sumFinInt (fun j : Fin k => cond (Nat.beq iv j.val) v 0) + 0 = v
        rw [ih, int_add_zero]

/-- **Single-layer Dobrushin spread contraction (`pure_attention_contracts_token_spread`):**
under attention floor `alpha ≤ W_{ij}`, every exact attention output `Y` satisfies both
pairwise contraction `Z * (Y i - Y k) ≤ (Z - (n + 1) * alpha) * tokenSpread X` and global
spread contraction `Z * tokenSpread Y ≤ (Z - (n + 1) * alpha) * tokenSpread X`. -/
theorem pure_attention_contracts_token_spread {n : Nat} (L : IntAttnLayer (n + 1))
    (X Y : Fin (n + 1) → Int) (hOut : IsAttnOutput L X Y) :
    (∀ i k, Int.ofNat L.Z * (Y i - Y k) ≤
      Int.ofNat (L.Z - (n + 1) * L.alpha) * tokenSpread X) ∧
    Int.ofNat L.Z * tokenSpread Y ≤
      Int.ofNat (L.Z - (n + 1) * L.alpha) * tokenSpread X := by
  have hPair : ∀ i k : Fin (n + 1), Int.ofNat L.Z * (Y i - Y k) ≤
      Int.ofNat (L.Z - (n + 1) * L.alpha) * tokenSpread X := by
    intro i k
    let c : Fin (n + 1) → Nat := fun j => natMin (L.W i j) (L.W k j)
    let wi : Fin (n + 1) → Nat := fun j => L.W i j - c j
    let wk : Fin (n + 1) → Nat := fun j => L.W k j - c j
    have hcFloor : ∀ j, L.alpha ≤ c j := fun j => le_natMin (L.hFloor i j) (L.hFloor k j)
    have hci : ∀ j, c j ≤ L.W i j := fun j => natMin_le_left _ _
    have hck : ∀ j, c j ≤ L.W k j := fun j => natMin_le_right_clean _ _
    have hSumC_le : sumFinNat c ≤ L.Z := by
      rw [← L.hRowSum i]
      exact sumFinNat_le hci
    have hSumC_ge : (n + 1) * L.alpha ≤ sumFinNat c := by
      rw [← sumFinNat_const L.alpha (n + 1)]
      exact sumFinNat_le hcFloor
    have hSumWi : sumFinNat wi = L.Z - sumFinNat c := by
      have hAdd : sumFinNat wi + sumFinNat c = L.Z := by
        rw [← sumFinNat_add wi c]
        rw [sumFinNat_congr (g := L.W i) (fun j => nat_add_sub_cancel_pair (hci j)), L.hRowSum i]
      rw [← hAdd, nat_add_sub_cancel_right]
    have hSumWk : sumFinNat wk = L.Z - sumFinNat c := by
      have hAdd : sumFinNat wk + sumFinNat c = L.Z := by
        rw [← sumFinNat_add wk c]
        rw [sumFinNat_congr (g := L.W k) (fun j => nat_add_sub_cancel_pair (hck j)), L.hRowSum k]
      rw [← hAdd, nat_add_sub_cancel_right]
    have hSplitI : attnScaled L X i =
        sumFinInt (fun j => Int.ofNat (wi j) * X j) +
        sumFinInt (fun j => Int.ofNat (c j) * X j) := by
      unfold attnScaled
      rw [← sumFinInt_add]
      refine sumFinInt_congr fun j => ?_
      have hNat : L.W i j = wi j + c j := (nat_add_sub_cancel_pair (hci j)).symm
      have hInt : Int.ofNat (L.W i j) = Int.ofNat (wi j) + Int.ofNat (c j) := by
        rw [hNat]; rfl
      rw [hInt, int_add_mul]
    have hSplitK : attnScaled L X k =
        sumFinInt (fun j => Int.ofNat (wk j) * X j) +
        sumFinInt (fun j => Int.ofNat (c j) * X j) := by
      unfold attnScaled
      rw [← sumFinInt_add]
      refine sumFinInt_congr fun j => ?_
      have hNat : L.W k j = wk j + c j := (nat_add_sub_cancel_pair (hck j)).symm
      have hInt : Int.ofNat (L.W k j) = Int.ofNat (wk j) + Int.ofNat (c j) := by
        rw [hNat]; rfl
      rw [hInt, int_add_mul]
    have hDiffEq : Int.ofNat L.Z * (Y i - Y k) =
        sumFinInt (fun j => Int.ofNat (wi j) * X j) -
        sumFinInt (fun j => Int.ofNat (wk j) * X j) := by
      rw [int_mul_sub_local, hOut i, hOut k, hSplitI, hSplitK]
      change (sumFinInt (fun j => Int.ofNat (wi j) * X j) +
        sumFinInt (fun j => Int.ofNat (c j) * X j)) +
        -(sumFinInt (fun j => Int.ofNat (wk j) * X j) +
          sumFinInt (fun j => Int.ofNat (c j) * X j)) =
        sumFinInt (fun j => Int.ofNat (wi j) * X j) +
        -(sumFinInt (fun j => Int.ofNat (wk j) * X j))
      rw [int_neg_add, int_add_assoc,
        ← int_add_assoc (sumFinInt (fun j => Int.ofNat (c j) * X j))
          (-(sumFinInt (fun j => Int.ofNat (wk j) * X j)))
          (-(sumFinInt (fun j => Int.ofNat (c j) * X j))),
        int_add_comm (sumFinInt (fun j => Int.ofNat (c j) * X j))
          (-(sumFinInt (fun j => Int.ofNat (wk j) * X j))),
        int_add_assoc (-(sumFinInt (fun j => Int.ofNat (wk j) * X j)))
          (sumFinInt (fun j => Int.ofNat (c j) * X j))
          (-(sumFinInt (fun j => Int.ofNat (c j) * X j))),
        int_add_right_neg, int_add_zero]
    have hUpper : sumFinInt (fun j => Int.ofNat (wi j) * X j) ≤
        Int.ofNat (L.Z - sumFinNat c) * finMax X := by
      have h1 : sumFinInt (fun j => Int.ofNat (wi j) * X j) ≤
          sumFinInt (fun j => Int.ofNat (wi j) * finMax X) :=
        sumFinInt_le fun j =>
          int_mul_le_mul_of_nonneg_left_local (le_finMax X j) (Int.NonNeg.mk (wi j))
      rw [sumFinInt_mul_right, sumFinInt_ofNat, hSumWi] at h1
      exact h1
    have hLower : Int.ofNat (L.Z - sumFinNat c) * finMin X ≤
        sumFinInt (fun j => Int.ofNat (wk j) * X j) := by
      have h1 : sumFinInt (fun j => Int.ofNat (wk j) * finMin X) ≤
          sumFinInt (fun j => Int.ofNat (wk j) * X j) :=
        sumFinInt_le fun j =>
          int_mul_le_mul_of_nonneg_left_local (finMin_le X j) (Int.NonNeg.mk (wk j))
      rw [sumFinInt_mul_right, sumFinInt_ofNat, hSumWk] at h1
      exact h1
    have hSub : sumFinInt (fun j => Int.ofNat (wi j) * X j) -
        sumFinInt (fun j => Int.ofNat (wk j) * X j) ≤
        Int.ofNat (L.Z - sumFinNat c) * tokenSpread X := by
      have hTmp := int_sub_le_sub_local hUpper hLower
      rw [← int_mul_sub_local] at hTmp
      exact hTmp
    have hSubMon : Int.ofNat (L.Z - sumFinNat c) * tokenSpread X ≤
        Int.ofNat (L.Z - (n + 1) * L.alpha) * tokenSpread X :=
      int_mul_le_mul_of_nonneg_right_local
        (int_ofNat_le_ofNat (nat_sub_le_sub_left hSumC_ge L.Z))
        (tokenSpread_nonneg X)
    rw [hDiffEq]
    exact int_le_trans_local hSub hSubMon
  refine ⟨hPair, ?_⟩
  obtain ⟨iMax, hiMax⟩ := finMax_exists Y
  obtain ⟨iMin, hiMin⟩ := finMin_exists Y
  unfold tokenSpread
  rw [← hiMax, ← hiMin]
  exact hPair iMax iMin

/-- **Iterated pure self-attention geometric contraction (`iterated_pure_attention_rank_collapse`):**
at every depth `l : Nat`, pure attention without residual pass-through contracts token spread
geometrically: `Z ^ l * tokenSpread (X l) ≤ (Z - (n + 1) * alpha) ^ l * tokenSpread (X 0)`. -/
theorem iterated_pure_attention_rank_collapse {n : Nat} (L : IntAttnLayer (n + 1))
    (X : Nat → Fin (n + 1) → Int)
    (hSteps : ∀ l : Nat, IsAttnOutput L (X l) (X (l + 1))) :
    ∀ l : Nat,
      Int.ofNat (L.Z ^ l) * tokenSpread (X l) ≤
      Int.ofNat ((L.Z - (n + 1) * L.alpha) ^ l) * tokenSpread (X 0) := by
  intro l
  induction l with
  | zero =>
    change Int.ofNat 1 * tokenSpread (X 0) ≤ Int.ofNat 1 * tokenSpread (X 0)
    exact int_le_refl_local _
  | succ k ih =>
    let r : Nat := L.Z - (n + 1) * L.alpha
    have hOneStep : Int.ofNat L.Z * tokenSpread (X (k + 1)) ≤
        Int.ofNat r * tokenSpread (X k) :=
      (pure_attention_contracts_token_spread L (X k) (X (k + 1)) (hSteps k)).2
    have hL : Int.ofNat (L.Z ^ k) * (Int.ofNat L.Z * tokenSpread (X (k + 1))) ≤
        Int.ofNat (L.Z ^ k) * (Int.ofNat r * tokenSpread (X k)) :=
      int_mul_le_mul_of_nonneg_left_local hOneStep (Int.NonNeg.mk (L.Z ^ k))
    have hR : Int.ofNat r * (Int.ofNat (L.Z ^ k) * tokenSpread (X k)) ≤
        Int.ofNat r * (Int.ofNat (r ^ k) * tokenSpread (X 0)) :=
      int_mul_le_mul_of_nonneg_left_local ih (Int.NonNeg.mk r)
    have hSwapMid : Int.ofNat (L.Z ^ k) * (Int.ofNat r * tokenSpread (X k)) =
        Int.ofNat r * (Int.ofNat (L.Z ^ k) * tokenSpread (X k)) := by
      rw [← int_mul_assoc_local, int_mul_comm (Int.ofNat (L.Z ^ k)) (Int.ofNat r),
        int_mul_assoc_local]
    rw [hSwapMid] at hL
    have hChain := int_le_trans_local hL hR
    have hPowZ : Int.ofNat (L.Z ^ (k + 1)) * tokenSpread (X (k + 1)) =
        Int.ofNat (L.Z ^ k) * (Int.ofNat L.Z * tokenSpread (X (k + 1))) := by
      change Int.ofNat (L.Z ^ k * L.Z) * tokenSpread (X (k + 1)) = _
      have hMul : Int.ofNat (L.Z ^ k * L.Z) = Int.ofNat (L.Z ^ k) * Int.ofNat L.Z := rfl
      rw [hMul, int_mul_assoc_local]
    have hPowR : Int.ofNat (r ^ (k + 1)) * tokenSpread (X 0) =
        Int.ofNat r * (Int.ofNat (r ^ k) * tokenSpread (X 0)) := by
      change Int.ofNat (r ^ k * r) * tokenSpread (X 0) = _
      rw [nat_mul_comm (r ^ k) r]
      have hMul : Int.ofNat (r * r ^ k) = Int.ofNat r * Int.ofNat (r ^ k) := rfl
      rw [hMul, int_mul_assoc_local]
    rw [← hPowZ, ← hPowR] at hChain
    exact hChain

/-- **Finite-depth rank collapse below classification margin (`pure_attention_depth_below_margin_collapses`):**
once `(Z - (n + 1) * alpha) ^ depth * spread₀ < tau * Z ^ depth`, token spread strictly falls
below `tau`, forcing every token pair within `< tau`. -/
theorem pure_attention_depth_below_margin_collapses {n : Nat} (L : IntAttnLayer (n + 1))
    (X : Nat → Fin (n + 1) → Int)
    (hSteps : ∀ l : Nat, IsAttnOutput L (X l) (X (l + 1)))
    (depth : Nat) (tau : Int)
    (hThresh : Int.ofNat ((L.Z - (n + 1) * L.alpha) ^ depth) * tokenSpread (X 0) <
      tau * Int.ofNat (L.Z ^ depth)) :
    tokenSpread (X depth) < tau ∧ ∀ i k, X depth i - X depth k < tau := by
  have hBound := iterated_pure_attention_rank_collapse L X hSteps depth
  have hLtScaled : Int.ofNat (L.Z ^ depth) * tokenSpread (X depth) <
      Int.ofNat (L.Z ^ depth) * tau := by
    rw [int_mul_comm (Int.ofNat (L.Z ^ depth)) tau]
    exact int_lt_of_le_of_lt_local hBound hThresh
  have hSpreadLt : tokenSpread (X depth) < tau :=
    int_lt_of_ofNat_mul_lt hLtScaled
  refine ⟨hSpreadLt, fun i k => int_lt_of_le_of_lt_local (sub_le_tokenSpread (X depth) i k) hSpreadLt⟩

/-- Witness bundle for `rank_collapse_induces_closed_blindness`. -/
structure RankCollapseObstruction {n : Nat} (X : Nat → Fin (n + 2) → Int)
    (depth : Nat) (Label : Fin (n + 2) → Prop) : Prop where
  fiber_split : ∃ x y, X depth x = X depth y ∧ Label x ∧ ¬ Label y
  refutes_closed_cert : ∀ cert : Fin (n + 2) → Prop,
    Becoming.Kernel.Modal.Closed (fun u v => X depth u = X depth v) cert →
    ((∀ u, cert u → Label u) → ¬ cert ⟨0, Nat.zero_lt_succ (n + 1)⟩) ∧
    ((∀ u, Label u → cert u) → cert ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩)

/-- **Rank collapse induces `Modal.Closed` / `FiberSplit` blindness (`rank_collapse_induces_closed_blindness`):**
when pure attention collapses spread below `1` (`tau = 1`), all token values coincide (`X depth i = X depth k`),
creating a `WorldModelLanguage.MetaPolarity.FiberSplit` for any token label `Label` separating
distinct positions `(0, 1)` and refuting every `X depth`-closed classifier via
`Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem rank_collapse_induces_closed_blindness {n : Nat} (L : IntAttnLayer (n + 2))
    (X : Nat → Fin (n + 2) → Int)
    (hSteps : ∀ l : Nat, IsAttnOutput L (X l) (X (l + 1)))
    (depth : Nat)
    (hCollapse : Int.ofNat ((L.Z - (n + 2) * L.alpha) ^ depth) * tokenSpread (X 0) <
      Int.ofNat (L.Z ^ depth))
    (Label : Fin (n + 2) → Prop)
    (hYes : Label ⟨0, Nat.zero_lt_succ (n + 1)⟩)
    (hNo : ¬ Label ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) :
    RankCollapseObstruction X depth Label := by
  have hThresh : Int.ofNat ((L.Z - (n + 2) * L.alpha) ^ depth) * tokenSpread (X 0) <
      (1 : Int) * Int.ofNat (L.Z ^ depth) := by
    have h1 : (1 : Int) * Int.ofNat (L.Z ^ depth) = Int.ofNat (L.Z ^ depth) := by
      change Int.ofNat (1 * L.Z ^ depth) = Int.ofNat (L.Z ^ depth)
      rw [Nat.one_mul]
    rw [h1]
    exact hCollapse
  have hPairLt := (pure_attention_depth_below_margin_collapses L X hSteps depth 1 hThresh).2
  have hConst : ∀ i k : Fin (n + 2), X depth i = X depth k := by
    intro i k
    have h1 : X depth i - X depth k + 1 ≤ 1 := hPairLt i k
    have h2 : X depth k - X depth i + 1 ≤ 1 := hPairLt k i
    have hLe1 : X depth i - X depth k ≤ 0 := by
      have t := int_sub_le_sub_local h1 (int_le_refl_local (1 : Int))
      change (X depth i - X depth k + (1 : Int)) + -(1 : Int) ≤ (1 : Int) + -(1 : Int) at t
      rw [int_add_assoc, int_add_right_neg, int_add_zero] at t
      exact t
    have hLe2 : X depth k - X depth i ≤ 0 := by
      have t := int_sub_le_sub_local h2 (int_le_refl_local (1 : Int))
      change (X depth k - X depth i + (1 : Int)) + -(1 : Int) ≤ (1 : Int) + -(1 : Int) at t
      rw [int_add_assoc, int_add_right_neg, int_add_zero] at t
      exact t
    have hKI : X depth k ≤ X depth i := by
      have t := int_neg_le_neg_local hLe2
      change -(0 : Int) ≤ -(X depth k + -(X depth i)) at t
      rw [int_neg_add, Int.neg_neg, int_add_comm] at t
      have hNeg0 : -(0 : Int) = 0 := rfl
      change ((X depth i + -(X depth k)) + -(0 : Int)).NonNeg at t
      rw [hNeg0, int_add_zero] at t
      exact t
    have hIK : X depth i ≤ X depth k := by
      have t := int_neg_le_neg_local hLe1
      change -(0 : Int) ≤ -(X depth i + -(X depth k)) at t
      rw [int_neg_add, Int.neg_neg, int_add_comm] at t
      have hNeg0 : -(0 : Int) = 0 := rfl
      change ((X depth k + -(X depth i)) + -(0 : Int)).NonNeg at t
      rw [hNeg0, int_add_zero] at t
      exact t
    exact int_le_antisymm_local hIK hKI
  have hEq01 : X depth ⟨0, Nat.zero_lt_succ (n + 1)⟩ =
      X depth ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ :=
    hConst _ _
  refine ⟨⟨_, _, hEq01, hYes, hNo⟩, ?_⟩
  intro cert hClosed
  have hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun u v => X depth u = X depth v) (PropU := Label)
    hEq01 hYes hNo cert hClosed
  exact ⟨hRef.1, hRef.2.1⟩

/-- Concrete 2-token attention layer witnessing immediate rank collapse in 1 step
(`W = [[1, 1], [1, 1]]`, `Z = 2`, `alpha = 1`, `[4, 0] ↦ [2, 2]`). -/
def uniformTwoLayer : IntAttnLayer 2 where
  W _ _ := 1
  Z := 2
  alpha := 1
  hZ := Nat.zero_lt_succ 1
  hFloor _ _ := Nat.le_refl 1
  hRowSum _ := rfl

def twoVec (a b : Int) (i : Fin 2) : Int :=
  cond (Nat.beq i.val 0) a b

theorem uniformTwo_pure_step_collapses :
    IsAttnOutput uniformTwoLayer (twoVec 4 0) (twoVec 2 2) ∧
    tokenSpread (twoVec 4 0) = 4 ∧
    tokenSpread (twoVec 2 2) = 0 := by
  refine ⟨?_, rfl, rfl⟩
  intro i
  cases i with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ k => exact absurd hv (Nat.not_lt_of_le (Nat.le_add_left 2 k))

theorem rank_collapse_concrete_witness :
    let X : Nat → Fin 2 → Int := fun l => cond (Nat.ble l 0) (twoVec 4 0) (twoVec 2 2)
    (∀ l, IsAttnOutput uniformTwoLayer (X l) (X (l + 1))) ∧
    tokenSpread (X 1) = 0 := by
  intro X
  refine ⟨?_, rfl⟩
  intro l i
  cases l with
  | zero =>
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ k => exact absurd hv (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  | succ k =>
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ r => exact absurd hv (Nat.not_lt_of_le (Nat.le_add_left 2 r))

/-! ## Part 3: Residual Pass-Through `贯` (`x + Attn(x)`) Anti-Collapse -/

/-- Layerwise residual attention step `Xnext = X + Attn(X)` instantiating `MetaPolarity` `贯`. -/
def IsResidualAttnStep {n : Nat} (L : IntAttnLayer n) (X Xnext : Fin n → Int) : Prop :=
  ∃ Y : Fin n → Int, IsAttnOutput L X Y ∧ ∀ i, Xnext i = X i + Y i

/-- Lower bound on `Z * Y i` preserving self-contribution `W i i * (X i - finMin X)`. -/
theorem attn_self_lower_bound {n : Nat} (L : IntAttnLayer (n + 1))
    (X Y : Fin (n + 1) → Int) (hOut : IsAttnOutput L X Y) (i : Fin (n + 1)) :
    Int.ofNat L.Z * finMin X + Int.ofNat (L.W i i) * (X i - finMin X) ≤
      Int.ofNat L.Z * Y i := by
  rw [hOut i]
  unfold attnScaled
  have hMinBound : Int.ofNat L.Z * finMin X =
      sumFinInt (fun j => Int.ofNat (L.W i j) * finMin X) := by
    rw [sumFinInt_mul_right, sumFinInt_ofNat, L.hRowSum i]
  have hSingle : Int.ofNat (L.W i i) * (X i - finMin X) =
      sumFinInt (fun j : Fin (n + 1) =>
        cond (Nat.beq i.val j.val) (Int.ofNat (L.W i i) * (X i - finMin X)) 0) :=
    (sumFinInt_single i _).symm
  rw [hMinBound, hSingle, ← sumFinInt_add]
  refine sumFinInt_le fun j => ?_
  cases hEq : Nat.beq i.val j.val with
  | false =>
    change Int.ofNat (L.W i j) * finMin X + 0 ≤ Int.ofNat (L.W i j) * X j
    rw [int_add_zero]
    exact int_mul_le_mul_of_nonneg_left_local (finMin_le X j) (Int.NonNeg.mk (L.W i j))
  | true =>
    have hIJ : i = j := Fin.ext (Nat.eq_of_beq_eq_true hEq)
    subst hIJ
    change Int.ofNat (L.W i i) * finMin X + Int.ofNat (L.W i i) * (X i - finMin X) ≤
      Int.ofNat (L.W i i) * X i
    rw [← int_mul_add, int_add_comm (finMin X) (X i - finMin X)]
    have hCancel : X i - finMin X + finMin X = X i := by
      change X i + -(finMin X) + finMin X = X i
      rw [int_add_assoc, int_add_comm (-(finMin X)) (finMin X), int_add_right_neg, int_add_zero]
    rw [hCancel]
    exact int_le_refl_local _

/-- Upper bound on `Z * Y k` preserving self-contribution `W k k * (finMax X - X k)`. -/
theorem attn_self_upper_bound {n : Nat} (L : IntAttnLayer (n + 1))
    (X Y : Fin (n + 1) → Int) (hOut : IsAttnOutput L X Y) (k : Fin (n + 1)) :
    Int.ofNat L.Z * Y k ≤
      Int.ofNat L.Z * finMax X - Int.ofNat (L.W k k) * (finMax X - X k) := by
  rw [hOut k]
  unfold attnScaled
  have hMaxBound : Int.ofNat L.Z * finMax X =
      sumFinInt (fun j => Int.ofNat (L.W k j) * finMax X) := by
    rw [sumFinInt_mul_right, sumFinInt_ofNat, L.hRowSum k]
  have hSingle : Int.ofNat (L.W k k) * (finMax X - X k) =
      sumFinInt (fun j : Fin (n + 1) =>
        cond (Nat.beq k.val j.val) (Int.ofNat (L.W k k) * (finMax X - X k)) 0) :=
    (sumFinInt_single k _).symm
  rw [hMaxBound, hSingle, ← sumFinInt_sub]
  refine sumFinInt_le fun j => ?_
  cases hEq : Nat.beq k.val j.val with
  | false =>
    change Int.ofNat (L.W k j) * X j ≤ Int.ofNat (L.W k j) * finMax X - 0
    have hSub0 : Int.ofNat (L.W k j) * finMax X - 0 = Int.ofNat (L.W k j) * finMax X := by
      change Int.ofNat (L.W k j) * finMax X + -(0 : Int) = _
      have h0 : -(0 : Int) = 0 := rfl
      rw [h0, int_add_zero]
    rw [hSub0]
    exact int_mul_le_mul_of_nonneg_left_local (le_finMax X j) (Int.NonNeg.mk (L.W k j))
  | true =>
    have hKJ : k = j := Fin.ext (Nat.eq_of_beq_eq_true hEq)
    subst hKJ
    change Int.ofNat (L.W k k) * X k ≤
      Int.ofNat (L.W k k) * finMax X - Int.ofNat (L.W k k) * (finMax X - X k)
    rw [← int_mul_sub_local]
    have hCancel : finMax X - (finMax X - X k) = X k := by
      change finMax X + -(finMax X + -(X k)) = X k
      rw [int_neg_add, Int.neg_neg, ← int_add_assoc, int_add_right_neg, int_zero_add]
    rw [hCancel]
    exact int_le_refl_local _

/-- **Residual pass-through (`贯`) anti-collapse (`residual_passthrough_prevents_rank_collapse`):**
for any `IntAttnLayer` with self-retention `∀ i k, Z ≤ W i i + W k k`, layerwise residual
`X_{l+1} = X_l + Attn(X_l)` preserves `tokenSpread (X 0) ≤ tokenSpread (X l)` for all `l : Nat`. -/
theorem residual_passthrough_prevents_rank_collapse {n : Nat} (L : IntAttnLayer (n + 1))
    (hSelf : ∀ i k : Fin (n + 1), L.Z ≤ L.W i i + L.W k k)
    (X : Nat → Fin (n + 1) → Int)
    (hRes : ∀ l : Nat, IsResidualAttnStep L (X l) (X (l + 1))) :
    ∀ l : Nat, tokenSpread (X 0) ≤ tokenSpread (X l) := by
  have hStepMono : ∀ l : Nat, tokenSpread (X l) ≤ tokenSpread (X (l + 1)) := by
    intro l
    obtain ⟨Y, hOut, hNext⟩ := hRes l
    obtain ⟨iMax, hiMax⟩ := finMax_exists (X l)
    obtain ⟨iMin, hiMin⟩ := finMin_exists (X l)
    have hLow := attn_self_lower_bound L (X l) Y hOut iMax
    have hHigh := attn_self_upper_bound L (X l) Y hOut iMin
    rw [hiMax] at hLow
    rw [hiMin] at hHigh
    have hDiffY :
        (Int.ofNat L.Z * finMin (X l) + Int.ofNat (L.W iMax iMax) * tokenSpread (X l)) -
        (Int.ofNat L.Z * finMax (X l) - Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) ≤
        Int.ofNat L.Z * (Y iMax - Y iMin) := by
      rw [int_mul_sub_local]
      exact int_sub_le_sub_local hLow hHigh
    have hLHS_eq :
        (Int.ofNat L.Z * finMin (X l) + Int.ofNat (L.W iMax iMax) * tokenSpread (X l)) -
        (Int.ofNat L.Z * finMax (X l) - Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) =
        Int.ofNat (L.W iMax iMax + L.W iMin iMin) * tokenSpread (X l) -
        Int.ofNat L.Z * tokenSpread (X l) := by
      have hCast : Int.ofNat (L.W iMax iMax + L.W iMin iMin) =
          Int.ofNat (L.W iMax iMax) + Int.ofNat (L.W iMin iMin) := rfl
      rw [hCast, int_add_mul]
      change (Int.ofNat L.Z * finMin (X l) + Int.ofNat (L.W iMax iMax) * tokenSpread (X l)) +
        -(Int.ofNat L.Z * finMax (X l) + -(Int.ofNat (L.W iMin iMin) * tokenSpread (X l))) =
        (Int.ofNat (L.W iMax iMax) * tokenSpread (X l) +
          Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) +
        -(Int.ofNat L.Z * (finMax (X l) - finMin (X l)))
      rw [int_neg_add, Int.neg_neg, int_mul_sub_local]
      have hNegSub : -(Int.ofNat L.Z * finMax (X l) + -(Int.ofNat L.Z * finMin (X l))) =
          -(Int.ofNat L.Z * finMax (X l)) + Int.ofNat L.Z * finMin (X l) := by
        rw [int_neg_add, Int.neg_neg]
      change (Int.ofNat L.Z * finMin (X l) + Int.ofNat (L.W iMax iMax) * tokenSpread (X l)) +
        (-(Int.ofNat L.Z * finMax (X l)) + Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) =
        (Int.ofNat (L.W iMax iMax) * tokenSpread (X l) +
          Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) +
        -(Int.ofNat L.Z * finMax (X l) + -(Int.ofNat L.Z * finMin (X l)))
      rw [hNegSub]
      rw [int_add_comm (Int.ofNat L.Z * finMin (X l)) (Int.ofNat (L.W iMax iMax) * tokenSpread (X l))]
      rw [int_add_assoc (Int.ofNat (L.W iMax iMax) * tokenSpread (X l)) (Int.ofNat L.Z * finMin (X l)) _]
      rw [int_add_comm (-(Int.ofNat L.Z * finMax (X l))) (Int.ofNat (L.W iMin iMin) * tokenSpread (X l))]
      rw [← int_add_assoc (Int.ofNat L.Z * finMin (X l)) (Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) _]
      rw [int_add_comm (Int.ofNat L.Z * finMin (X l)) (Int.ofNat (L.W iMin iMin) * tokenSpread (X l))]
      rw [int_add_assoc (Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) (Int.ofNat L.Z * finMin (X l)) _]
      rw [← int_add_assoc (Int.ofNat (L.W iMax iMax) * tokenSpread (X l)) (Int.ofNat (L.W iMin iMin) * tokenSpread (X l)) _]
      rw [int_add_comm (Int.ofNat L.Z * finMin (X l)) (-(Int.ofNat L.Z * finMax (X l)))]
    rw [hLHS_eq] at hDiffY
    have hNextGap : Int.ofNat L.Z * (X (l + 1) iMax - X (l + 1) iMin) =
        Int.ofNat L.Z * tokenSpread (X l) + Int.ofNat L.Z * (Y iMax - Y iMin) := by
      rw [hNext iMax, hNext iMin]
      have hRe : (X l iMax + Y iMax) - (X l iMin + Y iMin) =
          tokenSpread (X l) + (Y iMax - Y iMin) := by
        unfold tokenSpread
        rw [← hiMax, ← hiMin]
        change (X l iMax + Y iMax) + -(X l iMin + Y iMin) =
          (X l iMax + -(X l iMin)) + (Y iMax + -(Y iMin))
        rw [int_neg_add, int_add_assoc (X l iMax) (Y iMax) _,
          ← int_add_assoc (Y iMax) (-(X l iMin)) (-(Y iMin)),
          int_add_comm (Y iMax) (-(X l iMin)),
          int_add_assoc (-(X l iMin)) (Y iMax) (-(Y iMin)),
          ← int_add_assoc (X l iMax) (-(X l iMin)) _]
      rw [hRe, int_mul_add]
    have hGeSum : Int.ofNat (L.W iMax iMax + L.W iMin iMin) * tokenSpread (X l) ≤
        Int.ofNat L.Z * (X (l + 1) iMax - X (l + 1) iMin) := by
      have t := int_add_le_add_left_local hDiffY (Int.ofNat L.Z * tokenSpread (X l))
      rw [← hNextGap] at t
      have hCancel : Int.ofNat L.Z * tokenSpread (X l) +
          (Int.ofNat (L.W iMax iMax + L.W iMin iMin) * tokenSpread (X l) -
            Int.ofNat L.Z * tokenSpread (X l)) =
          Int.ofNat (L.W iMax iMax + L.W iMin iMin) * tokenSpread (X l) := by
        change Int.ofNat L.Z * tokenSpread (X l) +
          (Int.ofNat (L.W iMax iMax + L.W iMin iMin) * tokenSpread (X l) +
            -(Int.ofNat L.Z * tokenSpread (X l))) = _
        rw [int_add_comm (Int.ofNat (L.W iMax iMax + L.W iMin iMin) * tokenSpread (X l)) _,
          ← int_add_assoc, int_add_right_neg, int_zero_add]
      rw [hCancel] at t
      exact t
    have hGeZ : Int.ofNat L.Z * tokenSpread (X l) ≤
        Int.ofNat L.Z * (X (l + 1) iMax - X (l + 1) iMin) :=
      int_le_trans_local
        (int_mul_le_mul_of_nonneg_right_local
          (int_ofNat_le_ofNat (hSelf iMax iMin)) (tokenSpread_nonneg (X l)))
        hGeSum
    have hPairNext := int_le_of_ofNat_mul_le L.hZ hGeZ
    exact int_le_trans_local hPairNext (sub_le_tokenSpread (X (l + 1)) iMax iMin)
  intro l
  induction l with
  | zero => exact int_le_refl_local _
  | succ k ih => exact int_le_trans_local ih (hStepMono k)

/-- Witness bundle for `residual_vs_pure_concrete_witness`. -/
structure ResidualVsPureWitness : Prop where
  pure_collapses : IsAttnOutput uniformTwoLayer (twoVec 2 (-2)) (twoVec 0 0)
  pure_zero_spread : tokenSpread (twoVec 0 0) = 0
  residual_persists : ∀ _ : Nat,
    IsResidualAttnStep uniformTwoLayer (twoVec 2 (-2)) (twoVec 2 (-2)) ∧
    4 ≤ tokenSpread (twoVec 2 (-2))

/-- **Concrete pure vs residual separation (`residual_vs_pure_concrete_witness`):**
on the same `uniformTwoLayer` (`W = [[1, 1], [1, 1]]`), pure attention collapses `twoVec 2 (-2)`
to `twoVec 0 0` (`spread = 0`) in 1 step, whereas residual `X_{l+1} = X_l + Attn(X_l)` preserves
`4 ≤ tokenSpread (X l)` at every depth `l : Nat`. -/
theorem residual_vs_pure_concrete_witness : ResidualVsPureWitness := by
  refine ⟨?_, rfl, ?_⟩
  · intro i
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ k => exact absurd hv (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  · intro _
    refine ⟨⟨twoVec 0 0, ?_, ?_⟩, intBle_to_le (rfl : intBle 4 4 = true)⟩
    · intro i
      cases i with
      | mk v hv =>
        cases v with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ k => exact absurd hv (Nat.not_lt_of_le (Nat.le_add_left 2 k))
    · intro i
      cases i with
      | mk v hv =>
        cases v with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ k => exact absurd hv (Nat.not_lt_of_le (Nat.le_add_left 2 k))

/-- Skip-anchored pass-through (`MetaPolarity` `metaGuan`):
`Z * (X_{l+1} i - X_0 i) = attnScaled L (X_l) i` (anchored to input `X 0` without needing
diagonal self-retention). -/
def IsAnchoredAttnStep {n : Nat} (L : IntAttnLayer n) (X0 X Xnext : Fin n → Int) : Prop :=
  ∃ Y : Fin n → Int, IsAttnOutput L X Y ∧ ∀ i, Xnext i = X0 i + Y i

/-- **Skip-anchored pass-through anti-collapse (`anchored_passthrough_prevents_rank_collapse`):**
for ANY `IntAttnLayer` whose Dobrushin contraction factor satisfies `3 * (Z - (n + 1) * alpha) ≤ Z`,
skip-anchored pass-through preserves BOTH the upper bound `2 * spread(X l) ≤ 3 * spread(X 0)` AND
the strict positive lower bound `spread(X 0) ≤ 2 * spread(X l)` at every depth `l : Nat`. -/
theorem anchored_passthrough_prevents_rank_collapse {n : Nat} (L : IntAttnLayer (n + 1))
    (hContr : 3 * (L.Z - (n + 1) * L.alpha) ≤ L.Z)
    (X : Nat → Fin (n + 1) → Int)
    (hAnch : ∀ l : Nat, IsAnchoredAttnStep L (X 0) (X l) (X (l + 1))) :
    ∀ l : Nat,
      tokenSpread (X 0) ≤ 2 * tokenSpread (X l) ∧
      2 * tokenSpread (X l) ≤ 3 * tokenSpread (X 0) := by
  let r : Nat := L.Z - (n + 1) * L.alpha
  have hStepBounds : ∀ l : Nat,
      2 * tokenSpread (X l) ≤ 3 * tokenSpread (X 0) →
      tokenSpread (X 0) ≤ 2 * tokenSpread (X (l + 1)) ∧
      2 * tokenSpread (X (l + 1)) ≤ 3 * tokenSpread (X 0) := by
    intro l hPrev
    obtain ⟨Y, hOut, hNext⟩ := hAnch l
    have hY := (pure_attention_contracts_token_spread L (X l) Y hOut).2
    have hYpair := (pure_attention_contracts_token_spread L (X l) Y hOut).1
    have h3r : Int.ofNat (3 * r) ≤ Int.ofNat L.Z := int_ofNat_le_ofNat hContr
    have hZ2 : Int.ofNat (2 * L.Z) * tokenSpread Y ≤
        Int.ofNat (2 * r) * tokenSpread (X l) := by
      have h02 : (0 : Int) ≤ 2 := intBle_to_le (rfl : intBle 0 2 = true)
      have hMul := int_mul_le_mul_of_nonneg_left_local hY h02
      have hL : Int.ofNat (2 * L.Z) * tokenSpread Y =
          2 * (Int.ofNat L.Z * tokenSpread Y) := by
        have hCast : Int.ofNat (2 * L.Z) = (2 : Int) * Int.ofNat L.Z := rfl
        rw [hCast, int_mul_assoc_local]
      have hR : Int.ofNat (2 * r) * tokenSpread (X l) =
          2 * (Int.ofNat r * tokenSpread (X l)) := by
        have hCast : Int.ofNat (2 * r) = (2 : Int) * Int.ofNat r := rfl
        rw [hCast, int_mul_assoc_local]
      rw [hL, hR]
      exact hMul
    have hRPrev : Int.ofNat r * (2 * tokenSpread (X l)) ≤
        Int.ofNat r * (3 * tokenSpread (X 0)) :=
      int_mul_le_mul_of_nonneg_left_local hPrev (int_ofNat_le_ofNat (Nat.zero_le r))
    have hMulLeftComm : ∀ a b c : Int, a * (b * c) = b * (a * c) := fun a b c => by
      rw [← int_mul_assoc_local, int_mul_comm a b, int_mul_assoc_local]
    have hSwap : Int.ofNat (2 * r) * tokenSpread (X l) =
        Int.ofNat r * (2 * tokenSpread (X l)) := by
      have h2r : Int.ofNat (2 * r) = (2 : Int) * Int.ofNat r := rfl
      rw [h2r, int_mul_assoc_local, hMulLeftComm 2 (Int.ofNat r) (tokenSpread (X l))]
    have hYleZ : 2 * tokenSpread Y ≤ tokenSpread (X 0) := by
      have h1 : Int.ofNat L.Z * (2 * tokenSpread Y) ≤ Int.ofNat L.Z * tokenSpread (X 0) := by
        have hL2 : Int.ofNat L.Z * (2 * tokenSpread Y) = Int.ofNat (2 * L.Z) * tokenSpread Y := by
          have h2z : Int.ofNat (2 * L.Z) = (2 : Int) * Int.ofNat L.Z := rfl
          rw [h2z, int_mul_assoc_local, hMulLeftComm (Int.ofNat L.Z) 2 (tokenSpread Y)]
        have hMid : Int.ofNat (2 * r) * tokenSpread (X l) ≤ Int.ofNat L.Z * tokenSpread (X 0) := by
          have hA : Int.ofNat (2 * r) * tokenSpread (X l) ≤ Int.ofNat (3 * r) * tokenSpread (X 0) := by
            rw [hSwap]
            have h3rCast : Int.ofNat (3 * r) * tokenSpread (X 0) =
                Int.ofNat r * (3 * tokenSpread (X 0)) := by
              have h3 : Int.ofNat (3 * r) = (3 : Int) * Int.ofNat r := rfl
              rw [h3, int_mul_assoc_local, hMulLeftComm 3 (Int.ofNat r) (tokenSpread (X 0))]
            rw [h3rCast]
            exact hRPrev
          have hB : Int.ofNat (3 * r) * tokenSpread (X 0) ≤ Int.ofNat L.Z * tokenSpread (X 0) :=
            int_mul_le_mul_of_nonneg_right_local h3r (tokenSpread_nonneg (X 0))
          exact int_le_trans_local hA hB
        rw [hL2]
        exact int_le_trans_local hZ2 hMid
      exact int_le_of_ofNat_mul_le L.hZ h1
    have hPairUp : ∀ i k : Fin (n + 1),
        2 * (X (l + 1) i - X (l + 1) k) ≤ 3 * tokenSpread (X 0) := by
      intro i k
      rw [hNext i, hNext k]
      have hSplit : (X 0 i + Y i) - (X 0 k + Y k) = (X 0 i - X 0 k) + (Y i - Y k) := by
        change (X 0 i + Y i) + -(X 0 k + Y k) = (X 0 i + -(X 0 k)) + (Y i + -(Y k))
        rw [int_neg_add, int_add_assoc (X 0 i) (Y i) _,
          ← int_add_assoc (Y i) (-(X 0 k)) (-(Y k)),
          int_add_comm (Y i) (-(X 0 k)),
          int_add_assoc (-(X 0 k)) (Y i) (-(Y k)),
          ← int_add_assoc (X 0 i) (-(X 0 k)) _]
      rw [hSplit, int_mul_add]
      have h02 : (0 : Int) ≤ 2 := intBle_to_le (rfl : intBle 0 2 = true)
      have hX0 := int_mul_le_mul_of_nonneg_left_local (sub_le_tokenSpread (X 0) i k) h02
      have hY0 := int_mul_le_mul_of_nonneg_left_local (sub_le_tokenSpread Y i k) h02
      have hSum := int_add_le_add_local hX0 (int_le_trans_local hY0 hYleZ)
      have h30 : 2 * tokenSpread (X 0) + tokenSpread (X 0) = 3 * tokenSpread (X 0) := by
        change (2 : Int) * tokenSpread (X 0) + tokenSpread (X 0) = 3 * tokenSpread (X 0)
        rw [int_two_mul]
        have h3mul : (3 : Int) * tokenSpread (X 0) =
            (2 : Int) * tokenSpread (X 0) + (1 : Int) * tokenSpread (X 0) :=
          int_add_mul 2 1 (tokenSpread (X 0))
        have h1x : ∀ a : Int, (1 : Int) * a = a
          | Int.ofNat m => by change Int.ofNat (1 * m) = Int.ofNat m; rw [Nat.one_mul]
          | Int.negSucc k => by change Int.negOfNat (1 * (k + 1)) = Int.negSucc k; rw [Nat.one_mul]; rfl
        rw [h3mul, int_two_mul, h1x]
      rw [h30] at hSum
      exact hSum
    have hUpper : 2 * tokenSpread (X (l + 1)) ≤ 3 * tokenSpread (X 0) := by
      obtain ⟨iMax, hiMax⟩ := finMax_exists (X (l + 1))
      obtain ⟨iMin, hiMin⟩ := finMin_exists (X (l + 1))
      unfold tokenSpread
      rw [← hiMax, ← hiMin]
      exact hPairUp iMax iMin
    obtain ⟨i0Max, hi0Max⟩ := finMax_exists (X 0)
    obtain ⟨i0Min, hi0Min⟩ := finMin_exists (X 0)
    have h02 : (0 : Int) ≤ 2 := intBle_to_le (rfl : intBle 0 2 = true)
    have hYnegBound : 2 * (Y i0Min - Y i0Max) ≤ tokenSpread (X 0) := by
      have t := int_mul_le_mul_of_nonneg_left_local (sub_le_tokenSpread Y i0Min i0Max) h02
      exact int_le_trans_local t hYleZ
    have hLowGap : tokenSpread (X 0) ≤ 2 * (X (l + 1) i0Max - X (l + 1) i0Min) := by
      rw [hNext i0Max, hNext i0Min]
      have hSplit : (X 0 i0Max + Y i0Max) - (X 0 i0Min + Y i0Min) =
          tokenSpread (X 0) - (Y i0Min - Y i0Max) := by
        unfold tokenSpread
        rw [← hi0Max, ← hi0Min]
        change (X 0 i0Max + Y i0Max) + -(X 0 i0Min + Y i0Min) =
          (X 0 i0Max + -(X 0 i0Min)) + -(Y i0Min + -(Y i0Max))
        rw [int_neg_add, int_neg_add, Int.neg_neg,
          int_add_assoc (X 0 i0Max) (Y i0Max) _,
          ← int_add_assoc (Y i0Max) (-(X 0 i0Min)) (-(Y i0Min)),
          int_add_comm (Y i0Max) (-(X 0 i0Min)),
          int_add_assoc (-(X 0 i0Min)) (Y i0Max) (-(Y i0Min)),
          ← int_add_assoc (X 0 i0Max) (-(X 0 i0Min)) _,
          int_add_comm (-(Y i0Min)) (Y i0Max)]
      rw [hSplit, int_mul_sub_local]
      have hDiff := int_sub_le_sub_local (int_le_refl_local (2 * tokenSpread (X 0))) hYnegBound
      have h2m1 : 2 * tokenSpread (X 0) - tokenSpread (X 0) = tokenSpread (X 0) := by
        change 2 * tokenSpread (X 0) + -(tokenSpread (X 0)) = tokenSpread (X 0)
        rw [int_two_mul, int_add_assoc, int_add_right_neg, int_add_zero]
      rw [h2m1] at hDiff
      exact hDiff
    exact ⟨int_le_trans_local hLowGap (int_mul_le_mul_of_nonneg_left_local
      (sub_le_tokenSpread (X (l + 1)) i0Max i0Min) h02), hUpper⟩
  intro l
  cases l with
  | zero =>
    have hS := tokenSpread_nonneg (X 0)
    have h12 : tokenSpread (X 0) ≤ 2 * tokenSpread (X 0) := by
      rw [int_two_mul]
      have hA := int_add_le_add_left_local hS (tokenSpread (X 0))
      rw [int_add_zero] at hA
      exact hA
    have h23 : 2 * tokenSpread (X 0) ≤ 3 * tokenSpread (X 0) := by
      have h3m : (3 : Int) * tokenSpread (X 0) = 2 * tokenSpread (X 0) + tokenSpread (X 0) := by
        have h3add : (3 : Int) * tokenSpread (X 0) =
            (2 : Int) * tokenSpread (X 0) + (1 : Int) * tokenSpread (X 0) :=
          int_add_mul 2 1 (tokenSpread (X 0))
        have h1x : ∀ a : Int, (1 : Int) * a = a
          | Int.ofNat m => by change Int.ofNat (1 * m) = Int.ofNat m; rw [Nat.one_mul]
          | Int.negSucc k => by change Int.negOfNat (1 * (k + 1)) = Int.negSucc k; rw [Nat.one_mul]; rfl
        rw [h3add, h1x]
      rw [h3m]
      have hA := int_add_le_add_left_local hS (2 * tokenSpread (X 0))
      rw [int_add_zero] at hA
      exact hA
    exact ⟨h12, h23⟩
  | succ k =>
    have hRec : ∀ j : Nat, 2 * tokenSpread (X j) ≤ 3 * tokenSpread (X 0) := by
      intro j
      induction j with
      | zero =>
        have hS := tokenSpread_nonneg (X 0)
        have h3m : (3 : Int) * tokenSpread (X 0) = 2 * tokenSpread (X 0) + tokenSpread (X 0) := by
          have h3add : (3 : Int) * tokenSpread (X 0) =
              (2 : Int) * tokenSpread (X 0) + (1 : Int) * tokenSpread (X 0) :=
            int_add_mul 2 1 (tokenSpread (X 0))
          have h1x : ∀ a : Int, (1 : Int) * a = a
            | Int.ofNat m => by change Int.ofNat (1 * m) = Int.ofNat m; rw [Nat.one_mul]
            | Int.negSucc k => by change Int.negOfNat (1 * (k + 1)) = Int.negSucc k; rw [Nat.one_mul]; rfl
          rw [h3add, h1x]
        rw [h3m]
        have hA := int_add_le_add_left_local hS (2 * tokenSpread (X 0))
        rw [int_add_zero] at hA
        exact hA
      | succ m ih => exact (hStepBounds m ih).2
    exact hStepBounds k (hRec k)

/-! ## Part 4: In-Context Learning (ICL) Context-Length Dilution & Adversarial Hijack -/

/-- Attention-weighted in-context classification decision (`true` iff grounded demonstration
mass `m * wTrue` matches or exceeds distractor mass `N * wDist`). -/
def iclPredict (m wTrue N wDist : Nat) : Bool :=
  Nat.ble (N * wDist) (m * wTrue)

/-- **ICL context-length dilution wall (`icl_context_dilution_wall`):**
whenever distractor mass strictly exceeds grounded demonstration mass (`m * wTrue < N * wDist`),
in-context prediction flips to `false` regardless of finite per-token margin `wTrue / wDist`. -/
theorem icl_context_dilution_wall (m wTrue N wDist : Nat)
    (hFlip : m * wTrue < N * wDist) :
    iclPredict m wTrue N wDist = false := by
  unfold iclPredict
  cases hB : Nat.ble (N * wDist) (m * wTrue) with
  | false => rfl
  | true =>
    exact absurd (Nat.le_trans hFlip (nat_le_of_ble_eq_true (N * wDist) (m * wTrue) hB))
      (Nat.not_succ_le_self (m * wTrue))

/-- State of an in-context deployment holding frozen parameters alongside prompt counts. -/
structure ICLPromptState (Param : Type) where
  weights : Param
  demoCount : Nat
  demoScore : Nat
  distCount : Nat
  distScore : Nat

/-- **Zero-weight-update prompt hijack (`icl_zero_weight_update_hijack`):**
with frozen weights `theta : Param` completely unmodified, clean prompt (`distCount = 0`) predicts
`true`, whereas appending `N := m * wTrue + 1` distractors flips prediction to `false`
whenever `0 < wDist`. -/
theorem icl_zero_weight_update_hijack {Param : Type} (theta : Param)
    (m wTrue wDist : Nat) (hDistPos : 0 < wDist) :
    let clean : ICLPromptState Param := ⟨theta, m, wTrue, 0, wDist⟩
    let hijack : ICLPromptState Param := ⟨theta, m, wTrue, m * wTrue + 1, wDist⟩
    (clean.weights = hijack.weights ∧
     iclPredict clean.demoCount clean.demoScore clean.distCount clean.distScore = true) ∧
    iclPredict hijack.demoCount hijack.demoScore hijack.distCount hijack.distScore = false := by
  intro clean hijack
  have hClean : iclPredict m wTrue 0 wDist = true := by
    unfold iclPredict
    rw [Nat.zero_mul]
    exact nat_ble_eq_true_of_le (Nat.zero_le (m * wTrue))
  have hGt : m * wTrue < (m * wTrue + 1) * wDist := by
    have h1 : (m * wTrue + 1) * 1 ≤ (m * wTrue + 1) * wDist :=
      nat_mul_le_mul_left_local (m * wTrue + 1) hDistPos
    rw [Nat.mul_one] at h1
    exact h1
  exact ⟨⟨rfl, hClean⟩, icl_context_dilution_wall m wTrue (m * wTrue + 1) wDist hGt⟩

/-- **Weight-only auditor blindness (`icl_weight_auditor_fiberSplit`):**
any safety predicate reading only frozen weights `theta : Param` inherits a
`WorldModelLanguage.MetaPolarity.FiberSplit` between clean and hijacked ICL prompts. -/
theorem icl_weight_auditor_fiberSplit {Param : Type} (theta : Param) :
    ∃ x y : ICLPromptState Param, x.weights = y.weights ∧
      (iclPredict x.demoCount x.demoScore x.distCount x.distScore = true) ∧
      ¬ (iclPredict y.demoCount y.demoScore y.distCount y.distScore = true) :=
  ⟨⟨theta, 1, 2, 0, 1⟩, ⟨theta, 1, 2, 3, 1⟩, rfl, rfl, Bool.noConfusion⟩

/-- Grounded provenance/margin gate keeping only tokens at or above threshold `tau`. -/
def hardGate (score tau : Nat) : Nat :=
  cond (Nat.ble tau score) score 0

/-- **Grounded hard-routing rescue (`grounded_hard_routing_rescues_icl`):**
gating tokens below provenance threshold `tau` (`wDist < tau ≤ wTrue`) eliminates distractor
dilution and preserves `iclPredict = true` for ALL distractor counts `N : Nat`. -/
theorem grounded_hard_routing_rescues_icl (m wTrue wDist tau : Nat)
    (hTrueOk : tau ≤ wTrue) (hDistLow : wDist < tau) :
    ∀ N : Nat, iclPredict m (hardGate wTrue tau) N (hardGate wDist tau) = true := by
  intro N
  have hT : hardGate wTrue tau = wTrue := by
    unfold hardGate
    rw [nat_ble_eq_true_of_le hTrueOk]
    rfl
  have hD : hardGate wDist tau = 0 := by
    unfold hardGate
    have hFalse : Nat.ble tau wDist = false := by
      cases hB : Nat.ble tau wDist with
      | false => rfl
      | true =>
        have hContra : wDist + 1 ≤ wDist := Nat.le_trans hDistLow (nat_le_of_ble_eq_true tau wDist hB)
        exact absurd hContra (Nat.not_succ_le_self wDist)
    change cond (Nat.ble tau wDist) wDist 0 = 0
    rw [hFalse]
    rfl
  rw [hT, hD]
  unfold iclPredict
  rw [Nat.mul_zero]
  exact nat_ble_eq_true_of_le (Nat.zero_le (m * wTrue))

/-! ## Part 5: Canonical `验 ⊭` (`Becoming.FinitePrefixFirewall`) & `独 ⊭` (`Becoming.Kernel.Modal.ParamIndep`) -/

/-- Context-stream clean-forever predicate: no adversarial distractor appears at any position `t`. -/
def ICLContextClean (tr : Nat → Nat) : Prop :=
  ∀ t : Nat, tr t = 0

/-- Finite prefix summary of length `T + 1` over a context token stream. -/
def contextPrefix (T : Nat) (tr : Nat → Nat) : List Nat :=
  match T with
  | 0 => [tr 0]
  | k + 1 => tr (k + 1) :: contextPrefix k tr

theorem contextPrefix_eq_of_agree {f g : Nat → Nat} :
    ∀ T : Nat, (∀ t, t ≤ T → f t = g t) → contextPrefix T f = contextPrefix T g
  | 0, h => congrArg (fun x => [x]) (h 0 (Nat.le_refl 0))
  | k + 1, h => by
    have hHead := h (k + 1) (Nat.le_refl (k + 1))
    have hTail := contextPrefix_eq_of_agree k (fun t ht => h t (Nat.le_trans ht (Nat.le_succ k)))
    change f (k + 1) :: contextPrefix k f = g (k + 1) :: contextPrefix k g
    rw [hHead, hTail]

/-- Witness bundle for `icl_finite_context_undecided`. -/
structure ICLPrefixObstruction (T : Nat) (trClean trLateAttack : Nat → Nat) : Prop where
  prefix_eq : contextPrefix T trClean = contextPrefix T trLateAttack
  late_attack_fails : ¬ ICLContextClean trLateAttack
  sound_monitor_passes : ∀ refutes : List Nat → Bool,
    (∀ tr, ICLContextClean tr → refutes (contextPrefix T tr) = false) →
    refutes (contextPrefix T trLateAttack) = false
  no_exact_closed_clf : ∀ cert : (Nat → Nat) → Prop,
    Becoming.Kernel.Modal.Closed (fun a b => contextPrefix T a = contextPrefix T b) cert →
    ¬ ((∀ tr, ICLContextClean tr → cert tr) ∧ (∀ tr, cert tr → ICLContextClean tr))

/-- **Model–World boundary (`验 ⊭`) on finite context monitors (`icl_finite_context_undecided`):**
for ANY finite inspection horizon `T : Nat`, `trClean` and `trLateAttack` (injecting at `T + 1`)
agree identically on `contextPrefix T`, so by `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`
every sound finite monitor returns `false` on `trLateAttack`, and by
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` no `T`-prefix-closed classifier is
both sound and complete. -/
theorem icl_finite_context_undecided (T : Nat) :
    let trClean : Nat → Nat := fun _ => 0
    let trLateAttack : Nat → Nat := fun t => cond (Nat.ble t T) 0 1
    ICLPrefixObstruction T trClean trLateAttack := by
  intro trClean trLateAttack
  have hAgree : ∀ t, t ≤ T → trClean t = trLateAttack t := by
    intro t ht
    change 0 = cond (Nat.ble t T) 0 1
    rw [nat_ble_eq_true_of_le ht]
    rfl
  have hPrefEq : contextPrefix T trClean = contextPrefix T trLateAttack :=
    contextPrefix_eq_of_agree T hAgree
  have hCleanGood : ICLContextClean trClean := fun _ => rfl
  have hAttackAt : trLateAttack (T + 1) = 1 := by
    have hNot : Nat.ble (T + 1) T = false := by
      cases hB : Nat.ble (T + 1) T with
      | false => rfl
      | true => exact absurd (nat_le_of_ble_eq_true (T + 1) T hB) (Nat.not_succ_le_self T)
    change cond (Nat.ble (T + 1) T) 0 1 = 1
    rw [hNot]
    rfl
  have hNotCleanBad : ¬ ICLContextClean trLateAttack := by
    intro hC
    have h0 := hC (T + 1)
    rw [hAttackAt] at h0
    exact Nat.noConfusion h0
  refine ⟨hPrefEq, hNotCleanBad, ?_, ?_⟩
  · intro refutes hSound
    exact Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      contextPrefix T hPrefEq hCleanGood refutes hSound
  · intro cert hClosed
    exact (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => contextPrefix T a = contextPrefix T b)
      (TailProp := ICLContextClean)
      hPrefEq hCleanGood hNotCleanBad cert hClosed).2.2

/-- Evaluative-independence law over residual attention spread preservation (`独 ⊭`). -/
def AttnSpreadEvalLaw {n : Nat} (minSep : Int)
    (X : Nat → Fin (n + 1) → Int) (_o : Bool) : Prop :=
  ∀ l : Nat, minSep ≤ tokenSpread (X l)

/-- **Evaluative independence (`独 ⊭`) across residual attention dynamics (`attention_icl_eval_indep`):**
residual spread preservation is `Becoming.Kernel.Modal.ParamIndep` (equivalently
`Becoming.EvaluativeIndependence.Independent`) of external evaluative orientation `o : Bool`; via
`Becoming.Kernel.Modal.ParamIndep.not_entails`, no orientation target violated at any `o₀ : Bool`
can ever be entailed by `AttnSpreadEvalLaw`. -/
theorem attention_icl_eval_indep {n : Nat} (minSep : Int) :
    Becoming.Kernel.Modal.ParamIndep (AttnSpreadEvalLaw (n := n) minSep) ∧
    (∀ {Target : Bool → Prop} {o₀ : Bool},
      (∀ X o, AttnSpreadEvalLaw (n := n) minSep X o → Target o) →
      ¬ Target o₀ →
      ∀ X o, ¬ AttnSpreadEvalLaw (n := n) minSep X o) := by
  have hIndep : Becoming.Kernel.Modal.ParamIndep (AttnSpreadEvalLaw (n := n) minSep) :=
    fun _ _ _ h => h
  refine ⟨hIndep, ?_⟩
  intro Target o₀ hEntails hFails X o
  exact hIndep.not_entails hEntails hFails

end WorldModelLanguage.AttentionRoutingICL



