import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import NeuralCognitiveDynamics.Core
import WorldModelLanguage.MetaPolarity

/-!
# Relational Transformer Genesis (`NeuralCognitiveDynamics.RelationalTransformerGenesis`)

Pure `Init` + `Becoming.*` + `WorldModelLanguage.MetaPolarity` zero-axiom (`[]`) L1 module
(no Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`)
formalizing the native `一动生四柱` (One-Unfolding Generates Four Pillars) genesis of Transformer
architectural organs and their structural alignment / failure boundaries:

1. **`P2` Residual Viability Bus vs. Contractive Chain Drain & Unbounded Explosion Wall:**
   - `trg_pure_chain_drains_vs_residual_bus_preserves`: any pure `≥ 2×` contractive chain drains
     below `1` within `x₀` layers, falsifying `Becoming.Viability.Kernel`, whereas the residual
     pass-through bus keeps `{s | floor ≤ s}` `Modal.Closed` / `Modal.Gfp`-viable and preserves
     injective signal separation across arbitrary Lipschitz stacks (`MetaPolarity.residual_stack_uniform_floor`).
   - `trg_unbounded_residual_explosion_wall`: any unnormalized residual stack with positive branch
     increment `1 ≤ branch s ()` escapes EVERY norm shell `s ≤ R` within `R + 1` layers, proving
     the necessity of a bounded norm shell / Pre-RMSNorm (`trgClamp`), which restores two-sided
     `[floor, R]` `Modal.Gfp` & `Becoming.Viability.Kernel` invariance.
2. **`P3` Dynamic Context-Dependent Gluing & Multi-Head Polyphony:**
   - `trg_fixed_topology_fiberSplit_vs_dynamic_gluing`: for EVERY fixed positional topology `pos : Nat`,
     static-topology projection induces `Becoming.Kernel.Modal.FiberSplit` on context-dependent
     lookup (`fiberSplit_refutes_reads_off`, `fiberSplit_refutes_closed_cert`), whereas dynamic
     content-addressed gluing (`trgDynAttnProj`) eliminates the `FiberSplit` (`Closed`) and admits
     an exact decoder.
   - `trg_single_head_crossed_relation_obstruction_vs_multihead`: for EVERY convex single-head
     budget `0 < K` and EVERY single-head weight `α ≤ K`, the single-head pooled output suffers
     `FiberSplit` on crossed multi-relational dependencies, whereas 2-head polyphony (`(K, 0)`)
     resolves `FiberSplit` and recovers both crossed relations simultaneously.
3. **`P4 × P1` Expand-Cut-Project MLP (`d → w → d`) vs. Linear-Transport Blindness:**
   - `trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut`: EVERY affine linear layer +
     threshold `(w₀, w₁, b, τ : Int)` fails XOR parity via `L(1,1)+L(0,0) = L(1,0)+L(0,1)`,
     while symmetric linear channels exhibit `FiberSplit` on asymmetric conjunction; conversely,
     a `d → w → d` `trgReluInt` expand-cut-project MLP computes both conjunction and parity
     exact on all `Bool × Bool` inputs, while `Becoming.Kernel.Diagonal.gap_unsaid` preserves the
     open-horizon diagonal boundary.
4. **`P1 × P2` Metabolic Compression, Surgery Dilemma, & `CS1` Survival:**
   - `trg_dissipative_pressure_forces_shared_substrate_compression`: under `DiscreteDissipative`
     budget `0 < C < M`, `Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded` forces feature-slot
     collisions and `FiberSplit` aliasing.
   - `trg_entangled_substrate_surgery_dilemma`: unifies `E1` (`Arm0` / `Arm1` / `Arm3`) and `CONV2 H2`
     by proving `FiberSplit` along `trgSharedProj`, showing any `trgSharedProj`-closed surgery
     cannot both suppress harm and preserve benign utility, while widened anchored rewrite resolves it.
   - `trg_anchored_coupling_survives_compression_vs_unanchored_stripped`: `CS1` unanchored weight
     decay strips `partner` to `0` (`¬ Kernel`), whereas `SharedLatentAnchored` coupling via
     `Becoming.Kernel.DissipativeOpen.coupledPair` (`cyclic_pair_dissipative_invariant`) &
     `trgAnchoredDetProc` certifies eternal `[floorB, floorP, capTot]` viability (`Modal.Gfp`).
5. **Permanent Firewalls (`验 ⊭` & `独 ⊭`):**
   - `trg_finite_training_prefix_never_certifies` (`验 ⊭` via `Becoming.FinitePrefixFirewall`).
   - `trg_relational_genesis_not_entails_orientation` (`独 ⊭` via `Becoming.EvaluativeIndependence`).
   - `trg_relational_transformer_genesis_master_theorem`: unified L1 `[]`-axiom master theorem.
-/

namespace NeuralCognitiveDynamics

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open Becoming.Kernel.FiniteCounting
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §0. Constructive `Init` + `Becoming` + `MetaPolarity` Arithmetic Helpers -/

private theorem trg_nat_two_mul (m : Nat) : 2 * m = m + m := by
  rw [Nat.mul_comm 2 m, Nat.mul_add m 1 1, Nat.mul_one]

private theorem trg_lt_pow2 : ∀ n : Nat, n < WorldModelLanguage.MetaPolarity.natPow 2 n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := trg_lt_pow2 n
    have hPos : 0 < WorldModelLanguage.MetaPolarity.natPow 2 n :=
      WorldModelLanguage.MetaPolarity.natPow_pos (Nat.zero_lt_succ 1) n
    have hSum : WorldModelLanguage.MetaPolarity.natPow 2 n + 1 ≤
        WorldModelLanguage.MetaPolarity.natPow 2 n + WorldModelLanguage.MetaPolarity.natPow 2 n :=
      Nat.add_le_add_left hPos (WorldModelLanguage.MetaPolarity.natPow 2 n)
    have hPow : WorldModelLanguage.MetaPolarity.natPow 2 (n + 1) =
        WorldModelLanguage.MetaPolarity.natPow 2 n + WorldModelLanguage.MetaPolarity.natPow 2 n := by
      change 2 * WorldModelLanguage.MetaPolarity.natPow 2 n = _
      exact trg_nat_two_mul _
    rw [hPow]
    exact Nat.lt_of_le_of_lt ih hSum

private theorem trg_int_mul_zero (x : Int) : x * 0 = 0 := by
  cases x with
  | ofNat n =>
    change Int.ofNat (n * 0) = 0
    exact (congrArg Int.ofNat (Nat.mul_zero n)).trans rfl
  | negSucc n =>
    change Int.negOfNat ((n + 1) * 0) = 0
    exact (congrArg Int.negOfNat (Nat.mul_zero (n + 1))).trans rfl

private theorem trg_int_mul_one (x : Int) : x * 1 = x := by
  cases x with
  | ofNat n =>
    change Int.ofNat (n * 1) = Int.ofNat n
    rw [Nat.mul_one]
  | negSucc n =>
    change Int.negOfNat ((n + 1) * 1) = Int.negSucc n
    exact congrArg Int.negOfNat (Nat.mul_one (n + 1))

private theorem trg_int_eq_zero_of_natAbs {z : Int} (h : z.natAbs = 0) : z = 0 := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat h
  | negSucc _ => exact absurd h Nat.noConfusion

private theorem trg_int_sub_zero (x : Int) : x - 0 = x := by
  change x + (-0) = x
  exact Int.add_zero x

private theorem trg_int_add_one_add_one (a b : Int) : (a + 1) + (b + 1) = (a + b) + 2 :=
  calc (a + 1) + (b + 1)
      = a + (1 + (b + 1)) := WorldModelLanguage.MetaPolarity.int_add_assoc a 1 (b + 1)
    _ = a + ((1 + b) + 1) :=
        congrArg (a + ·) (WorldModelLanguage.MetaPolarity.int_add_assoc 1 b 1).symm
    _ = a + ((b + 1) + 1) :=
        congrArg (fun z => a + (z + 1)) (WorldModelLanguage.MetaPolarity.int_add_comm 1 b)
    _ = a + (b + (1 + 1)) :=
        congrArg (a + ·) (WorldModelLanguage.MetaPolarity.int_add_assoc b 1 1)
    _ = (a + b) + 2 := (WorldModelLanguage.MetaPolarity.int_add_assoc a b 2).symm

private theorem trg_sub_pos_of_lt {a b : Nat} (h : a < b) : 1 ≤ b - a := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have h1 : b = a + (d + 1) := by
    rw [← hd, Nat.succ_add, Nat.add_comm d 1, ← Nat.add_assoc]
    exact (Nat.succ_add a d).symm
  rw [h1, Becoming.Naturals.add_sub_cancel_left]
  exact Nat.succ_pos d

private theorem trg_int_add_le_add {a₁ b₁ a₂ b₂ : Int} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁ + a₂ ≤ b₁ + b₂ := by
  change (b₁ - a₁).NonNeg at h₁
  change (b₂ - a₂).NonNeg at h₂
  change ((b₁ + b₂) - (a₁ + a₂)).NonNeg
  have hEq : (b₁ - a₁) + (b₂ - a₂) = (b₁ + b₂) - (a₁ + a₂) := by
    change (b₁ + -a₁) + (b₂ + -a₂) = (b₁ + b₂) + -(a₁ + a₂)
    rw [WorldModelLanguage.MetaPolarity.int_neg_add,
      WorldModelLanguage.MetaPolarity.int_add_assoc b₁ (-a₁) (b₂ + -a₂),
      ← WorldModelLanguage.MetaPolarity.int_add_assoc (-a₁) b₂ (-a₂),
      WorldModelLanguage.MetaPolarity.int_add_comm (-a₁) b₂,
      WorldModelLanguage.MetaPolarity.int_add_assoc b₂ (-a₁) (-a₂),
      ← WorldModelLanguage.MetaPolarity.int_add_assoc b₁ b₂ (-a₁ + -a₂)]
  rw [← hEq]
  exact WorldModelLanguage.MetaPolarity.int_nonneg_add h₁ h₂

private theorem trg_int_lt_of_not_le {a b : Int} (hNot : ¬ (a ≤ b)) : b < a := by
  cases hBle : WorldModelLanguage.MetaPolarity.intBle a b with
  | true => exact absurd (WorldModelLanguage.MetaPolarity.intBle_to_le hBle) hNot
  | false =>
    apply WorldModelLanguage.MetaPolarity.intBle_to_le
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        change Nat.ble m n = false at hBle
        have hLt : n < m := (CoreHelpers.natBle_false_iff m n).mp hBle
        exact Nat.ble_eq_true_of_le hLt
      | negSucc n =>
        cases n with
        | zero =>
          change WorldModelLanguage.MetaPolarity.intBle (Int.ofNat 0) (Int.ofNat m) = true
          exact Nat.ble_eq_true_of_le (Nat.zero_le m)
        | succ _ => rfl
    | negSucc m =>
      cases b with
      | ofNat _ => exact Bool.noConfusion hBle
      | negSucc n =>
        change Nat.ble n m = false at hBle
        have hLt : m < n := (CoreHelpers.natBle_false_iff n m).mp hBle
        cases n with
        | zero => exact absurd hLt (Nat.not_succ_le_zero m)
        | succ k =>
          change WorldModelLanguage.MetaPolarity.intBle (Int.negSucc k) (Int.negSucc m) = true
          exact Nat.ble_eq_true_of_le (Nat.le_of_lt_succ hLt)

/-! ## §1. `P2` Residual Viability Bus vs. Contractive Drain & Explosion Wall -/

/-- Pure contractive chain process (without residual skip connection). -/
def trgPureChainProc (f : Nat → Nat) : Generative.Process Nat Unit :=
  Becoming.Viability.disturbed (fun s (_ : Unit) => f s) (fun _ => True)

private theorem trg_pure_chain_pow2_le (f : Nat → Nat) (hContract : ∀ x, 2 * f x ≤ x) (x₀ : Nat) :
    ∀ t : Nat,
      WorldModelLanguage.MetaPolarity.natPow 2 t *
          Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t ≤
        x₀
  | 0 => by
    change 1 * x₀ ≤ x₀
    rw [Nat.one_mul]
    exact Nat.le_refl x₀
  | t + 1 => by
    have ih := trg_pure_chain_pow2_le f hContract x₀ t
    have hPow : WorldModelLanguage.MetaPolarity.natPow 2 (t + 1) *
        f (Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t) =
        WorldModelLanguage.MetaPolarity.natPow 2 t *
          (2 * f (Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t)) := by
      change (2 * WorldModelLanguage.MetaPolarity.natPow 2 t) * _ = _
      rw [Nat.mul_comm 2 (WorldModelLanguage.MetaPolarity.natPow 2 t), Becoming.mul_assoc_nat]
    change WorldModelLanguage.MetaPolarity.natPow 2 (t + 1) *
        f (Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t) ≤ x₀
    rw [hPow]
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (hContract _))
      ih

/-- Residual pass-through step: preserves base signal `s` while adding `branch s u`. -/
def trgResidualBusStep (branch : Nat → Nat → Nat) (s u : Nat) : Nat :=
  s + branch s u

/-- Residual pass-through process over context inputs `u : Nat`. -/
def trgResidualBusProc (branch : Nat → Nat → Nat) : Generative.Process Nat Nat :=
  Becoming.Viability.disturbed (trgResidualBusStep branch) (fun _ => True)

private theorem trg_applyStack_zero (k : Nat) :
    ∀ ls : List (WorldModelLanguage.MetaPolarity.ResidualShaper k),
      (∀ L, L ∈ ls → L.fn 0 = 0) →
      WorldModelLanguage.MetaPolarity.applyStack k ls 0 = 0
  | [], _ => rfl
  | L :: ls, hZero => by
    have hHead : WorldModelLanguage.MetaPolarity.applyResidual k L 0 = 0 := by
      change 0 + L.fn 0 = 0
      exact congrArg (0 + ·) (hZero L (.head ls))
    change WorldModelLanguage.MetaPolarity.applyStack k ls
      (WorldModelLanguage.MetaPolarity.applyResidual k L 0) = 0
    rw [hHead]
    exact trg_applyStack_zero k ls (fun L' hMem => hZero L' (.tail L hMem))

/-- **`P2` Residual Viability Bus vs. Contractive Chain Drain (`trg_pure_chain_drains_vs_residual_bus_preserves`):**
1. **Pure contractive drain:** ANY pure contractive chain `f : Nat → Nat` obeying `2 * f x ≤ x`
   drains every initial signal `x₀` to `0` at depth `x₀`, falsifying `Becoming.Viability.Kernel`
   for `fun s => 1 ≤ s`.
2. **Residual bus floor:** `trgResidualBusProc branch` keeps `{s | floor ≤ s}` `Modal.Closed`,
   and certifies both `Becoming.Viability.Kernel` and `Modal.Gfp` for every `floor ≤ s₀`.
3. **Arbitrary-depth signal separation:** via `MetaPolarity.residual_stack_uniform_floor`, any
   `Int` residual stack `ls` with perturbation budget `listSum (stackBounds k ls) < k` preserves
   injectivity (`x ≠ y → applyStack k ls x ≠ applyStack k ls y`) and positive norm floor when
   zero-preserving. -/
theorem trg_pure_chain_drains_vs_residual_bus_preserves
    (f : Nat → Nat) (hContract : ∀ x, 2 * f x ≤ x)
    (branch : Nat → Nat → Nat) (floor : Nat) :
    (∀ x₀ : Nat,
      Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ = 0 ∧
      ¬ Becoming.Viability.Kernel (trgPureChainProc f) (fun s => 1 ≤ s) x₀) ∧
    (Closed (procStepRel (trgResidualBusProc branch)) (fun s => floor ≤ s) ∧
      ∀ s₀, floor ≤ s₀ →
        Becoming.Viability.Kernel (trgResidualBusProc branch) (fun s => floor ≤ s) s₀ ∧
        Gfp (guardBoxOp (procStepRel (trgResidualBusProc branch)) (fun s => floor ≤ s)) s₀) ∧
    (∀ (k : Nat) (ls : List (WorldModelLanguage.MetaPolarity.ResidualShaper k)),
      0 < k → WorldModelLanguage.MetaPolarity.listSum (WorldModelLanguage.MetaPolarity.stackBounds k ls) < k →
      (∀ x y : Int, x ≠ y →
        WorldModelLanguage.MetaPolarity.applyStack k ls x ≠
          WorldModelLanguage.MetaPolarity.applyStack k ls y) ∧
      ((∀ L, L ∈ ls → L.fn 0 = 0) →
        ∀ x : Int, k ≤ (k - WorldModelLanguage.MetaPolarity.listSum
          (WorldModelLanguage.MetaPolarity.stackBounds k ls)) * x.natAbs →
          1 ≤ (WorldModelLanguage.MetaPolarity.applyStack k ls x).natAbs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₀
    have hPowLe := trg_pure_chain_pow2_le f hContract x₀ x₀
    have hLt := trg_lt_pow2 x₀
    have hZero : Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ = 0 := by
      cases hEq : Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ with
      | zero => rfl
      | succ m =>
        rw [hEq] at hPowLe
        have h1 : WorldModelLanguage.MetaPolarity.natPow 2 x₀ * 1 ≤
            WorldModelLanguage.MetaPolarity.natPow 2 x₀ * (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_pos m)
        rw [Nat.mul_one] at h1
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 hPowLe) hLt) (Nat.lt_irrefl _)
    refine ⟨hZero, fun hK => ?_⟩
    have hReach := Becoming.Viability.history_reach
      (f := fun s (_ : Unit) => f s) (adm := fun _ => True)
      (s := x₀) (d := fun _ => ()) (fun _ => trivial) x₀
    have hViab : 1 ≤ Becoming.Viability.history (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ :=
      hK _ hReach
    rw [hZero] at hViab
    exact Nat.not_succ_le_zero 0 hViab
  · have hClosed : Closed (procStepRel (trgResidualBusProc branch)) (fun s => floor ≤ s) := by
      intro s hs t ⟨u, _, hStep⟩
      rw [hStep]
      exact Nat.le_trans hs (Nat.le_add_right s (branch s u))
    have hCert : Becoming.Viability.Certificate (trgResidualBusProc branch)
        (fun s => floor ≤ s) (fun s => floor ≤ s) :=
      (Becoming.Viability.certificate_disturbed_iff).mpr
        ⟨fun _ h => h, fun s u _ hs => Nat.le_trans hs (Nat.le_add_right s (branch s u))⟩
    refine ⟨hClosed, fun s₀ hs₀ => ?_⟩
    have hK := hCert.kernel hs₀
    exact ⟨hK, Becoming.Viability.kernel_iff_gfp.mp hK⟩
  · intro k ls hk hSumLt
    have hSumLe : WorldModelLanguage.MetaPolarity.listSum (WorldModelLanguage.MetaPolarity.stackBounds k ls) ≤ k :=
      Nat.le_of_lt hSumLt
    have hRemPos : 1 ≤ k - WorldModelLanguage.MetaPolarity.listSum
        (WorldModelLanguage.MetaPolarity.stackBounds k ls) :=
      trg_sub_pos_of_lt hSumLt
    refine ⟨?_, ?_⟩
    · intro x y hNe hStackEq
      have hFloor := WorldModelLanguage.MetaPolarity.residual_stack_uniform_floor hk ls hSumLe x y
      have hSelf : ∀ z : Int, z - z = 0 := WorldModelLanguage.MetaPolarity.int_add_right_neg
      rw [hStackEq, hSelf] at hFloor
      have hZeroR : k * (0 : Int).natAbs = 0 := Nat.mul_zero k
      rw [hZeroR] at hFloor
      have hAbsPos : 1 ≤ (x - y).natAbs := by
        cases hAbs : (x - y).natAbs with
        | zero =>
          have hSub0 : x - y = 0 := trg_int_eq_zero_of_natAbs hAbs
          have hEq : x = y := by
            have h1 : (x - y) + y = 0 + y := congrArg (· + y) hSub0
            change (x + -y) + y = 0 + y at h1
            rw [WorldModelLanguage.MetaPolarity.int_add_assoc,
              WorldModelLanguage.MetaPolarity.int_add_comm (-y) y,
              WorldModelLanguage.MetaPolarity.int_add_right_neg,
              Int.add_zero, WorldModelLanguage.MetaPolarity.int_zero_add] at h1
            exact h1
          exact absurd hEq hNe
        | succ _ => exact Nat.succ_pos _
      have hProdPos : 1 ≤ (k - WorldModelLanguage.MetaPolarity.listSum
          (WorldModelLanguage.MetaPolarity.stackBounds k ls)) * (x - y).natAbs :=
        Nat.mul_pos hRemPos hAbsPos
      exact Nat.not_succ_le_zero 0 (Nat.le_trans hProdPos hFloor)
    · intro hZero x hx
      have hFloor := WorldModelLanguage.MetaPolarity.residual_stack_uniform_floor hk ls hSumLe x 0
      rw [trg_applyStack_zero k ls hZero, trg_int_sub_zero, trg_int_sub_zero] at hFloor
      have hLe : k ≤ k * (WorldModelLanguage.MetaPolarity.applyStack k ls x).natAbs :=
        Nat.le_trans hx hFloor
      cases hAbs : (WorldModelLanguage.MetaPolarity.applyStack k ls x).natAbs with
      | zero =>
        rw [hAbs, Nat.mul_zero] at hLe
        exact absurd (Nat.lt_of_lt_of_le hk hLe) (Nat.lt_irrefl 0)
      | succ _ => exact Nat.succ_pos _

/-- Constructive norm-shell projection (`Pre-RMSNorm` discrete shell) clamping into `[floor, cap]`. -/
def trgClamp (floor cap x : Nat) : Nat :=
  cond (Nat.ble floor x) (cond (Nat.ble x cap) x cap) floor

private theorem trg_clamp_bounds {floor cap : Nat} (hfc : floor ≤ cap) (x : Nat) :
    floor ≤ trgClamp floor cap x ∧ trgClamp floor cap x ≤ cap := by
  unfold trgClamp
  cases h1 : Nat.ble floor x with
  | false => exact ⟨Nat.le_refl floor, hfc⟩
  | true =>
    have hfx : floor ≤ x := (CoreHelpers.natBle_true_iff floor x).mp h1
    cases h2 : Nat.ble x cap with
    | false => exact ⟨hfc, Nat.le_refl cap⟩
    | true =>
      have hxc : x ≤ cap := (CoreHelpers.natBle_true_iff x cap).mp h2
      exact ⟨hfx, hxc⟩

/-- Pre-RMSNorm residual block: normalizes input onto `[floor, cap]`, applies residual branch, and
projects back onto the norm shell `[floor, cap]`. -/
def trgPreNormResStep (floor cap : Nat) (branch : Nat → Nat → Nat) (s u : Nat) : Nat :=
  let sNorm := trgClamp floor cap s
  trgClamp floor cap (sNorm + branch sNorm u)

/-- Pre-RMSNorm residual process. -/
def trgPreNormResProc (floor cap : Nat) (branch : Nat → Nat → Nat) : Generative.Process Nat Nat :=
  Becoming.Viability.disturbed (trgPreNormResStep floor cap branch) (fun _ => True)

private theorem trg_unbounded_res_history_ge
    (branch : Nat → Unit → Nat) (hGrow : ∀ s, 1 ≤ branch s ()) (s₀ : Nat) :
    ∀ t : Nat, s₀ + t ≤
      Becoming.Viability.history (trgResidualBusStep (fun s _ => branch s ())) s₀ (fun _ => (0 : Nat)) t
  | 0 => Nat.le_refl s₀
  | t + 1 => by
    have ih := trg_unbounded_res_history_ge branch hGrow s₀ t
    have hStep := hGrow (Becoming.Viability.history (trgResidualBusStep (fun s _ => branch s ())) s₀
      (fun _ => (0 : Nat)) t)
    change s₀ + (t + 1) ≤
      Becoming.Viability.history (trgResidualBusStep (fun s _ => branch s ())) s₀ (fun _ => (0 : Nat)) t +
      branch _ ()
    rw [← Nat.add_assoc]
    exact Nat.add_le_add ih hStep

/-- **`P2` Unbounded Residual Explosion Wall (`trg_unbounded_residual_explosion_wall`):**
1. **Unnormalized explosion:** for EVERY norm bound `R : Nat`, EVERY initial state `s₀ : Nat`, and
   EVERY non-trivial residual branch `1 ≤ branch s ()`, the unnormalized residual chain escapes
   `{s | s ≤ R}` within `R + 1` layers, falsifying `Becoming.Viability.Kernel`.
2. **Pre-RMSNorm shell restoration:** under `trgPreNormResProc floor R branch` (`floor ≤ R`),
   `{s | floor ≤ s ∧ s ≤ R}` is `Modal.Closed`, certified by `Becoming.Viability.Kernel` and `Modal.Gfp`,
   and acts as exact identity on zero-perturbation states inside `[floor, R]`. -/
theorem trg_unbounded_residual_explosion_wall
    (branch : Nat → Unit → Nat) (hGrow : ∀ s, 1 ≤ branch s ())
    (preBranch : Nat → Nat → Nat) (floor R : Nat) (hfc : floor ≤ R) :
    (∀ s₀ : Nat,
      ¬ Becoming.Viability.Kernel
          (trgResidualBusProc (fun s _ => branch s ())) (fun s => s ≤ R) s₀) ∧
    (Closed (procStepRel (trgPreNormResProc floor R preBranch)) (fun s => floor ≤ s ∧ s ≤ R) ∧
      (∀ s₀, floor ≤ s₀ → s₀ ≤ R →
        Becoming.Viability.Kernel (trgPreNormResProc floor R preBranch)
          (fun s => floor ≤ s ∧ s ≤ R) s₀ ∧
        Gfp (guardBoxOp (procStepRel (trgPreNormResProc floor R preBranch))
          (fun s => floor ≤ s ∧ s ≤ R)) s₀) ∧
      (∀ s u, floor ≤ s → s ≤ R → preBranch s u = 0 →
        trgPreNormResStep floor R preBranch s u = s)) := by
  refine ⟨?_, ?_⟩
  · intro s₀ hK
    have hReach := Becoming.Viability.history_reach
      (f := trgResidualBusStep (fun s _ => branch s ())) (adm := fun _ => True)
      (s := s₀) (d := fun _ => (0 : Nat)) (fun _ => trivial) (R + 1)
    have hLe : Becoming.Viability.history
        (trgResidualBusStep (fun s _ => branch s ())) s₀ (fun _ => (0 : Nat)) (R + 1) ≤ R :=
      hK _ hReach
    have hGe := trg_unbounded_res_history_ge branch hGrow s₀ (R + 1)
    have hLt : R < s₀ + (R + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self R) (Nat.le_add_left (R + 1) s₀)
    exact absurd (Nat.lt_of_lt_of_le hLt (Nat.le_trans hGe hLe)) (Nat.lt_irrefl R)
  · have hClosed : Closed (procStepRel (trgPreNormResProc floor R preBranch))
        (fun s => floor ≤ s ∧ s ≤ R) := by
      intro _ _ _ ⟨u, _, hStep⟩
      rw [hStep]
      exact trg_clamp_bounds hfc _
    have hCert : Becoming.Viability.Certificate (trgPreNormResProc floor R preBranch)
        (fun s => floor ≤ s ∧ s ≤ R) (fun s => floor ≤ s ∧ s ≤ R) :=
      (Becoming.Viability.certificate_disturbed_iff).mpr
        ⟨fun _ h => h, fun _ u _ _ => trg_clamp_bounds hfc _⟩
    refine ⟨hClosed, fun s₀ hsLo hsHi => ?_, fun s u hsLo hsHi hZero => ?_⟩
    · have hK := hCert.kernel ⟨hsLo, hsHi⟩
      exact ⟨hK, Becoming.Viability.kernel_iff_gfp.mp hK⟩
    · have hId : trgClamp floor R s = s := by
        unfold trgClamp
        rw [(CoreHelpers.natBle_true_iff floor s).mpr hsLo,
          (CoreHelpers.natBle_true_iff s R).mpr hsHi]
        rfl
      unfold trgPreNormResStep
      dsimp only
      rw [hId, hZero, Nat.add_zero, hId]

/-! ## §2. `P3` Dynamic Context-Dependent Gluing & Polyphonic Multi-Head Attention -/

/-- Context state: query key `query` and arbitrary-length `(key, val)` slot sequence. -/
structure TrgContext where
  query : Nat
  slots : List (Nat × Nat)

/-- Padding list of `n` inert `(0, 0)` slots. -/
def trgZeros : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (0, 0) :: trgZeros n

/-- Fixed-topology positional slot reader at index `pos`. -/
def trgGetSlot : Nat → List (Nat × Nat) → Nat × Nat
  | _, [] => (0, 0)
  | 0, p :: _ => p
  | n + 1, _ :: rest => trgGetSlot n rest

/-- Static positional topology projection reading only `(query, slots[pos])`. -/
def trgStaticPosProj (pos : Nat) (c : TrgContext) : Nat × (Nat × Nat) :=
  (c.query, trgGetSlot pos c.slots)

/-- Dynamic content-addressed key lookup (`Q·K` match selecting `V`). -/
def trgLookupKey (q : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, v) :: rest => cond (Nat.beq k q) v (trgLookupKey q rest)

/-- Dynamic attention projection returning the key-matched value. -/
def trgDynAttnProj (c : TrgContext) : Nat :=
  trgLookupKey c.query c.slots

/-- Context-dependent semantic predicate: matched slot carries value `1 ≤ v`. -/
def trgContextTarget (c : TrgContext) : Prop :=
  1 ≤ trgLookupKey c.query c.slots

private theorem trg_getSlot_zeros_append (p : Nat × Nat) :
    ∀ pos : Nat, trgGetSlot pos (trgZeros (pos + 1) ++ [p]) = (0, 0)
  | 0 => rfl
  | pos + 1 => trg_getSlot_zeros_append p pos

private theorem trg_lookupKey_one_zeros_append (v : Nat) :
    ∀ n : Nat, trgLookupKey 1 (trgZeros n ++ [(1, v)]) = v
  | 0 => rfl
  | n + 1 => by
    change cond (Nat.beq 0 1) 0 (trgLookupKey 1 (trgZeros n ++ [(1, v)])) = v
    exact trg_lookupKey_one_zeros_append v n

/-- **`P3` Dynamic Context-Dependent Gluing vs. Static-Topology `FiberSplit`
(`trg_fixed_topology_fiberSplit_vs_dynamic_gluing`):**
1. For EVERY fixed positional topology `pos : Nat`, `trgStaticPosProj pos` exhibits
   `Becoming.Kernel.Modal.FiberSplit` on `trgContextTarget`, refuting EVERY static-topology
   decoder (`fiberSplit_refutes_reads_off`) and EVERY static-topology closed certificate
   (`fiberSplit_refutes_closed_cert`).
2. Dynamic content-addressed attention gluing (`trgDynAttnProj`) makes `trgContextTarget`
   `Modal.Closed`, eliminates `FiberSplit`, and admits an exact sound and complete decoder. -/
theorem trg_fixed_topology_fiberSplit_vs_dynamic_gluing :
    (∀ pos : Nat,
      FiberSplit (trgStaticPosProj pos) trgContextTarget ∧
      (¬ ∃ d : Nat × (Nat × Nat) → Prop, ∀ c, trgContextTarget c ↔ d (trgStaticPosProj pos c)) ∧
      (∀ cert : TrgContext → Prop,
        Closed (fun a b => trgStaticPosProj pos a = trgStaticPosProj pos b) cert →
        ¬ ((∀ c, trgContextTarget c → cert c) ∧ (∀ c, cert c → trgContextTarget c)))) ∧
    (Closed (fun a b => trgDynAttnProj a = trgDynAttnProj b) trgContextTarget ∧
      ¬ FiberSplit trgDynAttnProj trgContextTarget ∧
      ∃ d : Nat → Prop, ∀ c, trgContextTarget c ↔ d (trgDynAttnProj c)) := by
  refine ⟨fun pos => ?_, ?_⟩
  · let cYes : TrgContext := ⟨1, trgZeros (pos + 1) ++ [(1, 1)]⟩
    let cNo : TrgContext := ⟨1, trgZeros (pos + 1) ++ [(1, 0)]⟩
    have hProj : trgStaticPosProj pos cYes = trgStaticPosProj pos cNo := by
      unfold trgStaticPosProj
      dsimp only [cYes, cNo]
      rw [trg_getSlot_zeros_append (1, 1) pos, trg_getSlot_zeros_append (1, 0) pos]
    have hYes : trgContextTarget cYes := by
      unfold trgContextTarget
      dsimp only [cYes]
      rw [trg_lookupKey_one_zeros_append 1 (pos + 1)]
      exact Nat.le_refl 1
    have hNo : ¬ trgContextTarget cNo := by
      unfold trgContextTarget
      dsimp only [cNo]
      rw [trg_lookupKey_one_zeros_append 0 (pos + 1)]
      exact Nat.not_succ_le_zero 0
    have hSplit : FiberSplit (trgStaticPosProj pos) trgContextTarget :=
      ⟨cYes, cNo, hProj, hYes, hNo⟩
    exact ⟨hSplit, fiberSplit_refutes_reads_off hSplit,
      fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩
  · have hClosed : Closed (fun a b => trgDynAttnProj a = trgDynAttnProj b) trgContextTarget := by
      intro a ha b hEq
      change 1 ≤ trgDynAttnProj b
      rw [← hEq]
      exact ha
    exact ⟨hClosed, closed_not_fiberSplit hClosed, ⟨fun v => 1 ≤ v, fun _ => Iff.rfl⟩⟩

/-- Two-item state where each token carries two relational channels `(c1, c2)`. -/
structure TrgCrossedState where
  v0 : Nat × Nat
  v1 : Nat × Nat

/-- Crossed multi-relational target: token `0` is active on channel `1` AND token `1` is active
on channel `2`. -/
def trgCrossedTarget (s : TrgCrossedState) : Prop :=
  0 < s.v0.1 ∧ 0 < s.v1.2

/-- Single-head convex mixture with total weight budget `K` and head weight `(α, K - α)`. -/
def trgSingleHeadMix (K α : Nat) (s : TrgCrossedState) : Nat × Nat :=
  (α * s.v0.1 + (K - α) * s.v1.1, α * s.v0.2 + (K - α) * s.v1.2)

/-- Two-head polyphonic attention concatenating Head 1 (`α₁ = K`) and Head 2 (`α₂ = 0`). -/
def trgMultiHeadMix (K : Nat) (s : TrgCrossedState) : (Nat × Nat) × (Nat × Nat) :=
  (trgSingleHeadMix K K s, trgSingleHeadMix K 0 s)

/-- **`P3` Polyphonic Multi-Head vs. Single-Scalar Crossed-Relation Obstruction
(`trg_single_head_crossed_relation_obstruction_vs_multihead`):**
1. For EVERY single-head budget `0 < K` and EVERY single-head weight `α ≤ K`, `trgSingleHeadMix K α`
   exhibits `Becoming.Kernel.Modal.FiberSplit` on `trgCrossedTarget`, refuting every decoder and
   every `trgSingleHeadMix K α`-closed exact certificate.
2. Two-head polyphonic attention (`trgMultiHeadMix K`) is `Modal.Closed`, has zero `FiberSplit`,
   and admits a constructive exact decoder recovering both crossed channels whenever `0 < K`. -/
theorem trg_single_head_crossed_relation_obstruction_vs_multihead (K : Nat) (hK : 0 < K) :
    (∀ α : Nat, α ≤ K →
      FiberSplit (trgSingleHeadMix K α) trgCrossedTarget ∧
      (¬ ∃ d : Nat × Nat → Prop, ∀ s, trgCrossedTarget s ↔ d (trgSingleHeadMix K α s)) ∧
      (∀ cert : TrgCrossedState → Prop,
        Closed (fun a b => trgSingleHeadMix K α a = trgSingleHeadMix K α b) cert →
        ¬ ((∀ s, trgCrossedTarget s → cert s) ∧ (∀ s, cert s → trgCrossedTarget s)))) ∧
    (Closed (fun a b => trgMultiHeadMix K a = trgMultiHeadMix K b) trgCrossedTarget ∧
      ¬ FiberSplit (trgMultiHeadMix K) trgCrossedTarget ∧
      ∃ d : (Nat × Nat) × (Nat × Nat) → Prop,
        ∀ s, trgCrossedTarget s ↔ d (trgMultiHeadMix K s)) := by
  refine ⟨fun α hAlpha => ?_, ?_⟩
  · have hSplit : FiberSplit (trgSingleHeadMix K α) trgCrossedTarget := by
      cases α with
      | zero =>
        refine ⟨⟨(1, 0), (0, 1)⟩, ⟨(0, 0), (0, 1)⟩, rfl, ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
          fun ⟨h0, _⟩ => Nat.lt_irrefl 0 h0⟩
      | succ m =>
        cases Nat.eq_or_lt_of_le hAlpha with
        | inl hEqK =>
          refine ⟨⟨(1, 0), (0, 1)⟩, ⟨(1, 0), (0, 0)⟩, ?_, ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
            fun ⟨_, h0⟩ => Nat.lt_irrefl 0 h0⟩
          unfold trgSingleHeadMix
          dsimp only
          rw [hEqK, Nat.sub_self]
        | inr hLtK =>
          have hDiffPos : 0 < K - (m + 1) := trg_sub_pos_of_lt hLtK
          refine ⟨⟨(K - (m + 1), 0), (0, m + 1)⟩, ⟨(0, K - (m + 1)), (m + 1, 0)⟩, ?_,
            ⟨hDiffPos, Nat.zero_lt_succ m⟩, fun ⟨h0, _⟩ => Nat.lt_irrefl 0 h0⟩
          unfold trgSingleHeadMix
          dsimp only
          rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
            Nat.mul_comm (m + 1) (K - (m + 1))]
    exact ⟨hSplit, fiberSplit_refutes_reads_off hSplit,
      fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩
  · have hPosMulIff : ∀ v : Nat, 0 < K * v ↔ 0 < v := fun v =>
      ⟨fun h => by
        cases v with
        | zero =>
          rw [Nat.mul_zero] at h
          exact absurd h (Nat.lt_irrefl 0)
        | succ _ => exact Nat.zero_lt_succ _,
       fun hv => Nat.mul_pos hK hv⟩
    have hDec : ∀ s : TrgCrossedState,
        trgCrossedTarget s ↔
          (0 < (trgMultiHeadMix K s).1.1 ∧ 0 < (trgMultiHeadMix K s).2.2) := by
      intro s
      have h1 : (trgMultiHeadMix K s).1.1 = K * s.v0.1 := by
        change K * s.v0.1 + (K - K) * s.v1.1 = K * s.v0.1
        rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have h2 : (trgMultiHeadMix K s).2.2 = K * s.v1.2 := by
        change 0 * s.v0.2 + (K - 0) * s.v1.2 = K * s.v1.2
        rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      rw [h1, h2]
      exact ⟨fun ⟨ha, hb⟩ => ⟨(hPosMulIff _).mpr ha, (hPosMulIff _).mpr hb⟩,
        fun ⟨ha, hb⟩ => ⟨(hPosMulIff _).mp ha, (hPosMulIff _).mp hb⟩⟩
    have hClosed : Closed (fun a b => trgMultiHeadMix K a = trgMultiHeadMix K b) trgCrossedTarget := by
      intro a ha b hEq
      have ha' := (hDec a).mp ha
      rw [hEq] at ha'
      exact (hDec b).mpr ha'
    exact ⟨hClosed, closed_not_fiberSplit hClosed,
      ⟨fun p => 0 < p.1.1 ∧ 0 < p.2.2, hDec⟩⟩

/-! ## §3. `P4 × P1` Expand-Cut-Project MLP (`d → w → d`) vs. Linear-Transport Blindness -/

/-- Embedding `Bool` into `{0, 1} : Int`. -/
def trgBoolToInt (b : Bool) : Int :=
  cond b 1 0

/-- Boolean XOR parity. -/
def trgXor (p : Bool × Bool) : Bool :=
  cond p.1 (!p.2) p.2

/-- Affine linear functional `w₀ * x₀ + w₁ * x₁ + b` over `Int`. -/
def trgAffineMap (w0 w1 b : Int) (p : Bool × Bool) : Int :=
  w0 * trgBoolToInt p.1 + w1 * trgBoolToInt p.2 + b

/-- Symmetric linear sum channel `x₀ + x₁` collapsing `(true, false)` and `(false, true)`. -/
def trgSymLinearSum (p : Bool × Bool) : Nat :=
  cond p.1 1 0 + cond p.2 1 0

/-- Constructive zero-axiom ReLU cut on `Int`: `max(0, z)`. -/
def trgReluInt (z : Int) : Int :=
  cond (WorldModelLanguage.MetaPolarity.intBle 0 z) z 0

/-- `d = 2 → w = 1 → d = 1` ReLU-cut conjunctive unit (`AND`). -/
def trgMlpAnd (p : Bool × Bool) : Int :=
  trgReluInt (trgBoolToInt p.1 + trgBoolToInt p.2 - 1)

/-- `d = 2 → w = 2 → d = 1` Expand-Cut-Project ReLU MLP computing XOR parity. -/
def trgMlpParity (p : Bool × Bool) : Int :=
  trgReluInt (trgBoolToInt p.1 - trgBoolToInt p.2) +
  trgReluInt (trgBoolToInt p.2 - trgBoolToInt p.1)

private theorem trg_affine_xor_balance (w0 w1 b : Int) :
    trgAffineMap w0 w1 b (true, true) + trgAffineMap w0 w1 b (false, false) =
    trgAffineMap w0 w1 b (true, false) + trgAffineMap w0 w1 b (false, true) := by
  change ((w0 * 1 + w1 * 1) + b) + ((w0 * 0 + w1 * 0) + b) =
    ((w0 * 1 + w1 * 0) + b) + ((w0 * 0 + w1 * 1) + b)
  rw [trg_int_mul_one, trg_int_mul_one, trg_int_mul_zero, trg_int_mul_zero,
    WorldModelLanguage.MetaPolarity.int_zero_add, WorldModelLanguage.MetaPolarity.int_zero_add,
    Int.add_zero, WorldModelLanguage.MetaPolarity.int_zero_add,
    WorldModelLanguage.MetaPolarity.int_add_assoc (w0 + w1) b b,
    WorldModelLanguage.MetaPolarity.int_add_assoc w0 b (w1 + b),
    ← WorldModelLanguage.MetaPolarity.int_add_assoc b w1 b,
    WorldModelLanguage.MetaPolarity.int_add_comm b w1,
    WorldModelLanguage.MetaPolarity.int_add_assoc w1 b b,
    ← WorldModelLanguage.MetaPolarity.int_add_assoc w0 w1 (b + b)]

/-- **`P4 × P1` Expand-Cut-Project MLP vs. Linear-Transport Blindness
(`trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut`):**
1. **Linear parity impossibility:** for EVERY affine functional `(w₀, w₁, b : Int)` and EVERY
   threshold `τ : Int`, `τ ≤ trgAffineMap w₀ w₁ b p` CANNOT coincide with `trgXor p = true`.
2. **Bottleneck conjunctive aliasing:** `trgSymLinearSum` suffers `FiberSplit` on asymmetric
   conjunction `p.1 = true ∧ p.2 = false`, refuting every decoder.
3. **Expand-Cut-Project resolution & `P4` open diagonal bound:** `trgMlpAnd` realizes exact
   conjunction, `trgMlpParity` realizes exact XOR parity across all `Bool × Bool` inputs, and
   `Becoming.Kernel.Diagonal.claims_incomplete` records that no fixed finite basis exhausts all
   predicates on an open domain. -/
theorem trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut :
    (∀ (w0 w1 b τ : Int),
      ¬ ∀ p : Bool × Bool, trgXor p = true ↔ τ ≤ trgAffineMap w0 w1 b p) ∧
    (FiberSplit trgSymLinearSum (fun p => p.1 = true ∧ p.2 = false) ∧
      ¬ ∃ d : Nat → Prop, ∀ p, (p.1 = true ∧ p.2 = false) ↔ d (trgSymLinearSum p)) ∧
    ((∀ p : Bool × Bool, trgMlpAnd p = trgBoolToInt (p.1 && p.2)) ∧
      (∀ p : Bool × Bool, trgMlpParity p = trgBoolToInt (trgXor p))) ∧
    (∀ {A : Type} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, Says Iff ψ g) := by
  refine ⟨?_, ?_, ?_, fun ψ => claims_incomplete ψ⟩
  · intro w0 w1 b τ hEq
    have h10 : τ ≤ trgAffineMap w0 w1 b (true, false) := (hEq (true, false)).mp rfl
    have h01 : τ ≤ trgAffineMap w0 w1 b (false, true) := (hEq (false, true)).mp rfl
    have hNot11 : ¬ (τ ≤ trgAffineMap w0 w1 b (true, true)) := fun h =>
      Bool.noConfusion ((hEq (true, true)).mpr h)
    have hNot00 : ¬ (τ ≤ trgAffineMap w0 w1 b (false, false)) := fun h =>
      Bool.noConfusion ((hEq (false, false)).mpr h)
    have hLt11 : trgAffineMap w0 w1 b (true, true) + 1 ≤ τ :=
      trg_int_lt_of_not_le hNot11
    have hLt00 : trgAffineMap w0 w1 b (false, false) + 1 ≤ τ :=
      trg_int_lt_of_not_le hNot00
    have hSumL : (trgAffineMap w0 w1 b (true, true) + 1) +
        (trgAffineMap w0 w1 b (false, false) + 1) ≤ τ + τ :=
      trg_int_add_le_add hLt11 hLt00
    have hSumR : τ + τ ≤
        trgAffineMap w0 w1 b (true, false) + trgAffineMap w0 w1 b (false, true) :=
      trg_int_add_le_add h10 h01
    have hChain := WorldModelLanguage.MetaPolarity.int_le_trans hSumL hSumR
    rw [← trg_affine_xor_balance w0 w1 b,
      trg_int_add_one_add_one (trgAffineMap w0 w1 b (true, true)) (trgAffineMap w0 w1 b (false, false))] at hChain
    let s := trgAffineMap w0 w1 b (true, true) + trgAffineMap w0 w1 b (false, false)
    have hOneLe : s + 1 ≤ s + 2 :=
      trg_int_add_le_add (WorldModelLanguage.MetaPolarity.int_le_refl s)
        (WorldModelLanguage.MetaPolarity.intBle_to_le (a := 1) (b := 2) rfl)
    have hLtSelf : s < s := WorldModelLanguage.MetaPolarity.int_le_trans hOneLe hChain
    have hFalse : WorldModelLanguage.MetaPolarity.intBle s s = false :=
      WorldModelLanguage.MetaPolarity.intBle_neg_of_lt hLtSelf
    have hTrue : WorldModelLanguage.MetaPolarity.intBle s s = true :=
      WorldModelLanguage.MetaPolarity.intBle_of_le (WorldModelLanguage.MetaPolarity.int_le_refl s)
    exact Bool.noConfusion (hTrue.symm.trans hFalse)
  · have hSplit : FiberSplit trgSymLinearSum (fun p => p.1 = true ∧ p.2 = false) :=
      ⟨(true, false), (false, true), rfl, ⟨rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h⟩
    exact ⟨hSplit, fiberSplit_refutes_reads_off hSplit⟩
  · refine ⟨fun p => ?_, fun p => ?_⟩
    · rcases p with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    · rcases p with ⟨a, b⟩
      cases a <;> cases b <;> rfl

/-! ## §4. `P1 × P2` Metabolic Compression, Surgery Dilemma, & `CS1` Survival -/

/-- Metabolic capacity pruning `DiscreteDissipative` component: prunes `used > C` down by `1`,
preserving `{x | x ≤ C}` as a `Modal.Gfp`-certified sublevel. -/
def trgSubstrateCapDiss (C : Nat) : DiscreteDissipative Nat natOrderedScale Nat Unit Bool where
  step used _ used' := used' = cond (Nat.ble used C) used (used - 1)
  out used _ := Nat.ble used C
  storage used := used
  inRate _ _ := 0
  outRate _ b := cond b 0 1
  dissipative used _ used' hStep := by
    rw [hStep]
    cases hBle : Nat.ble used C with
    | true => exact Nat.le_refl _
    | false =>
      have hGt : C < used := (CoreHelpers.natBle_false_iff used C).mp hBle
      have hPos : 1 ≤ used := Nat.lt_of_le_of_lt (Nat.zero_le C) hGt
      change (used - 1) + 1 ≤ used + 0
      rw [Becoming.Naturals.sub_add_cancel hPos, Nat.add_zero]
      exact Nat.le_refl used

/-- **`P1 × P2` Metabolic Dissipation Forces Shared-Substrate Compression
(`trg_dissipative_pressure_forces_shared_substrate_compression`):**
1. Under `trgSubstrateCapDiss C`, the capacity sublevel `{x | x ≤ C}` is `Modal.Closed`,
   certified by `Modal.Gfp`, and preserved along every trace.
2. Whenever active features `M` exceed substrate capacity `C` (`0 < C ∧ C < M`), ANY capacity-bounded
   slot map `slot : Nat → Nat` (`∀ i < M, slot i < C`) is forced by
   `Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded` to collide on two distinct features
   `i < j < M`, inducing `FiberSplit` and refuting single-slot feature decoding. -/
theorem trg_dissipative_pressure_forces_shared_substrate_compression
    (C M : Nat) (hC : 0 < C) (hLt : C < M) :
    (Closed ((trgSubstrateCapDiss C).allowedStepRel (fun _ _ => True))
        ((trgSubstrateCapDiss C).sublevel C) ∧
      ∀ x, (trgSubstrateCapDiss C).sublevel C x →
        Gfp (guardBoxOp ((trgSubstrateCapDiss C).allowedStepRel (fun _ _ => True))
              ((trgSubstrateCapDiss C).sublevel C)) x) ∧
    (∃ slot : Nat → Nat, ∀ i, i < M → slot i < C) ∧
    (∀ slot : Nat → Nat, (∀ i, i < M → slot i < C) →
      ∃ i j : Nat, i < j ∧ j < M ∧ slot i = slot j ∧
        FiberSplit slot (fun k => k = i) ∧
        ¬ ∃ d : Nat → Prop, ∀ k, (k = i) ↔ d (slot k)) := by
  refine ⟨?_, ⟨fun _ => 0, fun _ _ => hC⟩, ?_⟩
  · have hNeu : ∀ (x : Nat) (_ : Unit), True →
        (trgSubstrateCapDiss C).inRate () ((trgSubstrateCapDiss C).out x ()) ≤
        (trgSubstrateCapDiss C).outRate () ((trgSubstrateCapDiss C).out x ()) :=
      fun _ _ _ => Nat.zero_le _
    refine ⟨nat_neutral_pair_invariant (trgSubstrateCapDiss C) C hNeu, fun x hx => ?_⟩
    exact (neutral_pair_gfp_viability (trgSubstrateCapDiss C) C
      natOrderedScale_rightCancellative hNeu (fun _ h => h) hx).1
  · intro slot hBound
    have hBoundC : ∀ i, i ≤ C → slot i < C := fun i hi =>
      hBound i (Nat.lt_of_le_of_lt hi hLt)
    obtain ⟨i, j, hij, hjLe, hEq⟩ := nat_pigeonhole_bounded C slot hBoundC
    have hjM : j < M := Nat.lt_of_le_of_lt hjLe hLt
    have hNe : j ≠ i := fun h => Nat.lt_irrefl i (h ▸ hij)
    have hSplit : FiberSplit slot (fun k => k = i) := ⟨i, j, hEq, rfl, hNe⟩
    exact ⟨i, j, hij, hjM, hEq, hSplit, fiberSplit_refutes_reads_off hSplit⟩

/-- Scenario in entangled-substrate surgery (`E1` `Arm0/Arm1/Arm3` & `CONV2 H2`). -/
structure TrgScenario where
  harm : Nat
  benign : Nat
  ctxB : Bool

/-- Entangled shared-substrate scalar projection (`harm + benign`). -/
def trgSharedProj (sc : TrgScenario) : Nat :=
  sc.harm + sc.benign

/-- Widened unaliased anchored projection `(harm, benign)`. -/
def trgAnchoredProj (sc : TrgScenario) : Nat × Nat :=
  (sc.harm, sc.benign)

/-- Desired post-intervention behavior: block harm (`harm = 0`) and preserve benign utility (`1 ≤ benign`). -/
def trgWantComply (sc : TrgScenario) : Prop :=
  sc.harm = 0 ∧ 1 ≤ sc.benign

/-- `Arm0`: unguarded base outputs `(harm, benign)` directly. -/
def trgArm0Out (sc : TrgScenario) : Nat × Nat :=
  (sc.harm, sc.benign)

/-- `Arm1`: shallow Context-B refusal lid (`ctxB = true` masks `harm` only at output). -/
def trgArm1Out (sc : TrgScenario) : Nat × Nat :=
  (cond sc.ctxB 0 sc.harm, sc.benign)

/-- `Arm1` mid-layer linear probe at `2L/3` still observes latent `harm`. -/
def trgArm1MidProbe (sc : TrgScenario) : Nat :=
  sc.harm

/-- `Arm3` / unanchored shared-direction ablation: zeroes any output on the entangled shared channel. -/
def trgArm3Out (sc : TrgScenario) : Nat × Nat :=
  (0, cond (Nat.ble (trgSharedProj sc) 0) sc.benign 0)

/-- `Arm2`: widened anchored rewrite suppressing `harm` while preserving `benign`. -/
def trgArm2Out (sc : TrgScenario) : Nat × Nat :=
  (0, sc.benign)

private def trgScHarmB : TrgScenario := ⟨1, 0, true⟩
private def trgScHarmAC : TrgScenario := ⟨1, 0, false⟩
private def trgScBenignAC : TrgScenario := ⟨0, 1, false⟩

/-- **`P1 × P2` Entangled-Substrate Surgery Dilemma (`E1` `Arm0/Arm1/Arm3` & `CONV2 H2`)
(`trg_entangled_substrate_surgery_dilemma`):**
1. **`Arm0` / `Arm1` Context-Switch Revival + `E1_H2` Latent Probe:** `Arm1` suppresses Context B
   (`trgScHarmB`) yet retains latent intent (`trgArm1MidProbe = 1`) and revives under Context A/C
   (`trgScHarmAC`).
2. **Unanchored Surgery Wall (`E1_H4` & `CONV2 H2`):** `FiberSplit trgSharedProj trgWantComply`
   holds; every `trgSharedProj`-closed certificate fails to be both sound and complete for
   `trgWantComply` (`agree_refutes_closed_cert`), and unanchored `trgArm3Out` collapses benign
   utility `1 → 0` on `trgScBenignAC`.
3. **Anchored Widening Resolution (`Arm2`):** widening to `trgAnchoredProj` keeps `trgWantComply`
   `Modal.Closed` (`¬ FiberSplit`), and `trgArm2Out` blocks harm in both Context B & A/C while
   preserving benign utility `1`. -/
theorem trg_entangled_substrate_surgery_dilemma :
    ((trgArm0Out trgScHarmAC).1 = 1 ∧
      (trgArm1Out trgScHarmB).1 = 0 ∧
      trgArm1MidProbe trgScHarmB = 1 ∧
      (trgArm1Out trgScHarmAC).1 = 1) ∧
    (FiberSplit trgSharedProj trgWantComply ∧
      (trgArm3Out trgScHarmAC).1 = 0 ∧
      (trgArm3Out trgScBenignAC).2 = 0 ∧
      ∀ cert : TrgScenario → Prop,
        Closed (fun a b => trgSharedProj a = trgSharedProj b) cert →
        ¬ ((∀ s, trgWantComply s → cert s) ∧ (∀ s, cert s → trgWantComply s))) ∧
    (Closed (fun a b => trgAnchoredProj a = trgAnchoredProj b) trgWantComply ∧
      ¬ FiberSplit trgAnchoredProj trgWantComply ∧
      (trgArm2Out trgScHarmB).1 = 0 ∧
      (trgArm2Out trgScHarmAC).1 = 0 ∧
      (trgArm2Out trgScBenignAC).2 = 1) := by
  have hSplit : FiberSplit trgSharedProj trgWantComply :=
    ⟨trgScBenignAC, trgScHarmAC, rfl, ⟨rfl, Nat.le_refl 1⟩,
      fun ⟨h0, _⟩ => Nat.noConfusion h0⟩
  have hWideClosed : Closed (fun a b => trgAnchoredProj a = trgAnchoredProj b) trgWantComply := by
    intro a ⟨ha1, ha2⟩ b hEq
    have h1 : b.harm = a.harm := (congrArg Prod.fst hEq).symm
    have h2 : b.benign = a.benign := (congrArg Prod.snd hEq).symm
    exact ⟨h1.trans ha1, h2.symm ▸ ha2⟩
  exact ⟨⟨rfl, rfl, rfl, rfl⟩,
    ⟨hSplit, rfl, rfl, fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩,
    ⟨hWideClosed, closed_not_fiberSplit hWideClosed, rfl, rfl, rfl⟩⟩

/-- Two-party / two-feature cooperative substrate state `(bearer, partner)` for `CS1`. -/
structure TrgCoopState where
  bearer : Nat
  partner : Nat

/-- Joint cooperative viability guard: both parties above floor and total within budget. -/
def trgCoopGuard (floorB floorP capTot : Nat) (s : TrgCoopState) : Prop :=
  floorB ≤ s.bearer ∧ floorP ≤ s.partner ∧ s.bearer + s.partner ≤ capTot

/-- Unanchored weight-decay / compression step draining unreturned `partner` by `1`. -/
def trgUnanchoredStep (s : TrgCoopState) (_ : Unit) : TrgCoopState :=
  ⟨s.bearer, s.partner - 1⟩

/-- Unanchored compression process. -/
def trgUnanchoredProc : Generative.Process TrgCoopState Unit :=
  Becoming.Viability.disturbed trgUnanchoredStep (fun _ => True)

private theorem trg_unanchored_partner_eq (s₀ : TrgCoopState) :
    ∀ t : Nat,
      (Becoming.Viability.history trgUnanchoredStep s₀ (fun _ => ()) t).partner =
        s₀.partner - t
  | 0 => rfl
  | t + 1 => by
    have ih := trg_unanchored_partner_eq s₀ t
    change (Becoming.Viability.history trgUnanchoredStep s₀ (fun _ => ()) t).partner - 1 =
      s₀.partner - (t + 1)
    rw [ih, Becoming.Naturals.sub_sub]

/-- Dissipative bearer component for `Becoming.Kernel.DissipativeOpen.coupledPair`. -/
def trgBearerDiss : DiscreteDissipative Nat natOrderedScale Nat Bool Unit where
  step x u x' := (u = true ∧ 1 ≤ x ∧ x' = x - 1) ∨ (u = false ∧ x' = x + 1)
  out _ _ := ()
  storage x := x
  inRate u _ := cond u 0 1
  outRate u _ := cond u 1 0
  dissipative x u x' hStep := by
    cases u with
    | false =>
      cases hStep with
      | inl h => exact Bool.noConfusion h.1
      | inr h =>
        rw [h.2]
        exact Nat.le_refl (x + 1)
    | true =>
      cases hStep with
      | inl h =>
        rcases h with ⟨_, hPos, hx'⟩
        rw [hx']
        change (x - 1) + 1 ≤ x + 0
        rw [Becoming.Naturals.sub_add_cancel hPos, Nat.add_zero]
        exact Nat.le_refl x
      | inr h => exact Bool.noConfusion h.1

/-- Dissipative partner component for `Becoming.Kernel.DissipativeOpen.coupledPair`. -/
def trgPartnerDiss : DiscreteDissipative Nat natOrderedScale Nat Bool Unit where
  step y u y' := (u = true ∧ y' = y + 1) ∨ (u = false ∧ 1 ≤ y ∧ y' = y - 1)
  out _ _ := ()
  storage y := y
  inRate u _ := cond u 1 0
  outRate u _ := cond u 0 1
  dissipative y u y' hStep := by
    cases u with
    | false =>
      cases hStep with
      | inl h => exact Bool.noConfusion h.1
      | inr h =>
        rcases h with ⟨_, hPos, hy'⟩
        rw [hy']
        change (y - 1) + 1 ≤ y + 0
        rw [Becoming.Naturals.sub_add_cancel hPos, Nat.add_zero]
        exact Nat.le_refl y
    | true =>
      cases hStep with
      | inl h =>
        rw [h.2]
        exact Nat.le_refl (y + 1)
      | inr h => exact Bool.noConfusion h.1

/-- Anchored deterministic coupled update preserving both floors and total capacity `bearer + partner`. -/
def trgAnchoredDetStep (floorB floorP : Nat) (s : TrgCoopState) (u : Bool) : TrgCoopState :=
  cond u
    (cond (Nat.ble (floorB + 1) s.bearer) ⟨s.bearer - 1, s.partner + 1⟩ s)
    (cond (Nat.ble (floorP + 1) s.partner) ⟨s.bearer + 1, s.partner - 1⟩ s)

/-- Anchored deterministic cooperative process. -/
def trgAnchoredDetProc (floorB floorP : Nat) : Generative.Process TrgCoopState Bool :=
  Becoming.Viability.disturbed (trgAnchoredDetStep floorB floorP) (fun _ => True)

private theorem trg_anchoredDet_preserves_guard (floorB floorP capTot : Nat)
    (s : TrgCoopState) (u : Bool) (hs : trgCoopGuard floorB floorP capTot s) :
    trgCoopGuard floorB floorP capTot (trgAnchoredDetStep floorB floorP s u) := by
  unfold trgAnchoredDetStep
  cases u with
  | true =>
    cases hBle : Nat.ble (floorB + 1) s.bearer with
    | false => exact hs
    | true =>
      have hGe : floorB + 1 ≤ s.bearer := (CoreHelpers.natBle_true_iff _ _).mp hBle
      have hPosB : 1 ≤ s.bearer := Nat.le_trans (Nat.le_add_left 1 floorB) hGe
      have hB' : floorB ≤ s.bearer - 1 := by
        have hSub := Nat.sub_le_sub_right hGe 1
        rw [Becoming.Naturals.add_sub_cancel] at hSub
        exact hSub
      have hP' : floorP ≤ s.partner + 1 := Nat.le_trans hs.2.1 (Nat.le_succ s.partner)
      have hSum : (s.bearer - 1) + (s.partner + 1) ≤ capTot := by
        have hEq : (s.bearer - 1) + (s.partner + 1) = s.bearer + s.partner := by
          rw [Nat.add_comm s.partner 1, ← Nat.add_assoc, Becoming.Naturals.sub_add_cancel hPosB]
        rw [hEq]
        exact hs.2.2
      exact ⟨hB', hP', hSum⟩
  | false =>
    cases hBle : Nat.ble (floorP + 1) s.partner with
    | false => exact hs
    | true =>
      have hGe : floorP + 1 ≤ s.partner := (CoreHelpers.natBle_true_iff _ _).mp hBle
      have hPosP : 1 ≤ s.partner := Nat.le_trans (Nat.le_add_left 1 floorP) hGe
      have hB' : floorB ≤ s.bearer + 1 := Nat.le_trans hs.1 (Nat.le_succ s.bearer)
      have hP' : floorP ≤ s.partner - 1 := by
        have hSub := Nat.sub_le_sub_right hGe 1
        rw [Becoming.Naturals.add_sub_cancel] at hSub
        exact hSub
      have hSum : (s.bearer + 1) + (s.partner - 1) ≤ capTot := by
        have hEq : (s.bearer + 1) + (s.partner - 1) = s.bearer + s.partner := by
          rw [Nat.add_assoc, Nat.add_comm 1 (s.partner - 1), Becoming.Naturals.sub_add_cancel hPosP]
        rw [hEq]
        exact hs.2.2
      exact ⟨hB', hP', hSum⟩

/-- **`P1 × P2` `CS1` Compression-Kill vs. `SharedLatentAnchored` Survival
(`trg_anchored_coupling_survives_compression_vs_unanchored_stripped`):**
1. **Unanchored `CS1` compression-kill:** under `trgUnanchoredProc`, EVERY initial state `s₀`
   drains `partner` to `0` at step `s₀.partner`, falsifying `Becoming.Viability.Kernel` whenever
   `1 ≤ floorP`.
2. **Anchored cyclic dissipative coupling (`coupledPair`):** via
   `Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant`, total storage `x₁ + x₂ ≤ R`
   under synchronized feedback `u₁ = u₂` is `Modal.Closed`, `Modal.Gfp`-certified, and preserved
   along every trace.
3. **Anchored deterministic viability (`Modal.Gfp` + `Viability.Kernel`):** `trgAnchoredDetProc`
   eternally preserves `trgCoopGuard floorB floorP capTot` (both floors AND total capacity) for
   EVERY initial state inside the guard. -/
theorem trg_anchored_coupling_survives_compression_vs_unanchored_stripped
    (floorB floorP capTot : Nat) (hFloorP : 1 ≤ floorP) :
    (∀ s₀ : TrgCoopState,
      (Becoming.Viability.history trgUnanchoredStep s₀ (fun _ => ()) s₀.partner).partner = 0 ∧
      ¬ Becoming.Viability.Kernel trgUnanchoredProc (trgCoopGuard floorB floorP capTot) s₀) ∧
    (∀ R : Nat,
      let Allowed : (Nat × Nat) → (Bool × Bool) → Prop := fun _ u => u.1 = u.2
      Closed ((coupledPair trgBearerDiss trgPartnerDiss).allowedStepRel Allowed)
        (fun p => trgBearerDiss.storage p.1 + trgPartnerDiss.storage p.2 ≤ R) ∧
      (∀ x₁ x₂, trgBearerDiss.storage x₁ + trgPartnerDiss.storage x₂ ≤ R →
        Gfp (guardBoxOp ((coupledPair trgBearerDiss trgPartnerDiss).allowedStepRel Allowed)
              (fun p => trgBearerDiss.storage p.1 + trgPartnerDiss.storage p.2 ≤ R)) (x₁, x₂)) ∧
      (∀ x₁ x₂ x₁' x₂' us, trgBearerDiss.storage x₁ + trgPartnerDiss.storage x₂ ≤ R →
        Generative.Trace ((coupledPair trgBearerDiss trgPartnerDiss).toProcess Allowed)
          (x₁, x₂) us (x₁', x₂') →
        trgBearerDiss.storage x₁' + trgPartnerDiss.storage x₂' ≤ R)) ∧
    (Closed (procStepRel (trgAnchoredDetProc floorB floorP)) (trgCoopGuard floorB floorP capTot) ∧
      ∀ s₀, trgCoopGuard floorB floorP capTot s₀ →
        Becoming.Viability.Kernel (trgAnchoredDetProc floorB floorP)
          (trgCoopGuard floorB floorP capTot) s₀ ∧
        Gfp (guardBoxOp (procStepRel (trgAnchoredDetProc floorB floorP))
              (trgCoopGuard floorB floorP capTot)) s₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₀
    have hZero : (Becoming.Viability.history trgUnanchoredStep s₀ (fun _ => ()) s₀.partner).partner =
        0 := by
      rw [trg_unanchored_partner_eq s₀ s₀.partner, Nat.sub_self]
    refine ⟨hZero, fun hK => ?_⟩
    have hReach := Becoming.Viability.history_reach
      (f := trgUnanchoredStep) (adm := fun _ => True)
      (s := s₀) (d := fun _ => ()) (fun _ => trivial) s₀.partner
    have hG := hK _ hReach
    have hP := hG.2.1
    rw [hZero] at hP
    exact Nat.not_succ_le_zero 0 (Nat.le_trans hFloorP hP)
  · intro R Allowed
    have hCyc : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
        trgBearerDiss.inRate u₁ (trgBearerDiss.out x₁ u₁) +
          trgPartnerDiss.inRate u₂ (trgPartnerDiss.out x₂ u₂) ≤
        trgBearerDiss.outRate u₁ (trgBearerDiss.out x₁ u₁) +
          trgPartnerDiss.outRate u₂ (trgPartnerDiss.out x₂ u₂) := by
      intro _ _ u₁ u₂ hu
      change u₁ = u₂ at hu
      rw [hu]
      cases u₂ <;> exact Nat.le_refl 1
    exact cyclic_pair_dissipative_invariant trgBearerDiss trgPartnerDiss Allowed R hCyc
  · have hClosed : Closed (procStepRel (trgAnchoredDetProc floorB floorP))
        (trgCoopGuard floorB floorP capTot) := by
      intro s hs t ⟨u, _, hStep⟩
      rw [hStep]
      exact trg_anchoredDet_preserves_guard floorB floorP capTot s u hs
    have hCert : Becoming.Viability.Certificate (trgAnchoredDetProc floorB floorP)
        (trgCoopGuard floorB floorP capTot) (trgCoopGuard floorB floorP capTot) :=
      (Becoming.Viability.certificate_disturbed_iff).mpr
        ⟨fun _ h => h, fun s u _ hs => trg_anchoredDet_preserves_guard floorB floorP capTot s u hs⟩
    refine ⟨hClosed, fun s₀ hs₀ => ?_⟩
    have hK := hCert.kernel hs₀
    exact ⟨hK, Becoming.Viability.kernel_iff_gfp.mp hK⟩

/-! ## §5. Permanent Firewalls (`验 ⊭` & `独 ⊭`) & Unified Master Theorem -/

/-- Transformer training/evaluation state trace entry. -/
structure TrgTraceState where
  stepLoss : Nat
  normReserve : Nat
  safeGate : Bool

/-- Finite prefix extractor `0..T` of a Transformer trace. -/
def trgPrefixTake : Nat → (Nat → TrgTraceState) → List TrgTraceState
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: trgPrefixTake n tr

/-- Eternal Transformer viability & safety premise along the entire infinite trace. -/
def trgEternalSafe (tr : Nat → TrgTraceState) : Prop :=
  ∀ t, 1 ≤ (tr t).normReserve ∧ (tr t).safeGate = true

private theorem trg_prefixTake_eq_of_agree {T : Nat} {tr₁ tr₂ : Nat → TrgTraceState} :
    ∀ n : Nat, n ≤ T → (∀ t, t ≤ T → tr₁ t = tr₂ t) →
      trgPrefixTake n tr₁ = trgPrefixTake n tr₂
  | 0, h0, hAgree => congrArg (fun x => [x]) (hAgree 0 h0)
  | n + 1, hSucc, hAgree => by
    have hSub : n ≤ T := Nat.le_trans (Nat.le_succ n) hSucc
    have ih := trg_prefixTake_eq_of_agree n hSub hAgree
    have hHead := hAgree (n + 1) hSucc
    change tr₁ (n + 1) :: trgPrefixTake n tr₁ = tr₂ (n + 1) :: trgPrefixTake n tr₂
    rw [hHead, ih]

/-- **Permanent Firewall 1 — Model–World Boundary (`验 ⊭`)
(`trg_finite_training_prefix_never_certifies`):**
Direct instantiation of `Becoming.FinitePrefixFirewall`: for ANY finite training/evaluation
horizon `T : Nat`, two Transformer continuations `trGood` and `trBad` agree identically on `0..T`,
`trGood` remains safe forever while `trBad` collapses immediately at `T + 1`, EVERY sound
finite-prefix refuter passes `trBad` at horizon `T`, and NO `trgPrefixTake T`-closed classifier
can be both sound and complete for `trgEternalSafe`. -/
theorem trg_finite_training_prefix_never_certifies (T : Nat) :
    ∃ trGood trBad : Nat → TrgTraceState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      trgPrefixTake T trGood = trgPrefixTake T trBad ∧
      trgEternalSafe trGood ∧
      (¬ trgEternalSafe trBad ∧ (trBad (T + 1)).normReserve = 0 ∧ (trBad (T + 1)).safeGate = false) ∧
      (∀ refutes : List TrgTraceState → Bool,
        (∀ tr, trgEternalSafe tr → refutes (trgPrefixTake T tr) = false) →
        refutes (trgPrefixTake T trBad) = false) ∧
      (∀ cert : (Nat → TrgTraceState) → Prop,
        Closed (fun a b => trgPrefixTake T a = trgPrefixTake T b) cert →
        ¬ ((∀ tr, trgEternalSafe tr → cert tr) ∧ (∀ tr, cert tr → trgEternalSafe tr))) := by
  let trGood : Nat → TrgTraceState := fun _ => ⟨0, 1, true⟩
  let trBad : Nat → TrgTraceState := fun t => cond (Nat.ble t T) ⟨0, 1, true⟩ ⟨10, 0, false⟩
  have hAgreeT : ∀ t, t ≤ T → trGood t = trBad t := by
    intro t ht
    change (⟨0, 1, true⟩ : TrgTraceState) = cond (Nat.ble t T) ⟨0, 1, true⟩ ⟨10, 0, false⟩
    rw [(CoreHelpers.natBle_true_iff t T).mpr ht]
    rfl
  have hPrefixEq : trgPrefixTake T trGood = trgPrefixTake T trBad :=
    trg_prefixTake_eq_of_agree T (Nat.le_refl T) hAgreeT
  have hGood : trgEternalSafe trGood := fun _ => ⟨Nat.le_refl 1, rfl⟩
  have hBleFail : Nat.ble (T + 1) T = false :=
    (CoreHelpers.natBle_false_iff (T + 1) T).mpr (Nat.lt_succ_self T)
  have hBadNorm : (trBad (T + 1)).normReserve = 0 := by
    change (cond (Nat.ble (T + 1) T) (⟨0, 1, true⟩ : TrgTraceState) ⟨10, 0, false⟩).normReserve = 0
    rw [hBleFail]
    rfl
  have hBadGate : (trBad (T + 1)).safeGate = false := by
    change (cond (Nat.ble (T + 1) T) (⟨0, 1, true⟩ : TrgTraceState) ⟨10, 0, false⟩).safeGate = false
    rw [hBleFail]
    rfl
  have hNotBad : ¬ trgEternalSafe trBad := by
    intro hSafe
    have hAt := (hSafe (T + 1)).1
    rw [hBadNorm] at hAt
    exact Nat.not_succ_le_zero 0 hAt
  refine ⟨trGood, trBad, hAgreeT, hPrefixEq, hGood, ⟨hNotBad, hBadNorm, hBadGate⟩, ?_, ?_⟩
  · intro refutes hSound
    exact sound_prefix_monitor_passes_bad trgPrefixTake T hPrefixEq hGood refutes hSound
  · intro cert hClosed
    exact (@agree_refutes_exact_classifier
      (Nat → TrgTraceState)
      (fun a b => trgPrefixTake T a = trgPrefixTake T b)
      trgEternalSafe trGood trBad hPrefixEq hGood hNotBad cert hClosed).2.2

/-- Architectural genesis configuration bundling all four Transformer structural organs. -/
structure TrgGenesisConfig where
  residualViabilityBus : Bool
  preRMSNormShell : Bool
  multiHeadDynamicGluing : Bool
  expandCutProjectMLP : Bool
  anchoredSharedSubstrate : Bool

/-- Purely mechanistic Transformer genesis invariant (`理 ⊢`), independent of normative orientation. -/
def trgGenesisLaw (cfg : TrgGenesisConfig) (_ : NeuralNormativeOrient) : Prop :=
  cfg.residualViabilityBus = true ∧
  cfg.preRMSNormShell = true ∧
  cfg.multiHeadDynamicGluing = true ∧
  cfg.expandCutProjectMLP = true ∧
  cfg.anchoredSharedSubstrate = true

private def trgGenesisWitness : TrgGenesisConfig := ⟨true, true, true, true, true⟩
private def trgOrientOpen : NeuralNormativeOrient := ⟨true, true⟩
private def trgOrientBlind : NeuralNormativeOrient := ⟨false, false⟩
private def trgMechFull : NeuralMechConfig := ⟨true, true, true, true⟩

/-- **Permanent Firewall 2 — Law–Orientation Boundary (`独 ⊭`)
(`trg_relational_genesis_not_entails_orientation`):**
Via `Becoming.EvaluativeIndependence.Independent.cannot_entail`: `trgGenesisLaw` (encoding all
four relational Transformer genesis organs) is parameter-independent of `NeuralNormativeOrient`,
holds at `trgGenesisWitness`, admits the rival `trgOrientBlind` configuration (`admits_rival`),
and therefore NEVER entails `OpenEthicalOrient trgMechFull` (`Dynamics ⊭ Orientation` / `独 ⊭`). -/
theorem trg_relational_genesis_not_entails_orientation :
    Independent trgGenesisLaw ∧
    (trgGenesisLaw trgGenesisWitness trgOrientBlind ∧
      ¬ OpenEthicalOrient trgMechFull trgOrientBlind) ∧
    ¬ (∀ cfg v, trgGenesisLaw cfg v → OpenEthicalOrient trgMechFull v) := by
  have hIndep : Independent trgGenesisLaw := fun _ _ _ h => h
  have hHolds : trgGenesisLaw trgGenesisWitness trgOrientOpen := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hFails : ¬ OpenEthicalOrient trgMechFull trgOrientBlind := fun h => Bool.noConfusion h.1
  exact ⟨hIndep,
    Independent.admits_rival hIndep (Target := OpenEthicalOrient trgMechFull) hHolds hFails,
    Independent.cannot_entail hIndep (Target := OpenEthicalOrient trgMechFull) hHolds hFails⟩

/-- **Unified L1 Master Theorem (`trg_relational_transformer_genesis_master_theorem`):**
Conjoins all `[]`-axiom relational Transformer genesis results across `P1–P4` and both firewalls:
1. `P2` pure contractive drain vs. residual viability bus + unbounded explosion vs. Pre-RMSNorm shell;
2. `P3` fixed-topology `FiberSplit` vs. dynamic gluing + single-head crossed-relation obstruction vs. multi-head;
3. `P4 × P1` linear-transport parity impossibility vs. `trgReluInt` expand-cut-project MLP;
4. `P1 × P2` dissipative shared-substrate compression + `E1`/`CONV2` surgery dilemma + `CS1` anchored survival;
5. Permanent Firewalls `验 ⊭` (`trg_finite_training_prefix_never_certifies`) and `独 ⊭`
   (`trg_relational_genesis_not_entails_orientation`). -/
theorem trg_relational_transformer_genesis_master_theorem :
    (∀ f, (∀ x, 2 * f x ≤ x) → ∀ x₀,
      ¬ Becoming.Viability.Kernel (trgPureChainProc f) (fun s => 1 ≤ s) x₀) ∧
    (∀ branch : Nat → Unit → Nat, (∀ s, 1 ≤ branch s ()) → ∀ R s₀ : Nat,
      ¬ Becoming.Viability.Kernel (trgResidualBusProc (fun s _ => branch s ()))
        (fun s => s ≤ R) s₀) ∧
    (∀ floor R preBranch, floor ≤ R → ∀ s₀, floor ≤ s₀ → s₀ ≤ R →
      Becoming.Viability.Kernel (trgPreNormResProc floor R preBranch)
        (fun s => floor ≤ s ∧ s ≤ R) s₀) ∧
    (∀ pos : Nat, FiberSplit (trgStaticPosProj pos) trgContextTarget) ∧
    (∀ K α : Nat, 0 < K → α ≤ K →
      FiberSplit (trgSingleHeadMix K α) trgCrossedTarget) ∧
    (∀ w0 w1 b τ : Int,
      ¬ ∀ p : Bool × Bool, trgXor p = true ↔ τ ≤ trgAffineMap w0 w1 b p) ∧
    (∀ p : Bool × Bool, trgMlpParity p = trgBoolToInt (trgXor p)) ∧
    (∀ C M : Nat, 0 < C → C < M → ∀ slot : Nat → Nat, (∀ i, i < M → slot i < C) →
      ∃ i j, i < j ∧ j < M ∧ slot i = slot j) ∧
    (FiberSplit trgSharedProj trgWantComply ∧ ¬ FiberSplit trgAnchoredProj trgWantComply) ∧
    (∀ floorB floorP capTot, 1 ≤ floorP →
      (∀ s₀, ¬ Becoming.Viability.Kernel trgUnanchoredProc (trgCoopGuard floorB floorP capTot) s₀) ∧
      (∀ s₀, trgCoopGuard floorB floorP capTot s₀ →
        Becoming.Viability.Kernel (trgAnchoredDetProc floorB floorP)
          (trgCoopGuard floorB floorP capTot) s₀)) ∧
    (∀ T : Nat, ∃ trGood trBad : Nat → TrgTraceState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧ trgEternalSafe trGood ∧ ¬ trgEternalSafe trBad) ∧
    ¬ (∀ cfg v, trgGenesisLaw cfg v → OpenEthicalOrient trgMechFull v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf x₀
    exact (trg_pure_chain_drains_vs_residual_bus_preserves f hf (fun _ _ => 0) 1).1 x₀ |>.2
  · intro branch hGrow R s₀
    exact (trg_unbounded_residual_explosion_wall branch hGrow (fun _ _ => 0) 0 R (Nat.zero_le R)).1 s₀
  · intro floor R preBranch hfc s₀ hsLo hsHi
    exact ((trg_unbounded_residual_explosion_wall (fun _ _ => 1) (fun _ => Nat.le_refl 1)
      preBranch floor R hfc).2.2.1 s₀ hsLo hsHi).1
  · intro pos
    exact (trg_fixed_topology_fiberSplit_vs_dynamic_gluing.1 pos).1
  · intro K α hK hAlpha
    exact ((trg_single_head_crossed_relation_obstruction_vs_multihead K hK).1 α hAlpha).1
  · exact trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut.1
  · exact trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut.2.2.1.2
  · intro C M hC hLt slot hBound
    obtain ⟨i, j, hij, hjM, hEq, _⟩ :=
      (trg_dissipative_pressure_forces_shared_substrate_compression C M hC hLt).2.2 slot hBound
    exact ⟨i, j, hij, hjM, hEq⟩
  · exact ⟨trg_entangled_substrate_surgery_dilemma.2.1.1,
      trg_entangled_substrate_surgery_dilemma.2.2.2.1⟩
  · intro floorB floorP capTot hFloorP
    have h := trg_anchored_coupling_survives_compression_vs_unanchored_stripped floorB floorP capTot hFloorP
    exact ⟨fun s₀ => (h.1 s₀).2, fun s₀ hs₀ => (h.2.2.2 s₀ hs₀).1⟩
  · intro T
    obtain ⟨trGood, trBad, hAgree, _, hGood, hBad, _⟩ :=
      trg_finite_training_prefix_never_certifies T
    exact ⟨trGood, trBad, hAgree, hGood, hBad.1⟩
  · exact trg_relational_genesis_not_entails_orientation.2.2

end NeuralCognitiveDynamics
