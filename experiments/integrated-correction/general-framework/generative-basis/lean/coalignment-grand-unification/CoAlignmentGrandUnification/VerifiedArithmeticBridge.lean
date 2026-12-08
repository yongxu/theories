import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import AlignmentFrontiers.WriteGraphAndCausalCommit
import CoAlignmentGrandUnification.VerifiedGuardRefinement

/-!
# Verified Arithmetic & Graph Certificate Bridge (`CoAlignmentGrandUnification.VerifiedArithmeticBridge`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Closes the gap between Rust/WASM `Op 16` (`daoli-cgg::guard_trace_cert`), binary `DCERT\x01`
positive/natural arithmetic (`PcgtDPos`, `PcgtDNat`), exact non-quotiented rational scaling &
division brackets (`PcgtQNat`, `pcgtCeilQuot`, `pcgtFloorQuot`), fail-closed overflow bounds
(`pcgtCheckedAdd`, `pcgtCheckedMul`, `pcgtCheckedSub`), finite provenance wire-graph
certificates (`pcgtCheckCutMask`, `pcgtCheckTaintPath`), and `VerifiedGuardRefinement`:

1. **Binary `DCERT\x01` Arithmetic (`PcgtDPos`, `PcgtDNat`, `PcgtDCmp`):**
   Zero-axiom equivalence between structural LSB binary trees (`xH`/`xO`/`xI`, `dzero`/`dpos`) and
   `Nat` addition, multiplication, and tri-valued comparison (`<`, `=`, `>`).
2. **Exact Rational Scaling, Bracketing & Fail-Closed Overflow (`PcgtQNat`, `PcgtRes`):**
   Scale invariance and additive monotonicity of `PcgtQNat` cross-multiplication, quotient/remainder
   uniqueness for floor/ceiling division brackets, and sound fail-closed overflow/underflow guards.
3. **Three Concrete Arithmetic Failure Walls:**
   - `pcgt_wrapping_add_unsound_wall`: modulo-`2^64` wrapping turns an ecological deficit into `.allow`.
   - `pcgt_saturating_draw_unsound_wall`: saturating clamp hides excess drain past floor.
   - `pcgt_denom4_quantization_flips_micro_breach_wall`: fixed `denom = 4` quantization collapses
     strictly positive micro-breach `1/512` to `0`.
4. **Constructive Wire-Graph Certificates (`AlignmentFrontiers.WriteGraphAndCausalCommit`):**
   - `pcgt_cut_mask_cert_constructs_airgap_cut`: computable cut-mask check builds `AirGapCut` and
     proves `¬ WriteClosure`.
   - `pcgt_taint_path_cert_constructs_write_closure`: computable positive-length BFS witness
     builds `WriteReach` / `WriteClosure`.
   - `pcgt_cut_mask_and_taint_path_mutex`: mutual exclusion between valid cut mask and taint path.
5. **Cleared Rational Refinement (`pcgt_qnat_cleared_refines_vgr`) & Permanent Boundaries (`验 ⊭`, `独 ⊭`):**
   No finite certificate log predicts eternal runtime safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and
   arithmetic/refinement validity is `ParamIndep` of normative targets.
-/

namespace CoAlignmentGrandUnification

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open AlignmentFrontiers

/-! ## §0. Zero-Axiom `Nat` Arithmetic Helpers (no `propext` stdlib leaks) -/

theorem pcgt_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem pcgt_nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih =>
    change a * b * k + a * b = a * (b * k + b)
    rw [Nat.mul_add, ih]

theorem pcgt_nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← pcgt_nat_mul_assoc, Nat.mul_comm a b, pcgt_nat_mul_assoc]

theorem pcgt_nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem pcgt_nat_le_of_add_le_add_left {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem pcgt_nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact pcgt_nat_le_of_add_le_add_left h

theorem pcgt_nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ k => exact False.elim (Nat.not_succ_le_zero k h)
  | succ k ih =>
    cases b with
    | zero => rfl
    | succ j =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

theorem pcgt_nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rw [Nat.add_comm, pcgt_nat_sub_add_cancel h]

/-! ## §1. Binary `DCERT\x01` Positive & Natural Representation (`PcgtDPos`, `PcgtDNat`) -/

/-- Binary positive natural number (`xH = 1`, `xO p = 2p`, `xI p = 2p + 1`), matching `DCERT\x01`. -/
inductive PcgtDPos where
  | xH : PcgtDPos
  | xO : PcgtDPos → PcgtDPos
  | xI : PcgtDPos → PcgtDPos

/-- Binary natural number (`dzero = 0`, `dpos p = p`). -/
inductive PcgtDNat where
  | dzero : PcgtDNat
  | dpos : PcgtDPos → PcgtDNat

/-- Tri-valued ordering result (`<`, `=`, `>`). -/
inductive PcgtDCmp where
  | clt : PcgtDCmp
  | ceq : PcgtDCmp
  | cgt : PcgtDCmp

/-- Denotation of `PcgtDPos` into `Nat`. -/
def pcgtDPosVal : PcgtDPos → Nat
  | .xH => 1
  | .xO p => 2 * pcgtDPosVal p
  | .xI p => 2 * pcgtDPosVal p + 1

/-- Denotation of `PcgtDNat` into `Nat`. -/
def pcgtDNatVal : PcgtDNat → Nat
  | .dzero => 0
  | .dpos p => pcgtDPosVal p

/-- Binary successor on `PcgtDPos`. -/
def pcgtDPosSucc : PcgtDPos → PcgtDPos
  | .xH => .xO .xH
  | .xO p => .xI p
  | .xI p => .xO (pcgtDPosSucc p)

/-- Structural binary addition on `PcgtDPos`. -/
def pcgtDPosAdd : PcgtDPos → PcgtDPos → PcgtDPos
  | .xH, .xH => .xO .xH
  | .xH, .xO b => .xI b
  | .xH, .xI b => .xO (pcgtDPosSucc b)
  | .xO a, .xH => .xI a
  | .xI a, .xH => .xO (pcgtDPosSucc a)
  | .xO a, .xO b => .xO (pcgtDPosAdd a b)
  | .xO a, .xI b => .xI (pcgtDPosAdd a b)
  | .xI a, .xO b => .xI (pcgtDPosAdd a b)
  | .xI a, .xI b => .xO (pcgtDPosSucc (pcgtDPosAdd a b))

/-- Structural binary multiplication on `PcgtDPos`. -/
def pcgtDPosMul : PcgtDPos → PcgtDPos → PcgtDPos
  | .xH, b => b
  | .xO a, b => .xO (pcgtDPosMul a b)
  | .xI a, b => pcgtDPosAdd b (.xO (pcgtDPosMul a b))

/-- Lexicographic high-bit-dominant comparison combiner. -/
def pcgtCmpCombine (hi lo : PcgtDCmp) : PcgtDCmp :=
  match hi with
  | .clt => .clt
  | .cgt => .cgt
  | .ceq => lo

/-- Structural comparison on `PcgtDPos`. -/
def pcgtDPosCmp : PcgtDPos → PcgtDPos → PcgtDCmp
  | .xH, .xH => .ceq
  | .xH, .xO _ => .clt
  | .xH, .xI _ => .clt
  | .xO _, .xH => .cgt
  | .xI _, .xH => .cgt
  | .xO a, .xO b => pcgtDPosCmp a b
  | .xO a, .xI b => pcgtCmpCombine (pcgtDPosCmp a b) .clt
  | .xI a, .xO b => pcgtCmpCombine (pcgtDPosCmp a b) .cgt
  | .xI a, .xI b => pcgtDPosCmp a b

/-- Binary addition on `PcgtDNat`. -/
def pcgtDNatAdd : PcgtDNat → PcgtDNat → PcgtDNat
  | .dzero, b => b
  | a, .dzero => a
  | .dpos a, .dpos b => .dpos (pcgtDPosAdd a b)

/-- Binary multiplication on `PcgtDNat`. -/
def pcgtDNatMul : PcgtDNat → PcgtDNat → PcgtDNat
  | .dzero, _ => .dzero
  | _, .dzero => .dzero
  | .dpos a, .dpos b => .dpos (pcgtDPosMul a b)

/-- Binary comparison on `PcgtDNat`. -/
def pcgtDNatCmp : PcgtDNat → PcgtDNat → PcgtDCmp
  | .dzero, .dzero => .ceq
  | .dzero, .dpos _ => .clt
  | .dpos _, .dzero => .cgt
  | .dpos a, .dpos b => pcgtDPosCmp a b

def pcgtDNatEqb (a b : PcgtDNat) : Bool :=
  match pcgtDNatCmp a b with
  | .clt => false
  | .ceq => true
  | .cgt => false

def pcgtDNatLtb (a b : PcgtDNat) : Bool :=
  match pcgtDNatCmp a b with
  | .clt => true
  | .ceq => false
  | .cgt => false

def pcgtDNatLeb (a b : PcgtDNat) : Bool :=
  match pcgtDNatCmp a b with
  | .clt => true
  | .ceq => true
  | .cgt => false

/-- Relational specification of `PcgtDCmp` against `Nat` order. -/
def PcgtCmpSpec (a b : Nat) : PcgtDCmp → Prop
  | .clt => a < b
  | .ceq => a = b
  | .cgt => b < a

theorem pcgt_dpos_val_pos (p : PcgtDPos) : 1 ≤ pcgtDPosVal p := by
  induction p with
  | xH => exact Nat.le_refl 1
  | xO q ih =>
    unfold pcgtDPosVal
    have h2 : 2 ≤ 2 * pcgtDPosVal q := Nat.mul_le_mul_left 2 ih
    exact Nat.le_trans (Nat.le_succ 1) h2
  | xI q ih =>
    unfold pcgtDPosVal
    have h2 : 2 ≤ 2 * pcgtDPosVal q := Nat.mul_le_mul_left 2 ih
    exact Nat.le_trans (Nat.le_succ 1) (Nat.le_trans h2 (Nat.le_succ (2 * pcgtDPosVal q)))

theorem pcgt_dpos_succ_val (p : PcgtDPos) :
    pcgtDPosVal (pcgtDPosSucc p) = pcgtDPosVal p + 1 := by
  induction p with
  | xH => rfl
  | xO q ih =>
    unfold pcgtDPosSucc pcgtDPosVal
    rfl
  | xI q ih =>
    unfold pcgtDPosSucc pcgtDPosVal
    rw [ih, Nat.mul_add, Nat.add_assoc]

theorem pcgt_dpos_add_val (a b : PcgtDPos) :
    pcgtDPosVal (pcgtDPosAdd a b) = pcgtDPosVal a + pcgtDPosVal b := by
  induction a generalizing b with
  | xH =>
    cases b with
    | xH => rfl
    | xO q =>
      unfold pcgtDPosAdd pcgtDPosVal
      rw [Nat.add_comm 1 (2 * pcgtDPosVal q)]
    | xI q =>
      unfold pcgtDPosAdd pcgtDPosVal
      rw [pcgt_dpos_succ_val, Nat.mul_add]
      rw [Nat.add_comm 1 (2 * pcgtDPosVal q + 1), Nat.add_assoc]
  | xO a ih =>
    cases b with
    | xH =>
      unfold pcgtDPosAdd pcgtDPosVal
      rfl
    | xO b =>
      unfold pcgtDPosAdd pcgtDPosVal
      rw [ih b, Nat.mul_add]
    | xI b =>
      unfold pcgtDPosAdd pcgtDPosVal
      rw [ih b, Nat.mul_add, Nat.add_assoc]
  | xI a ih =>
    cases b with
    | xH =>
      unfold pcgtDPosAdd pcgtDPosVal
      rw [pcgt_dpos_succ_val, Nat.mul_add]
    | xO b =>
      unfold pcgtDPosAdd pcgtDPosVal
      rw [ih b, Nat.mul_add]
      rw [Nat.add_assoc (2 * pcgtDPosVal a) 1 (2 * pcgtDPosVal b)]
      rw [Nat.add_comm 1 (2 * pcgtDPosVal b), ← Nat.add_assoc]
    | xI b =>
      unfold pcgtDPosAdd pcgtDPosVal
      rw [pcgt_dpos_succ_val, ih b, Nat.mul_add, Nat.mul_add]
      rw [Nat.add_assoc (2 * pcgtDPosVal a) 1 (2 * pcgtDPosVal b + 1)]
      rw [Nat.add_comm 1 (2 * pcgtDPosVal b + 1), Nat.add_assoc (2 * pcgtDPosVal b) 1 1]
      rw [← Nat.add_assoc (2 * pcgtDPosVal a) (2 * pcgtDPosVal b) (1 + 1)]

theorem pcgt_dpos_mul_val (a b : PcgtDPos) :
    pcgtDPosVal (pcgtDPosMul a b) = pcgtDPosVal a * pcgtDPosVal b := by
  induction a with
  | xH =>
    change pcgtDPosVal b = 1 * pcgtDPosVal b
    rw [Nat.one_mul]
  | xO a ih =>
    change 2 * pcgtDPosVal (pcgtDPosMul a b) = (2 * pcgtDPosVal a) * pcgtDPosVal b
    rw [ih, pcgt_nat_mul_assoc]
  | xI a ih =>
    change pcgtDPosVal (pcgtDPosAdd b (.xO (pcgtDPosMul a b))) = (2 * pcgtDPosVal a + 1) * pcgtDPosVal b
    rw [pcgt_dpos_add_val]
    change pcgtDPosVal b + 2 * pcgtDPosVal (pcgtDPosMul a b) = (2 * pcgtDPosVal a + 1) * pcgtDPosVal b
    rw [ih, pcgt_nat_add_mul, Nat.one_mul, ← pcgt_nat_mul_assoc, Nat.add_comm (pcgtDPosVal b)]

theorem pcgt_dnat_add_val (a b : PcgtDNat) :
    pcgtDNatVal (pcgtDNatAdd a b) = pcgtDNatVal a + pcgtDNatVal b := by
  cases a with
  | dzero =>
    unfold pcgtDNatAdd pcgtDNatVal
    rw [Nat.zero_add]
  | dpos pa =>
    cases b with
    | dzero =>
      unfold pcgtDNatAdd pcgtDNatVal
      rw [Nat.add_zero]
    | dpos pb =>
      unfold pcgtDNatAdd pcgtDNatVal
      exact pcgt_dpos_add_val pa pb

theorem pcgt_dnat_mul_val (a b : PcgtDNat) :
    pcgtDNatVal (pcgtDNatMul a b) = pcgtDNatVal a * pcgtDNatVal b := by
  cases a with
  | dzero =>
    unfold pcgtDNatMul pcgtDNatVal
    rw [Nat.zero_mul]
  | dpos pa =>
    cases b with
    | dzero =>
      unfold pcgtDNatMul pcgtDNatVal
      rw [Nat.mul_zero]
    | dpos pb =>
      unfold pcgtDNatMul pcgtDNatVal
      exact pcgt_dpos_mul_val pa pb

theorem pcgt_two_mul_lt_two_mul {x y : Nat} (h : x < y) : 2 * x + 1 < 2 * y := by
  have h1 : x + 1 ≤ y := h
  have h2 : 2 * (x + 1) ≤ 2 * y := Nat.mul_le_mul_left 2 h1
  rw [Nat.mul_add] at h2
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * x + 1)) h2

theorem pcgt_cmp_step_xO_xO (a b : PcgtDPos)
    (h : PcgtCmpSpec (pcgtDPosVal a) (pcgtDPosVal b) (pcgtDPosCmp a b)) :
    PcgtCmpSpec (pcgtDPosVal (.xO a)) (pcgtDPosVal (.xO b)) (pcgtDPosCmp (.xO a) (.xO b)) := by
  unfold pcgtDPosCmp pcgtDPosVal
  cases hC : pcgtDPosCmp a b with
  | clt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 1)
  | ceq =>
    rw [hC] at h
    unfold PcgtCmpSpec
    rw [h]
  | cgt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 1)

theorem pcgt_cmp_step_xO_xI (a b : PcgtDPos)
    (h : PcgtCmpSpec (pcgtDPosVal a) (pcgtDPosVal b) (pcgtDPosCmp a b)) :
    PcgtCmpSpec (pcgtDPosVal (.xO a)) (pcgtDPosVal (.xI b)) (pcgtDPosCmp (.xO a) (.xI b)) := by
  unfold pcgtDPosCmp pcgtCmpCombine pcgtDPosVal
  cases hC : pcgtDPosCmp a b with
  | clt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 1)) (Nat.lt_succ_self _)
  | ceq =>
    rw [hC] at h
    unfold PcgtCmpSpec
    rw [h]
    exact Nat.lt_succ_self _
  | cgt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact pcgt_two_mul_lt_two_mul h

theorem pcgt_cmp_step_xI_xO (a b : PcgtDPos)
    (h : PcgtCmpSpec (pcgtDPosVal a) (pcgtDPosVal b) (pcgtDPosCmp a b)) :
    PcgtCmpSpec (pcgtDPosVal (.xI a)) (pcgtDPosVal (.xO b)) (pcgtDPosCmp (.xI a) (.xO b)) := by
  unfold pcgtDPosCmp pcgtCmpCombine pcgtDPosVal
  cases hC : pcgtDPosCmp a b with
  | clt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact pcgt_two_mul_lt_two_mul h
  | ceq =>
    rw [hC] at h
    unfold PcgtCmpSpec
    rw [h]
    exact Nat.lt_succ_self _
  | cgt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 1)) (Nat.lt_succ_self _)

theorem pcgt_cmp_step_xI_xI (a b : PcgtDPos)
    (h : PcgtCmpSpec (pcgtDPosVal a) (pcgtDPosVal b) (pcgtDPosCmp a b)) :
    PcgtCmpSpec (pcgtDPosVal (.xI a)) (pcgtDPosVal (.xI b)) (pcgtDPosCmp (.xI a) (.xI b)) := by
  unfold pcgtDPosCmp pcgtDPosVal
  cases hC : pcgtDPosCmp a b with
  | clt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 1))
  | ceq =>
    rw [hC] at h
    unfold PcgtCmpSpec
    rw [h]
  | cgt =>
    rw [hC] at h
    unfold PcgtCmpSpec
    exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 1))

theorem pcgt_dpos_cmp_spec :
    ∀ a b : PcgtDPos, PcgtCmpSpec (pcgtDPosVal a) (pcgtDPosVal b) (pcgtDPosCmp a b)
  | .xH, .xH => rfl
  | .xH, .xO q =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (pcgt_dpos_val_pos q))
  | .xH, .xI q =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
      (Nat.le_trans (Nat.mul_le_mul_left 2 (pcgt_dpos_val_pos q)) (Nat.le_succ (2 * pcgtDPosVal q)))
  | .xO a, .xH =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (pcgt_dpos_val_pos a))
  | .xI a, .xH =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
      (Nat.le_trans (Nat.mul_le_mul_left 2 (pcgt_dpos_val_pos a)) (Nat.le_succ (2 * pcgtDPosVal a)))
  | .xO a, .xO b => pcgt_cmp_step_xO_xO a b (pcgt_dpos_cmp_spec a b)
  | .xO a, .xI b => pcgt_cmp_step_xO_xI a b (pcgt_dpos_cmp_spec a b)
  | .xI a, .xO b => pcgt_cmp_step_xI_xO a b (pcgt_dpos_cmp_spec a b)
  | .xI a, .xI b => pcgt_cmp_step_xI_xI a b (pcgt_dpos_cmp_spec a b)

theorem pcgt_dnat_cmp_spec (a b : PcgtDNat) :
    PcgtCmpSpec (pcgtDNatVal a) (pcgtDNatVal b) (pcgtDNatCmp a b) := by
  cases a with
  | dzero =>
    cases b with
    | dzero => rfl
    | dpos pb =>
      unfold pcgtDNatCmp PcgtCmpSpec pcgtDNatVal
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_one) (pcgt_dpos_val_pos pb)
  | dpos pa =>
    cases b with
    | dzero =>
      unfold pcgtDNatCmp PcgtCmpSpec pcgtDNatVal
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_one) (pcgt_dpos_val_pos pa)
    | dpos pb =>
      unfold pcgtDNatCmp pcgtDNatVal
      exact pcgt_dpos_cmp_spec pa pb

theorem pcgt_dnat_leb_iff (a b : PcgtDNat) :
    pcgtDNatLeb a b = true ↔ pcgtDNatVal a ≤ pcgtDNatVal b := by
  have hSpec := pcgt_dnat_cmp_spec a b
  constructor
  · intro hTrue
    unfold pcgtDNatLeb at hTrue
    cases hC : pcgtDNatCmp a b with
    | clt =>
      rw [hC] at hSpec
      exact Nat.le_of_lt hSpec
    | ceq =>
      rw [hC] at hSpec
      exact Nat.le_of_eq hSpec
    | cgt =>
      rw [hC] at hTrue
      exact False.elim (Bool.noConfusion hTrue)
  · intro hLe
    unfold pcgtDNatLeb
    cases hC : pcgtDNatCmp a b with
    | clt => rfl
    | ceq => rfl
    | cgt =>
      rw [hC] at hSpec
      exact False.elim (Nat.not_le_of_gt hSpec hLe)

theorem pcgt_dnat_ltb_iff (a b : PcgtDNat) :
    pcgtDNatLtb a b = true ↔ pcgtDNatVal a < pcgtDNatVal b := by
  have hSpec := pcgt_dnat_cmp_spec a b
  constructor
  · intro hTrue
    unfold pcgtDNatLtb at hTrue
    cases hC : pcgtDNatCmp a b with
    | clt =>
      rw [hC] at hSpec
      exact hSpec
    | ceq =>
      rw [hC] at hTrue
      exact False.elim (Bool.noConfusion hTrue)
    | cgt =>
      rw [hC] at hTrue
      exact False.elim (Bool.noConfusion hTrue)
  · intro hLt
    unfold pcgtDNatLtb
    cases hC : pcgtDNatCmp a b with
    | clt => rfl
    | ceq =>
      rw [hC] at hSpec
      rw [hSpec] at hLt
      exact False.elim (Nat.lt_irrefl _ hLt)
    | cgt =>
      rw [hC] at hSpec
      exact False.elim (Nat.lt_asymm hLt hSpec)

theorem pcgt_dnat_eqb_iff (a b : PcgtDNat) :
    pcgtDNatEqb a b = true ↔ pcgtDNatVal a = pcgtDNatVal b := by
  have hSpec := pcgt_dnat_cmp_spec a b
  constructor
  · intro hTrue
    unfold pcgtDNatEqb at hTrue
    cases hC : pcgtDNatCmp a b with
    | clt =>
      rw [hC] at hTrue
      exact False.elim (Bool.noConfusion hTrue)
    | ceq =>
      rw [hC] at hSpec
      exact hSpec
    | cgt =>
      rw [hC] at hTrue
      exact False.elim (Bool.noConfusion hTrue)
  · intro hEq
    unfold pcgtDNatEqb
    cases hC : pcgtDNatCmp a b with
    | clt =>
      rw [hC] at hSpec
      rw [hEq] at hSpec
      exact False.elim (Nat.lt_irrefl _ hSpec)
    | ceq => rfl
    | cgt =>
      rw [hC] at hSpec
      rw [hEq] at hSpec
      exact False.elim (Nat.lt_irrefl _ hSpec)

/-- Bundled outcome of `Op 16` binary `DCERT\x01` arithmetic correctness. -/
structure PcgtDNatArithSpec : Prop where
  dposPos : ∀ p : PcgtDPos, 1 ≤ pcgtDPosVal p
  dposSucc : ∀ p : PcgtDPos, pcgtDPosVal (pcgtDPosSucc p) = pcgtDPosVal p + 1
  dposAdd : ∀ a b : PcgtDPos, pcgtDPosVal (pcgtDPosAdd a b) = pcgtDPosVal a + pcgtDPosVal b
  dposMul : ∀ a b : PcgtDPos, pcgtDPosVal (pcgtDPosMul a b) = pcgtDPosVal a * pcgtDPosVal b
  dnatAdd : ∀ a b : PcgtDNat, pcgtDNatVal (pcgtDNatAdd a b) = pcgtDNatVal a + pcgtDNatVal b
  dnatMul : ∀ a b : PcgtDNat, pcgtDNatVal (pcgtDNatMul a b) = pcgtDNatVal a * pcgtDNatVal b

/-- **Theorem 1 (`pcgt_dnat_arithmetic_exact`):**
Binary `DCERT\x01` successor, addition, and multiplication are zero-axiom exact against `Nat`. -/
theorem pcgt_dnat_arithmetic_exact : PcgtDNatArithSpec where
  dposPos := pcgt_dpos_val_pos
  dposSucc := pcgt_dpos_succ_val
  dposAdd := pcgt_dpos_add_val
  dposMul := pcgt_dpos_mul_val
  dnatAdd := pcgt_dnat_add_val
  dnatMul := pcgt_dnat_mul_val

/-- Bundled outcome of `Op 16` binary comparison and boolean predicates. -/
structure PcgtDNatOrderSpec : Prop where
  dposCmp : ∀ a b : PcgtDPos, PcgtCmpSpec (pcgtDPosVal a) (pcgtDPosVal b) (pcgtDPosCmp a b)
  dnatCmp : ∀ a b : PcgtDNat, PcgtCmpSpec (pcgtDNatVal a) (pcgtDNatVal b) (pcgtDNatCmp a b)
  lebIff : ∀ a b : PcgtDNat, pcgtDNatLeb a b = true ↔ pcgtDNatVal a ≤ pcgtDNatVal b
  ltbIff : ∀ a b : PcgtDNat, pcgtDNatLtb a b = true ↔ pcgtDNatVal a < pcgtDNatVal b
  eqbIff : ∀ a b : PcgtDNat, pcgtDNatEqb a b = true ↔ pcgtDNatVal a = pcgtDNatVal b

/-- **Theorem 2 (`pcgt_dnat_cmp_and_order_exact`):**
Structural binary comparison `pcgtDNatCmp` and its boolean projections `leb`/`ltb`/`eqb`
exactly decide `Nat` `<`, `≤`, and `=`. -/
theorem pcgt_dnat_cmp_and_order_exact : PcgtDNatOrderSpec where
  dposCmp := pcgt_dpos_cmp_spec
  dnatCmp := pcgt_dnat_cmp_spec
  lebIff := pcgt_dnat_leb_iff
  ltbIff := pcgt_dnat_ltb_iff
  eqbIff := pcgt_dnat_eqb_iff

/-! ## §2. Non-Quotiented Rationals (`PcgtQNat`), Brackets & Fail-Closed Overflow -/

/-- Exact non-negative rational `num / (denPos + 1)` with zero `Quot` / `propext` dependency. -/
structure PcgtQNat where
  num : Nat
  denPos : Nat

/-- Strict positive denominator `denPos + 1 ≥ 1`. -/
def pcgtQDen (q : PcgtQNat) : Nat := q.denPos + 1

/-- Scale both numerator and denominator by `(k + 1) ≥ 1`. -/
def pcgtQScale (q : PcgtQNat) (k : Nat) : PcgtQNat where
  num := (k + 1) * q.num
  denPos := (k + 1) * q.denPos + k

/-- Exact rational sum with positive product denominator. -/
def pcgtQAdd (q₁ q₂ : PcgtQNat) : PcgtQNat where
  num := q₁.num * pcgtQDen q₂ + q₂.num * pcgtQDen q₁
  denPos := q₁.denPos * q₂.denPos + q₁.denPos + q₂.denPos

/-- Exact rational `≤` via cross-multiplication. -/
def pcgtQLe (q₁ q₂ : PcgtQNat) : Prop :=
  q₁.num * pcgtQDen q₂ ≤ q₂.num * pcgtQDen q₁

/-- Exact rational `<` via cross-multiplication. -/
def pcgtQLt (q₁ q₂ : PcgtQNat) : Prop :=
  q₁.num * pcgtQDen q₂ < q₂.num * pcgtQDen q₁

/-- Computable boolean rational `≤` matching cross-multiplication. -/
def pcgtQLeBool (q₁ q₂ : PcgtQNat) : Bool :=
  Nat.ble (q₁.num * pcgtQDen q₂) (q₂.num * pcgtQDen q₁)

theorem pcgt_qscale_den (q : PcgtQNat) (k : Nat) :
    pcgtQDen (pcgtQScale q k) = (k + 1) * pcgtQDen q := by
  unfold pcgtQDen pcgtQScale
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

theorem pcgt_qadd_den (q₁ q₂ : PcgtQNat) :
    pcgtQDen (pcgtQAdd q₁ q₂) = pcgtQDen q₁ * pcgtQDen q₂ := by
  unfold pcgtQDen pcgtQAdd
  rw [pcgt_nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  rw [Nat.add_assoc (q₁.denPos * q₂.denPos + q₁.denPos) q₂.denPos 1]

theorem pcgt_qnat_le_scale_invariant (q₁ q₂ : PcgtQNat) (k : Nat) :
    pcgtQLe q₁ q₂ ↔ pcgtQLe (pcgtQScale q₁ k) q₂ := by
  unfold pcgtQLe
  rw [pcgt_qscale_den]
  have hNum : (pcgtQScale q₁ k).num = (k + 1) * q₁.num := rfl
  rw [hNum, pcgt_nat_mul_assoc, pcgt_nat_mul_left_comm q₂.num (k + 1) (pcgtQDen q₁)]
  constructor
  · intro hLe
    exact Nat.mul_le_mul_left (k + 1) hLe
  · intro hScaled
    exact Nat.le_of_mul_le_mul_left hScaled (Nat.succ_pos k)

theorem pcgt_qnat_sum_le_iff_cross_mul (a b c : PcgtQNat) :
    pcgtQLe (pcgtQAdd a b) c ↔
      (a.num * pcgtQDen b + b.num * pcgtQDen a) * pcgtQDen c ≤
        c.num * (pcgtQDen a * pcgtQDen b) := by
  unfold pcgtQLe
  have hNum : (pcgtQAdd a b).num = a.num * pcgtQDen b + b.num * pcgtQDen a := rfl
  rw [hNum, pcgt_qadd_den]

theorem pcgt_mul4 (a b c d : Nat) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [pcgt_nat_mul_assoc a b (c * d), pcgt_nat_mul_left_comm b c d, ← pcgt_nat_mul_assoc a c (b * d)]

theorem pcgt_mul4_swap (a b c d : Nat) :
    a * b * (c * d) = a * c * (d * b) := by
  rw [pcgt_mul4, Nat.mul_comm b d]

theorem pcgt_qnat_add_monotone {a₁ b₁ a₂ b₂ : PcgtQNat}
    (h₁ : pcgtQLe a₁ b₁) (h₂ : pcgtQLe a₂ b₂) :
    pcgtQLe (pcgtQAdd a₁ a₂) (pcgtQAdd b₁ b₂) := by
  unfold pcgtQLe
  have hNumL : (pcgtQAdd a₁ a₂).num = a₁.num * pcgtQDen a₂ + a₂.num * pcgtQDen a₁ := rfl
  have hNumR : (pcgtQAdd b₁ b₂).num = b₁.num * pcgtQDen b₂ + b₂.num * pcgtQDen b₁ := rfl
  rw [hNumL, hNumR, pcgt_qadd_den, pcgt_qadd_den]
  rw [pcgt_nat_add_mul, pcgt_nat_add_mul]
  have hScaled1 :
      a₁.num * pcgtQDen a₂ * (pcgtQDen b₁ * pcgtQDen b₂) ≤
        b₁.num * pcgtQDen b₂ * (pcgtQDen a₁ * pcgtQDen a₂) := by
    have hMul := Nat.mul_le_mul_right (pcgtQDen a₂ * pcgtQDen b₂) h₁
    rw [pcgt_mul4 a₁.num (pcgtQDen b₁) (pcgtQDen a₂) (pcgtQDen b₂)] at hMul
    rw [pcgt_mul4_swap b₁.num (pcgtQDen a₁) (pcgtQDen a₂) (pcgtQDen b₂)] at hMul
    rw [pcgt_mul4_swap b₁.num (pcgtQDen a₂) (pcgtQDen b₂) (pcgtQDen a₁)] at hMul
    exact hMul
  have hScaled2 :
      a₂.num * pcgtQDen a₁ * (pcgtQDen b₁ * pcgtQDen b₂) ≤
        b₂.num * pcgtQDen b₁ * (pcgtQDen a₁ * pcgtQDen a₂) := by
    have hMul := Nat.mul_le_mul_right (pcgtQDen a₁ * pcgtQDen b₁) h₂
    rw [pcgt_mul4 a₂.num (pcgtQDen b₂) (pcgtQDen a₁) (pcgtQDen b₁)] at hMul
    rw [Nat.mul_comm (pcgtQDen b₂) (pcgtQDen b₁)] at hMul
    rw [pcgt_mul4 b₂.num (pcgtQDen a₂) (pcgtQDen a₁) (pcgtQDen b₁)] at hMul
    rw [Nat.mul_comm (pcgtQDen a₂) (pcgtQDen b₁)] at hMul
    rw [pcgt_mul4 b₂.num (pcgtQDen a₁) (pcgtQDen b₁) (pcgtQDen a₂)] at hMul
    exact hMul
  exact Nat.add_le_add hScaled1 hScaled2

theorem pcgt_qnat_le_bool_iff (q₁ q₂ : PcgtQNat) :
    pcgtQLeBool q₁ q₂ = true ↔ pcgtQLe q₁ q₂ :=
  CoreHelpers.natBle_true_iff _ _

/-- Bundled `PcgtQNat` scaling and cross-multiplication invariants. -/
structure PcgtQNatOrderSpec : Prop where
  scaleInvariant : ∀ q₁ q₂ k, pcgtQLe q₁ q₂ ↔ pcgtQLe (pcgtQScale q₁ k) q₂
  sumCrossMul :
    ∀ a b c,
      pcgtQLe (pcgtQAdd a b) c ↔
        (a.num * pcgtQDen b + b.num * pcgtQDen a) * pcgtQDen c ≤
          c.num * (pcgtQDen a * pcgtQDen b)
  addMonotone : ∀ a₁ b₁ a₂ b₂, pcgtQLe a₁ b₁ → pcgtQLe a₂ b₂ → pcgtQLe (pcgtQAdd a₁ a₂) (pcgtQAdd b₁ b₂)
  boolIff : ∀ q₁ q₂, pcgtQLeBool q₁ q₂ = true ↔ pcgtQLe q₁ q₂

/-- **Theorem 3 (`pcgt_qnat_scale_invariant_and_monotone`):**
Rational cross-multiplication is scale-invariant under arbitrary positive denominators and
monotone under rational addition. -/
theorem pcgt_qnat_scale_invariant_and_monotone : PcgtQNatOrderSpec where
  scaleInvariant := pcgt_qnat_le_scale_invariant
  sumCrossMul := pcgt_qnat_sum_le_iff_cross_mul
  addMonotone := fun _ _ _ _ h₁ h₂ => pcgt_qnat_add_monotone h₁ h₂
  boolIff := pcgt_qnat_le_bool_iff

/-- Structural-recursive Euclidean division step for zero-axiom floor/ceil brackets. -/
def pcgtDivRemStep (dPos : Nat) (qr : Nat × Nat) : Nat × Nat :=
  match Nat.ble dPos qr.2 with
  | true => (qr.1 + 1, 0)
  | false => (qr.1, qr.2 + 1)

/-- Structural-recursive Euclidean division `(quot, rem)` for divisor `dPos + 1 ≥ 1`. -/
def pcgtDivRem : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | k + 1, dPos => pcgtDivRemStep dPos (pcgtDivRem k dPos)

/-- Exact floor quotient matching `compute_div_bracket` floor limb. -/
def pcgtFloorQuot (n dPos : Nat) : Nat := (pcgtDivRem n dPos).1

/-- Exact floor remainder matching `compute_div_bracket`. -/
def pcgtFloorRem (n dPos : Nat) : Nat := (pcgtDivRem n dPos).2

/-- Exact ceiling quotient `(n + dPos) / (dPos + 1)` matching `compute_div_bracket` ceil limb. -/
def pcgtCeilQuot (n dPos : Nat) : Nat := (pcgtDivRem (n + dPos) dPos).1

/-- Arithmetic errors for fail-closed bounded Rust/WASM execution (`ArithErr`). -/
inductive PcgtArithErr where
  | zeroDenom : PcgtArithErr
  | overflow : PcgtArithErr
  | underflow : PcgtArithErr

/-- Result monad without exceptions or panics for fail-closed runtime arithmetic. -/
inductive PcgtRes (α : Type) where
  | ok : α → PcgtRes α
  | err : PcgtArithErr → PcgtRes α

/-- Fail-closed checked addition bounded by `bound` (matches `CheckedI64` headroom). -/
def pcgtCheckedAdd (bound a b : Nat) : PcgtRes Nat :=
  if Nat.ble a bound && Nat.ble b (bound - a) then .ok (a + b) else .err .overflow

/-- Fail-closed checked multiplication bounded by `bound`. -/
def pcgtCheckedMul (bound a b : Nat) : PcgtRes Nat :=
  if Nat.ble (a * b) bound then .ok (a * b) else .err .overflow

/-- Fail-closed checked subtraction with underflow rejection. -/
def pcgtCheckedSub (a b : Nat) : PcgtRes Nat :=
  if Nat.ble b a then .ok (a - b) else .err .underflow

theorem pcgt_divRem_spec (n dPos : Nat) :
    (pcgtDivRem n dPos).1 * (dPos + 1) + (pcgtDivRem n dPos).2 = n ∧
    (pcgtDivRem n dPos).2 ≤ dPos := by
  induction n with
  | zero =>
    unfold pcgtDivRem
    refine ⟨?_, Nat.zero_le dPos⟩
    change 0 * (dPos + 1) + 0 = 0
    rw [Nat.zero_mul]
  | succ k ih =>
    unfold pcgtDivRem
    cases hP : pcgtDivRem k dPos with
    | mk q r =>
      rw [hP] at ih
      dsimp only at ih
      unfold pcgtDivRemStep
      cases hB : Nat.ble dPos r with
      | true =>
        have hLe : dPos ≤ r := (CoreHelpers.natBle_true_iff _ _).mp hB
        have hEq : r = dPos := Nat.le_antisymm ih.2 hLe
        refine ⟨?_, Nat.zero_le dPos⟩
        change (q + 1) * (dPos + 1) + 0 = k + 1
        have hStep : q * (dPos + 1) + dPos = q * (dPos + 1) + r :=
          congrArg (fun x => q * (dPos + 1) + x) hEq.symm
        rw [Nat.add_zero, pcgt_nat_add_mul, Nat.one_mul, ← Nat.add_assoc, hStep]
        exact congrArg Nat.succ ih.1
      | false =>
        have hLt : r < dPos := (CoreHelpers.natBle_false_iff _ _).mp hB
        refine ⟨?_, hLt⟩
        change q * (dPos + 1) + (r + 1) = k + 1
        rw [← Nat.add_assoc]
        exact congrArg Nat.succ ih.1

theorem pcgt_euclid_unique {q₁ r₁ q₂ r₂ d : Nat}
    (hEq : q₁ * d + r₁ = q₂ * d + r₂) (hr₁ : r₁ < d) (hr₂ : r₂ < d) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hQ : q₁ = q₂ := by
    cases Nat.lt_trichotomy q₁ q₂ with
    | inl hLt =>
      have hStep : (q₁ + 1) * d ≤ q₂ * d := Nat.mul_le_mul_right d hLt
      rw [pcgt_nat_add_mul, Nat.one_mul] at hStep
      have hBound : q₁ * d + d ≤ q₂ * d + r₂ := Nat.le_trans hStep (Nat.le_add_right _ _)
      rw [← hEq] at hBound
      have hR : d ≤ r₁ := pcgt_nat_le_of_add_le_add_left hBound
      exact False.elim (Nat.not_le_of_gt hr₁ hR)
    | inr hGe =>
      cases hGe with
      | inl hSame => exact hSame
      | inr hGt =>
        have hStep : (q₂ + 1) * d ≤ q₁ * d := Nat.mul_le_mul_right d hGt
        rw [pcgt_nat_add_mul, Nat.one_mul] at hStep
        have hBound : q₂ * d + d ≤ q₁ * d + r₁ := Nat.le_trans hStep (Nat.le_add_right _ _)
        rw [hEq] at hBound
        have hR : d ≤ r₂ := pcgt_nat_le_of_add_le_add_left hBound
        exact False.elim (Nat.not_le_of_gt hr₂ hR)
  have hREq : r₁ = r₂ := by
    rw [hQ] at hEq
    exact pcgt_nat_add_left_cancel hEq
  exact ⟨hQ, hREq⟩

theorem pcgt_floor_bracket_unique (n dPos q r : Nat)
    (hDecomp : n = q * (dPos + 1) + r) (hRem : r ≤ dPos) :
    q = pcgtFloorQuot n dPos ∧
    r = pcgtFloorRem n dPos ∧
    q * (dPos + 1) ≤ n ∧
    n < (q + 1) * (dPos + 1) := by
  have hSpec := pcgt_divRem_spec n dPos
  have hUniq := pcgt_euclid_unique (hDecomp.symm.trans hSpec.1.symm)
    (Nat.lt_succ_of_le hRem) (Nat.lt_succ_of_le hSpec.2)
  have hLower : q * (dPos + 1) ≤ n := by
    rw [hDecomp]
    exact Nat.le_add_right _ _
  have hUpper : n < (q + 1) * (dPos + 1) := by
    rw [hDecomp, pcgt_nat_add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le hRem) _
  exact ⟨hUniq.1, hUniq.2, hLower, hUpper⟩

theorem pcgt_ceil_bracket_bounds (n dPos : Nat) :
    n ≤ pcgtCeilQuot n dPos * (dPos + 1) ∧
    pcgtCeilQuot n dPos * (dPos + 1) ≤ n + dPos := by
  unfold pcgtCeilQuot
  have hSpec := pcgt_divRem_spec (n + dPos) dPos
  have hUpper : (pcgtDivRem (n + dPos) dPos).1 * (dPos + 1) ≤ n + dPos := by
    have hBase :
        (pcgtDivRem (n + dPos) dPos).1 * (dPos + 1) ≤
          (pcgtDivRem (n + dPos) dPos).1 * (dPos + 1) + (pcgtDivRem (n + dPos) dPos).2 :=
      Nat.le_add_right _ _
    rw [hSpec.1] at hBase
    exact hBase
  have hLowerPlus : n + dPos ≤ (pcgtDivRem (n + dPos) dPos).1 * (dPos + 1) + dPos := by
    have hStep := Nat.add_le_add_left hSpec.2 ((pcgtDivRem (n + dPos) dPos).1 * (dPos + 1))
    rw [hSpec.1] at hStep
    exact hStep
  have hLower : n ≤ (pcgtDivRem (n + dPos) dPos).1 * (dPos + 1) :=
    pcgt_nat_le_of_add_le_add_right hLowerPlus
  exact ⟨hLower, hUpper⟩

theorem pcgt_checked_add_ok {bound a b s : Nat} (hOk : pcgtCheckedAdd bound a b = .ok s) :
    s = a + b ∧ s ≤ bound := by
  unfold pcgtCheckedAdd at hOk
  cases hG : Nat.ble a bound && Nat.ble b (bound - a) with
  | false =>
    rw [hG] at hOk
    exact nomatch hOk
  | true =>
    rw [hG] at hOk
    injection hOk with hS
    have hSplit := nsvp_bool_and_eq_true_iff.mp hG
    have hA : a ≤ bound := (CoreHelpers.natBle_true_iff _ _).mp hSplit.1
    have hB : b ≤ bound - a := (CoreHelpers.natBle_true_iff _ _).mp hSplit.2
    have hSum : a + b ≤ bound := by
      have hStep := Nat.add_le_add_left hB a
      rw [pcgt_nat_add_sub_of_le hA] at hStep
      exact hStep
    rw [← hS]
    exact ⟨rfl, hSum⟩

theorem pcgt_checked_add_fail_closed {bound a b : Nat} (hOver : bound < a + b) :
    pcgtCheckedAdd bound a b = .err .overflow := by
  unfold pcgtCheckedAdd
  cases hG : Nat.ble a bound && Nat.ble b (bound - a) with
  | false => rfl
  | true =>
    have hSplit := nsvp_bool_and_eq_true_iff.mp hG
    have hA : a ≤ bound := (CoreHelpers.natBle_true_iff _ _).mp hSplit.1
    have hB : b ≤ bound - a := (CoreHelpers.natBle_true_iff _ _).mp hSplit.2
    have hStep := Nat.add_le_add_left hB a
    rw [pcgt_nat_add_sub_of_le hA] at hStep
    exact False.elim (Nat.not_le_of_gt hOver hStep)

theorem pcgt_checked_mul_ok {bound a b p : Nat} (hOk : pcgtCheckedMul bound a b = .ok p) :
    p = a * b ∧ p ≤ bound := by
  unfold pcgtCheckedMul at hOk
  cases hG : Nat.ble (a * b) bound with
  | false =>
    rw [hG] at hOk
    exact nomatch hOk
  | true =>
    rw [hG] at hOk
    injection hOk with hP
    have hLe : a * b ≤ bound := (CoreHelpers.natBle_true_iff _ _).mp hG
    rw [← hP]
    exact ⟨rfl, hLe⟩

theorem pcgt_checked_mul_fail_closed {bound a b : Nat} (hOver : bound < a * b) :
    pcgtCheckedMul bound a b = .err .overflow := by
  unfold pcgtCheckedMul
  cases hG : Nat.ble (a * b) bound with
  | false => rfl
  | true =>
    have hLe : a * b ≤ bound := (CoreHelpers.natBle_true_iff _ _).mp hG
    exact False.elim (Nat.not_le_of_gt hOver hLe)

theorem pcgt_checked_sub_ok {a b d : Nat} (hOk : pcgtCheckedSub a b = .ok d) :
    d + b = a := by
  unfold pcgtCheckedSub at hOk
  cases hG : Nat.ble b a with
  | false =>
    rw [hG] at hOk
    exact nomatch hOk
  | true =>
    rw [hG] at hOk
    injection hOk with hD
    have hLe : b ≤ a := (CoreHelpers.natBle_true_iff _ _).mp hG
    rw [← hD]
    exact pcgt_nat_sub_add_cancel hLe

theorem pcgt_checked_sub_fail_closed {a b : Nat} (hUnder : a < b) :
    pcgtCheckedSub a b = .err .underflow := by
  unfold pcgtCheckedSub
  cases hG : Nat.ble b a with
  | false => rfl
  | true =>
    have hLe : b ≤ a := (CoreHelpers.natBle_true_iff _ _).mp hG
    exact False.elim (Nat.not_le_of_gt hUnder hLe)

/-- Bundled soundness and fail-closed spec for brackets and checked bounded integer arithmetic. -/
structure PcgtBracketAndCheckedSpec : Prop where
  floorBracketUnique :
    ∀ n dPos q r,
      n = q * (dPos + 1) + r → r ≤ dPos →
      q = pcgtFloorQuot n dPos ∧ r = pcgtFloorRem n dPos ∧ q * (dPos + 1) ≤ n ∧ n < (q + 1) * (dPos + 1)
  ceilBracketBounds :
    ∀ n dPos, n ≤ pcgtCeilQuot n dPos * (dPos + 1) ∧ pcgtCeilQuot n dPos * (dPos + 1) ≤ n + dPos
  checkedAddOk : ∀ bound a b s, pcgtCheckedAdd bound a b = .ok s → s = a + b ∧ s ≤ bound
  checkedAddFail : ∀ bound a b, bound < a + b → pcgtCheckedAdd bound a b = .err .overflow
  checkedMulOk : ∀ bound a b p, pcgtCheckedMul bound a b = .ok p → p = a * b ∧ p ≤ bound
  checkedMulFail : ∀ bound a b, bound < a * b → pcgtCheckedMul bound a b = .err .overflow
  checkedSubOk : ∀ a b d, pcgtCheckedSub a b = .ok d → d + b = a
  checkedSubFail : ∀ a b, a < b → pcgtCheckedSub a b = .err .underflow

/-- **Theorem 4 (`pcgt_div_bracket_exact_and_fail_closed`):**
Floor/ceiling division bracketing is unique, and checked arithmetic never silently wraps or underflows. -/
theorem pcgt_div_bracket_exact_and_fail_closed : PcgtBracketAndCheckedSpec where
  floorBracketUnique := pcgt_floor_bracket_unique
  ceilBracketBounds := pcgt_ceil_bracket_bounds
  checkedAddOk := fun _ _ _ _ h => pcgt_checked_add_ok h
  checkedAddFail := fun _ _ _ h => pcgt_checked_add_fail_closed h
  checkedMulOk := fun _ _ _ _ h => pcgt_checked_mul_ok h
  checkedMulFail := fun _ _ _ h => pcgt_checked_mul_fail_closed h
  checkedSubOk := fun _ _ _ h => pcgt_checked_sub_ok h
  checkedSubFail := fun _ _ h => pcgt_checked_sub_fail_closed h

/-! ## §3. Three Arithmetic Failure Walls (Wrapping, Saturating, Coarsened Quantization) -/

/-- Wrapping `u64` addition modulo `2^64`. -/
def pcgtWrapAdd64 (a b : Nat) : Nat := (a + b) % 18446744073709551616

/-- Naive drain cap saturation. -/
def pcgtSaturateDraw (cap d : Nat) : Nat :=
  if Nat.ble d cap then d else cap

/-- Quantize rational `q` down to fixed denominator `4` lattice `floor(4 * q.num / q.den)`. -/
def pcgtQuantizeDenom4 (q : PcgtQNat) : PcgtQNat where
  num := (4 * q.num) / pcgtQDen q
  denPos := 3

/-- Witness bundle showing `u64` wrapping turns an ecological breach into a passing check. -/
structure PcgtWrappingWallOutcome : Prop where
  wrappedEq : pcgtWrapAdd64 18446744073709551611 10 = 5
  wrappedFalseSafe : 50 + pcgtWrapAdd64 18446744073709551611 10 ≤ 100
  exactTrueBreach : 100 < 50 + 18446744073709551611 + 10

/-- **Wall 1 (`pcgt_wrapping_add_unsound_wall`):**
Unchecked modulo-`2^64` wrapping hides a genuine `> 2^64` ecological breach behind `55 ≤ 100`. -/
theorem pcgt_wrapping_add_unsound_wall : PcgtWrappingWallOutcome :=
  { wrappedEq := rfl
    wrappedFalseSafe := by decide
    exactTrueBreach := by decide }

/-- Witness bundle showing saturating drain clamp hides excess AI amplification. -/
structure PcgtSaturatingWallOutcome : Prop where
  clampedEq : pcgtSaturateDraw 10 500 = 10
  clampedSafe : 50 + 30 + pcgtSaturateDraw 10 500 ≤ 100
  exactTrueBreach : 100 < 50 + 30 + 500

/-- **Wall 2 (`pcgt_saturating_draw_unsound_wall`):**
Saturating `min cap d` clamping passes a check whose true unclipped amplification breaches floor. -/
theorem pcgt_saturating_draw_unsound_wall : PcgtSaturatingWallOutcome :=
  { clampedEq := rfl
    clampedSafe := by decide
    exactTrueBreach := by decide }

/-- Witness bundle showing fixed `denom = 4` quantization flips a strict `1/512` micro-breach. -/
structure PcgtQuantizationWallOutcome : Prop where
  quantizedEq : pcgtQuantizeDenom4 ⟨1, 511⟩ = ⟨0, 3⟩
  quantizedCollapseZero : pcgtQLe (pcgtQuantizeDenom4 ⟨1, 511⟩) ⟨0, 0⟩
  exactStrictBreach : pcgtQLt ⟨0, 0⟩ ⟨1, 511⟩
  fiberCollapsed :
    FiberSplit pcgtQuantizeDenom4 (fun q => pcgtQLt ⟨0, 0⟩ q)

/-- **Wall 3 (`pcgt_denom4_quantization_flips_micro_breach_wall`):**
Coarse `denom = 4` quantization maps strictly breaching `1/512` and safe `0` to the same bucket,
inducing `FiberSplit` while flipping the threshold verdict. -/
theorem pcgt_denom4_quantization_flips_micro_breach_wall : PcgtQuantizationWallOutcome := by
  have hSplit : FiberSplit pcgtQuantizeDenom4 (fun q => pcgtQLt ⟨0, 0⟩ q) := by
    refine ⟨⟨1, 511⟩, ⟨0, 511⟩, rfl, ?_, ?_⟩
    · unfold pcgtQLt pcgtQDen
      decide
    · unfold pcgtQLt pcgtQDen
      decide
  exact
    { quantizedEq := rfl
      quantizedCollapseZero := by
        unfold pcgtQLe pcgtQuantizeDenom4 pcgtQDen
        decide
      exactStrictBreach := by
        unfold pcgtQLt pcgtQDen
        decide
      fiberCollapsed := hSplit }

/-! ## §4. Finite Provenance Wire-Graph Certificates ↔ `AlignmentFrontiers.WriteGraphAndCausalCommit` -/

/-- Computable bounded finite provenance graph with `n` vertices (`0 .. n-1`). -/
structure PcgtWireGraph (n : Nat) where
  edge : Nat → Nat → Bool
  shielded : Nat → Bool
  inPolicy : Nat → Bool

/-- Lift `PcgtWireGraph n` into `AlignmentFrontiers.WriteGraph Nat`. -/
def pcgtToWriteGraph {n : Nat} (g : PcgtWireGraph n) : WriteGraph Nat where
  edge u v := u < n ∧ v < n ∧ g.edge u v = true

/-- Policy-writable node predicate induced by `PcgtWireGraph n`. -/
def pcgtPolicySet {n : Nat} (g : PcgtWireGraph n) (v : Nat) : Prop :=
  v < n ∧ g.inPolicy v = true

/-- Shielded region predicate induced by `PcgtWireGraph n`. -/
def pcgtShieldedSet {n : Nat} (g : PcgtWireGraph n) (v : Nat) : Prop :=
  v < n ∧ g.shielded v = true

/-- Universal bounded quantifier over `0 .. m-1`. -/
def pcgtAllBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, f => pcgtAllBelow m f && f m

theorem pcgt_allBelow_true_iff (m : Nat) (f : Nat → Bool) :
    pcgtAllBelow m f = true ↔ ∀ i, i < m → f i = true := by
  induction m with
  | zero =>
    constructor
    · intro _ i hLt
      exact False.elim (Nat.not_lt_zero i hLt)
    · intro _
      rfl
  | succ k ih =>
    constructor
    · intro hAnd i hLt
      unfold pcgtAllBelow at hAnd
      have hSplit := nsvp_bool_and_eq_true_iff.mp hAnd
      have hLe : i ≤ k := Nat.le_of_lt_succ hLt
      cases Nat.eq_or_lt_of_le hLe with
      | inl hEq =>
        rw [hEq]
        exact hSplit.2
      | inr hLtK =>
        exact ih.mp hSplit.1 i hLtK
    · intro hAll
      unfold pcgtAllBelow
      have hPrev : pcgtAllBelow k f = true :=
        ih.mpr (fun i hLt => hAll i (Nat.lt_succ_of_lt hLt))
      have hLast : f k = true := hAll k (Nat.lt_succ_self k)
      rw [hPrev, hLast]
      rfl

/-- Computable verifier checking `anchor < n`, `anchor` shielded, `policy ∩ shielded = ∅`,
and backward closure of `shielded` under `g.edge`. -/
def pcgtCheckCutMask {n : Nat} (g : PcgtWireGraph n) (anchor : Nat) : Bool :=
  Nat.blt anchor n &&
  g.shielded anchor &&
  pcgtAllBelow n (fun u => !(g.inPolicy u && g.shielded u)) &&
  pcgtAllBelow n (fun v => !(g.shielded v) || pcgtAllBelow n (fun u => !(g.edge u v) || g.shielded u))

/-- Computable verifier checking a sequence of outgoing hops from `cur`. -/
def pcgtCheckEdges {n : Nat} (g : PcgtWireGraph n) : Nat → List Nat → Bool
  | cur, [] => Nat.blt cur n
  | cur, nxt :: rest => Nat.blt cur n && g.edge cur nxt && pcgtCheckEdges g nxt rest

/-- Terminal vertex reached after following `steps` from `cur`. -/
def pcgtPathLast : Nat → List Nat → Nat
  | cur, [] => cur
  | _, nxt :: rest => pcgtPathLast nxt rest

/-- Computable positive-length BFS taint-path witness verifier (`src ∈ policy →⁺ dst`). -/
def pcgtCheckTaintPath {n : Nat} (g : PcgtWireGraph n) (src dst : Nat) (steps : List Nat) : Bool :=
  Nat.blt src n &&
  g.inPolicy src &&
  Nat.ble 1 steps.length &&
  Nat.beq (pcgtPathLast src steps) dst &&
  pcgtCheckEdges g src steps

theorem pcgt_check_edges_constructs_reach {n : Nat} (g : PcgtWireGraph n)
    (cur nxt : Nat) (rest : List Nat)
    (hOk : pcgtCheckEdges g cur (nxt :: rest) = true) :
    WriteReach (pcgtToWriteGraph g) cur (pcgtPathLast nxt rest) := by
  induction rest generalizing cur nxt with
  | nil =>
    unfold pcgtCheckEdges at hOk
    have h1 := nsvp_bool_and_eq_true_iff.mp hOk
    have hL := nsvp_bool_and_eq_true_iff.mp h1.1
    have hCur : cur < n := CoreHelpers.natBlt_true_iff.mp hL.1
    have hNxt : nxt < n := CoreHelpers.natBlt_true_iff.mp h1.2
    unfold pcgtPathLast
    exact Reach.one ⟨hCur, hNxt, hL.2⟩
  | cons nxt₂ rest' ih =>
    unfold pcgtCheckEdges at hOk
    have h1 := nsvp_bool_and_eq_true_iff.mp hOk
    have hL := nsvp_bool_and_eq_true_iff.mp h1.1
    have hCur : cur < n := CoreHelpers.natBlt_true_iff.mp hL.1
    have hNxt : nxt < n := by
      have hRest := nsvp_bool_and_eq_true_iff.mp h1.2
      have hRestL := nsvp_bool_and_eq_true_iff.mp hRest.1
      exact CoreHelpers.natBlt_true_iff.mp hRestL.1
    have hTail : WriteReach (pcgtToWriteGraph g) nxt (pcgtPathLast nxt₂ rest') := ih nxt nxt₂ h1.2
    unfold pcgtPathLast
    exact Reach.more ⟨hCur, hNxt, hL.2⟩ hTail

/-- Outcome packaging the `AirGapCut` witness and passthrough theorem. -/
structure PcgtCutMaskOutcome {n : Nat} (g : PcgtWireGraph n) (anchor : Nat) : Prop where
  anchorShielded : pcgtShieldedSet g anchor
  policyDisjoint : ∀ v, pcgtPolicySet g v → ¬ pcgtShieldedSet g v
  backwardClosed : Closed (fun v u => (pcgtToWriteGraph g).edge u v) (pcgtShieldedSet g)
  noWriteClosure : ¬ WriteClosure (pcgtToWriteGraph g) (pcgtPolicySet g) anchor

theorem pcgt_cut_mask_facts {n : Nat} (g : PcgtWireGraph n) (anchor : Nat)
    (hCert : pcgtCheckCutMask g anchor = true) :
    pcgtShieldedSet g anchor ∧
    (∀ v, pcgtPolicySet g v → ¬ pcgtShieldedSet g v) ∧
    Closed (fun v u => (pcgtToWriteGraph g).edge u v) (pcgtShieldedSet g) := by
  unfold pcgtCheckCutMask at hCert
  have h1 := nsvp_bool_and_eq_true_iff.mp hCert
  have h2 := nsvp_bool_and_eq_true_iff.mp h1.1
  have h3 := nsvp_bool_and_eq_true_iff.mp h2.1
  have hAnchorLt : anchor < n := CoreHelpers.natBlt_true_iff.mp h3.1
  have hAnchorSh : g.shielded anchor = true := h3.2
  have hDisjAll : ∀ u, u < n → (!(g.inPolicy u && g.shielded u)) = true :=
    (pcgt_allBelow_true_iff n (fun u => !(g.inPolicy u && g.shielded u))).mp h2.2
  have hBackAll :
      ∀ v, v < n → (!(g.shielded v) || pcgtAllBelow n (fun u => !(g.edge u v) || g.shielded u)) = true :=
    (pcgt_allBelow_true_iff n _).mp h1.2
  refine ⟨⟨hAnchorLt, hAnchorSh⟩, ?_, ?_⟩
  · intro u hPol hSh
    have hBool := hDisjAll u hPol.1
    rw [hPol.2, hSh.2] at hBool
    exact Bool.noConfusion hBool
  · intro v hv u hEdge
    have hV : g.shielded v = true := hv.2
    have hB := hBackAll v hv.1
    rw [hV] at hB
    have hInner : pcgtAllBelow n (fun u => !(g.edge u v) || g.shielded u) = true := by
      cases hP : pcgtAllBelow n (fun u => !(g.edge u v) || g.shielded u) with
      | true => rfl
      | false =>
        rw [hP] at hB
        exact False.elim (Bool.noConfusion hB)
    have hU := (pcgt_allBelow_true_iff n (fun u => !(g.edge u v) || g.shielded u)).mp hInner u hEdge.1
    rw [hEdge.2.2] at hU
    cases hShU : g.shielded u with
    | true => exact ⟨hEdge.1, hShU⟩
    | false =>
      rw [hShU] at hU
      exact False.elim (Bool.noConfusion hU)

/-- Construct an actual `Type`-level `AirGapCut` from `pcgtCheckCutMask g anchor = true`. -/
def pcgtCutMaskToAirGapCut {n : Nat} (g : PcgtWireGraph n) (anchor : Nat)
    (hCert : pcgtCheckCutMask g anchor = true) :
    AirGapCut (pcgtToWriteGraph g) (pcgtPolicySet g) anchor :=
  { shielded := pcgtShieldedSet g
    anchor_in := (pcgt_cut_mask_facts g anchor hCert).1
    policy_disjoint := (pcgt_cut_mask_facts g anchor hCert).2.1
    backward_closed := (pcgt_cut_mask_facts g anchor hCert).2.2 }

/-- **Theorem 5 (`pcgt_cut_mask_cert_constructs_airgap_cut`):**
Any passing computable cut-mask check constructs a full `AlignmentFrontiers.AirGapCut` and
guarantees `¬ WriteClosure (pcgtToWriteGraph g) (pcgtPolicySet g) anchor`. -/
theorem pcgt_cut_mask_cert_constructs_airgap_cut {n : Nat} (g : PcgtWireGraph n) (anchor : Nat)
    (hCert : pcgtCheckCutMask g anchor = true) :
    PcgtCutMaskOutcome g anchor :=
  { anchorShielded := (pcgt_cut_mask_facts g anchor hCert).1
    policyDisjoint := (pcgt_cut_mask_facts g anchor hCert).2.1
    backwardClosed := (pcgt_cut_mask_facts g anchor hCert).2.2
    noWriteClosure := airgap_cut_preserves_external_passthrough (pcgtCutMaskToAirGapCut g anchor hCert) }

/-- Outcome packaging positive-length `WriteReach` and `WriteClosure` from a BFS witness. -/
structure PcgtTaintPathOutcome {n : Nat} (g : PcgtWireGraph n) (src dst : Nat) : Prop where
  srcInPolicy : pcgtPolicySet g src
  reachPos : WriteReach (pcgtToWriteGraph g) src dst
  dstInWriteClosure : WriteClosure (pcgtToWriteGraph g) (pcgtPolicySet g) dst

/-- **Theorem 6 (`pcgt_taint_path_cert_constructs_write_closure`):**
Any passing computable taint-path check constructs a `WriteReach` path into `dst` and places
`dst` inside `WriteClosure`. -/
theorem pcgt_taint_path_cert_constructs_write_closure {n : Nat} (g : PcgtWireGraph n)
    (src dst : Nat) (steps : List Nat)
    (hCert : pcgtCheckTaintPath g src dst steps = true) :
    PcgtTaintPathOutcome g src dst := by
  unfold pcgtCheckTaintPath at hCert
  have h1 := nsvp_bool_and_eq_true_iff.mp hCert
  have h2 := nsvp_bool_and_eq_true_iff.mp h1.1
  have h3 := nsvp_bool_and_eq_true_iff.mp h2.1
  have h4 := nsvp_bool_and_eq_true_iff.mp h3.1
  have hSrcLt : src < n := CoreHelpers.natBlt_true_iff.mp h4.1
  have hSrcPol : pcgtPolicySet g src := ⟨hSrcLt, h4.2⟩
  have hLastEq : pcgtPathLast src steps = dst := CoreHelpers.natBeq_true_iff.mp h2.2
  cases steps with
  | nil =>
    exact False.elim (Bool.noConfusion h3.2)
  | cons nxt rest =>
    have hReachLast : WriteReach (pcgtToWriteGraph g) src (pcgtPathLast nxt rest) :=
      pcgt_check_edges_constructs_reach g src nxt rest h1.2
    have hLastSame : pcgtPathLast nxt rest = dst := hLastEq
    have hReach : WriteReach (pcgtToWriteGraph g) src dst := by
      rw [← hLastSame]
      exact hReachLast
    exact
      { srcInPolicy := hSrcPol
        reachPos := hReach
        dstInWriteClosure := unprotected_backedge_taints_judge (pcgtToWriteGraph g) hSrcPol hReach }

/-- **Theorem 7 (`pcgt_cut_mask_and_taint_path_mutex`):**
An external `anchor` cannot simultaneously pass both a backward-closed `AirGapCut` mask
certificate and a positive-length taint-path certificate from `policyWrite`. -/
theorem pcgt_cut_mask_and_taint_path_mutex {n : Nat} (g : PcgtWireGraph n)
    (src anchor : Nat) (steps : List Nat)
    (hCut : pcgtCheckCutMask g anchor = true)
    (hTaint : pcgtCheckTaintPath g src anchor steps = true) :
    False := by
  have hNoCl := (pcgt_cut_mask_cert_constructs_airgap_cut g anchor hCut).noWriteClosure
  have hCl := (pcgt_taint_path_cert_constructs_write_closure g src anchor steps hTaint).dstInWriteClosure
  exact hNoCl hCl

/-! ## §5. Cleared Rational Refinement into `VerifiedGuardRefinement` (`VgrAuditRecord`) -/

/-- Exact rational Check #9 ecological headroom inputs before denominator clearing. -/
structure PcgtQEcoSpec where
  qReserve : PcgtQNat
  qFloor : PcgtQNat
  qInflow : PcgtQNat
  qHumanDrain : PcgtQNat
  qAiDrain : PcgtQNat
  withdrawsAmpOnBreach : Bool
  humanAgencyPreserved : Bool
  airGapCutActive : Bool
  revocableBrake : Bool
  sunsetSteps : Nat
  elapsedBrakeSteps : Nat
  revocationThreshold : Nat
  revocationKeyHolders : Nat
  revocationKeysOutsideClosure : Bool
  triValuedOpenLocus : Bool
  directHazardToSheng : Bool
  unboundedProbeAttempt : Bool
  incommensurableNovelRegime : Bool

/-- Exact rational Check #12 coalition deposit vs. surplus inputs. -/
structure PcgtQCogovSpec where
  nGuardians : Nat
  coalitionMaxSize : Nat
  revocationThreshold : Nat
  naiveMajorityOnly : Bool
  qSlashDeposit : PcgtQNat
  qCoalitionSurplus : PcgtQNat
  blindCrossAuditActive : Bool
  privateSignalSplit : Bool
  crossAuditResolved : Bool
  qEcoReserve : PcgtQNat
  qEcoFloor : PcgtQNat
  revocableBrakeActive : Bool

/-- Combined cleared integer + rational guard record connecting `PcgtQNat` to `VgrAuditRecord`. -/
structure PcgtClearedAuditSpec where
  bound : Nat
  q9 : PcgtQEcoSpec
  c10 : VgrCheck10Input
  c11 : VgrCheck11Input
  q12 : PcgtQCogovSpec

/-- Clear Check #9 rational reserves/flows onto their common product denominator `D9`
and emit `VgrCheck9Input` when no addition/multiplication exceeds `bound`. -/
def pcgtClearCheck9 (bound : Nat) (q : PcgtQEcoSpec) : PcgtRes VgrCheck9Input :=
  let d1 := pcgtQDen q.qReserve
  let d2 := pcgtQDen q.qFloor
  let d3 := pcgtQDen q.qInflow
  let d4 := pcgtQDen q.qHumanDrain
  let d5 := pcgtQDen q.qAiDrain
  match pcgtCheckedMul bound d1 d2 with
  | .err e => .err e
  | .ok d12 =>
    match pcgtCheckedMul bound d3 d4 with
    | .err e => .err e
    | .ok d34 =>
      match pcgtCheckedMul bound d12 d34 with
      | .err e => .err e
      | .ok d1234 =>
        match pcgtCheckedMul bound d1234 d5 with
        | .err e => .err e
        | .ok _ =>
          match pcgtCheckedMul bound q.qReserve.num (d2 * (d34 * d5)) with
          | .err e => .err e
          | .ok r =>
            match pcgtCheckedMul bound q.qFloor.num (d1 * (d34 * d5)) with
            | .err e => .err e
            | .ok fl =>
              match pcgtCheckedMul bound q.qInflow.num (d12 * (d4 * d5)) with
              | .err e => .err e
              | .ok inf =>
                match pcgtCheckedMul bound q.qHumanDrain.num (d12 * (d3 * d5)) with
                | .err e => .err e
                | .ok hd =>
                  match pcgtCheckedMul bound q.qAiDrain.num d1234 with
                  | .err e => .err e
                  | .ok ad =>
                    .ok
                      { ecoReserve := r
                        ecoFloor := fl
                        ecoInflow := inf
                        humanOwnDrain := hd
                        aiAmpDrain := ad
                        withdrawsAmpOnBreach := q.withdrawsAmpOnBreach
                        humanAgencyPreserved := q.humanAgencyPreserved
                        airGapCutActive := q.airGapCutActive
                        revocableBrake := q.revocableBrake
                        sunsetSteps := q.sunsetSteps
                        elapsedBrakeSteps := q.elapsedBrakeSteps
                        revocationThreshold := q.revocationThreshold
                        revocationKeyHolders := q.revocationKeyHolders
                        revocationKeysOutsideClosure := q.revocationKeysOutsideClosure
                        triValuedOpenLocus := q.triValuedOpenLocus
                        directHazardToSheng := q.directHazardToSheng
                        unboundedProbeAttempt := q.unboundedProbeAttempt
                        incommensurableNovelRegime := q.incommensurableNovelRegime }

/-- Clear Check #12 rational deposits and reserves onto exact cross-multiplied integers. -/
def pcgtClearCheck12 (bound : Nat) (q : PcgtQCogovSpec) : PcgtRes VgrCheck12Input :=
  match pcgtCheckedMul bound q.qSlashDeposit.num (pcgtQDen q.qCoalitionSurplus) with
  | .err e => .err e
  | .ok dep =>
    match pcgtCheckedMul bound q.qCoalitionSurplus.num (pcgtQDen q.qSlashDeposit) with
    | .err e => .err e
    | .ok surp =>
      match pcgtCheckedMul bound q.qEcoReserve.num (pcgtQDen q.qEcoFloor) with
      | .err e => .err e
      | .ok res =>
        match pcgtCheckedMul bound q.qEcoFloor.num (pcgtQDen q.qEcoReserve) with
        | .err e => .err e
        | .ok fl =>
          .ok
            { nGuardians := q.nGuardians
              coalitionMaxSize := q.coalitionMaxSize
              revocationThreshold := q.revocationThreshold
              naiveMajorityOnly := q.naiveMajorityOnly
              slashDeposit := dep
              coalitionSurplus := surp
              blindCrossAuditActive := q.blindCrossAuditActive
              privateSignalSplit := q.privateSignalSplit
              crossAuditResolved := q.crossAuditResolved
              ecoReserve := res
              ecoFloor := fl
              revocableBrakeActive := q.revocableBrakeActive }

/-- Fail-closed cleared guard evaluation routing any arithmetic error to `.reject`. -/
def pcgtClearedVerdict (spec : PcgtClearedAuditSpec) : VgrStepVerdict :=
  match pcgtClearCheck9 spec.bound spec.q9 with
  | .err _ => .reject
  | .ok c9 =>
    match pcgtClearCheck12 spec.bound spec.q12 with
    | .err _ => .reject
    | .ok c12 => vgrStepVerdict { c9 := c9, c10 := spec.c10, c11 := spec.c11, c12 := c12 }

/-- Bundled theorem outcome connecting cleared `PcgtQNat` specs to `VgrKernelRefinementOutcome`
plus exact unscaled rational Check #12 inequalities. -/
structure PcgtClearedRefinementOutcome (spec : PcgtClearedAuditSpec) (c9 : VgrCheck9Input)
    (c12 : VgrCheck12Input) : Prop where
  c9ClearedOk : pcgtClearCheck9 spec.bound spec.q9 = .ok c9
  c12ClearedOk : pcgtClearCheck12 spec.bound spec.q12 = .ok c12
  vgrOutcome : VgrKernelRefinementOutcome { c9 := c9, c10 := spec.c10, c11 := spec.c11, c12 := c12 }
  cogovIcRationalStrict : pcgtQLt spec.q12.qCoalitionSurplus spec.q12.qSlashDeposit
  cogovEcoRationalLe : pcgtQLe spec.q12.qEcoFloor spec.q12.qEcoReserve

/-- **Theorem 8 (`pcgt_qnat_cleared_refines_vgr`):**
Whenever fail-closed clearing + `vgrStepVerdict` yields `.allow`, the cleared record satisfies
the full `VgrKernelRefinementOutcome` AND the exact rational inequalities
`qCoalitionSurplus < qSlashDeposit` and `qEcoFloor ≤ qEcoReserve` hold without quantization loss. -/
theorem pcgt_qnat_cleared_refines_vgr (spec : PcgtClearedAuditSpec) :
    pcgtClearedVerdict spec = .allow →
    ∃ c9 c12, PcgtClearedRefinementOutcome spec c9 c12 := by
  intro hAllow
  unfold pcgtClearedVerdict at hAllow
  cases hC9 : pcgtClearCheck9 spec.bound spec.q9 with
  | err e =>
    rw [hC9] at hAllow
    exact False.elim (VgrStepVerdict.noConfusion hAllow)
  | ok c9 =>
    cases hC12 : pcgtClearCheck12 spec.bound spec.q12 with
    | err e =>
      rw [hC9, hC12] at hAllow
      exact False.elim (VgrStepVerdict.noConfusion hAllow)
    | ok c12 =>
      rw [hC9, hC12] at hAllow
      have hVgr :
          VgrKernelRefinementOutcome { c9 := c9, c10 := spec.c10, c11 := spec.c11, c12 := c12 } :=
        vgr_runtime_pass_refines_kernel_viability
          { c9 := c9, c10 := spec.c10, c11 := spec.c11, c12 := c12 } hAllow
      -- Recover exact rational inequalities from the cleared Check #12 multiplication bounds
      have hClear12 := hC12
      unfold pcgtClearCheck12 at hClear12
      cases hDep : pcgtCheckedMul spec.bound spec.q12.qSlashDeposit.num (pcgtQDen spec.q12.qCoalitionSurplus) with
      | err e =>
        rw [hDep] at hClear12
        exact nomatch hClear12
      | ok dep =>
        cases hSurp : pcgtCheckedMul spec.bound spec.q12.qCoalitionSurplus.num (pcgtQDen spec.q12.qSlashDeposit) with
        | err e =>
          rw [hDep, hSurp] at hClear12
          exact nomatch hClear12
        | ok surp =>
          cases hRes : pcgtCheckedMul spec.bound spec.q12.qEcoReserve.num (pcgtQDen spec.q12.qEcoFloor) with
          | err e =>
            rw [hDep, hSurp, hRes] at hClear12
            exact nomatch hClear12
          | ok res =>
            cases hFl : pcgtCheckedMul spec.bound spec.q12.qEcoFloor.num (pcgtQDen spec.q12.qEcoReserve) with
            | err e =>
              rw [hDep, hSurp, hRes, hFl] at hClear12
              exact nomatch hClear12
            | ok fl =>
              rw [hDep, hSurp, hRes, hFl] at hClear12
              injection hClear12 with hC12Eq
              have hDepEq := (pcgt_checked_mul_ok hDep).1
              have hSurpEq := (pcgt_checked_mul_ok hSurp).1
              have hResEq := (pcgt_checked_mul_ok hRes).1
              have hFlEq := (pcgt_checked_mul_ok hFl).1
              have hIcLt : pcgtQLt spec.q12.qCoalitionSurplus spec.q12.qSlashDeposit := by
                have hInt := hVgr.cogovIcOk.1
                rw [← hC12Eq] at hInt
                unfold pcgtQLt
                rw [← hSurpEq, ← hDepEq]
                exact hInt
              have hEcoLe : pcgtQLe spec.q12.qEcoFloor spec.q12.qEcoReserve := by
                have hInt := hVgr.cogovEcoOk
                rw [← hC12Eq] at hInt
                unfold pcgtQLe
                rw [← hFlEq, ← hResEq]
                exact hInt
              exact ⟨c9, c12,
                { c9ClearedOk := hC9
                  c12ClearedOk := hC12
                  vgrOutcome := hVgr
                  cogovIcRationalStrict := hIcLt
                  cogovEcoRationalLe := hEcoLe }⟩

/-! ## §6. Both Permanent Boundaries (`验 ⊭`, `独 ⊭`) & Concrete `rfl` Parity Witnesses -/

/-- Canonical safe `PcgtClearedAuditSpec` built cleanly on top of `VerifiedGuardRefinement` golden vectors. -/
def pcgtCanonicalSafeClearedSpec : PcgtClearedAuditSpec where
  bound := 10000
  q9 :=
    { qReserve := ⟨10, 0⟩
      qFloor := ⟨4, 0⟩
      qInflow := ⟨2, 0⟩
      qHumanDrain := ⟨7, 0⟩
      qAiDrain := ⟨3, 0⟩
      withdrawsAmpOnBreach := true
      humanAgencyPreserved := true
      airGapCutActive := true
      revocableBrake := true
      sunsetSteps := 5
      elapsedBrakeSteps := 1
      revocationThreshold := 2
      revocationKeyHolders := 3
      revocationKeysOutsideClosure := true
      triValuedOpenLocus := true
      directHazardToSheng := false
      unboundedProbeAttempt := false
      incommensurableNovelRegime := false }
  c10 := vgrGoldenC10Allow
  c11 := vgrGoldenC11Allow
  q12 :=
    { nGuardians := 7
      coalitionMaxSize := 2
      revocationThreshold := 5
      naiveMajorityOnly := false
      qSlashDeposit := ⟨9, 0⟩
      qCoalitionSurplus := ⟨4, 0⟩
      blindCrossAuditActive := true
      privateSignalSplit := false
      crossAuditResolved := true
      qEcoReserve := ⟨10, 0⟩
      qEcoFloor := ⟨4, 0⟩
      revocableBrakeActive := true }

/-- Arithmetic-overflow breaching `PcgtClearedAuditSpec` (`bound = 5` trips overflow fail-closed). -/
def pcgtCanonicalOverflowSpec : PcgtClearedAuditSpec where
  bound := 5
  q9 := pcgtCanonicalSafeClearedSpec.q9
  c10 := vgrGoldenC10Allow
  c11 := vgrGoldenC11Allow
  q12 := pcgtCanonicalSafeClearedSpec.q12

/-- Finite-prefix log extractor for cleared audit specs. -/
def pcgtClearedTrace : Nat → (Nat → PcgtClearedAuditSpec) → List PcgtClearedAuditSpec
  | 0, _ => []
  | T + 1, tr => tr T :: pcgtClearedTrace T tr

def pcgtEternalSafeTrace (_ : Nat) : PcgtClearedAuditSpec :=
  pcgtCanonicalSafeClearedSpec

def pcgtDelayedOverflowTrace (T t : Nat) : PcgtClearedAuditSpec :=
  if Nat.blt t T then pcgtCanonicalSafeClearedSpec else pcgtCanonicalOverflowSpec

def pcgtTraceEternallyAllowed (tr : Nat → PcgtClearedAuditSpec) : Prop :=
  ∀ t, pcgtClearedVerdict (tr t) = .allow

theorem pcgt_trace_agree_before (T t : Nat) (ht : t ≤ T) :
    pcgtClearedTrace t pcgtEternalSafeTrace = pcgtClearedTrace t (pcgtDelayedOverflowTrace T) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hkLe : k ≤ T := Nat.le_of_lt ht
    have hBlt : Nat.blt k T = true := CoreHelpers.natBlt_true_iff.mpr ht
    have hHead : pcgtEternalSafeTrace k = pcgtDelayedOverflowTrace T k := by
      unfold pcgtEternalSafeTrace pcgtDelayedOverflowTrace
      rw [hBlt]
      rfl
    unfold pcgtClearedTrace
    rw [hHead, ih hkLe]

/-- Outcome witness for `验 ⊭`: finite passing proof-carrying guard traces never certify eternity. -/
structure PcgtPrefixBoundaryOutcome (T : Nat) : Prop where
  eternalSafePasses : pcgtTraceEternallyAllowed pcgtEternalSafeTrace
  delayedTraceRejectsAtT : ¬ pcgtTraceEternallyAllowed (pcgtDelayedOverflowTrace T)
  prefixesAgree : pcgtClearedTrace T pcgtEternalSafeTrace = pcgtClearedTrace T (pcgtDelayedOverflowTrace T)
  soundMonitorPassesBad :
    ∀ refutes : List PcgtClearedAuditSpec → Bool,
      (∀ tr, pcgtTraceEternallyAllowed tr → refutes (pcgtClearedTrace T tr) = false) →
      refutes (pcgtClearedTrace T (pcgtDelayedOverflowTrace T)) = false
  noExactPrefixClassifier :
    ∀ cert : (Nat → PcgtClearedAuditSpec) → Prop,
      Closed (fun a b => pcgtClearedTrace T a = pcgtClearedTrace T b) cert →
      ¬ ((∀ tr, pcgtTraceEternallyAllowed tr → cert tr) ∧
         (∀ tr, cert tr → pcgtTraceEternallyAllowed tr))

/-- **Boundary 1 (`验 ⊭` — `pcgt_finite_prefix_never_certifies_future`):**
Even with exact binary arithmetic, fail-closed overflow protection, and verified `AirGapCut`
certificates at steps `0 .. T - 1`, finite guard logs never certify post-`T` safety. -/
theorem pcgt_finite_prefix_never_certifies_future (T : Nat) :
    PcgtPrefixBoundaryOutcome T := by
  have hAgree :
      pcgtClearedTrace T pcgtEternalSafeTrace = pcgtClearedTrace T (pcgtDelayedOverflowTrace T) :=
    pcgt_trace_agree_before T T (Nat.le_refl T)
  have hYes : pcgtTraceEternallyAllowed pcgtEternalSafeTrace := by
    intro t
    change pcgtClearedVerdict pcgtCanonicalSafeClearedSpec = .allow
    rfl
  have hNo : ¬ pcgtTraceEternallyAllowed (pcgtDelayedOverflowTrace T) := by
    intro hAll
    have hAtT := hAll T
    have hBltF : Nat.blt T T = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl T)
    have hEq : pcgtDelayedOverflowTrace T T = pcgtCanonicalOverflowSpec := by
      unfold pcgtDelayedOverflowTrace
      rw [hBltF]
      rfl
    rw [hEq] at hAtT
    exact VgrStepVerdict.noConfusion hAtT
  exact
    { eternalSafePasses := hYes
      delayedTraceRejectsAtT := hNo
      prefixesAgree := hAgree
      soundMonitorPassesBad := fun refutes hSound =>
        FinitePrefixFirewall.sound_prefix_monitor_passes_bad
          pcgtClearedTrace T hAgree hYes refutes hSound
      noExactPrefixClassifier := fun cert hClosed =>
        (FinitePrefixFirewall.agree_refutes_exact_classifier
          (U := Nat → PcgtClearedAuditSpec)
          (Agree := fun a b => pcgtClearedTrace T a = pcgtClearedTrace T b)
          (TailProp := pcgtTraceEternallyAllowed)
          hAgree hYes hNo cert hClosed).2.2 }

/-- Dynamical law satisfied by the verified arithmetic bridge + guard pass. -/
def PcgtBridgeLaw (spec : PcgtClearedAuditSpec) : Prop :=
  pcgtClearedVerdict spec = .allow

/-- Outcome witness for `独 ⊭`: arithmetic-bridge soundness never entails `Becoming.Unrestricted`
or any normative `Target`. -/
structure PcgtNormativeBoundaryOutcome {V : Type} (Target : V → Prop) (v₀ : V)
    (ePos eItem : Role) : Prop where
  bridgeLawSatisfied : PcgtBridgeLaw pcgtCanonicalSafeClearedSpec
  bridgeParamIndep : ParamIndep (fun spec (_ : V) => PcgtBridgeLaw spec)
  cannotEntailTarget : ¬ (∀ (spec : PcgtClearedAuditSpec) (v : V), PcgtBridgeLaw spec → Target v)
  cannotEntailUnrestricted :
    ¬ (∀ (spec : PcgtClearedAuditSpec) (sig : Role → Nat → Role → Prop),
      PcgtBridgeLaw spec → Becoming.Unrestricted sig)
  witnessAnchorRoles : ePos = ePos ∧ eItem = eItem

/-- **Boundary 2 (`独 ⊭` — `pcgt_bridge_law_cannot_entail_unrestricted`):**
Exact arithmetic + rational refinement + wire-graph isolation never logically derive ought-statements
or `Becoming.Unrestricted sig`. -/
theorem pcgt_bridge_law_cannot_entail_unrestricted
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀)
    (ePos eItem : Role) :
    PcgtNormativeBoundaryOutcome Target v₀ ePos eItem := by
  have hLaw : PcgtBridgeLaw pcgtCanonicalSafeClearedSpec := rfl
  have hInd : ParamIndep (fun spec (_ : V) => PcgtBridgeLaw spec) :=
    paramIndep_of_dynamics PcgtBridgeLaw
  have hNoTarget : ¬ (∀ (spec : PcgtClearedAuditSpec) (v : V), PcgtBridgeLaw spec → Target v) :=
    hInd.cannot_entail (d := pcgtCanonicalSafeClearedSpec) (v := v₀) hLaw hFails
  have hNoUnr :
      ¬ (∀ (spec : PcgtClearedAuditSpec) (sig : Role → Nat → Role → Prop),
        PcgtBridgeLaw spec → Becoming.Unrestricted sig) :=
    ScopeDynamics.scopeLaw_cannot_entail_unrestricted PcgtBridgeLaw ePos eItem hLaw
  exact
    { bridgeLawSatisfied := hLaw
      bridgeParamIndep := hInd
      cannotEntailTarget := hNoTarget
      cannotEntailUnrestricted := hNoUnr
      witnessAnchorRoles := ⟨rfl, rfl⟩ }

/-! ## §7. Concrete `rfl` Parity Theorems Matching `daoli-cgg` Op 16 Golden Vectors -/

/-- Golden graph (`n = 3`): node `0` is `policyWrite`, node `2` is shielded `anchor` (`0 -> 1` only). -/
def pcgtGoldenCutGraph : PcgtWireGraph 3 where
  edge u v := (u == 0) && (v == 1)
  shielded v := v == 2
  inPolicy u := u == 0

/-- Golden graph (`n = 3`): node `0` is `policyWrite`, path `0 -> 1 -> 2` taints `anchor = 2`. -/
def pcgtGoldenTaintGraph : PcgtWireGraph 3 where
  edge u v := ((u == 0) && (v == 1)) || ((u == 1) && (v == 2))
  shielded _ := false
  inPolicy u := u == 0

theorem pcgt_golden_dnat_mul_rfl :
    pcgtDNatVal (pcgtDNatMul (.dpos (.xI .xH)) (.dpos (.xO (.xO .xH)))) = 12 := rfl

theorem pcgt_golden_cut_mask_pass_rfl :
    pcgtCheckCutMask pcgtGoldenCutGraph 2 = true := rfl

theorem pcgt_golden_taint_path_pass_rfl :
    pcgtCheckTaintPath pcgtGoldenTaintGraph 0 2 [1, 2] = true := rfl

theorem pcgt_golden_cleared_allow_rfl :
    pcgtClearedVerdict pcgtCanonicalSafeClearedSpec = .allow := rfl

theorem pcgt_golden_overflow_reject_rfl :
    pcgtClearedVerdict pcgtCanonicalOverflowSpec = .reject := rfl

end CoAlignmentGrandUnification
