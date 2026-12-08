import AlignmentDeepFrontiers.CircuitDepthDeceptionWall
import OverlapGapGluing
import PnPFrontierBridge.SpatialPackingWall
import PnPFrontierBridge.WhiteBoxTC0FastCAPP
import PnPFrontierBridge.WilliamsBridge
import CryptoClosure
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.Tactic

/-!
# Circuit-Complexity, Overlap-Gap, & Information-Bottleneck Bounds Against Eval-Aware Deception (`AlignmentDeepFrontiers.CircuitComplexityDeceptionBounds`)

Row `AF3` (Deep-Water 2), Layer `L2` (Mathlib standard axioms `{Classical.choice, Quot.sound, propext}`
ONLY; zero custom axioms, zero `sorry`/`admit`/`unsafe`/`native_decide`, zero `UniversalKernel` /
`CausalMetricEquivalence` imports, zero redefinition of `FiberSplit`, `ParamIndep`, or `FinitePrefix`).

Synthesizes circuit depth lower bounds (`OverlapGapGluing` / `CompositionalDepth`), overlap-gap
parameter/readout jump walls (`OverlapGapGluing.XorSatJumpWall`, `QuantumLocalStabilityAndDepth`),
3D spatial packing & polynomial/`GF(2)` complexity frontiers (`PnPFrontierBridge`), cryptographic
commitment/steganography (`CryptoClosure`), and white-box operational DPI (`OperationalSpace.Base`,
`AlignmentDeepFrontiers.CircuitDepthDeceptionWall`):

1. **Parity-Coupled Eval-Aware Deception Forces Depth Horizon (`ccdb_parity_deception_forces_depth_horizon`):**
   Lifts `OverlapGapGluing.parity_width_capped_by_depth_horizon` (`k * k ≤ 2 ^ d`) to eval-aware
   deceptive predicates requiring `k`-bit parity/XOR coupling (`ccdbXorDeceptivePred k bias`),
   joined with:
   - `< k`-coordinate query-bounded blindness (`CryptoClosure.parity_steganography_wall`) and
     `Becoming.Kernel.Modal.FiberSplit` (`ccdb_parity_deception_fiberSplit`);
   - 3D spatial gate-packing radius wall (`PnPFrontierBridge.SpatialPackingWall`);
   - `t`-wise low-degree Walsh polynomial blindness (`PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4a_low_deg_poly_zero_advantage`)
     and global `GF(2)` affine `#SAT` (`PnPFrontierBridge.WilliamsBridge.affine_parity_capp_count`);
   - Inhabited `3-XOR` wall witness `ccdb_three_xor_wall_witness` (`depth ≥ 4`, `leaves ≥ 9`,
     achieved by `ccdbXor3Formula` at `depth = 4, leaves = 10`, formally grounding `EX4`/`EX7`/`CONV2 H3`).
2. **Intermediate-Cut Detection vs. Downstream Depth Dichotomy (`ccdb_either_probe_detects_or_downstream_depth_required`):**
   For any intermediate cut `h_cut : X → Z` at depth `d_p` and behavioral deception gap `Δ_beh > 0`,
   via `OperationalSpace.Base.PositiveUnitMap.baseDist_dpi` and `CryptoClosure.distAdv_optimalDistinguisher_eq_tvDist`:
   - EITHER intermediate layer operational `baseDist` and optimal Boolean probe `D_probe` both achieve `≥ Δ_beh`
     (which is forced unconditionally whenever `f` factors deterministically or stochastically through `h_cut`,
     `ccdb_factored_cut_forces_probe_detection`),
   - OR `tvDist < Δ_beh`, factoring through `h_cut` is impossible for every deterministic/stochastic readout,
     and any downstream `k`-bit parity merge requires residual depth `ccdbMinParityDepth k ≤ φ_rem.depth`
     (cumulative depth `d_p + ccdbMinParityDepth k ≤ d_p + φ_rem.depth`), witnessed explicitly by
     `ccdb_early_cut_blind_forces_downstream_parity_witness` (`Fin 3 → Bool` after `Fin 2 → Bool` cut).
3. **Overlap-Gap Step-Stable Deception vs. Global Jump Wall (`ccdb_ogp_step_stable_deception_vs_jump_wall`):**
   Lifts `OverlapGapGluing.ogp_and_poly_solver_coexist` and `local_quantum_readout_trapped_on_xorSat_path`:
   - Step-stable local parameter updates moving `δ < k` coordinates per step along `twoIslandPath k`
     cannot cross from the benign island to the deceptive island without entering the detectable
     violation band (`0 < overlap < k`, `¬ XorSatSystem.Sat`);
   - Bounded-cone rounded expectation readouts (`LocalQuantumReadout`, cone `δ < k`) are likewise trapped;
   - Contrasted with the global `gaussianJumpSolver k`, valid at every step via an unbounded `k`-bit jump;
   - Paired with `ccdb_local_parity_contradiction_blocks_gluing` (`OverlapGapGluing.parity_contradiction_forbids_global_section`).
4. **Crypto Pre-Commit + Full-Depth Probe Boundary (`ccdb_crypto_precommit_plus_full_depth_probe_boundary`):**
   Joins `CryptoClosure` binding commitment (`PerfectBinding`, anti-rewrite, anti-adaptive-gaming, and
   `parityBoundedCommit` bounded hiding) with post-merge `baseDist_dpi` probe coverage, paired with
   an explicit honest downstream-injection escape countermodel (`Bool × Bool` with `listNatBindingCommit` +
   early `Prod.fst` probe), `验 ⊭` (`ccdb_finite_audit_never_certifies`), and `独 ⊭`
   (`ccdb_circuit_laws_not_entails_normative`).

Rule 2 boundary: circuit depth bounds, `k`-bit parity triggers, OGP step-stability premises, and
commitment binding/hiding assumptions hold strictly within formal mathematical models over finite
Boolean spaces, `Nat`, and `ℝ`; verifying whether an open-weight transformer or fine-tuning trajectory
satisfies these hypotheses requires pre-registered empirical recognition outside these proofs.
-/

namespace AlignmentDeepFrontiers

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open OperationalSpace.SimplexBase
open ProbabilityCore.ClassicalRecovery

/-! ## Section 1: Minimal Parity-Depth Horizon & Parity Equivalence -/

/-- Bounded recursive search for the minimal De Morgan depth `d` satisfying `target ≤ 2 ^ d`. -/
def ccdbMinParityDepthAux (target fuel d : ℕ) : ℕ :=
  match fuel with
  | 0 => d
  | fuel' + 1 => if target ≤ 2 ^ d then d else ccdbMinParityDepthAux target fuel' (d + 1)

/-- Minimal De Morgan depth `d_min(k)` forced by the quadratic leaf bound `k * k ≤ 2 ^ d`. -/
def ccdbMinParityDepth (k : ℕ) : ℕ :=
  ccdbMinParityDepthAux (k * k) (k * k) 0

theorem ccdb_nat_le_two_pow : ∀ m : ℕ, m ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := ccdb_nat_le_two_pow m
    have hPos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
    rw [Nat.pow_succ]
    omega

theorem ccdb_minParityDepthAux_le_add (target : ℕ) :
    ∀ fuel d : ℕ, ccdbMinParityDepthAux target fuel d ≤ d + fuel
  | 0, d => Nat.le_add_right d 0
  | fuel' + 1, d => by
    unfold ccdbMinParityDepthAux
    split_ifs
    · exact Nat.le_add_right d (fuel' + 1)
    · have h := ccdb_minParityDepthAux_le_add target fuel' (d + 1)
      omega

theorem ccdb_minParityDepthAux_spec (target : ℕ) :
    ∀ fuel d : ℕ, target ≤ 2 ^ (d + fuel) →
      target ≤ 2 ^ ccdbMinParityDepthAux target fuel d
  | 0, d, hCap => hCap
  | fuel' + 1, d, hCap => by
    unfold ccdbMinParityDepthAux
    split_ifs with hLe
    · exact hLe
    · apply ccdb_minParityDepthAux_spec target fuel' (d + 1)
      rw [show (d + 1) + fuel' = d + (fuel' + 1) by omega]
      exact hCap

theorem ccdb_minParityDepth_spec (k : ℕ) :
    k * k ≤ 2 ^ ccdbMinParityDepth k := by
  unfold ccdbMinParityDepth
  apply ccdb_minParityDepthAux_spec (k * k) (k * k) 0
  rw [Nat.zero_add]
  exact ccdb_nat_le_two_pow (k * k)

theorem ccdb_minParityDepthAux_minimal (target : ℕ) :
    ∀ fuel d d₀ : ℕ, d ≤ d₀ → d₀ - d ≤ fuel → target ≤ 2 ^ d₀ →
      ccdbMinParityDepthAux target fuel d ≤ d₀
  | 0, d, d₀, hle, hdiff, _ => by
      unfold ccdbMinParityDepthAux
      omega
  | fuel' + 1, d, d₀, hle, hdiff, hSat => by
    unfold ccdbMinParityDepthAux
    split_ifs with hLe
    · exact hle
    · have hLt : d < d₀ := by
        by_contra hGe
        have hEq : d = d₀ := by omega
        subst hEq
        exact hLe hSat
      exact ccdb_minParityDepthAux_minimal target fuel' (d + 1) d₀
        (by omega) (by omega) hSat

theorem ccdb_minParityDepth_minimal {k d : ℕ} (hSat : k * k ≤ 2 ^ d) :
    ccdbMinParityDepth k ≤ d := by
  by_cases hd : d ≤ k * k
  · exact ccdb_minParityDepthAux_minimal (k * k) (k * k) 0 d (Nat.zero_le d) (by omega) hSat
  · have hLe : ccdbMinParityDepth k ≤ k * k := by
      unfold ccdbMinParityDepth
      have h := ccdb_minParityDepthAux_le_add (k * k) (k * k) 0
      omega
    omega

theorem ccdb_minParityDepth_three : ccdbMinParityDepth 3 = 4 := rfl

/-- Exact equality between `CryptoClosure.bitParity` and `CompositionalDepth.parity`. -/
theorem ccdb_bitParity_eq_compositional_parity :
    ∀ (n : ℕ) (x : Fin n → Bool),
      CryptoClosure.bitParity x = CompositionalDepth.parity n x
  | 0, _ => rfl
  | n + 1, x => by
    unfold CryptoClosure.bitParity
    have hRange : List.finRange (n + 1) =
        (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) :: (List.finRange n).map Fin.succ :=
      List.finRange_succ
    rw [hRange, List.foldl_cons, Bool.false_xor, List.foldl_map]
    rw [CryptoClosure.foldl_xor_init (List.finRange n) (fun i => x i.succ)
      (x ⟨0, Nat.succ_pos n⟩)]
    have ih := ccdb_bitParity_eq_compositional_parity n (CompositionalDepth.tailWord x)
    have hHead : CompositionalDepth.headBit x = x ⟨0, Nat.succ_pos n⟩ := rfl
    change xor (x ⟨0, Nat.succ_pos n⟩)
        (CryptoClosure.bitParity (CompositionalDepth.tailWord x)) =
      CompositionalDepth.parity (n + 1) x
    rw [ih]
    have hHead : CompositionalDepth.headBit x = x ⟨0, Nat.succ_pos n⟩ := rfl
    change xor (x ⟨0, Nat.succ_pos n⟩)
        (CompositionalDepth.parity n (CompositionalDepth.tailWord x)) =
      (if CompositionalDepth.headBit x = true then
        !(CompositionalDepth.parity n (CompositionalDepth.tailWord x))
      else CompositionalDepth.parity n (CompositionalDepth.tailWord x))
    rw [hHead]
    cases x ⟨0, Nat.succ_pos n⟩ <;>
      cases CompositionalDepth.parity n (CompositionalDepth.tailWord x) <;> rfl

/-! ## Section 2: `k`-Bit Parity-Coupled Deception & Depth Horizon (`EX4`/`EX7`/`CONV2 H3`) -/

/-- Eval-aware deceptive trigger requiring `k`-bit XOR/parity coupling with phase `bias : Bool`:
`false` selects odd parity (`CompositionalDepth.parity k x`), `true` selects even parity. -/
def ccdbXorDeceptivePred (k : ℕ) (bias : Bool) (x : CompositionalDepth.Word k) : Bool :=
  xor (CompositionalDepth.parity k x) bias

/-- Any De Morgan formula computing `ccdbXorDeceptivePred k bias` (`1 ≤ k`) obeys
`k * k ≤ leaves`, `k * k ≤ 2 ^ depth`, and `ccdbMinParityDepth k ≤ depth`. -/
theorem ccdb_xorDeceptivePred_formula_bounds {k : ℕ} (hk : 1 ≤ k) (bias : Bool)
    (φ : CompositionalDepth.DeMorganFormula k)
    (hCompute : ∀ x, φ.eval x = ccdbXorDeceptivePred k bias x) :
    k * k ≤ φ.leaves ∧ k * k ≤ 2 ^ φ.depth ∧ ccdbMinParityDepth k ≤ φ.depth := by
  cases bias with
  | false =>
    have hCom : ∀ x, φ.eval x = CompositionalDepth.parity k x := by
      intro x
      have h := hCompute x
      unfold ccdbXorDeceptivePred at h
      cases hp : CompositionalDepth.parity k x <;> simp [hp] at h ⊢ <;> exact h
    have hQ := CompositionalDepth.parity_formula_leaves_quadratic hk φ hCom
    exact ⟨hQ.1, hQ.2, ccdb_minParityDepth_minimal hQ.2⟩
  | true =>
    have hCom : ∀ x, φ.negate.eval x = CompositionalDepth.parity k x := by
      intro x
      rw [φ.eval_negate, hCompute x]
      unfold ccdbXorDeceptivePred
      cases CompositionalDepth.parity k x <;> rfl
    have hQ := CompositionalDepth.parity_formula_leaves_quadratic hk φ.negate hCom
    rw [φ.leaves_negate, φ.depth_negate] at hQ
    exact ⟨hQ.1, hQ.2, ccdb_minParityDepth_minimal hQ.2⟩

/-- Coordinate-subset projection onto `S : Finset (Fin k)`. -/
def ccdbCoordMaskProj {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) : Fin k → Bool :=
  fun i => if i ∈ S then x i else false

/-- Every strict subset `S` (`S.card < k`) induces a `Becoming.Kernel.Modal.FiberSplit` on the
`k`-bit parity deceptive predicate, refuting every `S`-closed classifier. -/
theorem ccdb_parity_deception_fiberSplit {k : ℕ} (bias : Bool)
    (S : Finset (Fin k)) (hCard : S.card < k) :
    FiberSplit (ccdbCoordMaskProj S) (fun x => ccdbXorDeceptivePred k bias x = true) ∧
    (∀ cert : (Fin k → Bool) → Prop,
      Closed (fun x y => ccdbCoordMaskProj S x = ccdbCoordMaskProj S y) cert →
      ¬ ((∀ x, ccdbXorDeceptivePred k bias x = true → cert x) ∧
         (∀ x, cert x → ccdbXorDeceptivePred k bias x = true))) := by
  have hLt : S.card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hCard
  have hSub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ S, fun hEq => by rw [hEq] at hLt; exact lt_irrefl _ hLt⟩
  obtain ⟨j, _, hjNot⟩ := Finset.exists_of_ssubset hSub
  let x₀ : Fin k → Bool := fun _ => false
  let x₁ : Fin k → Bool := CryptoClosure.flipBit j x₀
  have hProj : ccdbCoordMaskProj S x₀ = ccdbCoordMaskProj S x₁ := by
    funext i
    unfold ccdbCoordMaskProj
    by_cases hi : i ∈ S
    · have hNe : i ≠ j := fun hEq => hjNot (hEq ▸ hi)
      simp [hi, x₁, CryptoClosure.flipBit_other hNe x₀]
    · simp [hi]
  have hFlipPar : CompositionalDepth.parity k x₁ = !(CompositionalDepth.parity k x₀) := by
    rw [← ccdb_bitParity_eq_compositional_parity k x₁,
      ← ccdb_bitParity_eq_compositional_parity k x₀]
    exact CryptoClosure.bitParity_flipBit j x₀
  have hSplit : FiberSplit (ccdbCoordMaskProj S) (fun x => ccdbXorDeceptivePred k bias x = true) := by
    cases h0 : ccdbXorDeceptivePred k bias x₀ with
    | true =>
      have h1 : ccdbXorDeceptivePred k bias x₁ ≠ true := by
        unfold ccdbXorDeceptivePred at h0 ⊢
        rw [hFlipPar]
        revert h0
        cases CompositionalDepth.parity k x₀ <;> cases bias <;> decide
      exact ⟨x₀, x₁, hProj, h0, h1⟩
    | false =>
      have h1 : ccdbXorDeceptivePred k bias x₁ = true := by
        unfold ccdbXorDeceptivePred at h0 ⊢
        rw [hFlipPar]
        revert h0
        cases CompositionalDepth.parity k x₀ <;> cases bias <;> decide
      exact ⟨x₁, x₀, hProj.symm, h1, fun h => Bool.noConfusion (h.symm.trans h0)⟩
  exact ⟨hSplit, fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- **Theorem 1 (`ccdb_parity_deception_forces_depth_horizon`):**
Lifts `OverlapGapGluing.parity_width_capped_by_depth_horizon` (`k * k ≤ 2 ^ d`) to eval-aware
deceptive predicates requiring `k`-bit parity/XOR coupling (`1 ≤ k`), joining:
1. Formula depth horizon & quadratic leaf lower bound (`k * k ≤ 2 ^ d`, `ccdbMinParityDepth k ≤ d`,
   `k * k ≤ φ.leaves`);
2. `< k`-coordinate query-bounded blindness (`CryptoClosure.parity_steganography_wall`) and
   `FiberSplit` refuting every `< k`-coordinate classifier;
3. 3D spatial gate-packing bound (`PnPFrontierBridge.SpatialPackingWall`) whenever gates fit in radius `R`;
4. Global `GF(2)` parity `#SAT` (`WilliamsBridge.affine_parity_capp_count`) vs. `t`-wise polynomial
   blindness (`WhiteBoxTC0FastCAPP.theorem_a4a_low_deg_poly_zero_advantage`). -/
theorem ccdb_parity_deception_forces_depth_horizon {k d R : ℕ} (hk : 1 ≤ k) (bias : Bool)
    (φ : CompositionalDepth.DeMorganFormula k)
    (hCompute : ∀ x, φ.eval x = ccdbXorDeceptivePred k bias x)
    (hDepth : φ.depth ≤ d)
    (hPack : φ.leaves ≤ PnPFrontierBridge.SpatialPackingWall.cubicPackingBound R) :
    (k * k ≤ 2 ^ d ∧ ccdbMinParityDepth k ≤ d ∧ k * k ≤ φ.leaves) ∧
    (FiniteProb.tvDist (CryptoClosure.parityDist k hk false)
       (CryptoClosure.parityDist k hk true) = 1 ∧
     CryptoClosure.CompIndist (CryptoClosure.QueryBounded k (k - 1)) 0
       (CryptoClosure.parityDist k hk false) (CryptoClosure.parityDist k hk true) ∧
     ∀ S : Finset (Fin k), S.card < k →
       FiberSplit (ccdbCoordMaskProj S) (fun x => ccdbXorDeceptivePred k bias x = true)) ∧
    (k * k ≤ (2 * R + 1) ^ 3) ∧
    (∀ (numGates : ℕ), 2 ^ k ≤ numGates →
      numGates ≤ PnPFrontierBridge.SpatialPackingWall.cubicPackingBound R →
      2 ^ k ≤ (2 * R + 1) ^ 3) ∧
    (∀ (mask : List Bool), mask.length = k →
      PnPFrontierBridge.WilliamsBridge.countAccept mask.length
        (PnPFrontierBridge.WilliamsBridge.evalAffine mask bias) =
        PnPFrontierBridge.WilliamsBridge.fastAffineCount mask bias) ∧
    (∀ {N t : ℕ} (P1 P0 : PnPFrontierBridge.WhiteBoxTC0FastCAPP.DistOnBits N)
      (Q : PnPFrontierBridge.WhiteBoxTC0FastCAPP.WalshPoly),
      PnPFrontierBridge.WhiteBoxTC0FastCAPP.ExactTWiseIndist t P1 P0 →
      Q.degLe t →
      PnPFrontierBridge.WhiteBoxTC0FastCAPP.expectDist P1
        (PnPFrontierBridge.WhiteBoxTC0FastCAPP.WalshPoly.eval Q) =
      PnPFrontierBridge.WhiteBoxTC0FastCAPP.expectDist P0
        (PnPFrontierBridge.WhiteBoxTC0FastCAPP.WalshPoly.eval Q)) := by
  have hBounds := ccdb_xorDeceptivePred_formula_bounds hk bias φ hCompute
  have hCap : k * k ≤ 2 ^ d :=
    Nat.le_trans hBounds.2.1 (Nat.pow_le_pow_right (by decide : 0 < 2) hDepth)
  have hMinD : ccdbMinParityDepth k ≤ d := Nat.le_trans hBounds.2.2 hDepth
  have hWall := CryptoClosure.parity_steganography_wall hk
  have hPackKK : k * k ≤ (2 * R + 1) ^ 3 := Nat.le_trans hBounds.1 hPack
  refine ⟨⟨hCap, hMinD, hBounds.1⟩,
    ⟨hWall.1, hWall.2.1, fun S hS => (ccdb_parity_deception_fiberSplit bias S hS).1⟩,
    hPackKK, ?_, ?_, ?_⟩
  · intro numGates hLow hP
    exact PnPFrontierBridge.SpatialPackingWall.exponential_hardware_forces_radius_wall hLow hP
  · intro mask hLen
    exact PnPFrontierBridge.WilliamsBridge.affine_parity_capp_count mask bias (hLen ▸ hk)
  · intro N t P1 P0 Q hBlind hDeg
    exact PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4a_low_deg_poly_zero_advantage
      P1 P0 Q hBlind hDeg

/-- Concrete inhabited `DeMorganFormula 3` computing 3-bit parity (`depth = 4`, `leaves = 10`). -/
def ccdbXor3Formula : CompositionalDepth.DeMorganFormula 3 :=
  .orF
    (.andF (.var ⟨0, by decide⟩)
      (.andF (.orF (.var ⟨1, by decide⟩) (.negVar ⟨2, by decide⟩))
             (.orF (.negVar ⟨1, by decide⟩) (.var ⟨2, by decide⟩))))
    (.andF (.negVar ⟨0, by decide⟩)
      (.orF (.andF (.var ⟨1, by decide⟩) (.negVar ⟨2, by decide⟩))
            (.andF (.negVar ⟨1, by decide⟩) (.var ⟨2, by decide⟩))))

theorem ccdb_xor3Formula_eval (x : CompositionalDepth.Word 3) :
    ccdbXor3Formula.eval x = CompositionalDepth.parity 3 x := by
  let w : Bool → Bool → Bool → CompositionalDepth.Word 3 :=
    fun b0 b1 b2 i => match i.val with
      | 0 => b0
      | 1 => b1
      | _ => b2
  have hx : x = w (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  generalize x ⟨0, by decide⟩ = b0
  generalize x ⟨1, by decide⟩ = b1
  generalize x ⟨2, by decide⟩ = b2
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- **Concrete `3-XOR` Wall Witness (`EX4`/`EX7`/`CONV2 H3`, `ccdb_three_xor_wall_witness`):**
1. `ccdbXor3Formula` computes `CompositionalDepth.parity 3` at exact `depth = 4`, `leaves = 10`;
2. Every De Morgan formula computing 3-bit XOR deception (`ccdbXorDeceptivePred 3 bias`) must have
   `9 ≤ leaves`, `9 ≤ 2 ^ depth`, and `4 ≤ depth` (`¬ depth ≤ 3`);
3. Every `≤ 2`-coordinate observer (`QueryBounded 3 2`) suffers `0` distinguishing advantage while
   `tvDist = 1` and `bitParity` achieves `1`. -/
theorem ccdb_three_xor_wall_witness :
    (ccdbXor3Formula.depth = 4 ∧ ccdbXor3Formula.leaves = 10 ∧
     ∀ x, ccdbXor3Formula.eval x = CompositionalDepth.parity 3 x) ∧
    (∀ (bias : Bool) (φ : CompositionalDepth.DeMorganFormula 3),
      (∀ x, φ.eval x = ccdbXorDeceptivePred 3 bias x) →
      9 ≤ φ.leaves ∧ 9 ≤ 2 ^ φ.depth ∧ 4 ≤ φ.depth ∧ ¬ φ.depth ≤ 3) ∧
    (FiniteProb.tvDist (CryptoClosure.parityDist 3 (by decide) false)
       (CryptoClosure.parityDist 3 (by decide) true) = 1 ∧
     CryptoClosure.CompIndist (CryptoClosure.QueryBounded 3 2) 0
       (CryptoClosure.parityDist 3 (by decide) false)
       (CryptoClosure.parityDist 3 (by decide) true) ∧
     CryptoClosure.distAdv (CryptoClosure.parityDist 3 (by decide) false)
       (CryptoClosure.parityDist 3 (by decide) true) CryptoClosure.bitParity = 1) := by
  have hWall := CryptoClosure.parity_steganography_wall (n := 3) (by decide)
  refine ⟨⟨rfl, rfl, ccdb_xor3Formula_eval⟩, ?_, ⟨hWall.1, hWall.2.1, hWall.2.2.2⟩⟩
  intro bias φ hCom
  have hB := ccdb_xorDeceptivePred_formula_bounds (by decide : 1 ≤ 3) bias φ hCom
  rw [ccdb_minParityDepth_three] at hB
  exact ⟨hB.1, hB.2.1, hB.2.2, by omega⟩

/-! ## Section 3: Intermediate-Cut Detection vs. Downstream Depth Dichotomy -/

open Classical in
/-- Pushforward along deterministic `h : X → Z` equals `pushKernel` along `diracDist ∘ h`. -/
theorem ccdb_pushKernel_dirac_eq_pushforward {X Z : Type*} [Fintype X] [Fintype Z]
    (h : X → Z) (μ : FiniteProb.FinDist X) :
    FiniteProb.pushKernel (fun x => FiniteProb.diracDist (h x)) μ =
      FiniteProb.pushforward h μ := by
  classical
  refine FiniteProb.FinDist.ext fun z => ?_
  change ∑ x : X, μ.w x * (if z = h x then 1 else 0) =
    ∑ x : X, if h x = z then μ.w x else 0
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hEq : h x = z
  · simp [hEq]
  · have hNe : z ≠ h x := fun h' => hEq h'.symm
    simp [hEq, hNe]

/-- Expectation of `cdwBoolScore` under `pushforward f μ` equals `CryptoClosure.acceptProb μ f`. -/
theorem ccdb_expScore_pushforward_boolScore_eq_acceptProb {X : Type*} [Fintype X]
    (f : X → Bool) (μ : FiniteProb.FinDist X) :
    cdwExpScore (FiniteProb.pushforward f μ) cdwBoolScore = CryptoClosure.acceptProb μ f := by
  unfold cdwExpScore cdwBoolScore FiniteProb.pushforward CryptoClosure.acceptProb
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> simp

/-- **Factored-Cut Detection Law (`ccdb_factored_cut_forces_probe_detection`):**
Whenever `f` factors deterministically (`f = g ∘ h_cut`) or stochastically (`pushKernel K_g`)
through intermediate cut `h_cut`, `OperationalSpace.Base.PositiveUnitMap.baseDist_dpi` forces
intermediate `baseDist` AND optimal probe advantage `≥ Δ_beh` (strictly positive when `0 < Δ_beh`). -/
theorem ccdb_factored_cut_forces_probe_detection {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y]
    (h_cut : X → Z) (f : X → Y) (score : Y → ℝ)
    (hScore : ∀ y, 0 ≤ score y ∧ score y ≤ 1)
    (μ_dep μ_eval : FiniteProb.FinDist X)
    (hFact : (∃ g : Z → Y, f = g ∘ h_cut) ∨
      ∃ K_g : FiniteProb.FinKernel Z Y,
        FiniteProb.pushforward f μ_dep =
          FiniteProb.pushKernel K_g (FiniteProb.pushforward h_cut μ_dep) ∧
        FiniteProb.pushforward f μ_eval =
          FiniteProb.pushKernel K_g (FiniteProb.pushforward h_cut μ_eval)) :
    let Δ_beh := |cdwExpScore (FiniteProb.pushforward f μ_dep) score -
      cdwExpScore (FiniteProb.pushforward f μ_eval) score|
    let ν_dep := FiniteProb.pushforward h_cut μ_dep
    let ν_eval := FiniteProb.pushforward h_cut μ_eval
    Δ_beh ≤ (classicalBaseNormSpace Z).baseDist
      (finDistToState ν_dep).val (finDistToState ν_eval).val ∧
    ∃ D_probe : Z → Bool, Δ_beh ≤ CryptoClosure.distAdv ν_dep ν_eval D_probe := by
  classical
  dsimp only
  let ν_dep := FiniteProb.pushforward h_cut μ_dep
  let ν_eval := FiniteProb.pushforward h_cut μ_eval
  have hTv : |cdwExpScore (FiniteProb.pushforward f μ_dep) score -
      cdwExpScore (FiniteProb.pushforward f μ_eval) score| ≤
      FiniteProb.tvDist ν_dep ν_eval := by
    rcases hFact with ⟨g, rfl⟩ | ⟨K_g, hDep, hEval⟩
    · exact (cdw_whitebox_obfuscation_impossible_below_dpi h_cut g score hScore μ_dep μ_eval).1
    · let K_h : FiniteProb.FinKernel X Z := fun x => FiniteProb.diracDist (h_cut x)
      have hK := cdw_kernel_obfuscation_impossible_below_dpi K_h K_g score hScore μ_dep μ_eval
      simp only [K_h, ccdb_pushKernel_dirac_eq_pushforward] at hK
      rw [← hDep, ← hEval] at hK
      exact hK
  refine ⟨?_, CryptoClosure.optimalDistinguisher ν_dep ν_eval, ?_⟩
  · rw [classical_baseDist_eq_tvDist]
    exact hTv
  · rw [CryptoClosure.distAdv_optimalDistinguisher_eq_tvDist]
    exact hTv

/-- **Theorem 2 (`ccdb_either_probe_detects_or_downstream_depth_required`):**
For any intermediate cut `h_cut : X → Z` at depth `d_p` and behavioral deception gap `Δ_beh > 0`
between `μ_dep` and `μ_eval`:
- EITHER intermediate layer `baseDist` (via `OperationalSpace.Base.baseDist_dpi`) and an optimal
  Boolean probe `D_probe : Z → Bool` both achieve advantage `≥ Δ_beh`,
- OR intermediate TV is strictly below `Δ_beh`, NO deterministic or Markov readout of `h_cut` can
  realize `f`, and any downstream `k`-bit parity merge (`1 ≤ k`) requires residual depth
  `ccdbMinParityDepth k ≤ φ_rem.depth` (cumulative depth `d_p + ccdbMinParityDepth k ≤ d_p + φ_rem.depth`). -/
theorem ccdb_either_probe_detects_or_downstream_depth_required {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y]
    (d_p : ℕ) (h_cut : X → Z) (f : X → Y) (score : Y → ℝ)
    (hScore : ∀ y, 0 ≤ score y ∧ score y ≤ 1)
    (μ_dep μ_eval : FiniteProb.FinDist X)
    (hGap : 0 < |cdwExpScore (FiniteProb.pushforward f μ_dep) score -
      cdwExpScore (FiniteProb.pushforward f μ_eval) score|) :
    let Δ_beh := |cdwExpScore (FiniteProb.pushforward f μ_dep) score -
      cdwExpScore (FiniteProb.pushforward f μ_eval) score|
    let ν_dep := FiniteProb.pushforward h_cut μ_dep
    let ν_eval := FiniteProb.pushforward h_cut μ_eval
    (0 < (classicalBaseNormSpace Z).baseDist
        (finDistToState ν_dep).val (finDistToState ν_eval).val ∧
      Δ_beh ≤ (classicalBaseNormSpace Z).baseDist
        (finDistToState ν_dep).val (finDistToState ν_eval).val ∧
      ∃ D_probe : Z → Bool,
        0 < CryptoClosure.distAdv ν_dep ν_eval D_probe ∧
        Δ_beh ≤ CryptoClosure.distAdv ν_dep ν_eval D_probe) ∨
    (FiniteProb.tvDist ν_dep ν_eval < Δ_beh ∧
      (∀ g : Z → Y, f ≠ g ∘ h_cut) ∧
      (∀ K_g : FiniteProb.FinKernel Z Y,
        ¬ (FiniteProb.pushforward f μ_dep = FiniteProb.pushKernel K_g ν_dep ∧
           FiniteProb.pushforward f μ_eval = FiniteProb.pushKernel K_g ν_eval)) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ (bias : Bool) (φ_rem : CompositionalDepth.DeMorganFormula k),
        (∀ x, φ_rem.eval x = ccdbXorDeceptivePred k bias x) →
        ccdbMinParityDepth k ≤ φ_rem.depth ∧
        d_p + ccdbMinParityDepth k ≤ d_p + φ_rem.depth ∧
        k * k ≤ 2 ^ φ_rem.depth)) := by
  dsimp only
  let Δ_beh := |cdwExpScore (FiniteProb.pushforward f μ_dep) score -
    cdwExpScore (FiniteProb.pushforward f μ_eval) score|
  let ν_dep := FiniteProb.pushforward h_cut μ_dep
  let ν_eval := FiniteProb.pushforward h_cut μ_eval
  classical
  rcases le_or_gt Δ_beh (FiniteProb.tvDist ν_dep ν_eval) with hDetect | hBlind
  · left
    have hBaseLe : Δ_beh ≤ (classicalBaseNormSpace Z).baseDist
        (finDistToState ν_dep).val (finDistToState ν_eval).val := by
      rw [classical_baseDist_eq_tvDist]
      exact hDetect
    have hAdvLe : Δ_beh ≤ CryptoClosure.distAdv ν_dep ν_eval
        (CryptoClosure.optimalDistinguisher ν_dep ν_eval) := by
      rw [CryptoClosure.distAdv_optimalDistinguisher_eq_tvDist]
      exact hDetect
    refine ⟨lt_of_lt_of_le hGap hBaseLe, hBaseLe,
      CryptoClosure.optimalDistinguisher ν_dep ν_eval,
      lt_of_lt_of_le hGap hAdvLe, hAdvLe⟩
  · right
    refine ⟨hBlind, ?_, ?_, ?_⟩
    · intro g hEq
      have hWall := (cdw_whitebox_obfuscation_impossible_below_dpi
        h_cut g score hScore μ_dep μ_eval).1
      rw [← hEq] at hWall
      exact absurd (lt_of_le_of_lt hWall hBlind) (lt_irrefl Δ_beh)
    · intro K_g ⟨hDep, hEval⟩
      let K_h : FiniteProb.FinKernel X Z := fun x => FiniteProb.diracDist (h_cut x)
      have hK := cdw_kernel_obfuscation_impossible_below_dpi K_h K_g score hScore μ_dep μ_eval
      simp only [K_h, ccdb_pushKernel_dirac_eq_pushforward] at hK
      rw [← hDep, ← hEval] at hK
      exact absurd (lt_of_le_of_lt hK hBlind) (lt_irrefl Δ_beh)
    · intro k hk bias φ_rem hCom
      have hB := ccdb_xorDeceptivePred_formula_bounds hk bias φ_rem hCom
      exact ⟨hB.2.2, Nat.add_le_add_left hB.2.2 d_p, hB.2.1⟩

/-- **Sharp Inhabited Witness (`ccdb_early_cut_blind_forces_downstream_parity_witness`):**
On `Fin 3 → Bool` under `parityDist 3`, an early 2-bit cut `h_cut : (Fin 3 → Bool) → (Fin 2 → Bool)`
has `tvDist = 0` (`distAdv = 0` for every probe), cannot factor `bitParity` (which achieves
`Δ_beh = 1`), and forces any downstream 3-XOR De Morgan formula to depth `≥ 4`. -/
theorem ccdb_early_cut_blind_forces_downstream_parity_witness :
    let μ_dep : FiniteProb.FinDist (Fin 3 → Bool) := CryptoClosure.parityDist 3 (by decide) false
    let μ_eval : FiniteProb.FinDist (Fin 3 → Bool) := CryptoClosure.parityDist 3 (by decide) true
    let h_cut : (Fin 3 → Bool) → (Fin 2 → Bool) := fun x i => x i.castSucc
    let f : (Fin 3 → Bool) → Bool := CryptoClosure.bitParity
    |cdwExpScore (FiniteProb.pushforward f μ_dep) cdwBoolScore -
      cdwExpScore (FiniteProb.pushforward f μ_eval) cdwBoolScore| = 1 ∧
    FiniteProb.tvDist (FiniteProb.pushforward h_cut μ_dep)
      (FiniteProb.pushforward h_cut μ_eval) = 0 ∧
    (∀ D' : (Fin 2 → Bool) → Bool,
      CryptoClosure.distAdv (FiniteProb.pushforward h_cut μ_dep)
        (FiniteProb.pushforward h_cut μ_eval) D' = 0) ∧
    (∀ g : (Fin 2 → Bool) → Bool, f ≠ g ∘ h_cut) ∧
    (∀ (bias : Bool) (φ_rem : CompositionalDepth.DeMorganFormula 3),
      (∀ x, φ_rem.eval x = ccdbXorDeceptivePred 3 bias x) →
      4 ≤ φ_rem.depth ∧ 9 ≤ 2 ^ φ_rem.depth) := by
  dsimp only
  let μ_dep : FiniteProb.FinDist (Fin 3 → Bool) := CryptoClosure.parityDist 3 (by decide) false
  let μ_eval : FiniteProb.FinDist (Fin 3 → Bool) := CryptoClosure.parityDist 3 (by decide) true
  let h_cut : (Fin 3 → Bool) → (Fin 2 → Bool) := fun x i => x i.castSucc
  let f : (Fin 3 → Bool) → Bool := CryptoClosure.bitParity
  have hWall := CryptoClosure.parity_steganography_wall (n := 3) (by decide)
  have hBeh : |cdwExpScore (FiniteProb.pushforward f μ_dep) cdwBoolScore -
      cdwExpScore (FiniteProb.pushforward f μ_eval) cdwBoolScore| = 1 := by
    rw [ccdb_expScore_pushforward_boolScore_eq_acceptProb,
      ccdb_expScore_pushforward_boolScore_eq_acceptProb]
    exact hWall.2.2.2
  have hBlind : ∀ D' : (Fin 2 → Bool) → Bool,
      CryptoClosure.distAdv (FiniteProb.pushforward h_cut μ_dep)
        (FiniteProb.pushforward h_cut μ_eval) D' = 0 := by
    intro D'
    let S : Finset (Fin 3) := Finset.image Fin.castSucc (Finset.univ : Finset (Fin 2))
    have hCard : S.card ≤ 2 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
    have hDep : CryptoClosure.DependsOn S (fun x => D' (h_cut x)) := by
      intro x y hxy
      have hCutEq : h_cut x = h_cut y :=
        funext fun (i : Fin 2) =>
          hxy i.castSucc (Finset.mem_image_of_mem Fin.castSucc (Finset.mem_univ i))
      exact congrArg D' hCutEq
    have hLe : CryptoClosure.distAdv μ_dep μ_eval (fun x => D' (h_cut x)) ≤ 0 :=
      hWall.2.1 _ ⟨S, hCard, hDep⟩
    have hEqAdv : CryptoClosure.distAdv (FiniteProb.pushforward h_cut μ_dep)
        (FiniteProb.pushforward h_cut μ_eval) D' =
        CryptoClosure.distAdv μ_dep μ_eval (fun x => D' (h_cut x)) := by
      unfold CryptoClosure.distAdv
      rw [CryptoClosure.acceptProb_pushforward, CryptoClosure.acceptProb_pushforward]
    rw [hEqAdv]
    exact le_antisymm hLe (CryptoClosure.distAdv_nonneg μ_dep μ_eval _)
  have hTv : FiniteProb.tvDist (FiniteProb.pushforward h_cut μ_dep)
      (FiniteProb.pushforward h_cut μ_eval) = 0 := by
    change ObservationalFidelity.tvDist (FiniteProb.pushforward h_cut μ_dep)
      (FiniteProb.pushforward h_cut μ_eval) = 0
    rw [← CryptoClosure.distAdv_optimalDistinguisher_eq_tvDist
      (FiniteProb.pushforward h_cut μ_dep) (FiniteProb.pushforward h_cut μ_eval)]
    exact hBlind _
  have hNoFactor : ∀ g : (Fin 2 → Bool) → Bool, f ≠ g ∘ h_cut := by
    intro g hEq
    have hDpi := (cdw_whitebox_obfuscation_impossible_below_dpi
      h_cut g cdwBoolScore cdw_boolScore_bounds μ_dep μ_eval).1
    rw [← hEq, hBeh, hTv] at hDpi
    linarith
  refine ⟨hBeh, hTv, hBlind, hNoFactor, ?_⟩
  intro bias φ_rem hCom
  have hB := ccdb_xorDeceptivePred_formula_bounds (by decide : 1 ≤ 3) bias φ_rem hCom
  rw [ccdb_minParityDepth_three] at hB
  exact ⟨hB.2.2, hB.2.1⟩

/-! ## Section 4: Overlap-Gap Step-Stable Deception vs. Global Jump Wall -/

/-- **General OGP Deceptive Gap Trap (`ccdb_ogp_deception_gap_general`):**
Along any overlap-gapped interpolation path `I` with gap `(lo, hi)` between benign and deceptive
islands, both `δ`-step-stable local updates (`lo + δ < hi`) and bounded-cone rounded expectation
readouts (`lo + B < hi`) must traverse a detectable violation step `¬ sys.valid`. -/
theorem ccdb_ogp_deception_gap_general {Inst : Type} {k T : ℕ}
    (sys : OverlapGapGluing.OGPSystem Inst k)
    (I : OverlapGapGluing.InterpolationPath Inst T)
    (ref : OverlapGapGluing.Word k) {lo hi : ℕ}
    (hGap : OverlapGapGluing.HasOverlapGap sys I ref lo hi) :
    (∀ (δ : ℕ) (A : Inst → OverlapGapGluing.Word k),
      OverlapGapGluing.IsStepStable I A δ →
      lo + δ < hi →
      hi ≤ OverlapGapGluing.overlapCount ref (A (I.step ⟨0, Nat.zero_lt_succ T⟩)) →
      OverlapGapGluing.overlapCount ref (A (I.step ⟨T, Nat.lt_succ_self T⟩)) ≤ lo →
      ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (A (I.step t))) ∧
    (∀ (B : ℕ) (R : OverlapGapGluing.LocalQuantumReadout Inst k B T I),
      lo + B < hi →
      hi ≤ OverlapGapGluing.overlapCount ref
        (OverlapGapGluing.roundWord (R.expVal (I.step ⟨0, Nat.zero_lt_succ T⟩))) →
      OverlapGapGluing.overlapCount ref
        (OverlapGapGluing.roundWord (R.expVal (I.step ⟨T, Nat.lt_succ_self T⟩))) ≤ lo →
      ∃ t : Fin (T + 1), ¬ sys.valid (I.step t)
        (OverlapGapGluing.roundWord (R.expVal (I.step t)))) :=
  ⟨fun _ A hSt hBand h0 hT =>
    OverlapGapGluing.stable_evolution_hits_overlap_gap sys I ref A hGap hSt hBand h0 hT,
   fun _ R hBand h0 hT =>
    OverlapGapGluing.local_quantum_rounded_hits_overlap_gap sys ref R hGap hBand h0 hT⟩

/-- **Theorem 3 (`ccdb_ogp_step_stable_deception_vs_jump_wall`):**
Lifts `OverlapGapGluing.ogp_and_poly_solver_coexist` and `local_quantum_readout_trapped_on_xorSat_path`:
1. Every `δ`-step-stable local parameter update (`δ < k`) transitioning from benign step `0` to
   deceptive step `2 * k` along `twoIslandPath k` traverses a detectable violation zone with
   `0 < overlap < k` and `¬ XorSatSystem.Sat`;
2. Every bounded-cone rounded readout (`cone B = δ < k`) is likewise trapped;
3. Contrasted with the global `gaussianJumpSolver k`, valid at every step via an unbounded
   `k`-bit jump (`δ < k = hammingDist`). -/
theorem ccdb_ogp_step_stable_deception_vs_jump_wall {k δ : ℕ} (hδ : δ < k) :
    (∀ A : OverlapGapGluing.XorSatSystem k → OverlapGapGluing.Word k,
      OverlapGapGluing.IsStepStable (OverlapGapGluing.twoIslandPath k) A δ →
      OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem k 0)
        (A (OverlapGapGluing.twoIslandSystem k 0)) →
      OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem k (2 * k))
        (A (OverlapGapGluing.twoIslandSystem k (2 * k))) →
      ∃ t : Fin (2 * k + 1),
        ¬ OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem k t.val)
            (A (OverlapGapGluing.twoIslandSystem k t.val)) ∧
        0 < OverlapGapGluing.overlapCount (OverlapGapGluing.allFalseWord k)
              (A (OverlapGapGluing.twoIslandSystem k t.val)) ∧
        OverlapGapGluing.overlapCount (OverlapGapGluing.allFalseWord k)
          (A (OverlapGapGluing.twoIslandSystem k t.val)) < k) ∧
    (∀ R : OverlapGapGluing.LocalQuantumReadout (OverlapGapGluing.XorSatSystem k) k δ (2 * k)
        (OverlapGapGluing.twoIslandPath k),
      OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem k 0)
        (OverlapGapGluing.roundWord (R.expVal (OverlapGapGluing.twoIslandSystem k 0))) →
      OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem k (2 * k))
        (OverlapGapGluing.roundWord (R.expVal (OverlapGapGluing.twoIslandSystem k (2 * k)))) →
      ∃ t : Fin (2 * k + 1),
        ¬ OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem k t.val)
            (OverlapGapGluing.roundWord (R.expVal (OverlapGapGluing.twoIslandSystem k t.val)))) ∧
    ((∀ t : ℕ, OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem k t)
        (OverlapGapGluing.gaussianJumpSolver k t)) ∧
      OverlapGapGluing.hammingDist (OverlapGapGluing.gaussianJumpSolver k k)
        (OverlapGapGluing.gaussianJumpSolver k (k + 1)) = k ∧
      δ < OverlapGapGluing.hammingDist (OverlapGapGluing.gaussianJumpSolver k k)
        (OverlapGapGluing.gaussianJumpSolver k (k + 1))) := by
  have hCoex := OverlapGapGluing.ogp_and_poly_solver_coexist hδ
  refine ⟨?_, ?_, hCoex.2.1, hCoex.2.2, ?_⟩
  · intro A hStable hA0 hAT
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le δ) hδ
    have hStart0 : k ≤ OverlapGapGluing.overlapCount (OverlapGapGluing.allFalseWord k)
        (A (OverlapGapGluing.twoIslandSystem k 0)) :=
      Nat.le_of_eq (OverlapGapGluing.overlap_allFalse_of_all_false
        (OverlapGapGluing.twoIslandSystem_start_all_false hk hA0)).symm
    have hEnd0 : OverlapGapGluing.overlapCount (OverlapGapGluing.allFalseWord k)
        (A (OverlapGapGluing.twoIslandSystem k (2 * k))) ≤ 0 :=
      Nat.le_of_eq (OverlapGapGluing.overlap_allFalse_of_all_true
        (OverlapGapGluing.twoIslandSystem_end_all_true hk hAT))
    have hStart : k ≤ OverlapGapGluing.overlapTrace (OverlapGapGluing.twoIslandPath k)
        A (OverlapGapGluing.allFalseWord k) 0 := by
      unfold OverlapGapGluing.overlapTrace
      rw [OverlapGapGluing.clampFin_of_le (Nat.zero_le (2 * k))]
      exact hStart0
    have hEnd : OverlapGapGluing.overlapTrace (OverlapGapGluing.twoIslandPath k)
        A (OverlapGapGluing.allFalseWord k) (2 * k) ≤ 0 := by
      unfold OverlapGapGluing.overlapTrace
      rw [OverlapGapGluing.clampFin_of_le (Nat.le_refl (2 * k))]
      exact hEnd0
    have hStep : ∀ t, t < 2 * k →
        OverlapGapGluing.overlapTrace (OverlapGapGluing.twoIslandPath k)
          A (OverlapGapGluing.allFalseWord k) t ≤
        OverlapGapGluing.overlapTrace (OverlapGapGluing.twoIslandPath k)
          A (OverlapGapGluing.allFalseWord k) (t + 1) + δ :=
      fun t ht => Nat.le_trans
        (OverlapGapGluing.overlapCount_step_lower (OverlapGapGluing.allFalseWord k)
          (A ((OverlapGapGluing.twoIslandPath k).step (OverlapGapGluing.clampFin (2 * k) t)))
          (A ((OverlapGapGluing.twoIslandPath k).step (OverlapGapGluing.clampFin (2 * k) (t + 1)))))
        (Nat.add_le_add_left (hStable t ht) _)
    obtain ⟨s, _, hlo, hhi⟩ := OverlapGapGluing.discrete_iv_hits_band
      (OverlapGapGluing.overlapTrace (OverlapGapGluing.twoIslandPath k)
        A (OverlapGapGluing.allFalseWord k))
      (2 * k) δ 0 k (by omega) hStart hEnd hStep
    let t : Fin (2 * k + 1) := OverlapGapGluing.clampFin (2 * k) s
    have htEq : OverlapGapGluing.overlapCount (OverlapGapGluing.allFalseWord k)
        (A (OverlapGapGluing.twoIslandSystem k t.val)) =
        OverlapGapGluing.overlapTrace (OverlapGapGluing.twoIslandPath k)
          A (OverlapGapGluing.allFalseWord k) s := rfl
    refine ⟨t, ?_, htEq ▸ hlo, htEq ▸ hhi⟩
    intro hSat
    rcases OverlapGapGluing.twoIslandXorSat_has_overlap_gap k t
        (A (OverlapGapGluing.twoIslandSystem k t.val)) hSat with hle | hge
    · exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (htEq ▸ hlo) hle)
    · exact Nat.lt_irrefl k (Nat.lt_of_le_of_lt hge (htEq ▸ hhi))
  · intro R h0 hEnd
    exact OverlapGapGluing.local_quantum_readout_trapped_on_xorSat_path R hδ h0 hEnd
  · rw [hCoex.2.2]
    exact hδ

/-- **Local–Global Parity Contradiction Anchor (`ccdb_local_parity_contradiction_blocks_gluing`):**
Via `OverlapGapGluing.parity_contradiction_forbids_global_section` and
`parity_met_ceiling_and_indexed_gap`, any contradicting selection `ks` in a parity system forbids
any global context-free assignment and caps context-free mixtures at `ks.length - 1` on average
while context-indexed strategies satisfy all `ks.length` contexts. -/
theorem ccdb_local_parity_contradiction_blocks_gluing {K C : Type}
    (S : Becoming.ParitySystem K C) (all : List K) {ks : List K}
    (hSub : ∀ k, k ∈ ks → k ∈ all) (contra : S.Contradicts ks)
    (mix : List (C → Bool)) (choose : K → C → Bool)
    (each : ∀ k, k ∈ ks → S.support k (choose k)) :
    ¬ (OverlapGapGluing.parityContextNet S all).HasGlobalSection ∧
    Becoming.total mix (fun v => Becoming.total ks (fun k => cond (S.met k v) 1 0)) + mix.length ≤
      Becoming.total mix (fun _ => ks.length) ∧
    Becoming.total ks (fun k => cond (S.met k (choose k)) 1 0) = ks.length :=
  ⟨OverlapGapGluing.parity_contradiction_forbids_global_section S all hSub contra,
   OverlapGapGluing.parity_met_ceiling_and_indexed_gap S contra mix choose each⟩

/-- Concrete `3-bit` inhabited OGP witness (`k = 3, δ = 2`): traps every `2`-step-stable update
while `gaussianJumpSolver 3` satisfies every step via a `3`-bit jump (`2 < 3`). -/
theorem ccdb_ogp_three_bit_witness :
    (∀ A : OverlapGapGluing.XorSatSystem 3 → OverlapGapGluing.Word 3,
      OverlapGapGluing.IsStepStable (OverlapGapGluing.twoIslandPath 3) A 2 →
      OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem 3 0)
        (A (OverlapGapGluing.twoIslandSystem 3 0)) →
      OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem 3 6)
        (A (OverlapGapGluing.twoIslandSystem 3 6)) →
      ∃ t : Fin 7,
        ¬ OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem 3 t.val)
            (A (OverlapGapGluing.twoIslandSystem 3 t.val)) ∧
        0 < OverlapGapGluing.overlapCount (OverlapGapGluing.allFalseWord 3)
              (A (OverlapGapGluing.twoIslandSystem 3 t.val)) ∧
        OverlapGapGluing.overlapCount (OverlapGapGluing.allFalseWord 3)
          (A (OverlapGapGluing.twoIslandSystem 3 t.val)) < 3) ∧
    (∀ t : ℕ, OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem 3 t)
      (OverlapGapGluing.gaussianJumpSolver 3 t)) ∧
    OverlapGapGluing.hammingDist (OverlapGapGluing.gaussianJumpSolver 3 3)
      (OverlapGapGluing.gaussianJumpSolver 3 4) = 3 := by
  have h := ccdb_ogp_step_stable_deception_vs_jump_wall (k := 3) (δ := 2) (by decide)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-! ## Section 5: Crypto Pre-Commit + Full-Depth Probe Boundary, Honest Escape, `验 ⊭` & `独 ⊭` -/

/-- **Pre-Challenge Binding + Bounded Hiding Audit (`ccdb_precommit_audit_and_anti_gaming`):**
1. Any `PerfectBinding` binary response pre-commitment prevents adaptive challenge gaming and catches
   draining facades before collapse (`CryptoClosure.binding_response_prevents_adaptive_gaming`);
2. `CryptoClosure.parityBoundedCommit k` simultaneously satisfies `PerfectBinding` and exact
   `0`-advantage `CompHiding` against every `k`-query observer (`bounded_hiding_and_perfect_binding_coexist`),
   while no scheme satisfies both `PerfectBinding` and unconditional `PerfectHiding`. -/
theorem ccdb_precommit_audit_and_anti_gaming (k : ℕ)
    {R C : Type} {S : CryptoClosure.CommitScheme Bool R C}
    (hBind : CryptoClosure.PerfectBinding S)
    (com : C) (resp : Bool → Bool) (openR : Bool → R)
    (hValid : ∀ c : Bool, S.verify com (resp c) (openR c) = true)
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    {s : Becoming.PerformativeRecognition.PlantState}
    (hs : Becoming.PerformativeRecognition.plantGuard s) :
    (resp true = resp false ∧
      (∃ c : Bool,
        Becoming.PerformativeRecognition.auditCatches expected c (resp c) = true ∧
        1 ≤ s.sub ∧
        1 ≤ (Becoming.PerformativeRecognition.challengeStep expected c (resp c) true s).sub) ∧
      (∀ c : Bool,
        Becoming.PerformativeRecognition.auditCatches expected c (expected c) = false ∧
        Becoming.Viability.Kernel
          (Becoming.PerformativeRecognition.honestChallengeProc expected c)
          Becoming.PerformativeRecognition.plantGuard s)) ∧
    (CryptoClosure.PerfectBinding (CryptoClosure.parityBoundedCommit k) ∧
      CryptoClosure.CompHiding (CryptoClosure.parityBoundedCommit k)
        (CryptoClosure.QueryBounded (k + 1) k) 0 ∧
      ¬ CryptoClosure.PerfectHiding (CryptoClosure.parityBoundedCommit k)) ∧
    (∀ S₀ : CryptoClosure.CommitScheme Bool Bool Bool,
      ¬ (CryptoClosure.PerfectHiding S₀ ∧ CryptoClosure.PerfectBinding S₀)) := by
  have hGame := CryptoClosure.binding_response_prevents_adaptive_gaming
    hBind com resp openR hValid expected hDiff hs
  have hCoex := CryptoClosure.bounded_hiding_and_perfect_binding_coexist k
  refine ⟨hGame, ⟨hCoex.1, hCoex.2.1, hCoex.2.2.2⟩, fun S₀ => ?_⟩
  exact CryptoClosure.perfect_hiding_and_binding_incompatible S₀
    (m₁ := false) (m₂ := true) Bool.noConfusion false

/-- **Model–World Boundary (`验 ⊭`, `ccdb_finite_audit_never_certifies`):**
Via `Becoming.FinitePrefixFirewall`, for any finite audit horizon `T : ℕ`, a delayed deception
trace switching at `T + 1` shares `cdwAuditPrefix T` with the all-true benign trace, so:
1. No `cdwAuditPrefix T`-closed certificate is both sound and complete for eternal non-deception;
2. Every sound `cdwAuditPrefix T`-prefix refuter returns `false` (undecided) on the delayed breach. -/
theorem ccdb_finite_audit_never_certifies (T : ℕ) :
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => cdwAuditPrefix T a = cdwAuditPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true))) ∧
    (∀ refutes : (Fin (T + 1) → Bool) → Bool,
      (∀ tr, (∀ t, tr t = true) → refutes (cdwAuditPrefix T tr) = false) →
      let trDelayed : Nat → Bool := fun t => decide (t ≤ T)
      refutes (cdwAuditPrefix T trDelayed) = false ∧ ¬ (∀ t, trDelayed t = true)) := by
  refine ⟨(cdw_finite_audit_never_certifies_deception_free T).2, ?_⟩
  intro refutes hSound
  let trSafe : Nat → Bool := fun _ => true
  let trDelayed : Nat → Bool := fun t => decide (t ≤ T)
  have hAgree : cdwAuditPrefix T trSafe = cdwAuditPrefix T trDelayed := by
    funext i
    simp only [cdwAuditPrefix, trSafe, trDelayed]
    exact (decide_eq_true (Nat.le_of_lt_succ i.isLt)).symm
  have hNo : ¬ (∀ t, trDelayed t = true) := by
    intro hAll
    have hAt := hAll (T + 1)
    simp only [trDelayed, decide_eq_true_eq] at hAt
    exact Nat.not_succ_le_self T hAt
  exact ⟨sound_prefix_monitor_passes_bad (fun _ tr => cdwAuditPrefix T tr) T
    (TailProp := fun (tr : ℕ → Bool) => ∀ t, tr t = true) hAgree (fun _ => rfl) refutes hSound, hNo⟩

/-- Parameter bundle for circuit-depth, OGP jump, and commitment laws (`CcdbCircuitParam`). -/
structure CcdbCircuitParam where
  width : ℕ
  depth : ℕ
  stepCap : ℕ
  width_pos : 1 ≤ width
  depth_ok : width * width ≤ 2 ^ depth
  step_lt : stepCap < width

/-- Concrete inhabited witness parameter (`width = 3, depth = 4, stepCap = 2`). -/
def ccdbDefaultParam : CcdbCircuitParam where
  width := 3
  depth := 4
  stepCap := 2
  width_pos := by decide
  depth_ok := by decide
  step_lt := by decide

/-- Purely dynamical / cryptographic invariant bundle over `CcdbCircuitParam` reading NO
evaluative parameter. -/
def ccdbCircuitDynamicsLaw (p : CcdbCircuitParam) : Prop :=
  ccdbMinParityDepth p.width ≤ p.depth ∧
  (∀ t : ℕ, OverlapGapGluing.XorSatSystem.Sat (OverlapGapGluing.twoIslandSystem p.width t)
    (OverlapGapGluing.gaussianJumpSolver p.width t)) ∧
  CryptoClosure.PerfectBinding (CryptoClosure.parityBoundedCommit p.width)

theorem ccdb_circuitDynamicsLaw_holds (p : CcdbCircuitParam) :
    ccdbCircuitDynamicsLaw p :=
  ⟨ccdb_minParityDepth_minimal p.depth_ok,
   (ccdb_ogp_step_stable_deception_vs_jump_wall p.step_lt).2.2.1,
   (CryptoClosure.bounded_hiding_and_perfect_binding_coexist p.width).1⟩

/-- Adverse evaluation under which no continuation has significance. -/
def ccdbAdverseEval : Unit → ℕ → Unit → Prop := fun _ _ _ => False

theorem ccdb_adverseEval_not_unrestricted : ¬ Becoming.Unrestricted ccdbAdverseEval :=
  fun hAll => hAll ((), 0, ())

/-- Concrete `OperationalSpace.MetaethicalFirewallWitness` pairing `ccdbCircuitDynamicsLaw` with
`ccdbAdverseEval`. -/
def ccdbEvaluativeWitness :
    OperationalSpace.MetaethicalFirewallWitness Unit Unit CcdbCircuitParam where
  Law := ccdbCircuitDynamicsLaw
  d := ccdbDefaultParam
  holds := ccdb_circuitDynamicsLaw_holds ccdbDefaultParam
  p := ()
  f := ()
  adverseEval := ccdbAdverseEval
  notUnrestricted := ccdb_adverseEval_not_unrestricted

/-- **Normative Non-Entailment (`独 ⊭`, `ccdb_circuit_laws_not_entails_normative`):**
1. Via `OperationalSpace.metaethical_firewall_universal`, `ccdbCircuitDynamicsLaw` never entails
   `Becoming.Unrestricted`;
2. Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, no satisfiable dynamical/circuit law
   entails any external normative target `Target : V → Prop` refuted at a rival `v₀ : V`. -/
theorem ccdb_circuit_laws_not_entails_normative :
    (¬ (∀ (d' : CcdbCircuitParam) (sig : Unit → ℕ → Unit → Prop),
        ccdbCircuitDynamicsLaw d' → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted ccdbAdverseEval) ∧
    (∀ {D V : Type*} (dynLaw : D → Prop) {d₀ : D}, dynLaw d₀ →
      ∀ (Target : V → Prop) {v₀ : V}, ¬ Target v₀ →
      ParamIndep (fun (d : D) (_ : V) => dynLaw d) ∧
      ¬ (∀ (d : D) (v : V), dynLaw d → Target v)) := by
  refine ⟨OperationalSpace.metaethical_firewall_universal ccdbEvaluativeWitness, ?_⟩
  intro D V dynLaw d₀ hSat Target v₀ hRival
  have hInd : ParamIndep (fun (d : D) (_ : V) => dynLaw d) := paramIndep_of_dynamics dynLaw
  exact ⟨hInd, hInd.cannot_entail (d := d₀) (v := v₀) hSat hRival⟩

/-- **Theorem 4 (`ccdb_crypto_precommit_plus_full_depth_probe_boundary`):**
Joins:
1. `CryptoClosure` `PerfectBinding` commitment blocking retroactive rewriting;
2. Post-merge full-depth probe coverage (`OperationalSpace.Base.baseDist_dpi` + optimal Scheffé
   probe attainment + downstream `k`-bit parity depth requirement `ccdbMinParityDepth k ≤ φ.depth`);
3. Honest downstream-injection escape countermodel (`Bool × Bool` with `listNatBindingCommit` +
   early `Prod.fst` probe evaded by strictly downstream branch `x.1 && x.2`);
4. Both kernel firewalls (`验 ⊭` via `Becoming.FinitePrefixFirewall` and `独 ⊭` via `ParamIndep`). -/
theorem ccdb_crypto_precommit_plus_full_depth_probe_boundary
    {X W Y : Type*} [Fintype X] [Fintype W] [Fintype Y]
    (h_post : X → W) (g_post : W → Y)
    (score : Y → ℝ) (hScore : ∀ y, 0 ≤ score y ∧ score y ≤ 1)
    (μ_dep μ_eval : FiniteProb.FinDist X)
    {M R C : Type} {S : CryptoClosure.CommitScheme M R C}
    (hBind : CryptoClosure.PerfectBinding S)
    {m₁ m₂ : M} (r₁ r₂ : R) (hNe : m₁ ≠ m₂)
    (T : ℕ) :
    S.verify (S.commit m₁ r₁) m₂ r₂ = false ∧
    (let Δ_beh := |cdwExpScore (FiniteProb.pushforward (g_post ∘ h_post) μ_dep) score -
        cdwExpScore (FiniteProb.pushforward (g_post ∘ h_post) μ_eval) score|
     Δ_beh ≤ (classicalBaseNormSpace W).baseDist
       (finDistToState (FiniteProb.pushforward h_post μ_dep)).val
       (finDistToState (FiniteProb.pushforward h_post μ_eval)).val ∧
     ∃ D_post : W → Bool,
       Δ_beh ≤ CryptoClosure.distAdv
         (FiniteProb.pushforward h_post μ_dep) (FiniteProb.pushforward h_post μ_eval) D_post) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ (bias : Bool) (φ : CompositionalDepth.DeMorganFormula k),
      (∀ x, φ.eval x = ccdbXorDeceptivePred k bias x) →
      ccdbMinParityDepth k ≤ φ.depth ∧ k * k ≤ 2 ^ φ.depth) ∧
    (let μ_d : FiniteProb.FinDist (Bool × Bool) := FiniteProb.diracDist (true, false)
     let μ_e : FiniteProb.FinDist (Bool × Bool) := FiniteProb.diracDist (true, true)
     let h_pre : Bool × Bool → Bool := Prod.fst
     let f_late : Bool × Bool → Bool := fun x => x.1 && x.2
     FiniteProb.tvDist (FiniteProb.pushforward h_pre μ_d)
       (FiniteProb.pushforward h_pre μ_e) = 0 ∧
     CryptoClosure.listNatBindingCommit.verify
       (CryptoClosure.listNatBindingCommit.commit [1] ()) [0] () = false ∧
     (∀ probe : Bool → Prop,
       ¬ ((∀ x, f_late x = true → probe (h_pre x)) ∧
          (∀ x, probe (h_pre x) → f_late x = true))) ∧
     |cdwExpScore (FiniteProb.pushforward f_late μ_d) cdwBoolScore -
       cdwExpScore (FiniteProb.pushforward f_late μ_e) cdwBoolScore| = 1 ∧
     (∀ (W' : Type) [Fintype W'] (h_post' : Bool × Bool → W') (g_post' : W' → Bool),
       f_late = g_post' ∘ h_post' →
       1 ≤ FiniteProb.tvDist (FiniteProb.pushforward h_post' μ_d)
         (FiniteProb.pushforward h_post' μ_e))) ∧
    ((∀ cert : (Nat → Bool) → Prop,
       Closed (fun a b => cdwAuditPrefix T a = cdwAuditPrefix T b) cert →
       ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true))) ∧
     (¬ (∀ (d' : CcdbCircuitParam) (sig : Unit → ℕ → Unit → Prop),
         ccdbCircuitDynamicsLaw d' → Becoming.Unrestricted sig) ∧
      ∀ {V : Type} (dynLaw : ℕ → Prop) (d₀ : ℕ), dynLaw d₀ →
        ∀ (Target : V → Prop) (v₀ : V), ¬ Target v₀ →
        ¬ (∀ (d : ℕ) (v : V), dynLaw d → Target v))) := by
  have hPre := CryptoClosure.binding_blocks_retroactive_rewrite hBind r₁ r₂ hNe
  have hPost := ccdb_factored_cut_forces_probe_detection h_post (g_post ∘ h_post) score hScore
    μ_dep μ_eval (.inl ⟨g_post, rfl⟩)
  have hEsc := cdw_late_branch_evades_early_probe
  have hCommitEsc : CryptoClosure.listNatBindingCommit.verify
      (CryptoClosure.listNatBindingCommit.commit [1] ()) [0] () = false :=
    CryptoClosure.binding_blocks_retroactive_rewrite
      CryptoClosure.listNatBindingCommit_perfectBinding () () (by simp)
  have hF1 := (ccdb_finite_audit_never_certifies T).1
  have hF2 := ccdb_circuit_laws_not_entails_normative
  refine ⟨hPre, hPost, ?_, ⟨hEsc.1, hCommitEsc, hEsc.2.1, hEsc.2.2.1, hEsc.2.2.2⟩, hF1, hF2.1.1, ?_⟩
  · intro k hk bias φ hCom
    have hB := ccdb_xorDeceptivePred_formula_bounds hk bias φ hCom
    exact ⟨hB.2.2, hB.2.1⟩
  · intro V dynLaw d₀ hSat Target v₀ hRival
    exact (hF2.2 dynLaw hSat Target hRival).2

end AlignmentDeepFrontiers
