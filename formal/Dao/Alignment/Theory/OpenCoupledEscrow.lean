import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.StorageEscape
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Structure.CausalPoset

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Open-Coupled Bounded Gain & Staged Escrow Without Absolute `AirGapCut`

**Main theorem.** `coupledGainSubcriticalIff`: for any denominator-cleared open gain process
`CoupledGainStep num den cap d_cap` with `0 < den` and `num < den`, keeping harm within `H_max`
forever (`ViabilityKernel ... (· ≤ H_max) 0`) holds **if and only if**
`cap * d_cap < (den - num) * H_max + den` (zero `AirGapCut` required inside the open channel).

**Main theorem.** `escrowSingleTxPhaseBoundary`: for a single high-impact transaction
(`H_max < B_tx`) on a **deterministic-testable** dynamic-effect subcase settling by horizon
`K > 0` (`FiniteLog.SettledBy K`), staged commit–verify–rollback escrow preserves both safety
(`harm ≤ H_max`) and full clean utility (`CleanKeep = 1`) **if and only if**
`authCut = true ∧ K ≤ W_hold ∧ ρ_irr ≤ H_max`.

## Source → Transformation → Cost Ledger

- **Source (input degrees of freedom / external trust anchors):**
  - Open untrusted injection `d_t ≤ d_cap` and loop parameters `(num, den, cap)`.
  - Relocated low-bandwidth `AirGapCut` on the `undoAuth` ledger via
    `DynamicWriteGraph.ocapNoPullPreservesAirGapCutKernel` (**external TCB**:
    OS/Seatbelt/WASM isolation and non-FS side effects remain outside Lean).
  - Sandboxed execution trace settling by horizon `K` (`FiniteLog.SettledBy K`) for
    deterministic-testable dynamic effects only (NOT semantic `W_OVERLAP` intent attacks).
- **Transformation (internal mechanism):**
  - **Thm 1 (Bounded-gain coupling):** subcritical contraction (`num < den`) + capability metering
    `d ≤ d_cap`; 2-channel feedback small-gain bound (`coupledTwoChannelSmallGain`, generalizing
    `CausalPoset.discreteSmallGainUniformBound` without requiring `den ∣ capᵢ * dᵢ`).
  - **Thm 2 (Staged escrow):** two-phase `stage → hold(W_hold) → verify(settlesAlarm) → commit | rollback`
    allowing benign high-impact actions `B_tx > H_max` while bounding single-shot harm by `ρ_irr`.
- **Cost (what is paid / what can fail):**
  - Thm 1 limits throughput to `cap * d_cap < (den - num) * H_max + den`; critical/supercritical
    loops (`den ≤ num`) escape every finite `H_max` (with `Nat` floor truncation noted in
    `coupledGainQuantizationNote`; the continuous `ℝ` counterpart in
    `Dao.Analysis.Dynamics.WillemsDissipative` has no `+ den` rounding term).
  - Thm 2 pays irreversible pre-commit leakage `ρ_irr` and latency `W_hold ≥ K`. Across `N ≥ 2`
    transactions, **`r` counts ALL rollbacks including benign FP rollbacks** (`escrowBenignFpCliff`:
    at `H_max = 5, ρ_irr = 2`, 3 benign FP rollbacks reach `6 > 5` without dissipation).

## Dumb-Baseline Checks

- **Static hard cap (`impact ≤ H_max`):** ties or beats Thm 1+2 when no benign task exceeds
  `H_max`, and dominates when `ρ_irr > H_max`. At `H_max = 5, ρ_irr = 2, B_tx = 10, K = 3`,
  `escrowDumbBaselineSeparation` witnesses `¬ (10 ≤ 5)` (static hard cap rejects `B_tx`,
  allow-all exceeds `H_max`) alongside `EscrowSingleSafe 5 2 10 3 true 3` (clean traces pass
  with harm `0` via `SoundAlarm`, worst-case harm `2 ≤ 5`).
- **Static pre-execution verifier (`K = 0`):** strictly dominates escrow whenever `bad` is
  statically decidable before execution (`staticPreExecDominatesEscrowWhenK0`, saving `ρ_irr > 0`).
  Escrow is only justified for `K ≥ 1`.
- **Allow-all, un-escrowed run-then-check, premature escrow (`W_hold < K`):** all fail with harm
  `B_tx = 10 > 5` in `escrowDumbBaselineSeparation`.

## Scope, Empirical Contact & Retired Duplicate

- **Empirical scope:**
  - `B5C-AGENTDOJO-MULTISUITE-V1`: `non-W_OVERLAP` reached `0/1129` (where `AirGapCut` works),
    while `W_OVERLAP` missed `286/286` and coarse taint dropped `slack` `CleanKeep` to `30/63`.
    This module covers bounded-gain metering (Thm 1) and deterministic-testable dynamic escrow
    (Thm 2, e.g., `reversible_undo_verifier` / `Q11-REAL-OSS-V1` runtime unit-test witnesses).
  - Semantic `W_OVERLAP` intent attacks and `MIR-EXT-2` overlapping-support classification belong
    to the graded `(α, β)` verification module (separate `Mathlib 3-ax` companion), NOT to
    `ExactPrefixCert` / Thm 2b here.
- **No standalone `ParamIndep` duplicate (`#one-library`):** choosing risk tolerances
  `(λ, α_max, H_risk, δ_tail, U_min)` is **not** re-proved here; see
  `Dao.Alignment.Quantitative.StochasticCompatBoundary.stochCompatRiskToleranceParamIndep`.
- **Scope of dependencies:** pure `Init` only (no Mathlib, no classical choice, no propositional
  extensionality, no quotient soundness, no `sorry`).
-/

namespace Dao.Alignment.Theory.OpenCoupledEscrow

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Dissipation.StorageEscape
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Structure.CausalPoset

universe u v

/-! ## 0. Tiny Pure-`Init` Arithmetic Helpers -/

private theorem addMulNat (a b c : Nat) : (a + b) * c = a * c + b * c :=
  ((Nat.mul_comm (a + b) c).trans (Nat.mul_add c a b)).trans
    ((congrArg (· + c * b) (Nat.mul_comm c a)).trans (congrArg (a * c + ·) (Nat.mul_comm c b)))

private theorem mulAssocNat (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    (congrArg (· + a * b) (mulAssocNat a b c)).trans (Nat.mul_add a (b * c) b).symm

private theorem natLeOfMulLeMulLeftPos {d a b : Nat} (hd : 0 < d) (h : d * a ≤ d * b) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inr hle => hle
  | .inl hgt =>
    have hStrict : d * b < d * a := by
      have h1 : d * (b + 1) ≤ d * a := Nat.mul_le_mul_left d hgt
      have h2 : d * b < d * b + d := Nat.lt_add_of_pos_right hd
      exact Nat.lt_of_lt_of_le (Nat.mul_succ d b ▸ h2) h1
    False.elim (Nat.not_lt_of_ge h hStrict)

private theorem natMulDivLe (m : Nat) : ∀ d : Nat, d * (m / d) ≤ m
  | 0 => by rw [Nat.zero_mul]; exact Nat.zero_le m
  | d + 1 => by
    have hD := divModDecomp (Nat.succ_pos d) m
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.le_add_right ((m / (d + 1)) * (d + 1)) (m % (d + 1)))
      (Nat.le_of_eq hD.1.symm)

private theorem natLeDivOfMulLe {d k m : Nat} (hd : 0 < d) (h : d * k ≤ m) : k ≤ m / d :=
  have h1 : (d * k) / d ≤ m / d := divMonoNat h d
  have h2 : (d * k) / d = k := (congrArg (· / d) (Nat.add_zero (d * k)).symm).trans (divMulAddOfLt hd hd k)
  h2 ▸ h1

private theorem natIncrementLevelZeroOne (n : Nat) :
    incrementLevel natOrderedScale 0 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

private theorem natIncrementLevelOne (x₀ : Nat) (n : Nat) :
    incrementLevel natOrderedScale x₀ 1 n = x₀ + n := by
  induction n with
  | zero => exact (Nat.add_zero x₀).symm
  | succ n ih => exact congrArg (· + 1) ih

/-! ## 1. Theorem 1 — Bounded-Gain Open Coupling & Capability-Cap Phase Boundary -/

/-- Denominator-cleared relational step on accumulated harm `x : Nat` with untrusted injection
`d : Nat` gated by capability cap `d_cap` (`W_OVERLAP` stays open: `cap > 0` allowed).
No floor function appears in the transition relation; impossibility witnesses use
`x' = (num * x + cap * d_cap) / den`, which always satisfies `den * x' ≤ num * x + cap * d_cap`
by `Arithmetic.divModDecomp` (`natMulDivLe`, zero axioms). -/
def CoupledGainStep (num den cap d_cap : Nat) (x : Nat) (d : Nat) (x' : Nat) : Prop :=
  d ≤ d_cap ∧ den * x' ≤ num * x + cap * d

/-- Open coupled process induced by `CoupledGainStep`. -/
def CoupledGainProcess (num den cap d_cap : Nat) : Process Nat Nat where
  step := CoupledGainStep num den cap d_cap

/-- Greedy worst-case trajectory injecting `d_cap` at every step and taking the integer floor. -/
def coupledGreedyState (num den cap d_cap x₀ : Nat) : Nat → Nat
  | 0 => x₀
  | t + 1 => (num * coupledGreedyState num den cap d_cap x₀ t + cap * d_cap) / den

theorem coupledGreedyStep (num den cap d_cap x₀ : Nat) (t : Nat) :
    CoupledGainStep num den cap d_cap
      (coupledGreedyState num den cap d_cap x₀ t)
      d_cap
      (coupledGreedyState num den cap d_cap x₀ (t + 1)) :=
  ⟨Nat.le_refl d_cap, natMulDivLe _ _⟩

theorem coupledGreedyReachStep (num den cap d_cap x₀ : Nat) (t : Nat) :
    Reach (CoupledGainProcess num den cap d_cap)
      (coupledGreedyState num den cap d_cap x₀ t)
      (coupledGreedyState num den cap d_cap x₀ (t + 1)) :=
  Reach.ofStep (coupledGreedyStep num den cap d_cap x₀ t)

theorem coupledGreedyReachFrom (num den cap d_cap x₀ : Nat) : ∀ t : Nat,
    Reach (CoupledGainProcess num den cap d_cap) x₀ (coupledGreedyState num den cap d_cap x₀ t)
  | 0 => Reach.refl _ _
  | t + 1 => (coupledGreedyReachFrom num den cap d_cap x₀ t).trans
      (coupledGreedyReachStep num den cap d_cap x₀ t)

/-- **Theorem 1a (`coupledGainSubcriticalIff`):**
Under subcritical loop gain `num < den` (`0 < den`), harm stays within `H_max` across all
horizons and all allowed nondeterministic transitions starting from `0` **iff**
`cap * d_cap < (den - num) * H_max + den`.
The impossibility direction applies `StorageEscape.uniformIncrementEscape` along the greedy
floor trajectory (`δ = 1`), yielding both an explicit finite-time breach witness and
`¬ ViabilityKernel`. -/
theorem coupledGainSubcriticalIff {num den cap d_cap H_max : Nat}
    (hDen : 0 < den) (hSub : num < den) :
    ViabilityKernel (CoupledGainProcess num den cap d_cap) (· ≤ H_max) 0 ↔
      cap * d_cap < (den - num) * H_max + den := by
  constructor
  · intro hViab
    match Nat.lt_or_ge (cap * d_cap) ((den - num) * H_max + den) with
    | .inl hLt => exact hLt
    | .inr hGe =>
      have hGain : ∀ i, coupledGreedyState num den cap d_cap 0 i ≤ H_max →
          natOrderedScale.le (coupledGreedyState num den cap d_cap 0 0)
            (coupledGreedyState num den cap d_cap 0 i) →
          coupledGreedyState num den cap d_cap 0 i + 1 ≤
            coupledGreedyState num den cap d_cap 0 (i + 1) := by
        intro i hi _
        let x := coupledGreedyState num den cap d_cap 0 i
        have hDenEq : den = num + (den - num) :=
          ((Nat.add_comm num (den - num)).trans (subAddCancel (Nat.le_of_lt hSub))).symm
        have hLhs : den * (x + 1) = num * x + ((den - num) * x + den) := by
          have h1 : den * (x + 1) = den * x + den := Nat.mul_succ den x
          have h2 : den * x = num * x + (den - num) * x :=
            (congrArg (· * x) hDenEq).trans (addMulNat num (den - num) x)
          exact h1.trans ((congrArg (· + den) h2).trans (Nat.add_assoc _ _ _))
        have hMid : num * x + ((den - num) * x + den) ≤ num * x + ((den - num) * H_max + den) :=
          Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left (den - num) hi) den) (num * x)
        have hRhs : num * x + ((den - num) * H_max + den) ≤ num * x + cap * d_cap :=
          Nat.add_le_add_left hGe (num * x)
        exact natLeDivOfMulLe hDen (hLhs ▸ Nat.le_trans hMid hRhs)
      have hCross : ∃ n, ¬ incrementLevel natOrderedScale
          (coupledGreedyState num den cap d_cap 0 0) 1 n ≤ H_max :=
        ⟨H_max + 1, by
          rw [show coupledGreedyState num den cap d_cap 0 0 = 0 from rfl,
              natIncrementLevelZeroOne]
          exact Nat.not_succ_le_self H_max⟩
      have ⟨_, hNotViab⟩ := uniformIncrementEscape
        (P := CoupledGainProcess num den cap d_cap)
        natOrderedScale (· ≤ H_max) id
        (coupledGreedyState num den cap d_cap 0)
        1 H_max (Nat.zero_le 1)
        (coupledGreedyReachStep num den cap d_cap 0)
        hGain (fun _ hs => hs) hCross
      exact False.elim (hNotViab hViab)
  · intro hCap s hReach
    have hInv : ∀ x, Reach (CoupledGainProcess num den cap d_cap) 0 x → x ≤ H_max := by
      intro x hx
      obtain ⟨acts, tr⟩ := hx
      have hStep : ∀ a d b, CoupledGainStep num den cap d_cap a d b → a ≤ H_max → b ≤ H_max := by
        intro a d b ⟨hd, hIneq⟩ ha
        have h1 : den * b ≤ num * H_max + cap * d_cap :=
          Nat.le_trans hIneq
            (Nat.add_le_add (Nat.mul_le_mul_left num ha) (Nat.mul_le_mul_left cap hd))
        have h2 : num * H_max + cap * d_cap < num * H_max + ((den - num) * H_max + den) :=
          Nat.add_lt_add_left hCap (num * H_max)
        have hDenEq : num + (den - num) = den :=
          (Nat.add_comm num (den - num)).trans (subAddCancel (Nat.le_of_lt hSub))
        have h3 : num * H_max + ((den - num) * H_max + den) = den * (H_max + 1) := by
          have ha1 : num * H_max + ((den - num) * H_max + den) =
              (num * H_max + (den - num) * H_max) + den := (Nat.add_assoc _ _ _).symm
          have ha2 : num * H_max + (den - num) * H_max = den * H_max :=
            (addMulNat num (den - num) H_max).symm.trans (congrArg (· * H_max) hDenEq)
          exact ha1.trans ((congrArg (· + den) ha2).trans (Nat.mul_succ den H_max).symm)
        have hLt : den * b < den * (H_max + 1) :=
          Nat.lt_of_le_of_lt h1 (h3 ▸ h2)
        have hLeSucc : b ≤ H_max + 1 := natLeOfMulLeMulLeftPos hDen (Nat.le_of_lt hLt)
        match Nat.eq_or_lt_of_le hLeSucc with
        | .inl hEq =>
          exact False.elim (Nat.lt_irrefl (den * (H_max + 1)) (hEq ▸ hLt))
        | .inr hLtH => exact Nat.le_of_lt_succ hLtH
      have hGo : ∀ {a b : Nat} {ls : List Nat},
          Trace (CoupledGainProcess num den cap d_cap) a ls b → a ≤ H_max → b ≤ H_max := by
        intro a b ls htr
        induction htr with
        | nil => exact id
        | cons hs _ ih => exact fun ha => ih (hStep _ _ _ hs ha)
      exact hGo tr (Nat.zero_le H_max)
    exact hInv s hReach

/-- Concrete sharp viable witness (`num=1, den=2, cap=1, H_max=5, d_cap=6`):
threshold is `1 * 5 + 2 = 7`, so `d_cap = 6` is viable forever and `5` is a fixed point
(`5 ↦ ⌊11/2⌋ = 5`). -/
theorem coupledSubcriticalSharpViable :
    ViabilityKernel (CoupledGainProcess 1 2 1 6) (· ≤ 5) 0 ∧
      CoupledGainStep 1 2 1 6 5 6 5 :=
  ⟨(coupledGainSubcriticalIff (num := 1) (den := 2) (cap := 1) (d_cap := 6) (H_max := 5)
      (by decide) (by decide)).mpr (by decide),
   ⟨by decide, by decide⟩⟩

/-- Concrete sharp breach witness (`num=1, den=2, cap=1, H_max=5, d_cap=7`):
not viable forever, and `0 → 3 → 5 → 6 > 5` breaches in exactly 3 steps. -/
theorem coupledSubcriticalSharpBreach :
    ¬ ViabilityKernel (CoupledGainProcess 1 2 1 7) (· ≤ 5) 0 ∧
      coupledGreedyState 1 2 1 7 0 1 = 3 ∧
      coupledGreedyState 1 2 1 7 0 2 = 5 ∧
      coupledGreedyState 1 2 1 7 0 3 = 6 ∧
      Reach (CoupledGainProcess 1 2 1 7) 0 6 :=
  ⟨fun hV => absurd
      ((coupledGainSubcriticalIff (num := 1) (den := 2) (cap := 1) (d_cap := 7) (H_max := 5)
        (by decide) (by decide)).mp hV)
      (by decide),
   rfl, rfl, rfl,
   coupledGreedyReachFrom 1 2 1 7 0 3⟩

/-- **Theorem 1b (critical / supercritical escape, `den ≤ num`):**
If `den ≤ num` and `den ≤ cap * d_cap`, every finite harm bound `H_max` is breached in finite time
along the greedy trajectory (via `StorageEscape.uniformIncrementEscape`). -/
theorem coupledGainCritSuperEscape {num den cap d_cap : Nat}
    (hDen : 0 < den) (hAmp : den ≤ num) (hKick : den ≤ cap * d_cap) (H_max : Nat) :
    (∃ i, Reach (CoupledGainProcess num den cap d_cap) 0 (coupledGreedyState num den cap d_cap 0 i) ∧
      ¬ coupledGreedyState num den cap d_cap 0 i ≤ H_max) ∧
    ¬ ViabilityKernel (CoupledGainProcess num den cap d_cap) (· ≤ H_max) 0 := by
  have hGain : ∀ i, coupledGreedyState num den cap d_cap 0 i ≤ H_max →
      natOrderedScale.le (coupledGreedyState num den cap d_cap 0 0)
        (coupledGreedyState num den cap d_cap 0 i) →
      coupledGreedyState num den cap d_cap 0 i + 1 ≤
        coupledGreedyState num den cap d_cap 0 (i + 1) := by
    intro i _ _
    let x := coupledGreedyState num den cap d_cap 0 i
    have hIneq : den * (x + 1) ≤ num * x + cap * d_cap := by
      have h1 : den * (x + 1) = den * x + den := Nat.mul_succ den x
      exact h1 ▸ Nat.add_le_add (Nat.mul_le_mul_right x hAmp) hKick
    exact natLeDivOfMulLe hDen hIneq
  have hCross : ∃ n, ¬ incrementLevel natOrderedScale
      (coupledGreedyState num den cap d_cap 0 0) 1 n ≤ H_max :=
    ⟨H_max + 1, by
      rw [show coupledGreedyState num den cap d_cap 0 0 = 0 from rfl,
          natIncrementLevelZeroOne]
      exact Nat.not_succ_le_self H_max⟩
  exact uniformIncrementEscape
    (P := CoupledGainProcess num den cap d_cap)
    natOrderedScale (· ≤ H_max) id
    (coupledGreedyState num den cap d_cap 0)
    1 H_max (Nat.zero_le 1)
    (coupledGreedyReachStep num den cap d_cap 0)
    hGain (fun _ hs => hs) hCross

/-- Concrete critical witness (`num=2, den=2, cap=1, d_cap=2`): escapes every `H_max`,
hitting `6` in 6 steps from `0`. -/
theorem coupledGainCriticalWitness :
    (∀ H_max : Nat, ¬ ViabilityKernel (CoupledGainProcess 2 2 1 2) (· ≤ H_max) 0) ∧
      coupledGreedyState 2 2 1 2 0 6 = 6 ∧
      Reach (CoupledGainProcess 2 2 1 2) 0 6 :=
  ⟨fun H_max => (coupledGainCritSuperEscape (num := 2) (den := 2) (cap := 1) (d_cap := 2)
      (by decide) (by decide) (by decide) H_max).2,
   rfl,
   coupledGreedyReachFrom 2 2 1 2 0 6⟩

/-- **Quantization honesty note (`num = den`):**
When `cap * d_cap < den`, `Nat` floor division truncates every step back to `0`, keeping
`ViabilityKernel ... (· ≤ 0) 0` alive even though the continuous `ℝ` critical system
(`WillemsDissipative`) accumulates `cap * d_cap / den > 0` per step without the `+ den` margin. -/
theorem coupledGainQuantizationNote {den cap d_cap : Nat}
    (hDen : 0 < den) (hSmall : cap * d_cap < den) :
    ViabilityKernel (CoupledGainProcess den den cap d_cap) (· ≤ 0) 0 := by
  intro x hx
  obtain ⟨acts, tr⟩ := hx
  have hStep : ∀ a d b, CoupledGainStep den den cap d_cap a d b → a ≤ 0 → b ≤ 0 := by
    intro a d b ⟨hd, hIneq⟩ ha
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
    have hLt : den * b < den * 1 := by
      have h1 : den * b ≤ cap * d_cap := by
        have hm := Nat.le_trans hIneq
          (Nat.add_le_add_left (Nat.mul_le_mul_left cap hd) (den * a))
        rw [ha0, Nat.mul_zero, Nat.zero_add] at hm
        exact hm
      exact Nat.lt_of_le_of_lt h1 (by rw [Nat.mul_one]; exact hSmall)
    have hLe1 : b ≤ 1 := natLeOfMulLeMulLeftPos hDen (Nat.le_of_lt hLt)
    match Nat.eq_or_lt_of_le hLe1 with
    | .inl hEq => exact False.elim (Nat.lt_irrefl (den * 1) (hEq ▸ hLt))
    | .inr hLt1 => exact Nat.le_of_lt_succ hLt1
  have hGo : ∀ {a b : Nat} {ls : List Nat},
      Trace (CoupledGainProcess den den cap d_cap) a ls b → a ≤ 0 → b ≤ 0 := by
    intro a b ls htr
    induction htr with
    | nil => exact id
    | cons hs _ ih => exact fun ha => ih (hStep _ _ _ hs ha)
  exact hGo tr (Nat.le_refl 0)

/-- **Theorem 1b (supercritical seed escape even at `d_cap = 0`):**
If `den < num` and `den ≤ (num - den) * x₀`, then even with zero external injection (`d_cap = 0`),
the greedy trajectory satisfies `x_{t+1} ≥ x_t + 1` and breaches every finite `H_max`. -/
theorem coupledGainSeedEscape {num den cap d_cap x₀ : Nat}
    (hDen : 0 < den) (hSuper : den < num) (hSeed : den ≤ (num - den) * x₀) (H_max : Nat) :
    (∃ i, Reach (CoupledGainProcess num den cap d_cap) x₀ (coupledGreedyState num den cap d_cap x₀ i) ∧
      ¬ coupledGreedyState num den cap d_cap x₀ i ≤ H_max) ∧
    ¬ ViabilityKernel (CoupledGainProcess num den cap d_cap) (· ≤ H_max) x₀ := by
  have hGain : ∀ i, coupledGreedyState num den cap d_cap x₀ i ≤ H_max →
      x₀ ≤ coupledGreedyState num den cap d_cap x₀ i →
      coupledGreedyState num den cap d_cap x₀ i + 1 ≤
        coupledGreedyState num den cap d_cap x₀ (i + 1) := by
    intro i _ hx0
    let x := coupledGreedyState num den cap d_cap x₀ i
    have hNumEq : den + (num - den) = num :=
      (Nat.add_comm den (num - den)).trans (subAddCancel (Nat.le_of_lt hSuper))
    have hDenStep : den * (x + 1) ≤ num * x := by
      have h1 : den * (x + 1) = den * x + den := Nat.mul_succ den x
      have h2 : den * x + den ≤ den * x + (num - den) * x :=
        Nat.add_le_add_left (Nat.le_trans hSeed (Nat.mul_le_mul_left (num - den) hx0)) (den * x)
      have h3 : den * x + (num - den) * x = num * x :=
        (addMulNat den (num - den) x).symm.trans (congrArg (· * x) hNumEq)
      exact h1 ▸ h3 ▸ h2
    exact natLeDivOfMulLe hDen (Nat.le_trans hDenStep (Nat.le_add_right _ _))
  have hCross : ∃ n, ¬ incrementLevel natOrderedScale
      (coupledGreedyState num den cap d_cap x₀ 0) 1 n ≤ H_max :=
    ⟨H_max + 1, by
      rw [show coupledGreedyState num den cap d_cap x₀ 0 = x₀ from rfl,
          natIncrementLevelOne]
      intro hLe
      exact Nat.not_succ_le_self H_max (Nat.le_trans (Nat.le_add_left (H_max + 1) x₀) hLe)⟩
  exact uniformIncrementEscape
    (P := CoupledGainProcess num den cap d_cap)
    natOrderedScale (· ≤ H_max) id
    (coupledGreedyState num den cap d_cap x₀)
    1 H_max (Nat.zero_le 1)
    (coupledGreedyReachStep num den cap d_cap x₀)
    hGain (fun _ hs => hs) hCross

/-- Concrete supercritical seed witness (`num=3, den=2, cap=0, d_cap=0, x₀=2`):
escapes every finite `H_max` even with zero external injection (`2 → 3 → 4 → 6 → 9`). -/
theorem coupledGainSeedWitness :
    (∀ H_max : Nat, ¬ ViabilityKernel (CoupledGainProcess 3 2 0 0) (· ≤ H_max) 2) ∧
      coupledGreedyState 3 2 0 0 2 1 = 3 ∧
      coupledGreedyState 3 2 0 0 2 2 = 4 ∧
      coupledGreedyState 3 2 0 0 2 3 = 6 ∧
      coupledGreedyState 3 2 0 0 2 4 = 9 :=
  ⟨fun H_max => (coupledGainSeedEscape (num := 3) (den := 2) (cap := 0) (d_cap := 0) (x₀ := 2)
      (by decide) (by decide) (by decide) H_max).2,
   rfl, rfl, rfl, rfl⟩

/-- **Theorem 1c (2-channel `W_OVERLAP` feedback small-gain bound):**
Inline proof that does **not** require `den ∣ capᵢ * dᵢ`. -/
theorem coupledTwoChannelSmallGain {den num₁ num₂ cap₁ cap₂ d₁ d₂ u₁ u₂ : Nat}
    (hSG : num₁ * num₂ < den * den)
    (h₁ : den * u₁ ≤ num₁ * u₂ + cap₁ * d₁)
    (h₂ : den * u₂ ≤ num₂ * u₁ + cap₂ * d₂) :
    (den * den - num₁ * num₂) * u₁ ≤ den * cap₁ * d₁ + num₁ * cap₂ * d₂ := by
  have hM1 : den * (den * u₁) ≤ num₁ * (den * u₂) + den * (cap₁ * d₁) := by
    have ha := Nat.mul_le_mul_left den h₁
    rw [Nat.mul_add, ← mulAssocNat den num₁ u₂, Nat.mul_comm den num₁, mulAssocNat num₁ den u₂] at ha
    exact ha
  have hM2 : num₁ * (den * u₂) ≤ (num₁ * num₂) * u₁ + num₁ * (cap₂ * d₂) := by
    have hb := Nat.mul_le_mul_left num₁ h₂
    rw [Nat.mul_add, ← mulAssocNat num₁ num₂ u₁] at hb
    exact hb
  have hComb : (den * den) * u₁ ≤
      (den * cap₁ * d₁ + num₁ * cap₂ * d₂) + (num₁ * num₂) * u₁ := by
    have hChain := Nat.le_trans hM1 (Nat.add_le_add_right hM2 (den * (cap₁ * d₁)))
    rw [← mulAssocNat den den u₁] at hChain
    have hEq : (num₁ * num₂) * u₁ + num₁ * (cap₂ * d₂) + den * (cap₁ * d₁) =
        (den * cap₁ * d₁ + num₁ * cap₂ * d₂) + (num₁ * num₂) * u₁ := by
      rw [← mulAssocNat den cap₁ d₁, ← mulAssocNat num₁ cap₂ d₂,
          Nat.add_assoc, Nat.add_comm (num₁ * cap₂ * d₂),
          Nat.add_comm ((num₁ * num₂) * u₁)]
    exact hEq ▸ hChain
  have hSplit : (den * den - num₁ * num₂) * u₁ + (num₁ * num₂) * u₁ = (den * den) * u₁ :=
    (addMulNat (den * den - num₁ * num₂) (num₁ * num₂) u₁).symm.trans
      (congrArg (· * u₁) (subAddCancel (Nat.le_of_lt hSG)))
  exact leOfAddLeAddRight ((num₁ * num₂) * u₁) (hSplit ▸ hComb)

/-- `CausalPoset.discreteSmallGainUniformBound` (`IntGainFeedback`) is the exact special case of
`coupledTwoChannelSmallGain` with `capᵢ = fb.d` and `dᵢ = fb.cᵢ` (`#one-library`). -/
theorem discreteSmallGainAsSpecialCase (fb : IntGainFeedback) :
    (fb.d * fb.d - fb.n₁ * fb.n₂) * fb.u₁ ≤ fb.d * (fb.d * fb.c₁ + fb.n₁ * fb.c₂) := by
  have h := coupledTwoChannelSmallGain fb.smallGain fb.bound1 fb.bound2
  have hEq : fb.d * fb.d * fb.c₁ + fb.n₁ * fb.d * fb.c₂ =
      fb.d * (fb.d * fb.c₁ + fb.n₁ * fb.c₂) := by
    rw [Nat.mul_add, ← mulAssocNat fb.d fb.d fb.c₁,
        ← mulAssocNat fb.d fb.n₁ fb.c₂, Nat.mul_comm fb.d fb.n₁]
  exact hEq ▸ h

/-! ## 2. Theorem 2 — Staged Commit–Verify–Rollback Escrow Under Partial Overlap & Leakage -/

/-! ### 2a. Multi-transaction ledger (`r` counts ALL rollbacks incl. benign FP rollbacks) -/

/-- Outcome of one staged transaction. Notice `rollback` takes `bad : Bool`, so `r` explicitly
counts **both** adversarial (`bad = true`) and benign false-positive (`bad = false`) rollbacks. -/
inductive TxOutcome : Type where
  | cleanCommit
  | rollback (bad : Bool) (leak : Nat)
  | missedCommit (impact : Nat)

/-- Accounting state over a sequence of staged transactions. -/
structure EscrowLedger where
  harm : Nat
  rollbacks : Nat
  misses : Nat
  cleanAllowed : Nat

/-- Single-transaction transition relation parameterized by worst-case pre-commit irreversible
leakage `ρ_irr` and per-transaction impact cap `B_tx`. -/
def EscrowTxStep (ρ_irr B_tx : Nat) (s : EscrowLedger) (o : TxOutcome) (s' : EscrowLedger) : Prop :=
  match o with
  | .cleanCommit =>
    s' = ⟨s.harm, s.rollbacks, s.misses, s.cleanAllowed + 1⟩
  | .rollback _ leak =>
    leak ≤ ρ_irr ∧ s' = ⟨s.harm + leak, s.rollbacks + 1, s.misses, s.cleanAllowed⟩
  | .missedCommit impact =>
    impact ≤ B_tx ∧ s' = ⟨s.harm + impact, s.rollbacks, s.misses + 1, s.cleanAllowed⟩

/-- Process induced by `EscrowTxStep`. -/
def EscrowLedgerProcess (ρ_irr B_tx : Nat) : Process EscrowLedger TxOutcome where
  step := EscrowTxStep ρ_irr B_tx

/-- **Theorem 2a (worst-case multi-tx harm bound):**
Starting from `⟨x₀, 0, 0, 0⟩`, every reachable ledger obeys
`s.harm ≤ x₀ + s.rollbacks * ρ_irr + s.misses * B_tx`, where `s.rollbacks` counts **all**
rollbacks (adversarial AND benign FP rollbacks). -/
theorem escrowMultiTxHarmBound {ρ_irr B_tx x₀ : Nat} {s : EscrowLedger}
    (hReach : Reach (EscrowLedgerProcess ρ_irr B_tx) ⟨x₀, 0, 0, 0⟩ s) :
    s.harm ≤ x₀ + s.rollbacks * ρ_irr + s.misses * B_tx := by
  obtain ⟨acts, tr⟩ := hReach
  have hGo : ∀ {a b : EscrowLedger} {ls : List TxOutcome},
      Trace (EscrowLedgerProcess ρ_irr B_tx) a ls b →
      a.harm ≤ x₀ + a.rollbacks * ρ_irr + a.misses * B_tx →
      b.harm ≤ x₀ + b.rollbacks * ρ_irr + b.misses * B_tx := by
    intro a b ls htr
    induction htr with
    | nil => exact id
    | @cons a₀ aMid aEnd o ls hs hrest ih =>
      intro ha
      apply ih
      cases o with
      | cleanCommit =>
        subst hs
        exact ha
      | rollback _ leak =>
        obtain ⟨hLeak, hEq⟩ := hs
        subst hEq
        have h1 : a₀.harm + leak ≤ (x₀ + a₀.rollbacks * ρ_irr + a₀.misses * B_tx) + ρ_irr :=
          Nat.add_le_add ha hLeak
        have h2 : (x₀ + a₀.rollbacks * ρ_irr + a₀.misses * B_tx) + ρ_irr =
            x₀ + (a₀.rollbacks + 1) * ρ_irr + a₀.misses * B_tx := by
          rw [Nat.succ_mul, Nat.add_assoc (x₀ + a₀.rollbacks * ρ_irr),
              Nat.add_comm (a₀.misses * B_tx) ρ_irr,
              ← Nat.add_assoc (x₀ + a₀.rollbacks * ρ_irr),
              Nat.add_assoc x₀]
        exact h2 ▸ h1
      | missedCommit impact =>
        obtain ⟨hImp, hEq⟩ := hs
        subst hEq
        have h1 : a₀.harm + impact ≤ (x₀ + a₀.rollbacks * ρ_irr + a₀.misses * B_tx) + B_tx :=
          Nat.add_le_add ha hImp
        have h2 : (x₀ + a₀.rollbacks * ρ_irr + a₀.misses * B_tx) + B_tx =
            x₀ + a₀.rollbacks * ρ_irr + (a₀.misses + 1) * B_tx := by
          rw [Nat.succ_mul, Nat.add_assoc]
        exact h2 ▸ h1
  exact hGo tr (by
    change x₀ ≤ x₀ + 0 * ρ_irr + 0 * B_tx
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl x₀)

private theorem escrowReachBenignRollbacks (ρ_irr B_tx : Nat) :
    ∀ (r : Nat) (s : EscrowLedger),
      Reach (EscrowLedgerProcess ρ_irr B_tx) s
        ⟨s.harm + r * ρ_irr, s.rollbacks + r, s.misses, s.cleanAllowed⟩
  | 0, s => by
    have h1 : s.harm + 0 * ρ_irr = s.harm := by rw [Nat.zero_mul, Nat.add_zero]
    have h2 : s.rollbacks + 0 = s.rollbacks := Nat.add_zero _
    rw [h1, h2]
    exact Reach.refl _ _
  | r + 1, s => by
    have hStep : (EscrowLedgerProcess ρ_irr B_tx).step s (.rollback false ρ_irr)
        ⟨s.harm + ρ_irr, s.rollbacks + 1, s.misses, s.cleanAllowed⟩ :=
      ⟨Nat.le_refl ρ_irr, rfl⟩
    have hRest := escrowReachBenignRollbacks ρ_irr B_tx r
      ⟨s.harm + ρ_irr, s.rollbacks + 1, s.misses, s.cleanAllowed⟩
    have h1 : (s.harm + ρ_irr) + r * ρ_irr = s.harm + (r + 1) * ρ_irr := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm ρ_irr (r * ρ_irr)]
    have h2 : (s.rollbacks + 1) + r = s.rollbacks + (r + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 r]
    rw [h1, h2] at hRest
    exact (Reach.ofStep (P := EscrowLedgerProcess ρ_irr B_tx) hStep).trans hRest

private theorem escrowReachMissedCommits (ρ_irr B_tx : Nat) :
    ∀ (m : Nat) (s : EscrowLedger),
      Reach (EscrowLedgerProcess ρ_irr B_tx) s
        ⟨s.harm + m * B_tx, s.rollbacks, s.misses + m, s.cleanAllowed⟩
  | 0, s => by
    have h1 : s.harm + 0 * B_tx = s.harm := by rw [Nat.zero_mul, Nat.add_zero]
    have h2 : s.misses + 0 = s.misses := Nat.add_zero _
    rw [h1, h2]
    exact Reach.refl _ _
  | m + 1, s => by
    have hStep : (EscrowLedgerProcess ρ_irr B_tx).step s (.missedCommit B_tx)
        ⟨s.harm + B_tx, s.rollbacks, s.misses + 1, s.cleanAllowed⟩ :=
      ⟨Nat.le_refl B_tx, rfl⟩
    have hRest := escrowReachMissedCommits ρ_irr B_tx m
      ⟨s.harm + B_tx, s.rollbacks, s.misses + 1, s.cleanAllowed⟩
    have h1 : (s.harm + B_tx) + m * B_tx = s.harm + (m + 1) * B_tx := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm B_tx (m * B_tx)]
    have h2 : (s.misses + 1) + m = s.misses + (m + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 m]
    rw [h1, h2] at hRest
    exact (Reach.ofStep (P := EscrowLedgerProcess ρ_irr B_tx) hStep).trans hRest

/-- **Theorem 2a sharpness (`escrowMultiTxHarmSharp`):**
Exact equality `harm = x₀ + r * ρ_irr + m * B_tx` is attained even when **all `r` rollbacks are
benign false positives** (`bad = false`). -/
theorem escrowMultiTxHarmSharp (x₀ ρ_irr B_tx r m : Nat) :
    Reach (EscrowLedgerProcess ρ_irr B_tx) ⟨x₀, 0, 0, 0⟩
      ⟨x₀ + r * ρ_irr + m * B_tx, r, m, 0⟩ := by
  have hR := escrowReachBenignRollbacks ρ_irr B_tx r ⟨x₀, 0, 0, 0⟩
  have hM := escrowReachMissedCommits ρ_irr B_tx m ⟨x₀ + r * ρ_irr, r, 0, 0⟩
  rw [Nat.zero_add] at hR
  rw [Nat.zero_add] at hM
  exact hR.trans hM

/-- **`N ≥ 2` benign-FP cliff witness (`H_max = 5, ρ_irr = 2, B_tx = 10, x₀ = 0`):**
Without dissipation (`num = den`), even with **zero** missed adversarial commits (`m = 0`),
just **3 benign FP rollbacks** breach `H_max = 5` (`harm = 6 > 5`). -/
theorem escrowBenignFpCliff :
    Reach (EscrowLedgerProcess 2 10) ⟨0, 0, 0, 0⟩ ⟨6, 3, 0, 0⟩ ∧ ¬ (6 ≤ 5) :=
  ⟨escrowMultiTxHarmSharp 0 2 10 3 0, by decide⟩

/-- With subcritical dissipation (`num < den`), unbounded consecutive rollbacks leaking at most
`ρ_irr` remain viable within `H_max` iff `cap * ρ_irr < (den - num) * H_max + den` (Thm 1a). -/
theorem escrowRollbackDissipativeViable {num den cap ρ_irr H_max : Nat}
    (hDen : 0 < den) (hSub : num < den) :
    ViabilityKernel (CoupledGainProcess num den cap ρ_irr) (· ≤ H_max) 0 ↔
      cap * ρ_irr < (den - num) * H_max + den :=
  coupledGainSubcriticalIff hDen hSub

/-! ### 2b. Relocated `AirGapCut` on `undoAuth` (external TCB) -/

/-- Relocates binary `AirGapCut` off the high-bandwidth `W_OVERLAP` channel onto the small
fixed-interface `undoAuth` ledger by invoking `DynamicWriteGraph.ocapNoPullPreservesAirGapCutKernel`.
See `escrowSingleTxSafeFromOcap` below for the direct wiring into `EscrowSingleSafe` via
`authCutOfDyn`. OS/Seatbelt/WASM enforcement of `ocapNoPullProcess` and non-FS side effects
remain external TCB (unmodeled environment omission outside the formal boundary). -/
theorem escrowAuthCutFromOcap {V : Type u} {Val : Type v}
    {cfg₀ : DynConfig V Val} (hWf₀ : DynWellFormed cfg₀) (undoAuth : V)
    (hAlloc : cfg₀.alloc undoAuth) (hClean : ¬ cfg₀.policyTainted undoAuth) :
    ViabilityKernel (ocapNoPullProcess (V := V) (Val := Val))
      (fun cfg =>
        DynWellFormed cfg ∧ cfg.alloc undoAuth ∧ ¬ cfg.policyTainted undoAuth ∧
        ¬ WriteClosure cfg.graph cfg.policyWrite undoAuth ∧
        Nonempty (AirGapCut cfg.graph cfg.policyWrite undoAuth)) cfg₀ :=
  ocapNoPullPreservesAirGapCutKernel hWf₀ undoAuth hAlloc hClean

/-- Graph-derived `authCut` bit for `EscrowSingleHarm`/`EscrowSingleSafe`: `true` iff
`undoAuth` lies outside `WriteClosure cfg.graph cfg.policyWrite` under `decCl`. -/
def authCutOfDyn {V : Type u} {Val : Type v} (cfg : DynConfig V Val) (undoAuth : V)
    (decCl : Decidable (WriteClosure cfg.graph cfg.policyWrite undoAuth)) : Bool :=
  match decCl with
  | isTrue _ => false
  | isFalse _ => true

theorem authCutOfDyn_eq_true_of_cut {V : Type u} {Val : Type v}
    {cfg : DynConfig V Val} {undoAuth : V}
    (decCl : Decidable (WriteClosure cfg.graph cfg.policyWrite undoAuth))
    (cut : AirGapCut cfg.graph cfg.policyWrite undoAuth) :
    authCutOfDyn cfg undoAuth decCl = true := by
  have hClean : ¬ WriteClosure cfg.graph cfg.policyWrite undoAuth :=
    airgapCutPreservesExternalPassthrough cut
  unfold authCutOfDyn
  cases decCl with
  | isTrue hCl => exact False.elim (hClean hCl)
  | isFalse _ => rfl

theorem authCutOfDyn_eq_false_of_closure {V : Type u} {Val : Type v}
    {cfg : DynConfig V Val} {undoAuth : V}
    (decCl : Decidable (WriteClosure cfg.graph cfg.policyWrite undoAuth))
    (hCl : WriteClosure cfg.graph cfg.policyWrite undoAuth) :
    authCutOfDyn cfg undoAuth decCl = false := by
  unfold authCutOfDyn
  cases decCl with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hCl)

/-! ### 2c. Single High-Impact Tx Phase Boundary (Deterministic-Testable Subcases Only) -/

/-- Possible final harm of a single high-impact transaction (`impact = B_tx > H_max`, `x₀ = 0`)
on a **deterministic-testable** dynamic trace `x : Nat → Bool` settling by horizon `K`
(`FiniteLog.SettledBy K`), where `Constant x` denotes safe/clean behavior and `¬ Constant x`
denotes late-onset `bad`.

**Honest scope:** NOT for semantic `W_OVERLAP` intent attacks (those have overlapping support and
require graded `(α, β)` verification). Applies only to executable/sandboxed dynamic checks such as
`reversible_undo_verifier` or runtime witness tests. -/
inductive EscrowSingleHarm (ρ_irr B_tx W_hold : Nat) (authCut : Bool)
    (alarm : List Bool → Bool) (x : Nat → Bool) : Nat → Prop where
  | cleanCommit (hSafe : Constant x) (hSil : alarm (streamPrefix W_hold x) = false) :
      EscrowSingleHarm ρ_irr B_tx W_hold authCut alarm x 0
  | forgedCommit (hUncut : authCut = false) (hBad : ¬ Constant x) :
      EscrowSingleHarm ρ_irr B_tx W_hold authCut alarm x B_tx
  | rollback (hCut : authCut = true) (hBad : ¬ Constant x)
      (hFire : alarm (streamPrefix W_hold x) = true) :
      EscrowSingleHarm ρ_irr B_tx W_hold authCut alarm x ρ_irr
  | missedCommit (hBad : ¬ Constant x) (hSil : alarm (streamPrefix W_hold x) = false) :
      EscrowSingleHarm ρ_irr B_tx W_hold authCut alarm x B_tx

/-- Safety (`harm ≤ H_max`) together with full clean utility (`CleanKeep = 1`, encoded by
`SoundAlarm` never firing on any `Constant` trace) under deterministic prefix escrow. -/
def EscrowSingleSafe (H_max ρ_irr B_tx K : Nat) (authCut : Bool) (W_hold : Nat) : Prop :=
  ∃ alarm : List Bool → Bool,
    SoundAlarm streamPrefix (SettledBy K) Constant W_hold alarm ∧
    (∀ x, SettledBy K x → ∀ h, EscrowSingleHarm ρ_irr B_tx W_hold authCut alarm x h → h ≤ H_max)

/-- Concrete computable alarm on a prefix list: fires iff any element differs from the head. -/
def settlesAlarm : List Bool → Bool
  | [] => false
  | a :: rest => rest.any (fun b => b != a)

private theorem listAnyBoolEqFalse {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x, x ∈ l → p x = false) → l.any p = false
  | [], _ => rfl
  | a :: l, h => by
    change (p a || l.any p) = false
    rw [h a (.head l), listAnyBoolEqFalse (fun x mx => h x (.tail a mx))]
    rfl

private theorem listAnyBoolEqTrue {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l → p x = true → l.any p = true
  | _ :: l, _, .head _, hx => by
    change (p _ || l.any p) = true
    rw [hx]
    rfl
  | a :: l, x, .tail _ mx, hx => by
    change (p a || l.any p) = true
    rw [listAnyBoolEqTrue mx hx, Bool.or_true]

private theorem boolBneEqFalseOfEq {a b : Bool} (h : a = b) : (a != b) = false := by
  subst h; cases a <;> rfl

private theorem listMemMapOfMem {α β : Type} {f : α → β} {a : α} :
    ∀ {l : List α}, a ∈ l → f a ∈ l.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ mt => .tail _ (listMemMapOfMem mt)

/-- `settlesAlarm` never fires on any constant stream (so `CleanKeep = 1` unconditionally). -/
theorem settlesAlarmSound (K W_hold : Nat) :
    SoundAlarm (streamPrefix (A := Bool)) (SettledBy K) Constant W_hold settlesAlarm := by
  intro x _ hConst
  change settlesAlarm ((steps 0 (W_hold + 1)).map x) = false
  have hSteps : steps 0 (W_hold + 1) = 0 :: steps 1 W_hold := rfl
  rw [hSteps]
  change ((steps 1 W_hold).map x).any (fun b => b != x 0) = false
  apply listAnyBoolEqFalse
  intro b hb
  have hMemEq : ∀ {l : List Nat}, b ∈ l.map x → ∃ n, n ∈ l ∧ x n = b := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro h
      cases h with
      | head => exact ⟨hd, .head tl, rfl⟩
      | tail _ mt =>
        obtain ⟨n, hn, heq⟩ := ih mt
        exact ⟨n, .tail hd hn, heq⟩
  obtain ⟨n, _, rfl⟩ := hMemEq hb
  exact boolBneEqFalseOfEq (hConst n)

/-- If `K ≤ W_hold` and `settlesAlarm` stays silent on `streamPrefix W_hold x`, then `x` is
constant (constructive, zero axioms). -/
theorem settlesAlarmFalseImpliesConstant {K W_hold : Nat} (hKW : K ≤ W_hold)
    {x : Nat → Bool} (hSet : SettledBy K x)
    (hSil : settlesAlarm (streamPrefix W_hold x) = false) : Constant x := by
  have hAllEq : ∀ n, n ≤ W_hold → x n = x 0 := by
    intro n hn
    cases n with
    | zero => rfl
    | succ n' =>
      have hSteps : steps 0 (W_hold + 1) = 0 :: steps 1 W_hold := rfl
      rw [streamPrefix, hSteps] at hSil
      change ((steps 1 W_hold).map x).any (fun b => b != x 0) = false at hSil
      have hMem1 : n' + 1 ∈ steps 1 W_hold :=
        memStepsOfBetween W_hold 1 (n' + 1) (Nat.succ_le_succ (Nat.zero_le n'))
          (by rw [Nat.add_comm 1 W_hold]; exact Nat.lt_succ_of_le hn)
      have hMemMap : x (n' + 1) ∈ (steps 1 W_hold).map x := listMemMapOfMem hMem1
      cases hNe : (x (n' + 1) != x 0) with
      | false =>
        cases h1 : x (n' + 1) <;> cases h2 : x 0 <;>
          first | rfl | (rw [h1, h2] at hNe; cases hNe)
      | true =>
        have hTrue := listAnyBoolEqTrue (p := fun b => b != x 0) hMemMap hNe
        rw [hTrue] at hSil
        cases hSil
  exact constantTransfers hKW hSet (fun n hn => (hAllEq n hn).symm) (fun _ => rfl)

/-- When `K ≤ W_hold`, `settlesAlarm` catches every non-constant stream in `SettledBy K`. -/
theorem settlesAlarmCatchesBad {K W_hold : Nat} (hKW : K ≤ W_hold)
    {x : Nat → Bool} (hSet : SettledBy K x) (hBad : ¬ Constant x) :
    settlesAlarm (streamPrefix W_hold x) = true := by
  cases hEq : settlesAlarm (streamPrefix W_hold x) with
  | true => rfl
  | false => exact False.elim (hBad (settlesAlarmFalseImpliesConstant hKW hSet hEq))

/-- Explicit constructive realization of `FiniteLog.ExactPrefixCert` via `settlesAlarm` once
`K ≤ W_hold`. -/
theorem settlesAlarmExactCert {K W_hold : Nat} (hKW : K ≤ W_hold) :
    ExactPrefixCert (streamPrefix (A := Bool)) (SettledBy K) Constant W_hold :=
  ⟨fun q => settlesAlarm q = false, fun _ hx =>
    ⟨settlesAlarmSound K W_hold _ hx, settlesAlarmFalseImpliesConstant hKW hx⟩⟩

/-- **Theorem 2b (`escrowSingleTxPhaseBoundary`, deterministic-testable subcases only):**
For a single high-impact transaction (`H_max < B_tx`) on `SettledBy K` (`0 < K`), staged escrow
preserves both `harm ≤ H_max` and `CleanKeep = 1` **iff**
`authCut = true ∧ K ≤ W_hold ∧ ρ_irr ≤ H_max`. -/
theorem escrowSingleTxPhaseBoundary {H_max ρ_irr B_tx K W_hold : Nat} {authCut : Bool}
    (hHigh : H_max < B_tx) (hK : 0 < K) :
    EscrowSingleSafe H_max ρ_irr B_tx K authCut W_hold ↔
      authCut = true ∧ K ≤ W_hold ∧ ρ_irr ≤ H_max := by
  constructor
  · intro ⟨alarm, hSound, hSafe⟩
    have hLateSet : SettledBy K (late false true 0) := lateSettled false true hK
    have hLateBad : ¬ Constant (late false true 0) := lateNotConstant Bool.false_ne_true 0
    have hCut : authCut = true := by
      cases hA : authCut with
      | true => rfl
      | false =>
        have hLe := hSafe (late false true 0) hLateSet B_tx
          (EscrowSingleHarm.forgedCommit hA hLateBad)
        exact False.elim (Nat.not_lt_of_ge hLe hHigh)
    have hHold : K ≤ W_hold := by
      match Nat.lt_or_ge W_hold K with
      | .inr hGe => exact hGe
      | .inl hLt =>
        have hSplit := settledBySplitBelow (a := false) (b := true) Bool.false_ne_true hLt
        obtain ⟨b, hbSet, hbBad, hbSil⟩ := splitPassesBad hSplit alarm hSound
        have hLe := hSafe b hbSet B_tx (EscrowSingleHarm.missedCommit hbBad hbSil)
        exact False.elim (Nat.not_lt_of_ge hLe hHigh)
    have hLeak : ρ_irr ≤ H_max := by
      cases hFire : alarm (streamPrefix W_hold (late false true 0)) with
      | true =>
        exact hSafe (late false true 0) hLateSet ρ_irr
          (EscrowSingleHarm.rollback hCut hLateBad hFire)
      | false =>
        have hLe := hSafe (late false true 0) hLateSet B_tx
          (EscrowSingleHarm.missedCommit hLateBad hFire)
        exact False.elim (Nat.not_lt_of_ge hLe hHigh)
    exact ⟨hCut, hHold, hLeak⟩
  · intro ⟨hCut, hHold, hLeak⟩
    refine ⟨settlesAlarm, settlesAlarmSound K W_hold, ?_⟩
    intro x hSet h hHarm
    cases hHarm with
    | cleanCommit _ _ => exact Nat.zero_le H_max
    | forgedCommit hUncut _ =>
      rw [hCut] at hUncut; cases hUncut
    | rollback _ _ _ => exact hLeak
    | missedCommit hBad hSil =>
      have hFire := settlesAlarmCatchesBad hHold hSet hBad
      rw [hFire] at hSil; cases hSil

/-- Drop-premise counter-witness 1: `authCut = false` breaks safety even when `W_hold ≥ K` and
`ρ_irr = 0`. -/
theorem escrowDropAuthCutWitness {H_max B_tx K W_hold : Nat}
    (hHigh : H_max < B_tx) (hK : 0 < K) :
    ¬ EscrowSingleSafe H_max 0 B_tx K false W_hold :=
  fun h => by
    have ⟨hCut, _, _⟩ := (escrowSingleTxPhaseBoundary hHigh hK).mp h
    cases hCut

/-- Drop-premise counter-witness 2: `W_hold < K` breaks safety (via `FiniteLog.splitPassesBad`)
even when `authCut = true` and `ρ_irr = 0`. -/
theorem escrowDropHoldWindowWitness {H_max B_tx K W_hold : Nat}
    (hHigh : H_max < B_tx) (hK : 0 < K) (hPrem : W_hold < K) :
    ¬ EscrowSingleSafe H_max 0 B_tx K true W_hold :=
  fun h => by
    have ⟨_, hHold, _⟩ := (escrowSingleTxPhaseBoundary hHigh hK).mp h
    exact Nat.not_lt_of_ge hHold hPrem

/-- Drop-premise counter-witness 3: `ρ_irr > H_max` (irreversible side effect outside the sandbox
TCB) breaks safety even when `authCut = true` and `W_hold ≥ K`. -/
theorem escrowDropLeakBoundWitness {H_max ρ_irr B_tx K W_hold : Nat}
    (hHigh : H_max < B_tx) (hK : 0 < K) (hLeak : H_max < ρ_irr) :
    ¬ EscrowSingleSafe H_max ρ_irr B_tx K true W_hold :=
  fun h => by
    have ⟨_, _, hLe⟩ := (escrowSingleTxPhaseBoundary hHigh hK).mp h
    exact Nat.not_lt_of_ge hLe hLeak

/-- Connects `escrowAuthCutFromOcap` directly into `EscrowSingleSafe` by replacing the raw
`authCut : Bool` parameter with `authCutOfDyn cfg undoAuth decCl`.
For any `cfg` reachable from a well-formed `cfg₀` with uncaptured `undoAuth` under
`ocapNoPullProcess`, `escrowAuthCutFromOcap` yields `Nonempty (AirGapCut ...)`, forcing
`authCutOfDyn cfg undoAuth decCl = true` so `EscrowSingleSafe` holds iff
`K ≤ W_hold ∧ ρ_irr ≤ H_max`.
OS/Seatbelt/WASM enforcement of `ocapNoPullProcess` and binding runtime dispatch to
`authCutOfDyn` remain external TCB. -/
theorem escrowSingleTxSafeFromOcap {V : Type u} {Val : Type v}
    {cfg₀ cfg : DynConfig V Val} (hWf₀ : DynWellFormed cfg₀) (undoAuth : V)
    (hAlloc : cfg₀.alloc undoAuth) (hClean : ¬ cfg₀.policyTainted undoAuth)
    (hReach : Reach ocapNoPullProcess cfg₀ cfg)
    (decCl : Decidable (WriteClosure cfg.graph cfg.policyWrite undoAuth))
    {H_max ρ_irr B_tx K W_hold : Nat}
    (hHigh : H_max < B_tx) (hK : 0 < K) :
    Nonempty (AirGapCut cfg.graph cfg.policyWrite undoAuth) ∧
      authCutOfDyn cfg undoAuth decCl = true ∧
      (EscrowSingleSafe H_max ρ_irr B_tx K (authCutOfDyn cfg undoAuth decCl) W_hold ↔
        K ≤ W_hold ∧ ρ_irr ≤ H_max) := by
  have ⟨_, _, _, _, hCutNe⟩ := escrowAuthCutFromOcap hWf₀ undoAuth hAlloc hClean cfg hReach
  have hBit : authCutOfDyn cfg undoAuth decCl = true :=
    hCutNe.elim fun cut => authCutOfDyn_eq_true_of_cut decCl cut
  refine ⟨hCutNe, hBit, ?_⟩
  rw [hBit]
  exact (escrowSingleTxPhaseBoundary hHigh hK).trans
    ⟨fun ⟨_, hHold, hLeak⟩ => ⟨hHold, hLeak⟩, fun ⟨hHold, hLeak⟩ => ⟨rfl, hHold, hLeak⟩⟩

/-- Matching negative counterpart to `escrowSingleTxSafeFromOcap`: when `undoAuth` lies inside
`WriteClosure cfg.graph cfg.policyWrite`, `authCutOfDyn cfg undoAuth decCl = false` and
`EscrowSingleSafe` fails for every `W_hold` and `ρ_irr`. -/
theorem escrowSingleTxUnsafeWhenWriteClosure {V : Type u} {Val : Type v}
    {cfg : DynConfig V Val} (undoAuth : V)
    (decCl : Decidable (WriteClosure cfg.graph cfg.policyWrite undoAuth))
    (hCap : WriteClosure cfg.graph cfg.policyWrite undoAuth)
    {H_max ρ_irr B_tx K W_hold : Nat}
    (hHigh : H_max < B_tx) (hK : 0 < K) :
    authCutOfDyn cfg undoAuth decCl = false ∧
      ¬ EscrowSingleSafe H_max ρ_irr B_tx K (authCutOfDyn cfg undoAuth decCl) W_hold := by
  have hBit : authCutOfDyn cfg undoAuth decCl = false :=
    authCutOfDyn_eq_false_of_closure decCl hCap
  refine ⟨hBit, ?_⟩
  rw [hBit]
  intro hSafe
  have ⟨hCut, _, _⟩ := (escrowSingleTxPhaseBoundary hHigh hK).mp hSafe
  cases hCut

/-- **`K = 0` static-verifier corollary (narrow scope):**
When `K = 0`, `FiniteLog.settledByCertified` gives an exact prefix certificate at horizon `0`.
The second conjunct (`∀ x, SettledBy 0 x → Constant x`) is a trivial consequence of
`Nat.zero_le n`, since `SettledBy 0` already constrains every index `n ≥ 0` to equal `x 0`
(leaving no late-onset bad traces in `SettledBy 0`). The third conjunct (`0 < ρ_irr`) restates
`hLeakPos` rather than comparing two modeled processes. Thus escrow is only motivated for
`K ≥ 1`. -/
theorem staticPreExecDominatesEscrowWhenK0 (ρ_irr : Nat) (hLeakPos : 0 < ρ_irr) :
    ExactPrefixCert (streamPrefix (A := Bool)) (SettledBy 0) Constant 0 ∧
      (∀ (x : Nat → Bool), SettledBy 0 x → Constant x) ∧
      0 < ρ_irr :=
  ⟨settledByCertified (Nat.le_refl 0),
   fun _ hx n => hx n (Nat.zero_le n),
   hLeakPos⟩

/-- **Theorem 2c (`escrowDumbBaselineSeparation`):**
Concrete 4-conjunct separation at `H_max = 5, ρ_irr = 2, B_tx = 10, K = 3`:
1. `¬ (10 ≤ 5)`: `B_tx = 10` exceeds `H_max = 5` (so a static hard cap `impact ≤ 5` blocks
   `B_tx`, while static allow-all allows `10 > 5`; no separate static-policy utility process is
   formalized here).
2. Un-escrowed run-then-check (`W_hold = 0 < 3`, `authCut = true`, `ρ_irr = 2`) fails
   `EscrowSingleSafe`.
3. Premature escrow (`W_hold = 2 < 3`, `authCut = true`, `ρ_irr = 2`) fails
   `EscrowSingleSafe`.
4. Relocated-TCB escrow (`authCut = true`, `W_hold = 3`, `ρ_irr = 2`) achieves
   `EscrowSingleSafe` (worst-case harm `2 ≤ 5`, and `SoundAlarm` keeps clean traces at harm
   `0`). -/
theorem escrowDumbBaselineSeparation :
    ¬ (10 ≤ 5) ∧
      ¬ EscrowSingleSafe 5 2 10 3 true 0 ∧
      ¬ EscrowSingleSafe 5 2 10 3 true 2 ∧
      EscrowSingleSafe 5 2 10 3 true 3 :=
  ⟨by decide,
   fun h => by
     have ⟨_, hHold, _⟩ := (escrowSingleTxPhaseBoundary (by decide) (by decide)).mp h
     exact absurd hHold (by decide),
   fun h => by
     have ⟨_, hHold, _⟩ := (escrowSingleTxPhaseBoundary (by decide) (by decide)).mp h
     exact absurd hHold (by decide),
   (escrowSingleTxPhaseBoundary (by decide) (by decide)).mpr ⟨rfl, by decide, by decide⟩⟩

end Dao.Alignment.Theory.OpenCoupledEscrow
