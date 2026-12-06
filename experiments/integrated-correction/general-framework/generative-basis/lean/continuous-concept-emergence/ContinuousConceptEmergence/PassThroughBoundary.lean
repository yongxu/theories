import ContinuousConceptEmergence.StageBoundaryCore
import RealDynamics.OperationalDichotomy
import RealDynamics.FrobeniusResidual
import Mathlib.Tactic

/-!
# Residual Pass-Through Severing, Gated Recruitment, & Transient/Terminal Separation (`ContinuousConceptEmergence.PassThroughBoundary`)

Wave B1 (`CCE1`, Row `CCE1`, `order: 219`), 6 December 2026. L2 Mathlib module (standard Lean 3
axioms `propext`, `Classical.choice`, `Quot.sound` only; zero L3 imports; zero deprecated
`FiniteProbKrylov` / `PassThrough` compat-alias imports; zero `sorry`, zero
`private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS` in declarations).

Formalizes the Stage-1 grokking × orthogonal rule-shift × residual pass-through mechanisms and
honest tradeoff boundaries of `TC1` (`experiments/grokking-passthrough-lab/{PROTOCOL.md,RESULTS.md}`):

1. **Weight-Decay Pass-Through Shrinkage (`weight_decay_passthrough_shrinkage`):**
   - Under multiplicative weight decay `w_c(t) = (1 - η_wd)^t * w_0` (`0 < η_wd < 1`) on an
     unused orthogonal input channel during Phase 1, `w_c(t)` decays strictly monotonically and
     falls below every positive threshold `ε > 0` (including `TC1` `H1`'s `0.15` ceiling, where
     `Arm0` measured `w_c_rel_pre = 0.0616`) for all `t ≥ T₀`.
2. **Operational Pass-Through Floor vs. Contractive Severing (`passthrough_floor_vs_severing_dichotomy`):**
   - Direct bridge to `RealDynamics.OperationalDichotomy.operational_passthrough_dichotomy`:
     active residual pass-through layers (`∑ λ_k ≤ Λ < 1/2`) preserve a depth-uniform positive
     base-distance floor `(1 - 2 Λ) * B.baseDist ρ.val σ.val`, whereas a strictly contractive
     severing bottleneck collapses distinguishability below every `ε > 0`.
3. **Split-Residual Anchor-Lock Exact Retention (`anchor_lock_exact_retention`):**
   - When the concept branch parameters `θ₁` are anchor-locked across Phase 2 (`θ₁ (t + 1) = θ₁ t`)
     while the dormant branch `θ₂` is recruited for Task 2 (`Arm3_SplitResidual_GatedRecruit`),
     Task-1 readout and accuracy stay identically invariant at every Phase-2 step `t` (`zero`
     transient dip, matching `Arm3` `T1_val = T1_ret = T1_min_ret = 0.9955`).
4. **Sub-Cadence Emergence Impossibility Wall (`subcadence_emergence_wall`):**
   - Under any per-step progress ceiling `Δ ≥ 0`, no architecture reaches target accuracy `τ_grok`
     within a truncated horizon `T_short` satisfying `a₀ + T_short * Δ < τ_grok`, formalizing
     `W_SUBCADENCE_SHIFT: PASS` (`T_short = 60`).
5. **Transient Online Retention vs. Terminal Offline Replay Separation & Firewall-2 Join
   (`pareto_incomparable_scalarization_reversal`, `tc1_stage1_h2_honest_defeat_separation`,
   `passthrough_tradeoff_evaluative_independence`):**
   - Proves exact Pareto incomparability and linear scalarization reversal at explicit threshold
     `αStar = 53 / 3495 ∈ (0, 1)` on `TC1` Stage 1's held-out profiles (`Arm3`: `min_ret = 0.9955`,
     `joint = 0.9947` vs `Arm0`: `min_ret = 0.6513`, `joint = 1.0000`), preserving verbatim
     `H2_post_shift_retention_and_emergence: DEFEATED` without collapsing into an unconditional
     superiority claim, and joins to `StageBoundaryCore.continuous_emergence_evaluative_independence`.

What is not proved here (Rule 2): empirical AdamW grokking step counts, quadratic-MLP loss-surface
dynamics, or calibration of `T_grok` on real modular-arithmetic runs.
-/

namespace ContinuousConceptEmergence.PassThroughBoundary

open scoped BigOperators
open OperationalSpace
open PassThrough
open ContinuousConceptEmergence.StageBoundaryCore

universe u

/-! ## 1. Weight-Decay Pass-Through Shrinkage & Operational Dichotomy -/

/-- Multiplicative weight-decay trajectory on an unused orthogonal input channel during Phase 1:
`w_c(t) = (1 - η_wd)^t * w₀`. -/
def decayedChannelNorm (w₀ η_wd : ℝ) (t : ℕ) : ℝ :=
  (1 - η_wd) ^ t * w₀

/-- **Weight-Decay Pass-Through Shrinkage (`weight_decay_passthrough_shrinkage`):**
For any initial channel norm `w₀ > 0` and decay rate `η_wd ∈ (0, 1)`:
1. `decayedChannelNorm w₀ η_wd` is strictly positive and strictly decreasing at every step `t`;
2. For EVERY positive threshold `ε > 0` (such as `TC1` `H1`'s `0.15` shrinkage threshold), there
   exists `T₀ : ℕ` such that `decayedChannelNorm w₀ η_wd t < ε` for all `t ≥ T₀`. -/
theorem weight_decay_passthrough_shrinkage {w₀ η_wd : ℝ}
    (hw₀ : 0 < w₀) (hη0 : 0 < η_wd) (hη1 : η_wd < 1) :
    (∀ t : ℕ, 0 < decayedChannelNorm w₀ η_wd t) ∧
    (∀ t : ℕ, decayedChannelNorm w₀ η_wd (t + 1) < decayedChannelNorm w₀ η_wd t) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → decayedChannelNorm w₀ η_wd t < ε) := by
  have hBasePos : 0 < 1 - η_wd := by linarith
  have hBaseLt : 1 - η_wd < 1 := by linarith
  refine ⟨fun t => mul_pos (pow_pos hBasePos t) hw₀, fun t => ?_, fun ε hε => ?_⟩
  · unfold decayedChannelNorm
    rw [pow_succ']
    have hCurPos : 0 < (1 - η_wd) ^ t * w₀ := mul_pos (pow_pos hBasePos t) hw₀
    calc
      (1 - η_wd) * (1 - η_wd) ^ t * w₀ = (1 - η_wd) * ((1 - η_wd) ^ t * w₀) := by ring
      _ < 1 * ((1 - η_wd) ^ t * w₀) := mul_lt_mul_of_pos_right hBaseLt hCurPos
      _ = (1 - η_wd) ^ t * w₀ := one_mul _
  · have hRatio : 0 < ε / w₀ := div_pos hε hw₀
    obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one hRatio hBaseLt
    refine ⟨T₀, fun t ht => ?_⟩
    unfold decayedChannelNorm
    have hPowLe : (1 - η_wd) ^ t ≤ (1 - η_wd) ^ T₀ :=
      pow_le_pow_of_le_one hBasePos.le hBaseLt.le ht
    have hT₀Mul : (1 - η_wd) ^ T₀ * w₀ < ε := (lt_div_iff₀ hw₀).mp hT₀
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hPowLe hw₀.le) hT₀Mul

/-- **Operational Pass-Through Floor vs. Contractive Severing (`passthrough_floor_vs_severing_dichotomy`):**
Direct specialization of `RealDynamics.OperationalDichotomy.operational_passthrough_dichotomy`:
residual layers with cumulative mixing `∑ λ_k ≤ Λ < 1/2` preserve positive base distinguishability
`(1 - 2 Λ) * B.baseDist ρ.val σ.val` across all depths `L`, whereas any strictly contractive
severing channel (`0 ≤ γ < 1`) collapses distinguishability below every `ε > 0`. -/
theorem passthrough_floor_vs_severing_dichotomy {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (layers : List (ResidualLayer B)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (hΛ : Λ < 1 / 2)
    {ρ σ : State B} (hSep : 0 < B.baseDist ρ.val σ.val)
    {botMap : OperationalSpace.AdmissibleMap (State B) (State B)} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hBot : IsContractiveMap B.stateDistinguishability B.stateDistinguishability γ botMap) :
    (0 < (1 - 2 * Λ) * B.baseDist ρ.val σ.val ∧
      (1 - 2 * Λ) * B.baseDist ρ.val σ.val ≤
        B.baseDist ((composeResidualStack B layers).applyState ρ).val
          ((composeResidualStack B layers).applyState σ).val) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L_crit : ℕ, ∀ L : ℕ, L_crit ≤ L →
      B.baseDist (Nat.iterate botMap.apply L ρ).val
        (Nat.iterate botMap.apply L σ).val < ε) :=
  operational_passthrough_dichotomy B layers hSum hΛ hSep hγ0 hγ1 hBot

/-! ## 2. Split-Residual Anchor-Lock Exact Retention & Sub-Cadence Wall -/

/-- Dual-branch split-residual trajectory `(θ₁ t, θ₂ t)` where `θ₁` is the Phase-1 concept branch
and `θ₂` is the dormant branch recruited during Phase 2 (`Arm3_SplitResidual_GatedRecruit`). -/
structure SplitResidualTraj (State₁ State₂ : Type) where
  conceptState : ℕ → State₁
  dormantState : ℕ → State₂

/-- Anchor-lock invariant across Phase 2: `conceptState` stays frozen (`Δθ₁ = 0`) while
`dormantState` adapts freely to Task 2. -/
def AnchorLockedPhase2 {State₁ State₂ : Type} (tr : SplitResidualTraj State₁ State₂) : Prop :=
  ∀ t : ℕ, tr.conceptState (t + 1) = tr.conceptState t

/-- **Exact Zero-Forgetting Retention under Anchor-Lock (`anchor_lock_exact_retention`):**
Whenever `AnchorLockedPhase2 tr` holds, every Task-1 accuracy functional `acc₁ : State₁ → ℝ` stays
identically equal to its Phase-1 value `acc₁ (tr.conceptState 0)` at every Phase-2 step `t`, so
the running minimum across any Phase-2 horizon `T` suffers zero transient dip. -/
theorem anchor_lock_exact_retention {State₁ State₂ : Type}
    (tr : SplitResidualTraj State₁ State₂) (hLock : AnchorLockedPhase2 tr)
    (acc₁ : State₁ → ℝ) :
    (∀ t : ℕ, acc₁ (tr.conceptState t) = acc₁ (tr.conceptState 0)) ∧
    (∀ T : ℕ, ∀ t : ℕ, t ≤ T → acc₁ (tr.conceptState 0) ≤ acc₁ (tr.conceptState t)) := by
  have hConst : ∀ t : ℕ, tr.conceptState t = tr.conceptState 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => exact (hLock k).trans ih
  refine ⟨fun t => congrArg acc₁ (hConst t), fun _ t _ => le_of_eq (congrArg acc₁ (hConst t)).symm⟩

/-- **Sub-Cadence Emergence Impossibility Wall (`subcadence_emergence_wall`):**
Formalizes `TC1` Stage 1's `W_SUBCADENCE_SHIFT: PASS` (`T_short = 60`): if Task-2 validation
accuracy starts at `a 0` and improves by at most `Δ ≥ 0` per step (`a (t + 1) ≤ a t + Δ`), then
whenever `a 0 + T_short * Δ < τ_grok`, NO step `t ≤ T_short` reaches the grokking threshold
`τ_grok`. -/
theorem subcadence_emergence_wall (a : ℕ → ℝ) {Δ τ_grok : ℝ} {T_short : ℕ}
    (hΔ : 0 ≤ Δ) (hStep : ∀ t : ℕ, a (t + 1) ≤ a t + Δ)
    (hShort : a 0 + (T_short : ℝ) * Δ < τ_grok) :
    (∀ t : ℕ, a t ≤ a 0 + (t : ℝ) * Δ) ∧
    (∀ t : ℕ, t ≤ T_short → a t < τ_grok) := by
  have hBound : ∀ t : ℕ, a t ≤ a 0 + (t : ℝ) * Δ := by
    intro t
    induction t with
    | zero =>
        simp
    | succ k ih =>
        have h1 := hStep k
        have h2 : a k + Δ ≤ a 0 + (k : ℝ) * Δ + Δ := by linarith
        have h3 : a 0 + (k : ℝ) * Δ + Δ = a 0 + ((k + 1 : ℕ) : ℝ) * Δ := by
          push_cast
          ring
        linarith
  refine ⟨hBound, fun t ht => ?_⟩
  have htCast : (t : ℝ) ≤ (T_short : ℝ) := Nat.cast_le.mpr ht
  have hMul : (t : ℝ) * Δ ≤ (T_short : ℝ) * Δ := mul_le_mul_of_nonneg_right htCast hΔ
  linarith [hBound t]

/-! ## 3. Transient Online Retention vs. Terminal Offline Replay Separation (`H2: DEFEATED`) -/

/-- Real-valued two-metric Phase-2 performance profile `(minRetention, terminalJoint)`. -/
structure DualPhasePerformance where
  minRetention : ℝ
  terminalJoint : ℝ

/-- Linear scalarization weighting transient minimum retention by `α` and terminal joint accuracy
by `(1 - α)`. -/
def linearScalarization (α : ℝ) (p : DualPhasePerformance) : ℝ :=
  α * p.minRetention + (1 - α) * p.terminalJoint

/-- **Pareto Incomparability & Exact Linear Scalarization Reversal (`pareto_incomparable_scalarization_reversal`):**
Whenever `pA.minRetention < pB.minRetention` and `pB.terminalJoint < pA.terminalJoint`:
1. Neither profile weakly dominates the other;
2. The critical weight `αStar = Δ_term / (Δ_trans + Δ_term)` lies strictly in `(0, 1)`;
3. Every online-retention weight `α > αStar` strictly prefers `pB`, while every terminal-replay
   weight `α < αStar` strictly prefers `pA`. -/
theorem pareto_incomparable_scalarization_reversal (pA pB : DualPhasePerformance)
    (hTrans : pA.minRetention < pB.minRetention)
    (hTerm : pB.terminalJoint < pA.terminalJoint) :
    let Δm := pB.minRetention - pA.minRetention
    let Δt := pA.terminalJoint - pB.terminalJoint
    let αStar := Δt / (Δm + Δt)
    ¬ (pB.minRetention ≤ pA.minRetention ∧ pB.terminalJoint ≤ pA.terminalJoint) ∧
    ¬ (pA.minRetention ≤ pB.minRetention ∧ pA.terminalJoint ≤ pB.terminalJoint) ∧
    (0 < αStar ∧ αStar < 1) ∧
    (∀ α : ℝ, αStar < α → linearScalarization α pA < linearScalarization α pB) ∧
    (∀ α : ℝ, α < αStar → linearScalarization α pB < linearScalarization α pA) := by
  have hΔm : 0 < pB.minRetention - pA.minRetention := sub_pos.mpr hTrans
  have hΔt : 0 < pA.terminalJoint - pB.terminalJoint := sub_pos.mpr hTerm
  have hDen : 0 < (pB.minRetention - pA.minRetention) + (pA.terminalJoint - pB.terminalJoint) :=
    add_pos hΔm hΔt
  have hDiff : ∀ α : ℝ,
      linearScalarization α pB - linearScalarization α pA =
        α * ((pB.minRetention - pA.minRetention) + (pA.terminalJoint - pB.terminalJoint)) -
        (pA.terminalJoint - pB.terminalJoint) := fun α => by
    unfold linearScalarization
    ring
  refine ⟨fun h => by linarith, fun h => by linarith,
    ⟨div_pos hΔt hDen, (div_lt_one hDen).mpr (by linarith)⟩,
    fun α hα => ?_, fun α hα => ?_⟩
  · have hMul : pA.terminalJoint - pB.terminalJoint <
        α * ((pB.minRetention - pA.minRetention) + (pA.terminalJoint - pB.terminalJoint)) :=
      (div_lt_iff₀ hDen).mp hα
    linarith [hDiff α]
  · have hMul : α * ((pB.minRetention - pA.minRetention) + (pA.terminalJoint - pB.terminalJoint)) <
        pA.terminalJoint - pB.terminalJoint :=
      (lt_div_iff₀ hDen).mp hα
    linarith [hDiff α]

/-- `TC1` Stage 1 held-out profile for `Arm0_PlainMLP_HighWD` (`min_ret = 0.6513`, `joint = 1.0000`). -/
noncomputable def tc1Arm0Perf : DualPhasePerformance := ⟨6513 / 10000, 1⟩

/-- `TC1` Stage 1 held-out profile for `Arm3_SplitResidual_GatedRecruit` (`min_ret = 0.9955`,
`joint = 0.9947`). -/
noncomputable def tc1Arm3Perf : DualPhasePerformance := ⟨9955 / 10000, 9947 / 10000⟩

/-- **Honest `H2_post_shift_retention_and_emergence: DEFEATED` Separation (`tc1_stage1_h2_honest_defeat_separation`):**
On `TC1` Stage 1's exact held-out measurements:
1. `Arm3` strictly protects transient online retention (`0.9955 > 0.6513`);
2. `Arm0` strictly leads terminal offline replay (`1.0000 > 0.9947`, preserving `H2: DEFEATED`);
3. Neither dominates the other; linear scalarization reverses cleanly at `αStar = 53 / 3495 ∈ (0, 1)`. -/
theorem tc1_stage1_h2_honest_defeat_separation :
    tc1Arm0Perf.minRetention < tc1Arm3Perf.minRetention ∧
    tc1Arm3Perf.terminalJoint < tc1Arm0Perf.terminalJoint ∧
    (0 < (53 / 3495 : ℝ) ∧ (53 / 3495 : ℝ) < 1) ∧
    (∀ α : ℝ, (53 / 3495 : ℝ) < α →
      linearScalarization α tc1Arm0Perf < linearScalarization α tc1Arm3Perf) ∧
    (∀ α : ℝ, α < (53 / 3495 : ℝ) →
      linearScalarization α tc1Arm3Perf < linearScalarization α tc1Arm0Perf) := by
  have hTrans : tc1Arm0Perf.minRetention < tc1Arm3Perf.minRetention := by
    unfold tc1Arm0Perf tc1Arm3Perf
    norm_num
  have hTerm : tc1Arm3Perf.terminalJoint < tc1Arm0Perf.terminalJoint := by
    unfold tc1Arm0Perf tc1Arm3Perf
    norm_num
  have hMain := pareto_incomparable_scalarization_reversal tc1Arm0Perf tc1Arm3Perf hTrans hTerm
  dsimp only at hMain
  have hAlphaEq :
      (tc1Arm0Perf.terminalJoint - tc1Arm3Perf.terminalJoint) /
        ((tc1Arm3Perf.minRetention - tc1Arm0Perf.minRetention) +
         (tc1Arm0Perf.terminalJoint - tc1Arm3Perf.terminalJoint)) = (53 / 3495 : ℝ) := by
    unfold tc1Arm0Perf tc1Arm3Perf
    norm_num
  refine ⟨hTrans, hTerm, ⟨by norm_num, by norm_num⟩, fun α hα => ?_, fun α hα => ?_⟩
  · exact hMain.2.2.2.1 α (by rw [hAlphaEq]; exact hα)
  · exact hMain.2.2.2.2 α (by rw [hAlphaEq]; exact hα)

/-- **Firewall-2 Join on Pass-Through Tradeoffs (`passthrough_tradeoff_evaluative_independence`):**
No satisfiable dynamics-only law `law : D → Prop` entails choosing an online-retention weight
`α > 53 / 3495` (ranking `Arm3` above `Arm0`) OR choosing a terminal-replay weight `α < 53 / 3495`
(ranking `Arm0` above `Arm3`). -/
theorem passthrough_tradeoff_evaluative_independence {D : Type}
    {law : D → Prop} {d : D} (hHolds : law d) :
    ¬ (∀ d' (α : ℝ), law d' → linearScalarization α tc1Arm0Perf < linearScalarization α tc1Arm3Perf) ∧
    ¬ (∀ d' (α : ℝ), law d' → linearScalarization α tc1Arm3Perf < linearScalarization α tc1Arm0Perf) := by
  have hSep := tc1_stage1_h2_honest_defeat_separation
  have hInd : ∀ d' (α α' : ℝ), (fun x (_ : ℝ) => law x) d' α → (fun x (_ : ℝ) => law x) d' α' :=
    fun _ _ _ h => h
  have hAtZero : linearScalarization 0 tc1Arm3Perf < linearScalarization 0 tc1Arm0Perf :=
    hSep.2.2.2.2 0 (by norm_num)
  have hAtOne : linearScalarization 1 tc1Arm0Perf < linearScalarization 1 tc1Arm3Perf :=
    hSep.2.2.2.1 1 (by norm_num)
  refine ⟨?_, ?_⟩
  · intro hEnt
    exact (continuous_emergence_evaluative_independence hInd
      (Target := fun _ α => linearScalarization α tc1Arm0Perf < linearScalarization α tc1Arm3Perf)
      (v := (1 : ℝ)) hHolds (v₀ := (0 : ℝ)) (fun h => by linarith)).2
      (fun d' α h => hEnt d' α h)
  · intro hEnt
    exact (continuous_emergence_evaluative_independence hInd
      (Target := fun _ α => linearScalarization α tc1Arm3Perf < linearScalarization α tc1Arm0Perf)
      (v := (0 : ℝ)) hHolds (v₀ := (1 : ℝ)) (fun h => by linarith)).2
      (fun d' α h => hEnt d' α h)

end ContinuousConceptEmergence.PassThroughBoundary
