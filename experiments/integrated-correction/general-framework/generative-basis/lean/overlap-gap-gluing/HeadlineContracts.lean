import OverlapGapGluing

/-! Standalone statement contracts pinning the flagship theorems of `OverlapGapGluing` (`OGP1`).
`OverlapGapGluing.hammingDist` is written in full: a root `hammingDist` exists in Mathlib and
would make the bare name ambiguous under `open OverlapGapGluing`. -/

open OverlapGapGluing
open scoped BigOperators

/-! ## Module 1: LocalGlobalGluing (0 axioms, Init-only) -/

example : ∀ {K C : Type} (S : Becoming.ParitySystem K C) (all : List K) {ks : List K},
    (∀ k, k ∈ ks → k ∈ all) → S.Contradicts ks →
      ¬ (parityContextNet S all).HasGlobalSection :=
  @OverlapGapGluing.parity_contradiction_forbids_global_section

example : ∀ {K C : Type} [DecidableEq C] (S : Becoming.ParitySystem K C),
    Becoming.Distinct S.claims → ∀ all : List K,
      (parityContextNet S all).HasGlobalSection ∨
        ∃ ks, (∀ k, k ∈ ks → k ∈ all) ∧ S.Contradicts ks :=
  @OverlapGapGluing.parity_glues_or_contradicts

example : ∀ {K C : Type} (S : Becoming.ParitySystem K C) {ks : List K}, S.Contradicts ks →
    ∀ (mix : List (C → Bool)) (choose : K → C → Bool),
      (∀ k, k ∈ ks → S.support k (choose k)) →
      Becoming.total mix (fun v => Becoming.total ks (fun k => cond (S.met k v) 1 0)) +
            mix.length ≤
          Becoming.total mix (fun _ => ks.length) ∧
        Becoming.total ks (fun k => cond (S.met k (choose k)) 1 0) = ks.length :=
  @OverlapGapGluing.parity_met_ceiling_and_indexed_gap

example : ∀ {L : Nat} (T : Nat) (u v : GridSite L), 2 * T < manhattanDist u v →
    ∀ w : GridSite L, ¬ (InBall T u w ∧ InBall T v w) :=
  @OverlapGapGluing.disjoint_balls_of_far

example : ∀ {L : Nat} (T : Nat) (u : GridSite L) {xs : List (GridSite L)},
    Becoming.Distinct xs → (∀ w, w ∈ xs → InBall T u w) → xs.length ≤ (2 * T + 1) ^ 2 :=
  @OverlapGapGluing.ball_subset_length_le_box

example : ∀ {L : Nat} (T minSep : Nat) (u v : GridSite L), minSep ≤ manhattanDist u v →
    (∃ h : GridSite L, InBall T u h ∧ InBall T v h) → minSep ≤ 2 * T :=
  @OverlapGapGluing.physical_2d_lightcone_linear_time_lower_bound

example : ∀ {L : Nat} (T : Nat) (u v : GridSite L), L ≤ 2 * manhattanDist u v →
    (∃ h : GridSite L, InBall T u h ∧ InBall T v h) → L ≤ 4 * T :=
  @OverlapGapGluing.manhattanDist_merge_requires_linear_time

/-! ## Module 2: OverlapGapCore (0 axioms, Init-only) -/

example : ∀ {n : Nat} (x y : Word n),
    OverlapGapGluing.hammingDist x y + overlapCount x y = n :=
  @OverlapGapGluing.hammingDist_add_overlapCount

example : ∀ {n : Nat} (x y z : Word n),
    OverlapGapGluing.hammingDist x z ≤
      OverlapGapGluing.hammingDist x y + OverlapGapGluing.hammingDist y z :=
  @OverlapGapGluing.hammingDist_triangle

example : ∀ {n : Nat} (ref x x' : Word n),
    overlapCount ref x' ≤ overlapCount ref x + OverlapGapGluing.hammingDist x x' :=
  @OverlapGapGluing.overlapCount_step_upper

example : ∀ (f : Nat → Nat) (T δ lo hi : Nat), lo + δ < hi → hi ≤ f 0 → f T ≤ lo →
    (∀ t, t < T → f t ≤ f (t + 1) + δ) → ∃ s, s ≤ T ∧ lo < f s ∧ f s < hi :=
  @OverlapGapGluing.discrete_iv_hits_band

example : ∀ {Inst : Type} {n T : Nat} (sys : OGPSystem Inst n) (I : InterpolationPath Inst T)
    (ref : Word n) (A : Inst → Word n) {δ lo hi : Nat},
    HasOverlapGap sys I ref lo hi → IsStepStable I A δ → lo + δ < hi →
    hi ≤ overlapCount ref (A (I.step ⟨0, Nat.zero_lt_succ T⟩)) →
    overlapCount ref (A (I.step ⟨T, Nat.lt_succ_self T⟩)) ≤ lo →
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (A (I.step t)) :=
  @OverlapGapGluing.stable_evolution_hits_overlap_gap

example : ∀ {Inst : Type} {n T δ : Nat} {I : InterpolationPath Inst T} {A : Inst → Word n},
    BoundedLightConeAlg I A δ → IsStepStable I A δ :=
  @OverlapGapGluing.bounded_lightcone_implies_step_stable

example : ∀ {Inst : Type} {n T δ lo hi : Nat} (sys : OGPSystem Inst n)
    (I : InterpolationPath Inst T) (ref : Word n) (A : Inst → Word n),
    BoundedLightConeAlg I A δ → HasOverlapGap sys I ref lo hi → lo + δ < hi →
    hi ≤ overlapCount ref (A (I.step ⟨0, Nat.zero_lt_succ T⟩)) →
    overlapCount ref (A (I.step ⟨T, Nat.lt_succ_self T⟩)) ≤ lo →
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (A (I.step t)) :=
  @OverlapGapGluing.bounded_lightcone_fails_ogp

example : ∀ {Inst : Type} {n T : Nat} (I : InterpolationPath Inst T),
    HasOverlapGap (dualIslandValid Inst n) I (allTrueWord n) 0 n :=
  @OverlapGapGluing.dualIsland_has_overlap_gap

example : ∀ {Inst : Type} {n T δ : Nat} (I : InterpolationPath Inst T) (A : Inst → Word n),
    δ < n → IsStepStable I A δ →
    A (I.step ⟨0, Nat.zero_lt_succ T⟩) = allTrueWord n →
    A (I.step ⟨T, Nat.lt_succ_self T⟩) = allFalseWord n →
    ∃ t : Fin (T + 1), ¬ (dualIslandValid Inst n).valid (I.step t) (A (I.step t)) :=
  @OverlapGapGluing.dualIsland_traps_stable_solver

/-! ## Module 3: XorSatJumpWall -/

example : ComplexityBarriers.IsMaltsev ComplexityBarriers.boolXor3 :=
  @OverlapGapGluing.boolXor3_is_maltsev

example : ∀ {n : Nat} {sys : XorSatSystem n} {x y z : Word n},
    XorSatSystem.Sat sys x → XorSatSystem.Sat sys y → XorSatSystem.Sat sys z →
    XorSatSystem.Sat sys
      (fun i => ComplexityBarriers.boolXor3 (ComplexityBarriers.tri (x i) (y i) (z i))) :=
  @OverlapGapGluing.xorSat_maltsev_closed

example : ∀ (n : Nat), HasOverlapGap (xorSatOGP n) (twoIslandPath n) (allFalseWord n) 0 n :=
  @OverlapGapGluing.twoIslandXorSat_has_overlap_gap

example : ∀ {n δ : Nat} (A : XorSatSystem n → Word n), δ < n →
    IsStepStable (twoIslandPath n) A δ →
    XorSatSystem.Sat (twoIslandSystem n 0) (A (twoIslandSystem n 0)) →
    XorSatSystem.Sat (twoIslandSystem n (2 * n)) (A (twoIslandSystem n (2 * n))) →
    ∃ t : Fin (2 * n + 1),
      ¬ XorSatSystem.Sat (twoIslandSystem n t.val) (A (twoIslandSystem n t.val)) :=
  @OverlapGapGluing.twoIslandXorSat_traps_every_stable_algorithm

example : ∀ (n t : Nat), XorSatSystem.Sat (twoIslandSystem n t) (gaussianJumpSolver n t) :=
  @OverlapGapGluing.gaussianJumpSolver_valid_everywhere

example : ∀ (n : Nat),
    OverlapGapGluing.hammingDist (gaussianJumpSolver n n) (gaussianJumpSolver n (n + 1)) = n :=
  @OverlapGapGluing.gaussianJumpSolver_jumps_n

example : ∀ {n δ : Nat}, δ < n →
    (∀ A : XorSatSystem n → Word n, IsStepStable (twoIslandPath n) A δ →
        XorSatSystem.Sat (twoIslandSystem n 0) (A (twoIslandSystem n 0)) →
        XorSatSystem.Sat (twoIslandSystem n (2 * n)) (A (twoIslandSystem n (2 * n))) →
        ∃ t : Fin (2 * n + 1),
          ¬ XorSatSystem.Sat (twoIslandSystem n t.val) (A (twoIslandSystem n t.val))) ∧
      (∀ t : Nat, XorSatSystem.Sat (twoIslandSystem n t) (gaussianJumpSolver n t)) ∧
      OverlapGapGluing.hammingDist (gaussianJumpSolver n n) (gaussianJumpSolver n (n + 1)) = n :=
  @OverlapGapGluing.ogp_and_poly_solver_coexist

/-! ## Module 4: QuantumLocalStabilityAndDepth -/

example : ∀ {Inst : Type} {n B T : Nat} {I : InterpolationPath Inst T}
    (R : LocalQuantumReadout Inst n B T I) (t : Nat), t < T →
    l1Diff (R.expVal (I.step (clampFin T t))) (R.expVal (I.step (clampFin T (t + 1)))) ≤
      2 * (B : ℝ) :=
  @OverlapGapGluing.local_quantum_readout_l1_stable

example : ∀ {Inst : Type} {n B T : Nat} {I : InterpolationPath Inst T}
    (R : LocalQuantumReadout Inst n B T I),
    IsStepStable I (fun s => roundWord (R.expVal s)) B :=
  @OverlapGapGluing.local_quantum_rounded_step_stable

example : ∀ {Inst : Type} {n B T : Nat} {I : InterpolationPath Inst T}
    (sys : OGPSystem Inst n) (ref : Word n) (R : LocalQuantumReadout Inst n B T I) {lo hi : Nat},
    HasOverlapGap sys I ref lo hi → lo + B < hi →
    hi ≤ overlapCount ref (roundWord (R.expVal (I.step ⟨0, Nat.zero_lt_succ T⟩))) →
    overlapCount ref (roundWord (R.expVal (I.step ⟨T, Nat.lt_succ_self T⟩))) ≤ lo →
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (roundWord (R.expVal (I.step t))) :=
  @OverlapGapGluing.local_quantum_rounded_hits_overlap_gap

example :
    QuantumOperatorLayer.partialTraceB QuantumOperatorLayer.bellPhiPlus.mat =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (QuantumOperatorLayer.bellPhiPlus.mat * QuantumOperatorLayer.bellChshOp).trace.re =
        2 * Real.sqrt 2 ∧
      ∀ (Λ : Type) [Fintype Λ] (p : ObservationalFidelity.FinDist Λ) (a₀ a₁ b₀ b₁ : Λ → ℝ),
        (∀ l, |a₀ l| ≤ 1) → (∀ l, |a₁ l| ≤ 1) → (∀ l, |b₀ l| ≤ 1) → (∀ l, |b₁ l| ≤ 1) →
        |∑ l : Λ, p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| <
          (QuantumOperatorLayer.bellPhiPlus.mat * QuantumOperatorLayer.bellChshOp).trace.re :=
  @OverlapGapGluing.quantum_marginal_blindness_and_nonlocality_anchor

example : ∀ {n : Nat}, 1 ≤ n → ∀ (φ : CompositionalDepth.DeMorganFormula n),
    (∀ x, φ.eval x = CompositionalDepth.parity n x) →
    n * n ≤ φ.leaves ∧ φ.leaves ≤ 2 ^ φ.depth ∧ n * n ≤ 2 ^ φ.depth :=
  @OverlapGapGluing.compositional_depth_and_lightcone_regime_summary

example : ∀ {n d : Nat}, 1 ≤ n → ∀ (φ : CompositionalDepth.DeMorganFormula n),
    (∀ x, φ.eval x = CompositionalDepth.parity n x) → φ.depth ≤ d → n * n ≤ 2 ^ d :=
  @OverlapGapGluing.parity_width_capped_by_depth_horizon

/-! ## Module 5: OverlapGapGluing (root) -/

example : ThreeLayerUnification :=
  @OverlapGapGluing.ogp_three_layer_unification

example : ∀ {n B : Nat} (R : LocalQuantumReadout (XorSatSystem n) n B (2 * n) (twoIslandPath n)),
    B < n →
    XorSatSystem.Sat (twoIslandSystem n 0) (roundWord (R.expVal (twoIslandSystem n 0))) →
    XorSatSystem.Sat (twoIslandSystem n (2 * n))
      (roundWord (R.expVal (twoIslandSystem n (2 * n)))) →
    ∃ t : Fin (2 * n + 1),
      ¬ XorSatSystem.Sat (twoIslandSystem n t.val)
        (roundWord (R.expVal (twoIslandSystem n t.val))) :=
  @OverlapGapGluing.local_quantum_readout_trapped_on_xorSat_path

example : ∀ (T : Nat) (cert : (Nat → Bool) → Prop),
    Becoming.Kernel.Modal.Closed (fun a b => prefixTrace T a = prefixTrace T b) cert →
    ((∀ u, cert u → AlwaysUnshattered u) → ¬ cert unshatteredTrace) ∧
      ¬ ((∀ u, AlwaysUnshattered u → cert u) ∧ (∀ u, cert u → AlwaysUnshattered u)) :=
  @OverlapGapGluing.ogp_finite_prefix_wall

example : ∀ (T : Nat) (refutes : (Nat → Bool) → Bool),
    (∀ tr, AlwaysUnshattered tr → refutes (prefixTrace T tr) = false) →
    refutes (prefixTrace T (lateShatterTrace T)) = false ∧
      ¬ AlwaysUnshattered (lateShatterTrace T) :=
  @OverlapGapGluing.ogp_sound_monitor_passes_late_shattering

example :
    ¬ (∀ (s : OGPSystemParam) (sig : Unit → Nat → Unit → Prop),
        OGPLaw s → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted ogpAdverseEval :=
  @OverlapGapGluing.ogp_evaluative_non_entails

example : ∀ {V : Type} {Target : OGPSystemParam → V → Prop} {v₀ : V},
    ¬ Target ogpWitnessParam v₀ → ¬ (∀ (s : OGPSystemParam) (v : V), OGPLaw s → Target s v) :=
  @OverlapGapGluing.ogp_cannot_entail_target

example : ¬ (∀ (s : OGPSystemParam) (pNeNP : Bool), OGPLaw s → pNeNP = true) :=
  @OverlapGapGluing.ogp_obstruction_cannot_entail_p_ne_np
