# Epistemic Concern Unification (`EpistemicConcernUnification`, Row `ECU1`)

Formal Theory (`理 ⊢`) Lean 4 unification package (`leanprover/lean4:v4.30.0-rc2`, `-DwarningAsError=true`)
joining epistemic scope truncation, sub-rank ablation geometry, dormant-fiber / two-sided degree walls,
and cross-package unification (`EndogenousDiscovery`, `ScopeOrderFormation`, `AestheticMirrorHA4`,
`Tier1UnifiedSpine`) under explicit `验 ⊭` and `独 ⊭` boundaries.

## Modules (87 authored theorems across 4 submodules + root barrel)

1. `EpistemicConcernUnification.ObservedScopeTruncation` (`L1`, strictly zero-axiom `[]`, `Init`-only, zero `Mathlib`; `26` theorems):
   - Coarse-observation scope truncation (`ScopeTruncationWitness`), double non-entailment `验 ⊭` vs
     `独 ⊭` (`DoubleNonEntailmentWitness`), homogeneous copy lock vs heterogeneous suffix widening
     (`ProbeSplitWideningWitness`), probe-draw cliff (`ProbeDrawCliffWitness`), and two-sided
     viability squeeze (`TwoSidedSqueezeWitness`).
2. `EpistemicConcernUnification.SubRankAblationGeometry` (`L2`, standard Mathlib `{propext, Classical.choice, Quot.sound}`; `36` theorems):
   - Orthogonal projection ablation & Pythagorean energy decomposition, sub-rank inhibitory backfire
     (`SubRankBackfireWitness`), and admissible rank window vs collinear impossibility wall
     (`RankWindowAndWallWitness`).
3. `EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall` (`L2`, standard Mathlib; `20` theorems):
   - Dormant-fiber black-box blindness vs norm-bounded rank-1 readout activation
     (`DormantActivationWitness`) and discrete Walsh orthogonality / `2^d` `L²` floor / undersampled
     parity ambiguity / `conj2` vs `xor3` separation (`TwoSidedDegreeWallWitness`).
4. `EpistemicConcernUnification.UnificationCapstone` (`L2`, standard Mathlib; `5` theorems):
   - Cross-package synthesis joining Modules 1–3 with `EndogenousDiscovery`, `ScopeOrderFormation`,
     `AestheticMirrorHA4`, and `Tier1UnifiedSpine` inside named `EpistemicConcernMasterWitness : Prop`,
     paired with `UnificationModelWorldWall` (`验 ⊭`), `UnificationEvaluativeBoundary` (`独 ⊭`), and
     `epistemic_concern_scope_parametric_independence` (`ParamIndep`).
5. `EpistemicConcernUnification` (root barrel):
   - Re-exports Modules 1–4 with explicit Rule 2 correspondence limitations.

## Verification Commands

- Phase 1 static-only (`EXACT_LEAN=0`, `-B -O`):
  ```sh
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/epistemic-concern-unification/check_epistemic_concern_unification.py --static-only
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/epistemic-concern-unification/test_epistemic_concern_unification_tampers.py --static-only -v
  ```
- Phase 2 full Lean 4 kernel + tamper verification (Solo `-j 1`):
  ```sh
  LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 \
    python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/epistemic-concern-unification/check_epistemic_concern_unification.py --with-tampers
  ```

## Limitations & Failure Walls (Rule 2)

What is not proved:
1. Empirical correspondence between finite binary/matrix/vector/scalar-ISS models and deployed neural
   networks or human-AI interaction loops lies outside the formal proof (Rule 2 correspondence boundary).
2. Finite passing prefix observations never certify eternal soundness (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
3. Purely dynamical or geometric invariants never entail normative or ethical selections (`独 ⊭`).
4. Sufficient separation/contraction/rank-window inequalities do not claim necessity outside their stated hypotheses.
