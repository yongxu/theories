import AestheticMirrorHA4.ProbeAliasingObstruction
import AestheticMirrorHA4.MultiCycleGraphFrustration
import AestheticMirrorHA4.AsymmetricTwoTimescaleISS

/-!
# Aesthetic Mirror Deepening Frontier (`AestheticMirrorHA4`, Row `HA4`)

HA4 Phase 2 (`leanprover/lean4:v4.30.0-rc2` kernel-compiled & `collectAxioms`-verified, `-DwarningAsError=true`,
0 warnings). Unified barrel re-exporting three submodules:
- `AestheticMirrorHA4.ProbeAliasingObstruction` (L1 zero-axiom `[]`, `Init`-only, zero `Mathlib`): formalizes `WALL-HA3-2`
  same-origin probe aliasing, constructive minimum distinct-origin probe coverage lower bound (`k ≤ P`),
  direct coordinate-augmented restoration, and standalone `独 ⊭` + `验 ⊭`.
- `AestheticMirrorHA4.MultiCycleGraphFrustration` (L1 zero-axiom `[]`, `Init`-only, zero `Mathlib`): generalizes `ℤ/mℤ` cycle
  holonomy invariance to closed-cycle collections with combinatorial `DisjointCycleDecomposition`,
  weighted graph residual bounds, and explicit 4-vertex theta-graph shared-edge absorption contrast.
- `AestheticMirrorHA4.AsymmetricTwoTimescaleISS` (L2 Std-3 Mathlib `{propext, Classical.choice, Quot.sound}`): asymmetric coupled
  `paramSatPhi` nonlinear quadratic-ISS witness (`S_fast.gain = 1`, `S_slow.gain = 1/4`), linear &
  frozen & shock failure counterexamples, and non-degenerate `独 ⊭` / `验 ⊭`.

## Limitations & Failure Walls
What is not proved: (1) empirical correspondence between finite binary profiles / scalar ISS
models and deployed transformers remains outside the proofs (Rule 2 boundary); (2) finite passing
traces never certify eternal safety (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`); (3) formal dynamics
never entail ethical choices (`独 ⊭`).
-/
