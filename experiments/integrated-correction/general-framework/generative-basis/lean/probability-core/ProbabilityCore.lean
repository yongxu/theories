import ProbabilityCore.FiniteProbKrylov
import ProbabilityCore.DonskerVaradhan
import ProbabilityCore.RelativeEntropyDPI
import ProbabilityCore.ClassicalRecovery

/-!
# ProbabilityCore (`Layer 1a`) — Unified Finite Probability, KL Divergence, Donsker–Varadhan, & Classical Petz Recovery

Layer 1a (`ProbabilityCore`), 4 December 2026. Root umbrella importing all four submodules:
1. `ProbabilityCore.FiniteProbKrylov` — `FinDist`, `FinKernel`, `pushKernel`, `tvDist`,
   `FiniteKrylov` stabilization, and canonical `ProbabilityCore.klDiv` / `binaryKL`.
2. `ProbabilityCore.DonskerVaradhan` — single-parameter risk-sensitive duality (`θ ∈ (0, ∞]`).
3. `ProbabilityCore.RelativeEntropyDPI` — relative-entropy data processing along maps and kernels.
4. `ProbabilityCore.ClassicalRecovery` — canonical `binary_pinsker_ineq`,
   `classical_pinsker_divergence`, and quantitative Bayesian Petz `ε`-recovery.

What is not proved here: infinite-state continuous measure-theoretic KL/Petz recovery, empirical
transition-distribution estimation, or non-commutative quantum operator recovery (`Rule 2`).
-/
