import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Dao.Analysis.Dynamics
import Dao.Analysis.Synthesis
import Dao.Analysis.QuantitativeLift
import Dao.Analysis.RationalStochasticSlice
import Dao.Analysis.QuantumExactSlice

/-!
# Canonical `Dao.Analysis` Mathlib Substrate Barrel (`Rank 1`)

Re-exports the entire `Dao.Analysis` Rank-1 domain-free Mathlib substrate (`0 sorryAx`, standard
axioms `[propext, Classical.choice, Quot.sound]` only):
- `Dao.Analysis.Operational`: real ordered scale, base-norm spaces, universal base-seminorm DPI,
  Willems dissipativity, quadratic small-gain, and Euclidean frame / Welch bounds.
- `Dao.Analysis.Probability`: finite distributions, total variation & KL divergences,
  Donsker–Varadhan duality, zero-TV fiber-split floor, and Walsh parity linear-correlation walls.
- `Dao.Analysis.Dynamics`: smooth step descent, overshoot instability wall, spherical norm
  invariance, Dobrushin contraction, discrete Grönwall, two-timescale decoupling, contractive
  tracking ball viability, and discrete metastable escape bounds.
- `Dao.Analysis.Synthesis`: anytime-valid Ville inequality, Donsker–Varadhan exponential barrier
  crossing, Wald–Chernoff sequential detection bounds, APS self-generation fixed point, and
  partial-observation belief synthesis.
- `Dao.Analysis.QuantitativeLift`: concentric two-lift architecture — `0`-axiom ordered-scale
  enrichment (Lift 1) vs. finite Markov kernel enrichment (Lift 2: copy non-naturality,
  Chapman–Kolmogorov vs. idempotent max-product, `ε`-approximate quotients & `ε = 0` exact collapse,
  annealed Ville reserve radius `η* = e^μ - 1`, and dual non-entailment boundaries).
- `Dao.Analysis.RationalStochasticSlice`: independent tensor vs. correlated joint separation
  (exact `TV = 1/2`), exact rational finite-simplex `F5` soundness bridge (`ratPushKernelSound`,
  `ratProdDistSound`, `ratTvDistSound`, `ratEpsQuotientCheckSound`, `ratSupermartingaleCheckSound`),
  and exact rational classical Bayesian recovery (`ratBayesRecoverSound`).
- `Dao.Analysis.QuantumExactSlice`: exact `ℚ(√2, i)` (`QRoot2I`) matrix algebra (`F6`),
  non-commuting Pauli commutator & Lüders measurement back-action (`nonCommutingLudersDisturbs`),
  Type I commutant local-blind drain (`commutantKrausPreservesLocalPartialTrace`,
  `commutantDrainBlindToLocalWitness`), exact Bell CHSH `2√2` holonomy, sequential-product fixed
  face invariance, and Z-dephasing Petz recovery residual witness.
-/
