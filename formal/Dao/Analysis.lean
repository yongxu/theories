import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Dao.Analysis.Dynamics
import Dao.Analysis.Synthesis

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
-/
