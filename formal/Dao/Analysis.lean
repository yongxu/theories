import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Dao.Analysis.ActionValue
import Dao.Analysis.Blackwell
import Dao.Analysis.ProbeControl
import Dao.Analysis.ReadBudget
import Dao.Analysis.Dynamics
import Dao.Analysis.Synthesis
import Dao.Analysis.QuantitativeLift
import Dao.Analysis.RationalStochasticSlice
import Dao.Analysis.QuantumExactSlice
import Dao.Analysis.RationalIntervalSlice
import Dao.Analysis.AffineEnvelope
import Dao.Analysis.GeometricIncrement
import Dao.Analysis.OvershootEscape
import Dao.Analysis.QuotientLaw
import Dao.Analysis.QuotientRollout
import Dao.Analysis.SurgicalQuotient
import Dao.Analysis.CommutantDrain
import Dao.Analysis.AdaptiveQuotientRollout
import Dao.Analysis.ProbAdaptiveSync

/-!
# Canonical `Dao.Analysis` Mathlib Substrate Barrel (`Rank 1`)

Re-exports the entire `Dao.Analysis` Rank-1 domain-free Mathlib substrate (`0 sorryAx`, standard
axioms `[propext, Classical.choice, Quot.sound]` only):
- `Dao.Analysis.Operational`: real ordered scale, base-norm spaces, universal base-seminorm DPI,
  Willems dissipativity, quadratic small-gain, and Euclidean frame / Welch bounds.
- `Dao.Analysis.Probability`: finite distributions, total variation & KL divergences,
  Donsker–Varadhan duality, zero-TV fiber-split floor, and Walsh parity linear-correlation walls.
- `Dao.Analysis.ActionValue`: two-action optima and the equality case of total variation contraction.
- `Dao.Analysis.Blackwell`: finite comparison of experiments and recovery of an exact reading.
- `Dao.Analysis.ProbeControl`: exact completion probabilities from noisy observations of a local cycle.
- `Dao.Analysis.ReadBudget`: optimal stopping of erasure queries with replenishment over finite horizons.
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
- `Dao.Analysis.RationalIntervalSlice`: outward-rounded dyadic rational interval arithmetic (`F7`),
  decidable interval separation & overlap obstruction, and computable Taylor bounds for `Real.exp`
  (`指`), `Real.log` (`取对`), `η* = e^μ - 1`, and `klDiv` (`ratEtaStarIntervalSound`,
  `ratKlIntervalSound`).
- `Dao.Analysis.AffineEnvelope`: the real closed form `ρⁿ e₀ + δ Σ_{k<n} ρᵏ` of the Core time
  envelope (`affineEnvelopeRun`, `geometricEnvelopeRun`).
- `Dao.Analysis.GeometricIncrement`: a ratio `q > 1` as a uniform storage increment for the Core
  escape law (`geometricUniformIncrement`).
- `Dao.Analysis.OvershootEscape`: the overshooting quadratic gradient step leaves every norm ball's
  viability kernel (`overshootNormBallEscape`, `overshootInstabilityNotViable`).
- `Dao.Analysis.QuotientLaw`: same-fibre push-forward laws within `2ε`, and `2ε < 1` forcing a
  functional quotient relation through `quotRelFunctionalIff` (`fiberTvLe`, `diracQuotRelFunctional`).
- `Dao.Analysis.QuotientRollout`: the `T`-step bound and `2Tε < 1` forcing a functional `T`-step
  quotient relation (`rolloutTvBound`, `rolloutQuotRelFunctional`).
- `Dao.Analysis.SurgicalQuotient`: `2ε < 1` forcing an exact surgical quotient through
  `surgicalQuotientExistsIff`, tight at `ε = 1/2` (`modularSurgicalQuotientOfTvLtHalf`).
- `Dao.Analysis.CommutantDrain`: the environment reset as a fibre split of the local partial trace;
  no local certificate for the environment witness (`commutantDrainNoLocalCert`).
- `Dao.Analysis.AdaptiveQuotientRollout`: time-varying open-loop action sequences, deterministic
  and stochastic Markov feedback policies, history-dependent adaptive macro policies (`T * ε`
  joint trajectory and terminal TV bounds), fiber-peeking counterexample
  (`microAdaptivePolicyBreaksMacroBound`), and computable `F5` rational bridge
  (`ratEpsQuotientAdaptiveCheckSound`).
- `Dao.Analysis.ProbAdaptiveSync`: Rank-1 quantitative lift of `Dao.Core.Communication.AdaptiveSerialSync`
  (`StochPeerChannel`, `evalDialogueDist` with broadcast embedding & TV DPI contraction,
  `(d : ℝ) * ε` depth-bounded `DialogueTree` quotient bounds, quantitative Le Cam overlap wall
  `stochasticOverlapDialogueWall`, stochastic XOR `1/2` vs `1 - η` witness
  `probAdaptiveBeatsBroadcastWitness`, and `F5` rational bridge `ratStochChannelCheckSound`).
-/
