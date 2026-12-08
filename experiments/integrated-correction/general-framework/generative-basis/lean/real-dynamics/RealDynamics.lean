import AlignmentReals
import RegimeReals
import MovingFeatureCone
import RealDynamics.OperationalDichotomy
import RealDynamics.FrobeniusResidual
import RealDynamics.ContinuousLyapunovLaSalle
import RealDynamics.ContinuousSoftmaxAttention

/-!
# Real-Valued Viability, Operational Residual Dichotomy & Matrix Frobenius Dynamics (`RealDynamics`)

Layer-2 real-analytic dynamics consolidated from `AlignmentReals`, `RegimeReals`,
`MovingFeatureCone`, `PassThrough.OperationalDichotomy`, and the Euclidean/Frobenius
residual geometry of `ContinualWeightFlow`:
- `RealDynamics.AlignmentReals`: policy inertia lag, Markov/binomial delay bounds, metric
  `LaxSim` contraction tubes, and linear feature-leakage hysteresis.
- `RealDynamics.RegimeReals`: regime band convergence and limits over `NNReal`.
- `RealDynamics.MovingFeatureCone`: `2 × 2` symmetric eigenspace cone equivalence and
  Schur–Woodbury delay headroom bounds.
- `RealDynamics.OperationalDichotomy`: depth-uniform `(1 - 2 * Λ)` pass-through floor vs.
  contractive collapse on `BaseNormSpace`, plus normed bi-Lipschitz residual stacks.
- `RealDynamics.FrobeniusResidual`: explicit `Fin d → ℝ` Euclidean inner-product geometry
  (`eucDot`, `eucSqNorm`, `eucNorm`), Frobenius norms (`frobNorm`), flattened weight stacks,
  and nonlinear `1`-Lipschitz residual pass-through bounds.
- `RealDynamics.ContinuousLyapunovLaSalle`: continuous-time semiflows, LaSalle invariance
  principle (`lasalle_omega_limit_invariant_const_level`), Yoshizawa converse Lyapunov theorem
  for exponential stability (`converseLyap_exponential_stability`), and noncompact escape wall
  (`lasalle_noncompact_escape_wall`).
- `RealDynamics.ContinuousSoftmaxAttention`: continuous real softmax Fréchet calculus and
  Gibbs variational free-energy optimality, Geshkovski sphere interacting-particle gradient
  flow and LaSalle critical-set invariance, Dobrushin rank-collapse contraction vs. residual
  pass-through anti-collapse, causal first-token attention-sink anchor, and temperature
  saturation/uniform-collapse walls.

What is not proved here (Rule 2): empirical identification of Lipschitz constants, inertia
rates, inverse temperatures, logit gaps, or noise variances on concrete neural networks or
physical regimes; non-convex SGD weight-flow trajectories and stochastic tracking certificates
live in `ConstructiveSynthesis`.
-/
