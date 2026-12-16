import OperationalSpace.RealScale
import OperationalSpace.Base
import OperationalSpace.SimplexBase
import OperationalSpace.Classicality
import OperationalSpace.WillemsDissipative
import OperationalSpace.DPIAsDissipation
import OperationalSpace.InfiniteDim
import OperationalSpace.ContinuousDissipative
import OperationalSpace.Cones.PairwiseTables
import OperationalSpace.Cones.GeneratedCones
import OperationalSpace.Cones.FiniteSeparation
import OperationalSpace.Cones.FinitelyGeneratedCones
import OperationalSpace.Cones.DualClosed
import OperationalSpace.Cones.ClosedCones
import OperationalSpace.Cones.DiscCone

/-!
# Core Kernel II — Operational State-Effect Space & Convex Cone Foundations (`OperationalSpace`)

Core Kernel II (`Layer 0c`), 4 December 2026. Pure substrate-universal operational geometry with
zero upward imports into `ProbabilityCore`, `ObservationalChannels`, `RealDynamics`,
`QuantumOperatorLayer`, `FreeEnergy`, `GenerativeViability`, or `L1-L3-constructive`:

1. `OperationalSpace.RealScale` — `ℝ` as `Becoming.Kernel.DissipativeOpen.OrderedScale ℝ`
   (`realOrderedScale`, `realOrderedScale_rightCancellative`).
2. `OperationalSpace.Base` — Tier 0b real distinguishability, contractive tubes, Firewall 2,
   `BaseNormSpace` (`cone`, `trace`, `baseSeminorm`), convex contraction, separation counterexample,
   and 5-line universal base-seminorm DPI (`PositiveUnitMap.baseSeminorm_dpi`).
3. `OperationalSpace.SimplexBase` — finite classical simplex base-norm space (`classicalBaseNormSpace`,
   `classical_baseSeminorm_eq_l1`, `classical_isSeparated`, `classicalDiracState`,
   `l2_all_effects_joint_compatible`).
4. `OperationalSpace.Classicality` — 100% matrix-free effects, Helstrom bound, instruments,
   information-disturbance, bipartite composites, universal separable CHSH `≤ 2`, and universal
   DPI-driven no-broadcasting (`BinaryEffectCompatible`, `Broadcasts`, `StateBroadcastable`).
5. `OperationalSpace.WillemsDissipative` — relational/deterministic Willems dissipativity,
   arbitrary cyclic feedback networks, division-free quadratic small-gain with sharp escape
   counterexample, and discrete `Nat` reserve-headroom bridge.
6. `OperationalSpace.DPIAsDissipation` — `PositiveUnitMap` DPI as zero-supply Willems
   dissipativity (`dpi_is_zero_supply_dissipativity`).
7. `OperationalSpace.InfiniteDim` — dimension-free `PositiveContractiveMap`, dual order-unit
   contraction DPI, and infinite-dimensional `ℓ¹(ℕ)` Markov DPI witness.
8. `OperationalSpace.Cones.*` — GPT convex cone geometry (`PairwiseTables`, `GeneratedCones`,
   `FiniteSeparation`, `FinitelyGeneratedCones`, `DualClosed`, `ClosedCones`, `DiscCone`).

What is not proved here: `Layer 0c` does not construct domain-specific quantum operator models,
finite-sample empirical estimation, or continuous-time stochastic dynamics (`Rule 2`).
-/
