import OperationalSpace.RealScale
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.PureMarginalFactorization
import OperationalSpace.CommutingBroadcast
import OperationalSpace.DonskerVaradhan
import OperationalSpace.WillemsDissipative
import OperationalSpace.Models.ClassicalL2
import OperationalSpace.Models.QuantumL3
import OperationalSpace.DPIAsDissipation
import OperationalSpace.RelativeEntropyDPI

/-!
# Core Kernel II — Operational State-Effect Space & Sister Models (`OperationalSpace`)

Core Kernel II, 29 November 2026. Root umbrella module importing all eleven other modules of
Core Kernel II (`OperationalSpace.*`) with zero upward imports into `UniversalKernel.*`: the eight
listed below, `OperationalSpace.RealScale` (the reals as one kernel ordered scale,
`OperationalSpace.realOrderedScale`, used by `Base` and `WillemsDissipative`), and two
joins between its parts: `OperationalSpace.DPIAsDissipation` (a channel acting on a pair of states
is a zero-supply dissipative system, so the base-norm data-processing inequality is Willems'
sublevel invariance) and `OperationalSpace.RelativeEntropyDPI` (relative entropy does not rise
under coarse-graining or a row-stochastic kernel, from the Donsker–Varadhan bound). The eight:

1. `OperationalSpace.Base` — Tier 0b real distinguishability, contractive tubes, Firewall 2,
   `BaseNormSpace`, convex contraction, separation counterexample, and 5-line universal base-norm DPI.
2. `OperationalSpace.Classicality` — 100% matrix-free effects, Helstrom bound, instruments,
   information-disturbance, bipartite composites, universal separable CHSH `≤ 2`, and universal
   DPI-driven no-broadcasting obstruction.
3. `OperationalSpace.PureMarginalFactorization` — elementary finite-dimensional pure-marginal
   factorization and the obstruction to broadcasting two faithful qubit mixtures.
4. `OperationalSpace.DonskerVaradhan` — single-parameter `θ ∈ (0, ∞]` risk-sensitive variational
   duality unifying `θ → 0⁺` expected loss, `θ = 1` Bayesian free energy, and `θ → +∞` `L1` `totalBurden`.
5. `OperationalSpace.WillemsDissipative` — relational/deterministic Willems dissipativity,
   arbitrary cyclic feedback networks, division-free quadratic small-gain with sharp escape
   counterexample, and discrete `Nat` reserve-headroom bridge.
6. `OperationalSpace.Models.ClassicalL2` — Model A: finite classical probability, direct `L2`
   TV-DPI from `baseDist_dpi`, and all four Tier +1 classicality properties holding.
7. `OperationalSpace.Models.QuantumL3` — Model B: finite-dimensional quantum operator algebra,
   direct `L3` trace-distance DPI from `baseDist_dpi`, all four Tier +1 breaks, and `L3 → L2`
   commutative isometric recovery.
8. `OperationalSpace.CommutingBroadcast` — full finite-dimensional mixed-state Barnum et al. (1996)
   no-broadcasting theorem (`quantum_broadcastable_iff_commute`): simultaneous spectral
   decomposition sufficiency and arbitrary-dimension mixed-state commutation necessity.
-/
