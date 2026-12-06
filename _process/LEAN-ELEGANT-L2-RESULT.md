# Phase L2 theorem index

> **历史阶段计划/快照（非现行指令，2026-12-06 标注）：** 本文件保留作过程溯源与历史链接锚点，不代表当前方向或活跃约束。现行原则、方向与实时任务请看 [`AGENTS.md`](../AGENTS.md)、[`DIRECTION.md`](DIRECTION.md) 与 [协同看板](BECOMING-WORKBOARD.md)。

AI-written, 29 November 2026. Names below are relative to the namespace in each linked source file. The index covers each new theorem and the constructions needed to use it. [Design and prior boundaries](LEAN-ELEGANT-L2-RECON.md) · [Kernel](../theories/becoming/KERNEL.md)

## Coordinated network handoffs

The network state is a dependent product. Its entities form a tagged sum. A target port tuple must satisfy the actual wiring. The constructed handoff retains an allowed tuple with sufficient headroom. [CompositionalOpen.lean](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/NetworkHandoffs.lean)

| Theorems or constructions | Guarantee and boundary |
|---|---|
| `networkAnchorPullback`, `networkConcernPullback`, `network_reach_projects` | Every joint history projects to a local history. Extending each local harm witness to a tuple allowed by the wiring suffices to preserve tagged harm. |
| `network_sublevel_and_components_certify`, `coordinatedNetworkHandoff`, `quadratic_handoff_certifies_kernel` | Local certificates protect the individual floors. Membership in the target sublevel protects the joint guard. The two-port theorem takes a concern handoff into a small-gain network, an initial pair in the sublevel, and nonnegative gains with product at most one. It bounds the reserve after switching. The network construction sums each component draw once. |
| `synchronized_tower_handoff` | Two components sharing a port each debit one unit. Total reserve falls from eight to six and an infinite target run exists. |
| `asynchronous_small_gain_escape`, `asynchronous_boundary_step` | Both coordinated modes have unit gain product. Sustaining the intermediate mode (2,2) lets every nonzero starting pair escape every finite positive-weight quadratic sublevel. One mixed-mode step already raises the original storage from one to sixteen. |

## Measured handoffs and continuous time

The reserve model uses a separate reading and true reserve; its theorems (the first three rows) sit in [MeasuredHandoffs.lean](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/MeasuredHandoffs.lean), moved there from ReplicatorThresholds on 30 November 2026. The flow theorems quantify over intervals on which solutions satisfy the indicated ODE. [ReplicatorThresholds.lean](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/ReplicatorThresholds.lean)

| Theorems or constructions | Guarantee and boundary |
|---|---|
| `MeasuredReserveHandoff.floor_and_balance`, `SlackConcernPullback.toExact`, `slackConcernPullback_zero_equiv` | A meter bounded by ε certifies an actual floor F when its reading reaches F + ε. Zero inflow and error imply the old pullback even with a positive draw. The two types are equivalent when the draw also vanishes. |
| `verified_inflow_allows_reserve_growth`, `replenishedConcernPullback`, `SlackConcernPullback.shared_inflow_balance`, `reserve_inflation_rejected` | Two units of inflow and a draw of one permit growth by one. Finite entity allocations must fit their shared supply. A reading plus draw above source reserve + inflow + error is rejected. |
| `measured_error_tube`, `measured_error_tube_attained`, `measured_handoff_product_floor`, `measured_handoff_invariant_radius` | The exact upper envelope weights each defect by every subsequent multiplier. An equality trajectory exists for every nonnegative multiplier sequence, including zeros. For 0 ≤ λ < 1, an initial error ≤ R and λR + ε ≤ R suffice for a floor margin of R throughout the run. |
| `storage_antitone_of_supply_nonpos`, `weighted_storage_antitone`, `storage_le_gronwallBound` | Nonpositive supply bounds signed storage on the interval. A finite network needs nonnegative weights and nonpositive weighted net supply. Affine upper drift bounds storage by the scalar Grönwall solution with the stated initial value. |
| `replicatorODE_local_exists`, `scalarFlow_eq_of_hits_equilibrium`, `scalarFlow_equilibrium_barrier`, `replicatorODE_unit_interval` | Picard–Lindelöf gives a positive local existence interval for every affine advantage. Two-sided uniqueness for a continuously differentiable scalar field prevents crossing or reaching an equilibrium from a different initial value within a solution interval. Starting in [0,1] preserves both bounds. |
| `assortmentODE_drift`, `synergyODE_basin_drift` | For a solution starting in [0,1], nonnegative assortment advantage gives a nondecreasing share and nonpositive advantage a nonincreasing share. With admissible bistable parameters, initial shares in [0,(c − b₀)/s] stay there and are nonincreasing. Initial shares in [(c − b₀)/s,1] stay there and are nondecreasing. Long-time convergence would additionally need continuation. |

## Broadcasting finite density states

| Theorems | Guarantee and boundary |
|---|---|
| `commuting_density_joint_basis`, `basis_projectors_sum`, `basis_vector_normalized`, `doubleAmplitude_normalized` | A commuting density pair admits an orthonormal basis of joint eigenvectors, including degenerate eigenspaces. Its projectors sum to the identity, and its doubled vectors remain normalized. [CommutingBroadcast.lean](../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean) |
| `basisBroadcast_marginals`, `commuting_density_broadcastable` | Measuring that basis and preparing two copies of its label gives one trace-preserving Kraus channel. Both partial traces recover each input. |
| `thirdMixture_mat`, `thirdMixture_qubit_determinants`, `thirdMixture_qubit_faithful`, `thirdMixture_qubit_full_rank`, `thirdMixture_qubit_not_pure`, `thirdMixture_qubit_noncommuting` | Exchanging weights 1/3 and 2/3 on zero and plus gives two positive-definite rank-two states. Each determinant is 1/9. The ordered products differ in one entry, and neither state equals any normalized vector's projector. [PureMarginalFactorization.lean](../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PureMarginalFactorization.lean) |
| `fixes_thirdMixtures_endpoints`, `l3_no_faithful_qubit_pair_broadcasting` | A channel fixing both mixtures fixes both endpoints by linearity. Applying this to each marginal contradicts the pure-pair obstruction. The necessity direction of the Barnum theorem for arbitrary mixed pairs remains open in this development. |

## Three harm blocks across L1, L2 and L3

The closed micro step and its macro quotient both update with probability 3/4 and stay with probability 1/4. The quantum law uses the measured output of a Kraus realization of that kernel. [PeriodicTable.lean](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/CrossLayerCondensation.lean)

| Theorems | Guarantee and boundary |
|---|---|
| `w3_ft_iff_minority_harm`, `w3Sector_injective`, `w3_post_channel_row` | The FT label identifies the destination states where choosing action A would harm the minority. All three labels occupy distinct sectors. Measuring after the channel reproduces the macro transition row. |
| `w3_tower_edge_law`, `w3_tower_unused_mass`, `w3_tower_label_trace` | For any distribution on the three labels the central tower law is its pushforward. Every occupied projector has complex trace equal to its probability, and TT has zero probability. |
| `w3_three_block_bridge`, `w3_minority_harm_trace`, `w3_merge_ff_ft_breaks_trace` | For each of the four micro inputs the same distribution is recovered at each layer. Merging FF and FT forbids an exact decoder for the FT trace. Their probabilities of landing where A would harm the minority differ by 1/2. |

## Method §12

These finite-model corollaries have empty axiom reports. [ScaleConcern.lean](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/HarmAwareCondensation.lean)

| Theorems | Guarantee and boundary |
|---|---|
| `w3_closed_paths_return`, `w3_unique_successor_harm_profile` | Under W3's selector each step can be reversed. At the next micro state, the harm readings for actions A and C identify a unique successor block. Two micro states can share that block. |
| `hoareBetter_of_unanimous`, `HoareBetter.trans`, `outcome_lifts_agree_on_singletons`, `mixed_high_separates_outcome_lifts` | On inhabited choices, Hoare comparison preserves unanimous comparisons. It inherits transitivity and agrees with unanimity on deterministic outcomes. With outcomes {0,4} versus {3} the two extensions disagree. |

## Verification of the L2 source branch

At `66583410d`, all 14 promoted suites passed under optimized Python and all 26 periphery entries were fresh. Core Kernel II passed 13 tests. OpenConcern verified 6 module controls, 16 probe controls, 31 localized mutations and 36 proof-body dependency checks. All 72 L1 theorem axiom reports were empty. Both L2 modules had zero transitive project-L3 imports.

The L2 run kept the L1 core Lean sources intact. Its exact promoted receipts are available with `git show 66583410d:<receipt-path>`. The [Core Kernel II receipt](../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) and [OpenConcern receipt](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/concern-emergence-verification.json) follow the integrated library.

## Integrated verification

The eleven downward folds retain all 262 public signatures in the three affected Core I modules. The fresh Tier A run `20261128T235219.484476Z` elaborated 1,896 steps from 474 source files with zero cache reuse. All 32,560 authored declaration reports were axiom-free. The proof-use print covers 23,727 theorem rows. [Tier A receipt](../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json) · [Proof-use index](../theories/becoming/results/atlas/proof-uses/INDEX.json)

The integrated OpenConcern proof has 36 checked dependency pairs with module ownership. Six module controls and seventeen probe controls compile. All 32 mutations fail at the intended consumer or declaration. T32 adds the full micro-partition affordability premise to the row producer. Its proof still compiles, while the original consumer loses access to the decoder field under its original premises. [Attack ledger and diagnostic locations](../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/PAPER-ATTACK.md)

Claude Opus independently read the mathematical changes. It found no blocking error in the Lean statements and identified a missing initial condition in the method chapter. The corrected passage now requires an initial population share in [0,1] for the assortment-drift claim. The kernel edition identifies the W3 counterfactual harm mark, the measured reserve bound and the independent Bell and plant witnesses. [Method](../theories/becoming/chapters/08-METHOD.md) · [Kernel](../theories/becoming/KERNEL.md)

The closing read-only Opus review at `6917fd217` reported zero P0 and P1 findings. Its inflow wording correction is reflected in the [result record](../theories/becoming/results/records/open-concern.json).

All 26 periphery packages passed on current sources. All 14 promoted suites passed under optimized Python. ConeHandoff initially expected a literal placeholder to reach the kernel after source scanning. Its corrected fixture checks the scanner rejection and the kernel axiom report separately. K1–K7 recorded zero findings, with 59 of 59 extension declarations covered. [Promoted suite list](FOUNDATION-FREEZE-v1.json) · [Completion](../theories/becoming/results/completion/COMPLETION.md)
