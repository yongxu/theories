# P vs NP Frontier Bridge (`PnPFrontierBridge`)

Machine-checked Lean 4 architecture uniting the non-overlapping P vs NP frontier pillars and Six-Wall Complexity Charter under **Seeing the Way (`见道`)**.

*(Cross-session deduplication note per CC2 6 Dec arbitration: 2D Manhattan light-cone geometry `dist_1 ≤ T ⇒ Ω(L)` is owned authoritatively by `OGP1` `OverlapGapGluing`.)*

## Lean 4 Package & Receipt

- **Package root:** [pnp-frontier-bridge](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/)
- **Hardened verifier:** [check_pnp_frontier_bridge.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/check_pnp_frontier_bridge.py) (`schema_version: 3`, zero `assert`s, `-B -O`-safe, single-threaded `-j 1`)
- **Tamper test suite:** [test_pnp_frontier_bridge_tampers.py](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/test_pnp_frontier_bridge_tampers.py)
- **Verification receipt:** [pnp-frontier-bridge-verification.json](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/pnp-frontier-bridge-verification.json)

## Module Map & What Is Proved

| Stage | Module | Layer / Axioms | Core Machine-Checked Results |
| :--- | :--- | :--- | :--- |
| **Stage 1 (3D Packing)** | [`PnPFrontierBridge.SpatialPackingWall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/SpatialPackingWall.lean) | L1 `Init`-only (`0` axioms `[]`) | `packing_monotone`; `exponential_hardware_forces_radius_wall` (`2^n ≤ (2*R+1)^3`); concrete `small_radius_insufficient_for_five_bit_exponential`; `polytime_1d_tm_obeys_packing_bound` (`linearTapeSites (n^2) ≤ cubicPackingBound (n^2)`). |
| **Stage 2** | [`PnPFrontierBridge.WilliamsBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WilliamsBridge.lean) | L1 `Init + Becoming.Kernel` (`0` axioms `[]`) | Clocked `InNTIME` & `universal_diagonal_separates_family` via `Kernel.Diagonal.gap_unsaid`; `williams_algo_to_lb_contradiction` (`FastCAPP ∧ EasyWitness ∧ SuccinctCookLevin ∧ NTimeHierarchy → NEXP ⊄ C`); constructive IKW dichotomy; exact `O(n)` `GF(2)` affine `#SAT` (`affine_parity_capp_count`); `nexp_lower_bound_never_entails_np_lower_bound` (`GAP_2`). |
| **Stage 3** | [`PnPFrontierBridge.MetaComplexityKt`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/MetaComplexityKt.lean) | L1 `Init + Becoming.Kernel` (`0` axioms `[]`) | Clocked `BoundedDescribed`, `few_bounded_described`, computable `ktAt_sound`; finite `K^t` Symmetry-of-Information defect (`fast_inverter_bounds_soi_defect`, `no_fast_inverter_forces_positive_soi_defect`); conditional Liu–Pass `exact_mktp_oracle_breaks_forward_injection` (`n` adaptive queries + `8`-bit `173` witness); CHOPRS Locality Barrier via `Kernel.Modal.merged_refutes_judge` vs. non-black-box code access. |
| **Walls 5–6** | [`PnPFrontierBridge.CatalyticAndConvexityWalls`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/CatalyticAndConvexityWalls.lean) | L2 Mathlib + `OperationalSpace.Base` (Std 3) | HJKP convexity ceilings (`2*N`, `N^2`) vs. `Parity_3` (`10 > 9`); Cook–Mertz `ZMod m` bilinear commutator `(a+x)(b+y)-a(b+y)-(a+x)b+ab = xy` & arbitrary-depth zero-erasure restoration; collision-bounded randomized gap `< 1`; noisy `Avg-MK^tP` majority-3 amplification. |
| **Root** | [`PnPFrontierBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge.lean) & [`HeadlineContracts`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/HeadlineContracts.lean) | L2 (Std 3) | `pnp_finite_monitors_never_entail_eternal_premise` (`Finite ⊭ Eternal`), `pnp_complexity_invariants_never_entail_orientation` (`Dynamics ⊭ Orientation`), and `spatial_packing_never_entails_p_ne_np` (`SpatialPacking ⊭ P ≠ NP`). |

## Supporting Empirical Frontier Labs & Charter

- [COMPLEXITY-BOUNDARY-CHARTER.md](./COMPLEXITY-BOUNDARY-CHARTER.md) (Six-Wall Rejection Filter: Relativization, Natural Proofs, Algebrization, Locality, Convexity HJKP, Catalytic Non-Cancellation)
- [experiments/pnp-frontier-lab/](../../../experiments/pnp-frontier-lab/) (`6/6` tests passing under `-O`)
- [experiments/krw-frontier-lab/](../../../experiments/krw-frontier-lab/) (`27/27` tests passing under `-O`; `cut1` frozen & deduplicated in favor of `krw2-o1st-lab`, `cut2` catalytic/`Z_3` + `cut3` `$K^t$`/Six-Wall live)

## Explicit Honesty Boundaries (What Remains Open)

1. **`SpatialPacking ⊭ P ≠ NP`:** 3D hardware-density bounds rule out exponential-size chips, **never** a local polynomial-time algorithm solving SAT on a 1D Turing tape (`polytime_1d_tm_obeys_packing_bound`).
2. **`GAP_1_GENERAL_CAPP` & `GAP_2_NEXP_TO_NP`:** Williams' bridge produces conditional lower bounds for classes with a proven `FastCAPP` solver (`ACC^0`, `GF(2)` affine), leaving general `P/poly` CAPP and the `NEXP → NP` step open.
3. **Meta-Complexity Missing Middle (4 Links):** Conditional `Avg-MK^tP ⇒ ¬ OWF` and `K^t` SoI defects connect meta-complexity to average-case cryptography; bridging to **worst-case** `NP ⊄ P/poly` (`P ≠ NP`) still faces the four unclosed links (CHOPRS locality escape, worst-to-average NP-hardness, distribution-aware SoI without size overhead, and unconditional OWF existence).
