# P2 Paper Attack: Endogenous Touched-Site Discovery, Derived Joint Capability, and Switchover Handoff

*AI-written pre-Lean design and falsification spec (25 November 2026), implementing Astra Ultra's `P2` specification without touching pinned Lean Foundation v1 files.*

## 1. Exact Target & Separation from Existing Core

In `OpenEndedComposition.lean`, `TransformsAcrossEpochs` takes `Site`, `Cap : Epoch → Type`, `cap : (e : Epoch) → F → Cap e`, and `SwitchoverHandoffGate` as externally supplied parameters. `no_local_gate_soloComplete_and_concurrentSafe` shows that a gate reading only `(x, ownNewDraw, partnerOldDraw)` fails.

What `PulseSiteCapDiscovery` builds **strictly beyond** existing core:
1. **No site-ID oracle (`pulse_delta_eq_one_iff_route_eq` & `inferredClass_eq_iff_route_eq`):** Two pools hold callable handles `h : Handle` routed via an unknown map `route : Handle → Site` to physical queue sites with counts `q : Site → Nat`. By executing a 1-unit reversible pulse on handle `p` (actual enqueue on `route p` minus baseline count), the delta at handle `h` satisfies `pulseDelta route p h = 1 ↔ route p = route h`. Taking the first representative in the handle list yields `inferredClass handles eqH route h`, which is proved bijective onto touched physical sites up to renaming, while preserving an old representative per protected site (`old_rep_preserves_site_floor`).
2. **Capability reading `cap` ≠ draw ceiling (`assignValid_iff_scheduleExecutes` & `coevolution_admits_new_joint_capability`):** A staged form exposes executable job recipes over public jobs (`Job`), bounded by batch limit `H₀`. Its derived capability is the set of bounded job multisets that have a valid handle assignment fitting available backed tickets per inferred class — proved equivalent to an actually executable physical schedule, and demonstrated to unlock a genuinely new multi-job combination when both pools evolve simultaneously.
3. **Consumption inside `OpenEndedComposition.SwitchoverHandoffGate`:** Backed tickets after probe and switchover draw (`floor_s + b_s ≤ switchoverReserve ...`, `d_s ≤ b_s`) discharge `SwitchoverHandoffGate` over `lagAgent` / `lagContract` and land in `Viability.Kernel (switchoverClosedProcess ...)`.

## 2. Four Hypothesis-Dropping Sharpness Countermodels

1. **`post_probe_rewire_double_spends`:** Rewiring one handle's routing after the pulse and before commit breaks the stable-lease hypothesis and lets an accepted 2-job batch spend the same 1-ticket site twice.
2. **`dropped_old_rep_swaps_floored_sites`:** Dropping the last old representative allows two renamed sites with different protected floors (`3` vs `5`) to produce identical probe signatures while swapping violates the higher floor.
3. **`hidden_shared_cap_beats_pairwise_checks`:** A hidden global cap of `2` across three individually `1`-unit sites passes every singleton and pair check while failing the triple.
4. **`same_service_receipts_different_renewal`:** Identical inferred ticket capabilities and service receipts sustain viability in one world and collapse in another with insufficient physical renewal.

## 3. Anti-Cheat Falsification Gates (`F1–F4`)

- **F1 (No site/capability oracle):** Controller receives no `route` map, site IDs, or external epoch capability sets; partitioning comes solely from `pulseDelta` transitions and job feasibility from handle assignments.
- **F2 (Genuine co-evolution):** Both pools change recipes/handles simultaneously, producing a new alias, a newly independent handle, and a newly feasible joint batch.
- **F3 (Freshness / lease test):** Compare stable lease vs. broken lease (post-probe rewire).
- **F4 (Non-vacuity):** Track accepted disjoint batches, rejected shared overcommitments, and completed multi-job executions.

## 4. Tier Boundaries
- **Tier A (`0`-axiom core):** Finite discrete pulse partitioning, assignment-schedule equivalence, backed-ticket `SwitchoverHandoffGate` admission, and all four sharpness countermodels.
- **Tier B (Mathlib periphery, deferred):** Noisy pulses, stochastic service rates, and confidence bounds on drifting routes.
- **Tier D / Rule 2:** Identifying which physical jobs/floors matter and verifying that live system queues obey stable leases and unit fungibility.
