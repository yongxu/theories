# Scale Irreducibility & Constructive Recursive Hierarchy (`ScaleIrreducibility`)

*AI-written (`27 November 2026`). Unified formal package uniting **#1 (General Irreducibility / Contextual Anti-Ranking & Exact Interface Bounds)** and **#2 (Constructive, Resource-Accounted Recursive Scale-Lift Hierarchy)** across `L1` (`0`-axiom relational core), `L2` (continuous margins, probability, logarithmic bit capacity, Dobrushin transfer), `L3` (non-commutative operator algebras, entanglement blindness, Type I edge modes), and a unified `PeriodicTable`—strictly additive atop frozen `Becoming.*`, `ObservationalFidelity`, and `QuantumOperatorLayer`.*

---

## Architecture & Verified Counts (`110` Theorems / `158` Declarations)

| Layer | Module | Theorems | Declarations | Axiom Policy |
|---|---|---|---|---|
| **L1** | [`ScaleIrreducibility/Core.lean`](ScaleIrreducibility/Core.lean) | `79` | `118` | `0` authored axioms (`8` compiler `*.mk.injEq` lemmas on `propext`) |
| **L1** | [`ScaleIrreducibility/LearnedInterface.lean`](ScaleIrreducibility/LearnedInterface.lean) | `5` | `5` | `0` authored axioms |
| **L2** | [`ScaleIrreducibility/ContinuousMargin.lean`](ScaleIrreducibility/ContinuousMargin.lean) | `14` | `21` | Mathlib standard (`Classical.choice`, `Quot.sound`, `propext`), `0` `sorryAx` |
| **L3** | [`ScaleIrreducibility/OperatorBoundary.lean`](ScaleIrreducibility/OperatorBoundary.lean) | `11` | `13` | Mathlib standard (`Classical.choice`, `Quot.sound`, `propext`), `0` `sorryAx` |
| **L1–L3** | [`ScaleIrreducibility/PeriodicTable.lean`](ScaleIrreducibility/PeriodicTable.lean) | `1` | `1` | Mathlib standard (`Classical.choice`, `Quot.sound`, `propext`), `0` `sorryAx` |

Root re-export: [`ScaleIrreducibility.lean`](ScaleIrreducibility.lean) (`0` declarations, kernel-audited). Zero compiler warnings, zero `sorry`/`admit`/`axiom`/`native_decide`/`private`/`lemma`/`class`/unnamed `instance`, and zero forbidden market words (`check_becoming.MARKET_WORDS`) in declaration or environment constant names. Canonical verification receipt: [`scale-irreducibility-verification.json`](scale-irreducibility-verification.json).

---

## What This Proves Together (Uniting #1 and #2)

Earlier critiques established exact boundaries where naïve claims fail:
- Arbitrary scalar encodings cannot be barred pointwise (`pairCode` encodes pairs injectively).
- Identical components *can* rescue each other when pooling conserved resources (`symmetric_harvest_pooling_rescues`).
- Static convex randomization *can* improve worst-case survival from `0` to `1 / 2` (`convex_mixture_hedges_half_and_capped`, `quantum_mixed_state_hedges_half_and_capped`), yet hits a hard `≤ 1 / 2 < 1` ceiling without context coupling.

The sharper unified law holds across all three substrates (stated with exact theorem premises):

> **A fixed family of causal, resource-accounted mechanisms constructively generates new sustainable capabilities as assembly depth grows (`k → k + 1`); for every `k ≥ 2`, realizable `CatalyticRateLive` continuation tests defeat every fixed total preorder (`catalyticRate_anti_ranking`), and in the `m`-capped rate family (`∀ i < k, u[i] ≤ m`), they force a provably growing minimum interface capacity `(m + 1)^k → (m + 1)^(k+1)` (`k * bits (m + 1) → (k + 1) * bits (m + 1)` bits even under `ε < 1 / 2` continuous reconstruction), alongside a Type I edge-mode center jump from `Fin ((m + 1)^k)` to `Fin ((m + 1)^(k+1))` sectors and selective healthy/drained alarm restoration under local widening (`OperatorBoundary`). Meanwhile, `Optimum.Room` optimization of greedy scale-`k` export `oOpt` leaves `oOpt true = 0`—forcing a static `k + 1` blockage at `separator k` (`greedy_scale_k_drain_blocks_lift`), whereas any headroom-preserving allocation `1 ≤ oAlt true` satisfies `CatalyticRateLive` there (leaving eligible headroom as an open design requirement).**

---

## Periodic Table of Scale Irreducibility (`PeriodicTable.lean`)

Master synthesis theorem: `Becoming.ScaleIrreducibility.PeriodicTable.scale_irreducibility_periodic_table`.

| Regime | What Holds / Changes | Verified Theorems |
|---|---|---|
| **I. Universal Across `L1`, `L2`, `L3`** | Contextual anti-ranking (`monotone_scalar_collapse`, `catalyticRate_anti_ranking` for `k ≥ 2`, `l2_probabilistic_anti_ranking`, `quantum_noncommuting_anti_ranking`); exact & `ε < 1/2` metric interface bounds `(m+1)^k` and `k * bits(m+1)` on `m`-capped profiles (`clampWord`); constructive scale-lift `k → k+1` (`generated_context_hierarchy_strict`); static `greedy_scale_k_drain_blocks_lift` obstruction (`oOpt true = 0` vs `1 ≤ oAlt true`); `not_entails` firewall (`scaleIrreducibility_not_entails`) | `Core`, `ContinuousMargin`, `OperatorBoundary`, `PeriodicTable` |
| **II. `L1 → L2` Continuous & Probabilistic Shifts** | Deterministic `0` vs. convex hedge `1/2` capped at `≤ 1/2 < 1` (`convex_mixture_hedges_half_and_capped`); `tvDist = 0` at scale `k` concealing `tvDist = 1` split at `k+1` (`scale_k_zero_tv_hides_scale_k1_split`); Dobrushin iterated risk transfer (`scale_lift_dobrushin_viability_transfer`) | `ContinuousMargin` |
| **III. `L2 → L3` Non-Commutative Operator Breaks** | Incompatible `(Z, X)` breaks joint POVM & causes Lüders disturbance (`l3_simultaneous_readout_break`); Bell `|Φ+⟩`/`|Φ-⟩` match identically under local marginals + `Z ⊗ Z` classical joint distribution (`localAndBasisSummary`) yet defeat every `ε < 1` local+basis summary on `X ⊗ X` (`l3_local_and_basis_summary_fails`), and `bellPhiPlus` violates CHSH `≤ 2` at `2√2` while forbidding separability (`l3_entangled_scale_lift_strict_separation`); Type I center dimension jumps `(m+1)^k → (m+1)^(k+1)` across `Fin 2` sector algebras (`l3_subalgebra_center_scale_jump`) while `A` stays blind to `A'` drains until subalgebra widening (`1 ≤ scale`) heals blindness with `emitAlarm = false` on healthy `ρ` vs `emitAlarm = true` on drained `safeState` (`l3_commutant_blindness_and_widening`—note `L3` proves sector-dimension separation and local widening contrast, not a cross-depth catalytic lifting functor) | `OperatorBoundary` |
| **IV. Exact Downward Recovery** | At `ε = 0`, `ApproxSummary (indMargin live) q 0 ↔ ExactSummary live q` recovers `L1`; diagonal `L3` states recover `traceDist = tvDist` and CHSH `≤ 2`, and `I = J = Unit` collapses `A = A'` (`l3_commutative_recovers_l2`) | `ContinuousMargin`, `OperatorBoundary` |

---

## Replay & Verification (`14/14` Negative Tampers)

Canonical from-source Tier-B verifier + kernel audit + 14 negative tampers (all builds in isolated temporary directories; writes `scale-irreducibility-verification.json` & retained logs under `scale-irreducibility-checks/`):

```sh
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/check_scale_irreducibility.py --with-tampers
```

Standalone tamper suite (strictly zero receipt writes or `.build` mutation):

```sh
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/test_scale_irreducibility_tampers.py
```

Negative tampers enforced:
- `Core.lean` (`T1`–`T8`): `T1_drop_adversary_lift`, `T2_drop_total_preorder`, `T3_relax_exposure_conservation`, `T4_drop_cross_supply_bound`, `T5_inflate_exponential_bound`, `T6_collapse_hierarchy_budget`, `T7_flip_dissipation_ceiling`, `T8_drop_optimum_room`.
- `ContinuousMargin.lean` (`T9`–`T11`): `T9_relax_epsilon_half_bound` (`ε < 1/2` vs `ε ≤ 1/2`), `T10_inflate_convex_hedge_cap` (`≤ 1/2` vs `≤ 1/3`), `T11_break_dobrushin_alpha_lt_one` (`α < 1` vs `α ≤ 1`).
- `OperatorBoundary.lean` (`T12`–`T13`): `T12_inflate_bell_local_summary_tolerance` (`ε < 1` vs `ε ≤ 1`), `T13_flip_center_scale_jump_condition` (`1 ≤ m` vs `0 ≤ m`).
- `PeriodicTable.lean` (`T14`): `T14_strengthen_chsh_separable_to_bell` (`2 < 2√2` vs `3 < 2√2`).
