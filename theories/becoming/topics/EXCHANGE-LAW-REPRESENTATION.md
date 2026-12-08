# Exchange-Law Representation & Model-to-Grammar Lifting Boundary (`Row EXR1`)

> **2D placement:** Core theorems sit in **`理 ⊢`** ([`ExchangeLawRepresentation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation.lean)); computational witnesses sit in **`用 ▷`** ([`exchange-law-representation-lab`](../../../experiments/exchange-law-representation-lab/README.md)); explicit impossibility walls mark **`验 ⊭`** (`finite_prefix_cannot_certify_local_exchange`) and **`独 ⊭`** (`exchange_representation_cannot_entail_normative`), keeping orientation **`向〔生〕`** outside theorem-laundering ([`THEWAY.md`](../../../THEWAY.md)); relational lifting connects **`公 ⇄`** via `RelationalUnfolding` and `Becoming.Grammar`.
>
> **Status:** Lean 4 (`v4.30.0-rc2`, `Init`-only, `mathlib: false`), `0` axioms (`[]` across all `193` authored declarations and `63` authored theorems; `279` total environment constants), `0` `sorry`, `0` warnings; Python `-B -O` boundary lab `6/6` tests passing.
>
> **中文版本：** [`EXCHANGE-LAW-REPRESENTATION.zh.md`](./EXCHANGE-LAW-REPRESENTATION.zh.md) · **Board row:** [`EXR1` via BECOMING-WORKBOARD](../../../_process/BECOMING-WORKBOARD.md)

---

## 1. Question Resolved ([`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked) Item 1 & U4B/U4C Lifting Boundary)

Two intertwined questions remained open after the `Becoming.World` / `ExchangeLaw` foundation and the U4B/U4C `117`-declaration audit ([`one-root-to-its-edge.md`](../results/records/one-root-to-its-edge.md)):

1. **Representation question:** *Does every becoming admit a local `ExchangeLaw` with finite courses?*
2. **Model-to-grammar lifting boundary:** *Is the U4B/U4C `35` on-edge vs. `50` (`32` balance + `18` amounts) gap merely an artifact of proof engineering, or a permanent representation boundary?*

**Answer (machine-checked under `0` axioms):** **No** to universal finite `ExchangeLaw` representation, and **permanent** to the two-layer lifting boundary.

---

## 2. Exact Verified Package Summary

- **Lean root:** [`ExchangeLawRepresentation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation.lean)
- **Checker & tampers:** [`check_exchange_law_representation.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/check_exchange_law_representation.py) · [`test_exchange_law_representation_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/test_exchange_law_representation_tampers.py)
- **Sealed receipt:** `c7c5a1f26a9a583d5cd493045cd3807df2825cf2f8a845e3880178d13a3ea533` (`authored_theorems: 63`, `authored_declarations: 193`, `total_env_constants: 279`, `authored_axioms: []`)

| Module | What is proved | Key verified declarations |
|---|---|---|
| [`LocalExchangeCharacterization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/LocalExchangeCharacterization.lean) | Exact `World ↔ ExchangeLaw` slice for balanced worlds, open-rest absorption via `withRest`, exact finite single-step iff theorems (`=`, `≤`), `Kernel.Modal.Closed` locality iff theorem, and course-vs-law underdetermination | `balanced_world_exact_exchangeLaw_representation`, `any_world_admits_open_exchangeLaw_with_rest`, `closed_step_exchange_iff_total_conserved`, `dissipative_step_exchange_iff_total_le`, `closed_and_dissipative_step_fail_on_net_gain`, `exchangeLaw_local_through_obs_iff_fiber_closed`, `fiber_split_refutes_exchangeLaw_through`, `course_history_cannot_fix_exchangeLaw` |
| [`RepresentationObstructionWalls.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/RepresentationObstructionWalls.lean) | Six constructive countermodels separating distinct structural commitments of `ExchangeLaw` | (1) `unbounded_simultaneous_takers_no_finite_present`, (2) `no_fixed_causal_order_realizes_switch`, (3) `future_boundary_constraint_refutes_nonanticipating`, (4) `no_strict_order_embedding_dyadic_to_nat`, (5) `contextual_exchange_no_global_factorization`, (6) `diagonal_unfolding_escapes_fixed_enumeration` |
| [`GeneralizedUnfoldingSpine.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/GeneralizedUnfoldingSpine.lean) | `RelationalUnfolding` spine lying strictly below `ExchangeLaw` and `World`, lifting modal exactness, `Gfp` viability, right-cancellative `dyadicOrderedScale` dissipation, and embedding all six obstruction witnesses | `RelationalUnfolding`, `unfolding_exact_summary_iff_fiber_closed`, `unfolding_fiber_split_refutes_cert`, `unfolding_gfp_viability_iff_closed_invariant`, `dyadicOrderedScale`, `dyadicOrderedScale_rightCancellative`, `orderedScale_unfolding_sublevel_invariant`, `dyadicHalving_sublevel_closed`, `exchangeLaw_embeds_into_relationalUnfolding`, `obstruction_witnesses_inhabit_relationalUnfolding` |
| [`GrammarLiftingBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation/GrammarLiftingBoundary.lean) | Permanent U4B/U4C two-layer lifting boundary via `ScaleTwin` and `SupportTwin`, plus `验 ⊭` and `独 ⊭` boundaries | `SkeletonEq`, `scale_twins_identical_relational_skeleton`, `no_pure_relational_cert_decides_arithmetic_world_laws`, `WorldLawDecomposition`, `canonicalWorldLawDecomposition`, `relational_skeleton_alone_insufficient`, `scale_ledger_alone_insufficient`, `finite_prefix_cannot_certify_local_exchange`, `finite_prefix_cannot_certify_causal_order`, `exchange_representation_cannot_entail_normative`, `relational_unfolding_cannot_entail_unrestricted` |
| [`ExchangeLawRepresentation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/exchange-law-representation/ExchangeLawRepresentation.lean) | Joint master synthesis and dual boundary theorems | `ExchangeLawRepresentationMasterWitness`, `exchangeLawRepresentationMasterWitness_holds`, `exchange_law_representation_dual_boundaries` |

---

## 3. Structural Synthesis

1. **Exact characterization of the `ExchangeLaw` slice:** A `World` is represented exactly by a non-anticipating `ExchangeLaw` with idle rest iff it satisfies `World.Balanced` (`balanced_world_exact_exchangeLaw_representation`), while any unbalanced `World` admits a balanced open-rest representation over `Option w.Relatum` once external remainder is tracked (`any_world_admits_open_exchangeLaw_with_rest`). Single finite steps decompose cleanly: a finite transfer matrix exists iff totals equalize (closed) or do not increase (dissipative).
2. **Six independent reasons universal finite-course local representation fails:** Finite `present` (`Wall 1`), definite `A ≺ B` / `B ≺ A` causal order (`Wall 2`), non-anticipation (`Wall 3`), discrete `Nat` scale well-ordering (`Wall 4`), context-free global sections (`Wall 5`), and fixed index enumerations (`Wall 6`) can each be violated independently inside `0`-axiom constructive models.
3. **Why `RelationalUnfolding` strictly generalizes `ExchangeLaw`:** Stripping `Nat` time, `Nat` levels, finite `present`, and definite order down to `(Carrier, edge, Summary, obs)` retains modal exactness, `Gfp` invariance, and right-cancellative `OrderedScale` persistence (now instantiated on dense `dyadicOrderedScale`), while embedding both `ExchangeLaw` courses and all six obstruction witnesses.
4. **Why the U4B/U4C `35` vs. `50` boundary is permanent:** The pure relational grammar slice (`SkeletonEq`) cannot distinguish balanced from unbalanced scalar ledgers or reserve threshold violations (`ScaleTwin`, `no_pure_relational_cert_decides_arithmetic_world_laws`), whereas the numerical ledger alone (`level`, `take`, `give`) cannot recover relational support `Web.Dependent` (`SupportTwin`, `scale_ledger_alone_insufficient`).

---

## 4. Boundary Lab & Scope / Non-Claims (`用 ▷`, Rule 2, `验 ⊭`, `独 ⊭`)

- **Computational counterpart:** [`run_lab.py`](../../../experiments/exchange-law-representation-lab/run_lab.py) and [`test_exchange_law_representation_lab.py`](../../../experiments/exchange-law-representation-lab/test_exchange_law_representation_lab.py) deterministically check the round-trip, `withRest`, all `4,096` finite `(0..3)^3` single-step pairs, all six obstruction walls, twin splits, and `T = 1..32` delayed-jump prefixes (`RESULTS.json` SHA-256: `88f479ed7b7cdeae2b8384fb306f4a134923d0f2a06c2b449d9168da1ea3b722`, `6/6` tests OK under `-B -O -W error`).
- **Rule 2 & `验 ⊭`:** Formal Lean theorems and finite lab checks verify structural consequences *within* the stated representations. They never verify whether any empirical physical, biological, or AI system obeys `ExchangeLaw.Nonanticipating`, `Flow.Balances`, `dyadicOrderedScale`, or `RelationalUnfolding`, and finite logs never certify eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`).
- **Rule `独 ⊭` (`向〔生〕`):** Neither `ExchangeLaw` balance nor `RelationalUnfolding` dynamics entails `countsExternal = true` (`exchange_representation_cannot_entail_normative`, `relational_unfolding_cannot_entail_unrestricted`). Normative orientation remains an open stance ([`THEWAY.md`](../../../THEWAY.md); `DYNAMICS_GUARDED_ORIENTATION_OPEN = True`), never a derived theorem.
