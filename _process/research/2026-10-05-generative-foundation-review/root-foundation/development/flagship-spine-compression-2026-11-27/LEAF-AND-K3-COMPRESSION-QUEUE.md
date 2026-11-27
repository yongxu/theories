# Post-`UK` Leaf Subtraction & `K3` / Shared-Laws Resolution Queue

> **AI-written queue (27 November 2026, Synergy Front, branch `feat/synergy-front-20261127`).** No human has reviewed this document. Every file count, line count, theorem count, leaf classification, and `K3` / `0-of-5 shared laws` entry below is machine-verified in [`FLAGSHIP-SPINE-SPEC.json`](FLAGSHIP-SPINE-SPEC.json) by [`analyze_spine_and_hypotheses.py`](analyze_spine_and_hypotheses.py) and cross-referenced read-only against [`core-surgery-2026-11-25/AUDIT-AND-BLUEPRINT.md`](../core-surgery-2026-11-25/AUDIT-AND-BLUEPRINT.md) and [`COMPLETION.md`](../../../../../../theories/becoming/results/completion/COMPLETION.md).
>
> **Strict Gate:** All Wave 2/3 Lean subtraction edits below are **gated strictly AFTER `feat/universal-kernel-unification-20261127` (`UK`) merges onto `main`**, to avoid merge conflicts on `Becoming/*.lean` and `becoming-verification.json`.

---

## 1. Wave 1 Status vs. Current `main` (`772ee41b0`)

Before scheduling Wave 2/3, we verified directly against `Becoming/*.lean` on `main` (`772ee41b0`; core Lean receipt `20261127T021500.926859Z`) that **all Wave 1 items from `core-surgery-2026-11-25/AUDIT-AND-BLUEPRINT.md` have already landed**:
- `Becoming.MasterSpine` shrank from `5,096` lines (at `b36a2727a`) to **`3,955` lines** (`-1,141` lines; `CoupledEndingOrderCase` and `wWideKids` are live).
- `Becoming.Counting` (`active_of_coming_taking`), `Becoming.RuleHandoff` (`!(adopts ...)`), `Becoming.PremiseRecognition` (`CoreHelpers.unitEq`), `Becoming.ReferencePlanTraces` (`Assurance.trace_ofPartial_iff`), and `Becoming.ContinuingRuns` (`Assurance.trace_ofPartial_iff`) are **already landed on `main`**.

---

## 2. Machine-Verified Inventory of All `115` Leaf Modules in `Becoming/*.lean`

Of the `447` files in `Becoming/*.lean`, **`115` (`25.73%`)** have **`0` incoming `Becoming.*` imports** (`leaves_in_spine_union = 0`, `leaves_outside_spine_union = 115`, because `MasterSpine` is imported by `EndogenousEmergence` → `DownstreamConcernAndMediatedReturn`, `AlignmentSpine` is imported by `MasterSpine`, and `SeamLoop` is imported by `SeamLoopSwitchoverBridge`).

| Leaf Disposition Category | Count | Breakdown & Policy |
|---|---:|---|
| **`Application/Instance` leaves** | **11** | `6` `instance` (`HexagramSequences` 1,201 L, `HexagramSites` 1,163 L, `PlaceTransitionNets` 858 L, `ReaderRebuilding` 509 L, `RoomRuns` 279 L, `RuleRebuilding` 1,961 L) + `5` `application` (`Coverage` 255 L, `Dispatch` 479 L, `OpenedCorrection` 203 L, `ResponseLearning` 631 L, `ScopedReach` 233 L). **Keep in Extended Ledger** (concrete applications/instantiations). |
| **`Legacy Periphery` leaf** | **1** | `Becoming.FallibleInquiry` (`516` L, tracked in `periphery-manifest.json` under `bridges-legacy`). **Keep in Extended Ledger** (`frozen-compatibility`). |
| **`G1: Wave 1 (already landed on main)` leaves** | **3** | `ContinuingRuns` (`160` L, `10` thms), `ReferencePlanTraces` (`514` L, `54` thms), `RuleHandoff` (`535` L, `64` thms). Already compressed; verify no remaining uncited helper bloat during Wave 2. |
| **`G1: Wave 2 (post-UK)` leaves** | **7** | `SelectionPace` (`2,518` L, `103` thms), `ModelStatements` (`1,288` L, `78` thms), `GrammarConditionals` (`665` L, `49` thms), `Units` (`525` L, `32` thms), `FromTheDynamics` (`514` L, `33` thms), `LearnedGrouping` (`485` L, `41` thms), `RenewalFlow` (`468` L, `28` thms). **Primary Wave 2 Board Rule 9 downward-merge targets.** |
| **`FP` & Terminal Constructive Frontier leaves** (tagged `G2` in graph) | **6** | `AffectedPartyVerification` (`2,021` L, `40` thms), `DownstreamConcernAndMediatedReturn` (`1,209` L, `41` thms), `DynamicSiteCapDiscovery` (`840` L, `22` thms), `PulseSiteCapDiscovery` (`749` L, `22` thms), `EndogenousHeadroomDP` (`589` L, `24` thms — substrate for `#21 GenerativeViability`), `SeamLoopSwitchoverBridge` (`259` L, `8` thms). **Keep intact** as terminal alignment/constructive leaves (never delete). |
| **`G2: standalone / scoped` core leaves** | **87** | Remaining standalone models, calibrations, witnesses, and domain leaves (`OneStep` 3,647 L, `ListingValuation` 2,454 L, `Tasks` 1,801 L, `ComparingCourses` 1,790 L, `ReadingsSpread` 1,279 L, `WayOfUnits` 1,129 L, `PairFlow` 1,098 L, `LevelAlone` 1,077 L, `LoopReturn` 1,040 L, `Training` 996 L, `ReorderingGrowth` 980 L, `MoveFormation` 952 L, `ReadStages` 889 L, `ReadInTime` 825 L, `BlanketWeights` 804 L, `Cuts` 797 L, `OptimumSeason` 693 L, etc.; full 115-leaf table in `FLAGSHIP-SPINE-SPEC.json`). **Keep in Extended Ledger** with honest scope; inspect only for single-lemma duplications in Wave 3. |

---

## 3. Ranked Post-`UK` Wave 2 & Wave 3 Subtraction Queue (Board Rule 9)

### Wave 2 — Remaining `G1` Downward Merges (Post-`UK`, Zero Record-Bound Breakage)

| Priority | Module(s) | Leaf? (`in_deg`) | Lines / Thms | Generalization Target (Below, Not Beside) | Est. Net Saving | Safety / Record Check |
|---:|---|---|---:|---|---:|---|
| **W2-1** | `Becoming.SelectionPace` | **Yes** (`0`) | 2,518 / 103 | Deduplicate 7 repeated `stands*` witness proofs (`Displacement`, `Fed`, `Uncapped`, `Shrink`, `Inherited`) via `.2` of matching `arise*` (`Web.ComesToStand`) | **−30 to −36 L** | Zero names deleted (`pace-of-selection-within-what-flows-in.json` preserved) |
| **W2-2** | `Becoming.TypicalRuns`, `Becoming.Listing` | No (`1`, `1`) | 258+1,088 / 21+89 | Unify sum-over-distinct-lists invariance (`sum_listing` vs `total_eq_of_same`) + equality enumeration as `Eq` case of `DistinctUnder.decided` / `listsOnceBy_of_decided` | **−63 to −79 L** | Universe `Type u` placement check; 5 uncited helpers removable |
| **W2-3** | `Becoming.GrammarConditionals` | **Yes** (`0`) | 665 / 49 | Collapse duplicate toggling `Option Bool` witness (`«不有常而通之例»` & `«不有常而异且通之例»`) into one shared parameterized witness | **−28 to −32 L** | Keep both cited endpoint theorems |
| **W2-4** | `Becoming.Dephasing`, `Becoming.LearnedGrouping`, `Becoming.RouteFormation` | `No (1)`, **Yes (0)**, `No (2)` | 453+485+768 / 63+41+67 | Lift 3 local map-trace equivalences into `ProjectedLaws.trace_iff` beside `Assurance.ofMap` in `Laws.lean` | **−15 to −25 L** | Keep `RouteFormation.trace_iff` API for `ResponseLearning` |
| **W2-5** | `Becoming.ReferencePlan`, `Becoming.ContinuingRevision` | No (`2`, `1`) | 474+577 / 55+58 | Complete the Wave 1 partial merge by delegating remaining local `Option.bind` `run` evaluators onto `Assurance.runPartial` | **−10 to −18 L** | Keep `ReferencePlan.run` & `ContinuingRevision.run` |
| **W2-6** | `Becoming.Units`, `Becoming.RenewalFlow`, `Becoming.FromTheDynamics`, `Becoming.EdgeClosure`, `Becoming.Tolerance`, `Becoming.ModelStatements`, `Becoming.LineageRegimes` | `4` leaves (`Units`, `RenewalFlow`, `FromTheDynamics`, `ModelStatements`) + `3` non-leaves | 4,894 / 331 | Scaled-unit `*_one` unification; `SupportRecovery → Flow.net_give_*`; `Alternating → Reproduction.Relay`; `EdgeClosure → WithinClosureOf`; `Clear → Withholding.Chain`; `ModelStatements.kernel_iff → Viability.kernel_iff_held`; `LineageRegimes` inversion (`draw_doubling_needs`) | **−55 to −95 L** | Medium structural risk; run full `check_becoming.py` + `shared_laws.py` after each module |

### Wave 3 — Post-`UK` & Post-`GV` Deep Consolidation & Leaf Hygiene

1. **W3-1 (Post-`UK` Quotient Consolidation):** Audit `Becoming.OplaxHistory`, `Becoming.CausalAbstraction`, `Becoming.ObservationalFidelity`, and `Becoming.SeamLoop` for any residual ad-hoc `Respects` / `agree_refutes_factorizing_cert` duplicates that can delegate directly to `Tier 0a` in `Becoming.Frame` (already begun for `SeamLoop` on the `UK` branch).
2. **W3-2 (Post-`GV` Constructive Core Consolidation):** Once `#21 GenerativeViability` lands, check whether duplicated finite-window DP helpers in `EndogenousHeadroomDP` / `DynamicSiteCapDiscovery` can share `GenerativeViability.Core.pickMin` and floor-cone lemmas cleanly.
3. **W3-3 (Standalone Leaf Lemma Pruning):** Execute the 4 low-risk single-lemma cleanups flagged in `AUDIT-AND-BLUEPRINT.md`: `OptimumSeason` (`mass_{add,le,const} → total` laws, `−10–15 L`), `CodeAcquisition.sub_add_of_le → Naturals.sub_add_cancel` (`−6–9 L`), `WitnessRefinementRuns.{any_congr,and_self'}` (`−8–9 L`), and `FinerTraces.lt_of_mem_upto` (shares pattern with `HandoffOptionEntry`).
4. **W3-4 (Rule-9 Hygiene on `29` `not_audited_by_name` Modules):** Optionally name the `35` unnamed `Decidable`/`DecidableEq` instances across `20` modules (`AUDIT-AND-BLUEPRINT.md §e.2`) and publish the `5` trivial private theorems (`OpenComposition` `1`, `GuardedStep` `1`, `Reconfiguration` `3`), leaving the `6` large private-helper modules under environment-level axiom audit.

---

## 4. Exact Disposition of the `3` Extension `K3` Findings

From `theories/becoming/results/completion/COMPLETION.md` (59 extension declarations across 27 Nov 23–25 core modules: `56/59` pass `K1–K5`, `3` open `K3` findings):

| # | Declaration | Reported `K3` Finding (`COMPLETION.md`) | Root Cause & Disposition (Verified against `AUDIT-AND-BLUEPRINT.md #9.2`) |
|---:|---|---|---|
| 1 | `Becoming.UnifiedDrawdown.parametric_local_accounts_depletion` | Takes `balance` and lists no form over the exchange | **Keep honestly scoped (no fake `ReadOffExchange` wrapper).** Heterogeneous `Flow F C` / `Web F C` with `[DecidableEq F]`: on `w.withRest` (`Option w.Relatum`), `none` (the rest) requires nothing, so any positive give by `none` to `cSub` directly violates `gated`. |
| 2 | `Becoming.EndogenousOrder.assorted_wide_scope_emerges` | Takes `only active relata give` and lists no form over the exchange | **Keep honestly scoped.** Combines 4 separate conditional conclusions across distinct carriers `α`, `X`, `sys`; `ReadOffExchange` on `X` only supplies unconditional `acting` on `withRest` and does not couple cohorts across carriers. |
| 3 | `Becoming.EvolutionaryDrawdown.derived_surplus_drawdown_collapse` | Takes `balance`, `activity needing support`, `only active relata give` and lists no form over the exchange | **Cleanest candidate for a future consumer-side `ReadOffExchange` corollary.** Homogeneous `Flow X X` / `Web X X` matches `w.withRest`, where `withRest_balanced`, `withRest_acting`, and `World.ReadOffExchange.dependent` discharge 3 hypotheses (plus `balances_offspring`), leaving genealogy/conversion hypotheses explicit. Keep as an explicit open `K3` until a lineage consumer supplies both exchange + genealogy. |

---

## 5. Exact Disposition of the `39 / 126` Central Declarations Resting on `0-of-5` Shared Laws

In `COMPLETION.md` (`87 of 126` central declarations rest on ≥ 1 of the 5 shared laws: Closure `42`, Balance `54`, Finite runs `14`, Lumping `2`, Widening `8`), **`39` declarations across `13` rows** reach none of the 5 designated grammar-law anchors in the compiled environment (`THEOREM-CONNECTIVITY.json`). Note `COMPLETION.md` explicitly states this is a **measurement of constant-dependency on those 5 anchors, not a failure of `K1–K7`**.

### Complete Verified `39`-Declaration Inventory & Triage

| Row (`#`) | Declarations (`39` total) | Triage & Compression Action |
|---|---|---|
| **Maintenance (2)** | `Tolerance.answers_restores_iff`, `Viability.kernel_and_iff` | **Legitimate kernel/interface definitions.** `Viability.kernel_and_iff` is an `L0-kernel` primitive (`Process` invariant conjunction); `Tolerance` is scheduled for Wave 2 (`W2-6`) `Withholding.Chain` compression. |
| **Actor (2)** | `Web.roles_supported`, `Dependence.differenceOnlyTogether_iff` | **Definitional / relational-dependence primitives.** Keep scoped; `Dependence` predicates operate below `Flow`/`WithinClosure`. |
| **Patient (2)** | `Web.roles_dependent`, `responses_le_missBound` | **Definitional / combinatorial counting bound.** Keep honestly scoped (`responses_le_missBound` is pure list/response counting). |
| **Knowing (3)** | `Run.not_fixes_of_untaken`, `Ideals.verifiableBy_iff_interior`, `carried_iff_rising` | **Process / topology / carrying primitives.** `Run.not_fixes_of_untaken` is below `WithinClosure`; `Ideals` is a topological `0`-Becoming-import root. |
| **Evaluation (3)** | `Valuation.significant_iff_held`, `Web.significance_undetermined`, `Web.renewingAt_iff_over_all` | **Metaethical / valuation definitions (`L4`).** Intentionally decoupled from dynamics (`ReadsOnlyDynamics.not_entails`). |
| **Capacity (2)** | `WithinMoves.after_course`, `Renewable.no_exact_finite_reading` | **Move-reachability / finite-horizon separation.** Keep scoped. |
| **Responsibility (1)** | `Dependence.Overdetermined.only_together` | **Relational overdetermination primitive.** Already has a recorded model reading (`ModelStatements.only_together_reading`, `shared-laws.json`). |
| **Life (3)** | `Web.roles_alive`, `Web.living_on_reaches`, `Flow.descent_reaches` | **Role/reach definitions over `Web`/`Flow`.** Check in Wave 3 if `living_on_reaches` / `descent_reaches` can expose a `WithinClosure` equivalence bridge without duplicating lemmas. |
| **Evolution (13)** | `Flow.selection_within`, `Flow.transmitted_supported`, `Flow.selected_le`, `Web.transmits_at_iff`, `SelectionTerm.covariation`, `SelectionTerm.Flow.support_not_lower`, `SelectionTerm.Flow.support_moved_rises`, `Reproduction.Flow.number_within_take`, `SelectionLevels.levels_sized`, `SelectionLevels.rises_exact_iff_levels`, `GroupEnding.Flow.rises_iff_inactive`, `GroupEnding.Flow.all_end`, `Drift.falls_back` | **Largest single cluster (`13 / 39 = 33.3%`).** Driven by `Flow.Descent` / `SelectionTerm` / `SelectionLevels` / `GroupEnding` operating on `Flow.take`/`give` ratios and offspring lists rather than `Flow.Balances` or `WithinClosure`. **Action:** Do NOT force `Flow.Balances` into pure ratio/offspring lemmas; optionally surface one shared `Flow.Descent` bridge lemma in `SelectionLevels` / `GroupEnding` if it eliminates repeated inductions. |
| **Learning (2)** | `Limit.identifies_iff_tracks`, `Learning.Training.unselected_beyond_data` | **Limit identification & training-coupling primitives.** Keep scoped (`unselected_beyond_data` mirrors `Selection` blind-beyond-coupling). |
| **Collective (3)** | `Withholding.withholding_spreads`, `SharedCodes.run_agrees_every_start_iff`, `RelativePosition.rise_needs_fall` | **Specialized collective primitives.** `Withholding` feeds `Tolerance` (`W2-6`); `SharedCodes` and `RelativePosition` are genuine standalone laws (`G2`). |
| **Significance (1)** | `unrestricted_iff_livingSignificance` | **Metaethical equivalence (`L4`).** Keep cleanly separated from dynamics anchors. |
| **Alignment (2)** | `Web.optimum_broken_iff`, `ExchangeLaw.response_not_fixed_by_coupling` | **Optimum-break / exchange-indeterminacy primitives.** Keep scoped; both sit directly on `Web`/`ExchangeLaw` definitions rather than `Balances`. |

**Bottom line on `39/126`:** `shared-laws.json` (`2,223 / 4,629` record-law rows with `no shared law`) and these `39 / 126` central declarations reflect the genuine **multi-primitive structure** of Becoming (`Process`, `Dependence`, `Descent`, `SelectionTerm`, `Valuation`, `ExchangeLaw` coexist alongside the 5 grammar anchors). The right compression move is **not** inflating proofs to touch `WithinClosure` artificially, but routing `Tolerance`/`Withholding` (`W2-6`) and any repeated `Descent` inductions cleanly through shared lower helpers after `UK` merges.
