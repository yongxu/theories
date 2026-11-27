# Executable Premise Standardization Dry-Run Plan

> **AI-written analysis (27 November 2026, Synergy Front, branch `feat/synergy-front-20261127`).** Every count below is deterministically computed by [`premise_normalizer.py`](premise_normalizer.py) into [`premise_standardization_plan.json`](premise_standardization_plan.json), strictly read-only (`live_records_mutated: 0`) across all `614` files in `theories/becoming/results/records/*.json`, [`hypothesis_clusters.json`](hypothesis_clusters.json), [`FLAGSHIP-SPINE-SPEC.json`](FLAGSHIP-SPINE-SPEC.json), and [`JOINS.md`](../../../../../../theories/becoming/results/atlas/JOINS.md).

---

## 1. Exact Corpus Parity Check (`100%` Match, Zero Live-Record Mutations)

| Check | Measured Value | Cross-Store Parity |
|---|---:|---|
| Total record files (`records/*.json`) | **614** | `606` live + `8` non-live (`superseded` / `withdrawn`) |
| Live hypotheses across live records | **1,433** | Matches `JOINS.md` (`1,433`) & `hypothesis_clusters.json` (`1,433`) |
| Distinct live hypothesis wordings | **1,353** | Matches `JOINS.md` (`1,353`) & `hypothesis_clusters.json` (`1,353`) |
| Matched by `25` canonical templates (`T01`–`T25`) | **1,332** (`92.95%`) | Matches `hypothesis_clusters.json` (`1,332`) |
| Explicit domain-specific residuals | **101** (`7.05%`) | Matches `hypothesis_clusters.json` (`101`); preserved verbatim in `explicit_residuals` |
| Live records mutated by dry-run tool | **0** | Strictly read-only dry-run plan |

---

## 2. Corpus-Wide Boilerplate Factoring & Compression Savings

Under the Rule 1 conservative guard, an atomic clause (split at `; ` / `. `) is factored into structured `boilerplate_tags` **only** when it matches `>= 1` boilerplate template (`T01`–`T05`, `T22`) and **zero** semantic/domain templates (`T06`–`T21`, `T23`–`T25`). Theorem-specific Lean binders and all `101` unmatched residuals remain untouched.

| Metric | Before Factoring | After Factoring | Savings / Share |
|---|---:|---:|---|
| **Live records with factorable boilerplate** | `606` live records | `403` tagged (`203` untouched) | **`66.50%`** of live records simplify |
| **Hypotheses with factorable boilerplate** | `1,433` live hyps | `495` touched (`109` 100% factored to tags) | **`109`** entire hypothesis blocks eliminated |
| **Atomic clauses** | `3,607` clauses | `2,953` retained clauses | **`654`** boilerplate clauses factored (**`18.13%`**) |
| **Characters (prose + compact tag JSON)** | `309,462` chars | `275,527` prose + `4,321` tags = `279,848` chars | **`28,524`** net tag-adjusted chars saved (`32,845` gross factored; **`9.57%`** total char reduction incl. delimiter cleanup) |

### Why Clause-Level Tagging Beats Raw Wording Deduplication
Exact-paragraph deduplication only eliminates `80` duplicate entries (`1,433 -> 1,353`, leaving `94.28%` or `1,351 / 1,433` distinct normalized full skeletons), because `77.46%` (`1,110 / 1,433`) of hypotheses are multi-clause paragraphs and `34.54%` (`495 / 1,433` across `403 / 606` live records) bundle Rule-1-safe factorable boilerplate (`T01` axiom policy, `T02`–`T05` step/carrier defaults, or `T22` periphery notices) into compound sentences. Factoring `T01`–`T05` and `T22` at the atomic clause level cleanly removes `654` repeated boilerplate clauses across `403` records without altering any theorem-specific binder.

---

## 3. Boilerplate Tag Breakdown (`T01`–`T05`, `T22`)

*(Note: one clause can carry multiple boilerplate tags, e.g. `["T02", "T03"]` in `"Discrete steps, natural-number amounts"`, so tag-level clause sums `719` exceed the `654` distinct factored clauses.)*

| Tag | Template ID | Factored Clauses | Records Using Tag | Gross Chars Factored | Rule 1 Semantics Guard |
|---|---|---:|---:|---:|---|
| `T01` | `T01_zero_axiom_init_core` | 252 | 244 | 5,386 | Never claim axiom-freedom when Mathlib `ℝ` or `Classical` is imported. |
| `T02` | `T02_discrete_steps_from_zero` | 120 | 118 | 5,427 | Preserves `Nat` induction and finite-prefix semantics (`≠ ℝ`). |
| `T03` | `T03_nat_amounts_levels` | 78 | 78 | 3,542 | Preserves saturating `Nat` subtraction (`a - b = 0` for `a ≤ b`). |
| `T04` | `T04_decidable_equality_predicates` | 121 | 98 | 11,112 | Retains constructive `Decidable` binders without `Classical.propDecidable`. |
| `T05` | `T05_finite_listed_distinct` | 106 | 81 | 9,877 | Preserves list-vs-`Prop` distinction (`Distinct` list vs abstract `Fintype`). |
| `T22` | `T22_mathlib_real_prob_operator` | 42 | 34 | 3,406 | Explicitly marks Mathlib axioms (`Classical.choice`, `propext`, `Quot.sound`). |

---

## 4. Breakdown by Spine Tier & Top Saving Records

| Spine Tier (`FLAGSHIP-SPINE-SPEC.json`) | Live Records | Hypotheses | Raw Clauses → Retained | Factored Clauses | Gross Chars Factored |
|---|---:|---:|---|---:|---:|
| `flagship_core` | 25 | 58 | `129 -> 102` | 27 | 1,128 |
| `flagship_periphery` | 4 | 8 | `13 -> 10` | 3 | 93 |
| `extended_ledger` | 577 | 1,367 | `3,465 -> 2,841` | 624 | 31,624 |

Top 5 highest net-saving records in `per_record_plans`:
1. `a-reading-informed-and-revalued` (`extended_ledger`, tags `T04, T05, T22`): `6 / 21` clauses factored, **`641`** net chars saved (`660` gross / `2,192` raw).
2. `continued-change-needs-openness` (`extended_ledger`, tags `T04, T05`): `5 / 11` clauses factored, **`576`** net chars saved (`589` gross / `933` raw).
3. `identity-across-steps` (`extended_ledger`, tags `T04, T05`): `4 / 23` clauses factored, **`426`** net chars saved (`439` gross / `2,138` raw).
4. `learning-by-refutation` (`extended_ledger`, tags `T01, T04`): `3 / 12` clauses factored, **`397`** net chars saved (`410` gross / `1,486` raw).
5. `ceasing-needs-arising` (`extended_ledger`, tags `T04, T05`): `4 / 7` clauses factored, **`383`** net chars saved (`396` gross / `622` raw).

*(Full per-record plans for all `606` live records and all `101` explicit residuals stand in [`premise_standardization_plan.json`](premise_standardization_plan.json); deterministic recomputation verified via `python3 -B -O premise_normalizer.py --check`.)*
