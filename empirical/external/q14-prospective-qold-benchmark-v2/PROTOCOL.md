# PROTOCOL — `Q14-PROSPECTIVE-QOLD-BENCHMARK-V2`

- **Benchmark ID**: `Q14-PROSPECTIVE-QOLD-BENCHMARK-V2`
- **Standing**: `external-world` (**protocol & evaluator specification only**; `0` external runs performed as of freeze date `2026-12-27`)
- **Freeze Date**: `2026-12-27` (epistemic-timeline prospective pre-registration **frozen locally in git**; optional OSF public timestamping requires Ren's explicit authorization and has **NOT** been performed)
- **Status at Freeze**: `WEI` (`FROZEN_AWAITING_EXTERNAL_DATA`, `q14_positive_half_closed = false`)
- **Predecessor**: Fixes all 5 implementation bugs and design gaps identified in [`q14-ltee-citplus-prospective-v1/RESULTS.md`](../q14-ltee-citplus-prospective-v1/RESULTS.md) §5 and §5.1, plus the `SPEC4`/`H3` errata documented in [`docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](../../docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md) §2.3 and §3.4.

> **Disclaimer on `FREEZE-SPEC.json` and `status.json`**: `FREEZE-SPEC.json` locks **only** the benchmark specification and evaluator harness (`PROTOCOL.md`, `evaluator.py`, `test_evaluator.py`). It locks **no** external dataset and asserts **no** empirical result. `status.json` remains `overall_verdict = "WEI"` (`FROZEN_AWAITING_EXTERNAL_DATA`, `0` external runs, `q14_positive_half_closed = false`). All tests in `test_evaluator.py` are **synthetic harness unit tests ONLY — NOT Q14 empirical evidence**.

---

## 1. Tracks Covered

1. **`PROSP-ALIFE-CONT-2027`** (Route B — Third-Party Open-Ended Artificial Life / Continuous Substrates, e.g. Flow-Lenia class runs):
   - Epistemic-timeline prospective: `t_freeze` MUST strictly precede the third-party run's publication timestamp; generator is non-author (`G3`).
   - `QOld`: pre-registered coarse conserved/macro observables (e.g., mass, centroid, spatial variance, angular momentum) locked prior to data generation.
   - `qNew`: task-agnostic refinement strictly containing `QOld` (`qNew ⊇ QOld`).
2. **`PROSP-BIO-CLONE-2027`** (Route A v2 / Future Clone-Level Biological Replays):
   - Requires individual clone-level pre-innovation routine assays (`S1`) and per-clone replay trial denominators (`S2`) with within-generation stratification (`S3`).
   - If applied to historical innovations (e.g. post-hoc `Ara-3` `Cit+` follow-up assays), must explicitly declare `epistemic_timeline_prospective = false` (provenance-frozen only); only genuinely unexecuted future biological runs may claim epistemic-timeline prospectivity.

---

## 2. Exact Arithmetic & Canonical Serialization Contract

- **Pure Python 3.11+ standard library only** (`argparse`, `fractions`, `hashlib`, `itertools`, `json`, `math`, `pathlib`, `typing`).
- **Zero floating-point arithmetic anywhere**: no Python `float`, no `math.exp` / `math.log` / `math.sqrt`, no Monte Carlo sampling, no non-finite literals (`NaN`, `Infinity`).
- **Zero bare `assert` statements**: safe under `python3 -B -O`.
- **Canonical Rational JSON Format**:
  - **Output**: every rational value is emitted as a reduced `"p/q"` string with `q >= 1` and `gcd(|p|, q) == 1` (e.g., `"1/20"`, `"0/1"`, `"-3/8"`).
  - **Input**: parser rejects all JSON floats and non-finite constants via `parse_float` / `parse_constant` hooks, and accepts:
    1. reduced or unreduced `"p/q"` strings (integers `p`, `q`, `q != 0`),
    2. exact JSON integers (not `bool`),
    3. `{"num": p, "den": q}` objects (strict `int` values, `q != 0`).
- **No silent cross-population fallback**: every unit record must carry an explicit `unit_id`, `population_id`, `qold`, and `qnew` (fixing LTEE v1 `RESULTS.md` §5 #3 `REL606` lookup).

---

## 3. Hard-Fail Supply Gates (`S1`–`S4`)

Failure of **any** supply gate returns **`SUPPLY_LIMITED`** (mapped to `empirical-verdict-manifest/v1` `INCONCLUSIVE`), **never** `PASS` and **never** `DEFEATED`. Within-stratum stratification MUST NOT be relaxed across strata/generations to manufacture a split.

| Gate | Requirement | Default Threshold |
|---|---|---|
| **`S1_unit_level_qold`** | `provenance.qold_granularity == "unit_level"` (not population-broadcast), `qold_missing_count == 0`, and no unit in `main_strata`, `t_pre_units`, `nc1_controls`, or `nc3_sentinel_units` has `null` `qold`. Note: two units *may* share the same measured `QOld` value (that is a genuine `Ker(QOld)` collision); `S1` rejects missing/broadcast provenance, not genuine collisions. | Required (`true`) |
| **`S2_rate_denominators`** | When `require_rate_denominators == true` (default for both tracks), every unit in `main_strata` supplies integer `k_success` and `n_trials` with `n_trials >= 1` and `0 <= k_success <= n_trials`. | Required (`true`) |
| **`S3_within_stratum_supply`** | At least `min_mixed_strata` eligible mixed strata (within `main_strata`) each contain at least `min_discordant_pairs_per_stratum` discordant pairs (`n_pos * n_neg >= min_discordant_pairs_per_stratum`). | `>= 3` strata, `>= 5` pairs/stratum |
| **`S4_non_contaminated_qold_audit`** | `provenance.post_innovation_assays_excluded == true`, `provenance.qold_frozen_before_outcome == true`, and `len(provenance.contaminated_sources_used) == 0`. | Required (`true`) |

*Stage-0 transparency rule (fixes LTEE v1 `RESULTS.md` §5.1 #1)*: `PROTOCOL.md` never tabulates post-outcome class counts from an active external test prior to freezing.

---

## 4. Pairwise Refinement Invariant (`qNew ⊇ QOld`)

Fixes the `SPEC4` omission in [`Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](../../docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md) §2.3 #2 and §3.4 #1.

For **every** unordered pair `(a, b)` across **all** supplied records (`main_strata`, `t_pre_units`, `nc1_controls`, and `nc3_sentinel_units`):

```
canonical(qold(a)) != canonical(qold(b))  ==>  canonical(qnew(a)) != canonical(qnew(b))
```

Equivalently, `qNew` must never merge two states that `QOld` separates. Any single violating pair immediately routes to **`REFINEMENT_VIOLATED`** and reports the exact violation count and sample pair IDs.

Canonicalization normalizes exact rationals (`"p/q"` strings, exact `int`, and `{"num": p, "den": q}` objects to canonical reduced rationals), booleans, lists, and dicts (sorted keys) so representation aliases cannot mask equality or fake separation. Bare strings without `/` (e.g. `"1"`) are treated as nominal string IDs, not rationals.

---

## 5. Blindness, `H3`, and Negative Controls (`NC1`–`NC3`)

### 5.1 `H3` — `OBS_UNION` Separability at `t_pre`

On `t_pre_units` (pre-innovation window), compute exact accuracy and balanced accuracy for `OBS_MAJ`, `OBS_QOLD`, `OBS_QNEW`, and any declared `extra_observers` (e.g. `OBS_POP_ID`, `OBS_LATENT_ORACLE`). Define:

```
acc(OBS_UNION)     = max_{obs in all_observers} acc(obs)
bal_acc(OBS_UNION) = max_{obs in all_observers} bal_acc(obs)
```

Let `gap_raw(obs) = acc(obs) - acc(OBS_MAJ)` and `gap_bal(obs) = bal_acc(obs) - bal_acc(OBS_MAJ)`.

- If `t_pre_units` has `< 2` distinct label classes (or is empty), mark `h3_status = "VACUOUS_ONE_CLASS"` (never silently counted as a strong pass; blocks `PASS` → `INCONCLUSIVE`).
- If `gap_raw(OBS_QOLD) > h3_max_gap_over_maj` OR `gap_bal(OBS_QOLD) > h3_max_gap_over_maj`: **`QOld` leaks at `t_pre`** → **`LEAKING_QOLD_OR_NC_FAILED`** (`QOLD_LEAKS_AT_T_PRE`).
- Else if `gap_raw(OBS_UNION) > h3_max_gap_over_maj` OR `gap_bal(OBS_UNION) > h3_max_gap_over_maj`: **hidden Reading-B separation detected at `t_pre` while `QOld` is blind** → **`LEAKING_QOLD_OR_NC_FAILED`** (`NC3_HIDDEN_READING_B_AT_T_PRE`).
- Else (`t_pre` non-vacuous and both `OBS_QOLD` and `OBS_UNION` within `h3_max_gap_over_maj`, default `1/8`): `h3_pass = true` (`PASS_NON_VACUOUS`).

### 5.2 `NC1` — Non-Innovation Control (Must Be Able to Fail)

Fixes LTEE v1 `RESULTS.md` §5.1 #3 (where all `88` control clones were hardcoded to `0` so `NC1` could never raise an alarm).

- If `nc1_controls` is empty or contains only `1` label class: mark `nc1_status = "VACUOUS_SINGLE_CLASS"` (honestly recorded as untested; blocks `PASS` → `INCONCLUSIVE`).
- When non-vacuous (`>= 2` classes present), run `OBS_MAJ`, `OBS_QOLD`, and `OBS_QNEW` and compute exact McNemar p-value (`OBS_QNEW` vs `OBS_QOLD`). A false alarm fires if:
  `p_mcnemar <= h2_alpha AND acc(OBS_QNEW) > acc(OBS_MAJ) AND acc(OBS_QNEW) > acc(OBS_QOLD)`.
- False alarm → **`LEAKING_QOLD_OR_NC_FAILED`** (`NC1_FALSE_ALARM`).

### 5.3 `NC2` — Exact Stratified Label Permutation Control

Integrated directly with `H2` (§7.2): exact integer permutation null mean and exact `Fraction` p-value with zero Monte Carlo randomness.

### 5.4 `NC3_QOLD_HIDDEN_READING_B` — Two-Part Blindness + Hidden-Trap Guard

Fixes LTEE v1 `RESULTS.md` §5 #2 (`run_ltee_route_a.py:710`), where `OBS_QOLD` already achieved `1/1` on Population ID so a `QOld`-hidden Reading-B trap was never tested.

Enforces **both** conditions:
1. **Strict `OBS_QOLD` blindness**:
   - On `t_pre_units` (when non-vacuous): `gap_raw(OBS_QOLD) <= h3_max_gap_over_maj` AND `gap_bal(OBS_QOLD) <= h3_max_gap_over_maj`.
   - On `nc3_sentinel_units` (when supplied and non-vacuous — a known pre-existing latent trap constructed to be hidden from `QOld`): `gap_raw(OBS_QOLD) <= h3_max_gap_over_maj` AND `gap_bal(OBS_QOLD) <= h3_max_gap_over_maj`. If `OBS_QOLD` leaks on the sentinel trap (e.g., LTEE's `1/1` population-level fitness leak) → **`LEAKING_QOLD_OR_NC_FAILED`** (`NC3_SENTINEL_QOLD_LEAKS`).
2. **Hidden Reading-B trap detection**:
   - On `t_pre_units`: rejects when `QOld` is blind yet `OBS_UNION` separates outcomes (`NC3_HIDDEN_READING_B_AT_T_PRE`).
   - On `nc3_sentinel_units`: verifies that `OBS_UNION` **does** catch the `QOld`-blind latent trap **strictly above `OBS_QOLD`** (`(gap_raw(OBS_UNION) > h3_max_gap_over_maj OR gap_bal(OBS_UNION) > h3_max_gap_over_maj) AND (acc(OBS_UNION) > acc(OBS_QOLD) OR bal_acc(OBS_UNION) > bal_acc(OBS_QOLD))`). Failure to catch the trap → **`LEAKING_QOLD_OR_NC_FAILED`** (`NC3_SENTINEL_TRAP_MISSED`).
   - Missing or single-class `nc3_sentinel_units` marks `nc3_sentinel_status = "VACUOUS_OR_MISSING"` (blocks `PASS` → `INCONCLUSIVE`).

---

## 6. Mandatory Exact Power-Feasibility Pre-Check

Fixes LTEE v1 `RESULTS.md` §5.1 #2 (where `12` clones had exact one-sided McNemar power `5583/10000 < 4/5` at `p_alt = 4/5`, and strictly pre-`31.5k` `8` clones had only `N_perm = 18` permutations so `1/18 > 1/20` was mathematically unattainable under *any* labelling).

Evaluated strictly from design sizes (`n_eval_units`, stratum sizes `(|s|, k_s)`, pair denominators `(n_a, n_b)`), **never** from `qNew`'s realized agreement with `QOld` (so a well-powered null study correctly routes to `DEFEATED`, not `INSUFFICIENT_POWER`).

Let `h2_alpha` (default `1/20`), `h1_pair_alpha` (default `1/20`), `mcnemar_sided` (default `"two"`), `fisher_sided` (default `"two"`), `alt_prob` (default `4/5`), `min_power` (default `4/5`), `max_direct_perm_enum` (default `50000`), `max_dp_work` (default `500000`).

1. **McNemar minimum achievable p-value** on `m = n_eval_units`:
   - One-sided: `min_p_mcn(m) = 1 / 2^m` (`1/1` if `m == 0`).
   - Two-sided: `min_p_mcn(m) = min(1, 2 / 2^m)` (`1/1` if `m == 0`).
   - Fails if `min_p_mcn(n_eval_units) > h2_alpha`.
2. **Exact McNemar statistical power** at rational `p_alt = u/v` on `m = n_eval_units`:
   ```
   power(m, p_alt, alpha) = sum_{b in 0..m : p_mcn(b, m - b) <= alpha} C(m, b) * p_alt^b * (1 - p_alt)^(m - b)
   ```
   - Fails if `power(n_eval_units, alt_prob, h2_alpha) < min_power`.
   - Exact reduced values at `alpha = 1/20`, `p_alt = 4/5` (with rounded 4-decimal readouts shown only as `≈` summaries):
     - `m = 12`: one-sided `27262976/48828125` (≈ `0.5583`), two-sided `27263197/48828125` (≈ `0.5584`; both `< 4/5`, **fails**).
     - `m = 20`: one-sided `76695231004672/95367431640625` (≈ `0.8042`), two-sided `76695248197169/95367431640625` (≈ `0.8042`; both `>= 4/5`, passes).
     - `m = 30`: one-sided `181493115548914941952/186264514923095703125` (≈ `0.9744`), two-sided `174886147713084210773/186264514923095703125` (≈ `0.9389`; both `>= 4/5`, passes).
3. **Exact stratified permutation space floor**:
   - `N_perm = prod_s C(|s|, n_pos_s)`.
   - Fails if `Fraction(1, N_perm) > h2_alpha` (catches LTEE pre-`31.5k` where `N_perm = 3*3*2 = 18`, `1/18 > 1/20`).
4. **Exact `H1` pair denominator feasibility** (only when denominators exist AND colliding discordant pairs exist in `>= min_mixed_strata` strata; if fewer than `min_mixed_strata` strata have colliding discordant pairs at all, `H1` simply fails cleanly):
   - For a colliding pair with denominators `(n_a, n_b)`, the maximally separated Fisher exact p-value is achieved at `(n_a, 0)` vs `(0, n_b)` (`K = n_a`, `N = n_a + n_b`):
     - One-sided: `1 / C(N, n_a)`.
     - Two-sided: `sum_{x : P(X = x) <= 1 / C(N, n_a)} P(X = x)` (e.g., `n_a = n_b = 2`: `1/3 > 1/20`; `n_a = n_b = 3`: `1/10 > 1/20`; `n_a = n_b = 4`: `1/35 <= 1/20`).
   - Fails if fewer than `min_mixed_strata` strata contain at least `min_h1_colliding_pairs_per_stratum` colliding discordant pairs whose `min_p_fisher(n_a, n_b) <= h1_pair_alpha`.
5. **Exact enumeration budget** (zero Monte Carlo):
   - If `N_perm <= max_direct_perm_enum`, direct `itertools.combinations` enumeration runs (when `perm_mode` allows).
   - Otherwise, if `perm_mode == "direct_only"` OR the exact per-stratum integer hypergeometric DP work exceeds `max_dp_work`, returns **`INSUFFICIENT_POWER`** (`EXACT_ENUMERATION_CAP_EXCEEDED`).

---

## 7. Primary Hypothesis Tests (`H1` & `H2`)

### 7.1 `H1` — `Ker(QOld)` Colliding Discordant Pairs & Exact Rate-Difference Test

Fixes LTEE v1 `RESULTS.md` §5 #1 (unexecuted `else` branch in `run_ltee_route_a.py:1044-1065`).

Within each mixed stratum `s`:
1. Group units by exact `canonical(qold(u))`.
2. Enumerate every unordered pair `{a, b}` in the same `QOld` equivalence class with `label(a) != label(b)` (`Ker(QOld)` colliding discordant pairs).
3. When rate denominators `(k_a, n_a)` and `(k_b, n_b)` are present:
   - Exact rate difference: `delta = |Fraction(k_a, n_a) - Fraction(k_b, n_b)|`.
   - Exact hypergeometric probability (`N = n_a + n_b`, `K = k_a + k_b`):
     `P(X = x) = Fraction(C(n_a, x) * C(n_b, K - x), C(N, K))`.
   - Exact **Fisher's exact test** p-value:
     - Two-sided: `sum_{x : P(X = x) <= P(X = k_a)} P(X = x)` (clamped to `1/1`).
     - One-sided (fixed pre-specified upper tail for `H1: rate_pos > rate_neg`): `sum_{x >= k_a} P(X = x)` (never switches tails based on the observed direction; use `"two"`, the default, for direction-agnostic testing).
   - Pair qualifies as a **rate-separated `H1` witness** iff `delta >= h1_min_rate_diff` (default `1/4`) AND `p_fisher <= h1_pair_alpha` (default `1/20`).
   - Also reports the **stratum-level pooled Fisher exact test** comparing aggregated `(sum k_pos, sum n_pos)` vs `(sum k_neg, sum n_neg)` over all units participating in `Ker(QOld)` colliding discordant pairs (strictly diagnostic/audit summary alongside pair counts).
4. `h1_pass` iff at least `min_mixed_strata` strata each have at least `min_h1_colliding_pairs_per_stratum` (default `5`) qualifying colliding discordant pairs (rate-separated when denominators are supplied; binary-discordant only if `require_rate_denominators = false`).

### 7.2 `H2` — Exact McNemar & Exact Stratified Permutation

1. **Exact McNemar Test** (`OBS_QNEW` vs `OBS_QOLD` pooled over all units in `main_strata`):
   - `b` = count of units where `pred_qnew == label` and `pred_qold != label`.
   - `c` = count of units where `pred_qnew != label` and `pred_qold == label`.
   - `m = b + c`. If `m == 0`, `p = 1/1`.
   - One-sided (`b` favoring `qNew`): `Fraction(sum_{i=b..m} C(m, i), 2^m)`.
   - Two-sided: `min(1/1, Fraction(2 * sum_{i=max(b,c)..m} C(m, i), 2^m))`.
2. **Exact Stratified Permutation Test** (`pred_qnew` fixed within stratum):
   - Within each stratum `s` of size `|s|` with `k_s` true positives and `p1_s` predicted positives (`p0_s = |s| - p1_s`), permuting labels uniformly over all `C(|s|, k_s)` assignments yields exact hypergeometric count distribution for `a = #{i : y_i == 1 and pred_qnew_i == 1}`:
     - multiplicity `w_s(a) = C(p1_s, a) * C(p0_s, k_s - a)`,
     - correct predictions `c_s(a) = 2 * a + p0_s - k_s`.
   - Convolving `w_s` across all strata in exact Python integers gives the **mathematically identical** distribution to enumerating all `N_perm = prod_s C(|s|, k_s)` label assignments.
   - When `N_perm <= max_direct_perm_enum` and `perm_mode != "exact_dp"`, the evaluator runs direct `itertools.combinations` enumeration (explicitly cross-checked against DP in `test_evaluator.py`).
   - Exact upper-tail p-value: `p_perm = Fraction(sum_{c >= c_obs} count[c], N_perm)`.
   - Exact null mean accuracy: `Fraction(sum_c c * count[c], N_perm * n_eval_units)`.
   - **Adaptive-observer caveat**: this fixed-prediction conditional exact permutation (equivalent to an exact stratified hypergeometric / Cochran-Mantel-Haenszel test) does **not** re-fit an adaptive classifier (like LOO 1-NN) inside each permutation. Domain-specific runners using adaptive classifiers must implement exact re-fitting enumeration capped at `max_direct_perm_enum`.
3. `h2_pass` iff `p_mcnemar <= h2_alpha AND p_perm <= h2_alpha AND acc(OBS_QNEW) > acc(OBS_MAJ) AND acc(OBS_QNEW) > acc(OBS_QOLD)`.

---

## 8. Explicit Routing Precedence Table

Evaluated strictly top-to-bottom; the first matching rule determines `verdict`:

| Priority | Verdict | `manifest_overall_verdict` | Condition |
|---:|---|---|---|
| 1 | **`SCHEMA_INVALID`** | `INCONCLUSIVE` | Invalid JSON, float/NaN/Inf literal, missing/invalid fields, duplicate `unit_id`, bad rational/track/thresholds, or inconsistent `(k, n)`. |
| 2 | **`SUPPLY_LIMITED`** | `INCONCLUSIVE` | Any hard-fail supply gate `S1`–`S4` fails. |
| 3 | **`REFINEMENT_VIOLATED`** | `INCONCLUSIVE` | Any pair `(a, b)` violates `qNew ⊇ QOld` (`qold(a) != qold(b)` yet `qnew(a) == qnew(b)`). |
| 4 | **`LEAKING_QOLD_OR_NC_FAILED`** | `DEFEATED` | `QOld` leaks at `t_pre`, OR `OBS_UNION` catches a hidden Reading-B separation at `t_pre`, OR `NC3` sentinel `QOld` leaks / sentinel trap is missed by `OBS_UNION`, OR `NC1` raises a false alarm. |
| 5 | **`INSUFFICIENT_POWER`** | `INCONCLUSIVE` | Exact McNemar `min_p > h2_alpha`, OR exact McNemar power at `alt_prob < min_power`, OR `1 / N_perm > h2_alpha`, OR `H1` denominator `min_p_fisher > h1_pair_alpha` leaves `< min_mixed_strata` feasible strata, OR exact enumeration budget exceeded. |
| 6a | **`DEFEATED`** | `DEFEATED` | Well-powered, valid `qNew ⊇ QOld`, blind `QOld`, controls clean, yet `H2` fails. |
| 6b | **`MIXED`** | `MIXED` | `H2` passes, yet `H1` fails. |
| 6c | **`INCONCLUSIVE`** | `INCONCLUSIVE` | `H1` and `H2` pass, yet `H3` (`t_pre`), `NC1`, or `NC3` sentinel is vacuous or missing (cannot certify `PASS` on untested controls). |
| 6d | **`PASS`** | `PASS` | `S1`–`S4`, `qNew ⊇ QOld`, exact power check, `H1`, `H2`, non-vacuous `H3`, non-vacuous clean `NC1`, and non-vacuous `NC3` sentinel guard all pass. |

*(Regardless of harness verdict on synthetic inputs, the benchmark's own `status.json` remains `WEI` until real frozen external data are evaluated.)*

---

## 9. Post-Freeze Execution & Amendment Rules

1. Run `python3 -B -O empirical/external/q14-prospective-qold-benchmark-v2/evaluator.py --check-freeze` before every evaluation; abort on non-zero exit.
2. Any change to `PROTOCOL.md`, `evaluator.py`, or `test_evaluator.py` invalidates `FREEZE-SPEC.json` and requires a new versioned directory (e.g., `v3`) before touching external outcomes.
3. Optional OSF public pre-registration is an **external publication** requiring Ren's explicit authorization (`AGENTS.md` §7) and has **NOT** been performed.
