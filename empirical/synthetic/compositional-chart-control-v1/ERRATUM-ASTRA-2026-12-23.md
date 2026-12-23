# Erratum: Independent Astra Read-Only Audit of Line-B (`e144fc933a..c2cc2db3de`)

- **Date:** 2026-12-23
- **Source review:** `cx -m astra -e high --fresh --sandboxed` (`gpt-6.3-astra/high`, session `01a2a1c5-eca5-7493-9827-09dd7047d848`, exit `0`, 210 s; recorded on swarm board `#19`)
- **Review verdict:** `FIX-REQUIRED` (no `BLOCKER`; both recorded blind verdicts — `quadtank-closed-loop-v1` **`KILLED`** and `compositional-chart-control-v1` **`MIXED`** — **stand unchanged** with zero retuning and zero held-out reruns)
- **Frozen-file integrity:** Zero SHA-256 locked files (`FREEZE-SPEC.json` targets) and zero `status.json`-pinned `RESULTS.md` files were modified. This erratum narrows interpretation alongside the permanently frozen packages.

---

## 1. MAJOR Findings (4)

### M1. Withdraw `9` "zero-shot hits" as a confirmed zero-shot composition count
- **Locations:** `arms.py:716-728`, `physics.py:587-590`, `RESULTS.md:19`
- **Finding:** `is_zero_shot` fires whenever `self.variant in ("comp", "c1a", "c2b")` commits a previously unseen `(i_p, j_s)` bank-index pair at **any** step in the episode (`(i_p, j_s) not in self.seen_pairs`). It does **not** verify that the event occurs in Phase 3, that the recovered factors match the unseen composition, or that the episode survives.
- **Correction:** `zs_mean = 0.30` (`9` hits across `30` episodes) is **withdrawn** as a confirmed zero-shot composition count. It may only be cited as a count of first-time bank-index-pair commits under the `is_zero_shot` rule.

### M2. Yoked-control effective sample size and CIs are unsupported (`15` reciprocal pairs, not `30` independent blocks)
- **Locations:** `physics.py:432-444`, `runner.py:66-69,118-121`, `stats.py:190-207,219`, `RESULTS.md:131`
- **Finding:** `build_partner_map` assigns `group[(i + shift) % len(group)]` with `shift = max(1, len(group) // 2)`. For `n = 30`, the 30 episodes form **15 reciprocal donor pairs** `(i, i + 15)`, not 30 independent blocks. Assigning singleton blocks (`blocks = [sp.stratum_idx for sp in ep_specs]`) forces `ICC = 0.0` by construction (`if np.any(cluster_sizes > 1)` is `False`) and reports `n_eff = 30.0` / `valid_exchangeable_clusters = True`.
- **Correction:** The reported `ICC = 0.0`, `n_eff = 30.0`, and bootstrap 95% CIs for the yoked contrasts (`C1a_MetaYoked`, `C1b_StructYoked`) are **unsupported** and must not be cited as independent-cluster inference.

### M3. `C1b_StructYoked` is not a "decisive" win; `C1a` Wilcoxon uses normal approximation
- **Locations:** `PROTOCOL.md:70-78`, `stats.py:80-96,257-265`, `runner.py:129-162`, `RESULTS.md:22-25,127-128,142`
- **Finding:**
  - For `C1b_StructYoked` on `zero_shot_composition`, the **Holm-adjusted** p-values are `0.1055` (McNemar) and `0.0256` (Wilcoxon) — **both exceed `0.01`**, so describing `C1b` as a statistically decisive `p < 0.01` win overstates the adjusted evidence.
  - `evaluate_verdict` checks raw `min(p_v, p_m) < 0.01` rather than Holm-adjusted p-values.
  - For `C1a_MetaYoked`, `stats.py:80-96` falls back to `normal_approx_tie_corrected` whenever `n > 25` or ties exist, instead of an exact Wilcoxon tail as stated in the protocol.
- **Correction:** The overall automatic verdict **`MIXED`** stands unchanged (neither `PASS` nor `KILLED`), while "decisive win" phrasing for `C1b` is withdrawn in favor of reporting Holm-adjusted values (`p_McN_Holm = 0.1055`, `p_Wilc_Holm = 0.0256`) and noting `C1a`'s normal approximation.

### M4. `SwitchedContractionViability.lean` Sylvester conditioning bound scope and hardcoded constants
- **Locations:** `formal/Dao/Analysis/Dynamics/SwitchedContractionViability.lean:147-150,164-179,187-212`, `physics.py:257-272`, `PROTOCOL.md:34`
- **Findings:**
  - `sylvesterChartConditioningBound` and `matrixSylvesterConditioningBound` take `hMinSv : σ_min * ‖ΔΦ‖ ≤ ‖L ΔΦ‖` directly as a hypothesis (algebraic division rearrangement, not a derived spectral lower bound).
  - `sylvesterOp` (`ΔΦ ↦ A_obs * ΔΦ - ΔΦ * A`) omits the simulator's input term, leaving a nontrivial kernel under exact conjugacy.
  - `cstrVsQuadTankConditioningRatio` hardcodes `σ_cstr := 15 / 100` (the P0 gate threshold `0.15`, not the measured `0.2116` at `α = 1`) alongside `σ_quad := 28 / 10000` to derive `375 / 7 > 53×`.
- **Correction:** Treat `sylvesterChartConditioningBound` / `matrixSylvesterConditioningBound` as elementary normed-space division lemmas conditioned on `hMinSv`, and treat `cstrVsQuadTankConditioningRatio` strictly as a comparison of supplied external constants (`0.15` P0 gate threshold vs `0.0028`; `DE-30`), not a proof of the simulator's full operator conditioning.

---

## 2. MINOR Notes (Recorded Without Modifying Frozen Files)

- **`DE-37` exposure note (`physics.py:599-616`):** Yoked partner traces carry a `phase_id` field (not consumed by the yoked controllers, but a blanket "zero phase exposure in trace" statement is inaccurate).
- **Lock-list completeness:** `compositional-chart-control-v1/FREEZE-SPEC.json` locks 5 files and omits `test_compositional_chart_control.py` (unlike `quadtank-closed-loop-v1/FREEZE-SPEC.json`, which locks 6 including its test file). `quadtank-closed-loop-v1/runner.py` permits an unfrozen `--params-json` argument (the recorded run used `{}`).
- **Proof-scope notes:** `GaugeAndCompositionalAtlas.lean` §3 is elementary Cartesian list-lookup algebra; `CoupledEndogenousRevision.lean` §5 `cutSelfObsSys` drops all local state retention (1-bit latch), not specifically higher-order self-observation; the fast-switching witness in `SwitchedContractionViability.lean` defines doubling directly.
- **Stage 0 & `status.json` wording drift:** `docs/design/LINE-B-SINGLE-ARROW-STAGE0.zh.md` line 3 still carries the original Stage-0 draft header (`0` lines of Lean / Gate-1/2 code) even though §§6–7 document subsequent merges. `quadtank-closed-loop-v1/RESULTS.md:17` says `status.json` records `KILL`, whereas `quadtank-closed-loop-v1/status.json:16` actually records `"overall_verdict": "KILLED"`.

---

## 3. Unchanged Verdicts & Open Boundaries

- `quadtank-closed-loop-v1`: **`KILLED`** (hard stop honored; Stages B/C/D remain locked; zero `v2` retuning; `DE-15` confirmed; `DE-31: external-standard-physics-sim`, `standing: author-built`).
- `compositional-chart-control-v1`: **`MIXED`** (zero `v2` retuning; zero held-out rerun; `DE-31: external-standard-physics-sim`, `standing: author-built`).
- `docs/LOOP.md` `L11` / `Q14` positive half remains **`open`**.
- `formal/INDEX.md` at `c2cc2db3de` already reports **`88` `nanoda-v3`** (not stale `89`); zero forbidden Lean axioms or tokens.
