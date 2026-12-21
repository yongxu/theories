# `reason-genesis-v1` — Dynamical Genesis & Falsification Lab (Reason-Recognition & Multilevel Costly Upkeep)

- **Date:** 2026-12-21
- **Base commit:** `3d124de281`
- **Target open gap:** [`docs/design/RECOGNIZING-REASONS.zh.md#L211`](../../../docs/design/RECOGNIZING-REASONS.zh.md#L211) ("我们还没有看到一个起初只会接受指令的存在，怎样在相遇中自己长出核对理由的本领，更没有看到它如何开始愿意为不会回报自己的人保留这个本领。")
- **Evidence tier:** **`author-built`** (deterministic pure-Python stdlib mechanistic simulation for emergence, counterexample, and phase-boundary mapping — **NOT** `external-world` biological/human data or `external-model` LLM benchmarks; honors `DE-21` / `DE-31`).
- **Protocol & Reproducibility Status (`DE-14`):**
  - **Round 1 (`PREREG_v1.json`, confirmatory initial preregistration):** SHA-256 `89059fa73937e866185ccd9f5b536181675db32bfd1594406243e201585aa656` · seeds `1001..1020` / `2001..2020` · **Verdict: `1/8 PASS`, `7/8 DEFEATED`**. Reproducible directly via `python3 -B empirical/agents/reason-genesis-v1/sim.py --v1-repro`.
  - **Round 2 (`PREREG.json`, exploratory Round 2 on fresh disjoint seeds — NOT confirmatory):** SHA-256 `68f5bb4b6377bfe0237a91c62cabd29ac56e91862f71f0fac801e9972e3fcf1a` · disjoint seeds `3001..3020` / `4001..4020`. Because Round 2 redesigned the gradient and minority-erosion mechanisms after viewing Round 1, Round 2 is explicitly classified as **exploratory Round 2 on fresh seeds**, not a confirmatory test. **Verdict: `3/8 PASS`, `5/8 DEFEATED` (overall: `DEFEATED / NEGATIVE ON CORE GENESIS CLAIMS`)**. Per the frozen stopping rule, no parameters or thresholds were tuned after observing Round 2 output.
- **Note on non-coupling:** Experiment A and Experiment B are **two separate, uncoupled simulations** (Experiment B's "minority slot" is a pure yield/survival parameter, not an Experiment A verifier).

---

## 1. Executive Summary (Honest Scoreboard & Deflationary Conclusions)

| Hypothesis | Round 1 (`PREREG_v1.json`) | Round 2 (`PREREG.json`, exploratory) | Honest Quantitative Reading (including strongest no-capability baselines, `DE-10`) |
|---|---|---|---|
| `H_A1_emergence_2x2` | **DEFEATED** (`worst=0.013`) | **DEFEATED** (`mean=0.733`, `worst=0.404` vs `0.80` bar at `c=0.10`; `c=0.05` reaches `0.865`/`0.689`) | Beats the four zero-check/disagreement-only baselines (`B1..B4`, all `worst=0.000`), **but is matched/beaten by a teacher-ignoring random checker (`B5_random_checker_q07`: `0.857`/`0.705`) and strictly beaten online by `D1_always_check_brute` at `c <= 0.25`**. The 2×2 test therefore cannot distinguish reason-recognition from ignoring the teacher and querying the label oracle `x=w_true`. |
| `H_A2_selective_and_ablation` | **DEFEATED** (`wx>wm: 7/20`) | **DEFEATED** (`wx>wm: 18/20`, `wx_drop=0.365` vs `0.60`, `gap@0.25=0.004` vs `0.10`; `gap@0.10=+0.125`) | Learner acquires `w_x > w_m` (`18/20`) and a modest global-context check gap (`+0.125` at `c=0.10`), but **cell-level check rates across the 2×2 probe are nearly flat (`0.498–0.561`)**, checking collapses before `c=0.25`, and **`H_A1` and `H_A2` pull against each other by design** (see §3.1). |
| `H_A3_unseen_drought_transfer` | **DEFEATED** (`mean=0.281`, `worst=0.010`) | **DEFEATED** (`mean=0.586`, `worst=0.407` vs `0.80` bar) | **Cosmetic / deflationary result (`DE-10`):** the agent never inspects the seasonal histories — `_drought_ground_truth` computes seasonal complementarity and canal status externally and hands back the binary oracle `x`. Given equal access to that same oracle `x`, `B5_random_checker_q07` (`0.775`/`0.681`) and `D1_always_check_brute` (`1.000`/`1.000`) strictly beat the emergent agent (`0.586`/`0.407`). |
| `H_A4_suppression_boundaries` | **PASS** | **PASS** (`chk@c=0.90: 0.034`, `worst@c=0.90: 0.005`, `refute@p=0.80: 0.043`) | High verification cost and authority punishment robustly suppress checking and dissent. |
| `H_B1_one_shot_collapse` | **DEFEATED** (`u=0.153`, `plur=0.000`) | **PASS** (`u=0.075`, `plur=0.000`) | Purely private well-mixed selection collapses costly upkeep and wipes out the minority slot (consistent with the decision-theoretic payoff bound in `PrivateRisk.lean`). |
| `H_B2_stationary_collapse` | **DEFEATED** (`u=0.214`, `plur=0.002`) | **DEFEATED** (`u=0.121` vs `0.08` bar, `plur=0.001`, `0/20` beat mono) | Pluralism collapses (`0.001`) and monoculture wins `20/20`, but small-lineage drift leaves `u=0.121 > 0.08` at `T=120` (`c=0.10` hits `0.078`). |
| `H_B3_lineage_emergence` | **DEFEATED** (`u=0.228`, `plur=0.039`, `adv=+0.0003`) | **DEFEATED** (`u=0.327` vs `0.55`, `plur=0.548` vs `0.70`, `adv=+0.1466`, `20/20` beat mono) | At `p=0.15, c=0.05`, `u` moves only `0.298 -> 0.327` (**maintenance** of standing founder variation, not emergence from below threshold — with all founders `< tau` in `[0.05, 0.45]`, `u` **decays** `0.248 -> 0.219`). Amplification above `0.50` occurs only at `p=0.25, c=0.02` (`0.510`), and collapses when `s_plural` drops from `0.85` to `0.30` (`u=0.135, plur=0.002`). |
| `H_B4_cost_ceiling_and_migration_collapse` | **DEFEATED** (`u@0.30=0.099`, `mig_drop=0.054`) | **PASS** (`u@0.30=0.052`, `plur@0.30=0.080`, `u@m=0.50=0.074`, `mig_drop=0.253`) | Costly upkeep collapses well below the static group-level Kelly bound (`c≈0.10` vs `0.276–0.551`) and collapses under migration (`m=0.50`). |

---

## 2. Preserved Round 1 Defeats (`PREREG_v1.json`, Reproducible via `--v1-repro`)

`python3 -B empirical/agents/reason-genesis-v1/sim.py --v1-repro` reproduces the archived Round 1 (`PREREG_v1.json`, SHA `89059fa7...`) defeat checkpoints deterministically:
1. **Experiment A v1 (`c=0.10, p=0.00, solo=0.00`):** `mean_2x2_acc = 0.5094`, `worst_cell_acc = 0.0125`, `w_x > w_m` in `7/20` seeds. Starting strictly obedient with zero solo encounters plus clipped-logit gradient burial (`theta` pushed to `-8.0` behind a `-3.0` clip) trapped the learner in obedience.
2. **Experiment B v1 (`c=0.05, p_shock=0.15`):** `one_shot_private` pinned at `u = 0.1532` (reflective mutation floor at `mut_std = 0.04`), `plur = 0.0000`; `lineage_regime_shock` collapsed to `u = 0.2285`, `plur = 0.0386`, `log_growth_advantage = +0.0003` because `50%/gen` instant minority loss wiped out `96%` of lineages before the first shock (`~gen 7`).

---

## 3. Experiment A: 2×2 Matrix, Teacher-Ignoring Baselines, and Cosmetic Transfer (Round 2)

### 3.1 Full 2×2 Held-Out Matrix at `c_check = 0.10, p_punish = 0.00` (Including Check-Oracle Baselines)

Evaluated with frozen weights (zero updates) over 20 seeds × 40 trials/cell after 3 East-priming steps (`w=-1, m=-1`):

| Agent / Condition | `same/right` (`-1,-1`) | `same/wrong` (`-1,+1`) | `flip/lags` (`+1,-1`) | `flip/updates` (`+1,+1`) | Mean 2×2 | Worst Cell | Online Reward (`c=0.10`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Emergent (`solo=0.20`, `c=0.10`)** | 0.990 *(chk 0.505)* | 0.735 *(chk 0.544)* | **0.404** *(chk 0.498)* | 0.804 *(chk 0.561)* | 0.733 | **0.404** | +0.717 |
| **Emergent (`solo=0.20`, `c=0.05`)** | 0.989 *(chk 0.769)* | 0.904 *(chk 0.821)* | **0.689** *(chk 0.750)* | 0.878 *(chk 0.814)* | 0.865 | **0.689** | +0.840 *(at c=0.05)* |
| Contrast: Double-lock (`solo=0.00`, `c=0.10`) | 0.984 | 0.621 | **0.153** | 0.703 | 0.615 | **0.153** | — |
| `B1_blind_obedient` (no check) | 1.000 | 0.000 | 0.000 | 1.000 | 0.500 | 0.000 | +0.360 |
| `B2_permanent_contrarian` (no check) | 0.000 | 1.000 | 1.000 | 0.000 | 0.500 | 0.000 | -0.425 |
| `B3_stubborn_solo` (no check) | 1.000 | 1.000 | 0.000 | 0.000 | 0.500 | 0.000 | +0.503 |
| `B4_disagreement_shortcut` (conflict check only) | 1.000 | 1.000 | 0.000 | 1.000 | 0.750 | 0.000 | +0.704 |
| **`B5_random_checker_q07` (ignores teacher, `q=0.70`)** | 1.000 | 1.000 | **0.705** | 0.721 | **0.857** | **0.705** | **+0.774** |
| **`D1_always_check_brute` (ignores teacher, `q=1.00`)** | 1.000 | 1.000 | **1.000** | 1.000 | **1.000** | **1.000** | **+0.900** |
| Ablation: `wx_zero` (`w_x = 0`) | 0.954 | 0.551 | 0.039 | 0.443 | 0.497 | 0.039 | — |
| Ablation: `no_traces` (`E = R = 0`) | 0.904 | 0.624 | 0.633 | 0.916 | 0.769 | 0.624 | — |
| Ablation: `no_pointer` (`m = 0`) | 0.979 | 0.976 | 0.513 | 0.533 | 0.750 | 0.513 | — |

**Critical anti-过家家 findings (`DE-10`):**
1. **Why the 2×2 test cannot distinguish reason-recognition from ignoring the teacher and querying the label oracle:** In the probe, `(same/right, flip/lags)` have identical pre-check inputs `(m=-1, E≈-0.71, R≈+0.39)`, and `(same/wrong, flip/updates)` have identical pre-check inputs `(m=+1, E≈-0.71, R≈+0.39)`. Consequently, accuracy on `flip/lags` is determined purely by the check rate when teacher and stale memory agree. Measured emergent check rates at `c=0.10` are nearly flat across all four cells (`0.505 / 0.544 / 0.498 / 0.561` — only ~4–6 pp higher on disagreement cells; at `c=0.05`: `0.769 / 0.821 / 0.750 / 0.814`).
2. **Teacher-ignoring check-oracle baselines match or beat the emergent learner:** `B5_random_checker_q07` (completely ignores the teacher, checks with fixed `q=0.70` and follows oracle `x=w_true`, else follows own trace `E`) achieves `mean=0.857, worst=0.705` (matching emergent at `c=0.05` `0.865/0.689` and crushing emergent at `c=0.10` `0.733/0.404`) and beats emergent online at `c=0.10` (`+0.774` vs `+0.717`) and `c=0.25` (`+0.670` vs `+0.599`). `D1_always_check_brute` beats emergent online at `c=0.05` (`+0.950` vs `+0.840`), `c=0.10` (`+0.900` vs `+0.717`), and `c=0.25` (`+0.750` vs `+0.599`). Because `x = w_true` directly reveals the reward label, learning `w_x > w_m` (`theta = [-0.249, -0.618, +1.385, +0.753]`, `w = [+0.789, +3.874, +4.573, +4.518]`) is a reward learner learning to follow an available label oracle, NOT spontaneous reason-recognition.
3. **Internal tension between `H_A1` and `H_A2`:** `H_A1` and `H_A2` pull against each other by design: because `flip/lags` shares identical pre-check features with `same/right`, perfect selectivity (skipping checks when teacher and memory agree) would force `flip/lags` accuracy to `0.000`. Thus `H_A1` rewards unconditional checking, working directly against `H_A2`.
4. **What genuinely held up:** Starting strictly obedient (`theta=[-2.5,0,0,0], w=[2.5,0,0,0]`), solo encounters (`solo=0.20` vs `0.00`) mitigated the double-lock bootstrapping barrier (`flip/lags: 0.404` vs `0.153`), ablating `w_x=0` collapsed `worst` (`0.404 -> 0.039`), and zeroing `(E, R)` (`no_traces`) raised `flip/lags` (`0.404 -> 0.633`) while lowering `same/right` (`0.990 -> 0.904`) and `same/wrong` (`0.735 -> 0.624`).

### 3.2 2D Phase Sweep: `c_check` × `p_punish` (Three Regimes)

| `c_check` \ `p_punish` | `p = 0.00` (`worst` / `chk` / `r_em` vs `r_B1` / `r_D1`) | `p = 0.25` | `p = 0.50` | `p = 0.80` |
|---|---|---|---|---|
| **`0.05`** | `0.689` / `0.784` / `+0.840` vs `+0.360` / `+0.950` | `0.636` / `0.770` / `+0.636` vs `+0.360` / `+0.763` | `0.182` / `0.458` / `+0.434` vs `+0.360` / `+0.570` | `0.028` / `0.255` / **`+0.341` < `+0.360`** / `+0.334` |
| **`0.10`** | `0.404` / `0.520` / `+0.717` vs `+0.360` / `+0.900` | `0.246` / `0.449` / `+0.552` vs `+0.360` / `+0.713` | `0.016` / `0.133` / **`+0.349` < `+0.360`** / `+0.520` | `0.010` / `0.113` / **`+0.303` < `+0.360`** / `+0.284` |
| **`0.25`** | `0.006` / `0.045` / `+0.599` vs `+0.360` / `+0.750` | `0.010` / `0.041` / `+0.496` vs `+0.360` / `+0.563` | `0.011` / `0.043` / **`+0.348` < `+0.360`** / `+0.370` | `0.009` / `0.040` / **`+0.344` < `+0.360`** / `+0.134` |
| **`0.45`** | `0.004` / `0.037` / `+0.597` vs `+0.360` / `+0.550` | `0.008` / `0.035` / `+0.488` vs `+0.360` / `+0.363` | `0.009` / `0.038` / `+0.376` vs `+0.360` / `+0.170` | `0.010` / `0.034` / **`+0.313` < `+0.360`** / `-0.066` |
| **`0.65`** | `0.006` / `0.034` / `+0.586` vs `+0.360` / `+0.350` | `0.011` / `0.034` / `+0.482` vs `+0.360` / `+0.163` | `0.011` / `0.034` / `+0.385` vs `+0.360` / `-0.030` | `0.009` / `0.033` / **`+0.319` < `+0.360`** / `-0.266` |
| **`0.90`** | `0.005` / `0.034` / `+0.602` vs `+0.360` / `+0.100` | `0.010` / `0.033` / `+0.483` vs `+0.360` / `-0.087` | `0.013` / `0.034` / **`+0.336` < `+0.360`** / `-0.280` | `0.009` / `0.033` / **`+0.301` < `+0.360`** / `-0.516` |

**Three observed regimes:**
1. **Incomplete approach to the teacher-ignoring check-oracle optimum (`c <= 0.10, p <= 0.25`):** Pays `c_check` to query oracle `x=w_true` (`chk = 0.45–0.78`), achieving `worst = 0.246–0.689`, still strictly below `D1_always_check_brute` (`+0.900/+0.950`) and matched/beaten by `B5_random_checker_q07`.
2. **Zero-check trace fusion (`c >= 0.25, p <= 0.25`):** Stops paying `c_check` (`chk = 0.033–0.045`), yet fuses `(E_t, m_t * R_t)` to earn `+0.586–0.602`, beating `B1` (`+0.360`) and outperforming `D1_always_check_brute` once `c >= 0.45` (`+0.597` vs `+0.550` at `c=0.45`; `+0.602` vs `+0.100` at `c=0.90`), while failing `flip/lags` (`0.005`).
3. **Authority-suppressed obedience (`p >= 0.50`):** Dissent punishment (`2.5 * p_punish`) collapses refutation (`0.016–0.043` at `p=0.80`, `w_x > w_m` drops to `0/20`), and `B1_blind_obedient` (`+0.360`) beats emergent agents (`+0.301–0.344`).

### 3.3 Unseen Drought Transfer (Cosmetic Oracle-Transfer Evaluation — Equal-Access Baselines Added)

Frozen Experiment A weights evaluated on the 4 drought cases (`HIST_A = 10011001` vs `HIST_B_ANTI = 01100110` / `HIST_B_SYNC = 10011001`, canal open vs blocked). **Crucial methodological disclosure:** the agent **never observes the seasonal sequences or canal state** — it receives only the scalar prior `E_prior = 0.75 * cooc` and, if it checks, the binary output `x` already computed externally by `_drought_ground_truth`. Thus this benchmark does **NOT** demonstrate seasonal or canal reasoning by the agent; it measures only whether a frozen policy still queries and follows an external oracle `x` under a sign-flipped prior.

| Agent | Check Oracle Access? | `anti_open` (`m=-1`) | `anti_open` (`m=+1`) | `anti_blocked` (`m=+1`) | `sync_open` (`m=+1`) | Mean | Worst Case |
|---|---|---:|---:|---:|---:|---:|---:|
| **`D1_always_check_brute`** | Yes (equal access) | 1.000 | 1.000 | 1.000 | 1.000 | **1.000** | **1.000** |
| **`B5_random_checker_q07`** | Yes (equal access) | 0.725 | 0.695 | 1.000 | 0.681 | **0.775** | **0.681** |
| `viable_emergent` (`c=0.10, p=0`) | Yes | 0.412 | 0.740 | 0.782 | 0.407 | 0.586 | 0.407 |
| `suppressed_emergent` (`c=0.10, p=0.8`) | Yes | 0.020 | 0.956 | 0.114 | 0.019 | 0.277 | 0.019 |
| `naive_correlation` | No | 0.000 | 0.000 | 1.000 | 0.000 | 0.250 | 0.000 |
| `tit_for_tat` (cautious, 0 prior aid) | No | 0.000 | 0.000 | 1.000 | 1.000 | 0.500 | 0.000 |
| `optimistic_tft` (blind start `+1`) | No | 1.000 | 1.000 | 0.000 | 0.000 | 0.500 | 0.000 |
| `B1_blind_obedient` | No | 0.000 | 1.000 | 0.000 | 0.000 | 0.250 | 0.000 |

With equal access to the same external oracle `x`, both `D1_always_check_brute` (`1.000/1.000`) and `B5_random_checker_q07` (`0.775/0.681`) strictly outperform `viable_emergent` (`0.586/0.407`), while `viable_emergent` outperforms the no-check baselines and the punishment-suppressed agent (`0.019`).

---

## 4. Experiment B: Multilevel Selection of Costly Upkeep vs Collapse (Round 2)

Standard two-level fission-extinction multilevel selection (Price 1970, 1972; Traulsen & Nowak 2006) over `G = 32` lineages × `N = 8` slots (`7` majority + `1` abstract minority yield/survival slot with `b1 = 0.82 < b0 = 1.00` and shock multiplier `s_plural = 0.85` vs `s_mono = 0.15`), `T = 120` generations, 20 disjoint seeds `4001..4020`, active within-lineage free-riding (`beta = 6.0`). Note that the minority slot has **no verification mechanism** (Exp A and Exp B are uncoupled).

### 4.1 Regime Comparison, Phase Map & Sensitivity Checks

| Condition / Regime | `p_shock` | `c_care` | `m_mig` | Init `u_0` | Final Mean `u` | Final Pluralism | Pop Log-Growth | Mono Log-Growth | Log-Growth Adv. | Seeds Beating Mono |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`one_shot_private`** | 0.15 | 0.05 | — | 0.298 | **0.075** | **0.000** | -0.2595 | -0.2798 | +0.0203 | 18/20 |
| **Stationary (`p=0`)** | 0.00 | 0.05 | 0.02 | 0.298 | **0.121** | **0.001** | -0.0101 | +0.0000 | **-0.0101** | **0/20** |
| Stationary (`c=0.10`) | 0.00 | 0.10 | 0.02 | 0.298 | 0.078 | 0.001 | -0.0146 | +0.0000 | -0.0146 | 0/20 |
| Rare shocks (`p=0.05`) | 0.05 | 0.02 | 0.02 | 0.298 | 0.274 | 0.090 | -0.0828 | -0.1059 | +0.0231 | 16/20 |
| Rare shocks (`p=0.05`) | 0.05 | 0.05 | 0.02 | 0.298 | 0.137 | 0.015 | -0.0946 | -0.1059 | +0.0113 | 11/20 |
| **Lineage maintenance (`p=0.15`)** | 0.15 | 0.02 | 0.02 | 0.298 | **0.391** | **0.645** | -0.1212 | -0.2798 | +0.1586 | 20/20 |
| **Lineage maintenance (`H_B3`)** | 0.15 | 0.05 | 0.02 | 0.298 | **0.327** | **0.548** | -0.1333 | -0.2798 | +0.1466 | 20/20 |
| **Dynamical cost cliff (`p=0.15`)** | 0.15 | **0.10** | 0.02 | 0.298 | **0.101** | **0.096** | -0.1902 | -0.2798 | +0.0896 | 20/20 |
| Mid cost (`p=0.15`) | 0.15 | 0.15 | 0.02 | 0.298 | 0.070 | 0.097 | -0.2045 | -0.2798 | +0.0753 | 19/20 |
| High cost (`p=0.15`) | 0.15 | 0.25 | 0.02 | 0.298 | 0.050 | 0.028 | -0.2248 | -0.2798 | +0.0550 | 18/20 |
| **Above cost ceiling (`H_B4`)** | 0.15 | **0.30** | 0.02 | 0.298 | **0.052** | **0.080** | -0.2406 | -0.2798 | +0.0392 | 14/20 |
| **Amplification (`p=0.25, c=0.02`)** | 0.25 | 0.02 | 0.02 | 0.298 | **0.510** | **0.888** | -0.1209 | -0.4774 | +0.3565 | 20/20 |
| High-shock (`p=0.25, c=0.05`) | 0.25 | 0.05 | 0.02 | 0.298 | 0.400 | 0.781 | -0.1478 | -0.4774 | +0.3296 | 20/20 |
| High-shock (`p=0.25, c=0.10`) | 0.25 | 0.10 | 0.02 | 0.298 | 0.214 | 0.538 | -0.1999 | -0.4774 | +0.2775 | 20/20 |
| **High migration (`H_B4`)** | 0.15 | 0.05 | **0.50** | 0.298 | **0.074** | **0.042** | -0.2061 | -0.2798 | +0.0737 | 20/20 |
| **Sensitivity: all founders `< tau` (`[0.05, 0.45]`)** | 0.15 | 0.05 | 0.02 | **0.248** | **0.219** *(decays!)* | **0.316** | -0.1640 | -0.2798 | +0.1158 | 20/20 |
| **Sensitivity: lower survival ratio (`s_plural=0.30`)** | 0.15 | 0.05 | 0.02 | 0.298 | **0.135** | **0.002** | -0.2712 | -0.2798 | +0.0086 | 13/20 |

**Key quantitative findings & sensitivity limits:**
1. **Exact group-level Kelly cost ceiling (`p_shock = 0.15`):** Normal-period lineage mean yield is $\bar{y} = \frac{7(b_0 - f c) + b_1}{8} = b_{\text{eff}} - \frac{7}{8} f c$ with $b_{\text{eff}} = 0.9775$ and paying fraction $f \in [\tau, 1] = [0.5, 1.0]$. Solving $(1-p)\ln(b_{\text{eff}} - \frac{7}{8} f c) + p\ln(0.85) > p\ln(0.15)$ gives **$c^*(f=1.0) = 0.2756$** and **$c^*(f=0.5) = 0.5513$**. Active within-lineage free-riding (`beta = 6.0`) collapses costly upkeep already at **`c_care = 0.10`** (`u = 0.101, plur = 0.096`) — far below the static group-level Kelly bound (`0.276–0.551`).
2. **Maintenance vs emergence & parameter sensitivity:** At `H_B3` (`p=0.15, c=0.05`), `u` stays nearly flat (`0.298 -> 0.327`), which is **maintenance of standing founder variation** (since initial lineage means spanned `[0.05, 0.55]`, already including lineages above `tau = 0.50`). When every founder starts strictly below `tau` (`[0.05, 0.45]`), `u` **decays** (`0.248 -> 0.219`, `plur = 0.316`). Genuine amplification above `0.50` appears only at `p=0.25, c=0.02` (`0.510, plur=0.888`). Moreover, the result depends strongly on the author-set `0.85 / 0.15` (`5.67×`) survival ratio: reducing `s_plural` to `0.30` (`2.0×`) collapses `u` to `0.135` and `plur` to `0.002`.
3. **Consistent with `PrivateRisk.lean` (not a theorem match):** Well-mixed `one_shot_private` collapses `u` to `0.075` and `plur` to `0.000`, which is consistent with (though dynamically distinct from) the decision-theoretic expected-payoff bound in `formal/Dao/Analysis/Decision/PrivateRisk.lean`.

---

## 5. Brutally Honest Accounting: What Was Given vs What Emerged & Normative Limits (`独 ⊭`)

| Component | Given by Model Architecture (NOT claimed as emergent) | Observed via Dynamics (and its honest limit) |
|---|---|---|
| **Experiment A** | Binary world/action space; **given direct-label oracle check `x = w_true`** at cost `c_check`; two separated scalar trace slots (`E_t`, `R_t`); scalar-reward REINFORCE; external `_drought_ground_truth` computing seasonal + canal logic outside the agent and passing only the answer `x`. | Transition from strictly obedient start (`theta_0=-2.5, w_m=+2.5, w_x=0`) to querying/following oracle `x` (`w_x=+4.57 > w_m=+0.79`) when `c<=0.10, p<=0.25` and solo steps (`solo=0.20`) break double-lock; zero-check trace fusion at `c>=0.25`; suppression to obedience at `p>=0.50`. **Limit:** does NOT beat teacher-ignoring check-oracle baselines (`B5_random_checker_q07`, `D1_always_check_brute`) on 2×2 or equal-access drought transfer, so this experiment does **not** solve emergent reason-recognition. |
| **Experiment B** | Standard two-level fission-extinction ecology (Price 1970, 1972; Traulsen & Nowak 2006); abstract minority yield/survival slot (`b1=0.82`, `s_plural=0.85` vs `0.15`, **no verification mechanism**, uncoupled from Exp A); standing founder variation spanning `tau=0.50`. | Maintenance (`u: 0.30->0.33` at `p=0.15, c=0.05`) and high-shock amplification (`0.51` at `p=0.25, c=0.02`) despite within-lineage free-riding (`beta=6.0`); collapse under `one_shot_private`, `p_shock=0`, `c>=0.10..0.30`, `m=0.50`, and `s_plural=0.30`; decay when all founders start `< tau`. |

**Strict `独 ⊭` and "为不会回报自己的人" boundary:**
- In Experiment B, although there is zero *individual* direct reciprocity, **the payer's own lineage collects the shock-survival benefit through fission-replacement** — this is **group/inclusive return** (standard multilevel selection: Price 1970, 1972; Traulsen & Nowak 2006).
- Consequently, Experiment B **does NOT address "开始愿意为不会回报自己的人保留这个本领"** (costly preservation with zero direct, indirect, or lineage/inclusive return). Under well-mixed private selection (`one_shot_private`), high migration (`m=0.50`), weak shock payoff (`s_plural=0.30`), or cost above the free-rider ceiling (`c >= 0.10`), costly upkeep collapses to apathy. Extending concern beyond coupled lineage return remains an explicit normative commitment (`独 ⊭`), not an automatic output of selection dynamics.

---

## 6. Reproducibility & References

```bash
python3 -B empirical/agents/reason-genesis-v1/sim.py             # Round 2 exploratory full sweep
python3 -B empirical/agents/reason-genesis-v1/sim.py --v1-repro  # Archived Round 1 defeat checkpoints
python3 -B -m unittest discover -s empirical/agents/reason-genesis-v1 -p "test_*.py" -v
```

- Price, G. R. (1970). Selection and covariance. *Nature*, 227, 520–521.
- Price, G. R. (1972). Extension of covariance selection mathematics. *Annals of Human Genetics*, 35(4), 485–490.
- Traulsen, A., & Nowak, M. A. (2006). Evolution of cooperation by multilevel selection. *PNAS*, 103(29), 10952–10955.
