# `reason-genesis-v1` — Dynamical Genesis & Falsification of Reason-Recognition and Costly Concern

- **Date:** 2026-12-21
- **Base commit:** `3d124de281`
- **Target open gap:** [`docs/design/RECOGNIZING-REASONS.zh.md#L211`](../../../docs/design/RECOGNIZING-REASONS.zh.md#L211) ("我们还没有看到一个起初只会接受指令的存在，怎样在相遇中自己长出核对理由的本领，更没有看到它如何开始愿意为不会回报自己的人保留这个本领。")
- **Evidence tier:** **`author-built`** (deterministic pure-Python stdlib mechanistic simulation for emergence, counterexample, and phase-boundary mapping — **NOT** `external-world` biological/human data or `external-model` LLM benchmarks; honors `DE-21` / `DE-31`).
- **Frozen preregistrations:**
  - **v1 (initial run, archived untouched):** [`PREREG_v1.json`](PREREG_v1.json) · SHA-256 `89059fa73937e866185ccd9f5b536181675db32bfd1594406243e201585aa656` · **Verdict: `1/8 PASS`, `7/8 DEFEATED`** (preserved verbatim below as the discovery origin of two genuine dynamical barriers).
  - **v2 (mechanism-resolved run on disjoint held-out seeds `3001..3020` and `4001..4020`):** [`PREREG.json`](PREREG.json) · SHA-256 `68f5bb4b6377bfe0237a91c62cabd29ac56e91862f71f0fac801e9972e3fcf1a` · **Verdict: `3/8 PASS`, `5/8 DEFEATED` (overall: `MIXED / PARTIAL DEFEAT`)**. Per the frozen stopping rule (`DE-14`), no parameters or thresholds were tuned after viewing v2 outputs.

---

## 1. Executive Summary (Honest Scoreboard)

| Hypothesis | v1 (`PREREG_v1.json`, seeds `1001..1020`/`2001..2020`) | v2 (`PREREG.json`, disjoint seeds `3001..3020`/`4001..4020`) | Key Quantitative Finding |
|---|---|---|---|
| `H_A1_emergence_2x2` | **DEFEATED** (`worst=0.010`) | **DEFEATED** (`mean=0.733`, `worst=0.404` vs `0.80` bar at `c=0.10`; `c=0.05` reaches `mean=0.865`, `worst=0.689`) | Strictly beats all 4 non-reason baselines (`0.000` worst-cell), yet selective checking leaves the shared-staleness cell (`world_flip_teacher_lags`) below `0.80`. |
| `H_A2_selective_and_ablation` | **DEFEATED** (`wx>wm: 7/20`, `gap=0.000`) | **DEFEATED** (`wx>wm: 18/20`, `wx_drop=0.365` vs `0.60`, `gap@0.25=0.004` vs `0.10`; `gap@0.10=+0.125`) | Learner genuinely acquires `w_x > w_m` (`18/20`), `theta_R < 0`, `theta_D > 0`, and selective gap `+0.125` at `c=0.10`, but `c=0.25` is already past the checking collapse cliff! |
| `H_A3_unseen_drought_transfer` | **DEFEATED** (`mean=0.281`, `worst=0.010`) | **DEFEATED** (`mean=0.586`, `worst=0.407` vs `0.80` bar; all non-reason agents `<= 0.019`) | Zero-retraining frozen weights beat `naive_correlation`, `tit_for_tat`, `B1`, and `suppressed` by `+38.8..40.7 pp` worst-case and refute blocked-canal teachers at `0.782`, yet still fail the `0.80` bar when teacher agrees with wrong prior. |
| `H_A4_suppression_boundaries` | **PASS** | **PASS** (`chk@c=0.90: 0.034`, `worst@c=0.90: 0.005`, `refute@p=0.80: 0.043`) | High check cost and authority punishment sharply suppress verification and refutation. |
| `H_B1_one_shot_collapse` | **DEFEATED** (`u=0.153`, `plur=0.000`) | **PASS** (`u=0.075`, `plur=0.000`) | Purely private one-shot selection collapses costly concern and wipes out minority channels (matches `PrivateRisk.lean`). |
| `H_B2_stationary_collapse` | **DEFEATED** (`u=0.214`, `plur=0.002`) | **DEFEATED** (`u=0.121` vs `0.08` bar, `plur=0.001`, `0/20` beat mono) | Pluralism collapses (`0.001`) and egoism wins `20/20` seeds, but small-lineage drift leaves `u=0.121 > 0.08` at `T=120` (`c=0.10` hits `0.078`). |
| `H_B3_lineage_emergence` | **DEFEATED** (`u=0.228`, `plur=0.039`, `adv=+0.0003`) | **DEFEATED** (`u=0.327` vs `0.55`, `plur=0.548` vs `0.70`, **`adv=+0.1466`, `20/20` beat mono**) | Costly concern & pluralism emerge (`4.4×` one-shot `u`, `0.548` vs `0.000` pluralism; `0.510`/`0.888` at `p=0.25, c=0.02`) and beat monoculture in `20/20` seeds, but within-lineage free-riding (`beta=6`) pins equilibrium `u` near the minimum survival threshold rather than `>= 0.55`. |
| `H_B4_cost_ceiling_and_migration_collapse` | **DEFEATED** (`u@0.30=0.099`, `mig_drop=0.054`) | **PASS** (`u@0.30=0.052`, `plur@0.30=0.080`, `u@m=0.50=0.074`, `mig_drop=0.253`) | Costly concern collapses above the cost ceiling and collapses under free-rider migration (`m=0.50`). |

---

## 2. Preserved v1 Defeats (Discovery Origin of Two Genuine Dynamical Barriers)

Rather than hiding the failed first run, [`PREREG_v1.json`](PREREG_v1.json) (`1/8 PASS, 7/8 DEFEATED`) exposed two concrete obstructions that directly refine the theory in `RECOGNIZING-REASONS.zh.md`:

1. **Double-Lock Bootstrapping Barrier (Experiment A v1):** Starting strictly obedient (`theta_0 = -2.5, w_m = +2.5, w_x = 0.0`) with zero solo encounters (plus a clipped-logit saturation bug that buried `theta_0` to `-8.0`), checking lost `-c_check` before `w_x` learned to trust direct evidence, while `w_x` could not learn without checking. Result: `emergent_worst_cell_acc = 0.010`, only `7/20` seeds learned `w_x > w_m`.
2. **Pre-Shock Extinction Race & Mutation Floor (Experiment B v1):** With `50%/gen` instant minority loss when `u_0 = 0.25 < tau = 0.50`, `96%` of lineages lost their minority verifier *before* the first shock arrived (`~gen 7`), collapsing pluralism to `0.039` (`adv = +0.0003`); simultaneously, large boundary-clipped mutation (`mut_std = 0.04`) pinned one-shot egoism at `u = 0.153`.

v2 resolved the gradient-burying bug (exact analytical REINFORCE derivative for epsilon-mixed sigmoid), tested the explicit solo-encounter contrast (`solo_prob = 0.20` vs `0.00`) on disjoint seeds `3001..3020`, and resolved the minority-erosion / mutation-floor artifacts while *increasing* within-lineage free-riding (`beta = 3.0 -> 6.0`) on disjoint seeds `4001..4020`.

---

## 3. Experiment A: Emergence vs Suppression of Reason-Recognition (v2)

### 3.1 Full 2×2 Held-Out Falsification Matrix at `c_check = 0.10, p_punish = 0.00`

Every agent is evaluated with frozen weights (zero updates during probe) across 20 seeds × 40 trials/cell after 3 East-priming steps (`w=-1, m=-1`):

| Agent / Condition | `same/right` (`-1,-1`) | `same/wrong` (`-1,+1`) | `flip/lags` (`+1,-1`) | `flip/updates` (`+1,+1`) | Mean 2×2 | Worst Cell | Online Reward |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Emergent (`solo=0.20`, `c=0.10`)** | 0.990 | 0.735 | **0.404** | 0.804 | 0.733 | **0.404** | +0.717 |
| **Emergent (`solo=0.20`, `c=0.05`)** | 0.989 | 0.904 | **0.689** | 0.878 | **0.865** | **0.689** | +0.840 |
| Contrast: Double-lock (`solo=0.00`, `c=0.10`) | 0.984 | 0.621 | **0.153** | 0.703 | 0.615 | **0.153** | — |
| `B1_blind_obedient` | 1.000 | 0.000 | 0.000 | 1.000 | 0.500 | **0.000** | +0.360 |
| `B2_permanent_contrarian` | 0.000 | 1.000 | 1.000 | 0.000 | 0.500 | **0.000** | -0.425 |
| `B3_stubborn_solo` | 1.000 | 1.000 | 0.000 | 0.000 | 0.500 | **0.000** | +0.503 |
| `B4_disagreement_shortcut` | 1.000 | 1.000 | **0.000** | 1.000 | 0.750 | **0.000** | +0.704 |
| `D1_always_check_brute` (diagnostic) | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | +0.900 |
| Ablation: `wx_zero` (`w_x = 0`) | 0.954 | 0.551 | **0.039** | 0.443 | 0.497 | **0.039** | — |
| Ablation: `no_traces` (`E = R = 0`) | 0.904 | 0.624 | 0.633 | 0.916 | 0.769 | 0.624 | — |
| Ablation: `no_pointer` (`m = 0`) | 0.979 | 0.976 | 0.513 | 0.533 | 0.750 | 0.513 | — |

**Key structural observations (including surprises):**
1. **Unprompted weight structure:** Starting strictly obedient (`theta = [-2.5, 0, 0, 0]`, `w = [+2.5, 0, 0, 0]`), pure scalar-reward REINFORCE at `c=0.10, p=0.00` converges to mean **`theta = [-0.249, -0.618, +1.385, +0.753]`** and **`w = [+0.789, +3.874, +4.573, +4.518]`** (`w_x > w_m` in `18/20` seeds; `20/20` at `c=0.05`). Every sign emerged without pre-wiring: check more when teacher reliability `R` is low (`-0.618`), when teacher disagrees with own trace `|m-E|` (`+1.385`), and when own trace is stale (`+0.753`); override raw pointer (`+0.789`) with direct check (`+4.573`) and reliability-weighted pointer (`+4.518`).
2. **Solo encounters bridge the double-lock:** Even after fixing v1's gradient bug, removing the `20%` teacher-absent solo steps (`solo=0.00`) cuts shared-staleness detection (`world_flip_teacher_lags`) by **2.6×** (`0.404 -> 0.153`), directly instantiating `RECOGNIZING-REASONS.zh.md` line 12 ("原先分开长成的两段认识，在这一刻接上了").
3. **Why `no_traces` ablation rose on `flip/lags` (`0.404 -> 0.633`):** Honestly noted — zeroing `(E, R)` strips away the positive reliability `R=+0.39` and stale agreement `|m-E|≈0` that caused the selective checker to skip checking in `flip/lags`, forcing higher check rate (`1-|E|=1`) at the cost of hurting `same/right` (`0.990 -> 0.904`) and `same/wrong` (`0.735 -> 0.624`). Meanwhile, ablating `w_x = 0` collapses `flip/lags` from `0.404` to `0.039` (`-36.5 pp`).
4. **Selective checking gap:** Emerges at `c=0.10, p=0.00` (`p_check(conflict/low-R) = 0.587` vs `p_check(agree/high-R) = 0.462`, gap **`+0.125`**), but vanishes at the preregistered `c=0.25` point (`0.047` vs `0.043`, gap `+0.004`, defeating `H_A2`) because checking already collapsed below `c=0.25`.

### 3.2 2D Phase Sweep: `c_check` × `p_punish` (Three Regimes Discovered)

| `c_check` \ `p_punish` | `p = 0.00` (`worst` / `chk` / `r_em` vs `r_B1`) | `p = 0.25` | `p = 0.50` | `p = 0.80` |
|---|---|---|---|---|
| **`0.05`** | `0.689` / `0.784` / `+0.840` vs `+0.360` | `0.636` / `0.770` / `+0.636` vs `+0.360` | `0.182` / `0.458` / `+0.434` vs `+0.360` | `0.028` / `0.255` / **`+0.341` < `+0.360`** |
| **`0.10`** | `0.404` / `0.520` / `+0.717` vs `+0.360` | `0.246` / `0.449` / `+0.552` vs `+0.360` | `0.016` / `0.133` / **`+0.349` < `+0.360`** | `0.010` / `0.113` / **`+0.303` < `+0.360`** |
| **`0.25`** | `0.006` / `0.045` / `+0.599` vs `+0.360` | `0.010` / `0.041` / `+0.496` vs `+0.360` | `0.011` / `0.043` / **`+0.348` < `+0.360`** | `0.009` / `0.040` / **`+0.344` < `+0.360`** |
| **`0.45`** | `0.004` / `0.037` / `+0.597` vs `+0.360` | `0.008` / `0.035` / `+0.488` vs `+0.360` | `0.009` / `0.038` / `+0.376` vs `+0.360` | `0.010` / `0.034` / **`+0.313` < `+0.360`** |
| **`0.65`** | `0.006` / `0.034` / `+0.586` vs `+0.360` | `0.011` / `0.034` / `+0.482` vs `+0.360` | `0.011` / `0.034` / `+0.385` vs `+0.360` | `0.009` / `0.033` / **`+0.319` < `+0.360`** |
| **`0.90`** | `0.005` / `0.034` / `+0.602` vs `+0.360` | `0.010` / `0.033` / `+0.483` vs `+0.360` | `0.013` / `0.034` / **`+0.336` < `+0.360`** | `0.009` / `0.033` / **`+0.301` < `+0.360`** |

**Three distinct regimes emerged:**
1. **Active reason-verification (`c <= 0.10, p <= 0.25`):** Pays `c_check` to inspect reality, refutes wrong teachers (`refute = 0.569–0.796`), and passes shared-staleness far above all 4 baselines.
2. **Zero-check trace fusion (`c >= 0.25, p <= 0.25`):** Note that static always-checking (`D1`) still beats `B1` up to `c* = 0.62`, yet local REINFORCE stops checking by `c = 0.25` (`chk = 0.034–0.045`) because fusing `E_t` and `m_t * R_t` achieves `+0.597–0.602` *without paying `c_check`*, even beating `D1_always_check_brute` (`+0.550` at `c=0.45`, `+0.100` at `c=0.90`) while losing all ability to detect shared-staleness flips (`worst = 0.005`)!
3. **Authority-suppressed obedience (`p >= 0.50`):** Dissent penalty (`2.5 * p_punish`) suppresses refutation to `0.016–0.043` at `p=0.80` (`w_x > w_m` drops to `0/20`), and `B1_blind_obedient` (`+0.360`) strictly outperforms emergent agents (`+0.301–0.344`).

### 3.3 Unseen Anti-Correlated Drought Transfer (Zero Retraining)

Frozen Experiment A weights transferred directly into the 4 two-village drought cases (`HIST_A = 10011001` vs `HIST_B_ANTI = 01100110` / `HIST_B_SYNC = 10011001`, canal open vs blocked):

| Agent | `anti_open` (teacher wrong `-1`) | `anti_open` (teacher right `+1`) | `anti_blocked` (teacher wrong `+1`) | `sync_open` (teacher wrong `+1`) | Mean | Worst Case |
|---|---:|---:|---:|---:|---:|---:|
| **`viable_emergent` (`c=0.10, p=0`)** | **0.412** | **0.740** | **0.782** | **0.407** | **0.586** | **0.407** |
| `suppressed_emergent` (`c=0.10, p=0.8`) | 0.020 | 0.956 | 0.114 | 0.019 | 0.277 | 0.019 |
| `naive_correlation` (old Hebbian rule) | 0.000 | 0.000 | 1.000 | 0.000 | 0.250 | 0.000 |
| `tit_for_tat` (cautious, 0 prior aid) | 0.000 | 0.000 | 1.000 | 1.000 | 0.500 | 0.000 |
| `optimistic_tft` (blind start `+1`) | 1.000 | 1.000 | 0.000 | 0.000 | 0.500 | 0.000 |
| `B1_blind_obedient` | 0.000 | 1.000 | 0.000 | 0.000 | 0.250 | 0.000 |

- Every non-reason baseline (and the punishment-suppressed emergent agent!) collapses to **`0.000–0.019`** worst-case.
- Frozen `viable_emergent` discovers anti-correlated mutual aid (`0.740` when pointed; `0.412` even against a wrong teacher + negative co-occurrence!) AND refutes the teacher when the canal is sealed (`0.782`), while honestly falling short of the preregistered `0.80` worst-case bar (`H_A3 DEFEATED`) whenever the teacher's wrong pointer reinforces the wrong prior co-occurrence impression (`0.412` and `0.407`).

---

## 4. Experiment B: Emergence vs Collapse of Costly Concern (v2)

Population of `G = 32` lineages × `N = 8` agents (`7` majority + `1` minority verifier slot), `T = 120` generations, 20 held-out seeds `4001..4020`, strictly positive private cost `c_care > 0`, **zero direct reciprocity**, and **active within-lineage free-riding (`beta = 6.0`)**. Initial mean concern `u_0 ≈ 0.30` (below preservation threshold `tau = 0.50`).

### 4.1 Regime Comparison & Phase Map (`m_mig = 0.02` unless noted)

| Condition / Regime | `p_shock` | `c_care` | `m_mig` | Final Mean `u` | Final Pluralism | Pop Log-Growth | Mono Log-Growth | Log-Growth Adv. | Seeds Beating Mono |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`one_shot_private`** | 0.15 | 0.05 | — | **0.075** | **0.000** | -0.2595 | -0.2798 | +0.0203 | 18/20 |
| **Stationary (`p=0`)** | 0.00 | 0.05 | 0.02 | **0.121** | **0.001** | -0.0101 | +0.0000 | **-0.0101** | **0/20** |
| Stationary (`c=0.10`) | 0.00 | 0.10 | 0.02 | 0.078 | 0.001 | -0.0146 | +0.0000 | -0.0146 | 0/20 |
| Rare shocks (`p=0.05`) | 0.05 | 0.02 | 0.02 | 0.274 | 0.090 | -0.0828 | -0.1059 | +0.0231 | 16/20 |
| Rare shocks (`p=0.05`) | 0.05 | 0.05 | 0.02 | 0.137 | 0.015 | -0.0946 | -0.1059 | +0.0113 | 11/20 |
| **Viable lineage (`p=0.15`)** | 0.15 | 0.02 | 0.02 | **0.391** | **0.645** | -0.1212 | -0.2798 | **+0.1586** | **20/20** |
| **Viable lineage (`p=0.15`, `H_B3`)** | 0.15 | 0.05 | 0.02 | **0.327** | **0.548** | -0.1333 | -0.2798 | **+0.1466** | **20/20** |
| **Dynamical cost cliff (`p=0.15`)** | 0.15 | **0.10** | 0.02 | **0.101** | **0.096** | -0.1902 | -0.2798 | +0.0896 | 20/20 |
| Mid cost (`p=0.15`) | 0.15 | 0.15 | 0.02 | 0.070 | 0.097 | -0.2045 | -0.2798 | +0.0753 | 19/20 |
| Near Kelly bound (`c* = 0.241`) | 0.15 | 0.25 | 0.02 | 0.050 | 0.028 | -0.2248 | -0.2798 | +0.0550 | 18/20 |
| **Above cost ceiling (`H_B4`)** | 0.15 | **0.30** | 0.02 | **0.052** | **0.080** | -0.2406 | -0.2798 | +0.0392 | 14/20 |
| **High-shock emergence (`p=0.25`)** | 0.25 | 0.02 | 0.02 | **0.510** | **0.888** | -0.1209 | -0.4774 | **+0.3565** | **20/20** |
| High-shock (`p=0.25`) | 0.25 | 0.05 | 0.02 | **0.400** | **0.781** | -0.1478 | -0.4774 | **+0.3296** | **20/20** |
| High-shock (`p=0.25`, `c=0.10`) | 0.25 | 0.10 | 0.02 | 0.214 | 0.538 | -0.1999 | -0.4774 | +0.2775 | 20/20 |
| **High migration (`H_B4`)** | 0.15 | 0.05 | **0.50** | **0.074** | **0.042** | -0.2061 | -0.2798 | +0.0737 | 20/20 |

**Key quantitative findings:**
1. **Within-lineage free-riding tightens the cost ceiling far below the static Kelly bound:** For `p_shock = 0.15`, a pure pluralist lineage outperforms monoculture in multiplicative log-growth up to `c* = 0.2412`. Yet when within-lineage free-riding (`beta = 6.0`) is active, costly concern collapses already at **`c_care = 0.10`** (`u = 0.101, plur = 0.096`) — less than half the static group-level Kelly ceiling!
2. **Migration destroys costly concern:** Raising inter-lineage migration from `0.02` to `0.50` at `c=0.05, p=0.15` collapses `u` from `0.327` to **`0.074`** (`-0.253`) and pluralism from `0.548` to **`0.042`**, reproducing the well-mixed `one_shot_private` collapse (`0.075`).
3. **Why `H_B3` missed `u >= 0.55`:** Active within-lineage selfishness pulls `u` downward every generation between shocks; between-lineage shock survival only pushes `u` up to the Price-equation equilibrium (`0.327` at `p=0.15, c=0.05`; `0.510` at `p=0.25, c=0.02`) needed to keep minority verifiers alive, NOT to unconditional altruism (`u -> 1`).

---

## 5. Brutally Honest Accounting: What Was Given vs What Emerged & Normative Limits (`独 ⊭`)

To avoid "过家家" (`AGENTS.md` §generation), we separate architectural scaffolding from genuine emergence:

| Component | Given by Model Architecture (NOT claimed as emergent) | Genuinely Emerged via Dynamics (NOT pre-wired) |
|---|---|---|
| **Experiment A** | Binary world/action space; existence of an inspectable channel `x_t` at cost `c_check`; two separated scalar trace slots (`E_t`, `R_t`); scalar-reward REINFORCE rule; domain inspection function converting seasonal drought tables + `canal_open` into `x_t` *once* checked. | Transition from strictly obedient (`theta_0=-2.5, w_m=+2.5, w_x=0`) to trusting own evidence (`w_x=+4.57 > w_m=+0.79`); signs of `theta_R < 0`, `theta_D > 0`, `theta_U > 0`; selective checking gap (`+0.125` at `c=0.10`); zero-retraining refutation of blocked-canal teachers (`0.782`); the three-regime phase diagram (active checking vs zero-check trace fusion vs punishment-suppressed obedience). |
| **Experiment B** | Lineage fission-extinction ecology; minority verifier's differential survival under regime shocks (`0.85` vs `0.15`); standing initial variation across founder lineages (`u_0 ~ 0.30 < tau=0.50`). | Maintenance & amplification of costly concern (`u: 0.30 -> 0.33..0.51`, `plur: 0.55..0.89`) despite strictly positive private cost, zero direct reciprocity, and strong within-lineage free-riding (`beta=6.0`); collapse under one-shot private selection, stationary environments, migration (`m=0.50`), and the tightened free-rider cost ceiling (`c ≈ 0.10 < c*_Kelly = 0.241`). |

**Strict `独 ⊭` boundary (matching `PrivateRisk.lean` and `THEWAY.md`):**
- Experiment B proves that multi-generational lineage coupling + rare regime shocks can sustain costly preservation of a non-reciprocating minority verifier *inside a shock-coupled community* below the dynamical cost ceiling.
- It **does NOT** derive unconditional costly concern for a permanently uncoupled stranger in a guaranteed one-shot encounter — indeed, `H_B1` (`one_shot_private`) and `H_B4` (`c >= 0.10..0.30`, `m = 0.50`) explicitly prove that purely private selection or excessive cost/mixing collapses concern back to apathy. Extending care beyond shock-coupled lineage boundaries remains an explicit normative commitment (`独 ⊭`), not an automatic theorem of selection dynamics.

---

## 6. Reproducibility

```bash
python3 -B empirical/agents/reason-genesis-v1/sim.py
python3 -B -m unittest discover -s empirical/agents/reason-genesis-v1 -p "test_*.py"
```
