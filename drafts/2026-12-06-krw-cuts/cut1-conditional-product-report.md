# Cut 1 Technical Report: Conditional-$D$ Obstacle-1 Probe & Ville Supermartingale Walk

# Cut 1 技术报告：条件辅助变量 $D$ 对 Obstacle 1 的穿透测试与生死检验

*6 December 2026 · KRW Frontier Cuts (`Seeing the Way / 见道`) · Workspace: `experiments/krw-frontier-lab/`*

> **Epistemic Hygiene & Falsification Standard (`AGENTS.md` Rules 1 & 2):**
> Every statement below is strictly tagged as **[Proved Identity]**, **[Verified Numerical Result]** (reproduced by `python3 -B -O experiments/krw-frontier-lab/cut1_conditional_d_walk.py`, exit code `0`, `10.387s`, zero `assert`s, output in [`cut1_conditional_d_walk.json`](../../experiments/krw-frontier-lab/results/cut1_conditional_d_walk.json)), or **[Open Frontier]**.
>
> **Pre-Registered Falsification Criteria for Cut 1:**
> 1. **Conditional Product Restoration:** Does conditioning on $D = (I_{\mathrm{eq}}, \{z_r\}_{r \in I_{\mathrm{eq}}})$ (or $D_{\mathrm{full}} = (a, b, \{z_r\}_{r \in I_{\mathrm{eq}}})$) enforce $I(X; Y \mid D, \Pi_t) = 0$ at **every** node of **every** standard $\mathrm{KW}_{f \diamond g}$ protocol while eliminating all false-block leaves on $S_{\mathrm{coupled}}$?
> 2. **Soundness Ceiling (`Parity_3 ⋄ Parity_3`):** On the sub-multiplicative `88`-leaf `Parity_5 ⊕ Parity_4` protocol, no sound $D$-conditioned Ville bound may claim $> 88$ leaves.
> 3. **Live Death Test (`XOR_2 ⋄ MAJ_3` rooted at `M_eq`):** Does per-$D$ conditional min-entropy drift $\Delta D_\infty(\cdot \mid D)$ stay $\le 1 + o(1)$ bits/round across surviving/active $D$, OR does Obstacle 1's Catch-22 reappear as $D$-collapse / branch dispersion / $D$-leakage?

---

## Executive Verdict (核心结论速览)

| Criterion | Outcome | Exact Mechanism & Key Numbers |
|---|---|---|
| **1. Conditional Product Restoration $I(X;Y \mid D, \Pi_t) = 0$** | **PASS** (with $m \ge 3$ qualification) | On $E_1(f)$-coupled pairs (`E1_eq`), $D = (I_{\mathrm{eq}}, z_{\mathrm{eq}})$ uniquely determines $(a, b)$ and yields exact $I(X; Y \mid D, v) = 0.0$ across **all** nodes (`175/175` nodes on `Parity_3 ⋄ Parity_3`, `79/79` on `M_eq`, `31/31` on `XOR_2 ⋄ MUX_3` opt, `63/63` on `XOR_2 ⋄ MUX_3` `M_eq`). **Nuance caught at $m \ge 3$:** on full $S_{\mathrm{coupled}}$ of `Parity_3 ⋄ Parity_3`, raw $D_{\mathrm{eq}} = (I_{\mathrm{eq}}, z_{\mathrm{eq}})$ *without* $(a, b)$ **FAILS** $I(X; Y \mid D_{\mathrm{eq}}) = 0$ on $d_H(a, b) = 3$ ($I_{\mathrm{eq}} = \emptyset$ has `2.0` bits MI; expected `1.684211` bits across `19,456` coupled pairs), whereas $D_{\mathrm{full}} = (a, b, z_{\mathrm{eq}})$ restores exact `0.0` bits everywhere. |
| **2. Soundness on `Parity_3 ⋄ Parity_3` (`88`-leaf)** | **PASS** | Restricting to $S_{\mathrm{coupled}}$ kills `100%` of false-block leaves (`false_block_pairs_in_S_coupled = 0` vs. `50%` uncoupled on depth-6 `Parity_4` leaf). Ville leaf lower bound $1/\max_\ell Z_\ell$ equals **`48.0 <= 88`** (`E1_eq`) and **`33.7778 <= 88`** (`fullD`), strictly sound. On `P4_first_fullD_heavy_mean` (and `min_d_leakage` under `E1_eq`), the walk still terminates at **depth `6/8`** via `D`-leakage (`D_KL = 3.584963` under `E1_eq`, `1.300225` under `fullD`). |
| **3. Live Death Test (`XOR_2 ⋄ MAJ_3` rooted at `M_eq`)** | **Per-$D$ Invariant: KILLED**<br>**Ville Mean $\le 1$b: PASS (vacuous due to $D$-leakage)** | At Step 0 (`M_eq`), **`50.0%`** of $D$ strata disagree on heavy branch ($p_b(D) \in \{1/4, 3/4\}$), forcing worst-case drift **$\max_D \Delta D_\infty(D) = 2.000000 > 1$ bit** and prior-mean **$\mathbb{E}_{w_0}[\Delta D_\infty(D)] = 1.207519 > 1$ bit**. Step 1 (`u_0` split) kills **`8/16`** $D$ strata ($\max_D = +\infty$). Even at **Step 3** (inside `MAJ_3`), `M_eq`'s prior pruning induces a `2:1` vs. `1:2` dispersion (`50.0%` disagreement), giving **$\max_D \Delta D_\infty = 1.584963 > 1$ bit** and prior-mean **`1.084963 > 1` bit**. The Ville mean factor $-\log_2 \bar{p}_b \le 1.0$ survives **only** by offloading cost into $D$-leakage (`D_KL = 2.081704` bits) via the exact conservation law below. |
| **4. Open Frontier (`f ⋄ MUX_3`)** | **Exact $D=4$, zero depth deficit** | Exact DP + `M_compat` + `SC3`: `AND_2 ⋄ MUX_3` and `OR_2 ⋄ MUX_3` have **exact** $D_{\mathrm{std}} = D_{\mathrm{strong}} = 3$, $L_{\mathrm{std}} = L_{\mathrm{strong}} = 8$; `XOR_2 ⋄ MUX_3` has **exact** $D_{\mathrm{std}} = D_{\mathrm{strong}} = 4$ ($\Delta = 0$, `std_opt` has `0` false-block leaves), $L_{\mathrm{strong}} \in [15, 16]$ (`SC3 = 14.928203`), $L_{\mathrm{std}} \in [11, 16]$ (`M_compat = 10.472136`). An explicit $M_{\mathrm{eq}}^{\mathrm{MUX}}$ split kills per-$D$ drift identically (`step0 max_D = 2.0`, `step3 max_D = 1.584963`). |

---

## 1. Exact Mathematical Formulation & Conservation Law (`SC6` Conditioned on $D$)

### 1.1 Coupled Support and Conditioning Variable $D$

For non-constant $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^k \to \{0,1\}$, let $\mathcal{A} = (f \diamond g)^{-1}(1)$ and $\mathcal{B} = (f \diamond g)^{-1}(0)$, with outer maps $a = g(X) \in f^{-1}(1)$ and $b = g(Y) \in f^{-1}(0)$. Define the agreed-block coupled support:
$$S_{\mathrm{coupled}} \;:=\; \left\{ (X, Y) \in \mathcal{A} \times \mathcal{B} \;:\; \forall r \in [m],\; g(X_r) = g(Y_r) \implies X_r = Y_r \right\}.$$
We study two exact stratifications:
1. **`E1_eq` ($E_1(f)$-coupled):** Restrict outer vectors to Hamming-1 edges $(a, b) \in E_1(f)$, so $|I_{\mathrm{eq}}| = m - 1$ with unique differing coordinate $i^*$. Define $D = (I_{\mathrm{eq}}, \{z_r\}_{r \in I_{\mathrm{eq}}})$.
   - **[Proved Identity]:** Because $f(a) = 1 \neq 0 = f(b)$ and $a_{-i^*} = b_{-i^*} = (g(z_r))_{r \neq i^*}$, $D$ **uniquely determines $(a, b)$** for every Boolean function $f$. For $m = 2, f = \mathrm{XOR}_2$, $E_1(\mathrm{XOR}_2) = f^{-1}(1) \times f^{-1}(0)$, so `E1_eq` equals all of $S_{\mathrm{coupled}}$.
2. **`full_coupled_fullD` (Full $S_{\mathrm{coupled}}$):** Stratify all of $S_{\mathrm{coupled}}$ by $D_{\mathrm{full}} = (a, b, \{z_r\}_{r \in I_{\mathrm{eq}}})$.

**[Proved Identity + Negative Control at $m \ge 3$]:**
- For **every** node $v$ with protocol rectangle $\mathcal{X}_v \times \mathcal{Y}_v$, intersecting with $\mathcal{A}_D \times \mathcal{B}_D$ yields an exact Cartesian product $(\mathcal{X}_v \cap \mathcal{A}_D) \times (\mathcal{Y}_v \cap \mathcal{B}_D)$, so $I(X; Y \mid D, v) = 0$ identically under `E1_eq` and `full_coupled_fullD` (verified across every node in [`cut1_conditional_d_walk.py`](../../experiments/krw-frontier-lab/cut1_conditional_d_walk.py)).
- **However**, under raw $D_{\mathrm{eq}} = (I_{\mathrm{eq}}, z_{\mathrm{eq}})$ *without* $(a, b)$ on full $S_{\mathrm{coupled}}$ when $m \ge 3$, pairs with $d_H(a, b) \ge 2$ violate conditional independence! On `Parity_3 ⋄ Parity_3` (`19,456` pairs in $S_{\mathrm{coupled}}$ across `193` $D_{\mathrm{eq}}$-strata), the stratum $I_{\mathrm{eq}} = \emptyset$ (`16,384` pairs, $b = \bar{a}$) has **$I(X; Y \mid D_{\mathrm{eq}} = (\emptyset, ())) = 2.000000$ bits**, giving expected conditional MI **`1.684211` bits** (`check_raw_deq_breaks_product_on_m3`).

### 1.2 Exact Ville Entropy–Leakage Conservation Law

Let $W_t(D) := \frac{|\mathcal{X}_{v_t} \cap \mathcal{A}_D| \cdot |\mathcal{Y}_{v_t} \cap \mathcal{B}_D|}{|\mathcal{A}_D| \cdot |\mathcal{B}_D|} = 2^{-D_\infty(X, Y \mid D, v_t)} \in [0, 1]$ be the surviving wealth of stratum $D$ at node $v_t$, with root prior $w_0(D)$, total survival wealth $Z_t := \sum_D w_0(D) W_t(D)$, posterior $w_t(D) := \frac{w_0(D) W_t(D)}{Z_t}$, and Ville process $M_t := 2^t Z_t$. At a speaker split $v_t \to (v_{t,0}, v_{t,1})$, each alive $D$ splits with mass $p_b(D)$, marginal $\bar{p}_b := \sum_D w_t(D) p_b(D)$, and step drift $\Delta_b D_\infty(D) = -\log_2 p_b(D)$.

**[Proved Identity — Verified to $< 10^{-9}$ at Every Step]:**
1. **Per-step identity:**
   $$\mathbb{E}_{D \sim w_{t+1}^{(b)}}\!\left[\Delta_b D_\infty(D)\right] \;+\; D_{\mathrm{KL}}(w_{t+1}^{(b)} \,\|\, w_t) \;\equiv\; -\log_2 \mathbb{E}_{D \sim w_t}\!\left[2^{-\Delta_b D_\infty(D)}\right] \;=\; -\log_2 \bar{p}_b.$$
2. **Cumulative node identity:**
   $$\mathbb{E}_{D \sim w_t}\!\left[D_\infty(X, Y \mid D, v_t)\right] \;+\; D_{\mathrm{KL}}(w_t \,\|\, w_0) \;\equiv\; -\log_2 Z_t \;=\; \sum_{s=0}^{t-1} \log_2 \frac{1}{\bar{p}_{b_s}}.$$

**Why the Catch-22 Reappears Here:**
Choosing $b = \arg\max_b \bar{p}_b$ guarantees $\bar{p}_b \ge 1/2$, so the Ville factor $-\log_2 \bar{p}_b \le 1$ bit/round **always** holds (making $M_t = 2^t Z_t$ non-decreasing). **Yet this fails to resolve Obstacle 1 for two coupled structural reasons:**
1. **Per-$D$ dispersion & $D$-collapse:** $\bar{p}_b \ge 1/2$ averages *over $D$*, allowing half of $D$ strata to pay $\Delta D_\infty(D) \ge 2$ bits (or die completely, $p_b(D) = 0 \Rightarrow \Delta D_\infty = +\infty$) while the other half prefers the opposite branch!
2. **$D$-leakage absorbs `SC6`'s $(m-1)(k-1)$ entropy budget:** By the conservation identity, $-\log_2 Z_d$ splits between residual inner deficiency $\mathbb{E}_{w_d}[D_\infty]$ and $D$-leakage $D_{\mathrm{KL}}(w_d \| w_0) \le H(D) = \Omega((m-1)(k-1))$. A shallow leaf at depth $d = \log_2 m + O(1)$ only needs $Z_d \le 1/m$ (dumping $\log_2 m$ bits into $D_{\mathrm{KL}}$), while Ville's guarantee $\exists D^*, W_d(D^*) \ge 2^{-d}$ at $d = \log_2 m + k$ only gives $W_d(D^*) \ge \frac{1}{m 2^k} \ll \frac{1}{4}$—far too weak to contradict a single monochromatic leaf inside $D^*$, which requires keeping $D_\infty(\cdot \mid D^*)$ small (the exact sub-rectangle threshold $\alpha + \beta > 1$ of `strong-comp-beyond-cubic.md §3.3`)!

---

## 2. Killer Test 1 — Soundness on `Parity_3 ⋄ Parity_3` (`88`-Leaf `Parity_5 ⊕ Parity_4`)

**[Verified Numerical Result]:**
- **False-Block Elimination on $S_{\mathrm{coupled}}$:** Across all `175` protocol tree nodes of both `P5_first` and `P4_first` (`88` leaves, depth `8`), `false_block_pairs_in_S_coupled == 0` identically (whereas uncoupled `P4_first` hits a depth-`6/8` leaf with `512/1024 = 50.0%` false-block pairs).
- **Soundness Verification:** $\sum_{\ell} Z_\ell = 1.000000000000$ identically; $\max_\ell Z_\ell = 0.02083333 = 1/48$ under `E1_eq` (`ville_sound_leaf_lb = 48.0 <= 88`) and $0.02960526$ under `fullD` (`ville_sound_leaf_lb = 33.7778 <= 88`).

| Trajectory (`Parity_3 ⋄ Parity_3`, `88` leaves) | Mode | Leaf Depth | Final $Z$ | $-\log_2 Z$ | $\mathbb{E}_{w}[D_\infty]$ | $D_{\mathrm{KL}}(w_d \| w_0)$ | $I(\Pi_d; D)$ | Alive $D$ | Max Surv. Step Drift | Killed $D$? |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `P5_first` (`heavy_mean_branch`) | `E1_eq` | `8 / 8` | `0.005208` | `7.584963` | `4.000000` | `3.584963` | `3.251629` | `16 / 192` | `1.0000` | **Yes** (`176` killed) |
| `P5_first` (`min_d_leakage`) | `E1_eq` | **`6 / 8`** | `0.020833` | `5.584963` | `2.000000` | `3.584963` | `3.251629` | `16 / 192` | `1.0000` | **Yes** (`176` killed) |
| `P4_first` (`heavy_mean_branch`) | `E1_eq` | `8 / 8` | `0.005208` | `7.584963` | `4.000000` | `3.584963` | `3.251629` | `16 / 192` | `1.0000` | **Yes** (`176` killed) |
| `P4_first` (`min_d_leakage`) | `E1_eq` | **`6 / 8`** | `0.020833` | `5.584963` | `2.000000` | `3.584963` | `3.251629` | `16 / 192` | `1.0000` | **Yes** (`176` killed) |
| `P5_first` (`heavy_mean_branch`) | `fullD` | `8 / 8` | `0.007401` | `7.078003` | `5.777778` | `1.300225` | `1.297472` | `18 / 196` | `1.0000` | **Yes** (`178` killed) |
| `P4_first` (`heavy_mean_branch`) | `fullD` | **`6 / 8`** | `0.029605` | `5.078003` | `3.777778` | `1.300225` | `1.297472` | `18 / 196` | `1.0000` | **Yes** (`178` killed) |

**Mechanism Trace:** On `E1_eq` (`H(D) = 7.584963` bits), Steps 0–3 kill `64`, `32`, `48`, and `32` $D$-strata (`176/192` total), paying `3.584963` bits of $D_{\mathrm{KL}}(w_t \| w_0)$ to lock onto the `16` strata with $i^* = 2$ (for `P4_first` `min_d_leakage`) or $i^* = 0$ (for `P5_first` `heavy_mean`). Inside the `Parity_4` leaf at depth `6/8` (`output = 5`, block `1` or `2`), only `16` $D$-strata survive with $2.0$ inner deficiency bits (`4x4 -> 2x2` or `1x4`) plus `3.584963` bits of $D$-leakage = `5.584963` bits, soundly consistent with `88` leaves.

---

## 3. Killer Test 2 — Live Death Test on `XOR_2 ⋄ MAJ_3` Rooted at `M_eq`

Protocol: `@dv-theory` P3's cross-block equitable split $M_{\mathrm{eq}}(X) = u_0 \oplus \mathbf{1}[X_0 = \neg X_1]$ at Step 0 (`40` leaves, depth `6`, `H(D) = 4.000000` bits across `16` $D$ strata).

| Step | Speaker | Chosen $b$ | $\bar{p}_b$ | Ville Step $-\log_2 \bar{p}_b$ | $\mathbb{E}_{w_{t+1}}[\Delta D_\infty]$ | $\mathbb{E}_{w_t}[\Delta D_\infty]$ | $\max_D \Delta D_\infty$ (surv / all) | Killed $D$ | Alive $D$ | Disagree Mass | Step $D_{\mathrm{KL}}$ | $D_{\mathrm{KL}}(\cdot\|w_0)$ | $I(\Pi_{\le t}; D)$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** (`M_eq`) | `alice` | `0` | `0.5000` | `1.0000` | `0.811278` | **`1.207519`** | **`2.000000` / `2.000000`** | `0` | `16` | **`0.5000`** | `0.188722` | `0.188722` | `0.188722` |
| **1** (`v_0`) | `bob` | `0` | `0.5000` | `1.0000` | `0.000000` | `inf` | `0.000000` / **`inf`** | **`8`** | `8` | **`0.5000`** | `1.000000` | `1.188722` | `1.188722` |
| **2** (`u_0`) | `alice` | `1` | `0.7500` | `0.415037` | `0.000000` | `inf` | `0.000000` / **`inf`** | **`4`** | `4` | `0.2500` | `0.415037` | `2.000000` | `2.000000` |
| **3** (`MAJ_3`) | `alice` | `0` | `0.5000` | `1.0000` | `0.918296` | **`1.084963`** | **`1.584963` / `1.584963`** | `0` | `4` | **`0.5000`** | `0.081704` | `2.081704` | `2.155639` |
| **4** (`MAJ_3`) | `bob` | `0` | `0.7500` | `0.415037` | `0.415037` | `0.415037` | `0.415037` / `0.415037` | `0` | `4` | `0.0000` | `0.000000` | `2.081704` | `2.303007` |

- **Explicit Verdict:**
  - **Per-$D$ Bounded-Drift Invariant ($\Delta D_\infty(D) \le 1 + o(1)$): `KILLED`.**
    1. At **Step 0 (`M_eq`)** (where uncoupled `tc_a` jumped `1.0 -> 1.622556`), $p_0(D) \in \{1/4, 3/4\}$ splits the `16` $D$-strata evenly (`8` prefer branch `0`, `8` prefer branch `1`; `50.0%` dispersion). No branch avoids $\max_D \Delta D_\infty = \mathbf{2.000000 > 1}$ bit and prior-weighted drift $\mathbb{E}_{w_0}[\Delta D_\infty] = \mathbf{1.207519 > 1}$ bit.
    2. At **Step 1**, `8/16` $D$-strata die ($\max_D = +\infty$).
    3. At **Step 3** (where uncoupled `single_trajectory_walk.py` suffered the simultaneous two-block spike `[0.415037, 1.000000]`), even among the `4` surviving $D$-strata, `M_eq`'s prior pruning of $\neg z_{\mathrm{eq}}$ leaves `3` Alice words per $D$, so querying a `MAJ_3` coordinate produces `p_0(D) in {1/3, 2/3}` with **`50.0%` disagreement**, **$\max_D \Delta D_\infty = 1.584963 > 1$ bit**, and prior-mean **`1.084963 > 1` bit**!
  - **Ville Mean Supermartingale ($-\log_2 \bar{p}_b \le 1$ bit/round): `PASS` (structurally non-binding).** Final $Z = 0.0703125$, $M_5 = 2.25$, $-\log_2 Z = 3.830075 = 1.748371\;(\mathbb{E}[D_\infty]) + 2.081704\;(D_{\mathrm{KL}})$; full-tree Ville leaf bound is only `14.2222 <= 40` (and `10.6667 <= 20` on optimal outer-first `XOR_2 ⋄ MAJ_3`; `7.1111 <= 24` on `O5` shallow `R_sh`).

---

## 4. Killer Test 3 — Known Baselines (`f ⋄ Parity` and `f ⋄ U_k`)

**[Verified Numerical Result]:**

| Baseline Protocol | Nodes Checked | $\max_v I(X;Y \mid D, v)$ | $\max_v I_{\mathrm{dom}}(X;Y \mid D, v)$ | Walk Depth | $-\log_2 Z$ | $\mathbb{E}[D_\infty]$ | $D_{\mathrm{KL}}$ | $I(\Pi_d; D)$ | Ville Leaf LB / Actual $L$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `XOR_2 ⋄ AND_2` | `15` | `0.0` | `0.0` | `3 / 3` | `2.584963` | `0.584963` | `2.000000` | `2.000000` | `6.0 / 8` |
| `XOR_2 ⋄ Parity_2` | `31` | `0.0` | `0.0` | `4 / 4` | `4.000000` | `2.000000` | `2.000000` | `2.000000` | `16.0 / 16` |
| `XOR_2 ⋄ Parity_3` | `79` | `0.0` | `0.0` | `6 / 6` | `6.000000` | `4.000000` | `2.000000` | `2.000000` | `16.0 / 40` |
| `XOR_2 ⋄ U_2` | `31` | `0.0` | `1.0` | `4 / 4` | `4.000000` | `2.000000` | `2.000000` | `2.000000` | `16.0 / 16` |
| `XOR_2 ⋄ U_3` | `79` | `0.0` | `1.0` | `6 / 6` | `6.000000` | `4.000000` | `2.000000` | `2.000000` | `16.0 / 40` |

*Consistency Check:* Every outer-first `XOR_2 ⋄ Parity_k` and `XOR_2 ⋄ U_k` ($k \in \{2, 3\}$) protocol loses exact `D_KL = 2.0` bits (identifying $i^*$ and $g(z_{\mathrm{eq}})$) at Steps 0–1 while maintaining $\Delta D_\infty(D) = 1.0$ bit/step on the surviving $D$ strata during Steps 2–$(k+1)$. On `XOR_2 ⋄ U_k`, valid-domain-pair MI $I_{\mathrm{dom}}(X; Y \mid D, v)$ reaches `1.0` bit inside intermediate nodes because of $U_k$'s off-diagonal promise $X_{i^*} \neq Y_{i^*}$, whereas rectangle-product MI is `0.0` identically.

---

## 5. Killer Test 4 — First Open Frontier Target: Standard `f ⋄ MUX_3`

Using `kw_solver.py` exact De Morgan depth/leaf DP, `solve_exact_strong_kw_{depth,leaves}`, `CompatSpectralOracle` (`P1`), and `exact_min_kappa_half` (`SC3`, giving $\kappa_{\mathrm{prot}, 1/2}(\mathrm{MUX}_3)^2 = 3.732051$):

| Composition | $n$ | Naive $(D, L)$ | Exact $D_{\mathrm{std}}$ | Exact $D_{\mathrm{strong}}$ | $\Delta_{\mathrm{strong-std}}$ | $L_{\mathrm{std}}$ [LB, UB] | $L_{\mathrm{strong}}$ [LB, UB] | `M_compat` LB | `SC3` LB | Opt. `std` obeys `StrongComp`? |
|---|---:|---|---|---|---|---|---|---|---|---|
| `AND_2 ⋄ MUX_3` | `6` | `(3, 8)` | **`3`** | **`3`** | `0` | **`8`** (exact) | **`8`** (exact) | `5.236068` | `4.976068` | **Yes** (`0/768` pairs) |
| `OR_2 ⋄ MUX_3` | `6` | `(3, 8)` | **`3`** | **`3`** | `0` | **`8`** (exact) | **`8`** (exact) | `5.236068` | `4.976068` | **Yes** (`0/768` pairs) |
| `XOR_2 ⋄ MUX_3` | `6` | `(4, 16)` | **`4`** | **`4`** | `0` | **`[11, 16]`** | **`[15, 16]`** | `10.472136` | `14.928203` | **Yes** (`0/1024` pairs) |
| `MAJ_3 ⋄ MUX_3` | `9` | `(5, 20)` | `[4, 5]` (bounded) | — | — | `[11, 20]` | `[11, 20]` | `10.472136` | `8.397114` | — |

*(Note on `XOR_2 ⋄ MUX_3` leaf lower bound: `M_compat` gives $\ge 11$, and exhaustive `build_cap=6` DP proves no formula with both root subtrees $\le 6$ leaves exists up to `12` leaves, with `searched_up_to = 8`; tightening `[11, 16]` vs. `[15, 16]` to exact equality remains open.)*

**Conditional-$D$ Walks on `XOR_2 ⋄ MUX_3`:**
1. **Optimal depth-4, 16-leaf `XOR_2 ⋄ MUX_3`:** `nodes_checked = 31`, `max_node_cond_mi_bits = 0.0`, `false_block_pairs_in_S_coupled = 0`, `ville_sound_leaf_lb = 16.0` (exact!). Along `heavy_mean_branch`, Steps 0–1 leak `2.0` bits (`8` + `4` $D$'s killed) and Steps 2–3 spend `2.0` bits of $\mathbb{E}[D_\infty]$ (`-\log_2 Z = 4.0`, `M_4 = 1.0`).
2. **`M_eq^{MUX}`-rooted `XOR_2 ⋄ MUX_3` (`M_eq(X) = u_0 ^ 1[X_0 == (X_1 ^ 6)]`, `32` leaves, depth `5`):** Identical Catch-22 death as `XOR_2 ⋄ MAJ_3` `M_eq`:
   - **Step 0:** `p_b(D) in {1/4, 3/4}`, `disagree_mass = 0.5000`, `max_surv_step_drift = 2.000000 > 1` bit, `prior_E = 1.207519 > 1` bit, `step_d_kl = 0.188722` (`0.811278 + 0.188722 = 1.000000`).
   - **Step 1:** `8/16` $D$'s killed (`max_D = inf`).
   - **Step 3:** `p_b(D) in {1/3, 2/3}`, `disagree_mass = 0.5000`, **`max_surv_step_drift = 1.584963 > 1` bit**, `prior_E = 1.084963 > 1` bit!

---

## 6. Synthesis: What Cut 1 Proves & What Must Replace Raw $D$-Conditioning

1. **Exact Positive Lesson:** Conditioning on $D = (I_{\mathrm{eq}}, \{z_r\}_{r \in I_{\mathrm{eq}}})$ over $E_1(f)$ (or $D_{\mathrm{full}} = (a, b, z_{\mathrm{eq}})$ on full $S_{\mathrm{coupled}}$) **does** completely eliminate cross-party mutual information inside every stratum ($I(X; Y \mid D, v) = 0$) and **does** eliminate false-block leaves inside $S_{\mathrm{coupled}}$.
2. **Exact Negative / Obstruction Lesson (`Cut 1` Killed as Per-$D$ Invariant):** Conditioning on fixed $D$ **does not** bypass `SC6` / `M_eq`:
   - Any non-outer split like $M_{\mathrm{eq}}$ induces `50%` branch dispersion across $D$, causing **2-bit single-step spikes** at Step 0 and **`1.585`-bit spikes** inside inner blocks at Step 3, killing any per-$D$ bounded-drift invariant.
   - Meanwhile, the pure Ville mean supermartingale $M_t = 2^t Z_t$ survives at $\le 1$ bit/step **only** by allowing $D$-leakage $D_{\mathrm{KL}}(w_t \| w_0)$ to absorb `SC6`'s $H(D) = \Omega((m-1)(k-1))$ bits, which destroys inner leaf lower bounds once $D$ collapses (`Z = 1/48` on `Parity_5 ⊕ Parity_4`).
3. **Architectural Consequence (`[Open Frontier]`):** To solve `O1-ST`, a valid single-trajectory invariant **cannot** treat all $D$ strata symmetrically with a fixed root prior $w_0(D)$ and require per-$D$ bounded drift; it must either (a) dynamically **re-randomize / resample** agreeing side-blocks $z_{\mathrm{eq}}$ (exploiting inner-function resilience DM-3 where possible, which fails on `MAJ_3`), or (b) measure outer hardness **directly** on the surviving uncoupled/partially-coupled outer projection without needing $D$-survival across all $z_{\mathrm{eq}}$ simultaneously.
