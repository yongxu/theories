# Track 3 Report: Adaptive $D$-Reweighting (`O1-ST`) & Non-Convex CKM Two-Stage Measure Switch

*6 December 2026 · Track 3 (`KRW / O1-ST`) · `Seeing the Way / 见道` · Workspace: `experiments/pnp-frontier-lab/`*

> **Epistemic Hygiene & Falsification Standard (`AGENTS.md` Rules 1 & 2):**
> - Every quantitative claim below is tagged **[Proved Identity]**, **[Verified Numerical Result]** (reproduced by `python3 -B -O experiments/pnp-frontier-lab/krw_adaptive_resampling_and_ckm_switch.py`, exit code `0`, `1.04s`, zero `assert`s, pure stdlib, output in [`krw_adaptive_resampling_and_ckm_switch.json`](../../experiments/pnp-frontier-lab/results/krw_adaptive_resampling_and_ckm_switch.json)), or **[Open Frontier]**.
> - **Pre-Registered Falsification Criteria:**
>   1. **Mechanism A Soundness (`Parity_3 ⋄ Parity_3`, `88`-leaf `Parity_5 ⊕ Parity_4`):** Any sound $D$-reweighted single-trajectory or tree-wide leaf bound must remain $\le 88$.
>   2. **Mechanism A Killer Test 2 (`XOR_2 ⋄ MAJ_3` rooted at `M_eq`):** Can local uniform re-normalization (`A1`) or minimax adversary reweighting (`A2`)—or *any* $w_v \in \Delta(\mathcal{D}_v)$—escape `M_eq` dispersion and force $\Delta D_\infty(\cdot \mid D) \le 1$ bit/step without paying $\ge 1$ bit in re-weighting / support-collapse loss?
>   3. **Mechanism B Wall-5 Escape (`Psi_switch` on `KW_f ⊛ KW_g` vs `KW_{f ⋄ g}`):** Does the two-stage non-convex switch (Stage 1 outer projection $\to$ Stage 2 inner `SC3` / `L(KW_g)`) strictly beat `M_compat` under Strong Composition, AND where exactly does it break down under Standard Composition (`Parity_3 ⋄ Parity_3` `88`-leaf)?

---

## Executive Verdict

| Track / Hypothesis | Pre-Registered Verdict | Exact Observed Mechanism & Key Numbers |
|---|---|---|
| **Mechanism A (`A1` Local Uniform & `A2` Minimax Reweighting) on Killer Test 2 (`XOR_2 ⋄ MAJ_3` `M_eq`)** | **`KILLED`** | Neither `A1` nor `A2` (nor *any* $w_v \in \Delta(\mathcal{D}_v)$) escapes `M_eq` dispersion. At **Step 0 (`M_eq`)**, $w_0^* = \mathrm{Unif}(16)$ gives $\bar{p}_0 = \bar{p}_1 = 0.5000$, **`50.0%` dispersion**, mean surviving inner loss **`1.207519 > 1` bit**, and worst-case $\max_D \Delta D_\infty = \mathbf{2.000000 > 1}$ bit; any support-dropping $w_v$ forcing $\Delta D_\infty \le 1$ pays $\ge \mathbf{1.000000}$ bit support-drop KL + `0.415037` inner = **`1.415037 > 1` bit**. **Step 1** kills **`8/16`** $D$-strata (`rew = 1.0000` bit). **Step 3** inside `MAJ_3` (`001` probe, `4` alive $D$'s) still has **`50.0%` dispersion**, mean loss **`1.084963 > 1` bit**, and $\max_D \Delta D_\infty = \mathbf{1.584963 > 1}$ bit. |
| **Mechanism A Soundness (`Parity_3 ⋄ Parity_3`, `88`-leaf)** | **Tree-wide `1/max Z_unif`: `PASS` (`48.0 <= 88`)**<br>**Single-Trajectory Adaptive Walk: `UNSOUND` (`96.0 > 88`)** | Across the full tree, $\sum_\ell Z_\ell^{\mathrm{unif}} = 1.0$, $\max_\ell Z_\ell^{\mathrm{unif}} = 1/48$ (`E1_eq`) / $0.02104592$ (`fullD`, `LB = 47.5152 <= 88`). **Crucial soundness failure:** along a *single* trajectory, re-normalizing $w_t$ decouples $\bar{p}_b(w_t)$ from $Z_{t+1}^{\mathrm{unif}} / Z_t^{\mathrm{unif}}$, letting both `A1` and `A2` greedily step into a depth-`6` `P5_first` leaf with $1/Z_\ell^{\mathrm{unif}} = \mathbf{96.0 > 88}$ (`E1_eq`) and **`98.0 > 88`** (`fullD`)! (Similarly `42.6667 > 40` on `XOR_2 ⋄ MAJ_3 M_eq` and `64.0 > 32` on `XOR_2 ⋄ MUX_3 M_eq`.) |
| **Mechanism B (`Psi_switch`: CKM Two-Stage Switch) under Strong Composition (`KW_f ⊛ KW_g`)** | **`PASS` (Beats `M_compat` across ALL 8 Strong-Comp targets)** | Stage 2 activates cleanly on `100%` of paths before leaves on `XOR_2 ⊛ {MAJ_3, NAE_3, MUX_3}` (`early_stage1_leaf_count = 0`): `XOR_2 ⊛ MAJ_3` (`16.5904` `SC3` / `20.0` `L_g` vs `M_compat = 16.0`), `XOR_2 ⊛ NAE_3` (`22.9220` `SC3` / `24.0` `L_g` vs `M_compat = 12.0`, **2×** `M_compat`), `XOR_2 ⊛ MUX_3` (`14.9282` `SC3` / `16.0` `L_g` vs `M_compat = 10.4721`), and `Parity_3 ⊛ Parity_3` `100`-leaf (`92.0` `SC3` / `100.0` `L_g` vs `M_compat = 81.0`). Rectangle `Psi_switch_rect` has **`0 / 3,000`** sampled sub-additivity violations on all `XOR_2` targets. |
| **Mechanism B Breakdown under Standard Composition (`Parity_3 ⋄ Parity_3` `88`-leaf) & `m >= 3` Overlap** | **Exact Failure Boundary Isolated** | On `88`-leaf `Parity_5 ⊕ Parity_4`, **all `88/88` leaves terminate in Stage 1 BEFORE Stage 2 activates** (`stage2_switch_count = 0`). On `40/88` false-block leaves, `Psi_switch_rect` reaches `Psi_SC3 = 33.0` (`Psi_Lg = 36.0`, and `20.0` at depth-`6` `Parity_4` leaves), **violating leaf normalization $\Psi \le 1$**. Moreover, on arbitrary overlapping `Parity_3` sub-rectangles (`m >= 3`), `Psi_switch_rect` shows up to `1.388071` (`SC3`) / `1.416667` (`L_g`) sub-additivity violations across `3,000` sampled splits when $|U_0| + |U_1| > |U|$. |

---

## 1. Mechanism A — Adaptive $D$-Reweighting & Minimax Re-Coupling Walk

### 1.1 Exact Formal Setup & Existential `All-w_v` Obstruction

At protocol node $v = (\mathcal{X}_v, \mathcal{Y}_v)$, let $\mathcal{D}_v = \{D : W_v(D) > 0\}$ be the alive $D$-strata, where $W_v(D) = \frac{|\mathcal{X}_{v, D}| \cdot |\mathcal{Y}_{v, D}|}{|\mathcal{A}_D| \cdot |\mathcal{B}_D|} = 2^{-D_\infty(X, Y \mid D, v)}$. At a speaker split $v \to (v_0, v_1)$, each $D \in \mathcal{D}_v$ splits with branch probability $p_b(D) \in [0, 1]$ ($p_0(D) + p_1(D) = 1$). We evaluate:

- **Policy `A1` (`A1_local_uniform`):** Set $w_v(D) = 1/|\mathcal{D}_v|$ on $\mathcal{D}_v$. On branch $b$, record branch bias $|\bar{p}_0 - \bar{p}_1|$, re-weighting entropy penalty $\Delta H_{\mathrm{rew}}(b) = \log_2(|\mathcal{D}_v| / |\mathcal{D}_{v_b}|)$, mean surviving inner loss $\frac{1}{|\mathcal{D}_{v_b}|}\sum_{D \in \mathcal{D}_{v_b}} (-\log_2 p_b(D))$, worst-case surviving step drift $\max_{D \in \mathcal{D}_{v_b}} (-\log_2 p_b(D))$, and unnormalized uniform wealth $Z_v^{\mathrm{unif}} = \frac{1}{|\mathcal{D}_0|} \sum_{D \in \mathcal{D}_v} W_v(D)$.
- **Policy `A2` (`A2_minimax`):** Choose $w_v^* \in \arg\max_{w \in \Delta(\mathcal{D}_v)} \min_{b \in \{0,1\}} \bar{p}_b(w)$ via closed-form boundary selection when $\frac{1}{2} \notin (\min p_0, \max p_0)$, and unique minimum-KL exponential tilting $w_\lambda(D) \propto e^{\lambda p_0(D)}$ solving $\sum_D w_\lambda(D) p_0(D) = 1/2$ otherwise.
- **[Proved Identity — Variational Catch-22 for *Every* $w_v \in \Delta(\mathcal{D}_v)$]:**
  For any prior $q_0 = \mathrm{Unif}(\mathcal{D}_v)$ and any reweighting $w_v \in \Delta(\mathcal{D}_v)$, Gibbs' variational formula gives:
  $$\mathbb{E}_{w_v}[-\log_2 p_b(D)] + D_{\mathrm{KL}}(w_v \| q_0) = D_{\mathrm{KL}}\!\left(w_v \,\Big\|\, \frac{q_0 \cdot p_b}{\bar{p}_b(q_0)}\right) - \log_2 \bar{p}_b(q_0) \ge -\log_2 \bar{p}_b(q_0),$$
  with equality **only** at the Bayesian posterior update $w_v(D) \propto q_0(D) p_b(D)$ (which collapses back into Cut 1's frozen-prior $D_{\mathrm{KL}}$ reservoir). Meanwhile, forcing $\max_{D \in \mathrm{supp}(w_v)} (-\log_2 p_b(D)) \le 1$ requires $\mathrm{supp}(w_v) \subseteq \mathcal{D}_{v, b}^{\ge 1/2} := \{D \in \mathcal{D}_v : p_b(D) \ge 1/2\}$, paying support-drop KL $\ge \log_2(|\mathcal{D}_v| / |\mathcal{D}_{v, b}^{\ge 1/2}|)$.

### 1.2 Observed Numerical Results Across All 5 Mechanism-A Targets

**[Verified Numerical Result]:**

| Target Protocol & Mode | Policy | Leaf Depth | Alive $D$ | Cum. Reweight Pen. (bits) | Cum. Mean Inner Loss (bits) | Single-Traj $1/Z^{\mathrm{unif}}$ | Unpenalized $1/\overline{W}_{\mathrm{alive}}$ | Max Surv. Step Drift (bits) | Max Disp. Mass | Sound ($\le L$)? |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Parity_3 ⋄ Parity_3` (`88`, `P5_first`, `E1_eq`) | `A1` & `A2` | `6 / 8` | `32 / 192` | `2.584963` | `3.166667` | **`96.0`** | `16.0` | `1.0` | `0.5` | **NO (`96 > 88`)** |
| `Parity_3 ⋄ Parity_3` (`88`, `P4_first`, `E1_eq`) | `A1` & `A2` | `6 / 8` | `16 / 192` | `3.584963` | `2.166667` | `48.0` | `4.0` | `1.0` | `0.5` | `48 <= 88` |
| `Parity_3 ⋄ Parity_3` (`88`, `P5_first`, `fullD`) | `A1` & `A2` | `6 / 8` | `32 / 196` | `2.614710` | `3.195152` | **`98.0`** | `16.0` | `1.0` | `0.5` | **NO (`98 > 88`)** |
| `XOR_2 ⋄ MAJ_3` (`M_eq`, `40` leaves) | `A1` & `A2` (default) | `5 / 6` | `2 / 16` | `3.0` | `1.622556` | **`42.6667`** | `5.3333` | **`2.0`** | **`0.5`** | **NO (`42.67 > 40`)** |
| `XOR_2 ⋄ MAJ_3` (`M_eq`, `001` Step-3 probe) | `A1` & `A2` | `5 / 6` | `4 / 16` | `2.0` | `2.707519` | `14.2222` | `3.5556` | **`2.0`** | **`0.5`** | **KILLED** (`1.585` at Step 3) |
| `XOR_2 ⋄ MUX_3` (`opt`, `16` leaves) | `A1` & `A2` | `4 / 4` | `4 / 16` | `2.0` | `2.0` | `16.0` | `4.0` | `1.0` | `0.5` | `16 <= 16` |
| `XOR_2 ⋄ MUX_3` (`M_eq^{MUX}`, `32` leaves) | `A1` & `A2` (default) | `5 / 5` | `2 / 16` | `3.0` | `2.207519` | **`64.0`** | `8.0` | **`2.0`** | **`0.5`** | **NO (`64 > 32`)** |
| `XOR_2 ⋄ MUX_3` (`M_eq^{MUX}`, `001` probe) | `A1` | `5 / 5` | `4 / 16` | `2.0` | `3.292481` | `21.3333` | `5.3333` | **`2.0`** | **`0.5`** | **KILLED** |
| `XOR_2 ⋄ MAJ_3` (`O5 R_sh`, `24` leaves) | `A1` & `A2` | `4 / 5` | `4 / 16` | `2.0` | `0.830075` | `7.1111` | `1.7778` | `0.415037` | `0.5` | `7.11 <= 24` |
| `XOR_2 ⋄ NAE_3` (`O5 R_sh`, `24` leaves) | `A1` & `A2` | `5 / 5` | `6 / 16` | `1.415037` | `2.584963` | `16.0` | `6.0` | `1.0` | `0.5` | `16 <= 24` |

*(Tree-wide `Parity_3 ⋄ Parity_3` checks: `E1_eq` has `tree_Z_unif_sum = 1.0`, `tree_max_leaf_Z_unif = 0.02083333`, `tree_sound_min_leaf_lb = 48.0 <= 88`; `full_coupled_fullD` has `tree_Z_unif_sum = 1.0`, `tree_max_leaf_Z_unif = 0.02104592`, `tree_sound_min_leaf_lb = 47.5152 <= 88`.)*

### 1.3 Step-by-Step Killer Test 2 Trace (`XOR_2 ⋄ MAJ_3` at `M_eq`) & Soundness Autopsy

1. **Step 0 (`M_eq`, `16` alive $D$):** $p_0(D) \in \{1/4, 3/4\}$ evenly (`8` each). Both `A1` and `A2` select $w_0^* = \mathrm{Unif}(16)$, giving $\bar{p}_0 = \bar{p}_1 = 0.5000$ (`branch_bias = 0.0`), `dispersion_mass = 0.5`, `rew_pen = 0.0`, mean inner loss **`1.207519 > 1` bit**, and worst-case $\max_D \Delta D_\infty = \mathbf{2.000000 > 1}$ bit.
   - *All-weights audit:* `min_b_max_D_drift_full_support = 2.000000`; dropping the `8` failing $D$'s costs `min_support_drop_kl = 1.000000` bit + `0.415037` inner = **`1.415037 > 1` bit**.
2. **Step 1 (`bob`, `16 -> 8` alive $D$):** `8/16` $D$-strata are killed (`rew_pen = 1.0`, `dispersion_mass = 0.5`, `max_all_alive_drift = inf`).
3. **Step 3 inside `MAJ_3` (`001` probe, `4` alive $D$):** $p_0(D) \in \{1/3, 2/3\}$ (`2` each). Both `A1` and `A2` give $\bar{p}_0 = \bar{p}_1 = 0.5000$, **`50.0%` dispersion**, mean inner loss **`1.084963 > 1` bit**, and $\max_D \Delta D_\infty = \mathbf{1.584963 > 1}$ bit (`support_drop_to_force_le1` total = `1.584963` bits).
4. **Why Single-Trajectory Adaptive Reweighting Breaks Soundness (`96.0 > 88` on `Parity_3`):** When `A1` or `A2` resets $w_t$ to $\mathrm{Unif}(\mathcal{D}_t)$ (forgetting unequal $W_t(D)$), $\bar{p}_b(w_t)$ no longer equals $Z_{t+1}^{\mathrm{unif}} / Z_t^{\mathrm{unif}}$. Even though $\bar{p}_b(w_t) \ge 1/2$ at every step, killing strata with *larger* $W_t(D)$ shrinks $Z_t^{\mathrm{unif}}$ faster than $2^{-t}$ (reaching $Z_6^{\mathrm{unif}} = 1/96 < 1/64$ at depth `6` on `Parity_3 ⋄ Parity_3` `P5_first`!). **Conclusion:** Adaptive $D$-reweighting is **KILLED** both dynamically (cannot escape `M_eq`) and soundly (cannot serve as a single-trajectory leaf bound without freezing $w_0$, which reduces back to Cut 1).

---

## 2. Mechanism B — Non-Convex Two-Stage Measure Switch (CKM STACS 2025 Prototype)

### 2.1 Executable Formal Definitions (`Psi_switch_peel` & `Psi_switch_rect`)

For a rectangle $R = A' \times B' \subseteq \mathcal{A} \times \mathcal{B}$, let $U(R) = \{g(x) : x \in A'\} \subseteq f^{-1}(1)$, $V(R) = \{g(y) : y \in B'\} \subseteq f^{-1}(0)$, $E_1(R) = \{(u, v) \in U(R) \times V(R) : d_H(u, v) = 1\}$, and outer Khrapchenko $\mathrm{Khr}_{\mathrm{out}}(R) = \frac{|E_1(R)|^2}{|U(R)| \cdot |V(R)|}$. For any inner sub-rectangle $(S, T)$ of $\mathrm{KW}_g$, let $\widetilde{\kappa}_{1/2}(S, T)$ and $L_{\mathrm{KW}_g}(S, T)$ be exact DP values from `InnerKWOracle(g)`, and define the exact Titu-sub-additive `SC3` inner measure:
$$\Psi_{\mathrm{SC3}}(S, T) := \frac{\widetilde{\kappa}_{1/2}(S, T)^2}{|S||T| / (|g^{-1}(1)| |g^{-1}(0)|)} \quad (\equiv 1 \text{ on }\mathrm{KW}_g\text{ leaves; sub-additive by Cauchy--Schwarz}).$$

- **Stage 2 (`single_block_locked` and $\mathrm{Khr}_{\mathrm{out}}(R) \le \theta_{\mathrm{out}}$):** Every pair in $U(R) \times V(R)$ differs only on a single outer block $i^*$. Switch to $\max(M_{\mathrm{compat}}(R), \Psi_{\mathrm{SC3}}(A'_{i^*}, B'_{i^*}))$ (or $L_{\mathrm{KW}_g}(A'_{i^*}, B'_{i^*})$).
- **Stage 1 (Multiple outer blocks unresolved / $\mathrm{Khr}_{\mathrm{out}}(R) > \theta_{\mathrm{out}}$):**
  - Under **`Psi_switch_peel`**, peel down the protocol tree using Stage 1 (`M_compat` / outer Khrapchenko) until Stage 2 activates on the frontier $\mathcal{F}_2$ (or terminates early at a Stage-1 leaf with `1.0`), then evaluate $\sum_{R \in \mathcal{F}_2} \Psi_{\mathrm{stage2}}(R)$.
  - Under **`Psi_switch_rect`**, evaluate $\mathrm{Khr}_{\mathrm{out}}(R) \cdot \mathrm{avg}_{(u,v) \in E_1(R)} \Psi_{\mathrm{stage2}}(A'_{u, i}, B'_{v, i})$ directly on $R$ and audit sub-additivity and leaf normalization ($\Psi \le 1$) everywhere.

### 2.2 Strong Composition (`KW_f ⊛ KW_g`) vs. Standard Composition (`KW_{f ⋄ g}`)

**[Verified Numerical Result] ($\theta_{\mathrm{out}} = 1.0$):**

| Protocol | `L` | `Strong Comp`? | `M_compat` Root | Root `Psi_rect` (`SC3` / `L_g`) | Stage-2 Peel Nodes (`Depths`) | Early Stage-1 Leaves | `Psi_peel_SC3` Sum | `Psi_peel_Lg` Sum | Rect Leaf Viols (`max_leaf_SC3` / `L_g`) | Tree Subadd Viols |
|---|---:|---|---:|---|---|---:|---:|---:|---|---:|
| `XOR_2 ⋄ MAJ_3` (`optimal`) | `20` | `True` (`0` viol) | `16.0` | `16.5904` / `20.0` | `4` (`[2]`) | `0` | **`16.5904`** | **`20.0`** | `0` (`1.0` / `1.0`) | `0` |
| `XOR_2 ⋄ MAJ_3` (`M_eq`) | `40` | `True` (`0` viol) | `16.0` | `16.5904` / `20.0` | `8` (`[3]`) | `0` | **`33.1808`** | **`40.0`** | `0` (`1.0` / `1.0`) | `0` |
| `XOR_2 ⋄ MAJ_3` (`O5 R_sh`) | `24` | `True` (`0` viol) | `16.0` | `16.5904` / `20.0` | `4` (`[2]`) | `0` | **`16.5904`** | **`20.0`** | `0` (`1.0` / `1.0`) | `0` |
| `XOR_2 ⋄ NAE_3` (`optimal`) | `24` | `True` (`0` viol) | `12.0` | `22.9220` / `24.0` | `4` (`[2]`) | `0` | **`22.9220`** | **`24.0`** | `0` (`1.0` / `1.0`) | `0` |
| `XOR_2 ⋄ NAE_3` (`O5 R_sh`) | `24` | `True` (`0` viol) | `12.0` | `22.9220` / `24.0` | `4` (`[2]`) | `0` | **`22.9220`** | **`24.0`** | `0` (`1.0` / `1.0`) | `0` |
| `XOR_2 ⋄ MUX_3` (`optimal`) | `16` | `True` (`0` viol) | `10.4721` | `14.9282` / `16.0` | `4` (`[2]`) | `0` | **`14.9282`** | **`16.0`** | `0` (`1.0` / `1.0`) | `0` |
| `XOR_2 ⋄ MUX_3` (`M_eq^{MUX}`) | `32` | `True` (`0` viol) | `10.4721` | `14.9282` / `16.0` | `8` (`[3]`) | `0` | **`29.8564`** | **`32.0`** | `0` (`1.0` / `1.0`) | `0` |
| `Parity_3 ⋄ Parity_3` (`100`-leaf) | `100` | `True` (`0` viol) | `81.0` | `81.0` / `90.0` | `8` (`[4]`) | `20` | **`92.0`** | **`100.0`** | `0` (`1.0` / `1.0`) | `0` |
| `Parity_3 ⋄ Parity_3` (`88`-leaf `P5_first`) | `88` | **`False` (`40` viol)** | `81.0` | `81.0` / `90.0` | **`0`** (`[]`) | **`88`** | `88.0` (trivial) | `88.0` (trivial) | **`40`** (**`33.0`** / **`36.0`**) | `0` |
| `Parity_3 ⋄ Parity_3` (`88`-leaf `P4_first`) | `88` | **`False` (`40` viol)** | `81.0` | `81.0` / `90.0` | **`0`** (`[]`) | **`88`** | `88.0` (trivial) | `88.0` (trivial) | **`40`** (**`33.0`** / **`36.0`**) | `0` |

*(Sensitivity check at $\theta_{\mathrm{out}} = 2.0$ yields identical `Psi_peel` and `rect_measure_tree_audit` results on `XOR_2 ⋄ MAJ_3` opt and `Parity_3 ⋄ Parity_3` `88`-leaf, because single-block dominance still governs the switch condition.)*

### 2.3 Clearing Wall 5 vs. Exact Standard-Composition & Sub-Additivity Breakdowns

1. **Where Stage 1 $\to$ Stage 2 Strictly Beats `M_compat` (Clearing Wall 5 on Strong Composition):**
   - Unlike `H2` / `M_compat` (capped by `O5` `R_sh` and `Adv^2(g)` at `16.0`, `12.0`, `10.4721`, `81.0`), switching globally to `Psi_SC3` / `L(KW_g)` once outer blocks lock beats `M_compat` on **every** Strong-Composition protocol tested—including **`O5 R_sh`** (`20.0 > 16.0` on `MAJ_3`, `24.0 > 12.0` on `NAE_3`), **`M_eq`** (`40.0` on `MAJ_3`, `32.0` on `MUX_3`), and **`Parity_3 ⊛ Parity_3`** (`92.0` `SC3` / `100.0` `L_g` vs `81.0 = N^2`).
   - Why `R_sh` fails to cap `Psi_switch` on `KW_f ⊛ KW_g`: any valid Strong-Composition `R_sh` leaf must lock an outer block (`g(X_0) != g(Y_0)`), which triggers Stage 2 **before** entering `R_sh` (at depth `2` in `O5 R_sh`).
2. **Exact Breakdown 1 — Standard Composition False-Block Termination (`Parity_3 ⋄ Parity_3` `88`-leaf):**
   - In `Parity_5 ⊕ Parity_4` (`88` leaves), cross-block XOR queries terminate all `88/88` leaves **before** any outer block locks (`stage2_switch_count = 0`, `early_stage1_leaf_count = 88`).
   - Consequently, `Psi_switch_peel` hits `88` Stage-1 leaves with zero Stage-2 amplification (unable to exceed `88` or `81` via Stage 2), while `Psi_switch_rect` crashes on `40/88` false-block leaves (`max_leaf_psi_sc3 = 33.0`, `max_leaf_psi_lg = 36.0`; e.g., depth-`6` leaf `000100` has `Khr_out = 4.0`, `Psi_SC3 = 20.0 >> 1`).
3. **Exact Breakdown 2 — Adversarial Sub-Additivity Audit of `Psi_switch_rect`:**
   - Across `3,000` sampled random/unbalanced splits per composition:
     - `XOR_2 ⋄ MAJ_3`: `0 / 3,000` violations (`max_viol_SC3 = 0.0`, `max_viol_Lg = 0.0`).
     - `XOR_2 ⋄ NAE_3`: `0 / 3,000` violations (`max_viol_SC3 = 0.0`, `max_viol_Lg = 0.0`).
     - `XOR_2 ⋄ MUX_3`: `0 / 3,000` violations (`max_viol_SC3 = 0.0`, `max_viol_Lg = 0.0`).
     - `Parity_3 ⋄ Parity_3` (`m = 3`): **`FAIL` (`max_viol_SC3 = 1.388071`, `5.1642 > 3.7761`; `max_viol_Lg = 1.416667`, `5.25 > 3.8333`)**. This occurs on Stage 1 $\to$ (Stage 1, Stage 1) splits when $|U_0| + |U_1| > |U|$ (overlapping outer projections across $m \ge 3$ with uneven edge hardness), proving why a rigorous rectangle-level CKM measure at $m \ge 3$ cannot divide by discrete $|U|\cdot|V|$ without additive outer-mass normalization or protocol-frontier peeling.

---

## 3. Synthesis for `KRW / O1-ST`

1. **Both Cut 1 (frozen $w_0(D)$) and Mechanism A (adaptive $w_v(D)$) are killed on `M_eq`:** Neither fixed nor adaptive $D$-weighting escapes `50%` branch dispersion or `> 1`-bit inner drift at Steps `0` and `3`, and adaptive reweighting additionally breaks single-trajectory soundness (`96.0 > 88` on `Parity_3 ⋄ Parity_3`).
2. **Where the Non-Convex Two-Stage Switch Succeeds & Where the Real Gap Sits:** On Strong Composition `KW_f ⊛ KW_g`, Stage-1-to-Stage-2 switching cleanly defeats `O5 R_sh`, `M_eq`, and `M_compat`'s `N^2` convexity ceiling. Extending this escape to **Standard Composition** `KW_{f ⋄ g}` (`[Open Frontier]`) requires a Stage-1 invariant that remains sound when protocols terminate early on false-block leaves—the exact `Parity_3 ⋄ Parity_3` (`88`-leaf) obstruction where `40/88` leaves bypass Stage 2 entirely.
