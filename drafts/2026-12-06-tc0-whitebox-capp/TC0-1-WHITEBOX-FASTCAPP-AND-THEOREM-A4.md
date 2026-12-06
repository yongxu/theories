# TC0-1: Online White-Box $\mathbf{TC}^0$ Pass-Through `FastCAPP` ($n = 16 \dots 24$) & Anti-CHOPRS Parity Conservation (`Theorem A4`)

*Workstream `TC0-1` (Deep-Water Scout B) · 6 December 2026 · Seeing the Way (`见道`) · Anchored on [Ren's 6 Dec 15:46 directive](../../sources/15-codex-theory-conversations/2026-12-06-push-all-four-frontiers-to-the-limit.md) at `main` `436b288ad2` · Strictly `EXACT_LEAN=0` & strictly local per Rule 7*

> **Epistemic Status & Six-Wall Charter (`AGENTS.md` Rules 1 & 2):**
> - **`[Proved]`**: Self-contained mathematical proof below from stated premises.
> - **`[Conditional on cited theorem]`**: Corollary invoking an established published bound (Braverman 2010 / Tal 2017; DGJSV 2010; Russo–Margulis + LMN/Boppana; Golovnev et al. 2019).
> - **`[Certificate]`**: Exhaustive or deterministic finite verification (independent bit-parallel oracle cross-checked against plain Gray-code brute force; exhaustive `6,884`-subset Walsh–Hadamard certificate for Nordstrom–Robinson `(16, 256, 6)`).
> - **`[Empirical]`**: Deterministic benchmark under `python3 -B -O -W error` in [`tc0_whitebox_fastcapp.json`](../../experiments/tc0-whitebox-capp-lab/results/tc0_whitebox_fastcapp.json) and [`anti_choprs_parity_barrier.json`](../../experiments/tc0-whitebox-capp-lab/results/anti_choprs_parity_barrier.json).
> - **`[Open]`**: Unsolved complexity boundary. **What is NOT proved:** Neither this report nor any experiment proves $\mathbf{NEXP} \not\subseteq \mathbf{TC}^0$ for general polynomial-size circuits, $\mathbf{NP} \not\subseteq \mathbf{P}/\mathrm{poly}$, or that an $\mathbf{NEXP}$ separation entails an $\mathbf{NP}$ separation (`PnPFrontierBridge.WilliamsBridge.nexp_lower_bound_never_entails_np_lower_bound`).
> - **Hard-Forbidden List Strictly Observed:** Zero offline $2^{n/2} \times 2^{n/2}$ SVD pretending to be fast CAPP; zero $2^n$ truth-table materialization in any online estimator; zero unvalidated BRS constant-output smoothing (`exact_prob ∈ [0.442322, 0.803166]` across all `42` weight-sweep circuits); zero $n=12$ asymptotic extrapolations; zero randomized Monte Carlo masquerading as deterministic CAPP.

---

## 0. Executive Summary (Binary Exit Gate)

| Frontier | Question | Main Result & Sharp Wall | Reproducible Artifact |
|---|---|---|---|
| **Part 1 (`White-Box TC^0 FastCAPP`, $n = 16 \dots 24$)** | Can deterministic online white-box Pass-Through (`贯`) `FastCAPP` remain sub-$2^n$ across exponential weights $W$ up to $2^{n/2}$ on depth-2 & depth-3 $\mathbf{TC}^0$ without materializing $2^n$ tables, and where does Wall 1B strike? | **Weight-Wall Elimination (Word-RAM) + Sharp Bottom-Width Wall 1B:** **Theorem 1 (`Quantile-Tensor-MITM`)** is a 100% deterministic online estimator achieving certified additive error $\le s_1/(2B)$ in $\tilde{O}(s_1 3^{s_1} 2^{n/2} + s_1 (2B)^{s_1})$ Word-RAM ops (bit complexity multiplies by $O(\log(nW))$) for arbitrary depth $d \ge 2$ above layer 1. Under full elementary-op accounting and **strictly independent** bit-parallel $2^n$ ground truth (`42/42` exact integer interval soundness), at $n=24, s_1=3, B=24, W=2^{12}$ it beats raw $2^{24}$ by **`4.390x`** (`d=2`, `329x` vs brute wires, certified err `0.033373`, exact midpoint err `0.000033`) and **`4.687x`** (`d=3`, `431x` vs brute wires, certified err `0.040714`, midpoint err `0.010762`, uncertified smooth err `0.000300`), while `Exact-Histogram-MITM` exceeds $2^{24}$ for $W \ge 4$. `Exact-Fenwick-MITM` ($s_1=2$) achieves **`17.461x`** below $2^{24}$ with exact `0.0` error. **Wall 1B** strikes sharply at the bottom-width frontier $s_1 \log_2(2\lceil s_1/(2\varepsilon)\rceil) \ge n$ (at $n=24, B=12$: `ops / 2^24` crosses `0.0573 -> 0.1372 -> 0.8324 -> 3.7724 -> 8.2575 (projected)` across $s_1=2..6$), leaving superlinear $s_1 = n^{1+\delta}$ `[Open]`. | [`tc0_whitebox_fastcapp_lab.py`](../../experiments/tc0-whitebox-capp-lab/tc0_whitebox_fastcapp_lab.py) → [`tc0_whitebox_fastcapp.json`](../../experiments/tc0-whitebox-capp-lab/results/tc0_whitebox_fastcapp.json) |
| **Part 2 (`Anti-CHOPRS Parity Barrier`, `Theorem A4`)** | Can non-linear, constant-depth $\mathbf{AC}^0$, or depth-1 $\mathbf{TC}^0$ locally blind schemes eliminate `PNP2` Theorem A3's parity overhead, or is parity/threshold complexity conserved? | **Three-Part Conservation Tradeoff (`Theorem A4a–c`):** **(a) Exact blindness ($\delta = 0$, Theorem A4a):** Even for **arbitrary nonlinear** encodings (certified on nonlinear Nordstrom–Robinson `(16,256,6)`: `0` max Fourier weight over all `6,884` subsets $|S|\le 5$, exact `0.0` deg-5/DT-5 adv, `MAJ_16` adv `0.0396`), exact $t$-wise blindness forbids deg-$\le t$ / $t$-query recovery unconditionally, depth-$d$ $\mathbf{AC}^0$ below $S \ge \gamma \cdot 2^{\Omega(t^{1/(3d+3)})}$ (`[Conditional on Tal 2017]`), and single LTFs (`[Conditional on DGJSV 2010]`). For linear dual-distance codes, **syndrome computation** $y \mapsto H_{\text{mask}} y$ alone refines `PNP2` Theorem A3 to depth-1 $\mathbf{AC}^0[2] \subseteq \mathbf{TC}^0_2$, distinct from deciding `GapMCSP` membership $H_{\text{mask}} y \in H(Y)$ (outside $\mathbf{AC}^0[p]$, Golovnev et al. 2019). **(b) Approximate blindness ($\delta > 0$, Theorem A4b):** Parity is eliminated in **bit recovery** by `Noisy-Repetition MAJ` (depth-1 $\mathbf{TC}^0$, exact Hoeffding $R=8121$, exact binomial $\mathrm{TV}_8 = 0.0772 \le 0.10$, exact full 8-bit prob `0.9943`) and `Planted-Tribe` (depth-3 $\mathbf{AC}^0$, coupling $\mathrm{TV}_t \le 0.05$, `1.0000` per-1-bit completeness & `70/70` exact full-TT recovery at both $t=8$ and $t=16 > w=10$). **(c) Rate-Blowup Wall (Theorem A4c):** Both schemes fail constant-rate $t = 0.5 N'$ windows (exact TV `0.4276` / `0.9758`), union-bounded width-$\le w$ DNFs ($w \le t$) obey $\delta \ge \gamma / \lceil M / \lfloor t/w \rfloor \rceil$, and superlinear blowup collapses barely-superlinear $(N')^{1+\varepsilon_{\text{mag}}}$ magnification whenever $\alpha + \beta > \varepsilon_{\text{mag}}$. | [`anti_choprs_parity_barrier_lab.py`](../../experiments/tc0-whitebox-capp-lab/anti_choprs_parity_barrier_lab.py) → [`anti_choprs_parity_barrier.json`](../../experiments/tc0-whitebox-capp-lab/results/anti_choprs_parity_barrier.json) |

---

## 1. Part 1 — Online White-Box $\mathbf{TC}^0$ Pass-Through `FastCAPP` ($n = 16 \dots 24$)

### 1.1 Theorem 1: Weight-Independent (Word-RAM) `Quantile-Tensor-MITM` `[Proved]`

Let $C : \{0,1\}^n \to \{0,1\}$ be any depth-$d$ ($d \ge 2$) circuit
$$C(x) = F\big(g_1(x), \dots, g_{s_1}(x)\big), \qquad g_j(x) = \mathbf{1}\big[\langle w^{(j)}, x \rangle \ge \theta_j\big],$$
where Layer 1 has $s_1$ linear threshold gates with weights $w^{(j)} \in [-W, W]^n \cap \mathbb{Z}^n$ (or $\mathbb{R}^n$ in Real-RAM) and thresholds $\theta_j$, and $F : \{0,1\}^{s_1} \to \{0,1\}$ is any upper Boolean circuit (such as depth-2 $\mathsf{THR} \circ \mathsf{THR}$ or depth-3 $\mathsf{THR} \circ \mathsf{THR} \circ \mathsf{THR}$).

Split $x = (u, v) \in \{0,1\}^{n_L} \times \{0,1\}^{n_R}$ ($n_L = \lfloor n/2 \rfloor$, $n_R = n - n_L$), so $\langle w^{(j)}, x \rangle = L_j(u) + R_j(v)$. Given target bin parameter $B \in \mathbb{N}_{\ge 1}$:

1. **One-Sided Strictly Disjoint Quantile Packing (Left Half Only):** For each $j \in [s_1]$, generate $L_j(u)$ via Gray code ($O(s_1 2^{n_L})$ ops), sort the $2^{n_L}$ values, set $\mathrm{cap} := \max(1, \lfloor 2^{n_L} / B \rfloor)$, and partition into strictly disjoint contiguous intervals $I^{(j)}_0, \dots, I^{(j)}_{M_j - 1}$ ($\max(I^{(j)}_b) < \min(I^{(j)}_{b+1})$ strictly): every distinct value of frequency $> \mathrm{cap}$ forms its own **exact singleton bin** ($\min = \max$), while remaining runs are greedily packed into light bins of count $\le \mathrm{cap}$.
   - *Bin-count bound (exact with floor rounding):* Any heavy singleton has count $\ge \lfloor 2^{n_L}/B \rfloor + 1 > 2^{n_L}/B$, and any adjacent pair of light bins within a gap has combined count $\ge \mathrm{cap} + 1 > 2^{n_L}/B$. With $h < B$ heavy singletons splitting remaining relative mass $< 1 - h/B$ into $\le h + 1$ gaps, each gap $g$ of mass $m_g$ holds $n_g \le 2 B m_g + 1$ light bins, giving $M_j = h + \sum_g n_g < h + 2B(1 - h/B) + (h + 1) = 2B + 1$, hence **$M_j \le 2B$ always**.
2. **Prefix-Sum Tensor Construction:** Populate the $s_1$-dimensional count tensor on $\prod_{j=1}^{s_1} [M_j]$ ($\le (2B)^{s_1}$ cells) and compute its multidimensional prefix-sum tensor $P$ in $O(s_1 \cdot \prod_j M_j) \le O(s_1 (2B)^{s_1})$ additions.
3. **Exact Right-Half Cuts & 3-Valued Kleene Pass-Through (`贯`):** For each unquantized right input $v \in \{0,1\}^{n_R}$ and gate $j \in [s_1]$, binary search $T_j(v) := \theta_j - R_j(v)$ against the strictly disjoint left intervals to obtain $(b^{\text{lo}}_j(v), b^{\text{hi}}_j(v))$:
   - $b \le b^{\text{lo}}_j(v) \implies g_j = 0$; $b \ge b^{\text{hi}}_j(v) \implies g_j = 1$;
   - strict disjointness forces $b^{\text{hi}}_j(v) - b^{\text{lo}}_j(v) \in \{1, 2\}$, so **at most one** non-singleton bin $b^*_j(v) = b^{\text{lo}}_j(v) + 1$ (of relative mass $\le \mathrm{cap}/2^{n_L} \le 1/B$) is ambiguous (`⊥`).
   Query $3^{s_1}$ prefix entries of $P$ and apply $s_1$ in-place 3-point axis differences ($O(s_1 3^{s_1})$ ops per deduplicated cut signature) to obtain exact $u$-counts for all $3^{s_1}$ Kleene states $z \in \{0, 1, \bot\}^{s_1}$, contracting against the precomputed Kleene table $\widetilde{F} : \{0, 1, \bot\}^{s_1} \to \{0, 1, \bot\}$ of layers $2 \dots d$.

**Theorem 1 (Soundness, Word-RAM Weight-Independence, and Complexity).** `[Proved]`
*Let `sure_ones`, `sure_zeros`, and `ambig` be the accumulated totals over all $v \in \{0,1\}^{n_R}$, with $p_{\text{lo}} = \text{sure\_ones} / 2^n$ and $p_{\text{hi}} = 1 - \text{sure\_zeros} / 2^n$. Then:*
1. *(Exact Integer Soundness):* $\text{sure\_ones} \le \#\{x : C(x) = 1\} \le 2^n - \text{sure\_zeros}$, hence $p_{\text{lo}} \le \Pr_x[C(x) = 1] \le p_{\text{hi}}$.
2. *(Certified Deterministic Additive Error):* For every $v$ and gate $j$, at most one non-singleton bin of mass $\le 1/B$ is ambiguous; union bound over $s_1$ gates yields $p_{\text{hi}} - p_{\text{lo}} \le s_1 / B$ with **zero anti-concentration assumption**. Outputting the midpoint $\hat{p}_{\text{mid}} := \frac{1}{2}(p_{\text{lo}} + p_{\text{hi}})$ certifies
   $$\big|\hat{p}_{\text{mid}} - \Pr_x[C(x) = 1]\big| \le \frac{p_{\text{hi}} - p_{\text{lo}}}{2} \le \frac{s_1}{2 B}.$$
   Setting $B = \lceil s_1 / (2 \varepsilon) \rceil$ gives $2B \approx s_1/\varepsilon$ (at most $s_1/\varepsilon + 2$) and certifies additive error $\le \varepsilon$.
3. *(Online Complexity — Word-RAM vs. Bit Complexity):* The algorithm never materializes a $2^n$ table, uses $O(2^{n/2} + (2B)^{s_1})$ space, and executes
   $$T_{\text{Q-MITM}}^{\text{Word-RAM}}(n, s_1, \varepsilon) = \tilde{O}\!\left(s_1 \cdot 3^{s_1} \cdot 2^{n/2} + s_1 \cdot \big(2 \lceil s_1 / (2 \varepsilon) \rceil\big)^{s_1}\right)$$
   elementary Word-RAM operations (plus upper-table precomputation $O(3^{s_1} S_{\text{up}})$), independent of $W$ and depth $d \ge 2$ above layer 1. In the **bit-complexity model**, arithmetic and comparisons on $O(\log(n W))$-bit partial sums multiply runtime by $O(\log(n W))$, remaining strictly polynomial in $\log W$ (handling exponential weights $W = 2^{\mathrm{poly}(n)}$, though not doubly-exponential $W = 2^{2^n}$ in bit complexity). For $s_1 \le 2$, 2D-sweep with a Fenwick tree (`Exact-Fenwick-MITM`) achieves exact `0.0` error in $O(n \cdot 2^{n/2})$ Word-RAM ops. $\square$

**Relation to Prior Literature & Exact Dominance Counting:**
- In circuit-analysis algorithms, **Williams (STOC 2014 / 2018)**, **Impagliazzo–Paturi–Schneider (FOCS 2013)**, **Chen–Santhanam–Srinivasan (CCC 2016)**, **Kane–Williams (STOC 2016)**, and **Chen–Tell (STOC 2019)** study faster-than-$2^n$ SAT/CAPP for $\mathbf{TC}^0$ under sparse wire budgets ($m \le n^{1 + c^{-d}}$) or polynomial-weight/small-depth restrictions.
- Note that for exact `#SAT` over $s_1$ arbitrary-weight bottom LTFs, **multi-dimensional orthogonal dominance counting** (extending `Exact-Fenwick-MITM` via $(s_1 - 1)$-dimensional range trees + inclusion-exclusion) also runs in $O^*(2^{n/2} \cdot n^{s_1 - 1})$ Word-RAM time with zero error, hitting an analogous $s_1 = O(n / \log n)$ wall when $n^{s_1 - 1} \sim 2^{n/2}$. `Quantile-Tensor-MITM` trades exactness for a simpler constant-base tensor $(2B)^{s_1} \approx (s_1/\varepsilon)^{s_1}$ (avoiding the $n^{s_1}$ factor for small $s_1$ and fixed $\varepsilon$) paired with Kleene 3-valued absorption through arbitrary upper depth $d \ge 2$.
- **Uncertified Smooth Pass-Through Heuristic (`est_smooth_passthrough`):** Linearly interpolating $\tilde{g}_j \in [0, 1]$ inside unabsorbed $\bot$ cells via the multilinear extension of $F$ remains constrained inside $[p_{\text{lo}}, p_{\text{hi}}]$ (worst-case error $\le p_{\text{hi}} - p_{\text{lo}}$). Empirically, **midpoint `est_midpoint` is more accurate on most symmetric depth-2 circuits** (e.g., `27x` tighter at $n=24, d=2, W=8$: `0.000042` vs `0.001125`), whereas `est_smooth_passthrough` substantially improves asymmetric depth-3 circuits (up to `35.9x` tighter at $n=24, d=3, W=2^{12}$: `0.000300` vs `0.010762`). Headlines therefore lead with the **certified error bound** and midpoint error.

---

### 1.2 Independent Ground-Truth Benchmarks ($n = 16 \dots 24$) `[Certificate + Empirical]`

**Strictly Non-Circular Ground Truth:** `exact_bitparallel_independent_ground_truth` evaluates all $2^n$ inputs via $2^{n_L}$-bit Python `int` bitwise algebra + `.bit_count()` over directly computed sorted left sums—sharing **zero** bins, quantiles, prefix tensors, or Kleene logic with `quantile_tensor_mitm_capp`. Cross-checked against plain sequential Gray-code brute force across $n \in \{16, 18, 20\}$, $d \in \{2, 3\}$, $W = 2^{n/2}$ plus `Exact-Fenwick` at $n \in \{16, 20\}$: **`8/8` exact integer `#SAT` matches**. Across all `42` weight-sweep circuits (`n ∈ {16, 20, 24}`, `d ∈ {2, 3}`, `W ∈ {1, 2, 4, 8, 16, 64, 2^{n/2}}`), `exact_prob ∈ [0.442322, 0.803166]` (zero degenerate circuits) and **`42/42` satisfy exact integer soundness `sure_ones <= exact_sat <= 2^n - sure_zeros`**.

#### Table 1A: Weight Sweep at $n = 24$ ($2^{24} = 16{,}777{,}216$, $s_1 = 3$, $B = 24$, $\text{theo ceil} = 0.0625$, Full Op Accounting)

| Depth $d$ | $W$ | Exact $\Pr[C=1]$ | `ExactMITM` Status (`ops/2^n`) | `Quantile-Tensor` Ops | Speedup vs $2^{24}$ (`vs Wires`) | Certified Max Err | Exact Midpoint Err | Uncertified Smooth Err |
|---:|---:|---:|---|---:|---:|---:|---:|---:|
| `2` | `1` | `0.604668` | `EXACT_SUB_2N` (`0.0161`) | `969,623` | **`17.303x`** (`1298x`) | `0.000295` | `0.000142` | `0.000286` |
| `2` | `2` | `0.618399` | `EXACT_SUB_2N` (`0.6452`) | `1,583,740` | **`10.593x`** (`795x`) | `0.001547` | `0.000447` | `0.000980` |
| `2` | `4` | `0.558459` | `WALL_1B_EXCEEDS_2N` (`3.2731`) | `2,126,098` | **`7.891x`** (`592x`) | `0.002249` | `0.000216` | `0.001042` |
| `2` | `8` | `0.534698` | `WALL_1B_EXCEEDS_2N` (`4.7261`) | `2,985,270` | **`5.620x`** (`422x`) | `0.002822` | `0.000042` | `0.001125` |
| `2` | `16` | `0.521654` | `WALL_1B_EXCEEDS_2N` (`6.8990`) | `3,589,371` | **`4.674x`** (`351x`) | `0.011791` | `0.000254` | `0.003922` |
| `2` | `64` | `0.505971` | `WALL_1B_EXCEEDS_2N` (`7.0083`) | `4,084,248` | **`4.108x`** (`308x`) | `0.028414` | `0.000532` | `0.003096` |
| `2` | **`2^12`** | `0.500094` | `WALL_1B_EXCEEDS_2N` (`7.0083`) | `3,821,309` | **`4.390x`** (`329x`) | `0.033373` | **`0.000033`** | `0.000511` |
| `3` | `1` | `0.604064` | `EXACT_SUB_2N` (`0.0135`) | `934,034` | **`17.962x`** (`1653x`) | `0.000300` | `0.000212` | `0.000320` |
| `3` | `2` | `0.598237` | `EXACT_SUB_2N` (`0.6193`) | `1,511,061` | **`11.103x`** (`1021x`) | `0.003132` | `0.000741` | `0.000857` |
| `3` | `4` | `0.685398` | `WALL_1B_EXCEEDS_2N` (`3.6180`) | `2,456,708` | **`6.829x`** (`628x`) | `0.002489` | `0.000913` | `0.000160` |
| `3` | `8` | `0.773493` | `WALL_1B_EXCEEDS_2N` (`6.5905`) | `3,004,344` | **`5.584x`** (`514x`) | `0.004367` | `0.001468` | `0.000305` |
| `3` | `16` | `0.774199` | `WALL_1B_EXCEEDS_2N` (`6.9537`) | `3,509,106` | **`4.781x`** (`440x`) | `0.015123` | `0.004157` | `0.000289` |
| `3` | `64` | `0.741759` | `WALL_1B_EXCEEDS_2N` (`7.0084`) | `4,015,558` | **`4.178x`** (`384x`) | `0.025079` | `0.007902` | `0.001527` |
| `3` | **`2^12`** | `0.718917` | `WALL_1B_EXCEEDS_2N` (`7.0084`) | `3,579,600` | **`4.687x`** (`431x`) | `0.040714` | `0.010762` | **`0.000300`** |

*(Adversarial Super-Increasing Weights, $W = 2^{n/2}$):* At $n=20$ (`W=1024`, `B=20`), **`2.850x`** below $2^{20}$ (`cert = 0.025358`, `mid_err = 0.000010`, `smooth_err = 0.001453`); at $n=24$ (`W=4096`, `B=20`), **`14.638x`** below $2^{24}$ (`cert = 0.024781`, `mid_err = 0.000090`, `smooth_err = 0.000071`).

#### Table 1B: Scaling Across $n = 16 \to 24$ at Exponential Weights $W = 2^{n/2}$ (Full Op Accounting)

| $n$ | $2^n$ | $W = 2^{n/2}$ | `Exact-Fenwick` ($s_1=2$) Speedup vs $2^n$ (`Exact Err`) | `Quantile-Tensor` ($s_1=3, B=20$) Speedup vs $2^n$ | Certified Err | Exact Midpoint Err | Uncertified Smooth Err |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `16` | `65,536` | `256` | `1.535x` (`0.000000`) | `0.233x` (pre-crossover) | `0.027405` | `0.000336` | `0.000607` |
| `18` | `262,144` | `512` | `2.786x` (`0.000000`) | `0.508x` (pre-crossover) | `0.033667` | `0.000978` | `0.000624` |
| `20` | `1,048,576` | `1,024` | `5.097x` (`0.000000`) | **`1.035x`** (crosses $< 2^n$) | `0.032845` | `0.000560` | `0.000365` |
| `22` | `4,194,304` | `2,048` | `9.413x` (`0.000000`) | **`2.088x`** | `0.033380` | `0.000313` | `0.000017` |
| `24` | `16,777,216` | `4,096` | **`17.461x`** (`0.000000`) | **`4.385x`** | `0.036271` | `0.000127` | `0.000337` |

Under full elementary-op accounting, `Quantile-Tensor-MITM` crosses strictly below raw $2^n$ at **$n = 20$** and doubles its speedup every $+2$ bits (`1.035x -> 2.088x -> 4.385x`).

---

### 1.3 Sharp Wall 1B Phase Transition & Link to `WilliamsBridge` / $S_2^p$ / $O_2^p$ `[Proved + Empirical]`

#### Table 1C: Bottom-Width Wall 1B Sweep ($n = 24$, $W = 2^{12}$, `Quantile-Tensor` $B = 12$)

| Bottom Width $s_1$ | Algorithm | Status | Tensor Cells | Total Ops | `ops / 2^24` | Speedup vs $2^{24}$ |
|---:|---|---|---:|---:|---:|---:|
| `2` | `Exact-Fenwick-MITM` | **`SUB_2N_EXACT`** | `0` | `961,361` | **`0.0573`** | **`17.452x`** |
| `3` | `Quantile-Tensor-MITM` | **`SUB_2N_CERTIFIED`** | `2,197` | `2,301,265` | **`0.1372`** | **`7.290x`** |
| `4` | `Quantile-Tensor-MITM` | **`SUB_2N_CERTIFIED`** | `28,561` | `13,966,046` | **`0.8324`** | **`1.201x`** |
| `5` | `Quantile-Tensor-MITM` | **`ABOVE_2N_OPS`** | `371,293` | `63,289,589` | **`3.7724`** | `0.265x` |
| `6` | `Quantile-Tensor-MITM` | **`WALL_1B_TENSOR_BLOWUP`** | `4,826,809` | `138,537,338` *(projected, aborted > cap)* | **`8.2575`** | `0.121x` |

- **High-Width $\mathbf{TC}^0$ Negative Control (`Nonlinear_SPN_Carry` at $n = 16, 20$):** Lies inside $\mathbf{TC}^0$, yet mixes left/right halves across many intermediate gates (`31/32` at $n=16$, `32/32` at $n=20$ distinct sampled split rows), leaving `has_small_s1_ltf_cut = False` (`WALL_1B_1C_HIGH_WIDTH_NEGATIVE_CONTROL`).
- **Exact Scope Relative to `PnPFrontierBridge.WilliamsBridge` / $S_2^p$ / $O_2^p$:**
  - In Lean (`PnPFrontierBridge/WilliamsBridge.lean`), `HasFastCAPP` states the abstract budget inequality `T_fast n < 2 ^ n`, while `williams_algo_to_lb_contradiction` is a modus ponens requiring `NTimeHierarchyHyp`, `HasFastCAPP`, `HasEasyWitness`, and **`HasSuccinctCookLevin`**.
  - For our Word-RAM `Quantile-Tensor-MITM` bound $\max\big(2^{n/2} \cdot s_1 n \cdot 3^{s_1},\; 2 s_1 (2 \lceil s_1 / (2\varepsilon) \rceil)^{s_1}\big)$ at $\varepsilon = 0.05$, the exact numerical threshold for $2^{n - n^{1/3}}$ (resp. $2^{0.9n}$) is:
    - $n = 64$: $s_1 \le 7$ (resp. $7$);
    - $n = 256$: $s_1 \le 26$ (resp. $25$);
    - $n = 1024$: $s_1 \le 92$ (resp. $85$);
    - $n = 4096$: $s_1 \le 321$ (resp. $293$).
    Asymptotically, solving $s_1 \log_2(s_1/\varepsilon) \le n - n^\alpha$ gives $s_1 = \Theta(n / \log(n/\varepsilon))$ (with $s_1 \log_2(s_1/\varepsilon) \approx s_1 \log_2(n/(\varepsilon \log n))$, slightly above $n / \log_2(n/\varepsilon)$ by a $\frac{\log(n/\varepsilon)}{\log(n/(\varepsilon\log n))}$ factor).
  - **Honest Obstruction:** Because circuits restricted to $s_1 \le O(n / \log n)$ bottom threshold gates cannot represent general succinct Cook–Levin verifiers (`HasSuccinctCookLevin` requires superlinear $s_1 = n^{1+\delta}$), **no new $\mathbf{NEXP}$, $\mathbf{NQP}$, or $S_2^p / O_2^p$ circuit lower bound follows from Theorem 1 alone**. General $\mathbf{TC}^0$ `FastCAPP` remains `[Open]` at **Wall 1B** ($s_1 = \omega(n/\log n)$).

---

## 2. Part 2 — Attacking `PNP2` Theorem A3 $\to$ Theorem A4 (Conservation Tradeoffs of Locally Blind Recovery)

In `PNP2` Probe A ([`probe-a-anti-choprs-locality.md`](../2026-12-06-pnp-probes/probe-a-anti-choprs-locality.md)), Theorem A2 escaped CHOPRS $m$-local kernelization via linear dual-distance masking $y = c \oplus \mathrm{tt}$ (`Perm_RM(2,5)`), while Theorem A3 noted parity overhead in global recovery. We separate **bit/syndrome recovery** from **deciding `GapMCSP` membership** and establish a sharp three-part conservation result (`Theorem A4a–c`).

### 2.1 Theorem A4a — Universal Nonlinear Exact $t$-Wise Blindness Obstruction `[Proved + Conditional + Certificate]`

**Statement.** *Let $\mathcal{P}_1, \mathcal{P}_0$ be ANY two distributions on $\{0,1\}^{N'}$ (from linear or arbitrarily nonlinear encodings) that are **exact $t$-wise locally indistinguishable**: $\pi_S(\mathcal{P}_1) = \pi_S(\mathcal{P}_0)$ for every $|S| \le t$. Let $D : \{0,1\}^{N'} \to \{0,1\}$ achieve global distinguishing advantage $\gamma := |\Pr_{\mathcal{P}_1}[D=1] - \Pr_{\mathcal{P}_0}[D=1]| > 0$. Then:*
1. *(Exact Elementary Core `[Proved]`):* Writing densities $\phi_b(y) := 2^{N'}\mathcal{P}_b(y)$, every Fourier difference of weight $\le t$ vanishes identically:
   $$\forall |S| \le t:\qquad \widehat{\phi_1}(S) - \widehat{\phi_0}(S) = \mathbb{E}_{\mathcal{P}_1}[\chi_S] - \mathbb{E}_{\mathcal{P}_0}[\chi_S] = 0.$$
   Hence $\mathbb{E}_{\mathcal{P}_1}[P] = \mathbb{E}_{\mathcal{P}_0}[P]$ for every real polynomial $P$ of degree $\le t$, forcing $\deg_{\mathbb{R}}(D) > t$, adaptive deterministic/randomized decision-tree query complexity $> t$, $\inf_{\deg(P) \le t} \|D - P\|_\infty \ge \gamma/2$, and $\mathbb{E}_{\mathcal{P}_0}[P_{\text{hi}} - P_{\text{lo}}] \ge \gamma$ for all degree-$\le t$ sandwiching polynomials $P_{\text{lo}} \le D \le P_{\text{hi}}$.
2. *(Circuit-Class Exclusions `[Conditional on cited theorems]`):* When $\mathcal{P}_0 = U_{N'}$ (or both are $t$-wise uniform):
   - By **Braverman (2010)** as tightened by **Tal (CCC 2017)**, $r(S, d, \gamma) = O(\log(S/\gamma))^{3d + 3}$-wise independence $\gamma$-fools depth-$d$, size-$S$ $\mathbf{AC}^0$ circuits (matching the conjectured $O(\log^{d-1} S \cdot \log(1/\gamma))$ optimum up to a constant factor in the depth exponent); hence any depth-$d$ $\mathbf{AC}^0$ distinguisher requires size $S \ge \gamma \cdot 2^{\Omega(t^{1/(3d+3)})}$ (super-polynomial once $t = \omega((\log N')^{3d+3})$);
   - By **DGJSV (2010)**, any single LTF (depth-1 $\mathbf{TC}^0$) is $\gamma$-fooled once $t = \Omega(\gamma^{-2} \log^2(1/\gamma))$.
   - *Explicit Scope Boundary:* Theorem A4a does **not** exclude $\mathbf{AC}^0[p]$ for odd prime $p$, $\mathbf{AC}^0 \circ \mathsf{MAJ}$, or depth-2 $\mathbf{TC}^0$.
3. *(Linear Syndrome-Computation Refinement of `PNP2` Theorem A3 `[Proved]`):* Specifically for **linear** dual-distance codes ($y = c \oplus \mathrm{tt}$), **computing the syndrome vector** $y \mapsto H_{\text{mask}} \cdot y$ requires only **depth-1 $\mathbf{AC}^0[2]$** (`16` parity gates on `Perm_RM(2,5)`) $\subseteq$ **depth-2 $\mathbf{TC}^0$** (`<= 528` threshold gates via the verified exact identity $\bigoplus_{i=1}^w y_i = \sum_{k=1}^w (-1)^{k+1} \mathbf{1}[\sum y_i \ge k]$), NOT full $\mathbf{NC}^1$. This upper bound applies strictly to linear syndrome computation, **not** to deciding `GapMCSP` membership $H_{\text{mask}} y \in H(Y)$ (deciding MCSP itself requires size $\exp(N^{0.49/d})$ in $\mathbf{AC}^0[p]$ per **Golovnev et al., ICALP 2019**) and makes no minimality claim over nonlinear codes. $\square$

**Exhaustive Nonlinear Certificate (`Nordstrom–Robinson (16, 256, 6)` + `EvenParity` Decay):**
- Built from the self-dual $\mathbb{Z}_4$-linear octacode $\mathcal{O}_8$ + Gray map: exact size `256`, exact `d = 6`, **`21,504` XOR pairs outside the code** (proved nonlinear), and exhaustive FWHT certifying **`0` max Fourier magnitude across all `6,884` subsets of weight $1 \le |S| \le 5$**, exact `d^\perp = 6` (`448` fractional weight-6 coefficients summing to MacWilliams dual energy $A_6^\perp = 112.0$).
- Against `NR16` vs $U_{16}$: degree-5 polynomial adv = **`0.0`**, adaptive depth-5 decision-tree adv = **`0.0`**, `MAJ_16` adv = **`0.039597`**, 20 random LTFs mean/max adv = **`0.014336 / 0.042725`**, derived 5-local Bayes acc = **`0.5000`**, global membership balanced acc = **`0.998047`**.
- Against `EvenParity` vs `OddParity` ($t = N'-1$), `MAJ_{N'}` advantage equals $\binom{N'}{N'/2}/2^{N'} \sim \sqrt{2/(\pi N')}$ exact to $10^{-12}$ across $N' = 8, 12, 16, 20, 24$ (`0.273438 -> 0.225586 -> 0.196381 -> 0.176197 -> 0.161180`).

---

### 2.2 Theorem A4b — Parity-Free Bit-Recovery Escapes Under $\delta$-Approximate Blindness `[Proved + Empirical]`

Relaxing exact blindness ($\delta = 0$) to **$\delta$-approximate** $t$-wise blindness ($\mathrm{TV}(\pi_S(\mathcal{P}_1), \pi_S(\mathcal{P}_0)) \le \delta$ for all $|S| \le t$) eliminates parity from the **truth-table bit-recovery step** (leaving the downstream `GapMCSP` decision as an external step):

1. **Scheme 1 — `Noisy-Repetition MAJ` (Depth-1 $\mathbf{TC}^0$ Bit Recovery, ZERO Parities):**
   Encode each bit $\mathrm{tt}_i$ into $R$ i.i.d. bits $y_{i,j} \sim \mathrm{Bern}(1/2 + (2\mathrm{tt}_i - 1)\eta)$ with $\eta = \delta / (2\sqrt{t})$ and exact Hoeffding $R = \lceil \ln(20 N) / (2 \eta^2) \rceil$ (next odd integer, guaranteeing $N$-bit union bound $\le 0.05$). By Hellinger tensorization across ANY $t$ coordinates (even spanning multiple blocks), $\mathrm{TV}_t \le \sqrt{1 - (1 - 4\eta^2)^t} \le 2\eta\sqrt{t} = \delta$.
   - *Exact Binomial Verification (`N=8, t=8, delta=0.10, R=8121`, zero normal approximations):* Exact $\mathrm{TV}_8 = \mathbf{0.077243} \le 0.10$; Hoeffding 8-bit union bound = `0.049977`; exact binomial single-bit `MAJ_{8121}` accuracy = **`0.999282`** (advantage **`0.998563`**); exact full 8-bit recovery probability = **`0.994268`** (`64/64` simulated YES recovery & `64/64` post-recovery lookup NO rejection).
   - *Concrete `Tribes` Witness (illustrating Russo–Margulis):* On the identical `8,121` noisy bits, balanced depth-2 `Tribes(w=11, m=738)` achieves advantage only **`0.194991`**; generally, Russo–Margulis + LMN/Boppana total-influence bound $I(D) = O((\log S)^{d-1})$ implies depth-$d$ $\mathbf{AC}^0$ distinguishing $\mathrm{Bern}(1/2 \pm \eta)^R$ needs $S \ge 2^{\Omega((t^{1/2}/\delta)^{1/(d-1)})}$ `[Conditional on cited theorem]`.
2. **Scheme 2 — `Planted-Tribe` (Depth-3 $\mathbf{AC}^0$ `AND_r o OR_m o AND_w` Bit Recovery, ZERO Parities & ZERO MAJ):**
   Encode each bit $\mathrm{tt}_i$ into $r$ blocks of $m = \lceil t/\delta \rceil$ disjoint tribes of width $w = \lceil \log_2(2m) \rceil$ ($N' = N r m w$); sample all bits uniformly, and if $\mathrm{tt}_i = 1$, overwrite one random tribe $j^*_{i,\ell} \in [m]$ per block with $1^w$.
   - *Exact Coupling Proof:* Coupling $\mathcal{M}(\mathrm{tt})$ and $U_{N'}$ outside planted tribes, any $t$-window $S$ allocates $t_{i,\ell}$ queries to block $(i,\ell)$ ($\sum t_{i,\ell} = t$), hitting $j^*_{i,\ell}$ with probability $\le t_{i,\ell}/m$, so $\mathrm{TV}(\pi_S(\mathcal{M}(\mathrm{tt})), U_t) \le t/m \le \delta$ for ALL $\mathrm{tt}$ and $|S| \le t$.
   - *Bit-Recovery Guarantee:* Every `1`-bit achieves **`1.0000` one-sided completeness**; every `0`-bit has single-block FP $= 1 - (1 - 2^{-w})^m \le 0.5$ universally for all $m \ge 1$ ($\le 0.40$ for $m \ge 16$), so $r$ repetitions bound full-$N$-bit error by $N \cdot (1 - (1-2^{-w})^m)^r$.
   - *Verified on Two Instances (`N=16, delta=0.05, r=10`):*
     - **$t = 8$ (`m=160, w=9`):** coupling $\mathrm{TV}_8 \le 0.05$ (`0.006226` single-tribe, `0.006836` 8-distinct-tribes), full-TT error bound `3.13e-05`, **`1.0000` per-1-bit completeness**, **`1.0000` (`70/70`) exact full-TT recovery**, **`1.0000` post-recovery lookup balanced acc**.
     - **$t = 16 > w = 10$ (`m=320, w=10`, inside Theorem A4c's $w \le t$ regime!):** coupling $\mathrm{TV}_{16} \le 0.05$ (`0.003122` single-tribe, `0.004910` 16-distinct-tribes), full-TT error bound `3.12e-05`, **`1.0000` per-1-bit completeness**, **`1.0000` (`70/70`) exact full-TT recovery**.

---

### 2.3 Theorem A4c — Union-Bounded DNF Wall, Linear-Fraction Kill & Conditional Padding Observation

1. **Theorem A4c (Union-Bounded Width-$\le w$ DNF Rate Lower Bound `[Proved]`):**
   *Let $D = \bigvee_{j=1}^M T_j$ be any $M$-term width-$\le w$ DNF ($w \le t$) with union-bound mass $\mu_U := \sum_{j=1}^M \Pr_U[T_j = 1]$. If a $\delta$-approximate $t$-wise uniform distribution $\mathcal{P}_1$ achieves $\Pr_{\mathcal{P}_1}[D = 1] - \mu_U \ge \gamma > 0$, then partitioning the $M$ terms into $L = \lceil M / \lfloor t/w \rfloor \rceil$ groups of width $\le t$ gives $\Pr_{\mathcal{P}_1}[D=1] \le \sum_{\ell=1}^L (\Pr_U[G_\ell = 1] + \delta) \le \mu_U + L\delta$, hence*
   $$\delta \ge \frac{\gamma}{\lceil M / \lfloor t/w \rfloor \rceil} \implies M \cdot w \ge \Omega\!\left(\frac{\gamma \cdot t}{\delta}\right).$$
   *(Applies directly to disjoint/low-overlap DNFs with $w \le t$, including our verified $t=16, m=320, w=10$ `Planted-Tribe` block where $\delta_{\text{lb}} = 0.002148 \le \delta_{\text{ub}} = 0.05$, ratio `23.27x`; does not bound general heavily-overlapping DNFs with $\mu_U \ge 1$ or general depth-$d$ $\mathbf{AC}^0$ at $\delta > 0$, which stays `[Open]`.)*
2. **Constant-Rate Window Kill (`t = 0.5 * N'` `[Certificate]`):** Querying half of a 1-bit block collapses both parity-free schemes (`Planted-Tribe` exact $\mathrm{TV} = \mathbf{0.427607}$; `Noisy-Repetition` exact binomial $\mathrm{TV} = \mathbf{0.975797}$).
3. **Conditional Scaling Observation (Magnification Padding Collapse):** To blind against $t = N^\alpha$ with $\delta = N^{-\beta}$, `Planted-Tribe` scales $N' = \tilde{\Theta}(N^{1 + \alpha + \beta})$ and `Noisy-Repetition` scales $N' = \tilde{\Theta}(N^{1 + \alpha + 2\beta})$. An inherited lower bound $N^{1 + \varepsilon_{\text{mag}}}$ becomes $(N')^{(1+\varepsilon_{\text{mag}})/(1+\alpha+\beta)}$, collapsing below linear size $O(N')$ **whenever $\alpha + \beta > \varepsilon_{\text{mag}}$** (e.g. for $\varepsilon_{\text{mag}} = 0.05$: preserved at `1.0194` when $\alpha=0.02, \beta=0.01$, collapsed to **`0.9130 < 1`** when $\alpha=0.10, \beta=0.05$, and **`0.7000 < 1`** when $\alpha=0.25, \beta=0.25$).

#### Summary Tradeoff Table (Bit/Syndrome Recovery Layer)

| Scheme | Recovery / Extraction Class | Exact $\delta = 0$? | Near-Linear Rate $N' = \tilde{O}(N)$? | Polynomial $t = N^\alpha$ Blindness? | Magnification Status |
|---|---|---:|---:|---:|---|
| **GV Linear Dual-Distance Codes** (`PNP2` Thm A2–A3; finite witness `Perm_RM(2,5)`, $d^\perp=8$) | Depth-1 $\mathbf{AC}^0[2] \subseteq \mathbf{TC}^0_2$ (syndrome $H y$ only) | **YES** | **YES** ($N' = N$) | **YES** (GV codes, $N \ge 1024$) | `[Open]` (rate preserved; parity survival open per `PNP2` Thm A3) |
| **`Noisy-Repetition` (Thm A4b)** | Depth-1 $\mathbf{TC}^0$ (`MAJ`, 0 parities) | NO ($\delta > 0$) | **NO** ($\tilde{\Omega}(N^{1+\alpha+2\beta})$) | YES (for fixed $N^\alpha$) | Collapses when $\alpha + 2\beta > \varepsilon_{\text{mag}}$ |
| **`Planted-Tribe` (Thm A4b)** | Depth-3 $\mathbf{AC}^0$ (0 parities, 0 MAJ) | NO ($\delta > 0$) | **NO** ($\tilde{\Omega}(N^{1+\alpha+\beta})$) | YES (for fixed $N^\alpha$) | Collapses when $\alpha + \beta > \varepsilon_{\text{mag}}$ |
| **Exact-Blindness Exclusion (`Thm A4a`)** | $\mathbf{AC}^0$ or Depth-1 $\mathbf{TC}^0$ | **YES** | *(any rate)* | **YES** ($t = \omega((\log N')^{3d+3})$) | **Excluded** `[Conditional on Tal 2017 & DGJSV 2010]` (general $\delta > 0$ $\mathbf{AC}^0$ `[Open]`) |

---

## 3. Reproduction & Verification (`EXACT_LEAN=0`)

- Part 1 Lab (`8.99s`): `python3 -B -O -W error experiments/tc0-whitebox-capp-lab/tc0_whitebox_fastcapp_lab.py` → [`tc0_whitebox_fastcapp.json`](../../experiments/tc0-whitebox-capp-lab/results/tc0_whitebox_fastcapp.json)
- Part 2 Lab (`2.97s`): `python3 -B -O -W error experiments/tc0-whitebox-capp-lab/anti_choprs_parity_barrier_lab.py` → [`anti_choprs_parity_barrier.json`](../../experiments/tc0-whitebox-capp-lab/results/anti_choprs_parity_barrier.json)
- Regression & Doc-vs-JSON Lock Suite: `python3 -B -O -W error experiments/tc0-whitebox-capp-lab/test_tc0_whitebox_capp_lab.py -v`
- Adversarial Audit Log: [`ADVERSARIAL-REVIEW-NOTES.md`](./ADVERSARIAL-REVIEW-NOTES.md)
