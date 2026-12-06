# TC0-2: Breaking the $s_1 = O(n / \log n)$ Dense Tensor Wall Toward Linear Bottom Width $s_1 = \Omega(n)$ & Superlinear Wires $w = n^{1+\delta}$ in White-Box $\mathbf{TC}^0$ `FastCAPP`

*Workstream `TC0-2` (Tier-2 Breakthrough Line B, Board `order: 226`) · 6 December 2026 · Seeing the Way (`见道`) · Anchored on Ren's 6 Dec 23:12 WIB dual-track launch directive ("我们可以双线同时推进。") off local `main` `a05d0aabbe` · Strictly `EXACT_LEAN=0` & strictly local per `AGENTS.md` Rule 7*

> **Epistemic Status & Charter (`AGENTS.md` Rules 1 & 2):**
> - **`[Proved]`**: Self-contained mathematical proof below from stated premises.
> - **`[Conditional on cited theorem]`**: Invokes an established published result explicitly (Caro–Wei / Turán; Hoeffding 1963; Shevtsova 2011 sharp Berry–Esseen $C_{\text{BE}} = 0.5600$; Servedio 2007 / DGJSV 2010 Critical-Index Junta Lemma; Buck 1943 / Zaslavsky 1975 hyperplane arrangement bound; Matoušek 1992 constant-dimension simplicial partition tree; Impagliazzo–Paturi–Schneider FOCS 2013; Chen–Santhanam–Srinivasan CCC 2016; Tell STOC 2018; Chen–Tell STOC 2019).
> - **`[Certificate]`**: Strictly independent non-circular exact ground-truth cross-checks (`5/5` direct dot-product vs Gray-code brute-force matches at $n = 16$; `16/16` exact integer soundness checks `sure_ones <= exact_sat <= 2^n - sure_zeros` across all 3 routes at $n = 16, 20$; exact integer rational basis reconstruction over $\mathbb{Q}$).
> - **`[Empirical]`**: Deterministic benchmarks under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error` in [`tc0_2_linear_width_capp.json`](../../experiments/tc0-2-linear-width-capp-lab/results/tc0_2_linear_width_capp.json).
> - **`[Open]`**: Unsolved complexity boundary. **What is NOT proved:** Neither this report nor any experiment proves $\mathbf{NEXP} \not\subseteq \mathbf{TC}^0$ for general polynomial-size circuits, $\mathbf{NP} \not\subseteq \mathbf{P}/\mathrm{poly}$, or that an $\mathbf{NEXP}$ separation entails an $\mathbf{NP}$ separation ([`WilliamsBridge.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WilliamsBridge.lean)).
> - **Hard-Forbidden List Strictly Observed:** Zero $2^n$ truth-table materialization in any online estimator; zero offline $2^{n/2} \times 2^{n/2}$ SVD pretending to be fast CAPP; zero repetition of `TC0-1`'s dense $(2B)^{s_1}$ tensor (already proved & Lean-checked in [`WhiteBoxTC0FastCAPP.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean)); zero randomized Monte Carlo masquerading as deterministic CAPP; zero $n=12$ asymptotic bluffs.

---

## 0. Executive Summary (Binary Exit Gate: Outcome A Breakthrough + Sharp Outcome B Wall 1B-2)

In [`TC0-1`](../2026-12-06-tc0-whitebox-capp/TC0-1-WHITEBOX-FASTCAPP-AND-THEOREM-A4.md) (and its Lean 4 formalization [`WhiteBoxTC0FastCAPP.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean)), `Quantile-Tensor-MITM` eliminated the weight wall ($W$ up to $2^{n/2}$ in Word-RAM) but hit **Wall 1B** at $s_1 = O(n / \log(n/\varepsilon))$ because it allocated a dense $(2B)^{s_1}$ prefix-sum tensor and queried $3^{s_1}$ Kleene states—failing at $s_1 = 5$ (`3.77x` brute force) and allocating `4,826,809` cells at $s_1 = 6$ for $n = 24$.

`TC0-2` **breaks Wall 1B directly** along **both** Outcome A (proved deterministic online white-box FastCAPP achieving $2^{n - n^\gamma}$ at linear bottom width $s_1 = \Omega(n)$ and superlinear wires $w = n^{1+\delta}$ across $n = 20, 24, 28$ and $s_1 = 5, 6, 8, 12, 16, 24$) **and** Outcome B (sharp mathematical + adversarial characterization of **Wall 1B-2**, the exact remaining obstruction separating structured/sparse-wire/low-rank/low-critical-index $\mathbf{TC}^0$ from general dense full-rank regular $\mathbf{TC}^0$ and $\mathbf{NEXP} \not\subseteq \mathbf{TC}^0$):

| Route | Core Mechanism | Asymptotic Frontier (Word-RAM; $\times O(\log(nW))$ bit) | Verified Empirical Highlights ($n = 24, 28$; $W = 2^{n/2}$; Full Op Accounting) | Sharp Failure Boundary |
|---|---|---|---|---|
| **Route 1A (`IS-Collapse`, Thm 1A)** | Greedy min-degree independent set $K$ of co-occurrence graph $G_C$ collapses every Layer-1 gate on $K$ to a constant or single literal $\implies$ single exact 1D MITM ($d=2$) / 2D Fenwick ($d=3, s_2 \le 2$) per degree-sorted Gray-code leaf | **Exact `0.0` err:** $O^*(2^{n - \frac{n}{2(1+D_2)}})$ where $D_2 = \frac{1}{n}\sum d_j(d_j-1)$. Constant fan-in $d_0$: **$s_1 = n^{1+\delta}$** ($\delta < 1$) in $2^{n - \Omega(n^{1-\delta})}$. Balanced fan-in $d = n^\delta$, $s_1 = \Theta(n)$: **$w = n^{1+\delta}$** ($\delta < 1/2$) in $2^{n - \Omega(n^{1-2\delta})}$ | **ALL `15/15` ($d=2$) & `6/6` ($d=3$) rows `EXACT_SUB_2N` (`0.0` err):** at $n=28, W=2^{14}$: $s_1=6 \implies$ **`25,764.033x`**, $s_1=16, w=64 \implies$ **`122.718x`**, $s_1=24, w=72 \implies$ **`75.778x`** ($d=2$); $s_1=16, s_2=2 \implies$ **`67.431x`** ($d=3$). At $n=24, s_1=24, w=72 \implies$ **`9.722x`** | Fails once $D_2 = \Omega(n)$ (e.g. dense $G_C = K_n \implies |K|=1$) |
| **Route 1B (`CI-BranchPrune` & `Derandomized-RR-CI`, Thm 1B)** | Deterministic critical-index heavy-variable + hub branching, exact Kleene absorption, arbitrary-precision integer-safe Hoeffding tail freezing, and Method-of-Conditional-Expectations $p$-restriction | **Certified err $\le \varepsilon$** on **arbitrary unbalanced fan-ins** $w = n^{1+\delta}$: **$2^{n - \tilde{\Omega}(n^{1-8\delta})}$** ($\delta < 1/8$, arbitrary $W$, `[Cond. on Servedio 2007]`), **$2^{n - \tilde{\Omega}(n^{1-5\delta})}$** ($\delta < 1/5$, general regular gates, no fan-in gap), & **$2^{n - \tilde{\Omega}(n^{1-4\delta})}$** ($\delta < 1/4$, regular with $d_j \ge 1/p$ gap) | **Unbalanced mixed-fan-in (`5/6` low-CI rows `SUB_2N_CERTIFIED`):** at $n=28$, $s_1=14, w=92 \implies$ **`7.474x`**, $s_1=22, w=116$ ($\log_{28} w = 1.427$) $\implies$ **`6.048x`**; uniform-heavy control activates `592` Hoeffding freezes + `15,250` aborts. **Non-dictator dense heavy-CI ($w=s_1 n$):** at $n=24, d=2$, $s_1=6..16 \implies$ **`15.961x`–`3.762x`** (`cert <= 9e-6`); $n=24, d=3, s_1=6, 16 \implies$ **`5.746x`**, **`1.563x`**; $n=28, d=2, s_1=8 \implies$ **`15.369x`** (`cert 1.3e-5`) | Fails on dense regular high-critical-index circuits once $s_1 = \Omega(n / \log^{3/2}(n/\varepsilon))$ (1-gate leaf: $s_1 = \Omega(\sqrt{n/\log n})$) |
| **Route 2 (`Latent-1D` & `OneSided-TightKD`, Thm 2A–2B)** | Exact rational Gaussian elimination over $\mathbb{Q}$ extracts exact rank $r = \mathrm{rank}(W_1)$ + integer-cleared basis; 1D arrangement sweep ($r=1$) & One-Sided Tight-Bound KD-tree Kleene ($r \ge 2$, **0 empty cells**, **0 $3^{s_1}$ table**) | **$r=1$ exact:** $O(s_1 (n + S_{\text{up}}) 2^{n/2})$ for arbitrary $s_1, d \ge 2, W$. **Fixed constant rank $r = O(1)$ certified:** $\tilde{O}_r(2^{n/2} s_1 (s_1/\varepsilon)^{r-1})$ `[Cond. on Matoušek 1992]`, beating $2^n$ at **arbitrary $s_1 = \mathrm{poly}(n)$** (in particular $s_1 = \Omega(n)$) | **Exact $r=1$ (`10/10` at $n=24,28$):** at $n=28, W=2^{14}$, $s_1=6..24 \implies$ **`62.397x`–`11.343x`** (`0.0` err, $p \in [0.424, 0.430]$). **Certified $r=2$:** beats $2^{24}$ at $s_1=6$ (`1.399x`, `cert 0.0399`) & $s_1=8$ (`1.394x`, `cert 0.0309`, `0` empty cells vs `430M` `TC0-1` cells!); beats $2^{28}$ at $s_1=6$ (`3.927x`, `cert 0.0234`). **Gaussian sketch counterexample:** fails by **`0.336426`** err vs Route 1B `0.0` err | Matoušek $c_r \ge 2^{\Omega(r)}$ fails around growing $r = O(\sqrt{n})$ (unit-const ceiling $r = O(n/\log(n/\varepsilon))$); median-split KD-trees lack worst-case diagonal crossing guarantees |
| **Route 3 (`Wall 1B-2` & `WilliamsBridge`, Thm 3A–3B)** | Adversarial `Dense-FullRank-Expander-THR2` ($w = s_1 n$, verified $r = s_1$, $\eta \le 2/\sqrt{n}$, $G_C = K_n$) + quantitative `WilliamsBridge` / `HasSuccinctCookLevin` ledger | Pinpoints exact wire/gate/rank phase boundary separating our $w = n^{1+\delta}$ (depth 2) / low-rank / low-CI breakthroughs from general $\mathbf{TC}^0$ (`HasSuccinctCookLevin` requires depth-independent $w = n^{1+\delta_0}$ or $n^k$) | At $n=24$, `Dense-FullRank-Expander` forces Route 1A $|K|=1$, Route 1B `cert = 0.497..0.500`, Route 2A `Dual-TightKD` `cert = 0.064 -> 0.500` across $s_1=3..12$, and saturates `3,538 / 4,096` (`86.38%` vs $\min(2^{12}, 2^{24})$) realizable patterns at $s_1=24$ | **Wall 1B-2 `[Open]`:** dense full-rank regular $\mathsf{THR} \circ \mathsf{THR}$ at $s_1 = \Theta(n), w = \Theta(n^2)$ & depth-independent $w = n^{1+\delta_0}$ |

---

## 1. Route 1 — Deterministic Independent-Set Collapse & Derandomized Restriction + Critical-Index Pruning

Let $C : \{0,1\}^n \to \{0,1\}$ be a depth-2 $\mathsf{THR} \circ \mathsf{THR}$ circuit
$$C(x) = \mathbf{1}\!\left[\sum_{j=1}^{s_1} c_j g_j(x) \ge \Theta\right], \qquad g_j(x) = \mathbf{1}\!\left[\langle w^{(j)}, x\rangle \ge \theta_j\right],$$
with arbitrary integer weights $w^{(j)} \in [-W, W]^n \cap \mathbb{Z}^n$, fan-ins $d_j := |\mathrm{supp}(w^{(j)})|$, and total bottom-layer wire count $w := \sum_{j=1}^{s_1} d_j$.

### 1.1 Theorem 1A: Exact Independent-Set Collapse (`IS-Collapse`) `[Proved]`

Define the bottom **co-occurrence graph** $G_C = ([n], E_C)$ where $\{i, i'\} \in E_C$ iff $\exists j \in [s_1]$ with $w^{(j)}_i \ne 0$ and $w^{(j)}_{i'} \ne 0$. Let $D_2 := \frac{1}{n} \sum_{j=1}^{s_1} d_j (d_j - 1)$.

**Theorem 1A (Exact Superlinear-Width / Superlinear-Wire `#SAT` & `FastCAPP`).** `[Proved]`
1. *(Deterministic Independent-Set Size):* Greedy minimum-degree elimination on $G_C$ runs in $O(w + \sum_{j=1}^{s_1} d_j^2 + n^2)$ time in sparse adjacency representation (or $O(s_1 n + \sum d_j^2 + n^2)$ when scanning dense length-$n$ vectors) and deterministically outputs an independent set $K \subseteq [n]$ satisfying
   $$|K| \ge \sum_{i=1}^n \frac{1}{1 + \deg_{G_C}(i)} \ge \frac{n}{1 + D_2}.$$
2. *(Exact Depth Collapse, Runtime & Working Space):* Let $E := [n] \setminus K$, sorted in ascending order of bottom-gate degree $\deg_E(i)$ so the most frequently flipped Gray-code bits touch the fewest gates (average Gray update $\le w / |E|$ per leaf when $|E| \ge 1$). For every $x_E \in \{0,1\}^{|E|}$ and every $j \in [s_1]$, $|\mathrm{supp}(w^{(j)}) \cap K| \le 1$, so $g_j(x_E, x_K) = b_{j,0}(x_E) + \delta_j(x_E) x_{k_j}$ is exact affine-linear in at most one variable of $K$. Substituting into the top threshold gate collapses $C(x_E, \cdot)$ on $K$ to a **single exact LTF** $\mathbf{1}[\langle u(x_E), x_K\rangle \ge \Theta'(x_E)]$, solved with **zero error** by 1D MITM in $O(|K| \cdot 2^{|K|/2})$ Word-RAM ops. Traversing $x_E$ in degree-sorted Gray-code order computes exact `#SAT` in Word-RAM time
   $$T_{\text{IS}}^{\text{Word-RAM}}(n, w, D_2) = O\!\left(s_1 n + \sum_{j=1}^{s_1} d_j^2 + 2^{n - |K|} \cdot \left(\frac{w}{\max(1, n - |K|)} + |K| \cdot 2^{|K|/2}\right)\right) = O^*\!\left(2^{n - |K|/2}\right) \le O^*\!\left(2^{n - \frac{n}{2(1 + D_2)}}\right).$$
   The **stateless** algorithm uses working space $O(w + 2^{|K|/2}) \ll 2^n$ (zero $2^n$ tables; bit complexity multiplies by $O(\log(nW))$). In our benchmark implementation, an optional exact memoization table `leaf_cache` caches deduplicated `(u, Theta')` pairs (with all hash-key ops counted honestly), using additional working space $O(\min(2^{|E|}, |\text{unique leaves}|) \cdot |K|) \ll 2^n$ (reported explicitly in Table 1A).
3. *(Depth-3 Extension):* For depth-3 $\mathsf{THR} \circ \mathsf{THR} \circ \mathsf{THR}$ with $s_2 \le 2$ middle gates, the exact same independent set $K$ collapses Layer 1 to literals on $K$, reducing each leaf $x_E$ to $s_2 \le 2$ LTFs on $K$, solved with **zero error** via 2D `Exact-Fenwick-MITM` in the identical $O^*(2^{n - |K|/2})$ Word-RAM bound.
4. *(Linear-Width & Superlinear-Wire Corollaries):*
   - **Constant fan-in $d_j \le d_0$, superlinear bottom width $s_1 = n^{1+\delta}$ ($\delta \in [0, 1)$, $w \le d_0 n^{1+\delta}$):** $D_2 \le d_0(d_0-1) n^\delta \implies |K| = \Omega(n^{1-\delta}) \implies T_{\text{IS}} = O^*(2^{n - \Omega(n^{1-\delta})})$ **exact**!
   - **Balanced fan-in $d_j = n^\delta$, linear bottom width $s_1 = \Theta(n)$ ($w = \Theta(n^{1+\delta})$, $\delta \in [0, 1/2)$):** $D_2 = \Theta(n^{2\delta}) \implies |K| = \Omega(n^{1-2\delta}) \implies T_{\text{IS}} = O^*(2^{n - \Omega(n^{1-2\delta})})$ **exact**!

*Proof.* Each gate $j$ adds at most $\binom{d_j}{2}$ edges to $G_C$, so $\sum_{i=1}^n \deg_{G_C}(i) = 2|E_C| \le \sum_{j=1}^{s_1} d_j(d_j - 1) = n D_2$. By the Caro–Wei theorem, greedy min-degree selection yields $|K| \ge \sum_{i=1}^n (1 + \deg_{G_C}(i))^{-1} \ge n / (1 + \bar{\Delta}(G_C)) \ge n / (1 + D_2)$ via Jensen's inequality on $t \mapsto (1+t)^{-1}$. Sorting $E = (e_0, \dots, e_{|E|-1})$ by ascending gate degree $\deg_E(e_0) \le \dots \le \deg_E(e_{|E|-1})$ ensures the total gate updates across the $2^{|E|} - 1$ Gray steps is $\sum_{r=0}^{|E|-1} 2^{|E|-1-r} \deg_E(e_r) \le \frac{2^{|E|}}{|E|} \sum_{r=0}^{|E|-1} \deg_E(e_r) \le 2^{|E|} \cdot (w / |E|)$ by Chebyshev's sum inequality. Since $|\mathrm{supp}(w^{(j)}) \cap K| \le 1$, each $g_j(x_E, x_K) = b_{j,0} + (b_{j,1} - b_{j,0}) x_{k_j}$ is exact affine-linear on $\{0,1\}^{|K|}$, collapsing $C(x_E, \cdot)$ to a single LTF on $|K|$ variables solved exactly in $O(|K| 2^{|K|/2})$ Word-RAM ops via split-half Gray enumeration + sorted two-pointer sweep (and for $d=3, s_2=2$, exact 2D Fenwick MITM). $\square$

---

### 1.2 Theorem 1B: Arbitrary-Precision Integer-Safe Hoeffding Freezing & Derandomized $p$-Restriction (`Derandomized-RR-CI`) `[Proved + Conditional on Cited Lemmas]`

`IS-Collapse` requires small $D_2 = \frac{1}{n}\sum d_j(d_j-1)$, which breaks if even a **single** bottom gate has fan-in $n$ ($d_1 = n \implies D_2 \ge n - 1$). To handle **arbitrary unbalanced fan-ins** (mixing dense high-fan-in gates with sparse gates, total bottom wires $w = n^{1+\delta}$) and **arbitrary weights $W$**, we combine a derandomized $p$-restriction with Servedio's critical-index heavy-variable separation and arbitrary-precision integer-safe Hoeffding tail freezing.

**Lemma 1B.1 (Exact Integer-Safe Hoeffding Gate-Freezing — Zero Independence Assumption Across Gates).** `[Proved]`
*At any partial assignment $x_E$ leaving free variables $F \subseteq [n]$, let $S_j(x_F) = c_j + \sum_{i \in F} w_{j,i} x_i$ with exact doubled deviation $\mathrm{diff}_2 := 2(c_j - \theta_j) + \sum_{i \in F} w_{j,i} \in \mathbb{Z}$ and $\|w_{j,F}\|_2^2 := \sum_{i \in F} w_{j,i}^2 > 0$. Define majority bit $b_j := \mathbf{1}[\mathrm{diff}_2 \ge 0]$ and exact doubled integer margin*
$$m_{2,j} := \begin{cases} -\mathrm{diff}_2 & \text{if } \mathrm{diff}_2 < 0 \;(b_j = 0), \\ \mathrm{diff}_2 + 2 & \text{if } \mathrm{diff}_2 \ge 0 \;(b_j = 1). \end{cases}$$
*Then $\Pr_{x_F \sim U_F}[g_j(x_E, x_F) \ne b_j] \le \delta_j := \exp(-m_{2,j}^2 / (2 \|w_{j,F}\|_2^2))$. For ANY subset $S_{\text{tail}} \subseteq [s_1]$ of arbitrarily correlated gates, the number of $x_F \in \{0,1\}^{|F|}$ where ANY gate in $S_{\text{tail}}$ disagrees with $b_j$ is at most $\lfloor 2^{|F|} \sum_{j \in S_{\text{tail}}} \delta_j \rfloor$.*

*Proof.* Each $Y_i := w_{j,i} x_i$ is independent and bounded in an interval of length $|w_{j,i}|$, with $\mu_j = c_j + \frac{1}{2}\sum_{i \in F} w_{j,i} = \theta_j + \mathrm{diff}_2 / 2$. Since $S_j, \theta_j \in \mathbb{Z}$, $S_j < \theta_j \iff S_j \le \theta_j - 1$, so the exact margin $t_j = m_{2,j}/2 > 0$ satisfies $2 t_j^2 / \|w_{j,F}\|_2^2 = m_{2,j}^2 / (2 \|w_{j,F}\|_2^2)$. Hoeffding (1963, Theorem 2) plus union bound across $S_{\text{tail}}$ completes the proof. In code (`_exact_hoeffding_tail_bound` & `_exact_ceil_leaf_bad`), $\mathrm{diff}_2$, $m_{2,j}^2$, floor-quantized exponent `q_fine = (num * 1024) // den` (capped at `700 * 1024`, returning $\exp(-700) > 0$, never `0.0`), and 53-bit fixed-point ceiling avoid all float64 cancellation even for $W = 2^{80} > 2^{52}$. $\square$

**Theorem 1B (Deterministic Derandomized $p$-Restriction + Critical-Index + Leaf `Q-MITM` for Arbitrary Unbalanced Wires $w = n^{1+\delta}$).** `[Proved for regular gates; Conditional on Servedio 2007 / DGJSV 2010 Critical-Index Junta Lemma for arbitrary weights]`
*Let $C$ be ANY depth-2 $\mathsf{THR} \circ \mathsf{THR}$ circuit on $n$ variables with arbitrary integer weights $W$, arbitrary bottom width $s_1$, and arbitrary unbalanced fan-ins summing to $w = n^{1+\delta}$ wires. Given target additive error $\varepsilon \in (0, 1/4)$, if every gate has $d_j \le 1$, set $K = [n]$ directly (exact 1D MITM in $O(n 2^{n/2})$). Otherwise pick fan-in cutoff $\Delta_{\text{hi}} \ge 2$ and retention probability $p \in (0, 1/16]$:*
1. *(Low/High Fan-In Split & Degree-2 Potential):* Classify gates into low-fan-in ($d_j \le \Delta_{\text{hi}}$) and high-fan-in ($d_j > \Delta_{\text{hi}}$, count $s_{\text{hi}} < w / \Delta_{\text{hi}}$). For each high-fan-in gate $g_j$, compute its critical index $\tau_j(\eta)$ (capped at $T(\eta, \delta_{\text{gate}})$), splitting its support into heavy variables $H_j$ ($|H_j| = \min(\tau_j, T)$) and tail $U_j$. Under $Z_i \sim \mathrm{Bern}(p)$ i.i.d. ($K = \{i : Z_i = 1\}$), define the explicit degree-$\le 2$ survival-potential upper bound (strictly positive since $\max_j d_j \ge 2$):
   $$\tilde{\Phi}(Z) := \sum_{j \text{ low}} \sum_{\{a,b\} \subseteq S_j} Z_a Z_b \;+\; \sum_{j \text{ hi}} \left(\sum_{i \in H_j} Z_i + \mathbf{1}[\tau_j \le T] \cdot \left[\sqrt{\frac{16 \ln(6 s_1/\varepsilon)}{\pi}}\!\left(\frac{\sqrt{p}}{2} + \frac{1}{2\sqrt{p}} \sum_{i \in U_j} \frac{w_{j,i}^2}{\|w_{j,U_j}\|_2^2} Z_i\right) + 2\sqrt{2} C_{\text{BE}} \eta_j\right] + \delta_{\text{gate}}\right),$$
   where $C_{\text{BE}} = 0.5600$ (Shevtsova 2011), $\delta_{\text{gate}} = \varepsilon / (6 s_1)$, and $\eta_j = \|w_{j, U_j}\|_\infty / \|w_{j, U_j}\|_2$. Whenever $r_j(K) := \|w_{j, U_j \cap K}\|_2^2 / \|w_{j, U_j}\|_2^2 \ge 1/2$, the linear surrogate exceeds $1/(4\sqrt{p}) \ge 1$; whenever $r_j(K) < 1/2$, $\|w_{j, U_j \cap E}\|_2 > \|w_{j, U_j}\|_2 / \sqrt{2}$, so $w_{j, U_j \cap E}$ is $(\sqrt{2}\eta_j)$-regular and Berry–Esseen bounds the Hoeffding-unfrozen survival probability of $g_j$ over $x_E \sim U_E$ by the bracketed term.
2. *(Polynomial-Time Method of Conditional Expectations Derandomization):* Setting $\Psi(Z) := \frac{\tilde{\Phi}(Z)}{2 \mathbb{E}[\tilde{\Phi}]} + e^{\alpha p n / 2} \prod_{i=1}^n e^{-\alpha Z_i}$ ($\alpha = \ln 2$, so $\mathbb{E}[e^{\alpha p n / 2 - \alpha \sum Z_i}] \le e^{-p n / 8} < 1/2$ for $p n \ge 6$), every conditional expectation $\mathbb{E}[\Psi(Z) \mid Z_1, \dots, Z_i]$ has an exact closed form computable in $O(w \Delta_{\text{hi}})$ ops. Stepping $i = 1, \dots, n$ deterministically constructs $K \subseteq [n]$ with **both** $|K| \ge \frac{1}{2} p n$ **and** $\mathbb{E}_{x_E}[s'_{\text{surv}}(K, x_E)] \le \tilde{\Phi}(K) \le 2 \mathbb{E}[\tilde{\Phi}]$.
3. *(Certified Leaf Evaluation & Abort-on-Heavy-Leaf Soundness):* For each $x_E \in \{0,1\}^{n - |K|}$, gates with $\le 1$ variable in $K$ collapse into the top LTF; multi-variable gates in $K$ are exact-fixed or Hoeffding-frozen (Lemma 1B.1, total leaf tail error $\le \varepsilon/6$). Leaves with $s'_{\text{surv}}(x_E) > s_{\max} := \lceil 6 \tilde{\Phi}(K) / \varepsilon \rceil$ (fraction $\le \varepsilon/6$ by Markov's inequality) are aborted in $O(s_1)$ ops as `ambig`; all good leaves ($s'_{\text{surv}} \le s_{\max}$) are solved by exact 1D/2D MITM ($s'_{\text{surv}} \le 1$) or `TC0-1` leaf `Quantile-Tensor-MITM` (error $\le \varepsilon/6$), certifying additive midpoint error $\le \varepsilon/2$ (sound interval width $\le \varepsilon$).
4. *(Three Exact Superlinear-Wire Regimes):* Balancing $\frac{1}{2}\Delta_{\text{hi}} w p^2$ against $(w/\Delta_{\text{hi}}) p_{\text{surv}}$ and requiring $s_{\max} \log_2(s_{\max}/\varepsilon) \le c_0 |K|$ yields deterministic Word-RAM runtime:
   - **General regular ($\pm 1$-weight / $\eta_j = O(d_j^{-1/2})$) gates, ZERO fan-in gap assumption:** Since any gate of fan-in $d_j > \Delta_{\text{hi}}$ has $\eta_j = O(d_j^{-1/2}) \le O(\Delta_{\text{hi}}^{-1/2})$, Berry–Esseen error $O(\Delta_{\text{hi}}^{-1/2})$ balances $\Delta_{\text{hi}} w p^2 = w \Delta_{\text{hi}}^{-3/2} \implies \Delta_{\text{hi}} = p^{-4/5}$, $\mathbb{E}[s'_{\text{surv}}] = O(w p^{6/5})$, and $p = \tilde{\Theta}((n/w)^5)$, giving **$2^{n - \tilde{\Omega}(n^{1 - 5\delta})}$ for ALL $\delta < 1/5$ ($w = n^{6/5 - \gamma}$)**.
   - **Regular high-fan-in gates with explicit fan-in gap ($d_j \ge 1/p$ for every high-fan-in gate, so $\eta_j \le \sqrt{p}$):** $p_{\text{surv}} = O(\sqrt{p \log(s_1/\varepsilon)})$ balances at $\Delta_{\text{hi}} = p^{-3/4}(\log n)^{1/4}$, $p = \tilde{\Theta}((n/w)^4)$, tightening to **$2^{n - \tilde{\Omega}(n^{1 - 4\delta})}$ for $\delta < 1/4$ ($w = n^{5/4 - \gamma}$)**.
   - **Arbitrary weights $W$ (no regularity or fan-in gap, `[Conditional on Servedio 2007 / DGJSV 2010]` with $\eta = p^{1/4}, T = \tilde{O}(p^{-1/2})$):** $p_{\text{surv}} = \tilde{O}(p^{1/4})$, $\Delta_{\text{hi}} = p^{-7/8}$, $p = \tilde{\Theta}((n/w)^8)$, giving **$2^{n - \tilde{\Omega}(n^{1 - 8\delta})}$ for ALL $\delta < 1/8$ ($w = n^{9/8 - \gamma}$)**. $\square$

*(Implementation-vs-Theory Transparency Note):* Our finite-$n$ benchmark implementation `derandomized_rr_ci_capp` implements the fixed-budget greedy marginal-cost MCE variant (taking explicit `target_k` with the exact $\mathbf{1}[\tau_j \le T]$ indicator) and solves good leaves with `n_surv <= 1` via exact 1D/2D MITM (plus a small-leaf Gray fallback for `n_surv <= 2, k <= 10`, aborting heavier leaves as `ambig`) rather than invoking `TC0-1`'s dense `Quantile-Tensor-MITM` inside each leaf. As shown in Table 1B, at $n \le 28$ this already achieves `7.474x`–`6.048x` speedups on mixed unbalanced circuits with `2` superincreasing dense gates + `12`–`20` sparse gates (`w = 92..116`; note finite ratio $\log_{28}(116) = 1.427$ is finite-$n$ density, not asymptotic superlinearity), while the uniform-heavy control row at $n = 28, K = 14$ explicitly exercises `592` Hoeffding freezes and `15,250` heavy-leaf aborts.

---

### 1.3 Empirical Verification of Route 1 ($n = 20, 24, 28$; $s_1 = 5 \dots 24$; $W = 2^{n/2}$) `[Certificate + Empirical]`

#### Table 1A: Route 1A (`IS-Collapse`, Exact `0.0` Error, Arbitrary $W = 2^{n/2}$) — Strictly Past `TC0-1`'s $s_1 = 4$ Wall

| $n$ | Depth $d$ | $s_1$ (`s_2`) | Bottom Wires $w$ ($\log_n w$) | Greedy $|K|$ | Unique Leaf Cache | Exact $\Pr[C=1]$ | Total Ops | Speedup vs $2^n$ (`vs Brute Wires`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `24` | `2` | `5` | `15` (`0.852`) | `17` | `9` | `0.500000` | `9,410` | **`1,782.913x`** (`35,658x`) |
| `24` | `2` | `6` | `18` (`0.910`) | `17` | `8` | `0.656250` | `9,118` | **`1,840.011x`** (`44,160x`) |
| `24` | `2` | `8` | `24` (`1.000`) | `15` | `89` | `0.623779` | `39,587` | **`423.806x`** (`13,562x`) |
| `24` | `2` | `12` | `36` (`1.128`) | `13` | `142` | `0.612152` | `133,596` | **`125.582x`** (`6,028x`) |
| `24` | `2` | `16` | `48` (`1.218`) | `11` | `967` | `0.597138` | `713,451` | **`23.516x`** (`1,505x`) |
| `24` | `2` | **`24`** | **`72` (`1.346`)** | `9` | `494` | `0.578323` | `1,725,778` | **`9.722x`** (`933x`) |
| `28` | `2` | `5` | `15` (`0.813`) | `21` | `32` | `0.500000` | `13,915` | **`19,291.086x`** (`385,822x`) |
| `28` | `2` | `6` | `18` (`0.867`) | `21` | `11` | `0.671875` | `10,419` | **`25,764.033x`** (`618,337x`) |
| `28` | `2` | `8` | `24` (`0.954`) | `19` | `137` | `0.628906` | `50,200` | **`5,347.320x`** (`171,114x`) |
| `28` | `2` | `12` | `36` (`1.075`) | `15` | `28` | `0.612061` | `467,212` | **`574.547x`** (`27,578x`) |
| `28` | `2` | `16` | `48` (`1.162`) | `15` | `588` | `0.603722` | `599,856` | **`447.500x`** (`28,640x`) |
| `28` | `2` | `16` (`f=4`) | **`64` (`1.248`)** | `13` | `1,717` | `0.596327` | `2,187,424` | **`122.718x`** (`9,817x`) |
| `28` | `2` | **`24`** | **`72` (`1.283`)** | `12` | `1,538` | `0.602385` | `3,542,380` | **`75.778x`** (`7,275x`) |
| `24` | `3` | `16` (`s_2=2`) | `48` | `11` | `1,010` | `0.830078` | `649,691` | **`25.823x`** |
| `28` | `3` | `12` (`s_2=2`) | `36` | `15` | `864` | `0.881653` | `581,174` | **`461.885x`** |
| `28` | `3` | `16` (`s_2=2`) | `48` | `14` | `5,984` | `0.876573` | `3,980,911` | **`67.431x`** |

#### Table 1B: Route 1B — Mixed Unbalanced `Derandomized-RR-CI` & Non-Dictator Dense Heavy-CI `CI-BranchPrune` ($W = 2^{n/2}$)

| Algorithm / Family | $n$ | Depth $d$ | $s_1$ | Bottom Wires $w$ | Status | Midpoint $\hat{p}$ | Cert Max Err | Hoeffding Prunes | Total Ops | Speedup vs $2^n$ |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| `Derandomized-RR-CI` (superinc. heavy) | `20` | `2` | `10` (`2` dense + `8` sp.) | `64` | **`SUB_2N_CERTIFIED`** | `0.580841` | `0.000000` | `0` | `647,010` | **`1.621x`** |
| `Derandomized-RR-CI` (superinc. heavy) | `24` | `2` | `12` (`2` dense + `10` sp.) | `78` | `WALL_1B2_EXCEEDS_2N` | `0.567149` | `0.000000` | `0` | `18,058,930` | `0.929x` |
| `Derandomized-RR-CI` (superinc. heavy) | `24` | `2` | `16` (`2` dense + `14` sp.) | `90` | **`SUB_2N_CERTIFIED`** | `0.590550` | `0.000000` | `0` | `15,010,834` | **`1.118x`** |
| `Derandomized-RR-CI` (superinc. heavy) | `28` | `2` | `14` (`2` dense + `12` sp.) | `92` | **`SUB_2N_CERTIFIED`** | `0.561327` | `0.000000` | `0` | `35,915,498` | **`7.474x`** |
| `Derandomized-RR-CI` (superinc. heavy) | `28` | `2` | `18` (`2` dense + `16` sp.) | `104` | **`SUB_2N_CERTIFIED`** | `0.602320` | `0.000000` | `0` | `198,409,442` | **`1.353x`** |
| `Derandomized-RR-CI` (superinc. heavy) | `28` | `2` | **`22`** (`2` dense + `20` sp.) | **`116`** | **`SUB_2N_CERTIFIED`** | `0.588777` | `0.000000` | `0` | `44,386,152` | **`6.048x`** |
| `Derandomized-RR-CI` (**uniform** heavy) | `28` | `2` | `10` (`2` unif. + `8` sp.) | `80` | `SUB_2N_WIDE_ERR` | `0.507724` | `0.465675` | **`592`** (`15,250` aborts) | `40,540,492` | `6.621x` *(capped)* |
| `CI-BranchPrune` (non-dictator heavy) | `24` | `2` | `6` | `144` (dense) | **`SUB_2N_CERTIFIED`** | `0.620061` | `0.000000` | `0` | `1,051,114` | **`15.961x`** |
| `CI-BranchPrune` (non-dictator heavy) | `24` | `2` | `8` | `192` (dense) | **`SUB_2N_CERTIFIED`** | `0.682719` | `0.000000` | `0` | `2,540,567` | **`6.604x`** |
| `CI-BranchPrune` (non-dictator heavy) | `24` | `2` | `12` | `288` (dense) | **`SUB_2N_CERTIFIED`** | `0.567342` | `0.000000` | `0` | `2,347,995` | **`7.145x`** |
| `CI-BranchPrune` (non-dictator heavy) | `24` | `2` | **`16`** | **`384`** (dense) | **`SUB_2N_CERTIFIED`** | `0.573719` | **`0.000009`** | `1` | `4,460,179` | **`3.762x`** |
| `CI-BranchPrune` (non-dictator heavy) | `24` | `3` | `6` (`s_2=3`) | `144` (dense) | **`SUB_2N_CERTIFIED`** | `0.681695` | `0.000000` | `0` | `2,919,570` | **`5.746x`** |
| `CI-BranchPrune` (non-dictator heavy) | `24` | `3` | **`16`** (`s_2=3`) | **`384`** (dense) | **`SUB_2N_CERTIFIED`** | `0.564123` | **`0.000007`** | `1` | `10,730,835` | **`1.563x`** |
| `CI-BranchPrune` (non-dictator heavy) | `28` | `2` | **`8`** | **`224`** (dense) | **`SUB_2N_CERTIFIED`** | `0.628783` | **`0.000013`** | **`4`** | `17,466,020` | **`15.369x`** |
| `CI-BranchPrune` (non-dictator heavy) | `28` | `2` | `12` / `16` / `24` | `336`–`672` | `SUB_2N_WIDE_ERR` *(honest `40K` cap)* | `0.455`–`0.645` | `0.071`–`0.475` | `3` / `0` / `0` | `15.5M`–`40.5M` | `6.6x`–`17.3x` *(capped)* |

*(Non-Dictator Verification):* Every `DenseHeavyCI` circuit draws `heavy_k = 4` heavy variables from a `6`-variable pool with independent pseudo-random signs unaligned with `top_w`, verified balanced (`mid ∈ [0.455, 0.683]`, zero near-constant circuits and zero 1-bit dictator degeneracy, checked directly in `test_tc0_2_linear_width_capp_lab.py`).

---

## 2. Route 2 — Sparse Realizable Arrangements, Exact Rational Rank Compression & Tight-Bound KD-Tree Kleene

### 2.1 Theorem 2A: Exact Rational Rank Extraction & Constant-Rank Partition-Tree Complexity `[Proved + Conditional on Matoušek 1992]`

Let $W_1 \in \mathbb{Z}^{s_1 \times n}$ be the bottom weight matrix of a depth-$d$ ($d \ge 2$) circuit $C$, with exact rank $r := \mathrm{rank}_{\mathbb{Q}}(W_1) \le \min(s_1, n)$.

1. *(Exact Integer-Cleared Basis `[Proved]`):* Rational Gaussian elimination over $\mathbb{Q}$ in $O(s_1^2 n)$ rational operations (with `r = 0` returning the exact constant output in $O(s_1)$ ops) extracts $r$ linearly independent pivot rows $P = \{p_1, \dots, p_r\}$ and positive integers $D_j \in \mathbb{Z}_{>0}$, $a_{j,t} \in \mathbb{Z}$ such that
   $$D_j \cdot \langle w^{(j)}, x\rangle = \sum_{t=1}^r a_{j,t} \, z_t(x), \qquad z_t(x) := \langle w^{(p_t)}, x\rangle = z_{L,t}(u) + z_{R,t}(v),$$
   with scaled integer thresholds $\tilde{\theta}_j := D_j \theta_j$ and **zero floating-point rounding error**.
2. *(Exact $r = 1$ Arrangement Sweep `[Proved]`):* When $r = 1$, for every fixed $v \in \{0,1\}^{n_R}$, the $s_1$ parallel thresholds induce at most $s_1 + 1$ contiguous intervals on the sorted list $\{z_{L,1}(u)\}_{u \in \{0,1\}^{n_L}}$ (matching Buck–Zaslavsky $\Phi(s_1, 1) = s_1 + 1$). Sweeping those $\le s_1$ cut events computes **exact `0.0`-error `#SAT`/CAPP** for **arbitrary $s_1$, arbitrary depth $d \ge 2$, and arbitrary weights $W$** in Word-RAM time
   $$T_{r=1}^{\text{Word-RAM}}(n, s_1, d) = O\!\left(s_1 (n + S_{\text{up}}) \cdot 2^{n/2}\right).$$
3. *(Fixed Constant Rank $r = O(1)$ Certified Soundness & Matoušek Complexity `[Proved + Conditional on Matoušek 1992]`):*
   - For **any** hierarchical partition tree over the $2^{n_L}$ left points storing exact tight per-gate intervals $[\min_{u \in P} L_j(u), \max_{u \in P} L_j(u)]$ (allocating **zero empty cells** and **zero $3^{s_1}$ tables**), descending for each exact $v \in \{0,1\}^{n_R}$ with active-gate inheritance and Kleene absorption satisfies **unconditional exact integer soundness** $\text{sure\_ones} \le \#\{x : C(x) = 1\} \le 2^n - \text{sure\_zeros}$.
   - For any **fixed constant rank $r = O(1)$**, using a **Matoušek (1992) simplicial partition tree** of $N_L = \Theta_r((s_1 / \varepsilon)^r)$ cells of equal mass $2^{n_L}/N_L$ in $\mathbb{R}^r$, every hyperplane intersects at most $c_r N_L^{1 - 1/r}$ cells (`[Conditional on Matoušek 1992]`), bounding total ambiguous fraction by $s_1 c_r N_L^{-1/r} \le \varepsilon$ and total Word-RAM runtime by
     $$T_{\text{Matoušek}}^{\text{Word-RAM}}(n, s_1, r, \varepsilon) = \tilde{O}_r\!\left(s_1 \cdot 2^{n/2} + 2^{n/2} \cdot s_1 \cdot \left(\frac{s_1}{\varepsilon}\right)^{r - 1}\right),$$
     which strictly beats $2^n$ (achieving $2^{n - \Omega(n)}$) even at **arbitrary polynomial bottom width $s_1 = \mathrm{poly}(n)$** (in particular linear width $s_1 = \Omega(n)$) for every constant rank $r = O(1)$!
   - *(Crucial Growing-Rank & KD-Tree Honesty Caveats):*
     1. Matoušek's crossing constant $c_r$ and construction overhead grow at least exponentially in $r$ ($c_r \ge 2^{\Omega(r)}$), so substituting $c_r$ into $N_L \ge (c_r s_1 / \varepsilon)^r \ge 2^{\Omega(r^2)}$ hits $2^n$ around growing rank **$r = O(\sqrt{n})$** (even an idealized unit-constant $c_r = 1$ bound hits $2^{n - n^{1/3}}$ at $r \le 1 + \lfloor (n/2 - n^{1/3} - \log_2 n) / \log_2(n/\varepsilon)\rfloor$, giving $r \le 124$ at $n = 4096$, NOT $r = \Theta(n)$!).
     2. Our online lab implements a fast deterministic **One-Sided Tight-Bound KD-Tree (`Route2A-OneSided-TightKD-Kleene`)** with exact active-gate inheritance. Exact integer soundness holds unconditionally; however, unlike Matoušek trees, median-split KD-trees do not guarantee worst-case $O(N_L^{1-1/r})$ crossing on adversarially correlated diagonal hyperplanes, which explains the honest finite-$n$ `SUB_2N_WIDE_ERR` crossover observed at $r = 2, s_1 \ge 8$ ($n=28$) and $r = 3$ below. $\square$

### 2.2 Occupied-Cell Sparsity, Zaslavsky Arrangements & Uncertified Gaussian Sketch Audit `[Certificate + Empirical]`

#### Table 2A: Route 2A (`Latent-1D-Arrangement-Exact` & `OneSided-TightKD-Kleene`, Dense $W = 2^{n/2}$, `0` Empty Cells)

| $n$ | Depth $d$ | Rank $r$ | $s_1$ | Status | Exact / Midpoint $\hat{p}$ | Cert Max Err | Total Ops | Speedup vs $2^n$ |
|---:|---:|---:|---:|---|---:|---:|---:|---:|
| `24` | `2` | `1` | `6` | **`EXACT_SUB_2N`** | `0.429777` | **`0.000000`** | `987,370` | **`16.992x`** |
| `24` | `2` | `1` | `8` | **`EXACT_SUB_2N`** | `0.427101` | **`0.000000`** | `1,231,942` | **`13.618x`** |
| `24` | `2` | `1` | `12` | **`EXACT_SUB_2N`** | `0.425296` | **`0.000000`** | `2,289,078` | **`7.329x`** |
| `24` | `2` | `1` | `16` | **`EXACT_SUB_2N`** | `0.424481` | **`0.000000`** | `2,559,952` | **`6.554x`** |
| `24` | `2` | `1` | `24` | **`EXACT_SUB_2N`** | `0.423956` | **`0.000000`** | `5,547,062` | **`3.024x`** |
| `28` | `2` | `1` | `6` | **`EXACT_SUB_2N`** | `0.430154` | **`0.000000`** | `4,302,032` | **`62.397x`** |
| `28` | `2` | `1` | `8` | **`EXACT_SUB_2N`** | `0.427474` | **`0.000000`** | `5,722,750` | **`46.907x`** |
| `28` | `2` | `1` | `12` | **`EXACT_SUB_2N`** | `0.425644` | **`0.000000`** | `10,334,002` | **`25.976x`** |
| `28` | `2` | `1` | `16` | **`EXACT_SUB_2N`** | `0.424878` | **`0.000000`** | `13,805,250` | **`19.444x`** |
| `28` | `2` | `1` | **`24`** | **`EXACT_SUB_2N`** | `0.424219` | **`0.000000`** | `23,665,166` | **`11.343x`** |
| `24` | `2` | `2` | `6` | **`SUB_2N_CERTIFIED`** | `0.663621` | **`0.039870`** | `11,990,260` | **`1.399x`** |
| `24` | `2` | `2` | **`8`** | **`SUB_2N_CERTIFIED`** | `0.551239` | **`0.030877`** | `12,033,036` | **`1.394x`** |
| `28` | `2` | `2` | **`6`** | **`SUB_2N_CERTIFIED`** | `0.647808` | **`0.023443`** | `68,359,364` | **`3.927x`** |
| `28` | `2` | `2` | `8` / `12` / `16` | `SUB_2N_WIDE_ERR` *(honest $>0.05$)* | `0.704` / `0.672` / `0.655` | `0.067` / `0.059` / `0.064` | `126M` / `163M` / `211M` | `2.13x` / `1.64x` / `1.27x` |
| `28` | `2` | `3` | `8` / `16` | `SUB_2N_WIDE_ERR` | `0.539` / `0.555` | `0.159` / `0.222` | `100M` / `200M` | `2.69x` / `1.35x` |

#### Table 2B: Occupied Quantile Cells ($12$-Bucket Grid, $n = 24, 2^{n_L} = 4{,}096$) & Zaslavsky Sign Patterns

| $s_1$ | Family | Exact Rank $r$ | Dense $12^{s_1}$ Grid Cells | Actual Occupied Cells ($\le 4{,}096$) | Empty-Cell Waste Ratio | Max Realizable Patterns | Zaslavsky $\Phi(s_1, r)$ | Saturation vs $\min(2^{12}, 2^{s_1})$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `6` | `low_rank_dense` ($r=2$) | `2` | `2,985,984` | `768` | **`3,888x`** | `21` | `22` | `32.81%` |
| `6` | `adversarial_dense_expander` | `6` | `2,985,984` | `4,009` | `745x` | **`52`** | `64` | **`81.25%`** |
| `8` | `low_rank_dense` ($r=2$) | `2` | `429,981,696` | `1,179` | **`364,700x`** | `34` | `37` | `13.28%` |
| `8` | `adversarial_dense_expander` | `8` | `429,981,696` | `4,079` | `105,414x` | **`171`** | `256` | **`66.80%`** |
| `12` | `low_rank_dense` ($r=2$) | `2` | `8.92e+12` | `1,581` | **`5.64e+9x`** | `65` | `79` | `1.59%` |
| `12` | `adversarial_dense_expander` | `12` | `8.92e+12` | `4,096` | `2.18e+9x` | `424` | `4,096` | `10.35%` |
| `24` | `low_rank_dense` ($r=2$) | `2` | `7.95e+25` | `2,112` | **`3.76e+22x`** | `170` | `301` | `4.15%` |
| `24` | `adversarial_dense_expander` | `24` | `7.95e+25` | `4,096` | `1.94e+22x` | **`3,538`** | `16,777,216` | **`86.38%`** |

#### Route 2C — Uncertified Gaussian / 2nd-Order Moment Sketch Counterexample (`Theorem 2B`) `[Proved + Certificate]`

Evaluating exact $\mu = \frac{1}{2} W_1 \mathbf{1}$ and exact covariance $\Sigma = \frac{1}{4} W_1 W_1^\top$ takes only $O(s_1^2 n)$ ops, and deterministic Halton QMC integration over $\mathcal{N}(\mu, \Sigma)$ achieves `0.008789` error on regular `AdvDenseExpander_n16_s6_W256` ($\eta = 0.3431$, exact `0.630859` vs sketch `0.639648`). **However, moment sketches cannot certify arbitrary-weight $\mathbf{TC}^0$ CAPP:** on the explicit non-regular depth-2 circuit $w^{(j)} = (10000, \pm 1, \dots, \pm 1)$, $\theta_j = 100$ ($n=16, s_1=6$), exact acceptance is $\Pr[x_0 = 1] = \mathbf{0.500000}$ whereas the matched Gaussian $\mathcal{N}(5000, 5000^2)$ has analytic probability $\Phi(0.98) \approx 0.836457$ (and Halton QMC estimate **`0.836426`**)—an **uncertified error of `0.336426` ($> 1/3$)** (while Route 1B-1 `CI-BranchPrune` solves the exact same circuit with **`0.0` exact error in `888` ops**!).

---

## 3. Route 3 — Sharp Wall 1B-2 Obstruction & Exact `WilliamsBridge` Wire-vs-Gate Phase Boundary

### 3.1 Theorem 3A: Adversarial `Dense-FullRank-Expander-THR2` Wall 1B-2 Obstruction `[Proved + Empirical]`

**Construction (`make_adversarial_dense_expander_circuit`).** For any $n, s_1 \le n$ and $W \ge 2$, let $w^{(j)}_i = \sigma_{j,i} \cdot m_{j,i}$ where $\sigma_{j,i} \in \{\pm 1\}$ is a deterministic Sylvester–Hadamard sign matrix (optionally with deterministic sparse sign flips) and $m_{j,i} \in [W/2, W] \cap \mathbb{Z}$, with balanced thresholds $\theta_j = \lfloor \frac{1}{2}\sum_i w^{(j)}_i \rfloor$. Every gate has full fan-in $d_j = n$ ($w = s_1 n$, $G_C = K_n$) and uniform regularity $\eta = \max_j \|w^{(j)}\|_\infty / \|w^{(j)}\|_2 \le 2 / \sqrt{n}$ (hence critical index $\tau_j(\eta) = \Omega(n)$); exact full rank $r = \mathrm{rank}_{\mathbb{Q}}(W_1) = s_1$ holds deterministically on unperturbed Sylvester–Hadamard rows and is certified by exact rational Gaussian elimination over $\mathbb{Q}$ on every benchmarked perturbed instance below.

**Theorem 3A (Simultaneous Wall 1B-2 Breakdown Thresholds).** `[Proved]`
*On any full-rank `Dense-FullRank-Expander-THR2` family at linear bottom width $s_1 = \Theta(n)$ ($w = \Theta(n^2)$ wires, $r = s_1 = \Theta(n)$, $\eta \le 2/\sqrt{n}$):*
1. **Route 1A (`IS-Collapse`):** $G_C = K_n$ has independence number $\alpha(G_C) = 1$, forcing $|K| = 1$ and $2^{n-1} \cdot \Omega(s_1) > 2^n$ ops for every $s_1 \ge 3$.
2. **Route 1B (Single-Round $p$-Restriction + Hoeffding + Leaf `Q-MITM`):** Under ANY partition $(E, K)$ with $|K| = m \in [1, n-1]$, every gate $j$ satisfies $\|w^{(j)}_K\|_2 / \|w^{(j)}_E\|_2 \ge \frac{1}{2}\sqrt{m / (n-m)}$, so by Berry–Esseen the expected number of Hoeffding-unfrozen surviving gates is $\mathbb{E}[s'_{\text{surv}}] = \Omega(s_1 \sqrt{m \ln(s_1/\varepsilon) / n})$. For leaf `Q-MITM` on $K$ to remain sub-$2^m$, we need $s'_{\text{surv}} \log_2(s'_{\text{surv}} / \varepsilon) \le c_0 m$, forcing
   $$m \ge \Omega\!\left(\frac{s_1^2 \log^3(s_1 / \varepsilon)}{n}\right).$$
   Once **$s_1 = \omega(n / \log^{3/2}(n/\varepsilon))$** (and in particular at $s_1 = \Theta(n)$), this requires $m > n$, which is impossible (and exact 1-gate leaf resolution already breaks at **$s_1 = \Omega(\sqrt{n / \log(n/\varepsilon)})$**, i.e., $w = \Omega(n^{3/2} / \sqrt{\log n})$).
3. **Route 2 (`Latent-KD` & Matoušek Partition Trees):** Full rank $r = s_1 = \Theta(n)$ eliminates all subspace compression: in $\mathbb{R}^{s_1}$, a balanced partition tree of $N_L \le 2^{n/2}$ leaves has depth $\le n/2$, splitting each of the $s_1 = \Theta(n)$ coordinates at most $n / (2 s_1) = O(1)$ times on average, leaving constant-fraction gate variance inside leaf boxes; and even an idealized unit-constant Matoušek bound $2^{n/2} (s_1/\varepsilon)^{r-1}$ exceeds $2^n$ once $r = \Omega(n / \log(n/\varepsilon))$ (and with real $c_r \ge 2^{\Omega(r)}$, around $r = O(\sqrt{n})$). $\square$

#### Table 3A: Simultaneous Wall 1B-2 Empirical Breakdown on `Dense-FullRank-Expander-THR2` ($n = 24$, $W = 2^{12}$)

| $s_1$ | Wires $w$ | Verified Rank $r$ | Max $\eta$ | `TC0-1` Worst-Case $13^{s_1}$ Cells (`proj ratio/2^24`) | Route 1A $|K|$ (`Status`) | Route 1B `CI-BranchPrune` (`Cert Err`, `12K` cap) | Route 2A `Dual-TightKD` (`0` empty cells, `25K` pops, `Cert Err`) |
|---:|---:|---:|---:|---:|---|---:|---:|
| `3` | `72` | `3` | `0.2680` | `2,197` (`0.0206`) | `1` (`WALL_1B2_EXCEEDS_2N`) | `0.496597` (`SUB_2N_WIDE_ERR`) | `0.064193` *(near 0.05)* |
| `4` | `96` | `4` | `0.2641` | `28,561` (`0.0927`) | `1` (`WALL_1B2_EXCEEDS_2N`) | `0.498143` (`SUB_2N_WIDE_ERR`) | `0.298431` *(curse of dim begins)* |
| `5` | `120` | `5` | `0.2642` | `371,293` (`0.5179`) | `1` (`WALL_1B2_EXCEEDS_2N`) | `0.498086` (`SUB_2N_WIDE_ERR`) | `0.457352` |
| `6` | `144` | `6` | `0.2788` | `4,826,809` (`4.5203`) | `1` (`WALL_1B2_EXCEEDS_2N`) | `0.498873` (`SUB_2N_WIDE_ERR`) | `0.462128` |
| `8` | `192` | `8` | `0.2721` | `815,730,721` (`790.76`) | `1` (`WALL_1B2_EXCEEDS_2N`) | `0.499548` (`SUB_2N_WIDE_ERR`) | `0.493149` |
| `12` | `288` | `12` | `0.2759` | `2.33e+13` (`3.33e+7`) | `1` (`WALL_1B2_EXCEEDS_2N`) | `0.499468` (`SUB_2N_WIDE_ERR`) | **`0.499985`** *(total saturation)* |

---

### 3.2 Theorem 3B: Exact `WilliamsBridge` / `HasSuccinctCookLevin` Wire-vs-Gate Phase Boundary `[Proved + Literature Map]`

**Theorem 3B (Strict Wire-and-Width Separation Over `TC0-1` & Remaining `HasSuccinctCookLevin` Gap).** `[Proved]`
*Fix target saving $2^{n - n^{1/3}}$ and CAPP error $\varepsilon = 0.05$ in the Word-RAM model:*
1. *(Strict Asymptotic Separation Over `TC0-1` Wall 1B):* `TC0-1`'s `Quantile-Tensor-MITM` fails (`ops >= 2^n`) for every bottom width $s_1 \ge n + 1$ regardless of wire count or rank ([`WhiteBoxTC0FastCAPP.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean), `wall_1b_superlinear_tc0_exceeds_brute_force`), and satisfies the $2^{n - n^{1/3}}$ budget only up to $s_1 = O(n / \log(n/\varepsilon))$. By contrast, `TC0-2` achieves the $2^{n - n^{1/3}}$ budget deterministically online with zero $2^n$ tables for:
   - **Constant-fan-in depth-2 $\mathsf{THR} \circ \mathsf{THR}$ (`Thm 1A`):** all $s_1 \le \lfloor (n / (2 n^{1/3}) - 1) \cdot n / (d_0(d_0-1)) \rfloor = \Theta(n^{5/3})$ (exact `0.0` error, arbitrary $W$);
   - **Balanced linear-width depth-2 $\mathsf{THR} \circ \mathsf{THR}$ ($s_1 = n$, `Thm 1A`):** all fan-ins $d \le \Theta(n^{1/3})$ ($w = \Theta(n^{4/3})$ wires, exact `0.0` error; and up to $w = n^{3/2 - o(1)}$ for $2^{n - n^\gamma}$);
   - **Arbitrary unbalanced depth-2 wires (`Thm 1B`):** $w = n^{6/5 - \gamma}$ (general regular, no fan-in gap), $w = n^{5/4 - \gamma}$ (regular with $d_j \ge 1/p$ gap), and $w = n^{9/8 - \gamma}$ (arbitrary weights $W$, `[Cond. on Servedio 2007]`);
   - **Constant-rank dense depth-$d$ ($d \ge 2$) $\mathbf{TC}^0$ (`Thm 2A`):** arbitrary polynomial $s_1 = \mathrm{poly}(n)$ for every fixed rank $r = O(1)$ (`[Cond. on Matoušek 1992]`; idealized unit-constant $c_r = 1$ ceiling $r \le 1 + \lfloor (n/2 - n^{1/3} - \log_2 n) / \log_2(n/\varepsilon) \rfloor$).
2. *(Exact `WilliamsBridge` / `HasSuccinctCookLevin` Boundary):* In [`WilliamsBridge.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WilliamsBridge.lean), `williams_algo_to_lb_contradiction` requires `HasSuccinctCookLevin` for the target circuit class $\mathcal{C}$. Because `TC0-2`'s restriction collapses one layer per round (mirroring the depth-decaying $w = n^{1 + c^{-d}}$ frontier of **Chen–Santhanam–Srinivasan CCC 2016** and **Tell STOC 2018**) and hits Wall 1B-2 on dense full-rank regular circuits (`Thm 3A`), **general $\mathbf{NEXP} \not\subseteq \mathbf{TC}^0$ remains `[Open]`**: by **Chen–Tell (STOC 2019)**, triggering `HasSuccinctCookLevin` bootstrapping to general $\mathbf{TC}^0$ requires either a **depth-independent** superlinear wire exponent $w = n^{1 + \delta_0}$ across all depths $d$ or polynomial wires $w = n^k$ on dense full-rank regular circuits. Moreover, per `WilliamsBridge.nexp_lower_bound_never_entails_np_lower_bound`, even $\mathbf{NEXP} \not\subseteq \mathbf{TC}^0$ never entails $\mathbf{NP} \not\subseteq \mathbf{P}/\mathrm{poly}$. $\square$

#### Table 3B: Quantitative Frontier Ledger ($2^{n - n^{1/3}}$ Target at $\varepsilon = 0.05$)

| $n$ | `TC0-1` `Q-MITM` Max $s_1$ | Route 1A Const $f=3$ Max $s_1$ (`Max Wires`) | Route 1A Balanced $s_1=n$ Max Wires | Matoušek Idealized ($c_r=1$) Max Rank $r$ at $s_1 = n$* | Wall 1B-2 Dense Regular 1-Gate $s_1$ Cap | Full Dense $s_1 = n$ Wires ($n^2$) |
|---:|---:|---:|---:|---:|---:|---:|
| `24` | `2` | `12` (`36`) | `48` | `1` | `1` | `576` |
| `28` | `2` | `16` (`48`) | `56` | `1` | `1` | `784` |
| `64` | `7` | `74` (`222`) | `192` | `3` | `2` | `4,096` |
| `256` | `26` | `817` (`2,451`) | `1,024` | `10` | `5` | `65,536` |
| `1,024` | `92` | `8,498` (`25,494`) | `7,168` | `35` | `9` | `1,048,576` |
| `4,096` | `321` | **`86,698`** (`260,094`) | `45,056` | `124` | `18` | `16,777,216` |

*\*Idealized $c_r = 1$ Matoušek ceiling solves $0.5 n + \log_2 n + (r - 1)\log_2(n/\varepsilon) \le n - n^{1/3}$; real Matoušek constants $c_r \ge 2^{\Omega(r)}$ hold for fixed $r = O(1)$ and tighten growing-$r$ to $O(\sqrt{n})$, and do NOT apply as a worst-case bound to median-split KD-trees.*

---

## 4. Independent Ground-Truth Verification & Reproduction (`EXACT_LEAN=0`)

- **Independent Oracles (`5/5` exact matches at $n = 16$):** `exact_direct_bruteforce_ground_truth` vs `exact_gray_bruteforce_ground_truth` across `SparseWire` ($d=2, 3$), `LowRank` ($r=2$), `DenseHeavyCI`, and `AdvDenseExpander`.
- **Exact Integer Soundness (`16/16` passed across $n = 16, 20$):** Every single algorithm (`Route1A` $d=2, 3$, `Route1B-CI`, `Route1B-RR`, `Route2A` $r=1, 2$, $d=2, 3$) satisfied `sure_ones <= exact_sat <= 2^n - sure_zeros` (and `0.0` exact error for every exact method).
- **Lab Reproduction:** `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/tc0-2-linear-width-capp-lab/tc0_2_linear_width_capp_lab.py` → [`tc0_2_linear_width_capp.json`](../../experiments/tc0-2-linear-width-capp-lab/results/tc0_2_linear_width_capp.json)
- **Regression & Doc-vs-JSON Lock Suite:** `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/tc0-2-linear-width-capp-lab/test_tc0_2_linear_width_capp_lab.py -v`
- **Hostile Audit Log:** [`ADVERSARIAL-REVIEW-NOTES.md`](./ADVERSARIAL-REVIEW-NOTES.md)
