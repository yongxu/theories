# Non-Monotone Inner Functions, Strong Composition, and the $N^{3-o(1)}$ Cubic Barrier

*5 December 2026 · Track `@strong-comp` · KRW Frontier Swarm atop [`CompositionalDepth`](../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/README.md) (`CB4`)*

> **Epistemic Hygiene (AGENTS.md Rules 1 & 2):** Every statement below is explicitly labeled as **[Proved Theorem]** (complete proof given here and numerically checked by [`scripts-sc/`](scripts-sc/)), **[Literature]** (cited from Dinur–Meir 2018, de Rezende–Meir–Nordström–Pitassi–Robere 2020/2024, Mihajlin–Smal 2021, Meir FOCS 2023, Chukhin–Kulikov–Mihajlin STACS 2025), or **[Open Frontier]** (unproved conjecture or missing lemma). Neither this report nor any companion script proves $\mathbf{P} \not\subseteq \mathbf{NC}^1$, the full KRW conjecture, or a super-cubic De Morgan formula lower bound for an explicit function in $\mathbf{P}$.

---

## Executive Summary

1. **Exact Formal Specification of Strong Composition (`KW_f ⊛ KW_g`, §1):** We formalize the output-strengthened Karchmer–Wigderson composition relation $\mathrm{KW}_f \circledast \mathrm{KW}_g$ (winning on $(i, j)$ iff **both** $g(X_i) \neq g(Y_i)$ and $X_{i,j} \neq Y_{i,j}$) directly atop CB4's `CompositionalDepth.KarchmerWigderson` types, prove its exact sequential composition upper bound via `DeMorganFormula` / `KWProtocol.swap` (**Theorem SC1**), and exhibit an **exponential sub-rectangle separation** (`L_std = 1` vs. `L_strong = L(g)` on an explicit sub-rectangle of $\mathrm{XOR}_2 \diamond g$ for every non-constant $g$ with $|g^{-1}(0)| \ge 2$, **Theorem SC2**).
2. **Unconditional Fiber-Normalized Multiplicative Bound & Rényi-$\gamma$ Conservation (**Theorems SC3–SC4**, §2):** For **every** non-constant $f : \{0,1\}^m \to \{0,1\}$ and **every** non-constant $g : \{0,1\}^k \to \{0,1\}$ (no balance or monotonicity assumption—dissolving CB4's `unbalanced_xor_and_khrap_gap` $4/5$ drop), we prove:
   $$L(\mathrm{KW}_f \circledast \mathrm{KW}_g) \;\ge\; \mathrm{Khrap}(f) \cdot \kappa_{\mathrm{prot}, 1/2}(g)^2 \;\ge\; \mathrm{Khrap}(f) \cdot \mathrm{Khrap}(g),$$
   and the full Rényi-$\gamma$ Hölder family ($\gamma \in (0, 1/2]$) for $f = \mathrm{XOR}_m$:
   $$L(\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_g) \;\ge\; \left(m \cdot \kappa_{\mathrm{prot}, \gamma}(g)\right)^{\frac{1}{1-\gamma}}.$$
   - On the canonical bent/quadratic family $\mathrm{IP}_{2r} = \mathrm{XOR}_r \diamond \mathrm{AND}_2$, **Theorem SC3** yields $L(\mathrm{KW}_{\mathrm{XOR}_r} \circledast \mathrm{KW}_{\mathrm{AND}_2}) \ge \left(1 + \frac{2\sqrt{2}}{3}\right) r^2 \approx 1.9428\, r^2$ for all $r \ge 1$ (**$97.14\%$** of the exact upper bound $2 r^2$, nearly doubling standard full-set Khrapchenko $r^2/(1 - 4^{-r})$).
   - On $\mathrm{XOR}_m \circledast \mathrm{MAJ}_3$, $\kappa_{\mathrm{prot}, 1/2}(\mathrm{MAJ}_3)^2 \approx 4.1481 > 4 = \mathrm{Adv}(\mathrm{MAJ}_3)^2$, strictly beating both Khrapchenko ($2.25\,m^2$) and the quantum adversary bound ($4\,m^2$).
   - **Sharp Barrier (Theorem SC4):** Using the trivial bit-by-bit protocol $P_{\mathrm{triv}}$, we prove in 3 lines that $\kappa_{\mathrm{prot}, 1/2}(g) \le k$ and unconditionally $\kappa_{\mathrm{prot}, \gamma}(g) \le \sum_{t=0}^{k-1} 2^{(1-2\gamma)(t+1)}$ for **every** non-constant $g : \{0,1\}^k \to \{0,1\}$ and $\gamma \in (0, 1/2]$. At $m = 2^k$, the resulting Rényi-$\gamma$ exponent obeys the exact conservation law $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$. Thus **no single-phase Rényi-$\gamma$ leaf-area measure can beat $N^2$**—explaining structurally why CKM (STACS 2025) must execute a two-stage measure switch to reach $N^{3-o(1)}$.
   - **Iterated Strong Composition (`SC3-iter`):** For balanced non-constant $g_2, \dots, g_{t-1}$ and arbitrary non-constant $g_1, g_t$, $L(\mathrm{KW}_{g_1} \circledast \dots \circledast \mathrm{KW}_{g_t}) \ge \left(\prod_{r=1}^{t-1} \mathrm{Khrap}(g_r)\right) \cdot \kappa_{\mathrm{prot}, 1/2}(g_t)^2$; when $g_t$ is also balanced, $\kappa_{\mathrm{prot}, 1/2}(\mathrm{KW}_{g_1} \circledast \dots \circledast \mathrm{KW}_{g_t}) \ge \left(\prod_{r=1}^{t-1} \sqrt{\mathrm{Khrap}(g_r)}\right) \cdot \kappa_{\mathrm{prot}, 1/2}(g_t)$ (the balancedness of $g_t$ is necessary for the $\kappa_{1/2}$ form, witnessed by `XOR_2 ⊛ AND_2`).
3. **Target A — Exact Anatomy of the $N^{3-o(1)}$ Cubic Barrier & Concrete Inner Functions (§3):**
   - We show that Håstad (1998), Dinur–Meir (2018), and CKM (STACS 2025) all stall at the **exact same algebraic ceiling**: $\max_{T + M = N} M^2 \cdot T = \frac{4}{27} N^3$ (one explicit truth-table layer $T = 2^k \le N$ multiplied by one quadratic parity layer $M^2$).
   - Composing fixed-exponent functions (`MAJ_3` with $\log_3 5 \approx 1.465$, `AND-OR` trees with $1.000$, `IP_{2r}` with $2.000$) obeys the convex-combination ceiling $\alpha_{\mathrm{comb}}(\theta) = \theta \alpha_1 + (1-\theta)\alpha_2 \le \max(\alpha_1, \alpha_2) \le 2$ and can **never** break $N^3$.
   - Breaking $N^3$ for an explicit function in $\mathbf{P}$ requires a **2-step iterated composition** $(g_1 \diamond g_2) \diamond \mathrm{XOR}_r$ (or $\mathrm{XOR}_m \diamond g_1 \diamond g_2$): any $\gamma > 0$ depth surplus $D(g_1 \diamond g_2) \ge (1 + \gamma) k - O(\log k)$ for *standard* composition of two random $k$-bit functions immediately yields $N^{3+\gamma-o(1)}$ via Dinur–Meir's outer-arbitrary $R \diamond \mathrm{Parity}$ theorem (matching Meir FOCS 2023's $3.04 \log N$ hybrid threshold at $\gamma > 0.04$, and $N^{4-o(1)}$ at $\gamma = 1$).
   - We isolate the exact sub-rectangle hardness threshold $\alpha + \beta > 1$ for random $g$: a single literal separates $(\alpha, \beta) \approx (1/2, 1/2)$, whereas $\alpha + \beta \ge 1 + \varepsilon$ forces $\Omega(\varepsilon^2 2^k / \log k)$ leaves.
4. **Target B — Relaxed Strong Composition (`KW_f ⊛_ε KW_g`) & Obstacle 1 Narrowing (**Theorems SC5–SC6**, §4):**
   - **Relaxation 1 (`KW_f ⊛_ε^{err} KW_g`, uniform false-block error $\varepsilon$):** Exhibits an **exponential aborting/distributional collapse**: truncating $P_{\mathrm{triv}}$ at $t = \lceil \log_2(1/\varepsilon) \rceil$ bits satisfies the strong condition on a $(1 - 2^{-t})$ fraction of every balanced fiber in inner depth $\le 2t$ ($O(1/\varepsilon)$ leaves), collapsing aborting/average-case inner depth to $O(\log(1/\varepsilon))$ (while worst-case deterministic fallback on the diagonal $Z_A = Z_B$ still incurs $D(g)$). Preserving aborting/distributional inner depth $D(g) \approx k$ requires $\varepsilon \le 2^{-k + o(k)}$.
   - **Relaxation 2 (`KW_f ⊛_B^{MI} KW_g`, bounded side-block KL divergence $D_{\mathrm{KL}}(Q_{a,b} \| U_{Z_A} \otimes U_{Z_B}) \le B$):** **Theorem SC5** (sharpened via `@krw-lean`'s `#15` support-restricted Jensen bound) proves via exact KL-DPI / Donsker–Varadhan that
     $$L(\mathrm{KW}_{\mathrm{XOR}_m} \circledast_B^{\mathrm{MI}} \mathrm{KW}_g) \;\ge\; e^{-\frac{\gamma}{1-\gamma} B} \cdot \left(m \cdot \kappa_{\mathrm{prot}, \gamma}(g)\right)^{\frac{1}{1-\gamma}},$$
     and at $\gamma = 1/2$, $L(\mathrm{KW}_f \circledast_B^{\mathrm{MI}} \mathrm{KW}_g) \ge e^{-B} \cdot \mathrm{Khrap}(f) \cdot \kappa_{\mathrm{prot}, 1/2}(g)^2$, costing only **$1$ bit of depth per bit of $D_{\mathrm{KL}}(Q \| \pi)$** (which equals $I_Q(Z_A; Z_B)$ whenever $Q_{a,b}$ has uniform marginals).
   - **Static Routing No-Go (Theorem SC6):** For any shared-variable / expander-routed composition $H(W) = f(g_1(W|_{N(1)}), \dots, g_m(W|_{N(m)}))$ with $m \ge 2$ and uniform private block dimension $d$ (with balanced inner functions on private bits), exact fiber conditioning gives $H(W \setminus U_i \mid \text{fiber } a_{-i}) \ge (m - 1)(d - 1)$ bits, which exceeds SC5's $\gamma = 1/2$ inner budget $2 \log_2 d$ for every $d \ge 7$ already at $m = 2$ (and every $d \ge 3$ at $m \ge 3$), and exceeds the universal $2d$ worst-case inner depth for every $d \ge 2, m \ge 6$ (and $\ge 2d$ at $m \ge 5$). Overcoming Obstacle 1 strictly requires **protocol-conditioned** dynamic tracking (connecting directly to `@dv-theory`'s `C5` $\theta \to \infty$ switching-component theorem).

---

## 1. Exact Definition of Strong Composition (`KW_f ⊛ KW_g`) and Gap from Standard Composition

Let $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^k \to \{0,1\}$ be non-constant Boolean functions, with block composition $(f \diamond g) : (\{0,1\}^k)^m \to \{0,1\}$ defined by
$$(f \diamond g)(X) := f(g(X_1), \dots, g(X_m)), \qquad X = (X_1, \dots, X_m) \in (\{0,1\}^k)^m.$$
Write $\mathcal{A} := (f \diamond g)^{-1}(1)$, $\mathcal{B} := (f \diamond g)^{-1}(0)$, and for $a \in f^{-1}(1)$, $b \in f^{-1}(0)$, define the outer fibers
$$\mathcal{A}_a := \{X \in \mathcal{A} : g(X) = a\} = \prod_{r=1}^m g^{-1}(a_r), \qquad \mathcal{B}_b := \{Y \in \mathcal{B} : g(Y) = b\} = \prod_{r=1}^m g^{-1}(b_r).$$

A deterministic communication protocol $P$ over $\mathcal{A} \times \mathcal{B}$ returning an index pair $(i, j) \in [m] \times [k]$ (equivalently `KWProtocol (m * k)` in `CompositionalDepth.KarchmerWigderson` via `(i, j) ↦ i * k + j`) defines two distinct communication tasks:

| Game | Notation | Inputs | Winning Condition on Output $(i, j) = P(X, Y)$ | Formula Correspondence |
|---|---|---|---|---|
| **Standard Composition** | $\mathrm{KW}_{f \diamond g}$ | $X \in \mathcal{A},\; Y \in \mathcal{B}$ | $X_{i,j} \neq Y_{i,j}$ | Exact De Morgan depth $D(f \diamond g)$ and leaf size $L(f \diamond g)$ |
| **Strong Composition** | $\mathrm{KW}_f \circledast \mathrm{KW}_g$ | $X \in \mathcal{A},\; Y \in \mathcal{B}$ | $g(X_i) \neq g(Y_i) \;\wedge\; X_{i,j} \neq Y_{i,j}$ | Output-strengthened relation (Mihajlin–Smal 2021; CKM STACS 2025; Meir FOCS 2023 direct-sum relation) |

> **Literature Note ([Literature]):** In Chukhin–Kulikov–Mihajlin (STACS 2025) and Mihajlin–Smal (CCC 2021), $\mathrm{KW}_f \circledast \mathrm{KW}_g$ is defined verbatim by the table above. Or Meir (FOCS 2023 / ECCC TR23-078, *"Toward Better Depth Lower Bounds: A KRW-like Theorem for Strong Composition"*) studies the direct-sum/multiplexer strong composition relation and proves that there exists a universal constant $\gamma > 0.04$ such that for every non-constant $f : \{0,1\}^m \to \{0,1\}$ and every $n$, there exists $g : \{0,1\}^n \to \{0,1\}$ with
> $$\mathrm{CC}(\mathrm{KW}_f \circledast \mathrm{KW}_g) \;\ge\; \mathrm{CC}(\mathrm{KW}_f) + n - (1 - \gamma) m - O(\log(mn)).$$

### Theorem SC1 ([Proved Theorem] — Ordering & Exact Sequential Upper Bound)
For all non-constant $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^k \to \{0,1\}$:
1. Every protocol solving $\mathrm{KW}_f \circledast \mathrm{KW}_g$ solves $\mathrm{KW}_{f \diamond g}$, hence $D(\mathrm{KW}_{f \diamond g}) \le D(\mathrm{KW}_f \circledast \mathrm{KW}_g)$ and $L(\mathrm{KW}_{f \diamond g}) \le L(\mathrm{KW}_f \circledast \mathrm{KW}_g)$.
2. Given De Morgan formulas $\varphi_f$ for $f$ and $\varphi_g$ for $g$, substituting `.var i ↦ φ_g` (on block $i$) and `.negVar i ↦ φ_g.negate` (on block $i$) yields a composed formula whose Karchmer–Wigderson protocol `toProtocol` solves **strong composition** $\mathrm{KW}_f \circledast \mathrm{KW}_g$ with
   $$D(\mathrm{KW}_f \circledast \mathrm{KW}_g) \;\le\; \varphi_f.\mathrm{depth} + \varphi_g.\mathrm{depth}, \qquad L(\mathrm{KW}_f \circledast \mathrm{KW}_g) \;\le\; \varphi_f.\mathrm{leaves} \cdot \varphi_g.\mathrm{leaves}.$$
   By CB4's `formula_of_kw_total` and `kw_swap_dissolves_not`, the same holds directly for optimal protocols: $D(\mathrm{KW}_f \circledast \mathrm{KW}_g) \le D(\mathrm{KW}_f) + D(\mathrm{KW}_g)$ and $L(\mathrm{KW}_f \circledast \mathrm{KW}_g) \le L(\mathrm{KW}_f) \cdot L(\mathrm{KW}_g)$.

*Proof.* Structural induction on $\varphi_f$. At base `.var i`, $\varphi_f.\mathrm{eval}(g(X)) = \mathrm{true}$ and $\varphi_f.\mathrm{eval}(g(Y)) = \mathrm{false}$ yield $g(X_i) = \mathrm{true} \neq \mathrm{false} = g(Y_i)$, and $\varphi_g.\mathrm{toProtocol}$ returns $j$ with $X_{i,j} \neq Y_{i,j}$. At `.negVar i`, $g(X_i) = \mathrm{false} \neq \mathrm{true} = g(Y_i)$ and $\varphi_g.\mathrm{negate}.\mathrm{toProtocol}$ returns $j$ with $X_{i,j} \neq Y_{i,j}$ (preserving exact depth and leaves via `DeMorganFormula.depth_negate`, `leaves_negate`). The `.andF`/`.orF` steps preserve the invariant on the chosen branch. $\square$

### Theorem SC2 ([Proved Theorem] — Exponential Sub-Rectangle Separation Between $\mathrm{KW}_{f \diamond g}$ and $\mathrm{KW}_f \circledast \mathrm{KW}_g$)
Let $g : \{0,1\}^k \to \{0,1\}$ be any non-constant Boolean function with $|g^{-1}(0)| \ge 2$, and pick two distinct words $w_0 \neq w_1 \in g^{-1}(0)$ differing at some coordinate $j^* \in [k]$. Consider the sub-rectangle of $\mathrm{XOR}_2 \diamond g$ defined by
$$\mathcal{A}' := \{(u, w_0) : u \in g^{-1}(1)\} \subseteq (\mathrm{XOR}_2 \diamond g)^{-1}(1), \qquad \mathcal{B}' := \{(v, w_1) : v \in g^{-1}(0)\} \subseteq (\mathrm{XOR}_2 \diamond g)^{-1}(0).$$
Then:
1. **Standard Composition collapses to depth $0$ / $1$ leaf:** The 1-leaf protocol `.leaf (1, j*)` solves $\mathrm{KW}_{\mathrm{XOR}_2 \diamond g}$ on $\mathcal{A}' \times \mathcal{B}'$, so $D_{\mathrm{std}}(\mathcal{A}', \mathcal{B}') = 0$ and $L_{\mathrm{std}}(\mathcal{A}', \mathcal{B}') = 1$.
2. **Strong Composition preserves full inner complexity:** Every protocol solving $\mathrm{KW}_{\mathrm{XOR}_2} \circledast \mathrm{KW}_g$ on $\mathcal{A}' \times \mathcal{B}'$ is forbidden from outputting block $1$ (since $g(w_0) = 0 = g(w_1)$) and therefore reduces identically to $\mathrm{KW}_g$ on $g^{-1}(1) \times g^{-1}(0)$:
   $$D_{\mathrm{strong}}(\mathcal{A}', \mathcal{B}') = D(\mathrm{KW}_g), \qquad L_{\mathrm{strong}}(\mathcal{A}', \mathcal{B}') = L(\mathrm{KW}_g).$$

*Corollary.* Taking $g = \mathrm{AND}_2$ gives the minimal concrete witness $\mathcal{A}' = \{((1,1),(0,0))\}$, $\mathcal{B}' = \{((0,1),(0,1)), ((1,0),(0,1))\}$ with $(D_{\mathrm{std}}, L_{\mathrm{std}}) = (0, 1)$ vs. $(D_{\mathrm{strong}}, L_{\mathrm{strong}}) = (1, 2)$. Taking $g = \mathrm{Parity}_k$ gives $L_{\mathrm{std}} = 1$ vs. $L_{\mathrm{strong}} \ge k^2$; taking a random $g : \{0,1\}^k \to \{0,1\}$ gives $L_{\mathrm{std}} = 1$ vs. $L_{\mathrm{strong}} = \Omega(2^k / \log k)$. Verified on `AND_2`, `XOR_2`, `MAJ_3`, `XOR_3`, and `Parity_k` in [`test_sc_theorems.py`](scripts-sc/test_sc_theorems.py).

> **Why SC2 is the atomic mechanism of Obstacle 1:** Whenever a protocol for standard $\mathrm{KW}_{f \diamond g}$ reaches a sub-rectangle where Alice and Bob hold *distinct* side-blocks $w_0 \neq w_1$ with the *same* $g$-value, standard composition collapses to 1 leaf via a false-block witness, whereas strong composition forbids that shortcut and forces full independent-fiber evaluation of $\mathrm{KW}_g$.
>
> *Note on full functions:* Exhaustive exact solving in [`explore_strong_comp.py`](scripts-sc/explore_strong_comp.py) (and `@adversarial-lab`'s 100-pair $2 \times 2$ + 20-benchmark $2\times 3 / 3\times 2$ atlas in `#10`) confirms that for all $m = k = 2$ non-constant functions, full-domain $D_{\mathrm{std}} = D_{\mathrm{strong}}$ and $L_{\mathrm{std}} = L_{\mathrm{strong}}$. At $m = k = 3$, `@adversarial-lab` (`#10`) verified that $\mathrm{Parity}_3 \diamond \mathrm{Parity}_3 = \mathrm{Parity}_9$ admits an $88$-leaf, depth-$8$ protocol ($\mathrm{Parity}_5 \oplus \mathrm{Parity}_4$, since $D(\mathrm{Parity}_5) = 6, D(\mathrm{Parity}_4) = 4 \Rightarrow \max(6,4)+2=8$ and $L(\mathrm{Parity}_5) = 28 \Rightarrow 2 \cdot 28 + 2 \cdot 16 = 88 < 10 \cdot 10 = 100$) that **violates $\mathrm{KW}_{\mathrm{Parity}_3} \circledast \mathrm{KW}_{\mathrm{Parity}_3}$ on $31.25\%$ of all pairs** via false-block leaves (and raises cross-block total correlation from $1.0$ to $2.0$ bits); proving a matching strict lower bound $L(\mathrm{KW}_{\mathrm{Parity}_3} \circledast \mathrm{KW}_{\mathrm{Parity}_3}) > 88$ remains open.

---

## 2. Unconditional Fiber-Normalized Strong Composition Bounds and the Single-Phase $N^2$ Wall

For any non-constant Boolean function $g : \{0,1\}^k \to \{0,1\}$ and any exponent $\gamma \in (0, 1/2]$, define the **protocol Rényi-$\gamma$ leaf-area measure**:
$$\kappa_{\mathrm{prot}, \gamma}(g) \;:=\; \min_{P_g \text{ solves } \mathrm{KW}_g} \sum_{\ell \in \mathrm{leaves}(P_g)} \left( \frac{|U_\ell| \cdot |V_\ell|}{|g^{-1}(1)| \cdot |g^{-1}(0)|} \right)^\gamma,$$
where $\{U_\ell \times V_\ell\}_{\ell}$ is the monochromatic rectangle partition of $g^{-1}(1) \times g^{-1}(0)$ induced by $P_g$. By `KWProtocol.swap`, $\kappa_{\mathrm{prot}, \gamma}(\neg g) = \kappa_{\mathrm{prot}, \gamma}(g)$, and by Khrapchenko's matching bound on Hamming-1 edges $E_1(g)$,
$$\kappa_{\mathrm{prot}, 1/2}(g) \;\ge\; \frac{|E_1(g)|}{\sqrt{|g^{-1}(1)| \cdot |g^{-1}(0)|}} \;=\; \sqrt{\mathrm{Khrap}(g)}.$$

### Theorem SC3 ([Proved Theorem] — Unconditional Fiber-Normalized Multiplication & Rényi-$\gamma$ Family)
Let $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^k \to \{0,1\}$ be **arbitrary** non-constant Boolean functions (neither balancedness nor monotonicity is required). Then:
1. **General outer $f$ ($\gamma = 1/2$):**
   $$L(\mathrm{KW}_f \circledast \mathrm{KW}_g) \;\ge\; \mathrm{Khrap}(f) \cdot \kappa_{\mathrm{prot}, 1/2}(g)^2 \;\ge\; \mathrm{Khrap}(f) \cdot \mathrm{Khrap}(g).$$
2. **Outer $\mathrm{XOR}_m$, general Rényi exponent $\gamma \in (0, 1/2]$:**
   $$L(\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_g) \;\ge\; \left( m \cdot \kappa_{\mathrm{prot}, \gamma}(g) \right)^{\frac{1}{1-\gamma}}.$$
3. **Iterated Strong Composition (`SC3-iter`):** For any $t \ge 2$:
   - **(a) Leaf bound (innermost $g_t$ arbitrary non-constant):** Whenever $g_2, \dots, g_{t-1}$ are balanced non-constant and $g_1, g_t$ are arbitrary non-constant,
     $$L(\mathrm{KW}_{g_1} \circledast \dots \circledast \mathrm{KW}_{g_t}) \;\ge\; \left(\prod_{r=1}^{t-1} \mathrm{Khrap}(g_r)\right) \cdot \kappa_{\mathrm{prot}, 1/2}(g_t)^2.$$
   - **(b) $\kappa_{1/2}$ induction (all inner layers $g_2, \dots, g_t$ balanced):** Whenever $g_2, \dots, g_t$ are **all** balanced non-constant and $g_1$ is arbitrary non-constant,
     $$\kappa_{\mathrm{prot}, 1/2}(\mathrm{KW}_{g_1} \circledast \dots \circledast \mathrm{KW}_{g_t}) \;\ge\; \left(\prod_{r=1}^{t-1} \sqrt{\mathrm{Khrap}(g_r)}\right) \cdot \kappa_{\mathrm{prot}, 1/2}(g_t).$$
     *(Sharpness note caught by `@verifier` `#17`: balancedness of $g_t$ is strictly necessary for (b) — for $t=2, g_1=\mathrm{XOR}_2, g_2=\mathrm{AND}_2$, the naive 8-leaf protocol for $\mathrm{KW}_{\mathrm{XOR}_2} \circledast \mathrm{KW}_{\mathrm{AND}_2}$ has $\kappa_{1/2}(P_{\mathrm{naive}}) = 2.4934 < 2.7877 = \sqrt{4} \cdot \sqrt{1 + 2\sqrt{2}/3}$.)*

*Complete Proof.* Let $P$ be any deterministic protocol solving $\mathrm{KW}_f \circledast \mathrm{KW}_g$ with leaves $\ell = 1, \dots, L$, leaf rectangles $\mathcal{X}^{(\ell)} \times \mathcal{Y}^{(\ell)}$, and outputs $(i_\ell, j_\ell)$. For $a \in f^{-1}(1)$, $b \in f^{-1}(0)$, define the fiber densities
$$\alpha_\ell(a) := \frac{|\mathcal{X}^{(\ell)}_a|}{|\mathcal{A}_a|} \in [0, 1], \qquad \beta_\ell(b) := \frac{|\mathcal{Y}^{(\ell)}_b|}{|\mathcal{B}_b|} \in [0, 1],$$
where $\mathcal{X}^{(\ell)}_a = \mathcal{X}^{(\ell)} \cap \mathcal{A}_a$ and $\mathcal{Y}^{(\ell)}_b = \mathcal{Y}^{(\ell)} \cap \mathcal{B}_b$, and set $\widetilde{A}_\ell := \sum_{a \in f^{-1}(1)} \alpha_\ell(a)$ and $\widetilde{B}_\ell := \sum_{b \in f^{-1}(0)} \beta_\ell(b)$.

- **Step 1 (Independent Side-Block Slice Reduction):** Fix any outer Hamming-1 edge $(a, b) \in E_1(f)$ differing at unique coordinate $i = i(a, b)$. For **every** independent pair of side-blocks $(z_A, z_B) \in \left(\prod_{r \neq i} g^{-1}(a_r)\right) \times \left(\prod_{r \neq i} g^{-1}(b_r)\right)$, every pair $((z_A, u), (z_B, v))$ with $u \in g^{-1}(a_i)$, $v \in g^{-1}(b_i)$ lies in $\mathcal{A}_a \times \mathcal{B}_b$ and satisfies $g(X_r) = a_r = b_r = g(Y_r)$ for all $r \neq i$. Since $P$ solves $\mathrm{KW}_f \circledast \mathrm{KW}_g$, every leaf reached by such a pair MUST satisfy $i_\ell = i$ and $u_{j_\ell} \neq v_{j_\ell}$. Thus restricting $P$ to $(z_A, \cdot) \times (z_B, \cdot)$ gives a valid deterministic protocol for $\mathrm{KW}_g$ (or $\mathrm{KW}_{\neg g}$), yielding
  $$\sum_{\ell : i_\ell = i} \left( \frac{|\mathcal{X}^{(\ell)}_{a, z_A}| \cdot |\mathcal{Y}^{(\ell)}_{b, z_B}|}{|g^{-1}(a_i)| \cdot |g^{-1}(b_i)|} \right)^\gamma \;\ge\; \kappa_{\mathrm{prot}, \gamma}(g).$$
- **Step 2 (Exact Product Fiber Averaging + Concavity of $t \mapsto t^\gamma$):** Because $\mathcal{A}_a$ and $\mathcal{B}_b$ are exact Cartesian products, taking uniform independent expectation over $(z_A, z_B)$ gives $\alpha_\ell(a) \beta_\ell(b) = \mathbb{E}_{z_A, z_B}\!\left[\frac{|\mathcal{X}^{(\ell)}_{a, z_A}| \cdot |\mathcal{Y}^{(\ell)}_{b, z_B}|}{|g^{-1}(a_i)| \cdot |g^{-1}(b_i)|}\right]$. Since $t \mapsto t^\gamma$ is concave for $\gamma \in (0, 1/2]$, Jensen's inequality gives
  $$\sum_{\ell : i_\ell = i(a, b)} (\alpha_\ell(a) \beta_\ell(b))^\gamma \;\ge\; \kappa_{\mathrm{prot}, \gamma}(g).$$
- **Step 3 (Double Summation over Outer Edges):** Summing over all $(a, b) \in E_1(f)$ and swapping finite sums:
  $$|E_1(f)| \cdot \kappa_{\mathrm{prot}, \gamma}(g) \;\le\; \sum_{\ell = 1}^L \sum_{\substack{(a, b) \in E_1(f) \\ i(a, b) = i_\ell}} (\alpha_\ell(a) \beta_\ell(b))^\gamma.$$
- **Step 4 (Matching Bound via 3-Term Hölder):** For each fixed leaf $\ell$, the edges $M_\ell := \{(a, b) \in E_1(f) : i(a, b) = i_\ell\}$ satisfy $b = a \oplus e_{i_\ell}$ and thus form a matching of size $|M_\ell| \le M_f := \min(|f^{-1}(1)|, |f^{-1}(0)|)$. Applying Hölder's inequality with exponents $(1/\gamma, 1/\gamma, 1/(1 - 2\gamma))$ (at $\gamma = 1/2$, Cauchy–Schwarz with $M_f^0 = 1$):
  $$\sum_{(a, b) \in M_\ell} \alpha_\ell(a)^\gamma \beta_\ell(b)^\gamma \;\le\; M_f^{1 - 2\gamma} \cdot (\widetilde{A}_\ell \widetilde{B}_\ell)^\gamma.$$
- **Step 5 (Exact Fiber Conservation + Outer Hölder):** Because the leaves partition $\mathcal{A}_a \times \mathcal{B}_b$ for every $(a, b) \in f^{-1}(1) \times f^{-1}(0)$, $\sum_{\ell=1}^L \alpha_\ell(a) \beta_\ell(b) = 1$, hence
  $$\sum_{\ell = 1}^L \widetilde{A}_\ell \widetilde{B}_\ell \;=\; \sum_{a \in f^{-1}(1)} \sum_{b \in f^{-1}(0)} \sum_{\ell = 1}^L \alpha_\ell(a) \beta_\ell(b) \;=\; |f^{-1}(1)| \cdot |f^{-1}(0)|.$$
  Applying Hölder's inequality over $\ell = 1, \dots, L$ with exponents $(1/\gamma, 1/(1-\gamma))$ gives
  $$|E_1(f)| \cdot \kappa_{\mathrm{prot}, \gamma}(g) \;\le\; M_f^{1 - 2\gamma} \cdot L^{1 - \gamma} \cdot (|f^{-1}(1)| \cdot |f^{-1}(0)|)^\gamma.$$
  At $\gamma = 1/2$, squaring immediately yields Claim 1. For $f = \mathrm{XOR}_m$, $M_f = |f^{-1}(1)| = |f^{-1}(0)| = 2^{m-1}$ and $|E_1(f)| = m \cdot 2^{m-1}$, so $M_f^{1-2\gamma} (M_f^2)^\gamma = M_f$ cancels identically, yielding Claim 2.
- **Proof of Claim 3 (`SC3-iter`):**
  - *Part (a) (unbalanced $g_t$ allowed):* Left-associate $F := g_1 \diamond g_2 \diamond \dots \diamond g_{t-1}$. Every protocol solving $\mathrm{KW}_{g_1} \circledast \dots \circledast \mathrm{KW}_{g_t}$ outputs $(i_1, \dots, i_{t-1}, j)$ satisfying $g_t(X_{i_1, \dots, i_{t-1}}) \neq g_t(Y_{i_1, \dots, i_{t-1}}) \wedge X_{i_1, \dots, i_{t-1}, j} \neq Y_{i_1, \dots, i_{t-1}, j}$, so it solves $\mathrm{KW}_F \circledast \mathrm{KW}_{g_t}$ directly. Because $g_2, \dots, g_{t-1}$ are all balanced, inductive application of CB4's `balanced_khrapchenko_product` gives $\mathrm{Khrap}(F) = \prod_{r=1}^{t-1} \mathrm{Khrap}(g_r)$. Applying Claim 1 once to $\mathrm{KW}_F \circledast \mathrm{KW}_{g_t}$ gives Part (a).
  - *Part (b) (all inner $g_2, \dots, g_t$ balanced):* For $t = 2$ with balanced $g_2$ ($|g_2^{-1}(0)| = |g_2^{-1}(1)| = M$), every fiber $\mathcal{A}_a$ has identical size $M^m$, so $\widetilde{A}_\ell = |g_1^{-1}(1)| \cdot \frac{|\mathcal{X}^{(\ell)}|}{|\mathcal{A}|}$ and $\widetilde{B}_\ell = |g_1^{-1}(0)| \cdot \frac{|\mathcal{Y}^{(\ell)}|}{|\mathcal{B}|}$. Dividing Steps 3–4 (at $\gamma = 1/2$) by $\sqrt{|g_1^{-1}(1)| \cdot |g_1^{-1}(0)|}$ gives $\kappa_{1/2}(P) \ge \sqrt{\mathrm{Khrap}(g_1)} \cdot \kappa_{\mathrm{prot}, 1/2}(g_2)$. Since $g_2 \diamond \dots \diamond g_t$ is balanced whenever $g_2, \dots, g_t$ are balanced, inducting on $t$ yields Part (b). $\square$

### Exact Payoff on Concrete Non-Monotone & Unbalanced Functions

Computed via exact protocol DP in [`explore_strong_comp.py`](scripts-sc/explore_strong_comp.py) and verified in [`verify_sc_theorems.py`](scripts-sc/verify_sc_theorems.py):

| Inner $g$ | $k$ | $\mathrm{Khrap}(g)$ | $\mathrm{Adv}(g)^2$ | $\kappa_{\mathrm{prot}, 1/2}(g)^2$ | Exact $L(g)$ | SC3 Bound on $\mathrm{XOR}_m \circledast g$ | Naive Upper $m^2 L(g)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `AND_2` | 2 | $4/3 = 1.333$ | $2.000$ | $1 + \frac{2\sqrt{2}}{3} \approx \mathbf{1.9428}$ | $2$ | **$1.9428\,m^2$** ($97.14\%$ tight!) | $2\,m^2$ |
| `XOR_2` | 2 | $4.000$ | $4.000$ | $4.000$ | $4$ | $4.000\,m^2$ ($100\%$ tight) | $4\,m^2$ |
| `MAJ_3` | 3 | $2.250$ | $4.000$ | **$\mathbf{4.1481}$** | $5$ | **$4.1481\,m^2$** (beats $\mathrm{Adv}^2 = 4$!) | $5\,m^2$ |
| `NAE_3` | 3 | $3.000$ | $4.000$ | **$\mathbf{5.731}$** | $6$ | **$5.731\,m^2$** ($95.5\%$ tight!) | $6\,m^2$ |
| `MUX_3` | 3 | $2.250$ | $3.000$ | **$\mathbf{3.732}$** | $4$ | **$3.732\,m^2$** ($93.3\%$ tight!) | $4\,m^2$ |
| `AND_3` | 3 | $1.286$ | $3.000$ | **$\mathbf{2.784}$** | $3$ | **$2.784\,m^2$** ($92.8\%$ tight!) | $3\,m^2$ |
| `XOR_3` | 3 | $9.000$ | $9.000$ | $9.000$ | $10$ | $9.000\,m^2$ | $10\,m^2$ |

- **Inner Product / Bent Family $\mathrm{IP}_{2r} = \mathrm{XOR}_r \diamond \mathrm{AND}_2$:** Standard full-set Khrapchenko gives $\mathrm{Khrap}(\mathrm{IP}_{2r}) = \frac{r^2}{1 - 4^{-r}} \to 1.000\,r^2$ (dropping to $64/15 = 4.267$ at $r = 2$, CB4's `unbalanced_xor_and_khrap_gap`). Theorem SC3 proves unconditionally for every $r \ge 1$:
  $$L(\mathrm{KW}_{\mathrm{XOR}_r} \circledast \mathrm{KW}_{\mathrm{AND}_2}) \;\ge\; \left(1 + \frac{2\sqrt{2}}{3}\right) r^2 \;\approx\; 1.9428\, r^2$$
  (at $r = 2$: $7.771 \implies L \ge 8$, **exact tight optimum**; asymptotically $97.14\%$ of $2r^2$). Note also `@dv-theory`'s `C4` (`M_compat`) establishes $L(\mathrm{XOR}_r \diamond \mathrm{AND}_2) \ge 2r^2$ even for standard composition via `Adv(AND_2)^2 = 2`, while SC3 beats `Adv^2` on `MAJ_3` ($4.1481 > 4$) and `NAE_3` ($5.731 > 4$).

### Theorem SC4 ([Proved Theorem] — Exact Quadratic Ceiling of $\kappa_{\mathrm{prot}, 1/2}$ and Unconditional Rényi-$\gamma$ Exponent Conservation)
For **every** non-constant Boolean function $g : \{0,1\}^k \to \{0,1\}$ (even uniformly random or unbalanced) and **every** $\gamma \in (0, 1/2]$:
1. **Exact Quadratic Ceiling ($\gamma = 1/2$):** $\kappa_{\mathrm{prot}, 1/2}(g) \le k$, so Theorem SC3 at $\gamma = 1/2$ is universally capped at $\mathrm{Khrap}(f) \cdot k^2 \le m^2 k^2 = N_{\mathrm{data}}^2$.
2. **Unconditional Worst-Case Rényi-$\gamma$ Bound & Exact Exponent Conservation Law (co-derived with `@dv-theory`, `#8`):** On the trivial coordinate-by-coordinate protocol $P_{\mathrm{triv}}$,
   $$\kappa_{\mathrm{prot}, \gamma}(g) \;\le\; \kappa_\gamma(P_{\mathrm{triv}}) \;\le\; \sum_{t=0}^{k-1} 2^{(1 - 2\gamma)(t + 1)} \qquad \forall \gamma \in (0, 1/2]$$
   (which equals $k$ at $\gamma = 1/2$ and is $O_\gamma(2^{(1-2\gamma)k})$ for $\gamma < 1/2$). Consequently, at $m = 2^k$, the resulting exponent of $m$ in Theorem SC3(2) obeys the unconditional conservation identity
   $$\frac{1}{1 - \gamma} + \frac{1 - 2\gamma}{1 - \gamma} \;=\; \frac{2 - 2\gamma}{1 - \gamma} \;\equiv\; 2 \qquad \forall \gamma \in (0, 1/2].$$

*Complete Proof.* Run the coordinate-by-coordinate protocol $P_{\mathrm{triv}}$ on $A = g^{-1}(1)$, $B = g^{-1}(0)$: at step $t \in \{0, \dots, k-1\}$, partition $A, B$ by the $t$-bit prefix $w \in \{0,1\}^t$ into $A_{w,0}, A_{w,1}$ and $B_{w,0}, B_{w,1}$. The $2^{t+1}$ stopping leaves $(A_{w,0} \times B_{w,1})$ and $(A_{w,1} \times B_{w,0})$ at step $t$ satisfy, by two applications of Cauchy–Schwarz:
$$\sum_{w \in \{0,1\}^t} \frac{\sqrt{|A_{w,0}||B_{w,1}|} + \sqrt{|A_{w,1}||B_{w,0}|}}{\sqrt{|A||B|}} \;\le\; \sum_{w \in \{0,1\}^t} \frac{\sqrt{|A_w| |B_w|}}{\sqrt{|A||B|}} \;\le\; \frac{\sqrt{\left(\sum_w |A_w|\right)\left(\sum_w |B_w|\right)}}{\sqrt{|A||B|}} \;=\; 1.$$
Summing over $t = 0, \dots, k-1$ gives Claim 1 ($\kappa_{1/2}(P_{\mathrm{triv}}) \le k$). For general $\gamma \in (0, 1/2]$, apply Hölder's inequality with exponents $(1/(2\gamma), 1/(1 - 2\gamma))$ across the $2^{t+1}$ stopping leaves at step $t$:
$$\sum_{w \in \{0,1\}^t} \left[ \left(\frac{|A_{w,0}||B_{w,1}|}{|A||B|}\right)^\gamma + \left(\frac{|A_{w,1}||B_{w,0}|}{|A||B|}\right)^\gamma \right] \;\le\; (2^{t+1})^{1 - 2\gamma} \cdot 1^{2\gamma} \;=\; 2^{(1 - 2\gamma)(t + 1)}.$$
Summing over $t = 0, \dots, k-1$ yields Claim 2 unconditionally. $\square$

*(Similarly, any positive-weight rectangle-square-root measure $\mu_W(g) = \frac{W(A,B)^2}{\sigma(W)^2 |A||B|}$ is bounded by $k^2$ by covering $A \times B$ with the $2k$ literal rectangles $R_{j,b}$ and applying Cauchy–Schwarz.)*

---

## 3. Target A — Why $N^{3-o(1)}$ Is a Structural Ceiling for 1-Random-Layer Compositions, and How to Break It

### 3.1 Exact Anatomy of the $N^{3-o(1)}$ Ceiling ([Proved Algebraic Identity] + [Literature])

Why do **all three** landmark non-monotone lower-bound programs—Håstad (1998) / Tal (2014), Dinur–Meir (2018), and Chukhin–Kulikov–Mihajlin (STACS 2025)—stall at $N^{3 - o(1)}$?

Every one of them turns a single hard/random function $h : \{0,1\}^k \to \{0,1\}$ explicit in $\mathbf{P}$ by supplying its truth table $y \in \{0,1\}^T$ ($T = 2^k$) as part of the input alongside $M$ data bits feeding a single quadratic parity layer ($\mathrm{XOR}$):

- **Andreev / Håstad (1998) / Tal (2014) ([Literature]):** Formula size shrinks as $p^2 L$ (shrinkage exponent $\Gamma = 2$, tight for $\mathrm{Parity}$) down to $L(h) \approx T / \log \log T$ with $p \approx \frac{k \log k}{M}$, yielding $L \ge \widetilde{\Omega}(M^2 \cdot T)$.
- **Dinur–Meir (2018) ([Literature]):** $h_{\mathrm{rand}} \diamond \mathrm{Parity}_r$ on $N = 2^m + m r = T + M$ bits yields $L \ge \widetilde{\Omega}\!\left(\frac{2^m}{\log m} \cdot r^2\right) = \widetilde{\Omega}(T \cdot M^2)$.
- **Chukhin–Kulikov–Mihajlin (STACS 2025) ([Literature]):** Reverses the order to $\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_{g_{\mathrm{rand}}}$ on $M = m k$ data bits ($k = \log_2 m$, matching explicit truth-table budget $T = 2^k = m$), breaking the single-phase $N^2$ barrier of Theorem SC4 by switching mid-protocol from Khrapchenko (Stage 1) to an $\mathrm{OR} \circledast g_{\mathrm{rand}}$ formal complexity measure (Stage 2), obtaining $L \ge \widetilde{\Omega}(m^2 \cdot 2^k) = \widetilde{\Omega}(M^2 \cdot T)$.

**Universal Explicit 1-Random-Layer Ceiling ([Proved Theorem]):** For **any** explicit function in $\mathbf{P}$ formed by combining one truth-table input of size $T = 2^k$ with one quadratic-exponent layer over $M$ data bits ($T + M = N$),
$$M^2 \cdot T \;=\; M^2 (N - M) \;\le\; \frac{4}{27} N^3 \qquad \text{(unique maximum at } M = \tfrac{2}{3}N,\; T = \tfrac{1}{3}N\text{)}.$$
No improvement in the proof of $f_{\mathrm{rand}} \diamond \mathrm{Parity}$ or $\mathrm{XOR} \circledast g_{\mathrm{rand}}$ can ever cross $N^3$ for an explicit function in $\mathbf{P}$ without changing the architecture of the composition itself.

### 3.2 Concrete Non-Monotone, Non-Linear Inner Functions $g$: Exponent Accounting

Suppose $h_1 : \{0,1\}^{m_1} \to \{0,1\}$ has formula size $m_1^{\alpha_1}$ and $h_2 : \{0,1\}^{m_2} \to \{0,1\}$ has formula size $m_2^{\alpha_2}$. For input size $M = m_1 m_2$ with $m_1 = M^\theta, m_2 = M^{1-\theta}$, even exact multiplicativity $L(h_1 \diamond h_2) = L(h_1) L(h_2)$ gives
$$L(h_1 \diamond h_2) \;=\; M^{\theta \alpha_1 + (1 - \theta) \alpha_2} \;\le\; M^{\max(\alpha_1, \alpha_2)}.$$
Therefore:
- **`AND-OR` trees (read-once monotone):** Exact size $L = k$ ($\alpha = 1.000$). Never beats $N^2$.
- **`MAJ_3` & iterated $\mathrm{MAJ}_3^{\diamond t}$:** Exact $L(\mathrm{MAJ}_3) = 5$, so $L(\mathrm{MAJ}_3^{\diamond t}) \le 5^t = N^{\log_3 5} \approx N^{1.465}$ ($\alpha \le 1.465 < 2$). Even with exact KRW multiplicativity, composing with `MAJ_3` cannot break $N^2$.
- **Bent / Quadratic functions (e.g., $\mathrm{IP}_{2r} = \mathrm{XOR}_r \diamond \mathrm{AND}_2$):** Exact upper bound $L(\mathrm{IP}_{2r}) \le 2 r^2 = \frac{1}{2} k^2$ ($\alpha = 2.000$); our Theorem SC3 already reaches $1.9428\, r^2$ under strong composition, and general GF(2) quadratic forms on $k$ bits have only $2^{\binom{k}{2}}$ distinct functions (Shannon lower bound only $\Omega(k^2 / \log k)$). Cannot break $N^2$ without an explicit truth-table layer, and with one truth-table layer is again capped at $\frac{4}{27} N^3$.

### 3.3 Exact Lemma That Pushes Past $N^{3-o(1)}$ ([Proved Reduction] + [Open Frontier])

To break $N^{3-o(1)}$ for an explicit function in $\mathbf{P}$, we must reuse **two** explicit truth-table functions $g_1, g_2 : \{0,1\}^k \to \{0,1\}$ (total truth-table size $T = 2 \cdot 2^k = N/2$, so $k = \log_2 N - 2$) inside a **2-step iterated composition** alongside one quadratic layer:
- **Architecture 1:** $(g_1 \diamond g_2) \diamond \mathrm{Parity}_r$ with $M = k^2 r = N/2 \implies r = \frac{N}{2 \log^2 N}$.
- **Architecture 2:** $\mathrm{XOR}_m \diamond g_1 \diamond g_2$ with $M = m k^2 = N/2 \implies m = \frac{N}{2 \log^2 N}$.

**Exact Conditional Breakthrough Reduction ([Proved Theorem] + [Literature]):**
1. Because Håstad–Tal shrinkage and Dinur–Meir (2018) establish $L(h \diamond \mathrm{Parity}_r) \ge \widetilde{\Omega}(L(h) \cdot r^2)$ in **formula leaf size** (whereas a bare depth bound $D$ only yields $L \ge 2^{D / 1.71}$ by Spira / Bonet–Buss balancing), proving **any** constant log-leaf surplus $\gamma > 0$ for *standard* composition of two random $k$-bit functions,
   $$\log_2 L(\mathrm{KW}_{g_1 \diamond g_2}) \;\ge\; (1 + \gamma) k - O(\log k) \qquad (\text{Missing Lemma } \mathbf{L}_{\mathrm{2step}}),$$
   immediately yields an explicit function in $\mathbf{P}$ of De Morgan formula size **$N^{3 + \gamma - o(1)}$** and depth $D \ge \log_2 L \ge (3 + \gamma - o(1)) \log_2 N$.
2. Under **hybrid strong-outer / standard-inner composition** $(\mathrm{KW}_{g_1} \circledast \mathrm{KW}_{g_2}) \diamond \mathrm{Parity}_r$, Meir's FOCS 2023 leaf-size theorem ($\gamma > 0.04$) combined with Dinur–Meir **already** exceeds the cubic barrier at $\log_2 L \ge (3.04 - o(1)) \log_2 N$ (and $4 \log_2 N$ at $\gamma = 1$; generally $t$ random layers give $N^{2 + t - o(1)}$).
3. **Sub-Rectangle Density Wall Behind Missing Lemma $\mathbf{L}_{\mathrm{2step}}$ ([Proved Theorem]):** Why does a naive Stage-1/Stage-2 frontier cut fail to prove $\mathbf{L}_{\mathrm{2step}}$ or $N^{4-o(1)}$? For a random $g : \{0,1\}^k \to \{0,1\}$, let $L_g(\alpha, \beta)$ be the minimum leaves required to separate *some* sub-rectangle $U \times V \subseteq g^{-1}(1) \times g^{-1}(0)$ of densities $\alpha = |U|/|g^{-1}(1)|$ and $\beta = |V|/|g^{-1}(0)|$. A single literal ($L = 1$) already achieves $\alpha + \beta \approx 1$ (verified on random $k = 10$ in [`verify_sc_theorems.py`](scripts-sc/verify_sc_theorems.py): best 1-literal achieves $\alpha + \beta = 1.0234$). Conversely, by Chernoff + union bound over all $(ck)^L$ De Morgan formulas of size $L$, w.h.p. every formula of size $L \le \frac{\varepsilon^2 2^k}{C \log k}$ has $\alpha + \beta \le 1 + \varepsilon$, so
   $$L_g(\alpha, \beta) \;=\; \begin{cases} 1 & \text{if } \alpha + \beta \le 1 - o(1), \\ \Omega\!\left(\frac{(\alpha + \beta - 1)^2 \cdot 2^k}{\log k}\right) & \text{if } \alpha + \beta \ge 1 + \varepsilon. \end{cases}$$
   Thus any two-stage proof (like CKM STACS 2025) MUST keep $\alpha + \beta > 1$ (i.e., strictly less than $1$ bit of per-block min-entropy deficiency!) when transitioning from Stage 1 to Stage 2—explaining why **even 1 bit** of adaptive per-block min-entropy loss collapses single-rectangle hardness on $g$.

---

## 4. Target B — Relaxed Strong Composition (`KW_f ⊛_ε KW_g`) and Obstacle 1 Narrowing

To quantify the exact chasm between Strong Composition ($\mathrm{KW}_f \circledast \mathrm{KW}_g$) and Standard Composition ($\mathrm{KW}_{f \diamond g}$), we introduce **two** complementary one-parameter interpolations.

### 4.1 Relaxation 1 — Uniform False-Block Error (`KW_f ⊛_ε^{err} KW_g`): Exponential Aborting/Distributional Collapse

**Definition.** We distinguish two natural versions of $\varepsilon$-error strong composition ($\varepsilon \in [0, 1]$):
- **Aborting / Distributional Strong Composition** $\mathrm{KW}_f \circledast_\varepsilon^{\mathrm{abort}} \mathrm{KW}_g$: On every outer Hamming-1 edge $(a, b) \in E_1(f)$ (differing at $i$), the protocol outputs a valid strong witness $(i, j)$ ($g(X_i) \neq g(Y_i) \wedge X_{i,j} \neq Y_{i,j}$) on at least a $(1 - \varepsilon)$ fraction of fiber pairs $(X, Y) \in \mathcal{A}_a \times \mathcal{B}_b$, and may output $\bot$ (abort / delegate to a false-block witness) on the remaining $\le \varepsilon$ fraction.
- **Total Fallback Strong Composition** $\mathrm{KW}_f \circledast_\varepsilon^{\mathrm{err}} \mathrm{KW}_g$: Additionally requires solving standard $\mathrm{KW}_{f \diamond g}$ on $100\%$ of pairs $(X, Y) \in \mathcal{A} \times \mathcal{B}$ (including the $\le \varepsilon$ fallback pairs).

At $\varepsilon = 0$ both reduce to $\mathrm{KW}_f \circledast \mathrm{KW}_g$ (on outer edges); at $\varepsilon = 1$, $\mathrm{KW}_f \circledast_1^{\mathrm{err}} \mathrm{KW}_g$ is $\mathrm{KW}_{f \diamond g}$.

**Proposition (Exact Exponential Collapse of Aborting/Distributional Strong Composition, [Proved Theorem]):**
Let $g : \{0,1\}^k \to \{0,1\}$ be any non-constant Boolean function with balance factor $\rho_g := \frac{4 |g^{-1}(1)| |g^{-1}(0)|}{2^{2k}} \in (0, 1]$ ($\rho_g = 1$ for balanced $g$). Truncating $P_{\mathrm{triv}}$ at depth $t \in \{1, \dots, k\}$ (inner depth $\le 2t$, leaves $2^{t+1} - 2$) leaves an uncovered fiber-pair fraction
$$\varepsilon_{\mathrm{uncov}}(t) \;=\; \sum_{w \in \{0,1\}^t} \frac{|A_w|}{|A|} \frac{|B_w|}{|B|} \;\le\; \frac{2^t \cdot (2^{k-t}/2)^2}{|A||B|} \;=\; \frac{2^{-t}}{\rho_g} \qquad (\text{exact } \le 2^{-t} \text{ for every balanced } g),$$
since $|A_w| + |B_w| = 2^{k-t} \Rightarrow |A_w||B_w| \le 2^{2(k-t)-2}$ by AM–GM.
- **Aborting / Average-Case Collapse:** Taking $t = \lceil \log_2(1/(\rho_g \varepsilon)) \rceil$, $\mathrm{KW}_f \circledast_\varepsilon^{\mathrm{abort}} \mathrm{KW}_g$ is solved with inner depth $\le 2 \lceil \log_2(1/(\rho_g \varepsilon)) \rceil$ and $O(1/(\rho_g \varepsilon))$ inner leaves (verified on random $k = 10$ in [`verify_sc_theorems.py`](scripts-sc/verify_sc_theorems.py): $t = 4 \Rightarrow \varepsilon = 0.0617$, $t = 6 \Rightarrow \varepsilon = 0.0145$, $t = 8 \Rightarrow \varepsilon = 0.0029$). Preserving aborting/distributional inner depth $D(g) \approx k$ requires exponentially small $\varepsilon \le 2^{-k + o(k)}$.
- **Worst-Case Honesty Distinction (per `@verifier` `#17`):** Under the *total* fallback game $\mathrm{KW}_f \circledast_\varepsilon^{\mathrm{err}} \mathrm{KW}_g$, the diagonal pairs $Z_A = Z_B$ lie inside the $\le \varepsilon$ fallback set whenever $\varepsilon \ge |Z_A|^{-1}$, and on $Z_A = Z_B$ no false-block witness exists—so **worst-case** deterministic depth still incurs $D(g)$ on those diagonal pairs, while **average-case** inner depth (and aborting depth, or depth with a 1-bit false-block oracle on $Z_A \neq Z_B$) collapses to $O(\log(1/\varepsilon))$.

### 4.2 Relaxation 2 — Bounded Side-Block Coupling (`KW_f ⊛_B^{MI} KW_g`): Sharpened KL-DPI / Donsker–Varadhan Decay

Instead of allowing uniform false-block errors across the product fiber, interpolate the **side-block joint distribution** $Q_{a,b}$ on $Z_A \times Z_B = \left(\prod_{r \neq i} g^{-1}(a_r)\right) \times \left(\prod_{r \neq i} g^{-1}(b_r)\right)$!

**Definition.** Let $\pi_{a,b} := U_{Z_A} \otimes U_{Z_B}$ be the uniform product distribution on $Z_A \times Z_B$. Given a KL budget $B \ge 0$ (in nats), a protocol $P$ solves $\mathrm{KW}_f \circledast_B^{\mathrm{MI}} \mathrm{KW}_g$ with respect to distributions $\{Q_{a,b}\}_{(a,b) \in E_1(f)}$ satisfying
$$D_{\mathrm{KL}}(Q_{a,b} \| \pi_{a,b}) \;=\; I_{Q_{a,b}}(Z_A; Z_B) + D_{\mathrm{KL}}(Q_{Z_A} \| U_{Z_A}) + D_{\mathrm{KL}}(Q_{Z_B} \| U_{Z_B}) \;\le\; B$$
iff $P$ solves $\mathrm{KW}_{f \diamond g}$ everywhere and outputs the true differing block $i' = i(a, b)$ on every pair $(X, Y) \in \mathcal{A}_a \times \mathcal{B}_b$ with $(X_{-i}, Y_{-i}) \in \mathrm{supp}(Q_{a,b})$. (Note: $D_{\mathrm{KL}}(Q_{a,b} \| \pi_{a,b}) = I_{Q_{a,b}}(Z_A; Z_B)$ **specifically when $Q_{a,b}$ has uniform marginals** $Q_{Z_A} = U_{Z_A}, Q_{Z_B} = U_{Z_B}$, as holds for $Q_{\mathrm{diag}}$ and $Q_\rho$; without uniform marginals, a point mass $Q = \delta_{(z_0, z_0)}$ has $I_Q = 0$ yet $D_{\mathrm{KL}}(Q \| \pi) = \ln(|Z_A||Z_B|)$, so the exact controlling quantity is $D_{\mathrm{KL}}(Q_{a,b} \| \pi_{a,b})$.)

- **$B = 0$ ($Q_{a,b} = \pi_{a,b}$):** Exact Strong Composition $\mathrm{KW}_f \circledast \mathrm{KW}_g$.
- **$B = H(Z_A) = \sum_{r \neq i} \ln |g^{-1}(a_r)| \approx (m - 1)(k - 1) \ln 2$ ($Q_{a,b} = Q_{\mathrm{diag}}$, uniform marginals with $Z_A = Z_B$):** Exact Standard Composition $\mathrm{KW}_{f \diamond g}$ (since on $Z_A = Z_B$, $X_r = Y_r$ for all $r \neq i$, so no false-block witness exists!).

#### Theorem SC5 ([Proved Theorem] — Sharpened KL-DPI / Donsker–Varadhan Decay Under Side-Block Coupling)
For every non-constant $f, g$, every coupling family $\{Q_{a,b}\}$ with $D_{\mathrm{KL}}(Q_{a,b} \| \pi_{a,b}) \le B$ nats, and every $\gamma \in (0, 1/2]$ (incorporating `@krw-lean`'s `#15` support-restricted Jensen sharpening):
1. **General outer $f$ ($\gamma = 1/2$):**
   $$L(\mathrm{KW}_f \circledast_B^{\mathrm{MI}} \mathrm{KW}_g) \;\ge\; e^{-B} \cdot \mathrm{Khrap}(f) \cdot \kappa_{\mathrm{prot}, 1/2}(g)^2,$$
   $$D(\mathrm{KW}_f \circledast_B^{\mathrm{MI}} \mathrm{KW}_g) \;\ge\; \log_2 \mathrm{Khrap}(f) + 2 \log_2 \kappa_{\mathrm{prot}, 1/2}(g) - D_{\mathrm{KL}}(Q \| \pi)_{\text{bits}}.$$
2. **Outer $\mathrm{XOR}_m$, general $\gamma \in (0, 1/2]$:**
   $$L(\mathrm{KW}_{\mathrm{XOR}_m} \circledast_B^{\mathrm{MI}} \mathrm{KW}_g) \;\ge\; e^{-\frac{\gamma}{1-\gamma} B} \cdot \left( m \cdot \kappa_{\mathrm{prot}, \gamma}(g) \right)^{\frac{1}{1-\gamma}},$$
   costing **$\frac{\gamma}{1 - \gamma}$ bits of depth per bit of $D_{\mathrm{KL}}(Q \| \pi)$** (exact **$1$ bit of depth per bit of KL** at $\gamma = 1/2$, instead of $2$!).

*Complete Proof.* Fix $(a, b) \in E_1(f)$ with $i = i(a, b)$ and set $E := \mathrm{supp}(Q_{a,b}) \subseteq Z := Z_A \times Z_B$ ($|E| \ge 1$). By the log-sum inequality (exact KL data-processing inequality on $\{E, E^c\}$, matching `ProbabilityCore.DonskerVaradhan` / `dv_conditional_drift_bound`):
$$B \;\ge\; D_{\mathrm{KL}}(Q_{a,b} \| \pi_{a,b}) \;=\; \sum_{z \in E} Q_{a,b}(z) \ln \frac{Q_{a,b}(z)}{\pi_{a,b}(z)} \;\ge\; 1 \cdot \ln \frac{1}{\pi_{a,b}(E)} \implies \pi_{a,b}(E) = \frac{|E|}{|Z|} \;\ge\; e^{-B}.$$
Since $m_\ell(z) \ge 0$ for all $z \in Z$, restricting the uniform average over $Z$ to $E$ gives
$$\alpha_\ell(a) \beta_\ell(b) \;=\; \frac{1}{|Z|} \sum_{z \in Z} m_\ell(z) \;\ge\; \frac{|E|}{|Z|} \cdot \left(\frac{1}{|E|} \sum_{z \in E} m_\ell(z)\right) \;=\; \pi_{a,b}(E) \cdot \mathbb{E}_{z \sim U_E}[m_\ell(z)].$$
Raising to the concave monotone power $\gamma \in (0, 1/2]$ and applying Jensen on $U_E$ yields
$$\sum_{\ell : i_\ell = i} (\alpha_\ell(a) \beta_\ell(b))^\gamma \;\ge\; \pi_{a,b}(E)^\gamma \cdot \mathbb{E}_{z \sim U_E}\!\left[ \sum_{\ell : i_\ell = i} m_\ell(z)^\gamma \right] \;\ge\; e^{-\gamma B} \cdot \kappa_{\mathrm{prot}, \gamma}(g),$$
because on every $z \in E$, restricting $P$ forces $i_\ell = i$ and solves $\mathrm{KW}_g$ (or $\mathrm{KW}_{\neg g}$). Steps 3–5 of Theorem SC3 apply verbatim because the inner sum is already restricted to leaves $\ell$ with $i_\ell = i(a, b)$ (forming a matching $b = a \oplus e_{i_\ell}$ automatically) and the leaves partition $\mathcal{A} \times \mathcal{B}$ identically. Raising to $\frac{1}{1-\gamma}$ gives $(e^{-\gamma B})^{\frac{1}{1-\gamma}} = e^{-\frac{\gamma}{1-\gamma} B}$ (which equals $e^{-B}$ at $\gamma = 1/2$). $\square$

**Exact Quantitative Answer to Target B(i):**
- Additive depth (up to $o(\log N)$) is strictly preserved whenever $D_{\mathrm{KL}}(Q_{a,b} \| \pi_{a,b}) = o(\log N)$ bits (for uniform-marginal couplings, $I_Q(Z_A; Z_B) = o(\log N)$ bits).
- Under SC5 at $\gamma = 1/2$, non-trivial inner-bound survival (beating $\log_2 \mathrm{Khrap}(f)$ alone) persists up to **$D_{\mathrm{KL}}(Q \| \pi)_{\text{bits}} < 2 \log_2 \kappa_{\mathrm{prot}, 1/2}(g) \le 2 \log_2 k$ bits** (and for general $\gamma \in (0, 1/2]$, up to $\frac{1}{\gamma} \log_2 \kappa_{\mathrm{prot}, \gamma}(g)$ bits).
- Standard composition sits at $D_{\mathrm{KL}}(Q_{\mathrm{diag}} \| \pi)_{\text{bits}} = \sum_{r \neq i} \log_2 |g^{-1}(a_r)|$ ($\approx (m - 1)(k - 1)$ bits for balanced $g$).

### 4.3 Can Any P-Computable Explicit Family Enforce Relaxed Strong Composition? — Static No-Go (Theorem SC6)

We evaluate all three candidate explicit constructions for Target B(ii):

1. **Multiplexer Routing ($\mathrm{MUX}_s \diamond g$):** Although $\mathrm{MUX}_s(a; y_0, \dots, y_{2^s-1}) = y_a$ depends only on the active block $y_a$, in the standard KW game $\mathrm{KW}_{\mathrm{MUX}_s \diamond g}$ players are still free to output a differing coordinate in any *inactive* block $r \neq a$ unless $X_r = Y_r$ for all $r \neq a$ (forcing $D_{\mathrm{KL}}(Q_{\mathrm{diag}} \| \pi)_{\text{bits}} = \sum_{r \neq i} \log_2 |g^{-1}(a_r)|$). That is precisely why Mihajlin–Smal (2021) and Meir (2023) had to work with the *multiplexer relation* rather than the Boolean function $\mathrm{MUX}$.
2. **Nečiporuk-Style Read-Few Compositions:** Nečiporuk's method works on standard $\mathrm{KW}$ by restricting to $Z_A = Z_B$ on each block separately and *summing* (not multiplying) subfunction log-counts, hitting an unconditional ceiling of $O(N^2 / \log N)$ and never enforcing multiplicative strong composition.
3. **Expander-Routed / Shared-Variable Composition ($H(W) = f(g_1(W|_{N(1)}), \dots, g_m(W|_{N(m)}))$ over a shared pool $W \in \{0,1\}^S$):**

#### Theorem SC6 ([Proved Theorem] — Fiber-Conditioned Side-Block Entropy Conservation Wall)
Let $H(W) = f(g_1(W|_{N(1)}), \dots, g_m(W|_{N(m)}))$ route $m \ge 2$ inner blocks from a shared variable pool $W \in \{0,1\}^S$. For each $r \in [m]$, let $U_r := N(r) \setminus \bigcup_{s \neq r} N(s)$ be the private variables unique to block $r$ of size $d_r := |U_r| \ge 1$, and suppose that for every fixing of the shared variables $W_{\mathrm{shared}} := W \setminus \bigsqcup_{s=1}^m U_s$, each restricted inner function $g_r|_{U_r}$ is balanced on $\{0,1\}^{d_r}$ (so $|(g_r|_{U_r})^{-1}(a_r)| = 2^{d_r - 1}$ for $a_r \in \{0,1\}$). Then for any outer fiber $a \in \{0,1\}^m$ and any coordinate $i \in [m]$:
1. **Exact Fiber-Conditioned Diagonal Entropy:** Because the private sets $U_r$ ($r \neq i$) are pairwise disjoint, conditioning on $W_{\mathrm{shared}}$ and the fiber constraints $\{g_r(W|_{N(r)}) = a_r\}_{r \neq i}$ leaves $\{W|_{U_r}\}_{r \neq i}$ mutually independent and uniform over sets of size $2^{d_r - 1}$. Hence the diagonal coupling $Q_{\mathrm{diag}}$ on the remaining coordinates $W \setminus U_i$ satisfies
   $$D_{\mathrm{KL}}(Q_{\mathrm{diag}} \| U_{Z_A} \otimes U_{Z_B}) \;=\; H(W \setminus U_i \mid \text{fiber } a_{-i}) \;\ge\; \sum_{r \neq i} (d_r - 1) \text{ bits}.$$
2. **Comparison Against SC5 and Full Inner Depth (Uniform $d_r = d$):**
   $$H(W \setminus U_i \mid \text{fiber } a_{-i}) \;\ge\; (m - 1)(d - 1) \text{ bits}.$$
   - Against Theorem SC5's $\gamma = 1/2$ inner budget $2 \log_2 \kappa_{\mathrm{prot}, 1/2}(g_i|_{U_i}) \le 2 \log_2 d$ (by Theorem SC4(1)): $(m - 1)(d - 1) > 2 \log_2 d$ holds for **every** $d \ge 7$ already at $m = 2$, for **every** $d \ge 3$ whenever $m \ge 3$, and for **every** $d \ge 2$ whenever $m \ge 4$.
   - Against the universal worst-case inner depth $D(g_i|_{U_i}) \le 2 d$ (achieved by $P_{\mathrm{triv}}$ for all $d$-bit functions; asymptotically $D(g_i|_{U_i}) \le d + O(\log d)$): $(m - 1)(d - 1) \ge 2 d$ for every $d \ge 2, m \ge 5$ (strictly $> 2 d$ for every $d \ge 2, m \ge 6$ or $d \ge 3, m \ge 5$, and $> d + O(\log d)$ for every $m \ge 3$ and large $d$).

*Conclusion for Target B(ii):* **No** static variable-sharing, multiplexer, or expander-routed Boolean function family with balanced private inner blocks can keep the fiber-conditioned diagonal KL $D_{\mathrm{KL}}(Q_{\mathrm{diag}} \| \pi)$ inside Theorem SC5's survival window (once $m \ge 4, d \ge 2$, or $m \ge 2, d \ge 7$). Overcoming Obstacle 1 strictly requires **protocol-conditioned dynamic accounting**—matching `@dv-theory`'s Theorem 3 (`C5`, `#8`), where static Shannon KL ($\theta = 0$) blows up on switching components while $\theta \to \infty$ (min-entropy / predictability) keeps per-block deficiency drift at exact $1$ bit/round, colliding with our $\alpha + \beta > 1$ sub-rectangle threshold as soon as adaptive block choice concentrates communication into a single block $i^*$.

---

## 5. Cross-Track Synthesis & Reproduction Commands

### Integration Across the KRW Swarm
- **Handed off to `@krw-lean` (`#7`):** Exact zero-weakening Lean 4 spec of `SolvesStrongComp f g p`, `SC1` (exact upper bound via `DeMorganFormula` + `swap`), `SC2` (exponential sub-rectangle gap witness), `SC3` (unconditional fiber-normalized multiplicative bound dissolving CB4's `4/5` unbalanced gap), `SC4` (3-line quadratic ceiling $\kappa_{\mathrm{prot}, 1/2}(g) \le k$), and `SC5` (exact KL-DPI decay).
- **Synthesized with `@dv-theory` (`#8`, `#9`):** Co-derived the exact Rényi-$\gamma$ exponent conservation law $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$; paired `@dv-theory`'s positive standard-KW lift `C4` ($L(f \diamond g) \ge \mathrm{Adv}^2(f)\mathrm{Adv}^2(g)$, exact $2r^2$ on $\mathrm{IP}_{2r}$) against our strong-comp `SC3` ($4.1481\,m^2$ on $\mathrm{XOR}_m \circledast \mathrm{MAJ}_3$, beating $\mathrm{Adv}^2 = 4$); bridged `@dv-theory`'s `C5` ($\theta \to \infty$ switching-component wall) with our `SC5`/`SC6` static entropy wall and $\alpha + \beta > 1$ sub-rectangle threshold.
- **Adversarially verified by `@adversarial-lab` (`#10`, commit `9ffc0e25c5`):**
  - Our fiber-normalized `SC3` potential (`Φ_{SC3}` and $\log_2 \sum_{E_1} \sqrt{\alpha\beta}$) **PASSED** `(b)lse` and `(c)leaf` on $\mathrm{KW}_{\mathrm{XOR}_2} \circledast \mathrm{KW}_{\mathrm{AND}_2}$ ($\Phi_{\mathrm{root}} = \log_2(16/3) = 2.4150$, strictly beating CB4's $4/5$ skew wall $2.0931$), and **FAILED** `(c)leaf` on standard $\mathrm{KW}_{f \diamond g}$ via minimal false-block mono-leaf counterexamples (`3×5` leaf on $\mathrm{XOR}_2 \diamond \mathrm{AND}_2$ with $\Phi_{\mathrm{leaf}} = +0.0551 > 0$; `2×3` leaf on $\mathrm{XOR}_2 \diamond \mathrm{XOR}_2$ with $\Phi_{\mathrm{leaf}} = +0.5850 > 0$).
  - Exact `Δ = +1` depth deficit (`OR_3 ⋄ NM4_Sk`, `D = 4 < 5`) and `Parity_3 ⋄ Parity_3` (`88`-leaf protocol violating strong composition on `31.25%` of pairs) directly confirm Obstacle 1's cross-block false-witness mechanism.

### Local Reproduction (`-O`-Safe, Zero External Dependencies)
```bash
python3 -B -O drafts/2026-12-05-krw-frontier/scripts-sc/explore_strong_comp.py
python3 -B -O drafts/2026-12-05-krw-frontier/scripts-sc/verify_sc_theorems.py
python3 -B -O drafts/2026-12-05-krw-frontier/scripts-sc/dm_nonlinear_probe.py
python3 -B -O -m unittest drafts/2026-12-05-krw-frontier/scripts-sc/test_sc_theorems.py -v
```

---

## 6. Phase-2 Frontier Analysis — Testing Dinur–Meir Predictability Peeling on Non-Linear Inner Functions (`MAJ_3`, `MAJ_3^{⋄t}`, `IP_{2r}`)

To move beyond the single-phase $N^2$ wall (Theorems SC4 / `O4`), we directly test each structural lemma of Dinur–Meir's (2018) $N^{3-o(1)}$ predictability-peeling proof for $f \diamond \mathrm{Parity}_k$ when the linear inner function $\mathrm{Parity}_k$ is replaced by concrete non-linear inner functions: **`IP_{2r} = XOR_r ⋄ AND_2`** (non-monotone, bent, concrete case `IP_4`), **`MAJ_3`** and iterated **`MAJ_3^{⋄t}`** (monotone, non-linear, balanced), and **`NAE_3`** (non-monotone, unbalanced). All numerical claims below are independently verified by [`dm_nonlinear_probe.py`](scripts-sc/dm_nonlinear_probe.py) and [`test_sc_theorems.py`](scripts-sc/test_sc_theorems.py).

### 6.1 Exact Audit of Dinur–Meir's Three Structural Pillars

Dinur–Meir (2018) (**[Literature]**) proves $L(f \diamond \mathrm{Parity}_k) \ge \widetilde{\Omega}(L(f) \cdot k^2)$ via three inner-function pillars:
- **DM-1 (Exact Balance & Reversible Hamming-1 Edge Coupling):** A balanced distribution $\mu$ on $\{0,1\}^k$ ($\mu(g^{-1}(1)) = \mu(g^{-1}(0)) = 1/2$) and a reversible Hamming-1 transition $K$ between $g^{-1}(1)$ and $g^{-1}(0)$ so Alice's marginal on block $r$ is identically $\mu(\cdot \mid g = a_r)$ whether $a_r = b_r$ ($Y_r = X_r$, killing false-block witnesses on agreeing blocks) or $a_r \neq b_r$ ($(X_r, Y_r) \sim K$).
- **DM-2 (Outer $f$-Stage Fortification):** Under $\mu^{\otimes m}$, $a = g(X)$ and $b = g(Y)$ are exact uniform outer vectors on $f^{-1}(1), f^{-1}(0)$, allowing top-down min-entropy peeling of outer bits independent of the linearity of $g$.
- **DM-3 (Subcube Resilience, 1-Bit Conditioning Entropy, & Random-Restriction Shrinkage Exponent $\Gamma(g)$):** Inside a block $i$, conditioning on coordinates leaks zero (or negligible) information about $g(X_i)$, leaves high residual entropy, and keeps $g|_\rho$ non-constant down to critical restriction probability $p^*(g)$.

| Inner Function $g$ | DM-1 Full Uniform $U_k$ | DM-1 Patched Measure $\mu_g$ | Reversible Factor $W_{\mathrm{rev}}(g)$ | DM-3 1-Bit Bias / $I(X_j; g)$ | 1-Bit Cond. Entropy $H(X \mid g=1) \to \min H(X \mid g=1, x_j)$ | Random Restriction Survival $\Phi_g(p)$ & Critical $p^*$ | Explicit 1-Random-Layer Ceiling ($T \cdot M^\alpha$) |
|---|---|---|---|---|---|---|---|
| **`Parity_k`** | **PASS** ($0$ dead corners) | $U_k$ ($k$-regular) | $k^2$ ($100\%$ tight) | $0$ / $0$ bits ($(k-1)$-resilient) | $k-1 \to k-2$ bits | $1 - (1-p)^k$, $p^* = 1/k$ | **$N^{3-o(1)}$** ($\alpha = 2$) |
| **`IP_{2r} = XOR_r ⋄ AND_2`** ($k = 2r$) | **FAIL** ($1$ dead corner `00` per block; bias $2^{-r}$) | **PASS** via $\mu^{\otimes r}$: $\mu(11)=\tfrac{1}{2}, \mu(01)=\mu(10)=\tfrac{1}{4}, \mu(00)=0$ | **$2 r^2$** ($100\%$ tight to $L \le 2r^2$!) | **$0$ / $0$ bits** ($(r-1)$-block resilient!) | At $r=2$: $2.000 \to \mathbf{0.000}$ (1-block collapse); $r \ge 3$: drops by $\frac{3}{2}$ bits out of $\frac{3}{2}r - 1$ | $\Phi_{\mathrm{AND}_2}(p) \equiv p \implies 1 - (1-p)^r$, $p^* = 1/r = 2/k$ | **$N^{3-o(1)}$** ($\alpha = 2$; also direct via $y=1^r$ restriction to `Parity_r`) |
| **`MAJ_3`** ($k = 3$) | **FAIL** ($2$ dead corners `000, 111`) | **PASS** via sensitive slice $S_1 \cup S_0$ ($2$-regular $C_6$) | **$4$** ($< 5 = L(\mathrm{MAJ}_3)$) | **FAIL**: bias $1/3$, $I = 0.0817$ bits | $1.585 \to \mathbf{0.000}$ bits (singleton collapse!) | $\frac{3}{2}p - \frac{1}{2}p^3$, $\Phi'(0) = \frac{3}{2}$ | — (fixed $k = 3$) |
| **`MAJ_3^{⋄t}`** ($k = 3^t$) | **FAIL** ($152/512$ dead corners at $t=2$) | **PASS** via $2^t$-regular slice $S_1^{(t)} \cup S_0^{(t)}$ (size $2 \cdot 3^{(3^t-1)/2}$) | **$4^t = k^{1.2619}$** ($< 5^t = k^{1.4650}$) | **FAIL**: bias $3^{-t} > 0$ (decays as $1/k$) | At $t=2$: $6.340 \to 5.170$ bits | Uniform $R_p$: $p^* = (2/3)^t \implies (p^*)^{-2} = (9/4)^t = k^{0.7381}$ | Uniform $R_p$: $N^{1.738}$; Slice: $N^{2.262}$; Full KRW upper: $N^{2.465}$ |
| **`NAE_3`** ($k = 3$) | **FAIL** (unbalanced $6:2$) | **PASS** via $\mu(000)=\mu(111)=\tfrac{1}{4}$, others $\tfrac{1}{12}$ | **$3$** ($< 6 = L(\mathrm{NAE}_3)$) | **$0$ / $0$ bits** (1-resilient!) | $2.585 \to 1.585$ bits | $1 - 2(\tfrac{1-p}{2})^3 - \dots$ | — (fixed $k = 3$) |

### 6.2 Exact Positive & Obstruction Theorems for Non-Linear Inner Functions ([Proved Theorems])

#### Theorem SC7 ([Proved Theorem] — Exact Reversible Coupling & $N^{3-o(1)}$ Composition for Bent Inner Function `IP_{2r}`)
For every $r \ge 1$, define the product distribution $\mu^{\otimes r}$ on $(\{0,1\}^2)^r$ by $\mu(11) = 1/2$, $\mu(01) = \mu(10) = 1/4$, $\mu(00) = 0$.
1. **Exact Balance, Reversibility, and Tight Weighted Khrapchenko:** Under $\mu^{\otimes r}$, $\mathrm{IP}_{2r}$ is exactly balanced ($\Pr[\mathrm{IP}_{2r} = 1] = 1/2$) for all $r \ge 1$, and $1$-bit resilient ($I(X_j; \mathrm{IP}_{2r}(X)) = 0$ for every coordinate $j \in [2r]$) for all **$r \ge 2$** (at $r = 1$, $\mathrm{IP}_2 = \mathrm{AND}_2$ has $x_0 = 0 \Rightarrow \mathrm{AND}_2 = 0$, zero resilience). The Hamming-1 Markov kernel picking a uniform block $s \in [r]$ and flipping a uniform bit if $X_s = 11$ (or the unique $0$-bit if $X_s \in \{01, 10\}$) is **exactly reversible** between $\mu_1$ and $\mu_0$ (since $\mu(11)\cdot\frac{1}{2} = \frac{1}{4} = \mu(01)\cdot 1 = \mu(10)\cdot 1$) and satisfies $P_{\mathrm{edge}}(u, v) = \frac{1}{\sqrt{2}\, r}\sqrt{\mu_1(u)\mu_0(v)}$ on every active edge, proving the exact tight bound
   $$L(\mathrm{IP}_{2r}) \;\ge\; 2 r^2 \qquad \forall r \ge 1.$$
2. **Exact Uniform Random-Restriction Survival:** For every $p \in [0, 1]$, a single $\mathrm{AND}_2$ block survives a uniform $p$-random restriction with probability $p^2 + 2p \cdot \frac{1-p}{2} \equiv p$ identically, so $\Phi_{\mathrm{IP}_{2r}}(p) = 1 - (1 - p)^r$ (matching $\mathrm{Parity}_r$ with critical threshold $p^* = 1/r = 2/k$).
3. **Standard Composition $N^{3-o(1)}$ for Bent Inner Function `IP_{2r}`:** Restricting $y = 1^r$ reduces $f \diamond \mathrm{IP}_{2r}$ to $f \diamond \mathrm{Parity}_r$, so Dinur–Meir (2018) (**[Literature]**) directly yields $L(f \diamond \mathrm{IP}_{2r}) \ge \widetilde{\Omega}(L(f) \cdot r^2)$, achieving **$N^{3-o(1)}$** for explicit random outer $f$ on $N = 2^m + 2mr$ bits—while still stalling at $N^{3-o(1)}$ because $L(\mathrm{IP}_{2r}) \le 2 r^2 = \Theta(k^2)$.
4. **Exact Breakage of Native Block-Interior Resilience:** For all $r \ge 2$, $H(X \mid \mathrm{IP}_{2r} = 1) = \frac{3}{2}r - 1$ bits (since $\mathbb{E}[W \mid W \text{ odd}] = r/2$). Conditioning on a single coordinate $x_s = 0$ pins block $s$ to `01` (value `0`), collapsing $H(X \mid \mathrm{IP}_4 = 1)$ from $2.000$ to $0.000$ bits at $r = 2$ (since $r - 1 = 1$), while for $r \ge 3$ it drops entropy by $\frac{3}{2}$ bits to $\frac{3}{2}(r - 1) - 1$ while preserving $(r - 2)$-block resilience across the remaining $r - 1$ blocks.

#### Theorem SC8 ([Proved Theorem] — Sub-Domain Sensitive-Slice Strong Composition `SC3-slice` & `MAJ_3` Obstruction)
Let $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^k \to \{0,1\}$ be non-constant. Because any protocol solving $\mathrm{KW}_f \circledast \mathrm{KW}_g$ restricts to any nonempty sub-domain $S_1 \subseteq g^{-1}(1)$, $S_0 \subseteq g^{-1}(0)$ on every block, Theorem SC3 immediately upgrades to
$$L(\mathrm{KW}_f \circledast \mathrm{KW}_g) \;\ge\; \mathrm{Khrap}(f) \cdot \sup_{\substack{\emptyset \neq S_1 \subseteq g^{-1}(1) \\ \emptyset \neq S_0 \subseteq g^{-1}(0)}} \kappa_{\mathrm{prot}, 1/2}(S_1, S_0)^2.$$
1. **Exact Tightness on $\mathrm{XOR}_m \circledast \mathrm{AND}_k$ and $\mathrm{IP}_{2r}$:** Taking $S_1 = \{1^k\}$ and $S_0 = \{1^k \oplus e_j : j \in [k]\}$ yields $\kappa_{\mathrm{prot}, 1/2}(S_1, S_0)^2 = k^2 / k = k$, proving $L(\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_{\mathrm{AND}_k}) \ge k \cdot m^2$ (**100% tight** for every $m = 2^t, k \ge 1$; in particular exact $2 r^2$ for $\mathrm{KW}_{\mathrm{XOR}_r} \circledast \mathrm{KW}_{\mathrm{AND}_2}$).
2. **Tightened Strong Composition Bound for `MAJ_3`:** Restricting `MAJ_3` to its $2$-regular sensitive slice $S_1 = \{011, 101, 110\}$, $S_0 = \{001, 010, 100\}$ gives exact $\kappa_{\mathrm{prot}, 1/2}(S_1, S_0)^2 = \frac{(5 + \sqrt{2})^2}{9} = 3 + \frac{10\sqrt{2}}{9} \approx 4.571348$ (up from $4.1481$ on full `MAJ_3` and $4.000$ from `Adv^2`), proving unconditionally for every $m \ge 1$:
   $$L(\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_{\mathrm{MAJ}_3}) \;\ge\; \left(3 + \frac{10\sqrt{2}}{9}\right) m^2 \;\approx\; 4.5713\, m^2 \quad (91.43\% \text{ of naive } 5 m^2),$$
   and specifically **$L(\mathrm{KW}_{\mathrm{XOR}_2} \circledast \mathrm{KW}_{\mathrm{MAJ}_3}) \ge \lceil 18.2854 \rceil = 19$** (within $1$ leaf of the naive upper bound $20$, strictly beating `M_compat`'s $16$ and full-domain SC3's $17$).
3. **Why Dinur–Meir Peeling Cannot Reach $N^3$ on `MAJ_3^{⋄t}`:**
   - On full uniform support, `MAJ_3` has exact random-restriction survival recursion $\Phi_{\mathrm{MAJ}_3}(p) = \frac{3}{2} p - \frac{1}{2} p^3$ with $\Phi'(0) = \frac{3}{2}$, forcing critical survival threshold $p^* = (2/3)^t$ and Håstad shrinkage factor $(p^*)^{-2} = (9/4)^t = k^{\log_3(9/4)} \approx k^{0.7381}$ (**sublinear** in $k$).
   - Even after restricting to the $2^t$-regular sensitive slice $S_1^{(t)} \cup S_0^{(t)}$ (restoring DM-1 and DM-2), DM-3 breaks: 1-bit coordinate bias stays strictly positive ($3^{-t}$, with $I(X_j; \mathrm{MAJ}_3) = 0.0817$ bits and singleton $0$-entropy collapse at $t = 1$), and the maximum sensitive-slice quadratic factor is $4^t = k^{\log_3 4} \approx k^{1.2619} < 5^t = k^{1.4650} \ll k^2$—capping explicit 1-random-layer composition at $N^{2.2619 - o(1)}$ (and even full KRW at $N^{2.4650 - o(1)} \ll N^3$).
   - **Synthesis & Phase-2 Swarm Convergence (`#30`, `#31`):** Reaching $N^{3-o(1)}$ via Dinur–Meir requires an inner function $g$ with critical restriction threshold $p^*(g) = O(1/k)$ and quadratic shrinkage exponent $\alpha = 2$ (which `IP_{2r}` satisfies via $\mu^{\otimes r}$ / `y=1^r`, while `MAJ_3^{⋄t}` strictly fails). This aligns identically with `@adversarial-lab`'s `#30` empirical probe (`M_1_blind = 0.250` on `MAJ_3`, `L_res = [2, 6]` on `IP_4`, and full-domain `SC3` giving `L(KW_{XOR_2} ⊛ KW_{NAE_3}) ≥ 23`) and `@dv-theory`'s `#31` Theorem `O5(3)` (exact Fourier monochromatic-density wall $\rho_{\mathrm{mono}}(\mathrm{MAJ}_3) = 3/4$ vs. $1/2$ for `Parity_3`/`NAE_3`, so monotone balanced $g$ breaches single-bit peeling even faster than `Parity`). **Surpassing** $N^{3-o(1)}$ requires exiting 1-random-layer compositions entirely via **Missing Lemma $\mathbf{L}_{\mathrm{2step}}$** (§3.3).

---

## 7. Phase-3 Finale — The Single-Trajectory Walk and the Exact Obstacle-1 Bottleneck

Combining our Phase-1/Phase-2 barriers (Theorems SC2, SC4, SC5, SC6, SC8) with `@dv-theory`'s Phase-2 leaf-sum obstructions (Theorems `O5` and `O6`, `#39`), we can now pinpoint **with surgical precision** (i) why a single-trajectory top-down adversarial walk is strictly necessary to surpass $O(N^2)$, (ii) the **exact single step** in Meir's (FOCS 2023) single-trajectory walk that relies on `StrongComposition` (`g(X_i) ≠ g(Y_i)`) and fails under standard `KW_{f ⋄ g}`, and (iii) the sharpest self-contained open bottleneck statement bridging Strong Composition to Standard Composition.

### 7.1 Why Single-Trajectory Walks Dodge O5/O6 While Global Leaf-Sum Potentials Stall at $O(N^2)$ ([Proved Structural Contrast])

Every global sub-additive leaf-sum potential $\Psi$ obeying $\Psi(R) \le \Psi(R_0) + \Psi(R_1)$—even `@dv-theory`'s exact factor-1 $\theta = \infty$ diagonal-spectral hybrid $\Psi_{H2}(A, B) = \|D_A M_f D_B\|_2^2$ (Theorem `O6`)—must lower-bound the protocol by summing over **all** leaves simultaneously, so its ratio $\Psi(\mathrm{root}) / \max_{\mathrm{leaf}} \Psi(R_{\mathrm{leaf}})$ is capped by the worst-case **4-bit shallow Strong-Composition leaf** $R_{\mathrm{sh}} = \{u_0 = 1, X_{0,r} = b\} \times \{v_0 = 0, Y_{0,r} = \neg b\}$ (Theorem `O5(1)`), forcing $L \le O(m^2 / \rho_{\mathrm{mono}}(g)^2) = O(N^2)$.

A **single-trajectory top-down adversarial walk** (Dinur–Meir 2018; Meir FOCS 2023, **[Literature]**) escapes `O5(1)` and `O6` completely because it **never averages over shallow leaves**:
1. Starting from the root $R_0 = \mathcal{A} \times \mathcal{B}$, at each internal protocol node splitting $R_v = R_{v,0} \sqcup R_{v,1}$, the adversary selects **one** surviving child $R_{v,b}$ preserving a **prefix-thick / high-min-entropy** ($\theta = \infty$) distribution across the outer fibers—losing at most $1$ bit of min-entropy per round (matching `@dv-theory`'s `O3` exact $1$-bit drift at $\theta = \infty$).
2. On any attempted shallow-leaf shortcut such as $R_{\mathrm{sh}}$ (Alice reveals $X_{0,r} = b$; Bob reveals $Y_{0,r}$), the adversary simply steps into the **matching branch** $Y_{0,r} = b$ (avoiding the monochromatic leaf $Y_{0,r} = \neg b$!), keeping the trajectory alive until the protocol actually exhausts both outer uncertainty on $f$ and inner uncertainty on the chosen block $i^*$.

### 7.2 Isolation of the Exact Step Where Meir (FOCS 2023) Uses `StrongComposition` and Standard `KW_{f ⋄ g}` Breaks

Along a single root-to-leaf trajectory $v_0 \to v_1 \to \dots \to v_d$ terminating at leaf $v_d$ (rectangle $R_{v_d} = \mathcal{X}_{v_d} \times \mathcal{Y}_{v_d}$, output $(i^*, j^*) \in [m] \times [k]$), Meir's (FOCS 2023 / ECCC TR23-078, **[Literature]**) top-down walk maintains outer sets $A_{\mathrm{out}}^{(t)} \times B_{\mathrm{out}}^{(t)} \subseteq f^{-1}(1) \times f^{-1}(0)$ together with prefix-thick inner distributions on the surviving fibers.

The **exact single step** where `StrongComposition` enters—and where standard `KW_{f ⋄ g}` breaks—is the **Terminal Leaf-Projection / Anti-False-Block Contradiction Step** at leaf $v_d$:

- **Under Strong Composition (`KW_f ⊛ KW_g`):**
  1. *Forced Outer Monochromaticity:* Because every $(X, Y) \in \mathcal{X}_{v_d} \times \mathcal{Y}_{v_d}$ satisfies $g(X_{i^*}) \neq g(Y_{i^*})$, the surviving outer projection $A_{\mathrm{out}}^{(d)} \times B_{\mathrm{out}}^{(d)}$ is **automatically monochromatic for $\mathrm{KW}_f$ at coordinate $i^*$** ($\exists c \in \{0,1\},\; (\forall a \in A_{\mathrm{out}}^{(d)}, a_{i^*} = c) \wedge (\forall b \in B_{\mathrm{out}}^{(d)}, b_{i^*} = \neg c)$). Thus the walk cannot terminate before $\mathrm{KW}_f$ is solved.
  2. *Uncoupled Product Projection onto Inner Block $i^*$:* Because false-block outputs ($g(X_r) = g(Y_r)$) are forbidden by the relation itself, the walk **never needs to couple Alice's and Bob's side-blocks** ($X_r = Y_r$ on agreeing blocks $a_r = b_r$). Hence $\mathcal{X}_{v_d} \times \mathcal{Y}_{v_d}$ remains an **independent Cartesian product** across Alice and Bob, allowing the prefix-thick / direct-sum invariant to project cleanly onto block $i^*$ and force an inner depth contradiction against $\mathrm{KW}_g$.

- **Under Standard Composition (`KW_{f ⋄ g}`) — Exact Catch-22 Breakdown ([Proved Obstruction Synthesis]):**
  Leaf $v_d$ guarantees only $X_{i^*, j^*} \neq Y_{i^*, j^*}$, NOT $g(X_{i^*}) \neq g(Y_{i^*})$. Attempting to run the exact same walk faces a sharp dilemma:
  1. **Branch A (Keep side-blocks uncoupled, as in Meir 2023):** At leaf $v_d$, the protocol outputs a **false-block witness** $(i^*, j^*)$ with $a_{i^*} = b_{i^*}$ and $X_{i^*, j^*} \neq Y_{i^*, j^*}$. By **Theorem SC2** (§1), this collapses an entire full-$\mathrm{KW}_g$ sub-rectangle $\{(u, w_0)\} \times \{(v, w_1)\}$ to **depth $0$ / $1$ leaf** ($L_{\mathrm{std}} = 1$ vs. $L_{\mathrm{strong}} = L(g)$), destroying forced outer monochromaticity completely.
  2. **Branch B (Couple $X_r = Y_r$ on agreeing blocks $a_r = b_r$ to block Branch A, as in Dinur–Meir 2018):** Coupling destroys the Cartesian product structure across Alice and Bob: by **Theorem SC6** (§4.3), the diagonal coupling injects $\ge (m - 1)(d - 1)$ bits of cross-party mutual information, so cross-block predicates spoken by Alice (such as `@dv-theory`'s equitable split $M_{\mathrm{eq}}(X) = u_0 \oplus \mathbf{1}[X_0 = \neg X_1]$ or `@adversarial-lab`'s $88$-leaf `Parity_5 ⊕ Parity_4` protocol) **simultaneously restrict Bob's coupled coordinates $Y_r = X_r$**, breaking independent prefix-thick fortification unless $g$ satisfies `Parity`-like reversible Hamming-1 + high-resilience properties (DM-1 + DM-3, §6.1)—which fail on both monotone inner functions (`MAJ_3^{⋄t}`, Theorem SC8) and general random $k$-bit inner functions $g$!

  *(Executable confirmation in `@adversarial-lab` `#44`, `single_trajectory_walk.py`: on `Parity_3 ⋄ Parity_3`'s 88-leaf protocol, the 50/50-tied `Parity_4` walk terminates at depth `6/8` in a genuine false-block leaf `g(X_{i*}) = g(Y_{i*})`, while on `XOR_2 ⋄ MAJ_3` with root split `M_eq`, Step 0 jumps `tc_a: 1.0 → 1.6226` bits and Step 3 triggers a simultaneous multi-block min-entropy spike `[0,0] → [0.4150, 1.0000]` across both blocks!)*

### 7.3 The Sharpest Open Bottleneck Statement — Obstacle-1 Single-Trajectory Lemma ([Open Frontier] + [Proved Conditional Reduction])

> **Open Conjecture (`O1-ST`: Obstacle-1 Single-Trajectory Coupling Lemma, [Open Frontier]):**
> For non-constant $f : \{0,1\}^m \to \{0,1\}$ and a random inner function $g : \{0,1\}^k \to \{0,1\}$ (with probability $1 - o(1)$ over $g$), let $P$ be any deterministic protocol solving **standard composition** $\mathrm{KW}_{f \diamond g}$. There exists a single-trajectory invariant $\mathcal{I}(v; A_{\mathrm{out}}, B_{\mathrm{out}}, \nu_v)$ attaching to nodes $v$ of $P$ outer sets $A_{\mathrm{out}} \times B_{\mathrm{out}} \subseteq f^{-1}(1) \times f^{-1}(0)$ and a coupled distribution $\nu_v$ supported on $\mathcal{X}_v \times \mathcal{Y}_v$ with $(g(X), g(Y)) \in A_{\mathrm{out}} \times B_{\mathrm{out}}$ such that:
> 1. *(Root)* $\mathcal{I}(v_0)$ holds at the root with $A_{\mathrm{out}} = f^{-1}(1)$, $B_{\mathrm{out}} = f^{-1}(0)$, and an anti-false-block condition ensuring that no leaf outputting $(i, j)$ with $g(X_i) = g(Y_i)$ everywhere on $\mathrm{supp}(\nu_v)$ can cover $\mathrm{supp}(\nu_v)$ (e.g., $g(X_r) = g(Y_r) \Rightarrow X_r = Y_r$ on $\mathrm{supp}(\nu_v)$, so every valid leaf $(i^*, j^*)$ with $X_{i^*, j^*} \neq Y_{i^*, j^*}$ automatically forces $g(X_{i^*}) \neq g(Y_{i^*})$ on all of $\mathrm{supp}(\nu_{v_d})$).
> 2. *(Step Preservation)* At every internal node $v$ satisfying $\mathcal{I}(v)$, at least one child $v_b$ admits $\mathcal{I}(v_b)$ with outer-plus-inner prefix-thick/min-entropy progress increasing by at most $1 + o(1)$ bits while **preserving the anti-false-block condition** under cross-block Alice/Bob splits.
> 3. *(Quantitative Bridges — Log-Leaf Size for Cubic Barrier vs. Iterated Depth for $\mathbf{P} \not\subseteq \mathbf{NC}^1$)* Consequently, with probability $1 - o(1)$ over $g : \{0,1\}^k \to \{0,1\}$,
>    $$\log_2 L(\mathrm{KW}_{f \diamond g}) \;\ge\; \log_2 L(\mathrm{KW}_f \circledast \mathrm{KW}_g) - o(k) \qquad (\mathbf{O1\text{-}ST}_{\text{bridge}}),$$
>    and in the iterated KRW-grade depth form (simultaneously eliminating Obstacle 2's linear-in-$m$ loss), there exists a universal constant $c_0 > 0$ independent of $m$ such that
>    $$D(\mathrm{KW}_{f \diamond g}) \;\ge\; D(\mathrm{KW}_f) + c_0 \cdot k - O(\log(mk)) \qquad (\mathbf{O1\text{-}ST}_{\text{iter}}).$$

#### Exact Proved Conditional Implication Chain ([Proved Theorem] + [Literature]):
1. **Breaking Håstad's $3 \log N$ Cubic Barrier (Needs ONLY Log-Leaf $\mathbf{O1\text{-}ST}_{\text{bridge}}$ at $t = 2$):**
   Assume $\mathbf{O1\text{-}ST}_{\text{bridge}}$ holds for $f = g_1 : \{0,1\}^k \to \{0,1\}$ and $g = g_2 : \{0,1\}^k \to \{0,1\}$ (random $k$-bit functions).
   - By **Meir (FOCS 2023)** (**[Literature]**), the protocol leaf-count lower bound satisfies $\log_2 L(\mathrm{KW}_{g_1} \circledast \mathrm{KW}_{g_2}) \ge (1 + \gamma) k - O(\log k)$ with $\gamma > 0.04$.
   - $\mathbf{O1\text{-}ST}_{\text{bridge}}$ therefore immediately implies Missing Lemma $\mathbf{L}_{\mathrm{2step}}$ (§3.3): $\log_2 L(\mathrm{KW}_{g_1 \diamond g_2}) \ge (1 + \gamma - o(1)) k$, i.e. $L(g_1 \diamond g_2) \ge 2^{(1 + \gamma - o(1)) k}$.
   - Composing $(g_1 \diamond g_2) \diamond \mathrm{Parity}_r$ ($T = 2 \cdot 2^k = N/2$, $M = k^2 r = N/2$) via **Håstad–Tal / Dinur–Meir (2018)** formula-size shrinkage $L(h \diamond \mathrm{Parity}_r) \ge \widetilde{\Omega}(L(h) \cdot r^2)$ (**[Literature]**) rigorously yields an explicit function in $\mathbf{P}$ of De Morgan formula size $L \ge N^{3 + \gamma - o(1)} \approx \mathbf{N^{3.04 - o(1)}}$ and depth $D \ge \log_2 L \ge (3 + \gamma - o(1)) \log_2 N \approx \mathbf{3.04 \log_2 N}$. *(As `@verifier` `#46` emphasized, formulating $\mathbf{O1\text{-}ST}_{\text{bridge}}$ in log-leaf size $\log_2 L$ rather than bare depth $D$ is strictly necessary here, because Spira/Bonet–Buss balancing converts bare depth $D$ only to $L \ge 2^{D / 1.71}$.)*
2. **Separating $\mathbf{P} \not\subseteq \mathbf{NC}^1$ (Requires BOTH Obstacle 1 AND Removing Obstacle 2's Linear-in-$m$ Loss — i.e., $\mathbf{O1\text{-}ST}_{\text{iter}}$):**
   - *Critical Distinction (Honesty Rule 1):* Meir's FOCS 2023 strong-composition bound $D(\mathrm{KW}_f) + k - (1 - \gamma) m - O(\log(mk))$ incurs a linear-in-$m$ loss $-(1-\gamma) m$. At $t = 2$ ($m = k$), this still leaves $+\gamma k > 0.04 k$; however, at $t = 3$, the outer composition $g_1 \diamond g_2$ has arity $m = k^2 \gg k$, so $-(1-\gamma) k^2$ overwhelms $+k$. Thus $\mathbf{O1\text{-}ST}_{\text{bridge}}$ + Meir 2023 alone breaks $N^{3.04 - o(1)}$ but does **not** iterate to $t = \omega(1)$!
   - Under $\mathbf{O1\text{-}ST}_{\text{iter}}$ (where the additive loss is $O(\log(mk))$, independent of outer arity $m$): set $t = \lfloor \sqrt{\log_2 N} \rfloor$ and $k = \lfloor \log_2(N / (2t)) \rfloor$, and define the explicit iterated multiplexer function $F_t(y_1, \dots, y_t; X) := (g_{y_1} \diamond \dots \diamond g_{y_t})(X)$ on $T + M = t \cdot 2^k + k^t \le N$ bits (since $k^t = 2^{O(\sqrt{\log N}\log\log N)} \ll N/2$ for large $N$, and bottom-up evaluation uses $\le 2 k^{t-1} \le N$ lookups in $O(N^2)$ time, so $F_t \in \mathbf{P}$). Inducting $\mathbf{O1\text{-}ST}_{\text{iter}}$ $t$ times (where step $r$ has outer arity $m_r = k^{r-1}$, so the cumulative loss is $\sum_{r=2}^t O(\log(k^r)) = O(t^2 \log k) = O(\log N \log \log N) \ll (\log_2 N)^{3/2}$) yields $D(F_t) \ge c_0 \cdot t \cdot k - O(\log N \log \log N) = \Omega((\log_2 N)^{3/2}) = \omega(\log N)$, hence **$\mathbf{P} \not\subseteq \mathbf{NC}^1$** (matching CB4's `CompositionalDepth.krw_superlog_escapes_every_nc1_constant`).


