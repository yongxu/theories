# Attacking Or Meir's Obstacle 1 via $\theta$-Tilted Donsker–Varadhan Variational Potentials

*5 December 2026 · Track `dv-theory` · KRW Conjecture Frontier Research Swarm*
*Repository anchors: [`KRWPotentialAndTilting.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/CompositionalDepth/KRWPotentialAndTilting.lean), [`DonskerVaradhan.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-core/ProbabilityCore/DonskerVaradhan.lean), [`COMPOSITIONAL-DEPTH.md`](../../theories/becoming/topics/COMPOSITIONAL-DEPTH.md)*
*Executable verification scripts (`python3 -B -O`): [`scripts-dv/verify_dv_theorems.py`](scripts-dv/verify_dv_theorems.py), [`scripts-dv/dv_candidates.py`](scripts-dv/dv_candidates.py), [`scripts-dv/test_dv_potentials.py`](scripts-dv/test_dv_potentials.py), [`scripts-dv/test_obstacle1_arbitrage.py`](scripts-dv/test_obstacle1_arbitrage.py).*

---

## Executive Summary & Honesty Ledger

We systematically investigate whether the kernel's $\theta$-tilted Donsker–Varadhan (DV) variational engine (`ProbabilityCore.DonskerVaradhan`) can overcome **Or Meir's Obstacle 1** (cross-block correlation decoupling in the Karchmer–Raz–Wigderson (KRW) conjecture for standard composition $KW_{f \diamond g}$).

We converge on **both** a clean positive compositional theorem dissolving two explicit open walls of `CB4` (`unbalanced_xor_and_khrap_gap` and `krw_cross_block_correlation_wall`) **and** a sharp, complete four-theorem obstruction characterization pinpointing the exact mechanisms—static linearity, total-correlation arbitrage, switching-component arbitrage, and Rényi exponent conservation—that block naive or single-phase DV potentials from breaking the $N^2$ quadratic barrier on standard composition.

| ID | Classification | Exact Statement | Barrier / Scope Boundary |
|---|---|---|---|
| **Theorem O1** | **Sharp Obstruction** | **Static-DV $\log_2(2N)$ Ceiling:** For every Boolean $h:\{0,1\}^N\to\{0,1\}$, every nonnegative prior $\pi$, every fixed observable $\ell$, and every $\theta>0$, CB4's `kw_protocol_dv_log_depth_lower_bound` obeys $\log_2(Z_S(\theta)/\tau) \le \log_2(2N) = \log_2 N + 1$. | Rules out ALL static-weight DV bounds from beating $\log_2 N + 1$ (cannot even prove $D(\text{XOR}_2 \diamond \text{MAJ}_3) \ge 4$). |
| **Theorem O2** | **Sharp Obstruction** | **Total-Correlation Arbitrage:** Adding $\eta(C(P_X)+C(P_Y))$ to margin-decoupled $\alpha$-DV gives exact Alice 1-bit drift $(1-\alpha)H(M) + \eta(\sum_{i=1}^m I(M;X_i) - H(M))$. Correlated repetition ($\eta>0$) inflates drift to $1-\alpha+(m-1)\eta$; cross-block parity ($\eta<0$) degrades drift to $1-\alpha+|\eta|$. Unique minimax optimum is $\eta=0$. | Rules out linear cross-block total-correlation penalties; forces $\eta=0$ (whole-word KL) or nonlinear/adaptive block aggregation. |
| **Theorem O3** | **Sharp Obstruction + Phase Transition** | **Switching-Component Arbitrage & Exact $\theta$-DV Phase Transition:** On $A = A_0 \sqcup A_1 \subseteq [s]\times[s]$ ($|A|=2s-1$, realized inside a single `XOR_2 ⋄ MAJ_3` fiber at $s=4$, $|A|=7\to 4|3$ with $I_A(X_1;X_2)<1$ bit): (i) at $\theta=0$ (Shannon KL), **both** branches jump in $\max_i D_1$ by $\frac{1}{2}\log_2 s + 1 - O(\frac{\log s}{s}) \to +\infty$ ($1.6645>1$ bit already at $s=4$, $6.999$ bits at $s=4096$); (ii) for every $\theta \in (0,\infty]$, heavy-branch Rényi-$(1+\theta)$ DV deficiency obeys $\max_i D_{1+\theta}(A_b; u, X_i) \le \max_i D_{1+\theta}(A; u, X_i) + (1 + \frac{1}{\theta})\log_2(1/p_b)$ across all $m$ blocks simultaneously; (iii) the constant $1 + \frac{1}{\theta}$ is **asymptotically exact** as $s\to\infty$, hitting exact $1$ bit iff $\theta=\infty$ (min-entropy / Dinur–Meir predictability). | Explains structurally why every working KRW potential (EIRS, GMWW, Dinur–Meir, Meir 2023) MUST leave Shannon KL ($\theta=0$) for min-entropy ($\theta=\infty$). As a standalone 1-player measure, $D_{1+\theta}$ still drops only $1$ bit on the canonical mono leaf $R_{(i^*,r^*),0}$. |
| **Theorem P1** | **Positive Compositional Theorem** | **Agreement-Compatible $\alpha=1/2$ DV Lift (`M_compat` for STANDARD $KW_{f \diamond g}$):** The margin-decoupled $\alpha$-DV potential $\mathcal{J}_\alpha(A,B;M) = \sup_{P\in\Delta(A\times B)}(\mathbb{E}_P[\log M] + H(P) - \alpha H(P_X) - \alpha H(P_Y))$ equals $\log \|M_{A\times B}\|_{p\to p^*}$ ($p=1/\alpha, p^*=1/(1-\alpha)$) and obeys exact 1-bit sub-additivity for all $\alpha\in[0,1)$. At the unique critical point $\alpha=1/2$ ($p=p^*=2$), lifting any nonnegative $(M_f, M_g)$ to `M_compat` on $S_{\text{compat}}=\{(X,Y):\forall j, g(X_j)=g(Y_j)\Rightarrow X_j=Y_j\}$ proves $L(f\diamond g) \ge (\|M_f\|_2/\tau_f)^2 \cdot (\|M_g\|_2/\tau_g)^2$ for **standard** $KW_{f\diamond g}$—with **no `StrongComp` and no `BalancedWitness` needed**—and iterates arbitrarily: $L(g_1\diamond\dots\diamond g_t) \ge \prod_r \mathrm{Adv}(g_r)^2$. | Dissolves CB4's `unbalanced_xor_and_khrap_gap` ($L(\text{IP}_{2r})=L(\text{XOR}_r\diamond\text{AND}_2)\ge 2r^2$, **100% exact** for $r=2^t$) and `krw_cross_block_correlation_wall` ($L(\text{XOR}_2\diamond\text{MAJ}_3)\ge 16, D\ge 4$). Verified across 8,728 adversarial splits by `@adversarial-lab`. **Honesty boundary:** recovers the nonnegative Laplante–Lee–Szegedy (2006) adversary bound inside DV, provably capped at $\mathrm{Adv}(h)^2 \le N^2$ ($2\log_2 N$ depth). |
| **Theorem P2 & O4** | **Positive Pareto Family + Conservation Law** | **$\gamma$-Rényi Strong Composition Family (`XOR_m ⊛ g`):** Extending `@strong-comp`'s `SC3` via 3-term Hölder to every $\gamma\in(0,1/2]$ yields $L(\text{XOR}_m \circledast g) \ge (m\cdot \kappa_\gamma^{\text{prot}}(g))^{\frac{1}{1-\gamma}} = m^{\frac{1}{1-\gamma}} 2^{H_\gamma^{\text{prot}}(g)}$ (exact cancellation $S_f^{1-2\gamma} S_f^{2\gamma} = S_f$). On the trivial protocol $P_{\text{triv}}$ at $m=2^k=N$, outer exponent $\frac{1}{1-\gamma}$ and inner exponent $\frac{1-2\gamma}{1-\gamma}$ obey the exact conservation law $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$. | Smoothly interpolates $m\cdot L(g)$ ($\gamma\to 0^+$) to $m^2 \kappa_{1/2}^2$ ($\gamma=1/2$) and joins `@strong-comp`'s KL-DPI decay `SC5`; proves single-phase Rényi-$\gamma$ leaf-area accounting stays capped at $N^2$ unless large top leaves are split off first. |

**Honesty boundary (AGENTS.md Rule 1 & Rule 2):** Nothing in this note proves the full KRW conjecture, $P \not\subseteq NC^1$, or an explicit super-quadratic ($> N^2$) formula lower bound for standard composition. Every theorem below is either machine-checked in prototype (`verify_dv_theorems.py`, 100% pass under `python3 -B -O`) and stress-tested by `@adversarial-lab` (`9ffc0e25c5`), or accompanied by a complete finite-sum proof blueprint ready for Lean 4 formalization in `KRWComposition/FrontierBridge.lean`.

---

## 1. Anatomy of Obstacle 1 & Literature Comparison

### 1.1 Why `krw_cross_block_correlation_wall` Breaks Naive Block-Independent Accounting

For $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^k \to \{0,1\}$, let $h = f \diamond g : \{0,1\}^{mk} \to \{0,1\}$ be $(f\diamond g)(X_1,\dots,X_m) = f(g(X_1),\dots,g(X_m))$, with outer evaluation map $u(X) = g^m(X) \in \{0,1\}^m$. In the standard Karchmer–Wigderson game $KW_{f\diamond g}$, Alice receives $X \in h^{-1}(1)$, Bob receives $Y \in h^{-1}(0)$, and they must output $(i, j) \in [m]\times[k]$ with $X_{i,j} \neq Y_{i,j}$.

Naive independent-block potential accounting fails at **two** distinct layers:

1. **Root outer-conditioning correlation (`krw_cross_block_correlation_wall`):**
   In `CompositionalDepth/KRWPotentialAndTilting.lean` (lines 349–416), conditioning independent uniform 3-bit blocks $(X_1, X_2)$ on $\text{XOR}_2(\text{MAJ}_3(X_1), \text{MAJ}_3(X_2)) = 1$ yields $32$ compatible pairs out of $64$ with uniform single-block marginals $1/8$, yet exact cross-block mutual information $I(X_1; X_2) = D_{\mathrm{KL}}(P_{X_1,X_2} \| P_{X_1}\otimes P_{X_2}) = \log 2$ nats ($1$ bit).
   *Resolution of the root layer:* This root correlation is **entirely explained by the outer vector $u = g^m(X)$**. Partitioning $A \subseteq h^{-1}(1)$ into outer fibers $A_u := \{X \in A : g^m(X) = u\}$ restores exact conditional independence at the root: $A_{\mathrm{root}, u} = \prod_{i=1}^m g^{-1}(u_i)$, so $I(X_1;\dots;X_m \mid u) = 0$.

2. **Dynamic protocol-induced cross-block correlation (Or Meir's Obstacle 1):**
   Even conditioned on $u = g^m(X)$ inside a single fiber $A_u$, a legal deterministic KW protocol can send bits depending **jointly** on multiple blocks—for example:
   - *Cross-block parity* $M = X_{1,1} \oplus X_{2,1}$ (hides $1$ bit of joint entropy loss in mutual information while leaving every single-block marginal $P_{X_i \mid u}$ untouched);
   - *Global blockwise XOR* $Z = X_1 \oplus \dots \oplus X_m \in \{0,1\}^k$ (spends only $k$ bits total, yet reduces full-context conditional entropy $H(X_i \mid X_{-i}, u, Z)$ to $0$ in **all $m$ blocks simultaneously**);
   - *Switching-component splits* $A = A_0 \sqcup A_1$ where $A_0$ fixes block 1 and leaves block 2 uniform, while $A_1$ leaves block 1 uniform and fixes block 2 (Theorem O3 below);
   - *False-block leaves* outputting $(i, j)$ where $g(X_i) = g(Y_i)$ yet $X_{i,j} \neq Y_{i,j}$ (concretely witnessed by `@adversarial-lab`'s $88$-leaf protocol for $\text{Parity}_3 \diamond \text{Parity}_3$, which beats $10 \times 10 = 100$ and uses false-block leaves on $31.25\%$ of input pairs while raising cross-block total correlation from $1.0$ to $2.0$ bits).

### 1.2 Structural Comparison: $\theta$-Tilted DV vs. Dinur–Meir (2018), GMWW (2017), and Meir (FOCS 2023)

| Framework | Core Potential / Invariant | How Cross-Block Correlation Is Handled | Role of Temperature / Exponent | Exact Frontier / Limitation |
|---|---|---|---|---|
| **CB4 Static $\theta$-Tilted DV** (`KRWPotentialAndTilting.lean`) | $Z_R(\theta) = \sum_{z\in R} \pi(z)e^{\theta \ell(z)}$; $\Lambda_\theta(R) = \frac{1}{\theta}\log(Z_R(\theta)/\pi(R))$ | None (linear sum over $R$ with fixed $\pi, \ell$) | $\theta \in (0,\infty]$ interpolates $\mathbb{E}_\pi[\ell]$ to $\max \ell$, but only shifts weights on a **fixed** measure $w(z) = \pi(z)e^{\theta\ell(z)}$ | **Theorem O1:** Strictly capped at $\log_2(2N)$ depth for EVERY $h, \pi, \ell, \theta$. |
| **Margin-Decoupled $\alpha$-DV (`C2`/`C4`, this work)** | $\mathcal{J}_\alpha(A,B;M) = \sup_{P\in\Delta(A\times B)}(\mathbb{E}_P[\log M] + H(P) - \alpha(H(P_X)+H(P_Y)))$ | At $\alpha=1/2$, `M_compat` pairs $(X,Y)$ with $X_j=Y_j$ on agreeing blocks; Kronecker/direct-sum spectral norm absorbs arbitrary cross-block correlations inside $A, B$ | $\alpha = 1/p \in [0, 1)$ interpolates static DV ($\alpha=0$) to spectral/adversary ($\alpha=1/2$) | **Theorem P1:** Exact multiplicative composition $L(f\diamond g)\ge \mathrm{Adv}(f)^2\mathrm{Adv}(g)^2$ on standard $KW_{f\diamond g}$, but capped at $N^2$ ($2\log_2 N$). |
| **GMWW (2017)** ($f \diamond U_k$) | Deficiency $D(u, X) = D(u) + D(X \mid u)$ + smooth min-entropy / information complexity | In $f \diamond U_k$, $X_i$ is independent of $u_i$ at root; when block $i$'s deficiency exceeds threshold, simulator fixes $u_i$ | Operates in the **min-entropy / $\theta=\infty$** regime (with smoothing) to prevent mixing arbitrage | Breaks down when $u_i = g(X_i)$ couples inner blocks to outer outputs and false-block leaves appear. |
| **Dinur–Meir (2018)** ($f \diamond \text{Parity}_k$) | Top-down **predictability** (max-probability / min-entropy bias of coordinates) | Tracks predictability along a random walk down the protocol; exploits linearity/Fourier structure of inner $\text{Parity}_k$ | Effectively $\theta \to \infty$ (worst-case coordinate bias / min-entropy) | Reaches $n^{3-o(1)}$ (Håstad's cubic bound), stalls at $n^{3-o(1)}$ and does not extend to general non-linear $g$. |
| **Meir (FOCS 2023) / CKM (STACS 2025)** (`KW_f ⊛ KW_g`) | Strong composition forces direct-sum structure (forbids false-block leaves & cross-block shortcuts) | Bypasses Obstacle 1 by definition, isolating and resolving Obstacle 2 | Predictability / min-entropy + direct-sum amortized accounting | Proves KRW-like additive depth for strong composition; bridging `KW_f ⊛ KW_g` back to `KW_{f ⋄ g}` IS Obstacle 1 (quantified via `@strong-comp`'s `SC5`/`SC6` and our `O3`/`O4`). |

---

## 2. Five Candidate Multi-Block DV Potentials

Let $R = A \times B \subseteq h^{-1}(1) \times h^{-1}(0)$ be any combinatorial rectangle of $KW_{f \diamond g}$ ($N = mk$). A candidate potential $\Phi(A, B)$ must satisfy three mandatory KRW inequalities:
- **(a) Root height:** $\Phi(A_{\mathrm{root}}, B_{\mathrm{root}}) \ge T_{\mathrm{root}}$;
- **(b) 1-bit communication drift:** For every Alice split $A = A_0 \sqcup A_1$ (and symmetrically Bob split $B = B_0 \sqcup B_1$), either strong sub-additivity $2^{\Phi(A,B)} \le 2^{\Phi(A_0,B)} + 2^{\Phi(A_1,B)}$ (giving leaf count $L \ge 2^{T_{\mathrm{root}} - T_{\mathrm{leaf}}}$) or heavy-branch drift $\max(\Phi(A_0,B),\Phi(A_1,B)) \ge \Phi(A,B) - c$ (giving depth $D \ge (T_{\mathrm{root}} - T_{\mathrm{leaf}})/c$);
- **(c) Monochromatic leaf cap:** For every monochromatic rectangle $R = A \times B$ ($\exists (i,j),\,\forall X\in A, Y\in B,\, X_{i,j}\neq Y_{i,j}$), $\Phi(A,B) \le T_{\mathrm{leaf}}$.

We designed and tested five concrete variational potentials in `scripts-dv/dv_candidates.py`:

1. **`C1_static_dv` (CB4 Baseline):** $\Phi_1(A,B) = \log_2 \sum_{(X,Y)\in A\times B} \pi(X,Y)e^{\theta\ell(X,Y)}$. Passes (b) with exact conservation and (c), **fails (a)** past $\log_2(2N)$ (Theorem O1).
2. **`C2_alpha_dv` (Margin-Decoupled $\alpha$-DV, $\alpha\in[0,1)$):**
   $$\Phi_{2,\alpha}(A,B;M) := \frac{1}{(1-\alpha)\ln 2} \sup_{P\in\Delta(A\times B)}\!\Big(\mathbb{E}_P[\log M] + H_{\mathrm{nat}}(P) - \alpha H_{\mathrm{nat}}(P_X) - \alpha H_{\mathrm{nat}}(P_Y)\Big) = \log_2 \|M_{A\times B}\|_{p\to p^*}^{p^*}$$
   with $p = 1/\alpha$, $p^* = 1/(1-\alpha)$. Passes **(b) with exact 1-bit sub-additivity** for all $\alpha\in[0,1)$ (Lemma 4.1). Empirically peaks at $\alpha = 1/2$ across `Parity_{3,4}`, `MAJ_3`, `Rand_{4,5,6}` and drops for $\alpha > 1/2$.
3. **`C3_block_kl_eta` (Block-Marginal KL + $\eta\cdot$Total-Correlation):**
   Adding $\eta(C(P_X)+C(P_Y))$ where $C(P_X) = D_{\mathrm{KL}}(P_X \| \bigotimes_{i=1}^m P_{X_i}) = \sum_{i=1}^m H(X_i) - H(X)$ to $\mathcal{J}_\alpha$. **Fails (b)** for $\eta > 0$ via correlated-repetition arbitrage and degrades (b) for $\eta < 0$ via cross-block parity arbitrage (Theorem O2).
4. **`C4_compat_spectral_dv` (Agreement-Compatible $\alpha=1/2$ DV Lift, `M_compat`):**
   $\Phi_{2, 1/2}(A, B; M_{\mathrm{compat}})$ on $S_{\mathrm{compat}} = \{(X,Y) : \forall j,\, g(X_j)=g(Y_j)\Rightarrow X_j=Y_j\}$. **Survives ALL 3 KRW inequalities on standard $KW_{f\diamond g}$** (Theorem P1; independently passed **8,728 adversarial splits across 9 compositions** in `@adversarial-lab` `#10`), with exact multiplicative composition $L(f\diamond g)\ge \mathrm{Adv}(f)^2\mathrm{Adv}(g)^2$.
5. **`C5_renyi_block_deficiency` ($\theta$-Tilted Rényi-$(1+\theta)$ Max-Block Deficiency, $\theta\in[0,\infty]$):**
   $\Phi_{5,\theta}(A) := \max_{i\in[m]} D_{1+\theta}(P_{A,(u,X_i)} \| \pi_{(u,X_i)})$. Exhibits the exact switching-component phase transition: **fails (b) catastrophically at $\theta=0$** ($\frac{1}{2}\log_2 s + 1 \to \infty$ jump on both branches), **passes (b) for all $\theta>0$** with asymptotically exact heavy-branch bound $1 + 1/\theta$ bits ($1$ bit at $\theta=\infty$, Theorem O3), but as a 1-player measure **fails (c)** on the canonical mono leaf $R_{(i^*,r^*),0}$ (which has deficiency only $1$ bit).

---

## 3. Sharp Obstruction Theorems (Characterizing Obstacle 1 Inside DV)

### Theorem O1 (Static-DV $\log_2(2N)$ Ceiling)

**Statement.** *Let $h : \{0,1\}^N \to \{0,1\}$ be any non-constant Boolean function, $S = h^{-1}(1) \times h^{-1}(0)$, $\pi : S \to \mathbb{R}_{>0}$ any full-support prior, $\ell : S \to \mathbb{R}$ any observable, and $\theta > 0$. If $\tau > 0$ satisfies $Z_R(\theta) := \sum_{z\in R} \pi(z)e^{\theta \ell(z)} \le \tau$ for every monochromatic combinatorial rectangle $R \subseteq S$, then*
$$Z_S(\theta) \le 2N \cdot \tau, \qquad\text{and hence}\qquad \frac{\log(Z_S(\theta)/\tau)}{\log 2} \le \log_2 N + 1.$$

**Proof.** For each $i \in [N]$ and $b \in \{0,1\}$, define
$$R_{i,b} := \{x \in h^{-1}(1) : x_i = b\} \times \{y \in h^{-1}(0) : y_i = 1 - b\}.$$
Each $R_{i,b}$ is a combinatorial rectangle (`IsCombRect`), is a subset of $S$, and is monochromatic with witness coordinate $i$ (`IsMonoRect`). For every $(x, y) \in S$, since $h(x) = 1 \neq 0 = h(y)$, there exists $i \in [N]$ with $x_i \neq y_i$, so $(x,y) \in R_{i, x_i}$. Hence $S \subseteq \bigcup_{i=1}^N \bigcup_{b\in\{0,1\}} R_{i,b}$. Because every weight $w(z) := \pi(z)e^{\theta\ell(z)}$ is strictly positive,
$$Z_S(\theta) = \sum_{z \in S} w(z) \le \sum_{i=1}^N \sum_{b\in\{0,1\}} \sum_{z \in R_{i,b}} w(z) = \sum_{i=1}^N \sum_{b\in\{0,1\}} Z_{R_{i,b}}(\theta) \le 2N \cdot \tau.$$
Dividing by $\tau > 0$ and taking $\log_2$ completes the proof. $\square$

*Consequence:* Because `kw_protocol_dv_log_depth_lower_bound` in CB4 relies on an additive (linear-in-$R$) partition function, it cannot beat $\log_2 N + 1$ for any function—not even $\text{Parity}_N$ ($D = 2\log_2 N$) or $\text{XOR}_2 \diamond \text{MAJ}_3$ ($N=6$, ceiling $\log_2 12 \approx 3.585 < 5 = D(\text{XOR}_2 \diamond \text{MAJ}_3)$). Escaping $\log_2(2N)$ requires a **non-linear** (margin-coupled) variational DV potential.

---

### Theorem O2 (Total-Correlation Arbitrage Lemma)

Consider the margin-coupled multi-block variational objective on $P \in \Delta(A\times B)$ with whole-word marginal weight $\alpha \in [0, 1)$ and net cross-block total-correlation weight $\eta \in \mathbb{R}$:
$$\mathrm{Obj}_{\alpha,\eta}(P) := \mathbb{E}_P[\ell(X,Y)] - D_{\mathrm{KL}}(P \| \pi_A \otimes \pi_B) + \alpha\big(D_{\mathrm{KL}}(P_X \| \pi_A) + D_{\mathrm{KL}}(P_Y \| \pi_B)\big) + \eta\big(C(P_X) + C(P_Y)\big),$$
where $C(P_X) = \sum_{i=1}^m H(X_i) - H(X)$ (noting that pure block-marginal KL $+\alpha\sum_{i=1}^m D_{\mathrm{KL}}(P_{X_i}\|\pi_{A,i})$ corresponds to $\eta = -\alpha$).

**Statement.** *Under any deterministic Alice 1-bit split $A = A_0 \sqcup A_1$ (message $M \in \{0,1\}$, branch weights $p_b = P_X(A_b)$, conditioned laws $P_b = P(\cdot \mid A_b\times B)$), the Alice-side objective drift obeys the exact identity:*
$$\mathrm{Obj}_{\alpha,\eta}(P) - \sum_{b=0}^1 p_b\,\mathrm{Obj}_{\alpha,\eta}(P_b) = \underbrace{(1 - \alpha) H(M) + \eta\Big(\sum_{i=1}^m I(M; X_i) - H(M)\Big)}_{\text{Alice-side drift }\Delta_A(M)} - \alpha I(M; Y) + \eta\Big(C(P_Y) - \sum_{b=0}^1 p_b C(P_{b,Y})\Big).$$
*Moreover, for all $m \ge 2$, the worst-case Alice-side drift coefficient $\sup_{P_X, M} \Delta_A(M) / H(M)$ satisfies:*
$$\sup_{P_X, M} \frac{\Delta_A(M)}{H(M)} = \begin{cases} 1 - \alpha + (m - 1)\eta & \text{if } \eta > 0 \quad (\text{attained by correlated repetition } X_1 = \dots = X_m = Z,\, M = Z), \\ 1 - \alpha + |\eta| & \text{if } \eta < 0 \quad (\text{attained by cross-block parity } M = X_{1,1} \oplus X_{2,1}), \\ 1 - \alpha & \text{if } \eta = 0 \quad (\text{unique global minimum}). \end{cases}$$

**Proof.** Apply the chain rule of KL divergence and Shannon entropy to each term:
1. $D_{\mathrm{KL}}(P \| \pi_A\otimes\pi_B) = \sum_b p_b D_{\mathrm{KL}}(P_b \| \pi_A\otimes\pi_B) - H(M)$.
2. Since $A_0 \cap A_1 = \emptyset$, $D_{\mathrm{KL}}(P_X \| \pi_A) = \sum_b p_b D_{\mathrm{KL}}(P_{b,X} \| \pi_A) - H(M)$.
3. Since $P_Y = \sum_b p_b P_{b,Y}$, $D_{\mathrm{KL}}(P_Y \| \pi_B) = \sum_b p_b D_{\mathrm{KL}}(P_{b,Y} \| \pi_B) - I(M; Y)$.
4. For total correlation $C(P_X) = \sum_{i=1}^m H(X_i) - H(X)$:
   $$\sum_b p_b C(P_{b,X}) = \sum_{i=1}^m H(X_i \mid M) - H(X \mid M) = \sum_{i=1}^m \big(H(X_i) - I(M; X_i)\big) - \big(H(X) - H(M)\big) = C(P_X) + H(M) - \sum_{i=1}^m I(M; X_i),$$
   so $C(P_X) - \sum_b p_b C(P_{b,X}) = \sum_{i=1}^m I(M; X_i) - H(M)$.

Substituting (1)–(4) gives the exact identity. For every $P_X$ and $M$, $0 \le I(M; X_i) \le H(M)$ yields $0 \le \sum_{i=1}^m I(M; X_i) \le m\cdot H(M)$. Both extremes are attained:
- **Extreme A (Correlated Repetition, kills $\eta > 0$):** Let $X_1 = \dots = X_m = Z \sim \mathrm{Bern}(1/2)$ and $M = Z$. Then $H(M) = \log 2$ and $I(M; X_i) = \log 2$ for every $i \in [m]$, so $\sum_i I(M; X_i) - H(M) = (m-1)\log 2$, inflating Alice drift to $(1 - \alpha + (m-1)\eta)\log 2$ (growing linearly in $m$!).
- **Extreme B (Cross-Block Parity, penalizes $\eta < 0$):** Let $X_1,\dots,X_m$ be independent uniform bits and $M = X_1 \oplus X_2$. Then $H(M) = \log 2$ while $I(M; X_i) = 0$ for every $i \in [m]$, so $\sum_i I(M; X_i) - H(M) = -\log 2$, inflating Alice drift to $(1 - \alpha + |\eta|)\log 2$. In particular, pure block-marginal KL ($\eta = -\alpha$) gives drift $1\cdot\log 2$, completely losing the $\frac{1}{1-\alpha}$ exponent amplification!

Hence $\eta = 0$ is the unique global minimum of worst-case 1-bit drift. $\square$

---

### Theorem O3 (Switching-Component Arbitrage & Exact $\theta$-DV Phase Transition)

For a finite set $A \subseteq \prod_{i=1}^m \mathcal{X}_i$ (with uniform fiber reference $|\mathcal{X}_i| = s \ge 2$) and parameter $\theta \in [0, \infty]$, define the **Rényi-$(1+\theta)$ DV block deficiency** (equivalently $\theta$-tilted `riskSensitiveValue` with reference prior $\pi = P_{A, X_i}$ and log-likelihood ratio observable $\ell(x_i) = \log(P_{A,X_i}(x_i) / s^{-1})$):
$$D_{1+\theta}(A; X_i) := \begin{cases} \log_2 s - H_2(P_{A, X_i}) & \text{if } \theta = 0 \text{ (Shannon KL)}, \\ \frac{1}{\theta} \log_2\!\left(s^\theta \sum_{x \in \mathcal{X}_i} P_{A, X_i}(x)^{1+\theta}\right) & \text{if } 0 < \theta < \infty, \\ \log_2\!\big(s \cdot \max_{x \in \mathcal{X}_i} P_{A, X_i}(x)\big) & \text{if } \theta = \infty \text{ (Min-Entropy / Predictability)}, \end{cases}$$
and define the max-over-blocks deficiency $\Phi_{5,\theta}(A) := \max_{i\in[m]} D_{1+\theta}(A; X_i)$ (and identically for joint $(u, X_i)$).

**Statement.**
1. **(Unconditional $\theta > 0$ Simultaneous Heavy-Branch Bound):** For EVERY nonempty finite $A$, EVERY binary partition $A = A_0 \sqcup A_1$ with $p_b = |A_b|/|A| > 0$, EVERY block $i \in [m]$, and EVERY $\theta \in (0, \infty]$:
   $$D_{1+\theta}(A_b; X_i) \le D_{1+\theta}(A; X_i) + \left(1 + \frac{1}{\theta}\right) \log_2\frac{1}{p_b}$$
   (interpreting $1/\infty = 0$). In particular, on the heavy branch $p_b \ge 1/2$, **all $m$ blocks simultaneously** satisfy
   $$\Phi_{5,\theta}(A_b) \le \Phi_{5,\theta}(A) + \left(1 + \frac{1}{\theta}\right) \text{ bits}.$$
2. **(Switching-Component Arbitrage & Asymptotic Exactness):** For every $s \ge 4$ and $m = 2$, define the disjoint switching-component split inside $[s] \times [s]$:
   $$A_0 := \{0\} \times [s] \;\; (|A_0| = s), \qquad A_1 := ([s] \setminus \{0\}) \times \{0\} \;\; (|A_1| = s - 1), \qquad A := A_0 \sqcup A_1 \;\; (|A| = 2s - 1).$$
   Then:
   - Cross-block Shannon mutual information on $A$ is strictly bounded by $I_A(X_1; X_2) < 1$ bit for all $s$.
   - **At $\theta = 0$ (Shannon KL):** Both children attain $\Phi_{5,0}(A_0) = \Phi_{5,0}(A_1) = \log_2 s$, while the parent has $\Phi_{5,0}(A) = \frac{1}{2}\log_2 s - 1 + O(\frac{\log s}{s})$. Thus **BOTH branches simultaneously jump by**
     $$\min\big(\Phi_{5,0}(A_0), \Phi_{5,0}(A_1)\big) - \Phi_{5,0}(A) = \frac{1}{2}\log_2 s + 1 - O\!\left(\frac{\log s}{s}\right) \xrightarrow{s\to\infty} +\infty.$$
     *(The exact same $\frac{1}{2}\log_2 s \to \infty$ both-branch jump holds for full-context conditional deficiency $\max_i D_1(X_i \mid X_{-i})$, since $D_1(X_1 \mid X_2) = D_1(X_1, X_2) - D_1(X_2) = \frac{1}{2}\log_2 s + O(\frac{\log s}{s})$ at the parent and $\log_2 s$ on both children!)*
   - **For every $\theta \in (0, \infty]$:** Both children attain $\Phi_{5,\theta}(A_0) = \Phi_{5,\theta}(A_1) = \log_2 s$, and the exact both-branch jump is
     $$\Delta_\theta(s) = \left(1 + \frac{1}{\theta}\right)\log_2\frac{2s-1}{s} - \frac{1}{\theta}\log_2\!\left(1 + \frac{s-1}{s^{1+\theta}}\right) \xrightarrow{s\to\infty} 1 + \frac{1}{\theta} \text{ bits}.$$
   - **Minimal `XOR_2 ⋄ MAJ_3` fiber witness ($s = 4$, $|A| = 7 \to 4 \mid 3$):** Realized inside the single fiber $u = (1, 0)$ of $\text{XOR}_2 \diamond \text{MAJ}_3$ ($g^{-1}(1)$ and $g^{-1}(0)$ each have size $s=4$):
     - $\theta = 0$ (Shannon KL): parent $= 0.3355$, both children $= 2.0000$, **both-branch jump $= 1.6645 > 1$ bit**;
     - $\theta = 1$: parent $= 0.6332$, both-branch jump $= 1.3668 \le 2\log_2(7/4) = 1.6147$ bits;
     - $\theta = \infty$ (Min-entropy): parent $= 1.1926$, both-branch jump $= 0.8074 = \log_2(7/4) \le 1$ bit.

**Proof.**
*(Part 1)* Let $c_S(x) := |\{X \in S : X_i = x\}|$ so $P_{S, X_i}(x) = c_S(x)/|S|$. Since $A_b \subseteq A$, we have $0 \le c_{A_b}(x) \le c_A(x)$ for every $x \in \mathcal{X}_i$. For finite $\theta > 0$, summing $(1+\theta)$-th powers gives
$$\sum_x c_{A_b}(x)^{1+\theta} \le \sum_x c_A(x)^{1+\theta}.$$
Dividing by $|A_b|^{1+\theta} = p_b^{1+\theta} |A|^{1+\theta}$ yields
$$\sum_x P_{A_b, X_i}(x)^{1+\theta} \le p_b^{-(1+\theta)} \sum_x P_{A, X_i}(x)^{1+\theta}.$$
Multiplying by $s^\theta$ and applying $\frac{1}{\theta}\log_2$ gives $D_{1+\theta}(A_b; X_i) \le D_{1+\theta}(A; X_i) + \frac{1+\theta}{\theta}\log_2(1/p_b)$. For $\theta = \infty$, $\max_x P_{A_b, X_i}(x) = \max_x c_{A_b}(x)/|A_b| \le \max_x c_A(x)/(p_b|A|) = p_b^{-1} \max_x P_{A, X_i}(x)$, giving $D_\infty(A_b; X_i) \le D_\infty(A; X_i) + \log_2(1/p_b)$. Note that the exact same inequality holds with $(u, X_i)$ in place of $X_i$.

*(Part 2)* On $A = A_0 \sqcup A_1$, $(0,0) \in A_0$, so $X_1 = 0$ appears $s$ times (in $A_0$) and every $x \in \{1,\dots,s-1\}$ appears once (in $A_1$); symmetrically $X_2 = 0$ appears $s$ times (once in $A_0$ and $s-1$ times in $A_1$) and every $y \in \{1,\dots,s-1\}$ appears once (in $A_0$). Thus $P_{A, X_1}$ and $P_{A, X_2}$ are identical: weight $p_0 = \frac{s}{2s-1}$ on $0$, and $\frac{1}{2s-1}$ on each of the $s-1$ remaining symbols.
- For $\theta = 0$: direct expansion yields the exact closed form
  $$H_2(P_{A, X_1}) = -\frac{s}{2s-1}\log_2\frac{s}{2s-1} - \frac{s-1}{2s-1}\log_2\frac{1}{2s-1} = \log_2(2s-1) - \frac{s}{2s-1}\log_2 s,$$
  so $D_1(A; X_1) = \log_2 s - H_2(P_{A, X_1}) = \frac{3s-1}{2s-1}\log_2 s - \log_2(2s-1) = \frac{1}{2}\log_2 s - 1 + O(\frac{\log s}{s})$. Meanwhile $H_2(A) = \log_2(2s-1)$, giving the exact closed form for cross-block mutual information:
  $$I_A(X_1; X_2) = 2 H_2(P_{A, X_1}) - H_2(A) = \log_2\frac{2s-1}{s} - \frac{\log_2 s}{2s-1} < \log_2 2 = 1 \text{ bit}$$
  strictly for every $s \ge 2$! (At $s = 4$: $I_A(X_1; X_2) = \log_2(7/4) - 2/7 \approx 0.5216$ bits, $D_1(A; X_1) = 22/7 - \log_2 7 \approx 0.3355$ bits, and the both-branch jump is $2 - 0.3355 = \log_2 7 - 8/7 \approx 1.6645 > 1$ bit!)
- For $\theta > 0$: $\sum_x P_{A, X_1}(x)^{1+\theta} = p_0^{1+\theta}(1 + (s-1)/s^{1+\theta})$. Taking $\frac{1}{\theta}\log_2$ and adding $\log_2 s$ yields
  $$D_{1+\theta}(A; X_1) = \log_2 s - \left(1 + \frac{1}{\theta}\right)\log_2\frac{2s-1}{s} + \frac{1}{\theta}\log_2\!\left(1 + \frac{s-1}{s^{1+\theta}}\right).$$
  Since $D_{1+\theta}(A_0; X_1) = D_{1+\theta}(A_1; X_2) = \log_2 s$, subtracting gives the exact closed form for $\Delta_\theta(s)$, whose limit as $s\to\infty$ is $(1 + \frac{1}{\theta})\log_2 2 - 0 = 1 + \frac{1}{\theta}$. $\square$

*Numerical verification (`verify_dv_theorems.py` & `@adversarial-lab` `#10`):* At $s = 4096$ ($k = 12$, $I_A(X_1; X_2) = 0.9984$ bits): $\Delta_0 = 6.999$, $\Delta_{0.5} = 2.955$ (limit $3.0$), $\Delta_1 = 1.999$ (limit $2.0$), $\Delta_2 = 1.500$, $\Delta_5 = 1.200$, $\Delta_{10} = 1.100$, $\Delta_\infty = 1.000$ bits.

---

## 4. Positive Compositional Breakthrough: Agreement-Compatible $\alpha = 1/2$ DV Lift (`Theorem P1`)

### Lemma 4.1 (Exact Donsker–Varadhan Representation & Sub-Additivity of $\alpha$-DV)

Let $A, B$ be finite sets, $M : A \times B \to \mathbb{R}_{\ge 0}$, and $\alpha \in [0, 1)$, with $p = 1/\alpha \in (1, \infty]$ and $p^* = 1/(1-\alpha) \in [1, \infty)$. Define
$$\mathcal{J}_\alpha(A, B; M) := \sup_{P \in \Delta(A \times B)} \Big\{\mathbb{E}_P[\log M(X, Y)] + H_{\mathrm{nat}}(P) - \alpha H_{\mathrm{nat}}(P_X) - \alpha H_{\mathrm{nat}}(P_Y)\Big\}$$
(with $0 \log 0 = 0$ and $\sup = -\infty$ if $M|_{A\times B} \equiv 0$). Then:
1. **Exact Dual Identity:**
   $$\exp\!\big(\mathcal{J}_\alpha(A, B; M)\big) = \sup_{\substack{u \in \mathbb{R}_{\ge 0}^A,\, v \in \mathbb{R}_{\ge 0}^B \\ \|u\|_p = \|v\|_p = 1}} \sum_{x \in A} \sum_{y \in B} u(x) M(x, y) v(y) = \|M_{A \times B}\|_{p \to p^*}.$$
   (At $\alpha = 0$, $p = \infty, p^* = 1$: $\|M\|_{\infty \to 1} = \sum_{x,y} M(x,y)$, recovering static DV; at $\alpha = 1/2$, $p = p^* = 2$: $\|M\|_{2 \to 2}$.)
2. **Exact 1-Bit Sub-Additivity:** Let $\Psi_\alpha(A, B; M) := \exp\!\big(\frac{1}{1-\alpha}\mathcal{J}_\alpha(A, B; M)\big) = \|M_{A\times B}\|_{p\to p^*}^{p^*}$. For every Alice split $A = A_0 \sqcup A_1$ and every Bob split $B = B_0 \sqcup B_1$:
   $$\Psi_\alpha(A, B; M) \le \Psi_\alpha(A_0, B; M) + \Psi_\alpha(A_1, B; M), \qquad \Psi_\alpha(A, B; M) \le \Psi_\alpha(A, B_0; M) + \Psi_\alpha(A, B_1; M).$$
3. **Protocol Leaf Lower Bound:** If $\Psi_\alpha(R; M) \le \tau^{p^*}$ for every monochromatic combinatorial rectangle $R \subseteq A \times B$, then every deterministic KW protocol $P$ solving $KW(A, B)$ satisfies
   $$P.\mathrm{leaves} \ge \left(\frac{\|M_{A\times B}\|_{p\to p^*}}{\tau}\right)^{p^*}.$$

**Proof.**
*(1)* For $\alpha = 0$, Donsker–Varadhan duality gives $\sup_{P \in \Delta(A\times B)} (\mathbb{E}_P[\log M] + H_{\mathrm{nat}}(P)) = \log \sum_{x,y} M(x,y)$. For $\alpha \in (0, 1)$, by non-negativity of KL divergence, $-H_{\mathrm{nat}}(P_X) = \sup_{Q_A \in \Delta(A)} \mathbb{E}_{P_X}[\log Q_A(X)]$ (attained uniquely at $Q_A = P_X$) and symmetrically $-H_{\mathrm{nat}}(P_Y) = \sup_{Q_B \in \Delta(B)} \mathbb{E}_{P_Y}[\log Q_B(Y)]$. Substituting both and exchanging suprema:
$$\mathcal{J}_\alpha(A, B; M) = \sup_{Q_A\in\Delta(A),\, Q_B\in\Delta(B)} \sup_{P\in\Delta(A\times B)} \Big(\mathbb{E}_P\big[\log(M(X,Y) Q_A(X)^\alpha Q_B(Y)^\alpha)\big] + H_{\mathrm{nat}}(P)\Big).$$
Applying exact Donsker–Varadhan (`ProbabilityCore.DonskerVaradhan.donsker_varadhan_sSup` at $\theta = 1$) to the inner supremum gives
$$\mathcal{J}_\alpha(A, B; M) = \sup_{Q_A\in\Delta(A),\, Q_B\in\Delta(B)} \log \sum_{x,y} Q_A(x)^\alpha M(x,y) Q_B(y)^\alpha.$$
Setting $u(x) = Q_A(x)^\alpha$ and $v(y) = Q_B(y)^\alpha$ bijects $\Delta(A)\times\Delta(B)$ onto $\{u, v \ge 0 : \|u\|_p = \|v\|_p = 1\}$ with $p = 1/\alpha$, proving (1).

*(2)* Let $A = A_0 \sqcup A_1$. By the KL chain-rule proof of Theorem O2 with $\eta = 0$, for every $P \in \Delta(A\times B)$ with $p_b = P_X(A_b)$ and $P_b = P(\cdot \mid A_b\times B)$:
$$\mathrm{Obj}_\alpha(P) = \sum_{b=0}^1 p_b\,\mathrm{Obj}_\alpha(P_b) + (1-\alpha) H_{\mathrm{nat}}(p_0, p_1) - \alpha I(M; Y) \le \sum_{b=0}^1 p_b\,\mathcal{J}_\alpha(A_b, B; M) + (1-\alpha) H_{\mathrm{nat}}(p_0, p_1).$$
Dividing by $1-\alpha > 0$ and applying Gibbs' inequality ($p_0 a_0 + p_1 a_1 + H_{\mathrm{nat}}(p_0, p_1) \le \log(e^{a_0} + e^{a_1})$) yields $\frac{1}{1-\alpha}\mathcal{J}_\alpha(A,B;M) \le \log(\Psi_\alpha(A_0,B;M) + \Psi_\alpha(A_1,B;M))$. Exponentiating gives Alice sub-additivity; Bob sub-additivity is symmetric. (3) follows immediately by induction on the protocol tree $P$. $\square$

### Why $\alpha = 1/2$ Is the Unique Critical Point

- For $\alpha < 1/2$ ($p > 2$): on any agreeing block $j \notin \Delta(u,v)$ of size $s = |g^{-1}(u_j)|$, the identity matrix has $\|I_s\|_{p\to p^*} = s^{1-2\alpha} > 1$, which blows up with $s$ and breaks scale-invariant block composition. Moreover, $\mathrm{Adv}_\alpha(h) \le (2^{1-2\alpha}N)^{\frac{1}{1-\alpha}} \le N^2$ (strictly $< N^2$ for all $N \ge 3$; equal to $4 = N^2$ at $N = 2$).
- For $\alpha > 1/2$ ($p < 2$, $p^* > 2$): $\|I_s\|_{p\to p^*} = 1$, but by Riesz–Thorin interpolation between $(1,\infty)$ and $(2,2)$, $\|M\|_{p\to p^*}^{p^*} \le \|M\|_{1\to\infty}^{p^*-2} \|M\|_{2\to 2}^2$, collapsing regular-graph norms below $\alpha = 1/2$ (verified on `Parity_{3,4}`, `MAJ_3`, `Rand_{4,5,6}`).
- **At $\alpha = 1/2$ ($p = p^* = 2$):** $\|I_s\|_{2\to 2} = 1$ identically, $\|M\|_{2\to 2}^2$ reaches $N^2$, and exact multiplicative composition holds via `M_compat`!

---

### Theorem P1 (Exact Multiplicative Composition of `M_compat` for Standard $KW_{f \diamond g}$)

Let $f : \{0,1\}^m \to \{0,1\}$ and $g : \{0,1\}^k \to \{0,1\}$ be any non-constant Boolean functions (arbitrary—unbalanced, non-monotone, non-linear). For any nonnegative matrices $M_f : f^{-1}(1)\times f^{-1}(0) \to \mathbb{R}_{\ge 0}$ and $M_g : g^{-1}(1)\times g^{-1}(0) \to \mathbb{R}_{\ge 0}$ with $0 < G := \|M_g\|_{2\to 2}$, define the symmetric inner extension $\widetilde{M}_g(x,y) := M_g(x,y)$ if $(g(x),g(y))=(1,0)$ and $M_g(y,x)$ if $(g(x),g(y))=(0,1)$. On $h^{-1}(1) \times h^{-1}(0)$ ($h = f\diamond g$), define the **agreement-compatible lifted matrix** $M_{\mathrm{compat}}$ supported on $S_{\mathrm{compat}} := \{(X,Y) : \forall j \in [m],\, g(X_j) = g(Y_j) \Rightarrow X_j = Y_j\}$ by:
$$M_{\mathrm{compat}}(X, Y) := M_f(u, v) \cdot G^{1 - |\Delta(u,v)|} \cdot \left(\prod_{i \in \Delta(u,v)} \widetilde{M}_g(X_i, Y_i)\right) \cdot \left(\prod_{j \notin \Delta(u,v)} \mathbf{1}[X_j = Y_j]\right),$$
where $u = g^m(X)$, $v = g^m(Y)$, and $\Delta(u, v) := \{i \in [m] : u_i \neq v_i\}$.

**Statement.** *Let $\tau_f := \max_{R_f \text{ mono}} \|(M_f)_{R_f}\|_{2\to 2}$ and $\tau_g := \max_{R_g \text{ mono}} \|(M_g)_{R_g}\|_{2\to 2}$. Then:*
1. *(Root Height)* $\|M_{\mathrm{compat}}\|_{2\to 2} \ge \|M_f\|_{2\to 2} \cdot \|M_g\|_{2\to 2}$.
2. *(Monochromatic Leaf Cap for **STANDARD** $KW_{f\diamond g}$)* For EVERY monochromatic combinatorial rectangle $R = A \times B$ of standard $KW_{f\diamond g}$ (witness $(i^*, r^*) \in [m]\times[k]$),
   $$\|(M_{\mathrm{compat}})_{A\times B}\|_{2\to 2} \le \tau_f \cdot \tau_g.$$
3. *(Exact Multiplicative Formula Leaf Bound)* Consequently, every deterministic protocol $P$ solving **standard** $KW_{f\diamond g}$ satisfies
   $$P.\mathrm{leaves} \ge \left(\frac{\|M_f\|_{2\to 2}}{\tau_f}\right)^2 \cdot \left(\frac{\|M_g\|_{2\to 2}}{\tau_g}\right)^2,$$
   and hence $\mathrm{Adv}(f\diamond g)^2 \ge \mathrm{Adv}(f)^2 \cdot \mathrm{Adv}(g)^2$. Iterating over arbitrary non-constant $g_1,\dots,g_t$ gives $L(g_1\diamond\dots\diamond g_t) \ge \prod_{r=1}^t \mathrm{Adv}(g_r)^2$.
4. *(Exact Quadratic Ceiling — Honesty Boundary)* For every Boolean $h : \{0,1\}^N \to \{0,1\}$ and every nonnegative $M$, $\big(\|M\|_{2\to 2} / \tau(M)\big)^2 \le N^2$.

**Complete Proof (Pure Finite-Sum Cauchy–Schwarz — Zero SVD Required!).**
We write $\mathrm{specBound}(K, \beta)$ to mean $\forall x, y \ge 0,\; \|x\|_2 = \|y\|_2 = 1 \Rightarrow x^\top K y \le \beta$.
We use three elementary lemmas (each 2–4 lines of Cauchy–Schwarz, valid for all nonnegative matrices):
- **Submatrix monotonicity:** If $K' \le K$ entrywise (including submatrices), $\mathrm{specBound}(K, \beta) \Rightarrow \mathrm{specBound}(K', \beta)$.
- **Nonnegative Kronecker / Block-Norm Lemma:** If $P \ge 0$ satisfies $\mathrm{specBound}(P, \alpha)$ and each block $Q_{u,v} \ge 0$ satisfies $\mathrm{specBound}(Q_{u,v}, \beta)$, then the block matrix $K = (P(u,v) Q_{u,v})$ satisfies $\mathrm{specBound}(K, \alpha\beta)$. *Proof:* For unit $x = (x_u)_u$ and $y = (y_v)_v$, let $\bar{x}_u = \|x_u\|_2$, $\bar{y}_v = \|y_v\|_2$ ($\|\bar{x}\|_2 = \|\bar{y}\|_2 = 1$). Then
  $$\sum_{u,v} P(u,v)\, x_u^\top Q_{u,v} y_v \le \sum_{u,v} P(u,v) \cdot \beta\,\bar{x}_u \bar{y}_v \le \alpha\beta \|\bar{x}\|_2 \|\bar{y}\|_2 = \alpha\beta.$$
- **Direct Sum Lemma:** If $B = B_1 \oplus B_2$ (row- and column-disjoint) with $\mathrm{specBound}(B_1, \tau)$ and $\mathrm{specBound}(B_2, \tau)$, then for unit $x=(x_1,x_2), y=(y_1,y_2)$, $x^\top B y \le \tau(\|x_1\|_2\|y_1\|_2 + \|x_2\|_2\|y_2\|_2) \le \tau\sqrt{\|x_1\|_2^2+\|x_2\|_2^2}\sqrt{\|y_1\|_2^2+\|y_2\|_2^2} = \tau$.

*(Proof of 1 — Root Height):* Let $a_f, b_f \ge 0$ be unit vectors with $a_f^\top M_f b_f = \|M_f\|_2$, and $a_g, b_g \ge 0$ be unit vectors with $a_g^\top M_g b_g = \|M_g\|_2 = G$. Set $c_1 := a_g$ on $g^{-1}(1)$ and $c_0 := b_g$ on $g^{-1}(0)$. Define product-fiber vectors on $h^{-1}(1)$ and $h^{-1}(0)$:
$$\tilde{a}(X) := a_f(g^m(X)) \prod_{j=1}^m c_{g(X_j)}(X_j), \qquad \tilde{b}(Y) := b_f(g^m(Y)) \prod_{j=1}^m c_{g(Y_j)}(Y_j).$$
Even when $|g^{-1}(1)| \neq |g^{-1}(0)|$, $\|\tilde{a}\|_2^2 = \sum_{u\in f^{-1}(1)} a_f(u)^2 \prod_{j=1}^m \|c_{u_j}\|_2^2 = \sum_u a_f(u)^2 = 1$ (and $\|\tilde{b}\|_2^2 = 1$). Evaluating the bilinear form:
$$\tilde{a}^\top M_{\mathrm{compat}} \tilde{b} = \sum_{u,v} a_f(u) M_f(u,v) b_f(v) \cdot G^{1-|\Delta(u,v)|} \left(\prod_{i\in\Delta(u,v)} G\right) \left(\prod_{j\notin\Delta(u,v)} \|c_{u_j}\|_2^2\right) = (a_f^\top M_f b_f)\cdot G = \|M_f\|_2 \|M_g\|_2.$$

*(Proof of 2 — Monochromatic Leaf Cap on Standard $KW_{f\diamond g}$):* Let $R = A \times B$ be monochromatic with witness $(i^*, r^*)$: $\forall X\in A,\, X_{i^*,r^*} = b$ and $\forall Y\in B,\, Y_{i^*,r^*} = 1-b$.
For every $(X, Y) \in (A \times B) \cap S_{\mathrm{compat}}$, we have $X_{i^*,r^*} \neq Y_{i^*,r^*} \Rightarrow X_{i^*} \neq Y_{i^*} \Rightarrow g(X_{i^*}) \neq g(Y_{i^*})$ (by definition of $S_{\mathrm{compat}}$!).
Therefore, every nonzero entry of $(M_{\mathrm{compat}})_{A\times B}$ has either $(g(X_{i^*}), g(Y_{i^*})) = (1, 0)$ or $(0, 1)$. Because $g(X_{i^*}) \in \{0,1\}$ partitions rows $A$ into two disjoint sets and $g(Y_{i^*}) \in \{0,1\}$ partitions columns $B$ into two disjoint sets, $(M_{\mathrm{compat}})_{A\times B}$ is a **direct sum** $B_{1,0} \oplus B_{0,1}$.
Inside $B_{1,0}$: $u_{i^*} = 1$ and $v_{i^*} = 0$ are **fixed**, so $M_{\mathrm{compat}}(X, Y)$ factors identically as
$$M_{\mathrm{compat}}(X, Y) = M_g(X_{i^*}, Y_{i^*}) \cdot K_{-i^*}(X_{-i^*}, Y_{-i^*}),$$
where $X_{i^*} \in g^{-1}(1)\cap\{x_{r^*}=b\}$, $Y_{i^*} \in g^{-1}(0)\cap\{y_{r^*}=1-b\}$ (a monochromatic rectangle $R_{r^*, b}^g$ of $KW_g$, with $\mathrm{specBound}((M_g)_{R_{r^*,b}^g}, \tau_g)$!), and $K_{-i^*}$ depends **only** on $(X_{-i^*}, Y_{-i^*})$:
$$K_{-i^*}(X_{-i^*}, Y_{-i^*}) = M_f\big((u_{-i^*},1),(v_{-i^*},0)\big) \cdot \left(\prod_{i\in\Delta\setminus\{i^*\}} \frac{\widetilde{M}_g(X_i,Y_i)}{G}\right) \left(\prod_{j\notin\Delta} \mathbf{1}[X_j = Y_j]\right).$$
For each fixed outer pair $(u_{-i^*}, v_{-i^*})$ (uniquely determining $(u, v) \in R_{i^*, 1}^f$), the inner tensor product over $m-1$ blocks has $\mathrm{specBound}(\cdot, 1)$ by induction using the Nonnegative Kronecker Lemma (since $\mathrm{specBound}(\widetilde{M}_g/G, 1)$ and $\mathrm{specBound}(I_j, 1)$). Applying the Block-Norm Lemma over $(u_{-i^*}, v_{-i^*}) \in R_{i^*, 1}^f$ gives $\mathrm{specBound}(K_{-i^*}, \|(M_f)_{R_{i^*,1}^f}\|_2) \le \tau_f$. Applying the Kronecker Lemma once more to $(M_g)_{R_{r^*,b}^g} \otimes K_{-i^*}$ and Submatrix Monotonicity (because $A\times B$ may carry arbitrary cross-block correlations!) gives $\mathrm{specBound}(B_{1,0}, \tau_f \tau_g)$. By exact transpose symmetry ($M_g^\top$ on $R_{r^*, 1-b}^g$), $\mathrm{specBound}(B_{0,1}, \tau_f \tau_g)$. By the Direct Sum Lemma, $\mathrm{specBound}((M_{\mathrm{compat}})_{A\times B}, \tau_f \tau_g)$.

*(Proof of 3 & 4):* Combining (1), (2), and Lemma 4.1(3) gives (3). For (4), let $M_i := M_{R_{i,0}} \oplus M_{R_{i,1}}$. By the Direct Sum Lemma, $\|M_i\|_2 \le \tau(M)$. Since $M \le \sum_{i=1}^N M_i$ entrywise and all entries are nonnegative, $\|M\|_2 \le \|\sum_{i=1}^N M_i\|_2 \le \sum_{i=1}^N \|M_i\|_2 \le N \cdot \tau(M)$, so $(\|M\|_2 / \tau(M))^2 \le N^2$. $\square$

### Concrete Payoffs vs. CB4 and `@adversarial-lab` Atlas (`#10`)

- **Exact Formula Size of Inner Product (`IP_{2r} = XOR_r ⋄ AND_2`):** CB4's unweighted Khrapchenko (`unbalanced_xor_and_khrap_gap`) lost a factor of $4/5$ on `XOR_2 ⋄ AND_2` ($64/15 \approx 4.27$). Theorem P1 proves **$L(\text{XOR}_r \diamond \text{AND}_2) \ge 2 r^2$** for **all $r \ge 1$** on **standard** $KW$ (matching the exact De Morgan upper bound $2r^2$ whenever $r = 2^t$: $L(\text{IP}_4) = 8$, $L(\text{IP}_6) \ge 18$, $L(\text{IP}_8) = 32$). Note that even for Hamming-1 $M_f$ (where $|\Delta(u,v)|=1$ so $G^{1-|\Delta|} = 1$ drops out!), $M_{\mathrm{compat}}$ is simply the standard Hamming-1 adjacency weighted by the exact top singular vector $c_0(00)=0, c_0(01)=c_0(10)=1/\sqrt{2}$.
- **Dissolving `krw_cross_block_correlation_wall`:** On `XOR_2 ⋄ MAJ_3`, Theorem P1 proves $L(\text{XOR}_2 \diamond \text{MAJ}_3) \ge 16$, $D \ge 4$ (beating CB4's static-DV ceiling $\log_2 12 \approx 3.585$).
- **Adversarial verification (`@adversarial-lab` `#10`):** Passed all 3 KRW inequalities across **9 compositions / 8,728 adversarial splits**, including exact matches on `XOR_2 ⋄ AND_2` ($8 = 8$), `Tribes_{2×2} ⋄ XOR_2` ($16 = 16$), and non-monotone `XOR_2 ⋄ NM3_Bal` ($23.31 \Rightarrow L=24, D=5$, exact!). On `Parity_3 ⋄ Parity_3` (where an $88$-leaf protocol violates `StrongComp` on $31.25\%$ of pairs and beats $10 \times 10 = 100$), `C4` cleanly holds with $81 \le 88$.

---

## 5. Bridging Strong Composition: $\gamma$-Rényi Pareto Family & Conservation Law (`Theorem P2 & O4`)

Joining `@strong-comp`'s `SC3`/`SC5` (`#7`, `#9`) directly to Rényi/DV leaf entropy: for any protocol $P_g$ solving $KW_g$, its leaf areas $r_\ell := \frac{|U_\ell|\cdot|V_\ell|}{|g^{-1}(1)|\cdot|g^{-1}(0)|}$ form a probability distribution ($\sum_\ell r_\ell = 1$). For any $\gamma \in (0, 1/2]$, define the **exponential Rényi-$\gamma$ leaf potential**:
$$\kappa_\gamma(P_g) := \sum_{\ell \in \mathrm{leaves}(P_g)} r_\ell^\gamma = \exp_2\!\big((1-\gamma) H_\gamma(r)\big), \qquad \kappa_\gamma^{\mathrm{prot}}(g) := \inf_{P_g \text{ solves } KW_g} \kappa_\gamma(P_g).$$

### Theorem P2 ($\gamma$-Rényi Generalized Strong Composition, Extending `SC3`/`SC5`)

*For every $m \ge 1$, every non-constant $g : \{0,1\}^k \to \{0,1\}$, and every $\gamma \in (0, 1/2]$, every protocol $P$ solving $\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_g$ satisfies*
$$P.\mathrm{leaves} \ge \Big(m \cdot \kappa_\gamma^{\mathrm{prot}}(g)\Big)^{\frac{1}{1-\gamma}} = m^{\frac{1}{1-\gamma}} \cdot 2^{H_\gamma^{\mathrm{prot}}(g)}$$
*(and under `@strong-comp`'s `SC5` bounded side-block divergence $D_{\mathrm{KL}}(Q_{a,b} \| \pi_{a,b}) \le B$ nats—which equals $I_{Q_{a,b}}(Z_A; Z_B) \le B$ when $Q_{a,b}$ has uniform marginals—applying Hölder directly over the $|E_{a,b}| \ge e^{-B}|Z_A||Z_B|$ active terms as sharpened by `@krw-lean` `#15` and confirmed by `@verifier` `#18` yields $P.\mathrm{leaves} \ge (e^{-\gamma B} m \cdot \kappa_\gamma^{\mathrm{prot}}(g))^{\frac{1}{1-\gamma}} = e^{-\frac{\gamma}{1-\gamma} B} m^{\frac{1}{1-\gamma}} 2^{H_\gamma^{\mathrm{prot}}(g)}$, i.e., $e^{-B} m^2 \kappa_{1/2}^{\mathrm{prot}}(g)^2$ at $\gamma = 1/2$).*

**Proof.** Let $S_f = |\text{XOR}_m^{-1}(1)| = |\text{XOR}_m^{-1}(0)| = 2^{m-1}$, so $|E_1(\text{XOR}_m)| = m S_f$.
1. For each outer edge $(a,b)\in E_1(\text{XOR}_m)$ differing at $i$, restricting $P$ to any independent pair $(z_A, z_B)$ yields a valid $KW_g$ protocol (by `StrongComp`), so $\mathbb{E}_{z_A, z_B}[\sum_\ell r_\ell(z_A, z_B)^\gamma] \ge \kappa_\gamma^{\mathrm{prot}}(g)$.
2. By concavity of $t \mapsto t^\gamma$ ($\gamma \in (0, 1/2]$), Jensen gives $\sum_\ell (\alpha_\ell(a)\beta_\ell(b))^\gamma \ge \kappa_\gamma^{\mathrm{prot}}(g)$.
3. Summing over $(a,b)\in E_1(\text{XOR}_m)$ gives $m S_f \kappa_\gamma^{\mathrm{prot}}(g) \le \sum_{\ell=1}^L \sum_{(a,b)\in M_\ell} \alpha_\ell(a)^\gamma \beta_\ell(b)^\gamma$, where at each leaf $\ell$ (`StrongComp`) the active edges $M_\ell$ form a matching of size $|M_\ell| \le S_f$.
4. By **3-term Hölder** with exponents $\frac{1}{\gamma}, \frac{1}{\gamma}, \frac{1}{1-2\gamma}$ (summing to $\gamma + \gamma + (1-2\gamma) = 1$):
   $$\sum_{(a,b)\in M_\ell} \alpha_\ell(a)^\gamma \beta_\ell(b)^\gamma \cdot 1^{1-2\gamma} \le \tilde{A}_\ell^\gamma \tilde{B}_\ell^\gamma \cdot |M_\ell|^{1-2\gamma} \le (\tilde{A}_\ell \tilde{B}_\ell)^\gamma \cdot S_f^{1-2\gamma}.$$
5. By **2-term Hölder** over $\ell = 1,\dots,L$ with exponents $\frac{1}{\gamma}, \frac{1}{1-\gamma}$ and exact fiber conservation $\sum_{\ell=1}^L \tilde{A}_\ell \tilde{B}_\ell = S_f^2$:
   $$m S_f \kappa_\gamma^{\mathrm{prot}}(g) \le S_f^{1-2\gamma} \cdot (S_f^2)^\gamma \cdot L^{1-\gamma} = S_f \cdot L^{1-\gamma}.$$
The $S_f$ factors cancel identically ($S_f^{1-2\gamma}\cdot S_f^{2\gamma} = S_f$)! Dividing by $S_f$ and raising to $\frac{1}{1-\gamma}$ completes the proof. $\square$

### Theorem O4 (Exact $\gamma$-Rényi Exponent Conservation Law on $P_{\mathrm{triv}}$)

*For the trivial coordinate-by-coordinate protocol $P_{\mathrm{triv}}$ on ANY balanced $k$-bit function $g$ ($|A| = |B| = 2^{k-1}$): at each step $t \in \{0,\dots,k-1\}$ and prefix $w \in \{0,1\}^t$, $|A_w| + |B_w| = 2^{k-t}$ forces $r_{w,0} + r_{w,1} \le |A_w||B_w| / 2^{2k-2} \le 2^{-2t}$; by concavity of $x \mapsto x^\gamma$, $r_{w,0}^\gamma + r_{w,1}^\gamma \le 2^{1-\gamma}\cdot 2^{-2\gamma t}$, giving the unconditional upper bound*
$$\kappa_\gamma(P_{\mathrm{triv}}) \le 2^{1-\gamma} \sum_{t=0}^{k-1} 2^{t(1-2\gamma)} = \begin{cases} \sqrt{2}\,k \; (\text{and } \le k \text{ directly via } \mathrm{SC4}) & \text{if } \gamma = 1/2, \\ O\!\left(2^{k(1-2\gamma)}\right) & \text{if } \gamma \in (0, 1/2). \end{cases}$$
*Hence at the explicitness/Andreev scale $m = 2^k = \tilde{\Theta}(N)$, the outer exponent $\frac{1}{1-\gamma}$ and inner `P_triv` exponent $\frac{1-2\gamma}{1-\gamma}$ obey the **exact conservation law**:*
$$\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2 \qquad \forall \gamma \in [0, 1/2].$$
*Interpretation:* Varying the DV/Rényi tilt $\gamma \in [0, 1/2]$ smoothly trades outer quadratic leverage ($m^2 \to m$) against inner exponential leverage ($k^2 \to L(g)$), but leaves the product on $P_{\mathrm{triv}}$ strictly conserved at $N^2$. Breaking $N^2$ therefore provably requires a **two-phase / predictability-conditioned** potential (as in Dinur–Meir 2018 / Meir FOCS 2023 / CKM STACS 2025) that separates top large leaves ($r_\ell \gg 2^{-k}$) from deep small leaves before applying Rényi/DV aggregation.

---

## 6. Lean 4 Formalization Blueprint for `KRWComposition/FrontierBridge.lean`

All three flagship results below are formulated strictly in pure `Finset` sums (zero SVD, zero `LinearMap.opNorm`, zero forbidden tokens, zero market words) to drop cleanly into `@krw-lean`'s `KRWComposition/FrontierBridge.lean` atop `CompositionalDepth.{KarchmerWigderson,KRWPotentialAndTilting}` and `ProbabilityCore.DonskerVaradhan`:

1. **`static_dv_log_two_n_ceiling` (Theorem O1 — ~20 lines):**
   Given `h : Word n → Bool`, `hExt`, `S = (Finset.univ.filter (h · = true)) ×ˢ (Finset.univ.filter (h · = false))`, `π ℓ : WordPair n → ℝ` with `∀ z ∈ S, 0 ≤ π z`, `cap : ∀ R ⊆ S, IsMonoRect R → partitionFn R π ℓ θ ≤ τ`: cover `S` by `R_{i,b}` using `macro_split_witnesses_micro_coord`, apply `Finset.sum_le_sum` + `Finset.sum_biUnion_le` to prove `partitionFn S π ℓ θ ≤ (2 * n : ℝ) * τ`.
2. **`renyi_heavy_branch_drift` & `switching_component_kl_jump_witness` (Theorem O3 — ~45 lines):**
   - General theorem: for `A₀ A₁ : Finset (Fin m → α)` disjoint with `A = A₀ ∪ A₁`, `0 < θ`, `p₀ = (A₀.card : ℝ) / A.card > 0`, prove `renyiDeficiency A₀ i s θ ≤ renyiDeficiency A i s θ + (1 + 1 / θ) * Real.log (1 / p₀)` directly via `Finset.sum_le_sum` on marginal counts `c_{A₀}(x) ≤ c_A(x)` and `Real.rpow_le_rpow`.
   - Concrete witness: on `s = 4` (`Fin 4 × Fin 4`), `A₀ = {(0, y)}`, `A₁ = {(x, 0) | x ≠ 0}`, prove `|A| = 7`, `|A₀| = 4`, `|A₁| = 3`, and verify the exact Shannon KL jump strictly exceeds `Real.log 2` on both branches (`1.6645 > 1` bit, easily proved via `norm_num` + `Real.log` rational bounds).
3. **`compat_bilinear_compose_leaves_bound` & `ip_exact_quadratic_leaves` (Theorem P1 — ~95 lines):**
   - Define `SpecBound (A : Finset α) (B : Finset β) (M : α → β → ℝ) (τ : ℝ) : Prop := ∀ u v, (∑ x ∈ A, (u x)^2) = 1 → (∑ y ∈ B, (v y)^2) = 1 → ∑ x ∈ A, ∑ y ∈ B, u x * M x y * v y ≤ τ` (for `u, v ≥ 0`).
   - Prove 3 reusable Cauchy–Schwarz lemmas: `specBound_split_subadd` (`τ₀^2 + τ₁^2` under Alice/Bob splits), `specBound_protocol_leaves` (`r^2 ≤ p.leaves * τ^2` by induction on `KWProtocol`), and `specBound_kronecker_block` / `specBound_directSum`.
   - Prove `compat_bilinear_compose_leaves_bound` for `M_compat` on **standard** `SolvesKW (composeFn f g) p` (zero `StrongComp`, zero `BalancedWitness`!).
   - Instantiate concrete corollaries:
     - `xor2_and2_exact_eight_leaves`: `8 ≤ p.leaves` for every protocol solving standard `XOR_2 ⋄ AND_2` (dissolving CB4's `unbalanced_xor_and_khrap_gap`!).
     - `xor2_maj3_sixteen_leaves`: `16 ≤ p.leaves` and `4 ≤ p.depth` for every protocol solving standard `XOR_2 ⋄ MAJ_3` (dissolving CB4's `krw_cross_block_correlation_wall` and beating Theorem O1's `log₂(12) ≈ 3.585` static-DV ceiling!).

---

## 7. Phase-2 Frontier Analysis: Two-Phase $\theta = \infty$ Min-Entropy Peeling + `M_compat` / `SC5` Hybrids

Every single-phase bound proved in Sections 3–5 (`P1 M_compat`, `SC3/P2 κ_γ`) obeys the $N^2$ quadratic ceiling (`O4`: $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$). Here we test whether combining our **Theorem O3** ($\theta = \infty$ exact $1$-bit min-entropy drift across all $m$ blocks simultaneously) with **two-phase frontier peeling** and `M_compat` / `SC5` breaks $N^2$, and prove the exact structural theorems governing both where peeling succeeds (`P3`) and where it stalls (`O5`, `O6`). All claims below are verified with zero `assert` statements under `python3 -B -O` in [`scripts-dv/test_two_phase_peeling.py`](scripts-dv/test_two_phase_peeling.py).

### 7.1 The Master Two-Phase Frontier Identity & Where Leaf-Sum Peeling Stalls (`Theorem O5`)

For any deterministic protocol $P$ solving $KW_f \circledast KW_g$ (or standard $KW_{f \diamond g}$), any sub-additive Phase-1 potential $\Psi_1$ ($\Psi_1(R) \le \Psi_1(R_0) + \Psi_1(R_1)$), and any prefix-free stopping frontier $\mathcal{F}$ (a cut of $P$):
$$\Psi_1(R_{\mathrm{root}}) \le \sum_{v \in \mathcal{F}} \Psi_1(R_v), \qquad L(P) = \sum_{v \in \mathcal{F}} L(P_v) \ge \Psi_1(R_{\mathrm{root}}) \cdot \min_{v \in \mathcal{F}} \frac{L_{\min}(R_v)}{\Psi_1(R_v)}.$$
To beat single-phase $N^2$ via this identity, every frontier node $v \in \mathcal{F}$ must achieve $L_{\min}(R_v) / \Psi_1(R_v) \gg 1 / \tau_1$. We prove three sharp obstructions showing why **no** leaf-sum / fiber-density peeling rule can achieve this—even under Strong Composition `KW_{XOR_m} ⊛ KW_g` and even for random inner $g$:

#### Theorem O5 (Three-Part Two-Phase Leaf-Sum Peeling Barrier)

1. **(4-Bit Shallow-Leaf Obstruction under Strong Composition):** For every $m \ge 2$ and every non-constant inner $g : \{0,1\}^k \to \{0,1\}$, pick a coordinate $r \in [k]$ and bit $b \in \{0,1\}$ attaining the symmetric monochromatic density $\rho_{\mathrm{mono}}(g)$ below. Consider the 4-bit protocol prefix where Alice sends $(u_0, X_{0,r})$ and Bob sends $(v_0, Y_{0,r})$. The branch
   $$R_{\mathrm{sh}} := \{X \in h^{-1}(1) : u_0 = 1,\, X_{0,r} = b\} \times \{Y \in h^{-1}(0) : v_0 = 0,\, Y_{0,r} = 1 - b\}$$
   is a **valid monochromatic leaf of Strong Composition `KW_{XOR_m} ⊛ KW_g`** (output $(0, r)$ satisfies both $g(X_0) = 1 \neq 0 = g(Y_0)$ and $X_{0,r} \neq Y_{0,r}$, so $L(R_{\mathrm{sh}}) = 1$), yet absorbs fraction $\ge \rho_{\mathrm{mono}}(g)^2$ of the fiber area on **every** outer edge $(u, u \oplus e_0)$ with $u_0 = 1$ ($9/16 = 0.5625$ for `MAJ_3`; $1/4 = 0.2500$ for `Parity_3`). Consequently, any sub-additive outer/product potential $\Psi_1$ assigning uniform inner fiber mass has $\Psi_1(R_{\mathrm{sh}}) = \Omega(\rho_{\mathrm{mono}}(g)^2)$, capping the frontier-ratio bound at $O(\Psi_1(R_{\mathrm{root}}) / \rho_{\mathrm{mono}}(g)^2) = O(m^2) = O(N^2)$ even for random $g$ with $L(g) = \Omega(2^k/\log k)$.
2. **(Area-Threshold Peeling Invariance on $P_{\mathrm{triv}}$):** Even after peeling off **all** leaves of $P_{\mathrm{triv}}$ with normalized area $r_\ell > 2^{-2k}$, the $2^k$ smallest leaves at the bottom of $P_{\mathrm{triv}}$ each have area $r_\ell = 2^{-2k}$ and still sum to $2^k \cdot (2^{-2k})^{1/2} = 1$ in $\kappa_{1/2}$. Thus area-cutoff leaf peeling cannot lift $\kappa_{1/2}(P_{\mathrm{triv}})$ past $O(k)$.
3. **(Exact Fourier Monochromatic-Density Peeling Wall $\rho_{\mathrm{mono}}(g)$):** Define
   $$\rho_{\mathrm{mono}}(g) := \max_{r \in [k],\, b \in \{0,1\}} \min\!\left(\frac{|\{x \in g^{-1}(1) : x_r = b\}|}{|g^{-1}(1)|},\; \frac{|\{y \in g^{-1}(0) : y_r = 1 - b\}|}{|g^{-1}(0)|}\right), \qquad \tau(g) := \log_2\frac{1}{\rho_{\mathrm{mono}}(g)}.$$
   Then the worst-case $\delta$-dense sub-rectangle leaf count satisfies $L_\delta(g) = 1$ for every $\delta \le \rho_{\mathrm{mono}}(g)$ (i.e., fiber deficiency $\ge \tau(g)$ bits). Moreover, for **every balanced** Boolean function $g : \{0,1\}^k \to \{0,1\}$ (with $\hat{g}(\{r\}) = \mathbb{E}_{z}[(-1)^{z_r} \cdot \frac{1}{2}(1 - 2g(z))]$ so $|\hat{g}(\{r\})| = |\Pr[x_r = 1 \mid g(x) = 1] - \frac{1}{2}|$),
   $$\rho_{\mathrm{mono}}(g) = \frac{1}{2} + \max_{r \in [k]} |\hat{g}(\{r\})| \ge \frac{1}{2}, \qquad \text{hence } \tau(g) \le 1 \text{ bit}.$$

**Proof.**
*(1)* Immediate by definition of $R_{\mathrm{sh}}$: every $(X, Y) \in R_{\mathrm{sh}}$ has $g(X_0) = 1 \neq 0 = g(Y_0)$ and $X_{0,r} = b \neq 1-b = Y_{0,r}$, so a single leaf $(0, r)$ solves `KW_{XOR_m} ⊛ KW_g` on $R_{\mathrm{sh}}$. For each outer edge $(u, v)$ with $u_0 = 1, v = u \oplus e_0$, blocks $j \neq 0$ are unrestricted inside $R_{\mathrm{sh}}$, so the fiber densities satisfy $\alpha(u) = \Pr_{x\sim g^{-1}(1)}[x_r = b] \ge \rho_{\mathrm{mono}}(g)$ and $\beta(v) = \Pr_{y\sim g^{-1}(0)}[y_r = 1-b] \ge \rho_{\mathrm{mono}}(g)$, giving $\alpha(u)\beta(v) \ge \rho_{\mathrm{mono}}(g)^2$.
*(2)* Direct arithmetic: $2^k \cdot (2^{-2k})^{1/2} = 1$.
*(3)* The witness rectangle $R_{r, b}$ has both side densities $\ge \rho_{\mathrm{mono}}(g)$ and is solved by 1 leaf, proving $L_\delta(g) = 1$ for all $\delta \le \rho_{\mathrm{mono}}(g)$. When $g$ is balanced ($|g^{-1}(1)| = |g^{-1}(0)| = 2^{k-1}$), letting $p_r := \Pr_{x\sim g^{-1}(1)}[x_r = 1]$ and $q_r := \Pr_{y\sim g^{-1}(0)}[y_r = 1]$, uniform cube balance gives $\frac{1}{2}p_r + \frac{1}{2}q_r = \frac{1}{2}$, hence $1 - q_r = p_r$. Thus $\min(p_r, 1-q_r) = p_r$ and $\min(1-p_r, q_r) = 1-p_r$, so $\max_b \min(\cdot) = \max(p_r, 1-p_r) = \frac{1}{2} + |p_r - \frac{1}{2}| = \frac{1}{2} + |\hat{g}(\{r\})|$. $\square$

*Exact verified values (`test_two_phase_peeling.py`) — why non-linear biased inner $g$ stalls EVEN HARDER than `Parity`:*

| Inner $g$ | Balanced? | $\rho_{\mathrm{mono}}(g)$ | Peeling Threshold $\tau(g)$ (bits) | 4-Bit Strong Leaf Edge Area $\rho_{\mathrm{mono}}^2$ |
|---|---|---|---|---|
| `Parity_3`, `XOR_2` | Yes | $1/2 = 0.5000$ | **$1.0000$** | $0.2500$ |
| `NAE_3` | No ($6:2$) | $1/2 = 0.5000$ | **$1.0000$** | $0.2500$ |
| `IP_4 = XOR_2 ⋄ AND_2` | No ($6:10$) | $3/5 = 0.6000$ | **$0.7370$** | $0.3600$ (asymmetric $0.4000$) |
| `AND_2` | No ($1:3$) | $2/3 = 0.6667$ | **$0.5850$** | $0.4444$ (asymmetric $0.6667$) |
| **`MAJ_3`, `MUX_3`** | **Yes** | **$3/4 = 0.7500$** | **$0.4150$** | **$9/16 = 0.5625$** |

For **every** non-constant monotone balanced $g$ (e.g., `MAJ_k`), positive degree-1 influence forces $\max_r |\hat{g}(\{r\})| \ge \frac{1}{2k} > 0$ ($\Theta(k^{-1/2})$ for `MAJ_k`), so $\tau(g) < 1$ bit **strictly** ($0.4150$ bits on `MAJ_3`!). Any fiber-density stopping rule is therefore breached in a **single** 1-bit split!

---

### 7.2 Coupled $\theta = \infty$ Min-Entropy + Outer Spectral Norm Hybrid (`Theorem O6`)

Can we bypass the leaf-sum barrier by coupling our **Theorem O3** ($\theta = \infty$ exact 1-bit min-entropy drift) directly with outer $\alpha = 1/2$ DV spectral norm (`M_f`)?
First, tracking the two registers on **separate** measures (top singular vector $u$ for `M_compat` vs. uniform cardinality $|A_b|/|A|$ for O3) suffers **branch conflict** ($b_1 \neq b_2$): splitting $A = A_0 \sqcup A_1$ where $A_0$ is tiny outer-hard (fixed inner blocks, $D_\infty = k$) and $A_1$ is huge outer-dead ($M_{A_1} = 0$, $D_\infty = 0$) leaves **neither** branch preserving both registers.

To eliminate branch conflict, we couple both registers onto a **single unnormalized nonnegative measure** $\mu_A : A \to \mathbb{R}_{\ge 0}$ (and $\mu_B$ on $B$), defining per-fiber mass $m_A(u) := \sum_{X\in A_u} \mu_A(X)$ and $\theta = \infty$ max-block marginal mass
$$M_A(u) := \max_{i\in[m]} \max_{x_i \in g^{-1}(u_i)} |g^{-1}(u_i)| \sum_{X\in A_u : X_i = x_i} \mu_A(X),$$
so $m_A(u)/M_A(u) = 2^{-\max_i D_\infty(\mu_A; X_i \mid u)}$ is the exact $\theta = \infty$ min-entropy headroom, and define the coupled variational hybrid:
$$\Psi_{\mathrm{H2}}(A, B) := \sup_{\substack{\mu_A \ge 0,\; \mu_B \ge 0 \\ \sum_u M_A(u) \le 1,\; \sum_v M_B(v) \le 1}} \left(\sum_{u, v} \sqrt{m_A(u)}\, M_f(u, v)\, \sqrt{m_B(v)}\right)^2.$$

#### Theorem O6 (Exact Factor-1 Sub-Additivity & O5(1) Shallow-Leaf Ceiling of Coupled $\theta = \infty$ Hybrid `H2`)

1. *(Exact Diagonal-Spectral Identity & Factor-1 Sub-Additivity — Zero Drift Loss!):* Because $\mu_A$ decouples across disjoint fibers $A_u$ and both $m_A(u)$ and $M_A(u)$ are degree-$1$ homogeneous, define the per-fiber $\theta = \infty$ min-entropy headroom
   $$\alpha_A(u) := \sup_{\nu \ge 0 \text{ on } A_u} \frac{m(\nu)}{M(\nu)} \in [0, 1], \qquad D_A := \mathrm{diag}\!\big(\sqrt{\alpha_A(u)}\big)$$
   (and symmetrically $\alpha_B(v), D_B$). Fixing $t_u = M_A(u)$ ($\sum_u t_u \le 1$) and $s_v = M_B(v)$ ($\sum_v s_v \le 1$) gives $m_A(u) = t_u \alpha_A(u)$ and the exact identity
   $$\Psi_{\mathrm{H2}}(A, B) = \| D_A M_f D_B \|_{2 \to 2}^2.$$
   Moreover, for **every** Alice split $A = A_0 \sqcup A_1$ and every fiber $u$, any $\nu = \nu_0 + \nu_1$ on $A_u = A_{0,u} \sqcup A_{1,u}$ satisfies $0 \le \nu_b \le \nu \Rightarrow M(\nu_b) \le M(\nu)$, hence
   $$m(\nu) = m(\nu_0) + m(\nu_1) \le \alpha_{A_0}(u) M(\nu_0) + \alpha_{A_1}(u) M(\nu_1) \le \big(\alpha_{A_0}(u) + \alpha_{A_1}(u)\big) M(\nu),$$
   proving $\alpha_A(u) \le \alpha_{A_0}(u) + \alpha_{A_1}(u)$ unconditionally! Plugging into $\|D_A M_f D_B\|_2^2 = \sup_{\|q\|_2=1} \sum_u \alpha_A(u) (M_f D_B q)_u^2$ yields **exact factor-$1$ sub-additivity** (preserving the full $2\log_2 m$ depth slope with zero drift penalty):
   $$\Psi_{\mathrm{H2}}(A, B) \le \Psi_{\mathrm{H2}}(A_0, B) + \Psi_{\mathrm{H2}}(A_1, B), \qquad \Psi_{\mathrm{H2}}(A, B) \le \Psi_{\mathrm{H2}}(A, B_0) + \Psi_{\mathrm{H2}}(A, B_1).$$
   *(Sharpness note: on the switching-component L-shape $A = A_0 \sqcup A_1 \subseteq [s]\times[s]$, placing weight $0$ on $(0,0)$ and $\frac{1}{2(s-1)}$ on the two arms attains exact $\alpha(A) = 2/s = 1/s + 1/s = \alpha(A_0) + \alpha(A_1)$—exact ratio $1.000000$—whereas a naive fixed-measure Cauchy–Schwarz split on uniform $\mu_A$ loses factor $c_0 + c_1 = \frac{2s-1}{s} \to 2$.)*
2. *(Exact O5(1) Shallow-Leaf Ceiling — Why Even Zero-Drift $\theta = \infty$ Coupling Stalls at $O(m^2)$):* Even though `H2` eliminates both two-register branch conflict and switching-component drift loss, picking outer coordinate $i^*$ and bit $b_f$ attaining $\tau_f = \|(M_f)_{R_{i^*,b_f}^f}\|_2$ and taking the 4-bit shallow Strong-Composition leaf $R_{\mathrm{sh}} = \{u_{i^*}=b_f, X_{i^*,r}=b\} \times \{v_{i^*}=1-b_f, Y_{i^*,r}=1-b\}$ of Theorem O5(1), placing uniform $\nu$ on the surviving $\ge \rho_{\mathrm{mono}}(g)$-fraction of block $i^*$ and full blocks $j \neq i^*$ witnesses $\alpha_A(u) \ge \rho_{\mathrm{mono}}(g)$ and $\alpha_B(v) \ge \rho_{\mathrm{mono}}(g)$ for every $(u,v) \in R_{i^*,b_f}^f$. Hence $\Psi_{\mathrm{H2}}(R_{\mathrm{sh}}) \ge \rho_{\mathrm{mono}}(g)^2 \tau_f^2$, while $\Psi_{\mathrm{H2}}(\mathrm{root}) = \|M_f\|_2^2$. Thus `H2` is strictly capped at
   $$\frac{\Psi_{\mathrm{H2}}(\mathrm{root})}{\Psi_{\mathrm{H2}}(R_{\mathrm{sh}})} \le \frac{\|M_f\|_2^2}{\rho_{\mathrm{mono}}(g)^2 \tau_f^2} \le \frac{m^2}{\rho_{\mathrm{mono}}(g)^2} \le 4 m^2 = O(N^2)$$
   ($\le 4m^2$ for `Parity`/`NAE_3`; $\le \frac{16}{9} m^2$ for `MAJ_3`/`MUX_3`; $\le \frac{25}{9} m^2$ for `IP_4`).

*Structural Synthesis (O5 + O6):* Together, Theorems O5 and O6 isolate the exact structural boundary: coupling $\theta = \infty$ min-entropy headroom into an outer spectral potential (`H2`) achieves **exact factor-$1$ sub-additivity**, yet remains strictly capped at $O(m^2)$ by the 4-bit shallow leaf $R_{\mathrm{sh}}$. Breaking $N^2$ therefore provably requires abandoning global sub-additive leaf-sum bounds in favor of a **single-trajectory top-down adversarial walk** (as in Dinur–Meir 2018 and Meir FOCS 2023) that ignores the shallow monochromatic branch $(X_{0,r}=b, Y_{0,r}=1-b)$ and walks into the agreeing branch $(X_{0,r}=Y_{0,r})$.

---

### 7.3 Positive Phase-2 Peeling & Honest Discovery: 1-Step Spectral Slack vs. Cross-Block Equitable Partitions (`Theorem P3`)

Finally, we test whether **1-step Cauchy–Schwarz slack peeling** on `M_compat`—using $L(R_b) \ge \max(1, \|(M_{\mathrm{compat}})_{R_b}\|_2^2 / \tau^2)$ for every nonempty child rectangle $R_b$—strictly beats single-phase `M_compat` on non-linear inner functions:

#### Theorem P3 (1-Step Cauchy–Schwarz Slack Peeling on `MAJ_3` vs. Cross-Block Equitable Partition on `XOR_2 ⋄ MAJ_3`)

1. *(Exact Upgrade $4 \to 5$ on `MAJ_3`):* For `MAJ_3`, the Hamming-1 matrix $M_{\mathrm{H1}}$ is supported on the $3 \times 3$ active 6-cycle $C_6$ ($J_3 - I_3$, $\|M_{\mathrm{H1}}\|_2^2 = 4$, $\tau = 1$). Because $3$ is odd, $J_3 - I_3$ admits **no** nontrivial equitable row/column bipartition ($2|S| = 3$ has no integer solution), while splitting off the zero-degree vertex `111` or `000` leaves a nonempty child needing $\ge 1$ leaf ($4 + 1 = 5$). Exhaustive enumeration over all binary Alice/Bob splits (`test_two_phase_peeling.py`) verifies:
   $$\min_{\substack{A=A_0\sqcup A_1 \text{ or } B=B_0\sqcup B_1 \\ \text{both nonempty}}} \Big(\max(1, \|M_0\|_2^2) + \max(1, \|M_1\|_2^2)\Big) = 5 = L(\mathrm{MAJ}_3),$$
   strictly beating single-phase `Adv(MAJ_3)^2 = 4` in one peeling step! (By contrast, on `NAE_3`, $M_{\mathrm{H1}}$ is a direct sum of two $3\times 1$ stars, so 1-step spectral peeling stays at $3$, whereas static $\alpha = 0$ DV already attains exact $L(\text{NAE}_3) = 6$.)
2. *(Honesty Discovery — Cross-Block Equitable Zero-Slack Split on `XOR_2 ⋄ MAJ_3`):* On `XOR_2 ⋄ MAJ_3`, `M_compat` has $30$ active rows and $30$ active columns ($18$ degree-$4$ core vertices forming $C_6 \square C_6$, plus $12$ degree-$2$ boundary vertices with one block in $\{000, 111\}$, plus $2$ isolated vertices $(7,0),(0,7)$ totaling $32$), with single-phase $\|M_{\mathrm{compat}}\|_2^2 = 16$. While naive coordinate/cross-block splits immediately incur large Cauchy–Schwarz slack (`X_{0,0}`: $24.358$; `X_{0,0} ⊕ X_{1,0}`: $19.472$; `X_{0,0} ∧ X_{1,0}`: $23.185$), there are **two** distinct types of exact zero-slack ($8 + 8 = 16$) splits:
   - the pure outer split $u_0 = \text{MAJ}_3(X_0)$ (whose depth-2 outer leaves are $4$ copies of `MAJ_3`, each upgrading $4 \to 5$ via Part 1 to reach $4 \times 5 = 20$), **AND**
   - a **genuinely cross-block correlated equitable split** $M_{\mathrm{eq}}(X) := u_0 \oplus \mathbf{1}[X_0 = \neg X_1]$ (`|A_0| = 16, |A_1| = 16`, $15$ active rows and $9$ core rows each), which gives exact degree split `(2, 2)` on all $18$ $C_6 \square C_6$ core columns and `{(2, 0), (0, 2)}` on the $12$ degree-$2$ boundary columns (whose component norm$^2 \le 4 < 8$, leaving the $18\times 18$ core to attain exact $\|M_0\|_2^2 + \|M_1\|_2^2 = 8.000000 + 8.000000 = 16.000000$!).
   Thus, while `MAJ_3` upgrades $4 \to 5$ at depth $1$, forcing `XOR_2 ⋄ MAJ_3` past $16$ via `M_compat` slack peeling requires tracking at least depth $2$ (ruling out both outer splits and cross-block equitable splits like $M_{\mathrm{eq}}$).
