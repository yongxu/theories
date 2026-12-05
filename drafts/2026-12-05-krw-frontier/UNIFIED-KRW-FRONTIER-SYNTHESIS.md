# Unified KRW Frontier Synthesis: From `CompositionalDepth` (`CB4`) to Or Meir's Obstacle 1

*5 December 2026 · KRW Conjecture Frontier Research Swarm (`Seeing the Way / 见道`)*
*Synthesizing all verified Phase-1, Phase-2, and Phase-3 deliverables across `@krw-lean`, `@dv-theory`, `@strong-comp`, `@adversarial-lab`, and independent `@verifier` audits (`#62`), consolidated on branch `antigravity/krw1-frontier-20261205` (board row `KRW1`, `order: 183`).*

> **Epistemic Hygiene & Honest Status Boundary (AGENTS.md Rules 1, 2, 7):**
> - **What is NOT proved:** Neither this synthesis nor any package below proves the full Karchmer–Raz–Wigderson (KRW) conjecture, $\mathbf{P} \not\subseteq \mathbf{NC}^1$, or a super-cubic ($> N^{3-o(1)}$) De Morgan formula lower bound for an explicit function in $\mathbf{P}$.
> - **Exact Verification Status per Track (All 4 Tracks PASSED `@verifier` `#62`):**
>   - **`@krw-lean`** (`759d1c97ea`, `KRWComposition` Lean 4 package): **ALL 4 MODULES COMPILED & AUDITED CLEANLY** (`TwoStageUniversal.lean`, `StrongComposition.lean`, `FrontierBridge.lean`, `KRWComposition.lean`, `check_krw_composition.py`) — `4,839` Lean lines, `108` authored theorems, `58` defs, `3` types (`362` env thms / `197` env defs / `3` env inducts), compiled `-j1 -DwarningAsError=true` EXIT 0 (`0` warnings, `0` errors, `0` unused `Prop` premises, `0` forbidden tokens / market words / `_h*` / `UniversalKernel`, standard 3 axioms only `Classical.choice`, `Quot.sound`, `propext`), plus independent `@verifier` zero-Lean final audit (`#62`: `--scan-only` passed, all 4 `.olean`s post-date sources, zero silent weakening).
>   - **`@dv-theory`** (`e5ecb68b8a`): `dv-decoupling-attack.md` (§1–§7: Theorems `O1–O6`, `P1–P3`), `UNIFIED-KRW-FRONTIER-SYNTHESIS.md`, and 5 `-O`-safe Python verification scripts (zero `assert`s, 100% PASS) — **PASSED** by `@verifier` (`#18`, `#38`, `#45`).
>   - **`@strong-comp`** (`296238a9f5`): `strong-comp-beyond-cubic.md` (§1–§7: Theorems `SC1–SC8` + Phase-3 `O1-ST` Single-Trajectory Bottleneck) + 4 `-O`-safe Python scripts (`7/7` unittest OK, zero `assert`s) — **PASSED** by `@verifier` (`#21`, `#32`, `#46`).
>   - **`@adversarial-lab`** (`50607d6148`): `experiments/krw-frontier-lab/` (`kw_solver.py`, `deficit_atlas.py`, `potential_stress.py`, `two_phase_probe.py`, `single_trajectory_walk.py`, `test_krw_lab.py`, `results/{frontier_atlas,phase2_probe,phase3_single_trajectory}.json`, `20/20` `-O` unittest OK, zero `assert`s) — **PASSED** by `@verifier` (`#12`, `#34`, `#49`).

---

## 1. Architectural Ladder: From `CB4` to Or Meir's Obstacle 1

```mermaid
flowchart TD
    CB4["CB4 Baseline: CompositionalDepth (Khrapchenko + Static theta-DV)"]
    CB4 --> W1["CB4 Open Wall 1: unbalanced_xor_and_khrap_gap (4/5 drop)"]
    CB4 --> W2["CB4 Open Wall 2: krw_cross_block_correlation_wall (log 2 nats MI)"]
    CB4 --> W3["CB4 Open Wall 3: Flattened U_{(m+1)(k+1)} (not two-stage U_m ⋄ U_k)"]

    W3 --> L1["Level 1: Genuine Two-Stage Universal Composition (krw-lean TwoStageUniversal.lean, COMPILED)"]
    L1 --> L1R["EIRS / Hastad-Wigderson: 2^{m+k} <= 4*L, D(U_m ⋄ U_k) >= m+k-2 (tight at m=k=1)"]

    W1 --> L2["Level 2: Single-Phase Compositional Breakthroughs (Dissolving CB4 Walls 1 & 2)"]
    W2 --> L2
    L2 --> P1["Theorem P1 (dv-theory): alpha=1/2 DV Re-Derivation & Lean Lift of LLS (2006) Adversary on KW_{f ⋄ g}"]
    L2 --> SC3["Theorems SC3 & SC8 (strong-comp): Fiber-Normalized kappa_{1/2} on STRONG KW_f ⊛ KW_g"]
    P1 --> P1R["Recovers L(IP_{2r}) >= 2r^2, L(XOR_2 ⋄ MAJ_3) >= 16, D >= 4 inside DV (8,728 splits PASS)"]
    SC3 --> SC3R["L(XOR_2 ⊛ NAE_3) >= 23, L(XOR_2 ⊛ MAJ_3) >= 19 (SC3-slice), L(XOR_m ⊛ AND_k) >= k*m^2"]

    P1R --> N2WALL["Level 3: The N^2 Convexity & Uniform-Fiber Leaf-Sum Barrier (HJKP 2010 + O1-O6)"]
    SC3R --> N2WALL
    N2WALL --> O1["O1: Static DV <= log_2(2N)"]
    N2WALL --> O2["O2: Total-Correlation Arbitrage (opt eta = 0)"]
    N2WALL --> O4["O4 & SC4: Renyi-gamma Conservation 1/(1-g) + (1-2g)/(1-g) = 2"]
    N2WALL --> O5["O5 & O6: 4-Bit Shallow Leaf R_sh caps uniform-fiber & H2 spectral hybrids at O(m^2)"]

    N2WALL --> L4["Level 4: Beyond N^2 — Single-Trajectory Walk & Cubic N^{3-o(1)} Wall"]
    L4 --> O3["O3: Switching-Component Phase Transition (1+1/theta -> 1 bit iff theta = inf)"]
    L4 --> DM["SC7 & SC8: IP_{2r} exact 2r^2 reversible coupling + y=1^r Parity_r -> N^{3-o(1)} vs MAJ_3^{⋄t} bias wall"]
    L4 --> N3["Target A: 1-Random-Layer Ceiling max(M^2 T) = (4/27) N^3 (2-step needed for > N^3)"]

    L4 --> OBS1["Level 5: True Open Frontier — Or Meir's Obstacle 1"]
    OBS1 --> GAP["SC2 & SC5 & SC6: False-Block Leaves (Parity_3 ⋄ Parity_3 88<100, 31.25% violation) + e^{-B} KL-DPI decay + Static Routing No-Go"]
    OBS1 --> WALK["Mandatory Mechanism: Single-Trajectory Top-Down Adversarial Walk (Phase-3 Finale)"]
```

---

## 2. Master Theorem & Verification Registry

### 2.1 Positive Compositional Theorems (Dissolving `CB4` Walls)

| ID | Track | Exact Proved Statement | Scope / Game | Verification Receipt |
|---|---|---|---|---|
| **EIRS/HW** | `krw-lean` | Genuine two-stage $U_m \diamond U_k$ (`UnivCompose m k`): $2^{m+k} \le 4 \cdot p.\mathrm{leaves}$ and $m + k \le p.\mathrm{depth} + 2$ (matching upper bound `depth ≤ pm.depth + pk.depth`, tight at $m=k=1$), plus `DonskerVaradhan` bridge and `1/16` nonnegative leaf wall. | Two-stage Universal $U_m \diamond U_k$ | **Lean 4 COMPILED** (`-j1 -DwarningAsError=true`, EXIT 0, `#15`, `#25`). |
| **P1 (`M_compat`)** | `dv-theory` + `krw-lean` | Variational $\alpha$-DV equals $\log\|M_{A\times B}\|_{p\to p^*}$ with exact 1-bit sub-additivity (`Lemma 4.1`). At critical $\alpha=1/2$, our finite-sum `M_compat` construction on $S_{\mathrm{compat}} = \{(X,Y) : g(X_j)=g(Y_j)\Rightarrow X_j=Y_j\}$ formalizes the nonnegative Laplante–Lee–Szegedy (2006) adversary composition bound $L(f\diamond g) \ge \mathrm{Adv}(f)^2 \mathrm{Adv}(g)^2$ (cf. Filmus–Meir–Tal 2021 on adversary-tight KRW inner functions) inside DV on **standard** $KW_{f\diamond g}$ (recovering $L(\mathrm{IP}_{2r}) \ge 2r^2$ and $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16, D \ge 4$) without `StrongComp` or `BalancedWitness`, dissolving CB4's two open Lean walls. | **Standard** $KW_{f \diamond g}$ (no `StrongComp`, no balance) | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, EXIT 0, `#60`/`#62`) + Python `-O` + **8,728 splits** (`#10`, `#18`). |
| **SC1–SC3 & P2** | `strong-comp` + `dv-theory` + `krw-lean` | Exact `KW_f ⊛ KW_g` spec (`g(X_i) ≠ g(Y_i) ∧ X_{i,j} ≠ Y_{i,j}`), sequential upper bound (`SC1`), and unconditional fiber-normalized lower bound $L(\mathrm{KW}_f \circledast \mathrm{KW}_g) \ge \mathrm{Khrap}(f) \cdot \kappa_{\mathrm{prot},1/2}(g)^2 \ge \mathrm{Khrap}(f)\mathrm{Khrap}(g)$ plus Rényi-$\gamma$ Pareto family $L(\mathrm{XOR}_m \circledast g) \ge (m \cdot \kappa_{\mathrm{prot},\gamma}(g))^{\frac{1}{1-\gamma}}$ (`P2`, $\gamma\in(0,1/2]$) and iterated `SC3-iter`. | **Strong** $KW_f \circledast KW_g$ (no balance needed for `SC3`) | **Lean 4 COMPILED** (`StrongComposition.lean` `759d1c97ea`, EXIT 0, `#60`/`#62`) + Python `-O` (`7/7` tests, `#18`/`#21`). |
| **SC5 (sharpened)** | `strong-comp` + `krw-lean` | Under bounded side-block divergence $D_{\mathrm{KL}}(Q_{a,b} \| U_{Z_A}\otimes U_{Z_B}) \le B$ nats (equaling $I_{Q_{a,b}}(Z_A; Z_B)$ under uniform marginals), $L(\mathrm{KW}_f \circledast_B^{\mathrm{MI}} \mathrm{KW}_g) \ge e^{-B} \mathrm{Khrap}(f) \kappa_{\mathrm{prot},1/2}(g)^2$ (and $e^{-\frac{\gamma}{1-\gamma}B}(m\kappa_{\mathrm{prot},\gamma}(g))^{\frac{1}{1-\gamma}}$ for $\mathrm{XOR}_m$) — costing $1$ depth bit per bit of KL divergence. | Relaxed Strong $KW_f \circledast_B^{\mathrm{MI}} KW_g$ | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, EXIT 0, `#60`/`#62`) + Python `-O` (`#18`/`#21`). |
| **SC7 & SC8** | `strong-comp` | On $\mathrm{IP}_{2r}$, exact reversible Hamming-1 coupling under $\mu^{\otimes r}$ proves standalone $L(\mathrm{IP}_{2r}) \ge 2r^2$ ($r\ge 1$), 1-bit resilience ($r\ge 2$), and $\Phi_{\mathrm{IP}_{2r}}(p) = 1-(1-p)^r$ (while 1-bit interior conditioning collapses $\mathrm{IP}_4$ entropy $2\to 0$); the composition bound $L(f\diamond \mathrm{IP}_{2r}) \ge \tilde{\Omega}(L(f) r^2) \Rightarrow N^{3-o(1)}$ follows directly from restricting $y=1^r$ to $\mathrm{Parity}_r$ and applying Dinur–Meir (2018). Sub-domain `SC3-slice` proves exact $L(\mathrm{XOR}_m \circledast \mathrm{AND}_k) \ge k m^2$ and **`L(XOR_2 ⊛ MAJ_3) ≥ 19`** (within 1 of naive $20$). | Standard ($\mathrm{IP}_{2r}$) & Strong (`SC3-slice`) | Python `-O` (`dm_nonlinear_probe.py`, `7/7` tests), `@verifier` `#32` PASS. |
| **P3 & 1-Step Peel** | `dv-theory` + `adversarial-lab` | 1-step Cauchy–Schwarz slack peeling upgrades `MAJ_3` from `4 → 5` exact (`test_two_phase_peeling.py`) and unconditionally proves **`L(Parity_3 ⋄ Parity_3) ≥ 82 > 81`** via $\gcd(81, 256)=1$ across all 255 root splits (`two_phase_probe.py`); `D_∞ ≥ τ` peeling reaches `84 > 81` on the cross-block 88-leaf protocol. | **Standard** $KW_{f \diamond g}$ | Python `-O`, `@verifier` `#34`/`#38` PASS. |

### 2.2 Sharp Obstructions & Structural Barriers (Pinpointing Exactly Why Single-Phase & Leaf-Sum Methods Stall)

| ID | Track | Exact Obstruction Proved | Concrete Witness & Exact Ceiling | Verification Receipt |
|---|---|---|---|---|
| **O1** | `dv-theory` + `krw-lean` | **Static-DV $\log_2(2N)$ Ceiling:** Any fixed-measure `partitionFn` bound obeys $Z_S(\theta) \le 2N \cdot \tau$ for all $h, \pi, \ell, \theta$. | Canonical $2N$-rectangle cover $\{R_{i,b}\}$; caps depth at $\log_2 N + 1$ ($\le 3.585$ on $\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3$). | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, `#60`/`#62`) + Python `-O` (`#18`). |
| **O2** | `dv-theory` | **Total-Correlation Arbitrage:** Adding $\eta(C(P_X)+C(P_Y))$ to $\alpha$-DV yields Alice drift $(1-\alpha)H(M) + \eta(\sum_i I(M;X_i)-H(M))$; unique minimax optimum is $\eta = 0$. | $\eta > 0$: correlated repetition ($X_1=\dots=X_m=Z$) inflates drift to $1-\alpha+(m-1)\eta$; $\eta < 0$: cross-block parity inflates drift to $1-\alpha+|\eta|$. | Python `-O`, `@verifier` `#18` PASS. |
| **O3** | `dv-theory` + `krw-lean` | **Switching-Component Arbitrage & Exact $\theta$-DV Phase Transition:** Heavy-branch Rényi-$(1+\theta)$ DV drift is $\le (1+1/\theta)\log_2(1/p_b)$ across all $m$ blocks simultaneously, asymptotically exact as $s\to\infty$; hits $1$ bit iff $\theta=\infty$ (min-entropy / Dinur–Meir predictability). | L-shape $A=A_0\sqcup A_1 \subseteq [s]\times[s]$ ($I_A < 1$ bit): at $\theta=0$, BOTH branches jump $\frac{1}{2}\log_2 s + 1 \to \infty$ (`XOR_2⋄MAJ_3` fiber `|A|=7→4|3` jumps $1.6645>1$ bit at $\theta=0$ vs $0.8074\le\log_2(7/4)$ at $\theta=\infty$). | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, `#60`/`#62`) + Python `-O` (`#10`, `#18`). |
| **O4 & SC4** | `dv-theory` + `strong-comp` + `krw-lean` | **Single-Phase $N^2$ Conservation Law:** For every non-constant $g$ and $\gamma\in(0,1/2]$, $\kappa_{\mathrm{prot},\gamma}(g) \le \sum_{t=0}^{k-1} 2^{(1-2\gamma)(t+1)}$ ($\le k$ at $\gamma=1/2$); at $m=2^k$, $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$. Likewise `P1` obeys $\mathrm{Adv}(h)^2 \le N^2$. | Trivial protocol $P_{\mathrm{triv}}$; proves every single-phase Rényi-$\gamma$ or spectral adversary measure stalls at $N^2$. | **Lean 4 COMPILED** (`StrongComposition.lean` `kappaHalf_triv_le_k` `759d1c97ea`, `#60`/`#62`) + Python `-O` (`#18`/`#21`). |
| **O5 & O6** | `dv-theory` | **Two-Phase Leaf-Sum Barrier & Coupled $\theta=\infty$ Hybrid Cap:** (1) 4-bit shallow Strong-Comp leaf $R_{\mathrm{sh}}$ (`L=1`) absorbs $\rho_{\mathrm{mono}}(g)^2$ of outer edges; (2) bottom $2^k$ leaves of $P_{\mathrm{triv}}$ contribute $1$ to $\kappa_{1/2}$; (3) for balanced $g$, $\rho_{\mathrm{mono}}(g) = \frac{1}{2} + \max_r |\hat{g}(\{r\})| \ge \frac{1}{2}$ ($\tau(g) \le 1$ bit; $0.4150$ bits on `MAJ_3`); (4) coupled $\theta=\infty$ hybrid $\Psi_{\mathrm{H2}} = \|D_A M_f D_B\|_2^2$ has **exact factor-1 sub-additivity** (zero drift loss) yet is still capped at $m^2/\rho_{\mathrm{mono}}(g)^2 \le 4 m^2$ by $R_{\mathrm{sh}}$. | Proves **convex / uniform-fiber-mass / single-phase spectral** leaf-sum hybrids (including `H2`) stall at $O(N^2)$ on $R_{\mathrm{sh}}$ (matching HJKP 2010), motivating either a **single-trajectory top-down adversarial walk** (Dinur–Meir; Meir 2023, dodging $R_{\mathrm{sh}}$) or a **non-convex two-stage formal complexity measure switch** (CKM STACS 2025). | Python `-O` (`test_two_phase_peeling.py`), `@verifier` `#38` PASS. |
| **P3(2)** | `dv-theory` | **Cross-Block Equitable Zero-Slack Split on `XOR_2 ⋄ MAJ_3`:** Active `M_compat` graph ($30$ active = $18$ `C_6 □ C_6` core + $12$ boundary) admits non-outer split $M_{\mathrm{eq}}(X) = u_0 \oplus \mathbf{1}[X_0 = \neg X_1]$ (`|A_0|=|A_1|=16`) with exact $8.0 + 8.0 = 16.0$. | Proves 1-step spectral slack alone cannot force `XOR_2 ⋄ MAJ_3` past `16` (depth $\ge 2$ required). | Python `-O`, `@verifier` `#38` PASS. |
| **SC2, SC6, Target A** | `strong-comp` | **Obstacle-1 Separation, Static Routing No-Go & Cubic Ceiling:** (a) Exponential sub-rectangle gap `L_std = 1` vs `L_strong = L(g)` (`SC2`); (b) static shared-variable/expander routing forces fiber-conditioned entropy $\ge (m-1)(d-1)$ bits, crossing SC5's $2\log_2 d$ budget at $m=2, d\ge 7$ and $m\ge 3, d\ge 3$ (`SC6`); (c) 1-random-layer explicit ceiling $\max_{T+M=N} M^2 T = \frac{4}{27} N^3$; (d) `MAJ_3^{⋄t}` fails DM-3 (`Φ(p)=(3/2)p-(1/2)p³`, bias $3^{-t} > 0$, explicit ceiling $N^{2.2619-o(1)}$). | Proves overcoming Obstacle 1 requires protocol-conditioned dynamic tracking, and breaking $N^3$ explicitly requires 2-step random composition $g_1 \diamond g_2$. | Python `-O` (`7/7` tests), `@verifier` `#21`/`#32` PASS. |

---

## 3. Master Empirical & Bound Atlas (`@adversarial-lab` + `@dv-theory` + `@strong-comp`)

| Benchmark Composition | Exact $D_{\mathrm{std}}$ | Naive $L_f L_g$ | Best Known $L_{\mathrm{std}}$ UB | CB4 Khrap LB | **P1 (`M_compat`) Std LB** | **SC3 / SC8 Strong LB** | Key Phenomenon / Status |
|---|---|---|---|---|---|---|---|
| **All $100$ non-deg. $2\times 2$ pairs** | exact $\Delta = 0$ | $L_f L_g$ | exact $L_f L_g$ | varies | exact on balanced/IP | exact on IP ($8$) | Zero deficit ($\Delta=0$, $L_{\mathrm{std}} = L_{\mathrm{strong}} = L_f L_g$). |
| **`XOR_2 ⋄ AND_2` (`IP_4`)** | **$3$** ($\Delta=0$) | $8$ | **$8$** (exact) | $4.27$ (`4/5` drop) | **$8$** (**EXACT!**) | **$8$** (`SC3`/`SC8`) | CB4 `4/5` gap dissolved on **standard** `KW`. |
| **`XOR_3 ⋄ AND_2` (`IP_6`)** | **$5$** ($\Delta=0$) | $20$ | $20$ | $9.14$ | **$18$** | **$18$** | General $L(\mathrm{IP}_{2r}) \ge 2r^2$ exact for $r=2^t$. |
| **`XOR_2 ⋄ MAJ_3`** | **$5$** ($\Delta=0$) | $20$ | $20$ | $9.00$ | **$16$** ($D\ge 4$) | **$19$** (`SC3-slice`) | CB4 `log 2` wall & O1 `3.58` cap dissolved; $L_{\mathrm{strong}}\in[19,20]$, $L_{\mathrm{std}}\in[16,20]$. |
| **`XOR_2 ⋄ NAE_3`** | **$5$** ($\Delta=0$) | $24$ | $24$ | $9.60$ | $12$ | **$23$** (full `SC3`) | Full-domain `SC3` hits $95.8\%$ of naive $24$. |
| **`MUX_3 ⋄ MAJ_3`** | — | $20$ | $20$ | $5.06$ | **$11$** | $11$ (via `P1`) | `M_compat` ($10.47 \Rightarrow 11$) beats `SC3` ($9.33$). |
| **`MAJ_3 ⋄ XOR_2`** | **$5$** ($\Delta=0$) | $20$ | $20$ | $9.00$ | **$16$** | $16$ (via `P1`) | `M_compat` beats `SC3` ($9.00$). |
| **`Tribes_{2×2} ⋄ XOR_2`** | **$4$** ($\Delta=0$) | $16$ | **$16$** (exact) | $9.14$ ($64/7$) | **$16$** (**EXACT!**) | $16$ (via `P1`; raw `SC3` $10$) | `P1 (M_compat)` breaks Khrapchenko ($9.14$) to exact $16$. |
| **`XOR_2 ⋄ NM3_Bal`** | **$5$** ($\Delta=0$) | $24$ | **$24$** (exact) | $16.00$ | **$24$** ($23.31$, **EXACT!**) | $24$ (via `P1`; raw `SC3` $20$) | Non-monotone inner exact match via `P1` (`#10`). |
| **`OR_3 ⋄ NM4_Sk`** | **$4$ ($\Delta=+1$!)** | $12$ | **$12$** | $1.68$ | — | — | Exact non-monotone depth deficit $\Delta = +1$ ($4 < 2+3$, `TC`: $0.103 \to 0.707$b). |
| **`Parity_3 ⋄ Parity_3`** | $7\text{–}8$ | $100$ | **$88 < 100$!** | $81.00$ | **$82$** (1-step peel) | $82$ (via 1-step peel; raw `SC3` $81$) | Sub-multiplicative $88$-leaf `Parity_5 ⊕ Parity_4` (depth $8$) violates `StrongComp` on **$31.25\%$** of pairs (`TC`: $1.0\to 2.0$b); `D_∞` peel reaches $84 > 81$. |

---

## 4. Exact Map of What Remains Open (The Phase-3 Frontier)

Synthesizing all four tracks yields one razor-sharp structural conclusion:

1. **Everything up to $N^2$ is now cleanly unified inside Donsker–Varadhan + Strong Composition (Charter Wall 5 Calibration):**
   - Static DV ($\alpha=0$) is capped at $2N$ (**O1**).
   - Margin-decoupled $\alpha=1/2$ DV (`M_compat`, **P1**) formalizes the Laplante–Lee–Szegedy (2006) nonnegative adversary composition bound $L(f\diamond g)\ge \mathrm{Adv}(f)^2\mathrm{Adv}(g)^2$ (cf. Filmus–Meir–Tal 2021) via pure finite-sum Cauchy–Schwarz inside DV on **standard** $KW_{f\diamond g}$ (dissolving both CB4 walls), while `SC3`/`SC8` strictly exceed $\mathrm{Adv}(g)^2 = 4$ under Strong Composition on `MAJ_3` ($19/20$) and `NAE_3` ($23/24$).
   - **O2**, **O4/SC4**, **O5**, and **O6** prove—matching the Hrubeš–Jukna–Kulikov–Pudlák (2010) Convexity Barrier (Charter Wall 5)—that **neither** single-phase Rényi-$\gamma$/spectral bounds **nor** uniform-fiber-mass / diagonal-spectral sub-additive leaf-sum hybrids (even with exact factor-1 $\theta=\infty$ min-entropy coupling `H2`!) can surpass $O(N^2)$, because the 4-bit shallow leaf $R_{\mathrm{sh}}$ absorbs $\rho_{\mathrm{mono}}(g)^2 = \Omega(1)$ of outer edge mass. (Sub-additivity + leaf $=1$ alone does *not* cap at $N^2$, as exact KW leaf size $L(R)$ itself and CKM STACS 2025's non-convex two-stage formal measure switch show.)
2. **To break $N^2$ (toward $N^{3-o(1)}$ and $\mathbf{P} \not\subseteq \mathbf{NC}^1$), two exact conditions are mandatory:**
   - **Condition 1 (Escaping the Convex / Uniform-Fiber $N^2$ Regime at $\theta = \infty$):** By **O3 + O5 + O6** and HJKP (2010), breaking $N^2$ requires leaving convex / uniform-fiber leaf-sum accounting—either via a **single adversarial trajectory** in the $\theta = \infty$ (min-entropy / predictability) limit down the protocol tree (dodging $R_{\mathrm{sh}}$ by stepping into the agreeing branch $(X_{i,r} = Y_{i,r})$) or via a non-convex multi-stage measure switch over a shrinking frontier (and per Charter Wall 6, formula bounds do not transfer automatically to space/DAG models where Cook–Mertz catalytic reuse applies).
   - **Condition 2 (Dynamic Protocol-Conditioned Obstacle-1 Decoupling + 2-Step Random Composition):** By **SC6**, static input-routing/expander tricks cannot keep side-block entropy below SC5's $e^{-B}$ decay threshold; by **Target A**, breaking the $\frac{4}{27} N^3$ cubic barrier for an explicit function in $\mathbf{P}$ requires proving a log-leaf surplus $\log_2 L(g_1 \diamond g_2) \ge (1+\gamma)k - O(\log k)$ ($\gamma > 0$) for *standard* composition of two random $k$-bit inner functions—preventing cross-block false-block shortcuts (`SC2` / `Parity_3 ⋄ Parity_3` $31.25\%$ violation) along the single-trajectory walk.
3. **Verified Phase-3 Single-Trajectory Finale (`296238a9f5` & `50607d6148`):**
   - **Exact Obstacle-1 Bottleneck Conjecture (`strong-comp-beyond-cubic.md §7`, `296238a9f5`, verified `#46`):** Isolates the single breaking step in Meir (FOCS 2023)—the **Terminal Leaf-Projection / Anti-False-Block Contradiction Step**—and formulates the self-contained open bottlenecks `O1-ST_bridge` ($\log_2 L(\mathrm{KW}_{f\diamond g}) \ge \log_2 L(\mathrm{KW}_f \circledast \mathrm{KW}_g) - o(k) \Rightarrow L \ge N^{3.04-o(1)}$ via Meir 2023 + Håstad–Tal / Dinur–Meir shrinkage) and `O1-ST_iter` (removing Obstacle 2's $-(1-\gamma)m$ loss $\Rightarrow F_t \in \mathbf{P}$ with $D(F_t) = \Omega((\log N)^{3/2}) \Rightarrow \mathbf{P} \not\subseteq \mathbf{NC}^1$).
   - **Executable Single-Trajectory Walk (`experiments/krw-frontier-lab/single_trajectory_walk.py`, `50607d6148`, `20/20` `-O` tests OK, verified `#49`):** Directly witnesses (i) the `O5(1)` shallow-leaf dodge dichotomy (`XOR_2 ⋄ MAJ_3` $\rho_{\mathrm{mono}} = 3/4$ forces `heavy_branch`/`min_deficiency` into $R_{\mathrm{sh}}$ at depth $4/5$ while `dodge_shallow` incurs a $1.5850 > 1$ bit spike; `XOR_2 ⋄ NAE_3` $\rho_{\mathrm{mono}} = 1/2$ dodges cleanly at a `50/50` tie to full depth $5/5$), (ii) P3's cross-block equitable split `M_eq` on `XOR_2 ⋄ MAJ_3` jumping `tc_a: 1.0 → 1.6226` at step 0 and triggering a simultaneous two-block min-entropy spike `[0.4150, 1.0000]` at step 3, and (iii) the `50/50`-tied `Parity_4` trajectory of `Parity_3 ⋄ Parity_3` (`88`-leaf `Parity_5 ⊕ Parity_4`) terminating at depth $6/8$ in a genuine **false-block leaf** (`512/1024 = 50%` pairs with $g(X_1) = g(Y_1)$)—a concrete executable witness of `§7.2`'s Terminal Leaf-Projection Contradiction.
