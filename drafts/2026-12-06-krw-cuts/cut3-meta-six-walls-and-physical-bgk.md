# Cut 3: Meta-Complexity $K^t$, Executable Six-Wall Rejection Filter & Physical-Spacetime BGK Light-Cone Corollary

*6 December 2026 · Seeing the Way (`见道`) · Adversarial Complexity Boundary Series (Cut 3)*
*Executable verification script: [`cut3_meta_and_walls_probe.py`](../../experiments/krw-frontier-lab/cut3_meta_and_walls_probe.py) (`python3 -B -O`, `0.772s`, exit `0`) · Machine-readable receipt: [`cut3_meta_and_walls_probe.json`](../../experiments/krw-frontier-lab/results/cut3_meta_and_walls_probe.json)*

> **Epistemic Floor (`AGENTS.md` Rules 1 & 2 · [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md)):**
> - **What is NOT proved:** Nothing in this report or in the repository proves $\mathbf{P} \neq \mathbf{NP}$, $\mathbf{P} \not\subseteq \mathbf{NC}^1$, the existence of one-way functions (OWFs), or worst-case average-$K^t$ hardness.
> - **What IS verified here:** Every numerical table, counterexample, matrix bound, catalytic execution trace, and physical light-cone bound below was deterministically computed and checked in pure stdlib Python under `-B -O` (zero `assert`s; explicit `require()` invariants). Lean theorem references cite existing verified modules in [`CompositionalDepth`](../../theories/becoming/topics/COMPOSITIONAL-DEPTH.md), [`ComputationalArrow`](../../theories/becoming/topics/COMPUTATIONAL-ARROW.md), and [`AlgebraicCancellation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/SignImpossibilityAndLowerBounds.lean); the Lean 4 blueprint in §3.3 is an uncompiled design sketch inside this document only.

---

## 0. Executive Summary / 核心结论总览

1. **Probe A (元复杂度 $K^t$ 非对称性 vs. 香农链对称性):**
   - 在 $n \in \{8, 10, 12\}$ 位显式双射族（`identity`、`gf2_linear`、`feistel_1r`、`feistel_4r`、`feistel_8r`）上，穷举所有 $2^n$ 输入均严格满足香农零非对称性 $H(f(X)\mid X) = H(X\mid f(X)) = 0$。
   - 然而，在同燃料（equal-fuel）有限种子搜索 `boundedInverse`（$\Delta = 4$ 比特 = $16$ 个候选种子）与自然证明链测试 `chainDistinguisher` 下出现剧烈分化：`identity` 100% 可逆；`gf2_linear` 的单比特互信息严格为 `0.0` bits（因为每行权重为 $3 \ge 2$），盲黑盒枚举恢复率仅 $16/2^n$，但白盒 $\mathbb{F}_2$ 高斯消元 100% 恢复；`feistel_1r` 泄露 $R_{\text{in}} = L_{\text{out}}$（$\max I(X_i; Y_j) = 1.0$ bit）；`feistel_8r` 将单比特互信息压低至 `0.00145615` bits（$n=12$）且黑盒恢复率仅 `0.003906`（$16/4096$），直接构造出 `no_fast_inverter_forces_kt_asymmetry` 的具体见证输入。
   - 同时，我们精确定位了从 `Becoming.Kernel.Diagonal` + `Becoming.DescriptionComplexity` + `NaturalProofsAndMetaFirewall` 通向 $\mathbf{P} \neq \mathbf{NP}$ 的**四段缺失中桥（Missing Middle）**。
2. **Probe B (可执行六重壁垒过滤网 · Six-Wall Rejection Filter):**
   - 在原有四重壁垒（**Wall 1 相对化镜像**、**Wall 2 易控镜像**、**Wall 3 自然证明**、**Wall 4 代数化与抵消**）基础上，新增并可执行验证了 **Wall 5 凸性壁垒（Hrubeš–Jukna–Kulikov–Pudlák 2010）** 与 **Wall 6 Cook–Mertz 催化空间复用镜像壁垒（2024）**。
   - 对 **12 个候选技术/复杂度量** 进行全矩阵审查：单阶段/凸性矩形度量（`Static_DV_Alpha0`、Khrapchenko、`M_compat_P1`）全数撞上 Wall 5 的 $2N$ / $N^2$ 天花板；`NaiveSpaceAdditivity` 被高度 $h \in \{2,3,4\}$、模 $m=7$ 的可逆催化求值器（`0` 额外干净 $\mathbb{Z}_7$ 寄存器 vs. 朴素 `6/9/12` 干净比特）直接击穿；唯独 `ExactFormulaLeaves`、`DynamicO1ST`（仅针对 $\mathbf{P} \not\subseteq \mathbf{NC}^1$ 的单轨迹猜想）与 `ResourceBounded_Kt`（停在 $\mathrm{OWF} \leftrightarrow \mathrm{Avg}\text{-}K^t$ 边界）未触发前六壁中的致命否定，但三者均不直接给出 $\mathbf{P} \neq \mathbf{NP}$。
3. **Probe C (物理时空 BGK 光锥推论与 Bekenstein 指数硬件壁垒):**
   - 在 $L \in \{8, 16, 32, 64, 128\}$ 的二维近邻晶格上严格验证 $|B_1(T)| = 2T^2 + 2T + 1$：对于曼哈顿间距 $\ge L-1$ 的 Mermin–GHZ 三元组，只要 $T \le \lfloor (L-2)/2 \rfloor$（光锥严格两两不交），经典胜率上界锁死在 $\mathbf{3/4 = 0.75}$，从而强制经典物理时间 $T_{\min} = \lceil (L-1)/2 \rceil = L/2 = \Omega(L)$，而量子深度 5 态矢模拟以 `1.000` 获胜（$L=128$ 时实现 `12.8x` 物理时间分离，随 $L \to \infty$ 为 $\Omega(L)$ vs. $O(1)$）。
   - 计算了三维空间体积打包 $R = \Omega(2^{n/3})$ 与 Bekenstein 全息面积 $R = \Omega(2^{n/2})$ 对指数暴力硬件的限制，并解释为何多项式步 1D 图灵机完全满足物理定律（从而物理光锥/Bekenstein 界不能充当 $\mathbf{P} \neq \mathbf{NP}$ 的替代证明）。

---

## 1. Probe A — Resource-Bounded $K^t$ Asymmetry vs. Shannon Symmetry (`CB4` Bridge & Missing Middle)

### 1.1 Experimental Setup & Bijection Families ($n \in \{8, 10, 12\}$)

Following `CompositionalDepth.NaturalProofsAndMetaFirewall` (`shannon_bijection_zero_asymmetry`, `boundedInverse`, `no_fast_inverter_forces_kt_asymmetry`, `identity_inverted_at_same_fuel`, and `chainDistinguisher`), we evaluate five deterministic families of bijections $f : \{0,1\}^n \to \{0,1\}^n$ across $n \in \{8, 10, 12\}$ ($2^n \in \{256, 1024, 4096\}$):

1. **`identity`**: $f(x) = x$.
2. **`gf2_linear`**: Circulant invertible linear map $M \in GL_n(\mathbb{F}_2)$ given by $y_i = x_i \oplus x_{(i+1)\bmod n} \oplus x_{(i+3)\bmod n}$ (row Hamming weight $3$, verified invertible via explicit $M^{-1}$).
3. **`feistel_1r` / `feistel_4r` / `feistel_8r`**: Balanced $r$-round Feistel network on $n = 2m$ bits with nonlinear modular + rotated round function $F_r(R)$.

### 1.2 Observed Quantitative Results

| $n$ | Family | $H(f(X)\mid X)$ & $H(X\mid f(X))$ | Max Single-Bit MI $\max_{i,j} I(X_i; Y_j)$ (bits) | Max `chainDecreases` ($r=1$ thresh $>1$) | Blind `boundedInverse` ($\Delta=4$, 16 seeds) | White-Box / Structural Recovery | `no_fast_inverter` Witness $(x, f(x))$ |
|---:|---|---:|---:|---:|---:|---:|---|
| 8 | `identity` | `0.0` / `0.0` | `1.000000` | `0` (no) | `256/256` (**1.0000**) | `256/256` (`O(1)`) | `None` (inverted) |
| 8 | `gf2_linear` | `0.0` / `0.0` | **`0.000000`** | `1` (no) | `16/256` (`0.0625`) | `256/256` (`GF(2)` $A^{-1}$) | `(1, 161)` |
| 8 | `feistel_1r` | `0.0` / `0.0` | **`1.000000`** | `2` (**yes**, 3 bits) | `16/256` (`0.0625`) | `256/256` (1 `F_0` call) | `(0, 224)` |
| 8 | `feistel_4r` | `0.0` / `0.0` | `0.045566` | `4` (**yes**, 5 bits) | `6/256` (`0.023438`) | `6/256` (opaque) | `(0, 100)` |
| 8 | `feistel_8r` | `0.0` / `0.0` | `0.017683` | `4` (**yes**, 5 bits) | `20/256` (`0.078125`) | `20/256` (opaque) | `(0, 51)` |
| 10 | `identity` | `0.0` / `0.0` | `1.000000` | `0` (no) | `1024/1024` (**1.0000**) | `1024/1024` | `None` |
| 10 | `gf2_linear` | `0.0` / `0.0` | **`0.000000`** | `1` (no) | `16/1024` (`0.015625`) | `1024/1024` (`GF(2)` $A^{-1}$) | `(1, 641)` |
| 10 | `feistel_1r` | `0.0` / `0.0` | **`1.000000`** | `3` (**yes**, 3 bits) | `13/1024` (`0.012695`) | `1024/1024` (1 `F_0` call) | `(0, 960)` |
| 10 | `feistel_4r` | `0.0` / `0.0` | `0.045566` | `3` (**yes**, 7 bits) | `22/1024` (`0.021484`) | `22/1024` (opaque) | `(0, 904)` |
| 10 | `feistel_8r` | `0.0` / `0.0` | `0.004860` | `5` (**yes**, 10 bits) | `13/1024` (`0.012695`) | `13/1024` (opaque) | `(0, 544)` |
| 12 | `identity` | `0.0` / `0.0` | `1.000000` | `0` (no) | `4096/4096` (**1.0000**) | `4096/4096` | `None` |
| 12 | `gf2_linear` | `0.0` / `0.0` | **`0.000000`** | `1` (no) | `16/4096` (`0.003906`) | `4096/4096` (`GF(2)` $A^{-1}$) | `(1, 2561)` |
| 12 | `feistel_1r` | `0.0` / `0.0` | **`1.000000`** | `3` (**yes**, 4 bits) | `13/4096` (`0.003174`) | `4096/4096` (1 `F_0` call) | `(0, 1920)` |
| 12 | `feistel_4r` | `0.0` / `0.0` | `0.011301` | `4` (**yes**, 11 bits) | `18/4096` (`0.004395`) | `18/4096` (opaque) | `(0, 1292)` |
| 12 | `feistel_8r` | `0.0` / `0.0` | `0.001456` | `4` (**yes**, 11 bits) | `16/4096` (`0.003906`) | `16/4096` (opaque) | `(0, 2805)` |

**Three structural lessons directly observed:**
1. **Shannon Symmetry Is Blind to Computational Direction:** Every bijection above has exact $H(f(X)\mid X) = H(X\mid f(X)) = 0$ bits, confirming `shannon_bijection_zero_asymmetry` cannot distinguish `identity` from `feistel_8r`.
2. **Pairwise Single-Bit MI Can Be Zero Even on Easy `GF(2)` Maps:** `gf2_linear` has `max_single_bit_mi_bits = 0.0` at every width $n \in \{8, 10, 12\}$ because every output bit is an XOR of 3 independent uniform input bits! Yet white-box $\mathbb{F}_2$ Gaussian elimination inverts `100%` in $O(n^3)$ operations—proving low single-bit MI is **not** a certificate of cryptographic one-wayness (matching `COMPUTATIONAL-ARROW.md` C2).
3. **Equal-Fuel `Kt` Asymmetry (`no_fast_inverter_forces_kt_asymmetry`):** For `feistel_8r`, forward computation takes short code (`c_f = 2` bits), whereas `boundedInverse` at $\Delta = 4$ bits fails on $> 92\%$ ($n=8$) to $> 99.6\%$ ($n=12$) of inputs, outputting explicit asymmetry witnesses $(0, 51)$, $(0, 544)$, $(0, 2805)$. Meanwhile `chainDistinguisher` flags `feistel_1r`..`8r` inside the $4(2^r - 1) < n$ window (`vacuumGap = 0.222222, 0.272727, 0.307692` at $r=1$ for $n=8, 10, 12$).

### 1.3 Pinpointing the Missing Middle (`Kernel.Diagonal` + `DescriptionComplexity` $\not\to \mathbf{P} \neq \mathbf{NP}$)

| Link | What Lean Currently Proves | What Is Missing to Reach $\mathbf{P} \neq \mathbf{NP}$ |
|---|---|---|
| **Link 1: Diagonal $\to$ Uniform Clocked TM** | `Kernel.Diagonal.gap_unsaid` + `DescriptionComplexity.chaitin_limit` (arbitrary `A → A → B` maps or fuel-monotone `Nat` decoders without polynomial clock). | Concrete bit-level universal Turing machine simulator with polynomial overhead (`word''` + `PolyClock`); unbounded diagonalization relativizes (Wall 1). |
| **Link 2: $2^\Delta$ Seed Scan $\to$ $\mathbf{P}^{\mathbf{NP}}$ Prefix Inverter** | `boundedInverse` enumerates at most $2^\Delta$ candidate seeds at fuel $t'$ (`NaturalProofsAndMetaFirewall.lean`). | Cook–Levin + adaptive prefix search proving $\mathbf{P} = \mathbf{NP}$ collapses reverse $K^t$ to $O(\log n)$ for *every* poly-time forward map, without $2^\Delta$ enumeration. |
| **Link 3: Pointwise Gap $\to$ Liu–Pass $\mathrm{OWF} \leftrightarrow \mathrm{Avg}\text{-}K^t$** | Existence of a single witness $x$ with forward code $\le c_f$ and reverse $> \Delta$ at equal fuel $t'$. | Full Liu–Pass (2020/2021) equivalence between OWFs and **average-case** $K^t$ hardness ($\mathrm{HeurBPP}$ vs. $\mathrm{AvgP}$). |
| **Link 4: $\mathrm{Avg}\text{-}K^t$ / $\mathrm{OWF}$ $\to$ Worst-Case $\mathbf{P} \neq \mathbf{NP}$** | `CB2` proves only the downward implication $\mathbf{P} = \mathbf{NP} \Rightarrow \neg \exists \mathrm{OWF}$. | Worst-case-to-average-case reduction from an $\mathbf{NP}$-complete problem to $\mathrm{Avg}\text{-}K^t$; non-adaptive reductions hit the Bogdanov–Trevisan (2006) barrier. |

---

## 2. Probe B — Executable Six-Wall Rejection Filter Harness

### 2.1 Executable Verification of All Six Walls

1. **Wall 1 — Relativization Mirror (Baker–Gill–Solovay 1975):**
   - Finite oracle toy at $n=4$: oracle $A$ collapses the $\mathbf{NP}^A$ predicate to $1$ query ($\mathbf{P}^A = \mathbf{NP}^A$ verified); conversely, `24/24` bounded $3$-query deterministic decision trees fail against diagonalized sparse oracle $B$ ($\mathbf{P}^B \neq \mathbf{NP}^B$). Any argument invariant under arbitrary black-box oracles is rejected.
2. **Wall 2 — Easy-Control Mirror (Tardos 1988 / `2-SAT` / `3-XOR` / `Det` / $x^2+y^2=z^2$):**
   - `2-SAT` (4 vars, 4 clauses) yields `2` exact satisfying assignments in polynomial time;
   - `1-in-3 SAT` (which satisfies `Becoming.LinearGluing.support_exchange`) admits **`0/256`** ternary Boolean Mal'tsev polymorphisms ($m(x,y,y)=x, m(x,x,y)=y$), refuting `LinearGluing ⇒ Mal'tsev`;
   - `3-XOR` over $\mathbb{F}_2$ ($n=8$, 8 equations) is solved `100%` by `GF(2)` Gaussian elimination, while exhibiting **`26`** 1-flip local energy traps (`energy > 0`, no downhill 1-flip neighbor);
   - Pythagorean control $3^2 + 4^2 = 5^2$ confirms quadratic Diophantine solvability.
3. **Wall 3 — Natural Proofs Wall (Razborov–Rudich 1997):**
   - Exact enumeration of all `256` 3-bit truth tables: **`48/256` (`18.75%`)** have `Khrapchenko >= 4.0`, `2/256` (`0.7812%`) reach `>= 6.0`, and `2` (`Parity_3`, `~Parity_3`) attain `9.0`.
   - Exact enumeration of all $2^9 = 512$ canonical chain traces at $n=8, r=1$: exact acceptance density of `chainDistinguisher(8, 1)` is **`0.746094`** ($382/512$), strictly above the proved `vacuumGap(8, 1) = 0.222222` lower bound (`4/18`), confirming it is both `Useful` against $r=1$ circuits and `Large`, hence a textbook Natural Proof.
4. **Wall 4 — Algebrization & Cancellation (Aaronson–Wigderson 2009; Bürgisser 2000; Grenet 2011):**
   - Exact integer verification of `grenetMatrix3` ($7 \times 7$ affine matrix from `SignImpossibilityAndLowerBounds.lean`): $\det(G(X)) = \mathrm{perm}(X)$ holds on **`10/10`** test matrices (deterministic + seeded dense/negative entries).
   - Exhaustive check over all $2^9 = 512$ sign matrices $S \in \{\pm 1\}^{3\times 3}$: **`0/512`** satisfy $\det(S \odot X) = \mathrm{perm}(X)$ on the 6 permutation matrices (Pólya $n=3$ impossibility).
5. **Wall 5 — Convexity Wall (Hrubeš–Jukna–Kulikov–Pudlák 2010):**
   - Every KW matrix $A \times B$ on $N$ variables is $100\%$ covered by $2N$ canonical monochromatic rectangles $R_{i,b} = \{x \in A : x_i = b\} \times \{y \in B : y_i = 1-b\}$. Any sub-additive measure $\mu(R_1 \cup R_2) \le \mu(R_1) + \mu(R_2)$ with $\mu(R_{i,b}) \le 1$ caps at $\le 2N$, and any squared sub-additive norm ($\|W\|_2^2$) caps at $\le N^2$. True formula leaf size $L$ is **non-convex** and breaks both ceilings:

| Benchmark Function | $N$ | Area $\|A\|\|B\|$ | $2N$ Mono Cover Count | `Static_DV_Alpha0` Bound | `Khrapchenko` | `M_compat_P1` | Convex $N^2$ Ceiling | True Formula Leaves $L$ | Breaks $2N$ / $N^2$? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Parity_3` | 3 | 16 | 6 | 4.0 | 9.0 | 9.0 | 9 | **10** (exact DP) | **Yes / Yes** ($10 > 9 > 6$) |
| `IP_4 (XOR_2 ⋄ AND_2)` | 4 | 60 | 8 | 2.5 | 4.2667 | **8.0** | 16 | **8** (exact DP) | No / No |
| `XOR_2 ⋄ MAJ_3` | 6 | 1024 | 12 | 4.0 | 9.0 | **16.0** | 36 | **20** ($L \in [16, 20]$) | **Yes** ($>12$) / No |
| `Parity_3 ⋄ Parity_3` | 9 | 65536 | 18 | 4.0 | 81.0 | 81.0 | 81 | **88** (proved $\ge 82$) | **Yes / Yes** ($\ge 82 > 81 > 18$) |

6. **Wall 6 — Cook–Mertz Catalytic Reuse Mirror Wall (2024):**
   - Implemented an exact reversible catalytic tree evaluator over $\mathbb{Z}_7$ (`bits_per_reg = 3`) for complete binary trees of heights $h \in \{2, 3, 4\}$ with nonlinear internal gates $v_u = v_{2u} \cdot v_{2u+1} + c_u \pmod 7$, using the 4-term commutator `r <- r + sign * (L_d * R_d) mod 7`:

| Height $h$ | Modulus $m$ | Nodes | Catalytic Pool Size | Extra Clean $\mathbb{Z}_7$ Data Regs / Bits | Naive Recursion Clean Data Regs / Bits | Catalytic Ops | Garbage Restored (All 3 Trials)? |
|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 7 | 7 | 5 | **`0` / `0` bits** | `2` / `6` bits | 71 | **Yes (`100%`)** |
| 3 | 7 | 15 | 7 | **`0` / `0` bits** | `3` / `9` bits | 421 | **Yes (`100%`)** |
| 4 | 7 | 31 | 9 | **`0` / `0` bits** | `4` / `12` bits | 2555 | **Yes (`100%`)** |

   - **Structural consequence:** Any composition argument claiming height-$h$ evaluation over $m$-valued gates requires $\Omega(h \log_2 m)$ clean space (`NaiveSpaceAdditivity`) is **false**. Only tree-restricted models (De Morgan formulas / KW games, which forbid DAG sharing and catalytic uncomputation) survive Wall 6—which simultaneously explains why formula lower bounds do not automatically lift to space or circuit lower bounds.

### 2.2 Master 12-Candidate × 6-Wall Rejection Matrix

| Candidate | W1 Relativization | W2 Easy Control | W3 Natural Proofs | W4 Algebrization / Cancel | W5 Convexity (HJKP) | W6 Catalytic Reuse | Overall $\mathbf{P} \neq \mathbf{NP}$ Verdict |
|---|---|---|---|---|---|---|---|
| `Diagonal_BGS` | **FAIL** | PASS | PASS | **FAIL** | PASS | PASS | **REJECTED** (Walls 1 & 4) |
| `LinearGluing_Maltsev` | PASS | **FAIL** (`1-in-3` 0 ops) | PASS | **FAIL** | PASS | PASS | **REJECTED** (Walls 2 & 4) |
| `LocalEnergyTrap` | PASS | **FAIL** (`3-XOR` 26 traps) | PASS | **FAIL** | PASS | PASS | **REJECTED** (Walls 2 & 4) |
| `Static_DV_Alpha0` | PASS | PASS | **FAIL** (if lifted) | PASS | **FAIL** ($\le 2N$) | PASS | **REJECTED** (Walls 3 & 5) |
| `Khrapchenko` | PASS | CONDITIONAL | **FAIL** (`18.75%` $n=3$) | PASS | **FAIL** ($\le N^2$) | PASS | **REJECTED** for $>N^2$ / $\mathbf{P}\neq\mathbf{NP}$ |
| `M_compat_P1` | PASS | CONDITIONAL | **FAIL** (if lifted) | PASS | **FAIL** ($\le N^2$) | PASS | **REJECTED** for $>N^2$ / $\mathbf{P}\neq\mathbf{NP}$ |
| `Nisan_ncABP` | PASS | **FAIL** (`ncDet` $=2^n$) | PASS | **FAIL** (Grenet $7\times 7$) | PASS | PASS | **REJECTED** (Walls 2 & 4) |
| `ChainNegationTest` | PASS | **FAIL** (Fischer $\log n$) | **FAIL** (`74.61%` $n=8$) | PASS | PASS | PASS | **REJECTED** (Walls 2 & 3) |
| `ExactFormulaLeaves` | PASS | PASS ($\mathbf{NC}^1$ only) | CONDITIONAL | PASS | **PASS** ($10>9$) | PASS (trees only) | **FORMULA-ONLY** ($\mathbf{NC}^1$, not $\mathbf{P}$ vs $\mathbf{NP}$) |
| `NaiveSpaceAdditivity` | PASS | **FAIL** (`TreeEval`) | PASS | PASS | PASS | **FAIL** (`0` clean regs) | **REJECTED** (Walls 2 & 6) |
| `DynamicO1ST` | PASS | PASS | CONDITIONAL (non-natural) | PASS | **PASS** ($\theta=\infty$ walk) | PASS (formulas) | **OPEN $\mathbf{P}\not\subseteq \mathbf{NC}^1$ CONJECTURE ONLY** |
| `ResourceBounded_Kt` | PASS | PASS | CONDITIONAL (`MKtP` seam) | PASS | PASS | PASS | **PARTIAL** ($\mathrm{OWF}\leftrightarrow\mathrm{Avg}\text{-}K^t$; Probe A gaps) |

---

## 3. Probe C — Physical-Spacetime BGK Light-Cone Corollary ($O(1)$ vs. $\Omega(L)$) & Bekenstein Wall

### 3.1 2D Nearest-Neighbor Physical Light-Cone Separation ($L \in \{8, 16, 32, 64, 128\}$)

In standard non-local BGK (Bravyi–Gosset–König 2018), a classical $\mathbf{NC}^0$ circuit of depth $d$ has fan-in $\le 2^d$, giving $d = \Omega(\log N)$. When the classical circuit is realized on a **2D physical lattice** with strictly nearest-neighbor gates (step-1 Manhattan neighborhood $d_1(p, q) \le 1$ per physical clock tick), the backward light cone after $T$ physical ticks is strictly contained in the 2D Manhattan ball of exact cardinality
$$|B_1(T)| = 2T^2 + 2T + 1$$
(exhaustively verified by lattice enumeration for all $T \in [0, 20]$). Placing three Mermin–GHZ sites $A=(0,0)$, $B=(L-1, 0)$, $C=(\lfloor L/2 \rfloor, L-1)$ on the $L \times L$ grid guarantees pairwise separation $d_{\min} = L - 1$. Whenever $2T < d_{\min}$ (i.e. $T \le \lfloor (L-2)/2 \rfloor$), the three backward light cones are **pairwise disjoint** (verified explicitly on coordinate sets for $L \le 64$ and analytically for $L = 128$), reducing any classical strategy to three independent local responses $(y_A, y_B, y_C)$ on the 4 parity-constrained inputs $\{(0,0,0), (0,1,1), (1,0,1), (1,1,0)\}$. Exhaustive search over all $2^6 = 64$ deterministic local tables confirms classical win rate $\le \mathbf{3/4 = 0.75}$, whereas depth-5 quantum statevector simulation of $|\mathrm{GHZ}_3\rangle$ under $X/Y$ measurements achieves **`1.000`** on all 4 inputs:

| Grid $L$ | Min Triple Dist $d_{\min}$ | Max Isolated $T_{\max}$ | $\|B_1(T_{\max})\|$ | Cones Disjoint? | Classical Bound at $T_{\max}$ | $T_{\min}$ to Beat $3/4$ | Quantum Depth | Ratio $T_{\min}/5$ | $L\times L$ Random Triple Bound ($T=2$) | $L$-Site 2D Bound ($T_{\text{sub}} = \lfloor 0.1\sqrt{L}\rfloor$) |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 8 | 7 | 3 | 25 | `True` | `0.75` | **4** | 5 | `0.8x` | `1.000000` | `1.000000` ($T=1$) |
| 16 | 15 | 7 | 113 | `True` | `0.75` | **8** | 5 | `1.6x` | `0.870117` | `1.000000` ($T=1$) |
| 32 | 31 | 15 | 481 | `True` | `0.75` | **16** | 5 | `3.2x` | `0.780029` | `1.000000` ($T=1$) |
| 64 | 63 | 31 | 1985 | `True` | `0.75` | **32** | 5 | `6.4x` | `0.757507` | `0.902344` ($T=1$) |
| 128 | 127 | 63 | 8065 | `True` | `0.75` | **64** | 5 | `12.8x` | `0.751877` | `0.826172` ($T=1$) |

Thus 2D physical locality upgrades the BGK classical lower bound from circuit depth $\Omega(\log L)$ to physical wall-clock time **$T = \Omega(L)$** against quantum depth **$5$ ($O(1)$)**.

### 3.2 Bekenstein Exponential-Hardware Wall vs. $\mathrm{poly}(n)$ 1D Turing Machines

Packing $2^n$ distinct physical gate/state cells into 3D space at unit cell volume forces radius $R_{\text{vol}} = \Omega(2^{n/3})$ and signaling time $T_{\text{vol}} \ge 2 R_{\text{vol}}/c$; imposing the holographic/Bekenstein area limit $4\pi R^2 \ge 2^n$ tightens this to $R_{\text{Bek}} = \Omega(2^{n/2})$:

| $n$ | $\log_2 R_{\text{vol}}$ ($\approx n/3$) | $\log_2 T_{\text{vol}}$ | $\log_2 R_{\text{Bek}}$ ($\approx n/2$) | $\log_2 T_{\text{Bek}}$ | $\mathrm{poly}(n)$ 1D TM ($n^3$ steps) | TM 3D Packing Radius | Passes Physical Constraints? |
|---:|---:|---:|---:|---:|---:|---:|---|
| 8 | 1.9778 | 2.9778 | 2.1743 | 3.1743 | 512 | 4.9628 | **Yes** |
| 16 | 4.6445 | 5.6445 | 6.1743 | 7.1743 | 4,096 | 9.9256 | **Yes** |
| 32 | 9.9778 | 10.9778 | 14.1743 | 15.1743 | 32,768 | 19.8512 | **Yes** |
| 64 | 20.6445 | 21.6445 | 30.1743 | 31.1743 | 262,144 | 39.7024 | **Yes** |
| 128 | 41.9778 | 42.9778 | 62.1743 | 63.1743 | 2,097,152 | 79.4049 | **Yes** |
| 256 | 84.6445 | 85.6445 | 126.1743 | 127.1743 | 16,777,216 | 158.8097 | **Yes** |

**Wall 2 Epistemic Warning (Euclidean $x^2+y^2=z^2$ vs. Cubic $x^3+y^3=z^3$ / Bekenstein):** Bekenstein and 3D volume bounds prohibit $O(1)$-time $2^n$-gate brute-force hardware, **not** $\mathrm{poly}(n)$-step 1D Turing machines (which only need $O(n^k)$ cells). Treating Bekenstein as a proof of $\mathbf{P} \neq \mathbf{NP}$ silently assumes that $\mathbf{NP}$ requires $\Omega(2^n)$ operations—begging the question.

### 3.3 Self-Contained 0-Axiom Lean 4 Blueprint (`ClassicalLightCone` Corollary, Docs-Only)

*(Design sketch only; not compiled or added to any `.lean` file in this cut.)*

```lean4
/-! Blueprint: 0-Axiom Physical-Spacetime BGK Light-Cone Corollary (`Init`-only).
    Drops directly onto `ClassicalLightCone` without Mathlib or extra axioms. -/
namespace PhysicalLightConeBlueprint

abbrev Site := Int × Int

def manhattanDist (p q : Site) : Nat :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

theorem manhattan_triangle (p q r : Site) :
    manhattanDist p r ≤ manhattanDist p q + manhattanDist q r := by
  unfold manhattanDist
  have h1 : (p.1 - r.1).natAbs ≤ (p.1 - q.1).natAbs + (q.1 - r.1).natAbs := by
    have eq : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by omega
    rw [eq]; exact Int.natAbs_add_le _ _
  have h2 : (p.2 - r.2).natAbs ≤ (p.2 - q.2).natAbs + (q.2 - r.2).natAbs := by
    have eq : p.2 - r.2 = (p.2 - q.2) + (q.2 - r.2) := by omega
    rw [eq]; exact Int.natAbs_add_le _ _
  omega

def InLightCone (T : Nat) (center x : Site) : Prop :=
  manhattanDist center x ≤ T

theorem disjoint_light_cones_of_sep {T : Nat} {a b : Site}
    (hSep : 2 * T < manhattanDist a b) :
    ∀ w : Site, ¬ (InLightCone T a w ∧ InLightCone T b w) := by
  intro w ⟨ha, hb⟩
  have hba : manhattanDist w b = manhattanDist b w := by
    unfold manhattanDist; omega
  have htri : manhattanDist a b ≤ manhattanDist a w + manhattanDist w b :=
    manhattan_triangle a w b
  unfold InLightCone at ha hb
  omega

/-- Classical Mermin-GHZ parity impossibility for any three local Boolean tables. -/
def merminWinsAll4 (yA yB yC : Bool → Bool) : Bool :=
  (Bool.xor (Bool.xor (yA false) (yB false)) (yC false) == false) &&
  (Bool.xor (Bool.xor (yA false) (yB true))  (yC true)  == true) &&
  (Bool.xor (Bool.xor (yA true)  (yB false)) (yC true)  == true) &&
  (Bool.xor (Bool.xor (yA true)  (yB true))  (yC false) == true)

theorem mermin_ghz_classical_impossibility (yA yB yC : Bool → Bool) :
    merminWinsAll4 yA yB yC = false := by
  cases hA0 : yA false <;> cases hA1 : yA true <;>
  cases hB0 : yB false <;> cases hB1 : yB true <;>
  cases hC0 : yC false <;> cases hC1 : yC true <;>
  simp [merminWinsAll4, hA0, hA1, hB0, hB1, hC0, hC1]

/-- Physical-time BGK corollary: any 2D nearest-neighbor classical local simulator
    winning all 4 Mermin-GHZ challenges across `sep`-separated sites (with disjoint
    backward light cones collapsing each output to a single-site response) must satisfy
    `sep ≤ 2 * T` (`T = Ω(L)` when `sep ≥ L - 1`). -/
theorem bgk_physical_time_lower_bound {T sep : Nat} {a b c : Site}
    (hab : sep ≤ manhattanDist a b)
    (hbc : sep ≤ manhattanDist b c)
    (hac : sep ≤ manhattanDist a c)
    (hLocalWin : 2 * T < sep → ∃ yA yB yC : Bool → Bool, merminWinsAll4 yA yB yC = true) :
    sep ≤ 2 * T := by
  by_cases h : sep ≤ 2 * T
  · exact h
  · have hlt : 2 * T < sep := Nat.lt_of_not_le h
    obtain ⟨yA, yB, yC, hwin⟩ := hLocalWin hlt
    have himp := mermin_ghz_classical_impossibility yA yB yC
    rw [himp] at hwin
    exact False.elim (Bool.false_ne_true hwin)

end PhysicalLightConeBlueprint
```

---

## 4. Falsification Criteria & Reproduction (`Rule 2`)

**What would falsify the empirical claims in this report:**
1. *Probe A:* Any bijection $f$ where $H(f(X)\mid X) \neq 0$ or $H(X\mid f(X)) \neq 0$; or `identity` failing `boundedInverse` at equal fuel $t' = t_f$; or `gf2_linear` exhibiting $\max I(X_i; Y_j) > 0$ under uniform $X$.
2. *Probe B:* Any $3\times 3$ matrix $X$ with $\det(G(X)) \neq \mathrm{perm}(X)$; any sign matrix $S \in \{\pm 1\}^{3\times 3}$ realizing $\mathrm{perm}_3$ via Hadamard scaling; any sub-additive matrix measure exceeding $2N$ (unnormalized) or $N^2$ (squared norm) on the canonical $2N$ cover; or any trial in `CatalyticTreeEvaluator` where scratch registers $\gamma_{1..2h}$ fail exact restoration.
3. *Probe C:* Any $T \le \lfloor (L-2)/2 \rfloor$ where the three Manhattan balls around $(0,0), (L-1,0), (\lfloor L/2 \rfloor, L-1)$ intersect; any local deterministic Mermin–GHZ table winning `4/4`; or any depth-5 quantum $|\mathrm{GHZ}_3\rangle$ run scoring $< 1.0$.

**Reproduce deterministically (`-O`-safe, zero `assert`s):**
```bash
python3 -B -O experiments/krw-frontier-lab/cut3_meta_and_walls_probe.py
```
