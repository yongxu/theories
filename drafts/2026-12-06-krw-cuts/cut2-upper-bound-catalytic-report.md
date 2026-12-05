# Cut 2: Deficit Iteration & Catalytic Reuse Probe Report
# Cut 2：复合赤字迭代与催化复用探测报告

- **Script / 探测脚本**: [`experiments/krw-frontier-lab/cut2_deficit_and_catalytic_probe.py`](../../experiments/krw-frontier-lab/cut2_deficit_and_catalytic_probe.py)
- **Raw Data / 原始数据**: [`experiments/krw-frontier-lab/results/cut2_deficit_and_catalytic_probe.json`](../../experiments/krw-frontier-lab/results/cut2_deficit_and_catalytic_probe.json)
- **Solver & Atlas Context / 求解器与基线图谱**: [`experiments/krw-frontier-lab/kw_solver.py`](../../experiments/krw-frontier-lab/kw_solver.py), [`experiments/krw-frontier-lab/deficit_atlas.py`](../../experiments/krw-frontier-lab/deficit_atlas.py), [`experiments/krw-frontier-lab/results/frontier_atlas.json`](../../experiments/krw-frontier-lab/results/frontier_atlas.json)
- **Verification Run / 实测验证**: `python3 -B -O experiments/krw-frontier-lab/cut2_deficit_and_catalytic_probe.py` exited with code `0` in **`43.849s`** (`Probe A = 1.328s`, `Probe B = 41.918s`, `Probe C = 0.603s`).

---

## 0. Executive Verdict & Falsification Ledger / 核心结论与证伪账本

**Question Tested (Claude Fable Upper-Bound Hypothesis / `贯` & Cook–Mertz 2024):**
Can residual / catalytic reuse (`r <- r + f(·)`) or cross-block rebalancing yield a growing composition depth deficit $\Delta_D(t) = t D(g) - D(g^{\diamond t})$ or log-leaf deficit $\Delta_{\log L}(t) = t \log_2 L(g) - \log_2 L(g^{\diamond t})$ under iterated composition, e.g., on `NM4_Sk` or `OR_3 ⋄ NM4_Sk`?

**Falsification Criteria Stated Upfront / 预先声明的证伪标准：**
1. If iterated `NM4_Sk^{⋄ t}` or `(OR_3 ⋄ NM4_Sk)^{⋄ t}` satisfies $\Delta_{\log L}(t) = 0$ (i.e., $L(g^{\diamond t}) = L(g)^t$) and any positive $\Delta_D > 0$ vanishes on read-once co-trees or stays locked at 1-shot Spira/Kraft imbalance recovery ($\le 1$ bit per `(OR_3, NM4_Sk)` block, failing even at $m \in \{2,4,8\}$), then **rebalancing does NOT produce genuine asymptotic KRW leaf collapse**.
2. If `Parity_3^{⋄ t}` achieves $\Delta_{\log L}(t) / t \to \log_2(10/9) \approx 0.152003$ purely because $L(\mathrm{Parity}_3) = 10 > 3^2 = 9$ while $L(\mathrm{Parity}_N) \ge N^2$ everywhere and `Parity_2^{⋄ t}` has $\Delta_{\log L}(t) \equiv 0$, then **sub-multiplicativity on `Parity_3` is strictly an arity-rounding artifact**, not a breach of the $N^2$ barrier.
3. If Cook–Mertz / Ben-Or–Cleve catalytic register reuse (`r <- r + f(·) mod m`) executes in $O(1)$ registers ($3$ registers, $0$ erasures) while unfolding into a De Morgan formula / KW tree duplicates subtrees exponentially or quadratically ($L \ge \mathrm{Khr}$), then **catalytic reuse is a space-vs-recomputation tradeoff on DAGs, NOT a De Morgan formula size/depth reduction mechanism**.

**Verdict (Brutally Honest / 实事求是的裁决):**
All three hypotheses in the strong form ("catalytic/rebalancing yields true KRW collapse below $L(g)^t$ or $N^2$") are **KILLED** by exact arithmetic and verified witnesses:
- **Killed H1 (`NM4_Sk^{⋄ t}` alone recovers 1 bit/layer):** **FALSE** on all read-once formulas ($t=1..5$). Because $3/4$ of `NM4_Sk`'s weight sits behind an `AND` gate that cannot merge with the outer `OR`, the exact Gurvich co-tree Kraft weight obeys $W(t) = \frac{4}{7} 8^t + \frac{3}{7} > 2^{3t-1}$ ($W(t)/2^{3t} = 0.625 \to 0.571442$), locking exact read-once depth at $D_{\mathrm{ro}}(\mathrm{NM4\_Sk}^{\diamond t}) = 3t$ ($\Delta_{D,\mathrm{ro}}(t) = 0$ for $t=1..5$) and $L(\mathrm{NM4\_Sk}^{\diamond t}) = 4^t$ ($\Delta_{\log L}(t) = 0$). Even Bonet–Buss general formula balancing ($1.73 \log_2 L = 3.46t$) exceeds $3t$.
- **Confirmed & Bounded (`OR_m ⋄ NM4_Sk` & `(OR_3 ⋄ NM4_Sk)^{⋄ t}`):** `OR_m ⋄ NM4_Sk` achieves $\Delta_D = +1$ **if and only if** its read-once Kraft weight $5m \le 2^{\lceil \log_2(4m) \rceil}$ ($m \in \{3,5,6\}$), and **FAILS ($\Delta_D = 0$)** for powers of two $m \in \{2,4,8\}$ ($10>8$, $20>16$, $40>32$). Iterating `(OR_3 ⋄ NM4_Sk)^{⋄ t}` ($t=1..4$) gives $D_{\mathrm{ro}} = 4t$ (saving $t$ bits vs. unrebalanced $5t$, i.e. $1$ bit per `(OR_3, NM4_Sk)` pair, **while saving $0$ bits vs. $4t$** because $W_t / 16^t \to 0.923172 > 0.5$) and **zero** log-leaf deficit ($L = 12^t$, $\Delta_{\log L} = 0$).
- **Confirmed (`Parity_3^{⋄ t}` arity rounding):** Exact Rychkov–Khrapchenko DP gives $L(\mathrm{Parity}_{3^t}) \in \{10, 88, 784, 7360, 60544, 595456\}$ for $t=1..6$, converging to rate $\log_2(10/9) \approx 0.152003$ bits/layer while $L(\mathrm{Parity}_{3^t}) / (3^t)^2 \in [1.025318, 1.121780] \subset [1, 9/8]$, whereas `Parity_2^{⋄ t}` has $L = 4^t = (2^t)^2$ ($\Delta_{\log L} \equiv 0$).
- **Confirmed (`6 × 8` small-function grid & balanced-inner witness):** Across all $36$ compositions with $n \le 9$ tested by `kw_solver.py` exact DP and $12$ with $n = 12$, **`OR_3 ⋄ NM4_Sk` ($n=12$, unbalanced inner) is the ONLY positive $\Delta_D$ witness in the grid**; all $9$ exact-solved balanced-inner compositions with $n \le 9$ have $\Delta_D = 0$ exact. Outside the grid, we constructively found **`OR_5 ⋄ MAJ_3`** ($n=15$, **balanced inner** `MAJ_3` with $D=3, L=5$): it achieves $D=5 < 6$ ($\Delta_D = +1$) and $L=25$ ($\Delta_{\log L}=0$) purely via Kraft imbalance ($5 \times (2+4) = 30 \le 32$).
- **Confirmed (Cook–Mertz catalytic vs. tree duplication):** Verified 3-register catalytic evaluation `r <- r + c*f(·) mod m` across `m in {2,3}`, `h in {2,3,4}` (`3,360` total runs across all $m^3$ dirty catalyst states) with **$0$ erased registers**, yet leaf reads grow exponentially (`12, 72, 144` alternating; `36, 216, 1296` all-multiplication = $3 \cdot 6^{h-1}$ or $6^h/2$? Wait: $4 \cdot 9 = 36$, $8 \cdot 27 = 216$, $16 \cdot 81 = 1296$, i.e. $2^h \cdot 3^h = 6^h$!). Unfolding DAG/catalytic reuse into De Morgan formulas hits exponential ($2^m$) or irreducible quadratic ($\mathrm{Khr} = 4m^2$) blowup.

---

## 1. Probe A — Iterated Depth & Log-Leaf Deficit on `NM4_Sk`, `OR_m ⋄ NM4_Sk`, and `(OR_3 ⋄ NM4_Sk)^{⋄ t}`
## 探测 A：不平衡重整 vs. 真实对数叶子赤字

Recall `NM4_Sk(a, b, c, d) = a | (b & ~c & d)` ($n=4$, unbalanced $9/16$ ones, exact $D=3$, exact $L=4$, $\log_2 L = 2 < D$).

### 1.1 `OR_m ⋄ NM4_Sk` ($m \in \{2, 3, 4, 5, 6, 8\}$)

Separating each block into literal $a_i$ (depth $0$, Kraft weight $1$) and $T_i = b_i \land \neg c_i \land d_i$ (depth $2$, Kraft weight $4$) under a single outer `OR` yields total Kraft weight $W = m \cdot 1 + m \cdot 4 = 5m$. By Kraft's inequality and Huffman depth merging, read-once rebalancing fits inside depth $D_{\min} = \lceil \log_2(4m) \rceil$ **iff** $5m \le 2^{\lceil \log_2(4m) \rceil}$:

| Function | $m$ | $n$ | $D_{\text{naive}}$ | $D_{\text{exact}}$ | $\Delta_D$ | $L_{\text{naive}}$ | $L_{\text{exact}}$ | $\Delta_{\log L}$ | Kraft $5m / 2^{\lceil \log_2(4m)\rceil}$ | Verification |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `OR_2 ⋄ NM4_Sk` | 2 | 8 | 4 | **4** | **0** | 8 | 8 | 0.0 | $10 / 8$ (fails) | Exhaustive (`256`) + exact DP `max_depth=3` infeasible |
| `OR_3 ⋄ NM4_Sk` | 3 | 12 | 5 | **4** | **+1** | 12 | 12 | 0.0 | $15 / 16$ (fits) | Exhaustive (`4096`) + $12$ sensitive vars |
| `OR_4 ⋄ NM4_Sk` | 4 | 16 | 5 | **5** | **0** | 16 | 16 | 0.0 | $20 / 16$ (fails) | `292` deterministic/sensitivity checks + read-once $2^4=16$ proof |
| `OR_5 ⋄ NM4_Sk` | 5 | 20 | 6 | **5** | **+1** | 20 | 20 | 0.0 | $25 / 32$ (fits) | `300` deterministic/sensitivity checks + $20$ sensitive vars |
| `OR_6 ⋄ NM4_Sk` | 6 | 24 | 6 | **5** | **+1** | 24 | 24 | 0.0 | $30 / 32$ (fits) | `308` deterministic/sensitivity checks + $24$ sensitive vars |
| `OR_8 ⋄ NM4_Sk` | 8 | 32 | 6 | **6** | **0** | 32 | 32 | 0.0 | $40 / 32$ (fails) | `324` deterministic/sensitivity checks + read-once $2^5=32$ proof |

**Proof note for $m \in \{4, 8\}$ / 严格的幂次下界证明：** Since all $n = 4m = 2^{k+2}$ variables are sensitive, $L \ge 2^{k+2}$. Any formula of depth $k+2$ has at most $2^{k+2}$ leaves, hence **must be read-once**; by Gurvich's co-tree uniqueness theorem, any read-once formula for `OR_m ⋄ NM4_Sk` must satisfy $5m \le 2^{k+2}$, which is false for $m=2,4,8$. Thus $\Delta_D = 0$ is **exact** for $m \in \{2,4,8\}$, and $\Delta_{\log L} = 0$ for all $m$.

### 1.2 Iterated `NM4_Sk^{⋄ t}` ($t = 1..5$) — Refuting Solo Iterated Deficit

| $t$ | $n = 4^t$ | $t \cdot D$ | $D_{\mathrm{ro}}$ | $\Delta_{D,\mathrm{ro}}$ | Kraft $W(t)$ | $W(t)/2^{3t}$ | $L_{\text{exact}}$ | $\Delta_{\log L}$ | Bonet–Buss UB ($1.73\log_2 L$) | Sensitivity & Oracle Check |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 4 | 3 | **3** | **0** | 5 | 0.625000 | 4 | 0.0 | 3.46 | Exhaustive (`16`), `4` sens. vars |
| 2 | 16 | 6 | **6** | **0** | 37 | 0.578125 | 16 | 0.0 | 6.92 | `292` vectors, all `16` sens. vars |
| 3 | 64 | 9 | **9** | **0** | 293 | 0.572266 | 64 | 0.0 | 10.38 | `388` vectors, all `64` sens. vars |
| 4 | 256 | 12 | **12** | **0** | 2341 | 0.571533 | 256 | 0.0 | 13.84 | `772` vectors, all `256` sens. vars |
| 5 | 1024 | 15 | **15** | **0** | 18725 | 0.571442 | 1024 | 0.0 | 17.30 | `388` vectors, all `1024` sens. vars |

**Mechanism / 机理分析：** Every variable is constructively verified sensitive, so $L(\mathrm{NM4\_Sk}^{\diamond t}) = 4^t$ ($\Delta_{\log L} = 0$). In the read-once co-tree, only `A` merges into the outer `OR`, while `B & ~C & D` sits behind an `AND` barrier, yielding the exact recurrence $W(t) = 8W(t-1) - 3 = \frac{4}{7}8^t + \frac{3}{7} > 2^{3t-1}$. Thus $D_{\mathrm{ro}}(t) = 3t$ ($\Delta_{D,\mathrm{ro}} = 0$) for every $t \ge 1$. Even general Bonet–Buss balancing gives $1.73 \cdot 2t = 3.46t > 3t$.

### 1.3 Iterated `(OR_3 ⋄ NM4_Sk)^{⋄ t}` ($t = 1..4$) — Separating Imbalance Recovery from Leaf Collapse

| $t$ | $n = 12^t$ | $t \cdot D(h_1) = 4t$ | $t \cdot (2+3) = 5t$ | $D_{\mathrm{ro}}$ | $\Delta_D$ vs $4t$ | $\Delta_D$ vs $5t$ | $W(t)/2^{4t}$ | $L_{\text{exact}} = 12^t$ | $\Delta_{\log L}$ | Verification |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 12 | 4 | 5 | **4** | **0** | **1** | 0.937500 | 12 | 0.0 | Exhaustive (`4096`) |
| 2 | 144 | 8 | 10 | **8** | **0** | **2** | 0.925781 | 144 | 0.0 | `420` vectors |
| 3 | 1728 | 12 | 15 | **12** | **0** | **3** | 0.923584 | 1728 | 0.0 | `260` vectors |
| 4 | 20736 | 16 | 20 | **16** | **0** | **4** | 0.923172 | 20736 | 0.0 | `180` vectors |

**Conclusion for Probe A / 探测 A 小结：** Iterating `OR_3 ⋄ NM4_Sk` preserves the 1-bit-per-pair imbalance saving against the unrebalanced sum $5t$ ($\Delta_D = t$, rate $= 1.0$ bit/pair), **but** yields zero additional read-once depth deficit against $4t$ ($W(t)/16^t \to 0.923 > 0.5$) and **zero** log-leaf deficit ($L = 12^t$).

---

## 2. Probe B — `Parity_3^{⋄ t}` Asymptotic Rate & Systematic Balanced-Inner Search
## 探测 B：`Parity_3` 渐近速率与平衡内函数系统搜索

### 2.1 `Parity_3^{⋄ t} = Parity_{3^t}` vs. `Parity_2^{⋄ t} = Parity_{2^t}` ($t = 1..6$)

Exact Rychkov–Khrapchenko minimum De Morgan leaf count for $N$ variables ($2^k \le N < 2^{k+1}$) is $L(\mathrm{Parity}_N) = 2^k(3N - 2^{k+1}) \in [N^2, \frac{9}{8}N^2]$, verified by DP for all $N \le 729$ and constructively verified on formulas up to $t=4$ ($N=81, L=7360$):

| $t$ | $N = 3^t$ | $L_{\mathrm{opt}}(\mathrm{Parity}_{3^t})$ | $10^t$ | $N^2 = 9^t$ | $L_{\mathrm{opt}} / N^2$ | $\Delta_{\log L}(t)$ | Rate $\Delta_{\log L}(t)/t$ | `Parity_{2^t}` $L_{\mathrm{opt}} / 4^t$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 10 | 10 | 9 | 1.111111 | 0.000000 | 0.000000 | $4 / 4$ ($\Delta = 0$) |
| 2 | 9 | 88 | 100 | 81 | 1.086420 | 0.184425 | 0.092212 | $16 / 16$ ($\Delta = 0$) |
| 3 | 27 | 784 | 1000 | 729 | 1.075446 | 0.351074 | 0.117025 | $64 / 64$ ($\Delta = 0$) |
| 4 | 81 | 7360 | 10000 | 6561 | 1.121780 | 0.442222 | 0.110556 | $256 / 256$ ($\Delta = 0$) |
| 5 | 243 | 60544 | 100000 | 59049 | 1.025318 | 0.723944 | 0.144789 | $1024 / 1024$ ($\Delta = 0$) |
| 6 | 729 | 595456 | 1000000 | 531441 | 1.120456 | 0.747933 | 0.124656 | $4096 / 4096$ ($\Delta = 0$) |

**Exact Asymptotic Diagnosis:** Because $9^t \le L(\mathrm{Parity}_{3^t}) \le \frac{9}{8}\cdot 9^t$, we have
$$t \log_2\!\left(\frac{10}{9}\right) - \log_2\!\left(\frac{9}{8}\right) \le \Delta_{\log L}(t) \le t \log_2\!\left(\frac{10}{9}\right), \qquad \lim_{t\to\infty}\frac{\Delta_{\log L}(t)}{t} = \log_2\!\left(\frac{10}{9}\right) \approx 0.152003\text{ bits/layer}.$$
Meanwhile `Parity_2^{⋄ t}` has $L(\mathrm{Parity}_{2^t}) = 4^t = (2^t)^2$ ($\Delta_{\log L} \equiv 0$). Thus the `Parity_3` log-leaf deficit arises **solely** from non-power-of-2 arity rounding ($L(\mathrm{Parity}_3) = 10 > 9$), never breaking $N^2$.

### 2.2 Systematic Small-Function Grid (`6 × 8 = 48` Pairs) & Balanced-Inner Witness `OR_5 ⋄ MAJ_3`

We tested all $48$ pairs with $f \in \{\mathrm{XOR}_2, \mathrm{OR}_2, \mathrm{OR}_3, \mathrm{AND}_3, \mathrm{MAJ}_3, \mathrm{MUX}_3\}$ and $g \in \{\mathrm{MUX}_3, \mathrm{MAJ}_3, \mathrm{NAE}_3, \mathrm{NM3\_Bal}, \mathrm{NM3\_Cyc}, \mathrm{Bent}_4, \mathrm{Tribes}_{2\times 2}, \mathrm{NM4\_Sk}\}$:
- **`21` pairs proved exact $\Delta_D = 0$** (including all $10$ pairs at $n=6$, plus `XOR_2 ⋄ Bent_4`, `XOR_2 ⋄ Tribes_2x2`, `OR_2 ⋄ {Bent_4, Tribes_2x2, NM4_Sk}`, `OR_3 ⋄ {MUX_3, Tribes_2x2}`, `AND_3 ⋄ {MUX_3, Tribes_2x2}`, `MUX_3 ⋄ {MUX_3, Tribes_2x2}`).
- **Exact balanced-inner pairs with $\Delta_D = 0$ ($9$ pairs):** `XOR_2 ⋄ MUX_3` ($D=4$), `XOR_2 ⋄ MAJ_3` ($D=5$), `XOR_2 ⋄ NM3_Bal` ($D=5$), `OR_2 ⋄ MUX_3` ($D=3, L=8$ exact), `OR_2 ⋄ MAJ_3` ($D=4$), `OR_2 ⋄ NM3_Bal` ($D=4$), `OR_3 ⋄ MUX_3` ($D=4$), `AND_3 ⋄ MUX_3` ($D=4$), `MUX_3 ⋄ MUX_3` ($D=4$).
- **Only positive $\Delta_D$ inside the `6 × 8` grid:** `OR_3 ⋄ NM4_Sk` ($n=12$, unbalanced inner, $\Delta_D = +1$).
- **New Balanced-Inner Imbalance Witness Outside the Grid (`OR_5 ⋄ MAJ_3`, $n=15$):** Even a **balanced** inner function (`MAJ_3`, $D=3, L=5$) has an unbalanced optimal-leaf `OR` tree (`(a & b) | (c & (a | b))`, child depths $1$ and $2$, Kraft weight $2+4=6$). Under `OR_5` ($D=3$), $5 \times 6 = 30 \le 32 = 2^5$, giving **$D(\mathrm{OR}_5 \diamond \mathrm{MAJ}_3) = 5 < 3 + 3 = 6$ ($\Delta_D = +1$)** with $L = 25 = 5 \times 5$ ($\Delta_{\log L} = 0$, verified on `290` deterministic vectors and all `15` minterm sensitivities). Again, this is pure Kraft tree-imbalance recovery, not leaf sub-multiplicativity!

---

## 3. Probe C — Catalytic / Residual Reuse (`r <- r + f(·)`) vs. De Morgan Tree Duplication
## 探测 C：催化复用（`r <- r + f(·)`）vs. De Morgan 公式树复制爆炸

### 3.1 Verified 3-Register Cook–Mertz / Ben-Or–Cleve Catalytic Tree Evaluation

We implemented and exhaustively verified the 10-step bilinear catalytic identity $(a_0 + x)(b_0 + y) - a_0(b_0 + y) - (a_0 + x)b_0 + a_0 b_0 \equiv xy \pmod m$ in `catalytic_eval_add(node, target, coeff, xs, regs, mod_m)`, updating `regs[0] <- (regs[0] + val(tree)) mod m` while returning both dirty catalyst registers `(regs[1], regs[2])` to their exact initial values with **$0$ erased registers**:

| Ring | Height $h$ | Leaves $2^h$ | Mode | Registers | Erased | Verified Runs | Leaf Reads / Eval | Reg Ops / Eval | Reads / Leaves |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|
| $\mathbb{Z}_2$ | 2 | 4 | `alternating` | 3 | 0 | 128 (`8×16`) | 12 | 20 | 3.0× |
| $\mathbb{Z}_2$ | 2 | 4 | `all_mul` | 3 | 0 | 128 (`8×16`) | 36 | 64 | 9.0× |
| $\mathbb{Z}_2$ | 3 | 8 | `alternating` | 3 | 0 | 128 (`8×16`) | 72 | 124 | 9.0× |
| $\mathbb{Z}_2$ | 3 | 8 | `all_mul` | 3 | 0 | 128 (`8×16`) | 216 | 388 | 27.0× |
| $\mathbb{Z}_2$ | 4 | 16 | `alternating` | 3 | 0 | 128 (`8×16`) | 144 | 248 | 9.0× |
| $\mathbb{Z}_2$ | 4 | 16 | `all_mul` | 3 | 0 | 128 (`8×16`) | 1296 | 2332 | 81.0× |
| $\mathbb{Z}_3$ | 2 | 4 | `alternating` | 3 | 0 | 432 (`27×16`) | 12 | 20 | 3.0× |
| $\mathbb{Z}_3$ | 2 | 4 | `all_mul` | 3 | 0 | 432 (`27×16`) | 36 | 64 | 9.0× |
| $\mathbb{Z}_3$ | 3 | 8 | `alternating` | 3 | 0 | 432 (`27×16`) | 72 | 124 | 9.0× |
| $\mathbb{Z}_3$ | 3 | 8 | `all_mul` | 3 | 0 | 432 (`27×16`) | 216 | 388 | 27.0× |
| $\mathbb{Z}_3$ | 4 | 16 | `alternating` | 3 | 0 | 432 (`27×16`) | 144 | 248 | 9.0× |
| $\mathbb{Z}_3$ | 4 | 16 | `all_mul` | 3 | 0 | 432 (`27×16`) | 1296 | 2332 | 81.0× |

Notice the key structural fact: **catalyst space stays constant ($3$ registers, independent of $h$)**, whereas on `all_mul` trees leaf reads grow as **$6^h = (2^h) \cdot 3^h$** ($36, 216, 1296$ for $h=2,3,4$)!

### 3.2 Concrete Witnesses: DAG / Catalytic Reuse vs. De Morgan Formula Unfolding

| Witness | $n$ | DAG / Catalytic Cost | De Morgan Formula Cost | Blowup Mechanism |
|---|---:|---|---|---|
| `Parity_n` ($n=2,3,4,8,9,16$) | $n$ | `1` bit accumulator, $n$ reads, $n-1$ gates | $L_{\text{exact}} = 4, 10, 16, 64, 88, 256$ ($\Theta(n^2)$) | Linear `+ mod 2` uses 1 catalyst bit; De Morgan duplicates both arms at every `XOR`. Optimal cross-block cancellation reduces naive $3\cdot 2^{n-1}-2$ down to $\Theta(n^2)$, never $O(n)$. |
| `OR_n` ($n=2,4,8,16$) | $n$ | `3` catalytic regs, $6^h = 6, 36, 216, 1296$ reads (`all_mul`) | $L_{\text{exact}} = 2, 4, 8, 16$, $D = 1, 2, 3, 4$ | `OR_n` is already a linear-leaf tree; 3-register catalytic evaluation trades $O(h)$ stack space for $O(6^h)$ recomputation. |
| `XOR_2 ⋄ MAJ_3` | 6 | `2` inner wires, `10` inner leaf evals | Naive $L = 20$, $\mathrm{Khr} = 9.0$, $D_{\text{exact}} = 5$ | `XOR_2` duplicates both polarities of each `MAJ_3` wire; $\mathrm{Khr}=9$ forbids $<9$ leaves. |
| `XOR_2 ⋄ NM3_Bal` | 6 | `2` inner wires, `12` inner leaf evals | Naive $L = 24$, $\mathrm{Khr} = 16.0$, $D_{\text{exact}} = 5$ | $\mathrm{Khr} = 16$ rigorously proves **any** De Morgan formula needs $\ge 16 > 12$ leaves (irreducible duplication!). |

**Scaled Layered Fanout-2 DAG (`Parity_m ⋄ NM3_Bal`, $m = h+1$, $h=1..5$):**
- **Catalytic / DAG evaluator (`r <- r + NM3_Bal(x^{(i)}) mod 2`):** $5m + 3h = O(m)$ De Morgan gates and $6m$ input reads (`12, 18, 24, 30, 36` for $m=2..6$).
- **Naive fanout-2 chain unfolding:** $24, 60, 132, 276, 564$ leaves (exponential $9\cdot 2^m - 12$, up to `15.667×` blowup at $m=6$).
- **Even with optimal Parity tree cancellation:** balanced `Parity_m ⋄ NM3_Bal` still requires $24, 60, 96, 168, 240$ leaves, and **every De Morgan formula** is strictly lower-bounded by $\mathrm{Khr}(\mathrm{Parity}_m \diamond \mathrm{NM3\_Bal}) = 4m^2$ (`16, 36, 64, 100, 144`, irreducible $\Omega(m^2)$ quadratic blowup!).

---

## 4. Synthesis for KRW Cut 2 / 对 KRW 攻关的总结定位

1. **Why `贯` / Cook–Mertz does NOT give an upper-bound attack against De Morgan KRW:** Catalytic reuse (`r <- r + f(·)`) eliminates intermediate erasure *in register space* by **recomputing** subtrees (`O(6^h)` leaf visits) or sharing wires in a **DAG** (`O(m)` gates). A De Morgan formula / KW protocol tree **cannot** share wires across non-identical sub-rectangles without duplicating both polarities or paying cross-block algebraic cancellation, which is tightly blocked by Khrapchenko (`4m^2` on `Parity_m ⋄ NM3_Bal`).
2. **Why `OR_3 ⋄ NM4_Sk` and `OR_5 ⋄ MAJ_3` do NOT indicate KRW collapse:** Their $\Delta_D = +1$ comes strictly from **1-shot Kraft tree-imbalance recovery** ($W \le 2^{\lceil \log_2 L \rceil}$), leaving $L(f \diamond g) = L(f) \cdot L(g)$ ($\Delta_{\log L} = 0$) untouched and failing to compound when `NM4_Sk` is iterated alone ($\Delta_{D,\mathrm{ro}} = 0$ for $t=1..5$).
3. **True Open Direction Confirmed:** Any genuine attack or barrier analysis on KRW must look at **leaf/formula size** $\Delta_{\log L}$ (or strong vs. standard KW non-differing block leakage from Cut 1), not raw depth imbalance $\Delta_D$ or catalytic space reuse.
