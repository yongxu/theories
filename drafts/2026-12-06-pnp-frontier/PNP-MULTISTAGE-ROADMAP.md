# Multi-Stage `P vs NP` & Complexity Frontier Roadmap (Lean 4 + Adversarial Labs)

# 多阶段 `P vs NP` 与复杂度前沿路线图（Lean 4 形式化 + 对抗实验场）

*6 December 2026 · Seeing the Way (`见道`) · Post-Calibration Frontier Program (`KRW1` + `Cut 1–3` + `Six-Wall Charter`)*  
*Governance Anchor:* [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md) · *Empirical & Audit Receipts:* [`MASTER-BOUNDARY-REPORT.md`](../2026-12-06-krw-cuts/MASTER-BOUNDARY-REPORT.md) · [`six-wall-charter-and-calibration.md`](../2026-12-06-krw-cuts/six-wall-charter-and-calibration.md)

> **Epistemic Floor (`AGENTS.md` Rules 1 & 2 · Zero Overclaim / 认知底线):**
> - **What is NOT proved / 尚未证明之边界:** Neither this repository nor any stage below proves $\mathbf{P} \neq \mathbf{NP}$, $\mathbf{P} \not\subseteq \mathbf{NC}^1$, $\mathbf{P} \neq \mathbf{BQP}$, unconditional existence of one-way functions (OWFs), or the full Karchmer–Raz–Wigderson (KRW) conjecture.
> - **Hard Separation of Engineering vs. Open Math / 严格区分「工程形式化」与「开放数学」:**
>   - **Engineering Formalization (`构` / Lean 4):** Turning established, published, or verified conditional complexity architectures (2D physical BGK light-cone corollary, Williams' `CAPP + EasyWitness ⇒ NEXP ⊈ C`, finite $K^t$ symmetry defect, conditional Liu–Pass `Avg-MK^tP ⇒ ¬∃ OWF`) into zero-sorry, axiom-audited Lean 4 theorems atop our existing `CB1`–`CB4` and `BGK1` kernel stack.
>   - **True Open Mathematics (`未解` / Frontier):** Any step requiring new complexity-theoretic breakthroughs (`O1-ST` / `f ⋄ MUX_3` dynamic single-trajectory decoupling, breaking the Locality Barrier in hardness magnification, `FastCAPP` for $\mathbf{TC}^0 / \mathbf{NC}^1 / \mathbf{P}/\mathrm{poly}$, or worst-case-to-average-case reductions for $\mathbf{NP}$ / $\mathrm{MK}^t\mathrm{P}$). Every open-math step carries a **pre-registered Six-Wall kill switch**.

---

## 0. Executive Overview (EN / 中文总览)

Following the 5–6 December `KRW1` convergence, Rule-1 calibration ([`UNIFIED-KRW-FRONTIER-SYNTHESIS.md`](../2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md)), and three adversarial cuts ([`MASTER-BOUNDARY-REPORT.md`](../2026-12-06-krw-cuts/MASTER-BOUNDARY-REPORT.md)), we organize all post-convergence complexity work into **four strictly ordered stages**:

经过 12 月 5–6 日的 `KRW1` 收敛、Rule-1 校准与三轮对抗切片验证（Cut 1–3），本路线图将后续所有 `P vs NP` 及关联复杂度工作严格划分为**四个递进阶段**，并以 **六重壁垒过滤网（Six-Wall Rejection Filter）** 作为不可逾越的准入闸门：

| Stage / 阶段 | Core Target / 核心目标 | Epistemic Status / 性质 | Upstream Anchors / 上游底座 | Six-Wall Gate / 六壁审查 |
|---|---|---|---|---|
| **Stage 1: Immediate Surgical Drop-In**<br>立即可落地的精确增强 | 0-axiom 2D Physical BGK Light-Cone Corollary ($T \ge L/2 = \Omega(L)$ vs. quantum depth $5$) + Six-Wall Charter enforcement | **Engineering Formalization** (`Init`-only Lean 4 + calibrated charter) | `` `BGK1` `` ([closed row](../../_process/BECOMING-WORKBOARD.md)), [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md), [`cut3-meta-six-walls-and-physical-bgk.md`](../2026-12-06-krw-cuts/cut3-meta-six-walls-and-physical-bgk.md) | Calibrated & verified; explicitly blocks false Bekenstein $\Rightarrow \mathbf{P} \neq \mathbf{NP}$ escalation |
| **Stage 2: Williams Architecture in Lean 4**<br>Williams 算法下界框架形式化 | $\mathrm{FastCAPP}(\mathcal{C}) \land \mathrm{EasyWitness}(\mathcal{C}) \land \mathrm{NTimeHierarchy} \implies \mathbf{NEXP} \not\subseteq \mathcal{C}$ | **Engineering Formalization** (conditional on $\mathrm{FastCAPP}(\mathcal{C})$) | `CB1` ([`TimeHierarchyAndBGS.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/TimeHierarchyAndBGS.lean)), `CB4` ([`DescriptionComplexity.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean)) | Clears Walls 1–6 (non-relativizing diagonalization + circuit analysis avoiding Natural Proofs) |
| **Stage 3: Meta-Complexity $K^t$ Highway**<br>资源受限元复杂度主干道 | Finite $K^t$ Symmetry-of-Information Defect, Bounded-Time $\mathrm{MK}^t\mathrm{P}$, and conditional Liu–Pass (`Avg-MK^tP` easy $\Rightarrow$ no OWF) | **Engineering Formalization** (for conditional theorems; **Open Math** for unconditional hardness) | `CB4` ([`NaturalProofsAndMetaFirewall.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/CompositionalDepth/NaturalProofsAndMetaFirewall.lean)), `CB2` ([`COMPUTATIONAL-ARROW.md`](../../theories/becoming/topics/COMPUTATIONAL-ARROW.md)) | Clears Walls 1–6 (stalls explicitly at the 4-link Missing Middle before $\mathbf{P} \neq \mathbf{NP}$) |
| **Stage 4: True Open-Math Frontiers & Kill Switches**<br>真正开放数学前沿与预设止损阀 | `O1-ST` / `f ⋄ MUX_3` ($\mathbf{P} \not\subseteq \mathbf{NC}^1$), Hardness Magnification Locality Barrier, strong `CAPP`, Worst-to-Avg reductions | **True Open Mathematics** (high failure risk; gated before Lean spend) | [`cut1-conditional-product-report.md`](../2026-12-06-krw-cuts/cut1-conditional-product-report.md), [`UNIFIED-KRW-FRONTIER-SYNTHESIS.md`](../2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md) | Governed by **pre-registered Six-Wall & Cut 1–3 kill switches** |

```mermaid
flowchart TD
    S1["Stage 1 (Ready): 0-Axiom 2D Physical BGK Light-Cone (T >= L/2) + Six-Wall Charter"]
    S2["Stage 2 (Lean Eng): Williams Bridge — FastCAPP(C) ^ EasyWitness(C) ^ NTH => NEXP !<= C"]
    S3["Stage 3 (Lean Eng): Meta-Complexity Highway — Finite K^t SOI Defect + MK^tP + Conditional Liu-Pass"]
    S4["Stage 4 (Open Math): O1-ST / f ⋄ MUX_3 + Magnification Locality + Strong CAPP + W2A"]

    CB1["CB1: TimeHierarchyAndBGS + Diagonal"] --> S2
    CB4D["CB4: DescriptionComplexity + NaturalProofsAndMetaFirewall"] --> S2
    CB4D --> S3
    CB2["CB2: ComputationalArrow (CausalAsymmetry + OWF)"] --> S3
    BGK1["BGK1: ClassicalLightCone (Init 0-ax)"] --> S1

    S1 -. "Six-Wall Gate" .-> S2
    S1 -. "Six-Wall Gate" .-> S3
    S2 -. "Needs FastCAPP(TC0 / NC1 / P/poly)" .-> S4
    S3 -. "Needs Worst-to-Avg + Locality Escape" .-> S4
```

---

## 1. Stage 1 — Immediate Surgical Drop-In (立即可落地的精确增强)

### 1.1 0-Axiom 2D Physical BGK Light-Cone Corollary (`Init`-Only)

- **Class / 性质:** **Pure Engineering Formalization** (blueprint already verified in [`cut3-meta-six-walls-and-physical-bgk.md`](../2026-12-06-krw-cuts/cut3-meta-six-walls-and-physical-bgk.md) §3.3 and [`cut3_meta_and_walls_probe.py`](../../experiments/krw-frontier-lab/cut3_meta_and_walls_probe.py)).
- **Mathematical Core / 数学核心:**
  1. On a 2D nearest-neighbor lattice ($\mathrm{Site} := \mathbb{Z} \times \mathbb{Z}$, Manhattan step-1 neighborhood $d_1(p, q) \le 1$ per physical tick), the backward light cone at time $T$ satisfies $|B_1(T)| = 2T^2 + 2T + 1$ (verified by lattice enumeration for $T \in [0, 20]$).
  2. For three Mermin–GHZ sites $a, b, c$ pairwise separated by $\mathrm{sep} \ge L - 1$, whenever $2T < \mathrm{sep}$ ($T \le \lfloor (L-2)/2 \rfloor$), the backward light cones are pairwise disjoint (`disjoint_light_cones_of_sep` via `manhattan_triangle`), collapsing any classical local simulator to three independent tables $(y_A, y_B, y_C) : \mathrm{Bool} \to \mathrm{Bool}$.
  3. Exhaustive case split over the $2^6 = 64$ local deterministic tables proves `mermin_ghz_classical_impossibility` (`merminWinsAll4 yA yB yC = false`, probabilistic ceiling $3/4 = 0.75$).
  4. **Physical-Time Corollary (`bgk_physical_time_lower_bound`):** Winning all 4 Mermin–GHZ parity challenges forces $\mathrm{sep} \le 2T$, i.e. **$T \ge L/2 = \Omega(L)$**, upgrading [`BGK1`](../../_process/BECOMING-WORKBOARD.md)'s abstract $\mathbf{NC}^0$ circuit-depth bound $\Omega(\log L)$ to linear physical wall-clock time $\Omega(L)$ against quantum depth $5$ (`1.000` win rate, `12.8x` physical time gap at $L=128$).
- **Exact Lean 4 Target:** Drop directly into `QuantumShallowAdvantage.ClassicalLightCone` (after `BGK1` merges) using `Init`-only integers (`0` axioms `[]`, zero Mathlib imports).
- **Honesty Boundary (Wall 2 / No False Escalation):** Per [`cut3-meta-six-walls-and-physical-bgk.md`](../2026-12-06-krw-cuts/cut3-meta-six-walls-and-physical-bgk.md) §3.2, 2D light-cone $\Omega(L)$ and 3D/Bekenstein packing bounds ($R_{\text{vol}} = \Omega(2^{n/3})$, $R_{\text{Bek}} = \Omega(2^{n/2})$) prohibit $O(1)$-time $2^n$-gate brute-force hardware, **never** $\mathrm{poly}(n)$-step 1D Turing machines solving `SAT` (which satisfy Bekenstein effortlessly at $O(n^k)$ cells).

### 1.2 Six-Wall Charter Enforcement (Already Calibrated)

- [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md) §4 now enforces **all six rejection walls** before any new Lean track opens:
  1. **Wall 1 — Relativization (Baker–Gill–Solovay 1975)** (`TimeHierarchyAndBGS`, `Kernel.Diagonal`)
  2. **Wall 2 — Easy-Control Mirror** (`3-XOR`, `2-SAT`, `1-in-3` $\neq$ Mal'tsev, bipartite matching, Bekenstein vs. 1D TM)
  3. **Wall 3 — Natural Proofs (Razborov–Rudich 1997)** (`NaturalProofsAndMetaFirewall`)
  4. **Wall 4 — Algebrization & Cancellation (Aaronson–Wigderson 2009; Bürgisser 2000; Grenet 2011)** (`ALGEBRAIC-CANCELLATION.md`)
  5. **Wall 5 — Convexity & Single-Phase Leaf-Sum Barrier (Hrubeš–Jukna–Kulikov–Pudlák 2010; `KRW1` `O1`–`O6`, `SC4`)**
  6. **Wall 6 — Cook–Mertz Catalytic Reuse Mirror (Cook–Mertz STOC 2024; `Cut 2`)**

---

## 2. Stage 2 — Williams Architecture in Lean 4 (Williams 算法下界框架形式化)

### 2.1 Target Meta-Theorem (Pure Engineering Formalization)

Formalize Ryan Williams' (2011/2014) algorithmic-method separation bridge inside a dedicated Lean 4 package (`WilliamsBridge`, importing `ComplexityBarriers.TimeHierarchyAndBGS` and `Becoming.DescriptionComplexity`):

$$\mathrm{FastCAPP}(\mathcal{C}) \;\land\; \mathrm{EasyWitness}(\mathcal{C}) \;\land\; \mathrm{NTimeHierarchy} \;\implies\; \mathbf{NEXP} \not\subseteq \mathcal{C}.$$

- **In plain terms / 核心机制:** Suppose every language in $\mathbf{NTIME}(2^n)$ has $\mathcal{C}$-circuits (contrary to $\mathbf{NEXP} \not\subseteq \mathcal{C}$). Combining the **Easy-Witness Lemma** (which compresses $\mathbf{NTIME}(2^n)$ witnesses to $\mathcal{C}$-circuits under $\mathbf{NEXP} \subseteq \mathcal{C}$, or via Meyer–Karp–Lipton collapse if $\mathbf{NEXP} \subseteq \mathbf{P}/\mathrm{poly}$) with a **non-trivial $\mathrm{FastCAPP}(\mathcal{C})$** algorithm (estimating a $\mathcal{C}$-circuit's acceptance probability within $\pm 1/6$ in time $2^n / n^{\omega(1)}$) yields a nondeterministic $2^n / n^{\omega(1)}$-time simulation of arbitrary $\mathbf{NTIME}(2^n)$ computations—contradicting `NTimeHierarchy`.

### 2.2 Modular Lean 4 Decomposition Atop `CB1` + `CB4`

| Sub-module | Lean 4 Specification & Upstream Anchor | Engineering vs. Open Math |
|---|---|---|
| **`2A. NTimeHierarchy`** | Extend `ComplexityBarriers.TimeHierarchyAndBGS` from deterministic clocked `InP` / `InEXP` (`P ⊊ EXP` already proved) to nondeterministic bit-stack witnesses (`InNTIME t`), proving $\mathbf{NTIME}(2^n / f(n)) \subsetneq \mathbf{NTIME}(2^n)$ via lazy diagonalization / translational padding (Žák 1983). | **Engineering Formalization** (standard diagonalization + bit-stack universal loader). |
| **`2B. SuccinctCircuitWitness`** | Connect `Becoming.DescriptionComplexity` (`size`, `Universal`, `word'`) to circuit descriptions of truth tables of length $2^n$ representing $\mathbf{NTIME}(2^n)$ witnesses: formalize $\mathrm{EasyWitness}(\mathcal{C})$ (Impagliazzo–Kabanets–Wigderson 2002 / Williams 2013: if $\mathbf{NEXP} \subseteq \mathcal{C}$, every verifier's witnesses admit succinct $\mathcal{C}$-circuit encodings). | **Engineering Formalization** (relies on standard Karp–Lipton / IKW collapse argument inside bit-stack clocked machines). |
| **`2C. AbstractCAPPBridge`** | Define `FastCAPP C δ` as a clocked `Machine` estimating $\Pr_x[C(x) = 1]$ within $\pm \delta$ in $o(2^n)$ steps for circuits $C \in \mathcal{C}$ of size $\mathrm{poly}(n)$. Prove the master implication `FastCAPP C → EasyWitness C → NTimeHierarchy → ¬ NEXPSubset C` as a clean theorem parameterized over `C` and `FastCAPP C`. | **Engineering Formalization** (universal conditional bridge). |
| **`2D. Concrete Instantiation (`ACC^0` vs. `TC^0`)`** | Instantiate `C = ACC^0` by supplying the concrete polynomial-method $\mathrm{FastCAPP}(\mathbf{ACC}^0)$ solver (Beigel–Tarui / Williams 2011) to obtain a complete machine-checked $\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$ theorem; keep $\mathcal{C} \in \{\mathbf{TC}^0, \mathbf{NC}^1, \mathbf{P}/\mathrm{poly}\}$ cleanly parameterized as an **open hypothesis**. | `ACC^0` = **Heavy Engineering**; $\mathbf{TC}^0 / \mathbf{NC}^1 / \mathbf{P}/\mathrm{poly}$ = **Open Math** (Stage 4). |

### 2.3 Why Williams Clears All Six Charter Walls

- **Wall 1 (BGS):** Fails to relativize because `EasyWitness` / `FastCAPP` inspect explicit gate/circuit syntax (`DescriptionComplexity` code of `C`), not an arbitrary black-box oracle.
- **Wall 2 (Easy Controls):** Does not assign false hardness to `3-XOR` or `2-SAT`; targets $\mathbf{NEXP}$ against circuit classes $\mathcal{C}$ where explicit $\mathrm{FastCAPP}$ succeeds.
- **Wall 3 (Natural Proofs):** Avoids Razborov–Rudich because the lower bound uses an *algorithm* (`FastCAPP`) operating on small circuits of size $\mathrm{poly}(n)$ rather than a large $2^{-O(n)}$-dense property of random truth tables.
- **Wall 4 (Algebrization):** Non-algebrizing (Williams 2011 uses local gate-by-gate nondeterministic guessing + PCP/arithmetization only on the concrete circuit class, breaking algebraic oracle extensions).
- **Walls 5 & 6 (HJKP Convexity & Cook–Mertz Catalytic Reuse):** Operates on uniform $\mathbf{NTIME}$ vs. circuit size via algorithmic diagonalization, not convex KW leaf-sums or clean-space pebbling.

---

## 3. Stage 3 — Meta-Complexity $K^t$ Highway in Lean 4 (资源受限元复杂度主干道)

### 3.1 Motivation & Where `CB4` + `CB2` Currently Stop

[`cut3-meta-six-walls-and-physical-bgk.md`](../2026-12-06-krw-cuts/cut3-meta-six-walls-and-physical-bgk.md) §1 (Probe A) verified that all five bijection families (`identity`, `gf2_linear`, `feistel_1r`, `feistel_4r`, `feistel_8r`) have **exact zero Shannon asymmetry** ($H(f(X)\mid X) = H(X\mid f(X)) = 0$), whereas equal-fuel `boundedInverse` ($\Delta = 4$ bits) drops to $16/4096$ (`0.003906`) on `feistel_8r` ($n=12$), witnessing `no_fast_inverter_forces_kt_asymmetry`. At the same time, Probe A pinpointed the **four-link Missing Middle** separating `CB4` + `CB2` from $\mathbf{P} \neq \mathbf{NP}$:

1. **Link 1:** Abstract `Kernel.Diagonal` / `DescriptionComplexity` $\longrightarrow$ uniform polynomial-clocked Turing/bit-stack machines (`PolyClock`).
2. **Link 2:** $2^\Delta$ blind seed enumeration (`boundedInverse`) $\longrightarrow$ $\mathbf{P}^{\mathbf{NP}}$ adaptive prefix search (Cook–Levin).
3. **Link 3:** Single-witness gap (`no_fast_inverter_forces_kt_asymmetry`) $\longrightarrow$ **Liu–Pass (2020/2021)** equivalence $\mathrm{OWF} \iff \mathrm{Avg}\text{-}\mathrm{MK}^t\mathrm{P}$ hardness.
4. **Link 4:** $\mathrm{Avg}\text{-}\mathrm{MK}^t\mathrm{P}$ / $\mathrm{OWF}$ $\longrightarrow$ worst-case $\mathbf{P} \neq \mathbf{NP}$ (worst-case-to-average-case reduction, facing Bogdanov–Trevisan 2006).

**Stage 3 closes Links 1, 2, and the conditional formalization of Link 3 in Lean 4**, leaving Link 4 and unconditional hardness honestly in Stage 4.

### 3.2 Concrete Stage 3 Lean 4 Targets

1. **Uniform Bounded-Time $\mathrm{MK}^t\mathrm{P}$ (`DescriptionComplexity` $\times$ `TimeHierarchyAndBGS`):**
   - Replace the abstract `FuelMonotone` decoder in [`DescriptionComplexity.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DescriptionComplexity.lean) with the concrete clocked bit-stack universal machine from [`TimeHierarchyAndBGS.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/TimeHierarchyAndBGS.lean) using self-delimiting pairing `word'` / `word''`.
   - Define $K^t(x) := \min \{ |d| : U(d) \text{ halts within } t(|x|) \text{ steps and outputs } x \}$ and the decision problem $\mathrm{MK}^t\mathrm{P} = \{(x, s) : K^t(x) \le s\}$ for polynomial time bounds $t(n) = n^c$.
   - Verify non-vacuity and counting incompressibility (`kt_counting_incompressible`) for the concrete clocked universal machine, plus **Probe A control**: prove explicitly that `gf2_linear` has `max_single_bit_mi = 0` yet is in $\mathbf{P}$ via $\mathbb{F}_2$ Gaussian elimination (confirming single-bit MI $\neq$ $K^t$-hardness).

2. **Finite $K^t$ Symmetry-of-Information Defect (资源受限对称信息缺陷):**
   - In unbounded Kolmogorov complexity, $K(x, y) = K(x) + K(y \mid x) \pm O(\log |xy|)$ holds unconditionally. Under bounded time $t$, **computational asymmetry creates a Symmetry-of-Information (SOI) defect**:
     $$\Delta_{\mathrm{SOI}}^{t, t'}(x, y) \;:=\; K^t(x) + K^{t'}(y \mid x) - K^{t_0}(x, y).$$
   - **Theorem to formalize (Engineering):** For a polynomial-time computable bijection $f$ (`CausalForwardMap` in `CB2`), $K^{t_0}(x, f(x)) \le K^t(x) + O(1)$ and $K^{t'}(f(x) \mid x) = O(1)$, so $\Delta_{\mathrm{SOI}}$ is small in the forward direction; **conversely**, if reverse SOI holds uniformly at polynomial time $t'$ for $y = f(x)$ (giving small $K^{t'}(x \mid f(x))$ whenever $K^t(x) \le |x| - \omega(\log n)$ or on average), it breaks average-case one-wayness (`AverageCaseOneWay` in `CB2` [`COMPUTATIONAL-ARROW.md`](../../theories/becoming/topics/COMPUTATIONAL-ARROW.md)).
   - Bridge cleanly to Hirahara's symmetry-of-information / meta-complexity paradigm: if $\mathbf{P} = \mathbf{NP}$ (or even $\mathrm{MK}^t\mathrm{P} \in \mathbf{P}$ / $\mathbf{HeurBPP}$), conditional prefix search collapses the $K^t$ SOI defect to $O(\log n)$ (connecting Link 2 to `DecisionCollapse PF` in `CB2`).

3. **Conditional Liu–Pass (2020) Theorem in Lean 4 (`Avg-MK^tP` Easy $\implies$ No OWF):**
   - Formalize the **downward direction** (and, with an explicit universal-hitting-set / entropy-smoothing lemma, the full equivalence) of Liu–Pass (FOCS 2020):
     $$\text{If } \mathrm{MK}^t\mathrm{P} \in \mathbf{AvgP} \text{ (or } \mathbf{HeurBPP}\text{) for a sufficiently large polynomial } t(n), \text{ then no polynomial-time OWF exists.}$$
   - **Proof engineering plan atop `CB2` + `CB4`:**
     - Given any candidate polynomial-time `CausalForwardMap` $f : \{0,1\}^n \to \{0,1\}^m$, construct the length-preserving / entropy-regularized auxiliary map $g(x, i, h) = (f(x)_{1..}, h(x))$ whose output has noticeably depressed $K^t$-complexity on planted outputs vs. random strings.
     - Use the `Avg-MK^tP` solver to distinguish $(f(x), \dots)$ from uniform and (via Goldreich–Levin / conditional-entropy estimation or Liu–Pass's direct prefix/sampling inversion from an `Avg-MK^tP` oracle) contradict `AverageCaseOneWay` in `CB2`.
   - **Honest Boundary:** Formalizing `Avg-MK^tP ∈ HeurP ⇒ ¬∃ OWF` (conditional on the polynomial time parameters $t(n) \ge n^c$) is **Engineering Formalization** of an established theorem (Liu–Pass 2020). Proving `Avg-MK^tP ∉ P` unconditionally, or deriving $\mathbf{P} \neq \mathbf{NP}$ from $\mathrm{OWF}$ (Link 4), remains **True Open Mathematics** (Stage 4).

---

## 4. Stage 4 — True Open-Math Frontiers & Pre-Registered Six-Wall Kill Switches

> **Warning (`AGENTS.md` Rule 1):** Everything in Stage 4 is **unproved open mathematics**. No Lean module may be opened for any Stage 4 sub-problem until a concrete new lemma clears the pre-registered **Six-Wall & Empirical Kill Switches** in §4.5.

### 4.1 Frontier A — Dynamic Single-Trajectory `O1-ST` / `f ⋄ MUX_3` ($\mathbf{P} \not\subseteq \mathbf{NC}^1$)

- **Exact State After Cut 1 ([`cut1-conditional-product-report.md`](../2026-12-06-krw-cuts/cut1-conditional-product-report.md)):**
  - Conditioning on $D_{\mathrm{full}} = (a, b, z_{\mathrm{eq}})$ on $S_{\mathrm{coupled}}$ forces exact $I(X; Y \mid D, v) = 0.0$ across all nodes and eliminates $100\%$ of false-block leaves (`0` vs. `50%` on `Parity_3 ⋄ Parity_3` depth-6 `Parity_4` leaf).
  - **Yet fixed-$D$ Ville conditioning is KILLED on `XOR_2 ⋄ MAJ_3 (M_eq)`:** per-$D$ min-entropy drift hits `2.0000 > 1` bit at Step 0 (`50%` branch disagreement), kills `8/16` $D$-strata at Step 1, and hits `1.584963 > 1` bit at Step 3; meanwhile the Ville mean $M_t = 2^t Z_t$ stays non-decreasing only by dumping `2.081704` bits into $D_{\mathrm{KL}}(w_t \| w_0)$ (`SC6`'s $H(D)$ budget), capping the leaf lower bound at `14.2222 <= 40` (and `48.0 <= 88` on `Parity_3 ⋄ Parity_3`).
  - **Exact `f ⋄ MUX_3` baseline:** `XOR_2 ⋄ MUX_3` has exact $D_{\mathrm{std}} = D_{\mathrm{strong}} = 4$ ($\Delta = 0$, `0` false-block leaves on optimal 16-leaf protocol), while `M_eq^{MUX}` reproduces the identical per-$D$ death (`step0 max_D = 2.0`, `step3 max_D = 1.584963`).
- **What True Open Math Is Required Here:**
  1. Either a **dynamic side-block re-randomization / resampling rule** along the single trajectory that prevents $w_t(D)$ from concentrating its `D_KL` budget into outer $(a, b)$ leakage, OR a **direct outer-hardness / non-convex two-stage formal complexity measure switch** (cf. CKM STACS 2025) that bypasses fixed-$D$ product conditioning; AND
  2. Proving a **2-step random composition** log-leaf surplus $\log_2 L(g_1 \diamond g_2) \ge (1 + \gamma)k - O(\log k)$ ($\gamma > 0$) to break the explicit 1-random-layer $\frac{4}{27} N^3$ ceiling (`Target A`) toward $\mathbf{P} \not\subseteq \mathbf{NC}^1$.
  3. **Wall 6 Ceiling:** Even a full proof of `O1-ST_iter` gives $\mathbf{P} \not\subseteq \mathbf{NC}^1$ (formulas/trees), **never** $\mathbf{L} \neq \mathbf{P}$ or $\mathbf{P} \neq \mathbf{NP}$ without a separate non-catalyticity barrier theorem.

### 4.2 Frontier B — Locality Barrier in Hardness Magnification (Hirahara / CHOPRS)

- **Why It Matters:** Hardness magnification theorems (Oliveira–Santhanam 2018; Chen–Jin–Williams; Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam / CHOPRS 2020) show that seemingly modest circuit lower bounds (e.g., $\mathrm{MK}^t\mathrm{P}[n^\varepsilon] \notin \mathrm{SIZE}[n^{1+\delta}]$) would imply breakthrough separations like $\mathbf{NP} \not\subseteq \mathbf{P}/\mathrm{poly}$ or $\mathbf{NC}^1$.
- **The Exact Open Barrier (CHOPRS 2020 / Hirahara):** Existing weak lower-bound techniques (random restrictions, multi-switching lemmas, low-degree polynomial approximation) satisfy a **locality property**: they remain valid when the circuit is augmented with arbitrary small fan-in oracles (`AC^0[⊕]`, local sub-circuits) where the magnified problem actually **does** admit small circuits—blocking the naive combination of magnification + weak lower bounds right at the $\mathrm{MK}^t\mathrm{P}$ threshold.
- **Role in Our Program:** Before attempting any Lean formalization of hardness magnification toward $\mathbf{NP} \not\subseteq \mathbf{P}/\mathrm{poly}$, any candidate weak lower bound for $\mathrm{MK}^t\mathrm{P}$ must demonstrate **non-locality** (failing under the local-oracle models of CHOPRS 2020) in addition to clearing Charter Walls 1–6.

### 4.3 Frontier C — `FastCAPP` for Stronger Circuit Classes ($\mathbf{TC}^0$, $\mathbf{NC}^1$, $\mathbf{P}/\mathrm{poly}$)

- **Bottleneck of Stage 2:** Stage 2's Williams bridge compiles cleanly for any class $\mathcal{C}$ equipped with `FastCAPP(C)`. Currently, unconditional `FastCAPP(C)` is known for $\mathbf{ACC}^0$ (and $\mathbf{ACC}^0 \circ \mathbf{THR}$, Williams 2014/2018), **not** for $\mathbf{TC}^0$, $\mathbf{NC}^1$, or $\mathbf{P}/\mathrm{poly}$.
- **Exact Open Threshold:** Beating $2^n / n^{\omega(1)}$ satisfiability or acceptance-probability estimation for $\mathbf{TC}^0$ circuits of super-linear size $n^{1+\varepsilon}$ (or depth-2 threshold circuits) is a deep open algorithmic problem; without it, Stage 2 stops at $\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$-style separations.

### 4.4 Frontier D — Worst-Case-to-Average-Case Reductions for $\mathrm{MK}^t\mathrm{P}$ / $\mathbf{NP}$

- **Bottleneck of Stage 3 (Link 4):** Even if Stage 3 proves `Avg-MK^tP ∈ P ⇒ ¬∃ OWF` and someone later proved `¬∃ OWF ⇒ ...` or `Avg-MK^tP ∉ P`, bridging **average-case** hardness of $\mathrm{MK}^t\mathrm{P}$ (or $\mathrm{OWF}$) to **worst-case** $\mathbf{P} \neq \mathbf{NP}$ runs directly into **Bogdanov–Trevisan (2006)**: non-adaptive worst-case-to-average-case reductions from an $\mathbf{NP}$-hard problem to $\mathbf{NP}$ collapse $\mathbf{PH}$ to $\Sigma_3^p$.
- **Exact Open Threshold:** Any candidate reduction from worst-case $\mathbf{SAT}$ / $\mathbf{NP}$ to $\mathrm{Avg}\text{-}\mathrm{MK}^t\mathrm{P}$ must either be **inherently adaptive / non-black-box** (cf. Hirahara 2018/2021 meta-complexity worst-case-to-average-case reductions for *search/distributional* $\mathbf{NP}$ or $\mathrm{Gap}\text{-}\mathrm{MK}^t\mathrm{P}$ under restricted parameters) or derive a new structural collapse bypass.

---

### 4.5 Pre-Registered Six-Wall & Empirical Kill Switches (预设止损与证伪阀)

Before opening **any** new Lean file in Stage 4 (or advancing Stage 2/3 claims beyond conditional statements), the candidate lemma **MUST** pass a deterministic `-O`-safe adversarial script testing all 8 kill switches below:

| Kill Switch ID | Barrier / Control Tested | Exact Failure Trigger (Immediate Abort) | Verified Anchor / Baseline |
|---|---|---|---|
| **KS-1 (Wall 1 · BGS)** | Relativization | Statement/proof remains valid verbatim when `Oracle` is swapped for `recursiveOracle` ($\mathbf{P}^A = \mathbf{NP}^A$). | `TimeHierarchyAndBGS`, `Cut 3` Probe B |
| **KS-2 (Wall 2 · Easy Controls)** | Tractable Algebraic / Monotone Controls | Obstruction triggers on `3-XOR` ($\mathbb{F}_2$), `2-SAT`, `gf2_linear` (`max_single_bit_mi = 0`), `1-in-3` (`support_exchange` $\neq$ Mal'tsev), or Bekenstein vs. $\mathrm{poly}(n)$ 1D TM. | `Cut 3` Probes A–C, Charter §2 & §4.2 |
| **KS-3 (Wall 3 · Natural Proofs)** | Razborov–Rudich Density/Constructivity | Truth-table distinguisher is both $\mathbf{P}/\mathrm{poly}$-constructive and $\ge 2^{-O(n)}$ dense (`chainDistinguisher` `0.746094`; `Khrap >= 4` `18.75%`). | `NaturalProofsAndMetaFirewall`, `Cut 3` Probe B |
| **KS-4 (Wall 4 · Algebrization / Cancellation)** | Low-degree algebraic extension / `Det` vs `Perm` | Argument relies on multilinear/low-degree oracle extension or conflates $\mathbf{VP} \neq \mathbf{VNP}$ with $\mathbf{P} \neq \mathbf{NP}$ (`grenetMatrix3` $7\times 7$ escape). | `ALGEBRAIC-CANCELLATION.md`, `Cut 3` Probe B |
| **KS-5 (Wall 5 · HJKP Convexity)** | Sub-additive convex / uniform-fiber / `H2` spectral | Formula/KW bound is convex or uniform-fiber-mass (capped at $2N$ or $N^2$ on `Parity_3` `10 > 9` / `Parity_3 ⋄ Parity_3` `>= 82 > 81` / `R_sh`). | Charter §4.5, `Cut 3` Probe B, `KRW1` `O1`–`O6` |
| **KS-6 (Wall 6 · Cook–Mertz Catalytic)** | Clean-space / DAG / pebbling register assumption | Space, BP, or DAG bound fails on `CatalyticTreeEvaluator` (`0` extra clean $\mathbb{Z}_7$ bits at $h=2..4$, `100%` restoration) or extrapolates tree bounds to DAGs without a non-catalyticity proof. | Charter §4.6, `Cut 2`, `Cut 3` Probe B |
| **KS-7 (Cut 1 · `M_eq` & `Parity_3 ⋄ Parity_3`)** | Dynamic KRW `O1-ST` soundness & drift | Any `O1-ST` progress bound either exceeds `88` on `Parity_3 ⋄ Parity_3` (`Parity_5 ⊕ Parity_4`) OR collapses per-stratum drift $> 1$ bit / dumps $> \log_2 m$ into `D_KL` on `XOR_2 ⋄ MAJ_3 (M_eq)` / `M_eq^{MUX}`. | [`cut1-conditional-product-report.md`](../2026-12-06-krw-cuts/cut1-conditional-product-report.md) |
| **KS-8 (Cut 2 · Log-Leaf Deficit)** | Iterated composition deficit | Any claim of super-linear iterated depth/leaf savings fails to beat $\Delta_{\log L} = 0$ on `OR_3 ⋄ NM4_Sk`, `OR_5 ⋄ MAJ_3` (pure Kraft imbalance), and `NM4_Sk^{⋄ t}` (`L = 4^t`). | [`MASTER-BOUNDARY-REPORT.md`](../2026-12-06-krw-cuts/MASTER-BOUNDARY-REPORT.md) Cut 2 |

---

## 5. Summary Action Queue (执行优先级)

1. **Now (Zero Open-Math Risk):** Integrate Stage 1's 0-axiom 2D Physical BGK Light-Cone Corollary onto `BGK1` after convergence; keep Six-Wall Charter active as mandatory gate.
2. **Next (`WilliamsBridge` · Stage 2):** Formalize `NTimeHierarchy`, `EasyWitness`, and `FastCAPP(C) ⇒ NEXP ⊈ C` atop `CB1` + `CB4` (instantiating `ACC^0` cleanly while parameterizing stronger $\mathcal{C}$).
3. **Parallel (`MetaComplexityKt` · Stage 3):** Formalize clocked `MK^tP`, Finite $K^t$ Symmetry-of-Information Defect, and conditional `Liu–Pass (2020): Avg-MK^tP ∈ HeurP ⇒ ¬∃ OWF` atop `CB4` + `CB2`.
4. **Gated Research Only (Stage 4):** Any work on `O1-ST` / `f ⋄ MUX_3`, Magnification Locality, `FastCAPP(TC^0/NC^1)`, or Worst-to-Avg reductions stays in Python `-O` falsification labs until it clears **all 8 pre-registered kill switches (`KS-1`..`KS-8`)**.
