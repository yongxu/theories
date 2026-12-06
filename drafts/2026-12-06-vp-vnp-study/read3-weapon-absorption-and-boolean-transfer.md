# Weapon Extraction, Boolean Stress Controls, and `Seeing the Way` Absorption Blueprint (`VNP-Read-3`)

*6 December 2026 · `VNP-Read-3` under Row `VNP1` · `Seeing the Way (见道)` · `EXACT_LEAN=0` (Zero Lean invocations; pure stdlib `-B -O` executable verification)*

> **Epistemic Hygiene & Six-Wall Boundary (`AGENTS.md` Rules 1 & 2 · [Complexity Boundary Charter](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md)):**
> - **Status tags:** **`[External Lean]`** = proved in the cached November 2026 `anthropic/` or `openai/` Lean 4 / LaTeX sources read-only (this session ran zero Lean checks on them); **`[Repo Lean]`** = present in this repository's Lean files read in this session; **`[Verified Numerical Result]`** = computed live by [`tensor_price_boolean_transfer_lab.py`](../../experiments/vp-vnp-weapon-lab/tensor_price_boolean_transfer_lab.py) and checked by [`test_vnp_weapon_lab.py`](../../experiments/vp-vnp-weapon-lab/test_vnp_weapon_lab.py) (`python3 -B -O`, pure stdlib, zero bare `assert`s, `7/7` tests passing); **`[Dead-End / Wall]`** = explicit mathematical failure mode; **`[Blueprint]`** = proposed architectural transfer (uncompiled).
> - **Dead-End Guardrail (Wall 4 Explicit):** Neither the November 2026 `VP ≠ VNP` theorems nor anything in this study implies $\mathbf{P} \neq \mathbf{NP}$, $\mathbf{NP} \not\subseteq \mathbf{TC}^0$, or super-quadratic De Morgan formula bounds. We explicitly reject any direct `VP ≠ VNP ⇒ P ≠ NP` reduction and document the exact algebraic-to-Boolean breakage points below.

---

## 1. The Three Sharpest Transferable Weapons from Nov 2026 `VP ≠ VNP`

Reading Anthropic's Lean formalization (`Paper/{Prices,Curvature,Alternative,Flat,Tower,Universal,Circuit,Scales}.lean`, `anthropic-paper.txt`) alongside OpenAI's tensor geometry and lower-bound corpus (`openai-SpectralFlatLaw.lean`, `euclidean-tex/{intro,prices,ew,curvature,protocol,width,compressor,diagonal}.tex`, `hc-perm-tex/{intro,border}.tex`) reveals **three genuinely transferable structural weapons**—plus **the exact boundary** where each survives or fails on Boolean complexity and `Seeing the Way`:

| Weapon | Anthropic Anchor (`[External Lean]`) | OpenAI Anchor (`[External Lean]` / TeX) | Boolean Frontier Target & Verdict |
|---|---|---|---|
| **A. `Flat ∨ Contracting` Structural Dichotomy** | `Paper.Alternative.thm_alt`: `Flat K ∨ Contracting K`; `Flat` $\implies$ `prop_flat_lower` ($\ge 2^{\ell k^{3/2}/6}$); `Contracting` $\implies$ `scales_setting` + `lem_circuit` (`HasAcc`) + `thm_noacc` ($V = 1 + V$) | `hc-perm-tex/intro.tex`: *Admits ports* (nonlinear Poincaré expansion $\implies 2^{N^\varepsilon}$ via compressor + diagonalization) vs. *No ports* ($\exp(\Omega(\log^2 N / (\log\log N)^2))$ via bad placement) | **Maps directly onto `PNP3 × PNP2`:** `PNP3` split-half rank (`Wall 1B/1C`) vs. `PNP2` `pK^t` compression / accelerator diagonalization (`GAP_2`), **blocked** on Boolean circuits by Wall 4 (`⟨x_i^2 - x_i⟩`, `THR`) & Wall 2B (`P = NP` padding). |
| **B. `CAT(0)` Wire-Price, Exterior CAR & Euclidean Mean-Width** | `Paper.Prices.def_price`, `Paper.Curvature.prop_space`, `Paper.Prices.lem_hubs`, `Paper.Flat.prop_flat_lower_lengths` ($N - k/12$ hub saving) | `openai-SpectralFlatLaw.lean` (`flatDiagonalLaw_chart`, `JointlyConvexDiagonal`); `prices.tex` exterior CAR ($D_j L_i + L_i D_j = \delta_{ij} I$ over $\mathbb{Z}$); `ew.tex` `lem:submod` ($\delta(A\cup B)+\delta(A\cap B)\le\delta(A)+\delta(B)$), `thm:flatlaw` ($\delta(T) = \tfrac{1}{2}\operatorname{per}(T)$) | **Transfers cleanly to `Seeing the Way` (`CrossScaleUnification` / `OperationalSpace`):** generalizes 2-party cut/window DPI (`BGK1`, `WKST1`, `ConditioningLedger`) to **multi-party non-tree network cuts** (`fig:triangle` $P/2$ vs. $P$), while failing on Boolean KW (`J = rank 1`) and `OGP1` (forbidden band blocks CAT(0) midpoints). |
| **C. Catalytic Wire Replay + Error-Gap Diagonalization** | `Paper.Tower.prop_tower` ($\mathrm{SL}_2$ Cayley tower), `Paper.Universal.prop_universal`, `Paper.Circuit.lem_circuit` | `euclidean-tex/protocol.tex` (`thm:protocol` Bregman altimeter eq. `eq:protocol-activation`), `width.tex` (`lem:tag-amplification`), `diagonal.tex` ($Z(a) = \widehat{Z}(a) + I$), `border.tex` (Cartier residue) | **Sharp contrast with Wall 6 (`Cook–Mertz`):** OpenAI *uses* borrowed catalyst wires on the **simulator/upper-bound** side via field subtraction $Z - \widehat{Z} = I$; De Morgan / KW trees forbid algebraic subtraction and stall at the `88`-leaf `Parity_3 ⋄ Parity_3` false-block wall without `log₂ B_diag` coupling. |

### 1.1 Focus Weapon A — `Flat` vs. `Contracting` Dichotomy Mapped onto `PNP2 × PNP3`

Why do both November 2026 proofs escape the $O(N^2)$ / single-cut ceiling that traps most static lower bounds? Neither proof bets on one fixed geometry:
1. **Geometric horn (`Flat` / `No-Ports`):** In `Paper.Flat.lem_balanced`, any size-$L$ formal polynomial circuit for $f_{k,\ell}$ splits its block-multilinear part `linearPart P` into at most $2^k$ balanced cuts $S$ ($k \le 3|S| \le 2k$), each factored through a rank-$\le L$ bottleneck wire (`lem_hubs`, `hubTen`). A single fixed grid cut fails because each summand can pick a *different* cut $S$. Yet in a Euclidean space (`Flat K`), one **simultaneous placement** (`prop_flat_lower_lengths`) achieves `hub_length_sum <= k*(k-1)/2 - k/12` **for all balanced cuts simultaneously**, forcing the bottleneck wire of length $\frac{1}{3\sqrt{k}}$ to pay $\Omega(\ell k^{3/2})$ bits.
2. **Algorithmic / Accelerator horn (`Contracting` / `Admits-Ports`):** Whenever distances *do* contract across expander steps ($\neg \mathrm{Contracting}$ fails, i.e., $D(\mu) \le s D(1)$ with $s^2 < \mu$ on $\mathrm{Mat}_\mu(\mathbb{F}_2)$), the geometric separation collapses—but **that very contraction / Poincaré expansion enables circuit compression**. In Anthropic (`Scales.lean`, `Circuit.lean`, `Universal.lean`, `Tower.lean`), a small $\mathrm{PERM}_m$ circuit compiles via `lem_lowdeg` into a bounded-constant **accelerator** `HasAcc` for a universal nondeterministic automaton, boosts itself across scales (`prop_next`), and triggers a $V = 1 + V$ diagonalization contradiction (`thm_noacc`). In OpenAI (`protocol.tex`, `diagonal.tex`), local spectral price tests route borrowed catalyst wires via Bregman divergence (`eq:protocol-activation`) to compress a universal grid trace into $\widehat{Z}(a)$ with $H(Z(a) - \widehat{Z}(a)) < H(I)$, contradicting $Z(a) = \widehat{Z}(a) + I$.

**Structural Bridge to `PNP3 × PNP2`:**
- **`PNP3` (`TC^0` / `D_{x,E}` split-half rank) sits on the geometric (`Flat`-style) side:** Exact bilinear rank compression breaks `GF(2)`'s `MAJ_12` wall (`0.001369` Chebyshev deg-8 error, `0.000018` Newman deg-8 error) and compresses sparse `TC^0` and structured `D_{x,E}` (`rank 2/64`), but hits **rank explosion (`64/64` at `THR ∘ THR` `W >= 8`, Wall 1B; `64/64` on `C_spn_obfuscated`, Wall 1C)** when Boolean thresholds or SPN carries scramble cut rank.
- **`PNP2` (`pK^t` SoI / Hirahara DP-PRG / Liu–Pass) + `PNP3 GAP_2` sits on the accelerator/diagonalization (`Contracting`-style) side:** When geometric cut compression hits `64/64` opaque walls (`C_spn_obfuscated`, `feistel_8r`), non-black-box white-box inspection (`DP(tt; z)` or exposing round functions / `HasAcc` trace parse trees) tries to turn small circuit/program representations into faster evaluators (`GAP_2` `SIZE[n^k]` diagonalization at $k' \ge 2k+3$). Here Boolean complexity hits **Wall 2B (`P = NP` Cook–Levin padding `N = \tilde\Theta(n^{k'})` forces `c_sat * k' >= k'`)** and **CHOPRS locality** (`m`-local truth-table barriers), explaining cleanly why `NoAcc` works over formal weighted nondeterminism (`V = 1 + V` via additive cancellation / $\mathbb{F}_p$) while failing to force unconditional `P ≠ NP`.

### 1.2 Focus Weapon B — `CAT(0)` Wire-Price & Mean-Width $\to$ Multi-Party Non-Tree Cross-Scale DPI

Existing `Seeing the Way` cross-scale theorems operate primarily on **2-party cuts / single windows**:
- `BGK1` (`ClassicalLightCone`) and `WKST1` (`QuantitativeLeakageBGK`, `collapsed_rphp_success_le`): light-cone locality and `DV` leakage curves (`c · win <= B + log(ω e^c + 1 - ω)`) across a partition separating separated sets $S$.
- `CrossScaleUnification` ([`GRAND-UNIFICATION-ARCHITECTURE.md`](../2026-12-06-grand-unification/GRAND-UNIFICATION-ARCHITECTURE.md)): windows `q : S → Q` ordered by fiber inclusion, with qualitative `FiberSplit` (`agree_refutes_closed_cert`) and quantitative `ConditioningLedger` (`KL_S(q ‖ π) = KL_E(q ‖ π/P) + log(1/P)` for $0 < \theta$) + `SplitDivergence` (`fiber_split_kl_witness`).
- `OperationalSpace.Base`: `PositiveUnitMap.baseDist_dpi` on bipartite / channel steps.

**What OpenAI's `CAT(0)` + Mean-Width Calculus adds (`[External Lean]`):**
1. **Multi-party non-tree invariant (`flatDiagonalLaw_chart`, `lem:submod`):** Using the exterior-algebra canonical anticommutation relation $D_j L_i + L_i D_j = \delta_{ij} I$ over $\mathbb{Z}$ (`prices.tex` `eq:wire-exterior`, characteristic-free!), moving indices along synchronized geodesics yields $\mathrm{CAT}(0)$ nonpositive curvature (`Curvature.lean` `thm:cn`, `eq:cur-quad`). On any Euclidean flat, the price of sharing one $q$-valued bit across a subset $S$ of $m$ parties is **the normalized mean width** $\delta(S) \log_2 q = W(S) \log_2 q$ (`thm:flatlaw`), obeying **intersecting submodularity**:
   $$\delta(A \cup B) + \delta(A \cap B) \le \delta(A) + \delta(B) \quad (A \cap B \neq \emptyset),$$
   and **convex-hull invariance** ($z \in \operatorname{conv}(S) \implies \delta(S \cup \{z\}) = \delta(S)$).
2. **Why naive 2-party cut averages break (`intro.tex` §1.1):** On four corners of a unit square, a horizontal wire $U$ (`(2,1)` across midline cuts) and vertical wire $V$ (`(1,2)`) have geometric-mean cut rank $\sqrt{2}$ each, yet their direct sum $U \oplus V$ gives $\sqrt{3 \cdot 3} = 3 > 2\sqrt{2}$ (`3.0` vs `2.828427` in our lab), violating additivity and the $\mathrm{CAT}(0)$ quadrilateral bound. A genuine Strassen spectral price (`Spec K I`) fixes this globally across **all multi-party cycles/triangles** (on a triangle of perimeter $P$, 1 shared bit costs $P/2 = 1.5$ vs $P = 3.0$ for 3 independent wires).

---

## 2. Executable Lab Benchmarks & Boolean Stress Controls

All results below are recomputed live by [`tensor_price_boolean_transfer_lab.py`](../../experiments/vp-vnp-weapon-lab/tensor_price_boolean_transfer_lab.py) and checked by [`test_vnp_weapon_lab.py`](../../experiments/vp-vnp-weapon-lab/test_vnp_weapon_lab.py) (`python3 -B -O`, `< 2s` runtime, `7/7` tests passing).

### 2.1 Section 1 — Mean-Width Geometry, Small Tensors & Balanced vs. Grid Cuts

**Geometric Mean-Width Engine (`[Verified Numerical Result]`):**
- **Equilateral triangle (side `1`, $P = 3$):** Exact $W = \mathbf{1.500000}$ (Gaussian MC check: `1.4925`). `fig:triangle` shared bit $\Delta_{\{1,2,3\}}(2)$ costs **`1.5`** bits vs **`3.0`** bits for 3 independent wires (`⟨2,2,2⟩` MM forces star dimension $\ge 2^{3/1.5} = \mathbf{4}$; Strassen's verified 7-rank identity achieves exact `7`).
- **OpenAI `lem:submod` & Convex-Hull Invariance:** Inserting an interior point into the equilateral triangle gives $\Delta W = \mathbf{0.0}$; inserting an exterior point gives `+0.486607`; intersecting submodularity holds (`2.986607 <= 3.010291`).
- **3D Regular Tetrahedron (edge `1`):** Exact Steiner dihedral formula $\frac{3}{\pi}\arccos(-1/3) = \mathbf{1.824520}$ (Gaussian MC check: `1.8353`). Unit square shared bit $W = \mathbf{2.0}$.

**Exact Tensor Flattening Profiles over $\mathbb{Q}$, $\mathbb{F}_2$, $\mathbb{F}_3$ (`[Verified Numerical Result]`):**

| Tensor | Shape / `nnz` | Cut 1 | Cut 2 | Cut 3 | Cut 4 | Key Structural Insight |
|---|---:|---:|---:|---:|---:|---|
| `perm_3` (`3x3x3`) | `[3,3,3]` / `6` | `1\|23`: **3** (`Q,F2,F3`) | `2\|13`: **3** | `3\|12`: **3** | — | Same cut rank as `det_3` |
| `det_3` (`3x3x3`) | `[3,3,3]` / `6` | `1\|23`: **3** (`Q,F2,F3`) | `2\|13`: **3** | `3\|12`: **3** | — | Same cut rank; $O(n^3)$ circuit |
| `perm_3 - det_3` | `[3,3,3]` / `3` | `1\|23`: **3 (`Q,F3`) / 0 (`F2`)** | `2\|13`: **3 / 0** | `3\|12`: **3 / 0** | — | **`GF(2)` total cancellation (`rank 0`)** |
| `⟨2,2,2⟩` MM | `[4,4,4]` / `8` | `1\|23`: **4** | `2\|13`: **4** | `3\|12`: **4** | — | Triangle wires = `3.0` bits; Strassen rank `7` |
| `f_{3,1}` (`Flat.lean`) | `[4,4,4]` / `8` | `1\|23`: **4** | `2\|13`: **4** | `3\|12`: **4** | — | Full flattening rank on all cuts |
| `f_{4,1}` (`Flat.lean`) | `[8,8,8,8]` / `64` | `1\|234`: **8** | `12\|34`: **16** | `13\|24`: **16** | `14\|23`: **16** | $2^{\|S\|(k-\|S\|)\ell}$ cut scaling |
| $E_{12}E_{34}$ (4-way) | `[4,4,4,4]` / `4` | `1\|234`: **2** | **`12\|34`: 1** | `13\|24`: **4** | `14\|23`: **4** | Rank `1` on its own cut `12\|34` |
| $E_{13}E_{24}$ (4-way) | `[4,4,4,4]` / `4` | `1\|234`: **2** | `12\|34`: **4** | **`13\|24`: 1** | `14\|23`: **4** | Rank `1` on its own cut `13\|24` |
| **$E_{12}E_{34} + E_{13}E_{24}$** | `[4,4,4,4]` / `8` | `1\|234`: **4** | **`12\|34`: 5** | **`13\|24`: 5** | **`14\|23`: 8** | **Two rank-1 cut terms give high rank on EVERY grid cut** |

**Anthropic `Flat.lean` (`prop_flat_lower_lengths`) Simultaneous Euclidean Hub Check (`[Verified Numerical Result]`):**

| $k$ | Balanced Cuts ($k \le 3\|S\| \le 2k$) | Pairwise Wire $N = \binom{k}{2}$ | Target $N - k/12$ | Worst Balanced Hub Sum | Saved Margin | Bottleneck Exponent $\ell=1$: $k^{3/2}/6$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 6 | 3.0 | 2.750000 | 2.696091 | **0.053909** | 0.866025 |
| 4 | 6 | 6.0 | 5.666667 | 5.587532 | **0.079134** | 1.333333 |
| 5 | 20 | 10.0 | 9.583333 | 9.509710 | **0.073623** | 1.863390 |
| 6 | 50 | 15.0 | 14.500000 | 14.448183 | **0.051817** | 2.449490 |
| 8 | 182 | 28.0 | 27.333333 | 27.258201 | **0.075132** | 3.771236 |
| 10 | 672 | 45.0 | 44.166667 | 44.072267 | **0.094400** | 5.270463 |

One fixed Euclidean placement simultaneously enforces a $\ge 0.05$-bit margin *below* $N - k/12$ across all **672** balanced cuts at $k=10$, explaining why simultaneous Euclidean pricing defeats multi-cut circuit sums (`lem_balanced`) where single fixed grid partitions fail.

---

### 2.2 Section 2 — Wall 4 Dead-End Controls (`⟨x_i^2 - x_i⟩`, `GF(2)` Cancellation, and `PNP3` `TC^0` Thresholding)

**Why `VP ≠ VNP` CANNOT Transfer Directly to `P ≠ NP` (`[Dead-End / Wall]` + `[Verified Numerical Result]`):**

1. **Syntactic `Computes` vs. Boolean Ideal $\langle x_i^2 - x_i \rangle$ (Anthropic §2.5):**
   - Formal circuit lower bounds inspect `MvPolynomial` structure (`lem_balanced` reads `linearPart`, `lem_lowdeg` reads homogeneous degree). Over $\mathbb{F}_2[x] / \langle x_i^2 - x_i \rangle$, adding $(x_0^2 - x_0) x_1 x_2 x_3$ changes **zero** truth-table outputs across all $16$ Boolean inputs in $\{0,1\}^4$ (`vanishes_on_all_boolean_inputs = True`), yet shifts the formal `linearPart` all-ones coefficient by **`-1`**.
   - Conversely, Boolean evaluation of `f_{3,1}`'s coefficient predicate ($\bigwedge_e [x_{e,0} = x_{e,1}]$) needs only **5 Boolean gates** (3 XNORs + 2 ANDs) while hitting full `8/8` split-half rank!
   - Even sharper (`EQ_t` ladder on $n=12$, split $6 \mid 6$): combining $t = 1..6$ linear XNOR differences (each pre-AND linear difference rank **`2/64`**) under Boolean `AND` (formal degree $2t$, Boolean circuit size **`2t - 1` = `11` gates** at $t=6$) drives post-`AND` split-half rank exponentially across **`2 -> 4 -> 8 -> 16 -> 32 -> 64/64`** over both $\mathbb{Q}$ and $\mathbb{F}_2$! Because Boolean circuits impose **no degree budget** (thanks to $x_i^2 = x_i$), `lem_balanced` and `lem_lowdeg` collapse completely.
2. **Pólya Obstruction & `GF(2)` Cancellation (`perm_3` vs. `det_3`):**
   - At $n=2$, **`4/16`** entry sign-scalings convert $\det_2$ to $\mathrm{perm}_2$; at $n=3$, **`0/512`** convert $\det_3$ to $\mathrm{perm}_3$ over $\mathbb{Q}$. Yet Grenet's $7\times 7$ affine determinant matches $\mathrm{perm}_3$ on **`512/512`** binary $3\times 3$ matrices, and over $\mathbb{F}_2$, $\mathrm{perm}_3 \equiv \det_3$ on **`512/512`** matrices (`perm_3 - det_3` drops from rank `3` to **`0`**).
3. **`PNP3` `TC^0` Real-Polynomial Pre-Threshold Preservation vs. Post-Threshold Collapse (`[Verified Numerical Result]`):**
   - **Single-gate binary comparator `THR` ($\mathbf{1}[\sum_{j=0}^5 2^j x_{L,j} - \sum_{j=0}^5 2^j x_{R,j} \ge 0]$):** Pre-threshold affine form $u - v$ has exact split-half rank **`2/64`** (**`1.0` bit** Euclidean cut price). Sign-thresholding turns it into the $64\times 64$ lower-triangular matrix $\mathbf{1}[u \ge v]$ of exact rank **`64/64`** (**`6.0` bits**—full rank from a single gate!). *(Control: non-crossing $\mathbf{1}[u + 64v \ge 2048]$ collapses to rank `1/64` because bit 11 isolates $v \ge 32$.)*
   - **`MAJ_12` smooth polynomials:** Pre-threshold linear sum has rank **`2/64`**. Smooth Chebyshev polynomials of degrees `1, 2, 4, 6, 8` stay low-rank (`2, 3, 4, 6, 7 / 64`) while `CAPP` error drops from `0.062728` to **`0.001369`** (`deg = 8`), preserving bilinear tensor pricing *prior* to rounding.
   - **`PNP3` Depth-2 `THR ∘ THR` (`n = 12, s = 3`, matching `PNP3` seed `20261206`):**

| Weight $W$ | Hidden Gate 0 Pre-Thresh Rank | Hidden Gate 0 Post-Thresh Rank | Sum of Hidden Pre-Thresh Rank | Pre-Outer-Thresh Sum Rank | Post-Outer-Thresh Bool Rank | Full `64/64` Wall? |
|---:|---:|---:|---:|---:|---:|---|
| 1 | **2** | 7 | **2** | 17 | **29** | False |
| 2 | **2** | 9 | **2** | 27 | **35** | False |
| 4 | **2** | 14 | **2** | 39 | **60** | False |
| **8** | **2** | **26** | **2** | **62** | **64** | **True (`64/64`)** |
| 16 | **2** | 22 | **2** | 50 | 60 | False |

**Sharp Answer to Wall 4 Question:** Evaluating real-valued `TC^0` polynomials *before* threshold rounding strictly preserves rank-`2` affine / low-degree bilinear pricing across ALL weights $W$, whereas discontinuous sign-thresholding ($\mathbf{1}[\cdot \ge \theta]$) violates Strassen sum-price sub-additivity (`eq:price-ordinary-sum`) and blows split-half rank straight to **`64/64`** (`Wall 1B`).

---

### 2.3 Section 3 — Wall 5 & Wall 6 (`HJKP`, `KRW2` `88`-Leaf `Parity_3 ⋄ Parity_3`, `T4d`, Cook–Mertz, `OGP1`)

1. **Why Euclidean Mean-Width Fails to Break HJKP on De Morgan Formulas (`Wall 5`):**
   - For Boolean KW relations $R_f = f^{-1}(1) \times f^{-1}(0)$, the raw 2-party indicator matrix $J_{|f^{-1}(1)|\times|f^{-1}(0)|}$ has **rank `1`**, so raw Strassen/matrix rank gives nothing without a weighted adversary kernel $\Gamma$. Once weighted by $\Gamma$ (e.g. $\mathrm{Adv}(f)^2$ / `M_compat`), the resulting measure is sub-additive, literal-normalized $\le 1$, and **convex in HJKP's functional sense**—stalling at $\le N^2$ (`MAJ_3`: `4 <= 9`, `NAE_3`: `4.5 <= 9`, `Parity_3`: `9 <= 9`, and `Parity_3 ⋄ Parity_3`: **`81 = N^2 < 88`**!).
   - By contrast, OpenAI/Anthropic's CAT(0) convexity (`JointlyConvexDiagonal`) is convexity **in spatial vertex placements**, NOT in Boolean truth-table weights—and their super-quadratic / superpolynomial bounds come from *multi-party formal polynomial rank* (`Flat`) or *non-convex accelerator replay* (`Contracting`), neither of which lifts across $J = \text{rank } 1$.
2. **Boolean KW Wire-Budget Replay vs. `88`-Leaf `Parity_3 ⋄ Parity_3` (`[Verified Numerical Result]`):**

| Protocol (`KRW2`) | Leaves / Depth | Global False Pairs | False-Block Leaves | Pre-Single-Lock Leaves | `W1` Left / Right False Edges | `W2` Coupled False Edges (`Rate 2 Ok`) | `log₂ B_diag` Up-Front (bits) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Parity_3 ⋄ Parity_3` (`88`-leaf `P5⊕P4`) | `88 / 8` | **`0.3125` (`5/16`)** | **`40/88`** | **`88/88`** | `4/12` / `8/12` | **`0/12` (`True`)** | **`4.0`** |
| `Parity_3 ⋄ Parity_3` (`88`-leaf `P4first`) | `88 / 8` | `0.3125` (`5/16`) | `40/88` | `88/88` | `4/12` / `4/12` | `0/12` (`True`) | `4.0` |
| `Parity_3 ⋄ Parity_3` (canonical `100`-leaf) | `100 / 8` | `0.0` | `0/100` | `20/100` | `0/12` / `0/12` | `0/12` (`True`) | `4.0` |
| `XOR_2 ⋄ MAJ_3` (`P3_Meq_root`) | `40 / 6` | `0.0` | `0/40` | `0/40` | `0/4` / `0/4` | `0/4` (`True`) | `2.0` |
| `XOR_2 ⋄ MAJ_3` (`O5_shallow_Rsh`) | `24 / 5` | `0.0` | `0/24` | `0/24` | `0/4` / `0/4` | `0/4` (`True`) | `2.0` |

- **Why Boolean tensor-network replay hits the `88`-leaf wall:** On `P5⊕P4`, cross-block XOR re-association terminates **`88/88` leaves before single-block locking** (`pre_single_block_lock_leaves = 88`), and **`40/88` leaves** output false blocks (`F_ab` up to `0.5`, `W1` false landings `4/12` left-first / `8/12` right-first). Meanwhile, **`T4d` (`XOR_2 ⋄ Parity_k` + `E[b1:0..k-2]`)** confirms exact DP min-excess **`k - 4`** (`-1.0, 0.0, +1.0` for `k = 3, 4, 5`; `F_ab = 0.75, 0.875, 0.9375`; up-front legit price `2.0, 3.0, 4.0` bits), proving that uncoupled wire replay cannot stay within $O(1)$ slack of depth, while coupled replay (`S_c`) kills all false blocks (`0/12`) at exact up-front diagonal price `log2 B_diag` + rate `2` Cauchy–Schwarz compression.
3. **Wall 6 (`Cook–Mertz`) & `OGP1` Contrasts (`[Verified Numerical Result]`):**
   - **Wall 6:** On depth-3 binary AND-trees (`8` leaves), Cleve/Cook–Mertz 3-register catalytic evaluation passes **`32/32`** dirty-register trials over both $\mathbb{Z}_2$ and $\mathbb{Z}_3$ with auxiliary registers restored identically. Notice the inversion: OpenAI *exploits* catalytic borrowed wires in its *upper-bound* simulator to reach $Z(a) = \widehat{Z}(a) + I$ via field subtraction, whereas Boolean De Morgan / KW trees have no subtraction operator to cancel borrowed-wire errors.
   - **`OGP1` (`twoIslandXorSat(8)`):** Under Euclidean placement of $\{0^8, 1^8\}$ (`dist = 2.828427`), the CAT(0) midpoint `(0.5)^8` satisfies exact quadratic equality (`lhs = rhs = 2.0`) at `0` extra mean-width cost (`lem:submod`), yet **every** Boolean point in the band $0 < \mathrm{wt}(x) < 8$ has $\ge 1$ chain violation, trapping any $\delta \le 7$ local solver while `GF(2)` Gaussian elimination takes an `8`-bit jump (`OGP ⊭ P ≠ NP`).

---

## 3. `Seeing the Way` Cross-Scale Transfer (`CrossScaleUnification` & `OperationalSpace`)

### 3.1 Live Comparison: KL / DV Pricing vs. `OperationalSpace` `baseDist` vs. Hilbert Mean-Width / $W_1$ under `O1-ST`

[`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification.lean) (`ConditioningLedger`, `SplitDivergence`, `WindowOrder`, `CompositionAsRenormalization`) and [`OperationalSpace.Base`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean) (`Distinguishability`, `PositiveUnitMap.baseDist_dpi`) track scalar probability mass and TV/base-norm distance. Testing both side-by-side with **Hilbert shared-bit mean-width (`W(S)`)** and **agreeing-block 1-Wasserstein mismatch ($W_1$)** on `O1-ST` edge fibers (`[Verified Numerical Result]`):

| Protocol & Chosen Edge | `ConditioningLedger` `log₂ B_diag` (`DV θ=1` Gap Err) | `SplitDivergence` Coarse KL / `baseDist` vs. Fine KL / `baseDist` | Product Walk `W1`: Legit? / Final KL / `TV_fine` / `W1_agree` | Coupled Walk `W2`: Legit? / Final KL / `TV_fine` / `W1_agree` | Hilbert Shared-Bit $W(\text{agree})$ / $W(\text{all})$ |
|---|---|---|---|---|---|
| **`Parity_3 ⋄ Parity_3` (`88`-leaf `P5⊕P4`, edge `[1,5,2]`)** | **`4.0`** (`2.22e-16`) | Coarse: **`0.0` / `0.0`**<br>Fine: `0.011301` / `0.0625` | **`False`** / `4.0` / `0.75` / **`1.166667`** | **`True`** / `3.0` (`+4.0`) / `0.5` / **`0.0`** | `1.0` / `1.5` |
| **`Parity_3 ⋄ Parity_3` (`100`-leaf, edge `[1,0,0]`)** | **`4.0`** (`2.22e-16`) | Coarse: **`0.0` / `0.0`**<br>Fine: `0.011301` / `0.0625` | `True` / `2.0` / `0.0` / `1.000000` | `True` / `2.0` (`+4.0`) / `0.0` / `0.0` | `1.0` / `1.5` |
| **`XOR_2 ⋄ MAJ_3` (`M_eq`, edge `[1,0,0]`)** | **`2.0`** (`1.11e-16`) | Coarse: **`0.0` / `0.0`**<br>Fine: `0.011301` / `0.0625` | `True` / `1.830075` / `0.166667` / `0.388889` | `True` / `1.830075` (`+2.0`) / `0.166667` / `0.0` | `0.0` / `1.0` |

**Three Structural Lessons for `CrossScaleUnification` & `OperationalSpace`:**
1. **`baseDist` DPI holds identically (`True` at every step of all walks), yet TV/KL is geometry-blind:** `SplitDivergence` witnesses zero divergence on the coarse window `evalBlocks g` (`0.0` in both KL and `baseDist`) and positive divergence on the fine micro-bit (`0.011301` bits / `0.0625` TV). However, TV/`baseDist` treats all distinct side-block words at distance `1`, and `ConditioningLedger` sees `S_c` purely through scalar mass `1/B_diag`. On `88`-leaf `[1,5,2]`, the **agreeing-block Wasserstein mismatch** (`1.166667`) exposes the uncoupled cross-block drift immediately while `W2` locks `W1_agree = 0.0` at up-front KL price `4.0`.
2. **Hilbert Mean-Width (`W(S)`) upgrades `CrossScaleUnification` from 2-party windows to multi-party non-tree DPI (`[Blueprint]`):** In `OperationalSpace.Base`, any metric `Distinguishability S` embeds into `0`-axiom `Becoming.Viability.QuasiDist realOrderedScale S`. Equipping a finite site-set $S$ with Euclidean mean-width $W(S)$ (proven via exterior CAR + $\mathrm{CAT}(0)$ in `openai-SpectralFlatLaw.lean`) yields a **non-tree multi-party capacity bound** $\delta(S) = W(S)$ satisfying intersecting submodularity (`lem:submod`), bridging `BGK1`/`WKST1` local light-cone windows and `CrossScaleUnification` coarse-graining to multi-way tensor/communication networks!
3. **Zero-inflation Absorption Contract (`[Blueprint]`):**

| Target Repo Module / Front | What to Absorb (`Read-3` Recommendation) | What to Explicitly Reject (Charter Guardrail) |
|---|---|---|
| **`OperationalSpace` / `CrossScaleUnification`** | Add `V`-enriched / `MeanWidthCapacity` bridge (`δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)` for multi-party non-tree windows, generalizing 2-party `BGK1`/`WKST1` & `kl_supported_chain_rule`) + `W_1` vs `baseDist` diagnostic. | Do **not** replace `BaseNormSpace.baseDist` with Euclidean distance on quantum states (breaks Helstrom/trace-norm DPI) or import `VP ≠ VNP` libraries into `0`-axiom kernel. |
| **`KRW2` (`O1-ST` Phase 2)** | Read coupled prior `log₂ B_diag` + rate-2 as the Boolean finite-entropy dual of OpenAI's shared-label diagonal price `δ(S) log₂ q`; focus Phase 2 on node-dependent Gibbs tilts `π_λ` or Stage-1 invariants robust to `88/88` pre-lock false leaves. | Do **not** lift Strassen tensor rank or `Flat.lean` Euclidean hubs to De Morgan formulas (blocked by `J = rank 1` + HJKP $O(N^2)$ Wall 5). |
| **`PNP3` × `PNP2` (`Williams` × `pK^t`)** | Map Anthropic's `Flat ∨ Contracting` dichotomy as a **methodological template**: geometric split-half rank (`PNP3` pre-threshold `rank 2/64` vs `W >= 8` `64/64`) paired with non-black-box white-box replay/diagonalization (`PNP2` `pK^t` / `DP` vs `GAP_2`). | Do **not** claim `VP ≠ VNP ⇒ P ≠ NP` (blocked by `⟨x_i^2 - x_i⟩` Wall 4, `THR` `64/64` Wall 1B, `P = NP` padding Wall 2B, and `GF(2)` cancellation). |
| **`OGP1`** | Record explicitly that `CAT(0)` midpoint filling (`eq:cur-cn`) holds in unconstrained linear/spectral flats whereas Boolean `twoIslandXorSat` forbids the midpoint (`0 < w < n`), isolating why continuous geometry ≠ discrete Boolean satisfiability. | Do **not** infer `P ≠ NP` from continuous or local-stability overlap gaps (`GF(2)` jumps `n` bits). |

---

## 4. Reproduction & Verification Receipt

```bash
# Run from the worktree root (pure stdlib, `-B -O` safe, zero bare `assert`s, `EXACT_LEAN=0`):
python3 -B -O experiments/vp-vnp-weapon-lab/tensor_price_boolean_transfer_lab.py
python3 -B -O experiments/vp-vnp-weapon-lab/test_vnp_weapon_lab.py
```

- **Lab execution:** `python3 -B -O experiments/vp-vnp-weapon-lab/tensor_price_boolean_transfer_lab.py` exited `0` (`< 2s`), writing [`vnp_weapon_lab.json`](../../experiments/vp-vnp-weapon-lab/results/vnp_weapon_lab.json).
- **Unit test suite:** `python3 -B -O experiments/vp-vnp-weapon-lab/test_vnp_weapon_lab.py` ran **7 tests — `OK`** (`< 2s`, live recomputation + JSON parity + `-B -O` / zero-bare-`assert` / zero-home-path enforcement).
- **Lean invocations:** `0` (`EXACT_LEAN=0`; zero changes to `main`, `_process/board/`, or frozen files).
