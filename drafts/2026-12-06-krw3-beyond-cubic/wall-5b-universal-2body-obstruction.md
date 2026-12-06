# Wall 5B: Obstruction to Cover-Subadditive, Pairwise Fiber-Local, and Geometric KW Leaf Potentials — and the Arity-$3$ / Gluing Barrier

*Workstream `KRW3` (Deep-Water Scout A), 6 December 2026. Anchored on [Ren's 6 Dec 15:46 WIB directive](../../sources/15-codex-theory-conversations/2026-12-06-push-all-four-frontiers-to-the-limit.md). Lab: [`experiments/krw3-beyond-cubic-lab/krw3_wall5b_lab.py`](../../experiments/krw3-beyond-cubic-lab/krw3_wall5b_lab.py) & [`test_krw3_wall5b_lab.py`](../../experiments/krw3-beyond-cubic-lab/test_krw3_wall5b_lab.py) (`EXACT_LEAN=0`, pure stdlib, `-B -O -W error`). Continues [`gate-a-recursive-lambda-spec-beyond-n3.md`](../2026-12-06-narrow-gates/gate-a-recursive-lambda-spec-beyond-n3.md) and [`krw2-phase2-phihalf-and-high-gamma2.md`](../2026-12-06-grand-unification/krw2-phase2-phihalf-and-high-gamma2.md).*

**Status labels (AGENTS.md Rules 1 & 2).** **`[Proved]`**: complete paper proof stated line-by-line below from explicit premises (none formalized in Lean under `EXACT_LEAN=0`). **`[Exact Certificate]`**: exact closed-form algebra or exact integer DP (`solve_exact_demorgan_leaves`). **`[Numerical Certificate]`**: deterministic floating-point computation (Jacobi tolerance `1e-12`, violation threshold `1e-6`, smallest observed margin `0.370133`) stored in [`results/krw3_wall5b_report.json`](../../experiments/krw3-beyond-cubic-lab/results/krw3_wall5b_report.json). **`[Empirical]`**: finite benchmark evidence across `22` protocols (never extrapolated asymptotically). **`[Open]`**: explicitly unresolved frontier.

---

## 0. Binary Exit-Gate Verdict: Outcome B — Sharp Obstruction Wall 5B

Attacking **Wall 5** ($\mathrm{Khrap}(f) \le m^2$, which caps compositional leaf bounds at $O(m^2 \cdot L(g))$—corresponding to the $O(N^3 / \mathrm{polylog}\,N)$ barrier in the Andreev regime $m = N/\log N$, $L(g) \approx N/\log N$ where $N = mk$) via $S_c$-coupled outer-slice summaries, generalized $L^{q^*} \to L^q$ adversary norms, NG1 B1 geometric capacities (`MeanWidthCapacity` and $W_1$-agree), and parity-system gluing across high-$\gamma_2$ outer functions (`NPN_0x1bd8`, `NPN_0x177e`, `Mod3_4`, `MUX_3`, `Parity_m`) and 3-layer compositions $f \diamond g \diamond h$ (evaluated at the 2-layer cut $(f \diamond g) \diamond h$) resolves the KRW3 Binary Exit Gate to **Outcome B (Sharp Obstruction Wall 5B)**:

1. **`[Proved]` Theorem W5B-1 (Cover-Subadditive & Pairwise Fiber-Local Collapse $\le 2m \cdot L(g)$):** Every sound 1-step subadditive KW leaf potential $\Psi$ on $KW_{f \diamond g}$ that is subadditive on the $2m$ outer literal cover $R_{\mathrm{root}} = \bigcup_{i,c} R_{i,c}$ obeys $\Psi(R_{\mathrm{root}}) \le 2m \cdot L(g)$. In particular, **every** sound $\Psi(R) = \Phi(W_R)$ built from a pairwise fiber-local nonnegative summary matrix $W_R \in \mathbb{R}_{\ge 0}^{A_f \times B_f}$ and an entrywise-monotone, matrix-subadditive $\Phi$ (such as spectral $\|\cdot\|_2$, Frobenius $\|\cdot\|_F$, even-integer Schatten $\|\cdot\|_{S_{2k}}$, $\ell_p \to \ell_r$ operator norms, and entrywise $\ell_p$/max norms—explicitly *excluding* non-monotone nuclear/trace norms) obeys $\Psi(R_{\mathrm{root}}) \le 2m \cdot L(g)$ (and $\le m \cdot L(g)$ on Hamming-1 direct-sum norms, matching Gate A Theorem A.1's proved $\Lambda_{\mathrm{lin}}$ leaf bound).
2. **`[Proved]` + `[Numerical Certificate]` Theorem W5B-2 (Quadratic Cover Wall $4m^2 \cdot L(g)$ & Refutation of Outer Spectral Power Lifts for $\alpha \in (0, 1/2]$):** Any sound KW leaf bound $\Psi$ whose square root $\sqrt{\Psi}$ is subadditive on the outer literal cover obeys $\Psi(R_{\mathrm{root}}) \le 4m^2 \cdot L(g)$ (a compositional analogue of the Hrubeš–Jukna–Kulikov–Pudlák 2010 $O(n^2)$ convexity ceiling). Attempting to lift outer spectral weights via $\Psi^{(\alpha)}(R) := \|W_R^{(\alpha)}\|_2^{1/\alpha}$ fails 1-step subadditivity (S1) throughout **$\alpha \in (0, 1/2]$** ($\alpha \in (1/2, 1)$ remains `[Open]`):
   - For every $\alpha \in (0, 1/2)$, (S1) fails even on a pure outer split of $\mathrm{XOR}_2 \diamond g$ (exact loss factor $2^{1/(2\alpha)}/2 > 1$; violated on `22 / 22` protocols at $\alpha = 1/3$).
   - At the critical Hilbert boundary $\alpha = 1/2$ ($\Psi^{(1/2)}(R) = \|W_R^{(1/2)}\|_2^2$), soundness as a leaf bound is **directly refuted** by the leaf-optimal `Parity_3<>Parity_3/88leaf_P5xP4` protocol (root value `90.0 > 88` true leaves; depth-1 (S1) violation excess `29.310605`), and (S1) is violated `18` times (depth-1 excess `14.627417`, `46.627417 > 16.0 + 16.0`) on our freshly synthesized **leaf-optimal 64-leaf cross-block protocol** `3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal`. An abstract $2 \times 2$ nonnegative matrix witness ($20 + 10\sqrt{3} \approx 37.3205 < 40$) illustrates the off-diagonal Gram mechanism (while a single-row counterexample shows anisotropy alone is insufficient for an (S1) failure), and a `[Proved]`-routing 2-step Alice+Bob cross-block compiler empirically triggers depth-1 (S1) violations on `9 / 9` tested high-$\gamma_2$ and 3-layer compositions (`11 / 11` adversarial protocols total).
3. **`[Proved]` + `[Open]` Theorem W5B-3 (Generalized $L^{q^*} \to L^q$ Adversary $\mathrm{Adv}_q(h)^q$, $q \ge 2$):** On the full KW rectangle $A_h \times B_h$, $\mu_M^{(q)}(R) := \|M|_R\|_{q^* \to q}^q$ satisfies exact (S1) for every $q \ge 2$, yielding $L_{\mathrm{KW}}(h) \ge \mathrm{Adv}_q(h)^q$. We prove (i) $\mathrm{Adv}_q(h) \le \mathrm{Adv}_2(h) \le N$ via Špalek–Szegedy dual weights + Minkowski ($r = 2/q^* \ge 1$), (ii) a mixed-norm Riesz–Thorin inequality $\|M\|_{(2p)^* \to 2p}^{2p} \le N^2 \max_{i,c} \|M \circ L_{i,c}\|_{p^* \to p}^{2p}$ for $M \ge 0$, and (iii) exact biregular uniform identity $(x_{\mathrm{unif}}^T M y_{\mathrm{unif}})^q = \delta^{q-2}(D_A D_B)$ and single-corner ratio $\le N$. Whether $\mathrm{Adv}_q(h)^q \le O(N^2)$ holds for arbitrary non-uniform $M \ge 0$ at $q > 2$ remains `[Open]`.
4. **`[Proved]` + `[Exact Certificate]` Theorem W5B-4 (Geometric Capacity Obstruction — NG1 B1 `MeanWidthCapacity` & $W_1$-Agree):** Unanchored `MeanWidthCapacity` $W(\iota(S))$ vanishes on singletons, hence trivially violates (S1) on disjoint KW splits (`3D` exact witness $\sqrt{3}/2 > 0$; violated on `5 / 5` outer protocol trees). Anchoring $\widetilde{W}_{z_0}(S) := W(S \cup \{z_0\})$ converts NG1 B1's intersecting-hull submodularity into exact (S1) on Alice splits (`0` violations across `5 / 5` trees), yet on the $m$-cube $[0,1]^m$ with $z_0 = 0^m$ every literal half-cube obeys $\widetilde{W}_{0^m}(\{0,1\}^m) / \widetilde{W}_{0^m}(A_{i,1}) \le \frac{m}{m-1} \le 2$ (exact NG1 B1 polytopes: `2D` anchored `1.171573 < 2.0`, `3D` anchored `1.202028 <= 1.5`), and any sound outer-cover-subadditive compositional lift of $\widetilde{W}_{z_0}$ obeys $\le 2m \cdot L(g)$ (W5B-1). Pairwise Hamming $W_1$ obeys $W_1(\mu_A, \mu_B) \ge 1$ on every valid KW leaf (opposite to (S2)'s $\le 1$ leaf ceiling), and any sound fiber-local matrix-subadditive / $\sqrt{\cdot}$-cover-subadditive aggregation obeys W5B-1 / W5B-2a.
5. **`[Proved]` + `[Exact Certificate]` Theorem W5B-5 (Tuple-Arity Straddling at $r \ge 3$ & Minimum 3-Constraint Parity-Gluing Contradiction):** Two distinct combinatorial thresholds sit at size `3`:
   - *(Tuple arity $r = s + t$):* On an Alice split $A_h = A_0 \sqcup A_1$, an $(s, t)$-body Cartesian product $A_h^s \times B_h^t$ loses exactly $2^s - 2$ straddling cross-child sectors (`0` iff $s = 1$; $\ge 2$ for every $s \ge 2$), defeating any nonnegative additive tuple weight strictly positive on straddling tuples; concurrently, while `0%` of 2-body pairs escape single literal rectangles, `22.2%–50.0%` of distinct unordered 3-body triples $(\{a_1, a_2\}, b)$ escape every literal rectangle $L_{i,c}$.
   - *(Constraint-set cardinality $k = 3$ in pairwise-consistent $\mathbb{F}_2$ parity systems):* In a standalone paper proof over the `Becoming.ParitySystem` / `OverlapGapGluing` model, every 1-constraint and 2-constraint subset of a pairwise-consistent linear system over $\mathbb{F}_2$ glues, whereas the minimum contradiction has `3` constraints (witnessed by $x_0 \oplus x_1 = 0,\; x_1 \oplus x_2 = 0,\; x_2 \oplus x_0 = 1$, where all `6` proper nonempty subsets glue and every global assignment meets at most `2 / 3`).

---

## 1. Setup, Definitions, and Notation

We distinguish notation cleanly between a **composed function** $f \diamond g$ (outer $f : \{0,1\}^m \to \{0,1\}$, inner $g : \{0,1\}^k \to \{0,1\}$, $N = mk$) and a **single-level Boolean function** $h : \{0,1\}^N \to \{0,1\}$:

- **Composed setting ($f \diamond g$):** Set $A_f := f^{-1}(1)$, $B_f := f^{-1}(0)$, $X_{\mathrm{root}} := (f \diamond g)^{-1}(1)$, $Y_{\mathrm{root}} := (f \diamond g)^{-1}(0)$, and $R_{\mathrm{root}} := X_{\mathrm{root}} \times Y_{\mathrm{root}}$. For $a \in A_f$, $b \in B_f$, write outer fibers
  $$\mathrm{fiber}_A(a) := \{X \in X_{\mathrm{root}} : \forall r \in [m],\; g(X^{(r)}) = a_r\}, \qquad \mathrm{fiber}_B(b) := \{Y \in Y_{\mathrm{root}} : \forall r \in [m],\; g(Y^{(r)}) = b_r\}.$$
  For each outer literal $(i, c) \in [m] \times \{0, 1\}$, set $L_{i,c}^f := \{(a,b) \in A_f \times B_f : a_i = c,\; b_i = 1-c\}$ and $R_{i,c} := X_{i,c} \times Y_{i,1-c}$ with $X_{i,c} := \bigsqcup_{a \in A_f : a_i = c} \mathrm{fiber}_A(a)$ and $Y_{i,1-c} := \bigsqcup_{b \in B_f : b_i = 1-c} \mathrm{fiber}_B(b)$.
- **$S_c$-coupled outer-slice edge-weight matrix $W_R^{(\alpha)}$ (matching Gate A [`gate_a_recursive_lambda_spec_lab.py`](../../experiments/narrow-gates-lab/gate_a_recursive_lambda_spec_lab.py)):** Let $E_1(f) := \{(a, b) \in A_f \times B_f : \exists i \in [m],\; a \oplus b = e_i\}$ be the Hamming-1 outer edges. For a protocol rectangle $R = X \times Y \subseteq R_{\mathrm{root}}$, an edge $e = (a, b)$ with $a \oplus b = e_i$, and any agreeing side-block vector $W \in (\{0,1\}^k)^{m-1}$ satisfying $g(W_r) = a_r = b_r$ for all $r \neq i$, the **$S_c$-coupled inner slice** is $(U_W, V_W)$ where $U_W := \{X^{(i)} : X \in X \cap \mathrm{fiber}_A(a),\; X_{-i} = W\}$ and $V_W := \{Y^{(i)} : Y \in Y \cap \mathrm{fiber}_B(b),\; Y_{-i} = W\}$. Define the continuous outer-edge weight and its $\alpha$-power matrix ($\alpha > 0$):
  $$w(e, R) := \max_{W : U_W \neq \emptyset,\, V_W \neq \emptyset} L_{\mathrm{KW}}(U_W, V_W) \quad (0\text{ if none}), \qquad W_R^{(\alpha)}[a, b] := \begin{cases} w((a,b), R)^\alpha & (a,b) \in E_1(f), \\ 0 & \text{otherwise.} \end{cases}$$
  At $R_{\mathrm{root}}$, every $(a, b) \in E_1(f)$ has $w((a,b), R_{\mathrm{root}}) = L(g)$, so $W_{R_{\mathrm{root}}}^{(\alpha)} = L(g)^\alpha M_f$, where $M_f$ is the $0$–$1$ biadjacency matrix of $E_1(f)$. We set $\Psi^{(\alpha)}(R) := \|W_R^{(\alpha)}\|_2^{1/\alpha}$, so $\Psi^{(1)}(R) = 2^{\Lambda_{\mathrm{lin}}(R)}$ and $\Psi^{(1/2)}(R) = 2^{\Lambda_{\mathrm{spec}}(R)}$.
- **Single-level setting ($h : \{0,1\}^N \to \{0,1\}$):** Set $A_h := h^{-1}(1)$, $B_h := h^{-1}(0)$, and literal rectangles $L_{i,c}^h := \{(a,b) \in A_h \times B_h : a_i = c,\; b_i = 1-c\}$ for $i \in [N], c \in \{0,1\}$, with $D_i := L_{i,0}^h \sqcup L_{i,1}^h$.
- **Sound 1-step subadditive KW leaf lower bound ($c_0 = 0$):** A functional $\Psi$ on rectangles $R = X \times Y$ satisfies:
  - **(S1):** $\Psi(X \times Y) \le \Psi(X_0 \times Y) + \Psi(X_1 \times Y)$ for every partition $X = X_0 \sqcup X_1$, and $\Psi(X \times Y) \le \Psi(X \times Y_0) + \Psi(X \times Y_1)$ for every partition $Y = Y_0 \sqcup Y_1$;
  - **(S2):** $\Psi(R_\ell) \le 1$ for every monochromatic KW leaf rectangle $R_\ell$.

  By induction over any KW protocol tree, (S1)+(S2) imply $L_{\mathrm{KW}} \ge \Psi(R_{\mathrm{root}})$.

---

## 2. `[Proved]` Obstruction Theorems (Wall 5B)

### Theorem W5B-1 (Cover-Subadditive & Pairwise Fiber-Local Collapse to $\le 2m \cdot L(g)$) `[Proved]`
1. **(Abstract cover-subadditive collapse):** Let $\Psi$ satisfy (S1)–(S2) on $KW_{f \diamond g}$. Under the hypothesis that $\Psi$ is subadditive on the outer literal cover $R_{\mathrm{root}} = \bigcup_{i=1}^m (R_{i,1} \cup R_{i,0})$, i.e., $\Psi(R_{\mathrm{root}}) \le \sum_{i=1}^m (\Psi(R_{i,1}) + \Psi(R_{i,0}))$, we have
   $$\Psi(R_{\mathrm{root}}) \;\le\; 2m \cdot L(g).$$
2. **(Pairwise fiber-local monotone matrix collapse):** Suppose $\Psi(R) = \Phi(W_R)$ satisfies (S1)–(S2), where:
   - *(Pairwise fiber locality)* $W_R \in \mathbb{R}_{\ge 0}^{A_f \times B_f}$ has each entry $W_R[a, b]$ depending only on $(X \cap \mathrm{fiber}_A(a),\; Y \cap \mathrm{fiber}_B(b))$ (vanishing if either is empty);
   - *(Entrywise monotonicity + matrix subadditivity)* $\Phi : \mathbb{R}_{\ge 0}^{A_f \times B_f} \to \mathbb{R}_{\ge 0}$ satisfies $0 \le U \le V \implies \Phi(U) \le \Phi(V)$ and $\Phi(U + V) \le \Phi(U) + \Phi(V)$.

   Then $\Psi(R_{\mathrm{root}}) \le 2m \cdot L(g)$. Moreover, if $W_{R_{\mathrm{root}}}$ is supported only on $E_1(f)$ and $\Phi(U \oplus V) \le \max(\Phi(U), \Phi(V))$ on row- and column-disjoint direct sums, then
   $$\Psi(R_{\mathrm{root}}) \;\le\; m \cdot L(g).$$

**Proof.**
*Part 1:* Fix $(i, c) \in [m] \times \{0, 1\}$. Every $(X, Y) \in R_{i,c}$ satisfies $g(X^{(i)}) = c \neq 1 - c = g(Y^{(i)})$. For $c = 1$, running an optimal $L(g)$-leaf protocol for $KW_g$ on block $i$ solves $R_{i,1}$ with $L(g)$ valid $KW_{f \diamond g}$ leaves; for $c = 0$, running the De Morgan dual protocol for $KW_{\neg g}$ (which has exact leaf count $L(\neg g) = L(g)$) on block $i$ solves $R_{i,0}$ with $L(g)$ leaves. Applying (S1) inductively and (S2) at each leaf yields $\Psi(R_{i,c}) \le L(g)$ for every $(i, c)$. Summing over all $2m$ literals via the cover-subadditivity hypothesis gives $\Psi(R_{\mathrm{root}}) \le 2m \cdot L(g)$.

*Part 2:* Every $(a, b) \in A_f \times B_f$ has $a \neq b$, so $(a, b) \in L_{i,c}^f$ for some $(i, c)$. On $(a, b) \in L_{i,c}^f$, $X_{i,c} \cap \mathrm{fiber}_A(a) = \mathrm{fiber}_A(a)$ and $Y_{i,1-c} \cap \mathrm{fiber}_B(b) = \mathrm{fiber}_B(b)$, so pairwise fiber locality gives $W_{R_{i,c}}[a, b] = W_{R_{\mathrm{root}}}[a, b]$. Entrywise nonnegativity yields $0 \le W_{R_{\mathrm{root}}} \le \sum_{i=1}^m (W_{R_{i,1}} + W_{R_{i,0}})$. Monotonicity and matrix subadditivity of $\Phi$ imply $\Psi(R_{\mathrm{root}}) \le \sum_{i,c} \Psi(R_{i,c}) \le 2m \cdot L(g)$ by Part 1.

For the Hamming-1 refinement, write $W_{R_{\mathrm{root}}} = \sum_{i=1}^m W^{(i)}$ where $W^{(i)}$ is supported on $E_{1,i}(f) = \{(a,b) \in E_1(f) : a \oplus b = e_i\} = E_{1,i}^{(1)} \sqcup E_{1,i}^{(0)}$ ($E_{1,i}^{(c)} \subseteq L_{i,c}^f$). Rows of $E_{1,i}^{(1)}$ have $a_i = 1$ while rows of $E_{1,i}^{(0)}$ have $a_i = 0$ (row-disjoint); columns have $b_i = 0$ vs. $b_i = 1$ (column-disjoint). Thus $W^{(i)} = W^{(i,1)} \oplus W^{(i,0)}$ with $0 \le W^{(i,c)} \le W_{R_{i,c}}$, so $\Phi(W^{(i)}) \le \max(\Phi(W_{R_{i,1}}), \Phi(W_{R_{i,0}})) \le L(g)$. Summing over $i = 1, \dots, m$ gives $\Psi(R_{\mathrm{root}}) \le m \cdot L(g)$. $\square$

*Exact monotone-norm scope (and non-monotone counterexample):* On $\mathbb{R}_{\ge 0}^{A_f \times B_f}$, entrywise monotonicity holds for:
- **Spectral norm $\|\cdot\|_2$** and **all $\ell_p \to \ell_r$ operator norms** ($p, r \in [1, \infty]$): $\sup_{\|x\|_p=1, \|y\|_{r^*}=1} x^T U y$ is attained on $x, y \ge 0$, which is monotone in $U \ge 0$;
- **Frobenius norm $\|\cdot\|_F$** and **all entrywise $\ell_p$ / max norms** ($p \in [1, \infty]$): monotone entry-by-entry;
- **Even-integer Schatten norms $\|\cdot\|_{S_{2k}}$** ($k \in \mathbb{Z}_{\ge 1}$): $\|U\|_{S_{2k}}^{2k} = \mathrm{tr}((U^T U)^k)$ is a sum of products of $2k$ nonnegative entries of $U$, hence monotone in $U \ge 0$.

By contrast, **nuclear / trace norm $\|\cdot\|_* = \|\cdot\|_{S_1}$ (and general odd/non-even Schatten $S_p$) is NOT entrywise monotone on nonnegative matrices** and is explicitly *excluded* from W5B-1: for $U = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \le \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} = J_2$ entrywise, $\|U\|_* = \sqrt{5} \approx 2.2361 > 2 = \|J_2\|_*$. For Gate A's $\Lambda_{\mathrm{lin}} = \log_2 \|W_R^{(1)}\|_2$, (S1)–(S2) are proved in Gate A Theorem A.1 ([`gate-a-recursive-lambda-spec-beyond-n3.md`](../2026-12-06-narrow-gates/gate-a-recursive-lambda-spec-beyond-n3.md)), so W5B-1 caps $2^{\Lambda_{\mathrm{lin}}(R_{\mathrm{root}})} \le m \cdot L(g)$ (matching $\|M_f\|_2 \le m$).

---

### Theorem W5B-2 (Quadratic Cover Wall $4m^2 \cdot L(g)$ & Refutation of $\Psi^{(\alpha)}$ for $\alpha \in (0, 1/2]$) `[Proved]` + `[Empirical]`
1. **`[Proved]` (W5B-2a — $\sqrt{\cdot}$-cover Wall 5B):** Let $\Psi$ satisfy (S1)–(S2) on $KW_{f \diamond g}$. If $\sqrt{\Psi}$ is subadditive on the outer literal cover—$\sqrt{\Psi(R_{\mathrm{root}})} \le \sum_{i=1}^m (\sqrt{\Psi(R_{i,1})} + \sqrt{\Psi(R_{i,0})})$—then
   $$\Psi(R_{\mathrm{root}}) \;\le\; 4 m^2 \cdot L(g).$$
   If in addition $\Psi(R) = \Phi(W_R)^2$ for pairwise fiber-local $W_R \ge 0$ supported on $E_1(f)$ and entrywise-monotone, matrix-subadditive, direct-sum max-invariant $\Phi$ (still assuming $\Psi$ itself satisfies (S1)–(S2)), then $\Psi(R_{\mathrm{root}}) \le m^2 \cdot L(g)$. *(This is a compositional lift of the $O(n^2)$ barrier for square-root-subadditive formal complexity measures in Hrubeš–Jukna–Kulikov–Pudlák 2010; note that squared norms generally fail (S1) under cross-block splits as shown in Part 2c below.)*
2. **`[Proved]` (W5B-2b — Pure-outer (S1) failure for every $\alpha \in (0, 1/2)$):** For every $\alpha \in (0, 1/2)$ and every non-constant $g$, $\Psi^{(\alpha)}(R) = \|W_R^{(\alpha)}\|_2^{1/\alpha}$ violates (S1) even on a **pure outer split** of $\mathrm{XOR}_2 \diamond g$, with exact parent-to-children ratio $2^{\frac{1}{2\alpha} - 1} > 1$ (e.g., $\sqrt{2}$ at $\alpha = 1/3$).
3. **`[Proved]` + `[Numerical Certificate]` (W5B-2c — Critical $\alpha = 1/2$ refutation):** At $\alpha = 1/2$ ($\Psi^{(1/2)}(R) = \|W_R^{(1/2)}\|_2^2$), (S1) and global leaf soundness BOTH fail on valid KW protocols:
   - *(Direct global soundness refutation `[Numerical Certificate]`):* On `Parity_3<>Parity_3/88leaf_P5xP4`, $\Psi^{(1/2)}(R_{\mathrm{root}}) = \|M_{\mathrm{Parity}_3}\|_2^2 \cdot L(\mathrm{Parity}_3) = 9 \cdot 10 = 90 > 88 = L_{\mathrm{leaves}}(\text{proto})$, directly refuting $L_{\mathrm{KW}} \ge \Psi^{(1/2)}(R_{\mathrm{root}})$ without any step-level analysis; at depth 1, Bob's split violates (S1) by `29.310605` (`73.284271 > 26.649111 + 17.324555`).
   - *(Leaf-optimal 3-layer refutation `[Numerical Certificate]`):* On our freshly synthesized leaf-optimal 64-leaf cross-block protocol `3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal` (grouping bits `(0,1,2,4) ⊕ (3,5,6,7)`), $\Psi^{(1/2)}$ incurs `18` separate (S1) violations (depth-1 Bob excess `14.627417`: `46.627417 > 16.0 + 16.0`).
   - *(Abstract $2 \times 2$ nonnegative matrix witness `[Proved]`):* Because $w(e, R)$ is a *maximum* over slices $W$, entrywise conservation $W_0^{\circ 2} + W_1^{\circ 2} = W_R^{\circ 2}$ does not hold generically on KW splits; however, even in the idealized entrywise-conserving matrix setting, there exist splits violating $\|W_R\|_2^2 \le \|W_0\|_2^2 + \|W_1\|_2^2$:
     $$W_R = \begin{pmatrix} \sqrt{10} & \sqrt{10} \\ \sqrt{10} & \sqrt{10} \end{pmatrix}, \quad W_0 = \begin{pmatrix} \sqrt{5} & \sqrt{10} \\ 0 & \sqrt{5} \end{pmatrix}, \quad W_1 = \begin{pmatrix} \sqrt{5} & 0 \\ \sqrt{10} & \sqrt{5} \end{pmatrix} \implies \|W_0\|_2^2 + \|W_1\|_2^2 = 20 + 10\sqrt{3} \approx 37.320508 < 40 = \|W_R\|_2^2.$$
     *(Boundary note: unequal edge-split ratios $u_0 v_1 \neq u_1 v_0$ alone do NOT suffice for a violation—on the single-row counterexample $W_R = [\sqrt{2}, \sqrt{2}]$, $W_0 = [1, \sqrt{2}]$, $W_1 = [1, 0]$, $u_0 v_1 = 0 \neq 2 = u_1 v_0$ yet $\|W_0\|_2^2 + \|W_1\|_2^2 = 3 + 1 = 4 = \|W_R\|_2^2$ because the top eigenvalue equals the conserved trace.)*
   - *(2-step cross-block routing gadget `[Proved]` routing / `[Empirical]` violations):* For any composition $f \diamond g$ ($m \ge 2$), the 2-step Alice+Bob split $S(X) = g(X^{(0)}) \oplus X^{(1)}_0$, $T(Y) = g(Y^{(0)}) \oplus Y^{(1)}_0$ routes $100\%$ of direction-$0$ $S_c$-slices to mismatched grandchildren ($S \neq T$), $100\%$ of directions $i \ge 2$ to matched grandchildren ($S = T$), and splits direction-$1$ slices according to $X^{(1)}_0 = Y^{(1)}_0$. Empirically, this gadget triggers depth-1 (S1) violations of $\Psi^{(1/2)}$ on `9 / 9` tested high-$\gamma_2$ and 3-layer compositions (`§3.1`).
4. **`[Open]` Intermediate exponent range $\alpha \in (1/2, 1)$:** Neither proved nor refuted here for $\Psi^{(\alpha)}$.

**Proof.**
*Part 2a:* As in W5B-1, $\Psi(R_{i,c}) \le L(g) \implies \sqrt{\Psi(R_{i,c})} \le \sqrt{L(g)}$, so summing over $2m$ literals gives $\sqrt{\Psi(R_{\mathrm{root}})} \le 2m \sqrt{L(g)}$, i.e., $\Psi(R_{\mathrm{root}}) \le 4m^2 L(g)$ (and $m^2 L(g)$ for $\Psi = \Phi(W)^2$ on $E_1(f)$ via W5B-1's row/column-disjoint direct sum).

*Part 2b:* On $\mathrm{XOR}_2 \diamond g$, $W_{R_{\mathrm{root}}}^{(\alpha)} = L(g)^\alpha \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ gives $\Psi^{(\alpha)}(R_{\mathrm{root}}) = 2^{1/\alpha} L(g)$. Splitting $A_f = \{01\} \sqcup \{10\}$ yields $W_{R_c}^{(\alpha)} = L(g)^\alpha (1, 1)$ with norm $\sqrt{2} L(g)^\alpha$, so $\Psi^{(\alpha)}(R_0) + \Psi^{(\alpha)}(R_1) = 2 \cdot 2^{1/(2\alpha)} L(g) < 2^{1/\alpha} L(g)$ iff $\alpha < 1/2$.

*Part 2c (abstract $2 \times 2$ + 2-step routing):* For $W_0 = \begin{pmatrix} \sqrt{5} & \sqrt{10} \\ 0 & \sqrt{5} \end{pmatrix}$, $W_0^T W_0 = \begin{pmatrix} 5 & \sqrt{50} \\ \sqrt{50} & 15 \end{pmatrix}$ has trace $20$, determinant $25$, largest eigenvalue $10 + 5\sqrt{3}$, and symmetrically for $W_1$, giving $\|W_0\|_2^2 + \|W_1\|_2^2 = 20 + 10\sqrt{3} < 40$. For the 2-step gadget: on a direction-$0$ $S_c$-pair, $X_{-0} = Y_{-0}$ fixes $X^{(1)}_0 = Y^{(1)}_0$ while $g(X^{(0)}) \neq g(Y^{(0)})$, forcing $S(X) \neq T(Y)$; on directions $i \ge 2$, $X_{-i} = Y_{-i}$ fixes both blocks $0, 1$, forcing $S(X) = T(Y)$; on direction $1$, $g(X^{(0)}) = g(Y^{(0)})$ gives $S(X) = T(Y) \iff X^{(1)}_0 = Y^{(1)}_0$. $\square$

---

### Theorem W5B-3 (Generalized $L^{q^*} \to L^q$ Adversary $\mathrm{Adv}_q(h)^q$, $q \ge 2$) `[Proved]` + `[Open]`
For any non-constant Boolean function $h : \{0,1\}^N \to \{0,1\}$ with $A_h = h^{-1}(1)$, $B_h = h^{-1}(0)$, and any $q \ge 2$ with conjugate $q^* = \frac{q}{q-1} \in (1, 2]$, define
$$\mathrm{Adv}_q(h)^q := \sup_{M \in \mathbb{R}_{\ge 0}^{A_h \times B_h} \setminus \{0\}} \frac{\|M\|_{q^* \to q}^q}{\max_{i \in [N],\, c \in \{0,1\}} \|M \circ L_{i,c}^h\|_{q^* \to q}^q}, \qquad \|M\|_{q^* \to q} := \sup_{\|x\|_{q^*}=1,\,\|y\|_{q^*}=1} x^T M y.$$
1. **`[Proved]` Exact 1-step subadditivity ($c_0 = 0$) & leaf bound:** For every $M \ge 0$ and $q \ge 2$, $\mu_M^{(q)}(R) := \|M|_R\|_{q^* \to q}^q$ satisfies (S1) on all Alice and Bob splits, yielding $L_{\mathrm{KW}}(h) \ge \mathrm{Adv}_q(h)^q$.
2. **`[Proved]` Minkowski–Špalek–Szegedy bound:** For all $q \ge 2$, $\mathrm{Adv}_q(h) \le \mathrm{Adv}_2(h) \le N$.
3. **`[Proved]` Mixed-norm Riesz–Thorin inequality:** For every $p \ge 1$ and every $M \in \mathbb{R}_{\ge 0}^{A_h \times B_h}$,
   $$\|M\|_{(2p)^* \to 2p}^{2p} \;\le\; N^2 \cdot \max_{i,c} \|M \circ L_{i,c}^h\|_{p^* \to p}^{2p}.$$
   *(Explicitly: this is a mixed-norm bound—it does NOT upper-bound $\mathrm{Adv}_{2p}(h)^{2p}$, whose denominator uses the smaller norm $\|M \circ L_{i,c}^h\|_{(2p)^* \to 2p} \le \|M \circ L_{i,c}^h\|_{p^* \to p}$.)*
4. **`[Proved]` Biregular uniform identity & single-corner cap:** For any $(D_A, D_B)$-biregular $0$–$1$ matrix $M$ with edge density $\delta = |E|/(|A_h||B_h|) \in (0, 1]$, $(x_{\mathrm{unif}}^T M y_{\mathrm{unif}})^q = \delta^{q-2}(D_A D_B)$, while for every column $b \in B_h$, $\|M e_b\|_q^q \le N \cdot \max_{i,c} \|(M \circ L_{i,c}^h) e_b\|_q^q$.
5. **`[Open]` Non-uniform $q > 2$ asymptotic ceiling:** Whether $\mathrm{Adv}_q(h)^q \le O(N^2)$ (or $\le \mathrm{Adv}_2(h)^2$) holds for arbitrary $M \ge 0$ at $q > 2$ remains open; our lab reports heuristic lower bounds only (`§3.2`).

**Proof.**
*Part 1:* On an Alice split $A' = A_0 \sqcup A_1$, write $M|_R = \begin{pmatrix} M_0 \\ M_1 \end{pmatrix}$. For any $y$ with $\|y\|_{q^*} = 1$, $\|(M|_R) y\|_q^q = \|M_0 y\|_q^q + \|M_1 y\|_q^q \le \|M_0\|_{q^* \to q}^q + \|M_1\|_{q^* \to q}^q$. Taking $\sup_{\|y\|_{q^*}=1}$ gives Alice (S1); duality $\|N\|_{q^* \to q} = \|N^T\|_{q^* \to q}$ gives Bob (S1). Inducting over any KW protocol tree with leaves $R_s \subseteq L_{i_s, c_s}^h$ and using entrywise monotonicity of $\|\cdot\|_{q^* \to q}$ on $0 \le M|_{R_s} \le M \circ L_{i_s, c_s}^h$ gives $\|M\|_{q^* \to q}^q \le L_{\mathrm{KW}}(h) \cdot \max_{i,c} \|M \circ L_{i,c}^h\|_{q^* \to q}^q$.

*Part 2:* First, recall $\mathrm{Adv}_2(h) = \sup_{M \ge 0} \|M\|_2 / \max_i \|M \circ D_i\|_2$. Since $D_i = L_{i,0}^h \sqcup L_{i,1}^h$ is a row- and column-disjoint direct sum, $\|M \circ D_i\|_2 = \max_{c \in \{0,1\}} \|M \circ L_{i,c}^h\|_2$, matching our denominator at $q = 2$. Furthermore, choosing uniform dual weights $p_a(i) = q_b(i) = 1/N$ gives $\sum_{i: a_i \neq b_i} \sqrt{p_a(i) q_b(i)} \ge 1/N$ for all $(a,b) \in A_h \times B_h$, proving $\mathrm{Adv}_2(h) \le N$ by Špalek–Szegedy (2006) minimax duality. Now let $M \ge 0$ satisfy $\max_{i,c} \|M \circ L_{i,c}^h\|_{q^* \to q} = 1$, let $\|x\|_{q^*} = \|y\|_{q^*} = 1$ achieve $\alpha = x^T M y = \|M\|_{q^* \to q}$, and let $(p_a(i), q_b(i))$ be an optimal Špalek–Szegedy dual weight scheme ($\sum_i p_a(i) = \sum_i q_b(i) = 1$, $\sum_{i: a_i \neq b_i} \sqrt{p_a(i) q_b(i)} \ge \mathrm{Adv}_2(h)^{-1}$). Setting $u^{(i,c)}_a := x_a \sqrt{p_a(i)}$ on $A_{i,c}$ and $v^{(i,c)}_b := y_b \sqrt{q_b(i)}$ on $B_{i,1-c}$:
$$\frac{\alpha}{\mathrm{Adv}_2(h)} \le \sum_{i,c} (u^{(i,c)})^T (M \circ L_{i,c}^h) v^{(i,c)} \le \sum_{i,c} \|u^{(i,c)}\|_{q^*} \|v^{(i,c)}\|_{q^*} \le \left(\sum_{i,c} \|u^{(i,c)}\|_{q^*}^2\right)^{1/2} \left(\sum_{i,c} \|v^{(i,c)}\|_{q^*}^2\right)^{1/2}.$$
Because $q \ge 2$, $r := 2/q^* = 2(q-1)/q \ge 1$. Applying Minkowski's inequality in $\ell_r$ to $\mathbf{v}_a(i,c) := \mathbf{1}_{a \in A_{i,c}} p_a(i)^{q^*/2}$ (where $\|\mathbf{v}_a\|_r^r = \sum_i p_a(i) = 1$):
$$\left(\sum_{i,c} \|u^{(i,c)}\|_{q^*}^2\right)^{1/r} = \left\| \sum_{a \in A_h} x_a^{q^*} \mathbf{v}_a \right\|_r \le \sum_{a \in A_h} x_a^{q^*} \|\mathbf{v}_a\|_r = 1.$$
Symmetrically $\sum_{i,c} \|v^{(i,c)}\|_{q^*}^2 \le 1$, proving $\alpha \le \mathrm{Adv}_2(h) \le N$.

*Part 3:* Normalize $\max_{i,c} \|M \circ L_{i,c}^h\|_{p^* \to p} = 1$. Testing on a single column $e_b$ gives $\sum_{a: a_i \neq b_i} M_{ab}^p = \|(M \circ L_{i, 1-b_i}^h) e_b\|_p^p \le 1$ for every $i \in [N]$. Summing over $i = 1, \dots, N$ (covering every $a \in A_h$ since $a \neq b$) gives $\sum_a M_{ab}^p \le N$, hence $\|M\|_{1 \to p} \le N^{1/p}$; symmetrically $\|M\|_{p^* \to \infty} = \|M^T\|_{1 \to p} \le N^{1/p}$. Because $M \ge 0$, the real Riesz–Thorin interpolation theorem holds with constant $1$ (the $\ell_p \to \ell_r$ operator norm of a nonnegative matrix over $\mathbb{R}$ equals its complex $\ell_p \to \ell_r$ norm), yielding at $\theta = 1/2$ ($\frac{1}{p_{1/2}} = 1 - \frac{1}{2p} = \frac{1}{(2p)^*}$, $\frac{1}{r_{1/2}} = \frac{1}{2p}$): $\|M\|_{(2p)^* \to 2p} \le \|M\|_{1 \to p}^{1/2} \|M\|_{p^* \to \infty}^{1/2} \le N^{1/p}$. Raising to the $2p$-th power gives $\|M\|_{(2p)^* \to 2p}^{2p} \le N^2$.

*Part 4:* With $x_{\mathrm{unif}} = |A_h|^{-1/q^*} \mathbf{1}_{A_h}$, $y_{\mathrm{unif}} = |B_h|^{-1/q^*} \mathbf{1}_{B_h}$, and $|E| = |A_h| D_A = |B_h| D_B$, $(x_{\mathrm{unif}}^T M y_{\mathrm{unif}})^q = |E|^q (|A_h||B_h|)^{1-q} = \delta^{q-2}(D_A D_B)$. For any $b \in B_h$, $\|M e_b\|_q^q = \sum_{a \in A_h} M_{ab}^q \le \sum_{i=1}^N \sum_{a: a_i \neq b_i} M_{ab}^q \le N \max_{i,c} \|(M \circ L_{i,c}^h) e_b\|_q^q$. $\square$

---

### Theorem W5B-4 (Geometric Capacity Obstruction: NG1 B1 `MeanWidthCapacity` & $W_1$-Agree) `[Proved]`
1. **(Unanchored `MeanWidthCapacity` fails disjoint splits):** Any functional vanishing on singletons and positive on 2-point sets violates (S1) on disjoint splits; in particular, for any injective $\iota : \{0,1\}^m \hookrightarrow \mathbb{R}^d$, $W(\{\iota(a_0), \iota(a_1)\}) = \mathbb{E}_{u \sim S^{d-1}}[|\langle u, \iota(a_0)-\iota(a_1)\rangle|] > 0 = W(\{\iota(a_0)\}) + W(\{\iota(a_1)\})$.
2. **(Anchored `MeanWidthCapacity` restores Alice-(S1) yet collapses to $\le \frac{m}{m-1}$ on cube faces):** Fix $z_0 \in \mathbb{R}^d$ and define the unnormalized single-sided set functional $\widetilde{W}_{z_0}(S) := W(S \cup \{z_0\})$.
   - *(Exact (S1) restoration):* Because $(S_0 \cup \{z_0\}) \cap (S_1 \cup \{z_0\}) \supseteq \{z_0\} \neq \emptyset$ and $W(\{z_0\}) = 0$, NG1 B1's intersecting-hull submodularity yields $\widetilde{W}_{z_0}(S_0 \cup S_1) \le \widetilde{W}_{z_0}(S_0) + \widetilde{W}_{z_0}(S_1)$ for all subsets $S_0, S_1$ (disjoint or overlapping).
   - *(Hypercube literal-face collapse):* On $\{0,1\}^m \subset \mathbb{R}^m$ with $z_0 = 0^m$ and any literal half-cube $A_{i,1} = \{a \in \{0,1\}^m : a_i = 1\}$,
     $$\frac{\widetilde{W}_{0^m}(\{0,1\}^m)}{\widetilde{W}_{0^m}(A_{i,1})} \;\le\; \frac{m}{m - 1} \;\le\; 2 \qquad (\forall m \ge 2).$$
   - *(Conditional compositional collapse):* Any sound KW leaf bound $\Psi$ on $KW_{f \diamond g}$ satisfying (S1)–(S2) that inherits outer literal-cover subadditivity from $\widetilde{W}_{z_0}$ obeys $\Psi(R_{\mathrm{root}}) \le 2m \cdot L(g)$ by Theorem W5B-1.
3. **(Pairwise $W_1$-agree leaf non-vanishing & conditional cover collapse):** At every valid KW leaf $R_\ell = X_\ell \times Y_\ell$ outputting coordinate $t$, every $(X, Y) \in R_\ell$ has $X_t \neq Y_t$, so the Hamming 1-Wasserstein distance between ANY distributions $\mu_A$ on $X_\ell$ and $\mu_B$ on $Y_\ell$ obeys $W_1(\mu_A, \mu_B) \ge 1$—pointing opposite to (S2)'s leaf normalization $\Psi(R_\ell) \le 1$. Any sound re-normalized pairwise fiber-local $W_1$ aggregation satisfying (S1)–(S2) is capped by Theorem W5B-1 ($\le 2m \cdot L(g)$) or W5B-2a ($\le 4m^2 \cdot L(g)$).

**Proof.**
*Part 1:* Immediate from $W(\{p\}) = 0$ and $W(\{p, q\}) > 0$ for $p \neq q$.

*Part 2:* For each $u \in S^{m-1}$, the directional width of $[0,1]^m$ is $\sum_{j=1}^m |u_j|$, whereas the directional width of $A_{i,1} = \{1\} \times \{0,1\}^{m-1}$ is $\sum_{j \neq i} |u_j|$. Adjoining $0^m$ cannot decrease directional width, so $\widetilde{W}_{0^m}(A_{i,1}) \ge W(A_{i,1}) = \mathbb{E}_{u \sim S^{m-1}}[\sum_{j \neq i} |u_j|] = \frac{m-1}{m} \widetilde{W}_{0^m}(\{0,1\}^m)$ by coordinate symmetry of $S^{m-1}$.

*Part 3:* By Kantorovich–Rubinstein duality, the 1-Lipschitz function $\phi(z) := z_t$ on $(\{0,1\}^N, d_H)$ yields $W_1(\mu_A, \mu_B) \ge |\int \phi\, d\mu_A - \int \phi\, d\mu_B| = |c - (1 - c)| = 1$. $\square$

---

### Theorem W5B-5 (Tuple-Arity Straddling at $r \ge 3$ & Minimum 3-Constraint Parity-Gluing Contradiction) `[Proved]`
We separate two distinct combinatorial barriers (each at threshold `3` in its own parameter):

1. **(Tuple arity $r = s + t$ — straddling cross-child sectors on $A_h^s \times B_h^t$):** Under an Alice split $A_h = A_0 \sqcup A_1$, the $(s, t)$-tuple space ($s, t \ge 1$, tuple arity $r = s + t$) decomposes as
   $$A_h^s \times B_h^t = (A_0^s \times B_h^t) \sqcup (A_1^s \times B_h^t) \sqcup \bigsqcup_{\sigma \in \{0,1\}^s \setminus \{0^s, 1^s\}} (A_{\sigma_1} \times \dots \times A_{\sigma_s} \times B_h^t),$$
   losing exactly **$2^s - 2$ straddling cross-child sectors** (and $2^t - 2$ on a Bob split). Thus:
   - $r = 2$ ($s = t = 1$) is the unique tuple arity with zero straddling sectors on single-level splits $A_h = A_0 \sqcup A_1$ (necessary for additive entrywise splitting of $A_h \times B_h$ without cross-sectors; note that nonlinear powers still fail (S1) by W5B-2b/2c, and fiber-level Alice splits on $f \diamond g$ share outer rows $A_f$).
   - Every tuple arity $r \ge 3$ ($\max(s, t) \ge 2$) incurs $\ge 2$ straddling sectors (losing fraction $1 - 2^{1-s} \ge 1/2$ on balanced splits), so **no nonnegative additive tuple-weight sum** $\Psi(R) = \sum_{\tau \in R^{(s,t)}} \omega(\tau)$ that puts positive weight on straddling tuples can satisfy (S1).
2. **(Constraint-set cardinality $k = 3$ in pairwise-consistent $\mathbb{F}_2$ parity systems — standalone paper proof):** Let $S$ be a finite system of linear constraints $v_j^T x = c_j$ over $\mathbb{F}_2$ (as modeled by `Becoming.ParitySystem` in `OverlapGapGluing/LocalGlobalGluing.lean`; note that the pairwise-consistency premise and minimum-size theorem below are proved on paper here and are not in that Lean file). Assume $S$ is *pairwise consistent*: no single constraint is $0 = 1$, and no two constraints have $v_j = v_\ell$ with $c_j \neq c_\ell$. Then every 1-constraint and 2-constraint subset of $S$ admits a global solution (glues), while the minimum unsatisfiable subset size is **`3`**, witnessed by $x_0 \oplus x_1 = 0,\; x_1 \oplus x_2 = 0,\; x_2 \oplus x_0 = 1$ (all `6` proper nonempty subsets glue; every assignment in $\{0,1\}^3$ satisfies at most `2 / 3` constraints).
3. **(Single-literal cover escape at tuple arity $r = 3$):** Every 2-body pair $(a, b) \in A_h \times B_h$ lies in at least one literal rectangle $L_{i,c}^h$ (`0%` uncoverable). By contrast, an unordered 3-body triple $(\{a_1, a_2\}, b)$ ($a_1 \neq a_2 \in A_h$, $b \in B_h$) escapes **every** single literal rectangle $L_{i,c}^h$ iff $(a_1 \oplus b) \land (a_2 \oplus b) = 0$.

**Proof.**
*Part 1:* Expanding $(A_0 \sqcup A_1)^s$ yields $2^s$ disjoint Cartesian products; removing $A_0^s$ and $A_1^s$ leaves $2^s - 2$ straddling sectors. Any nonnegative additive weight sum $\sum_{\tau} \omega(\tau)$ with $\omega(\tau^*) > 0$ on some straddling $\tau^*$ strictly exceeds the sum over the two children by $\sum_{\tau \text{ straddling}} \omega(\tau) \ge \omega(\tau^*) > 0$, violating (S1).

*Part 2:* One constraint $v_1^T x = c_1$ ($v_1 \neq 0$) has $2^{n-1} \ge 1$ solutions. Two constraints $v_1^T x = c_1, v_2^T x = c_2$ either have $v_1 = v_2$ and $c_1 = c_2$ (by pairwise consistency, $2^{n-1}$ solutions) or are $\mathbb{F}_2$-linearly independent ($2^{n-2} \ge 1$ solutions). Thus any contradiction requires $\ge 3$ constraints; the 3-cycle $x_0 \oplus x_1 = 0,\; x_1 \oplus x_2 = 0,\; x_2 \oplus x_0 = 1$ sums to $0 = 1$, has no solution in $\{0,1\}^3$, and satisfies at most $2$ of $3$ equations on every assignment.

*Part 3:* $(a_1, b), (a_2, b) \in L_{i,c}^h \iff a_{1,i} = a_{2,i} = c \neq b_i \iff ((a_1 \oplus b) \land (a_2 \oplus b))_i = 1$. $\square$

---

## 3. `[Exact Certificate]` + `[Numerical Certificate]` + `[Empirical]` Verification Ledger

Running [`krw3_wall5b_lab.py`](../../experiments/krw3-beyond-cubic-lab/krw3_wall5b_lab.py) and [`test_krw3_wall5b_lab.py`](../../experiments/krw3-beyond-cubic-lab/test_krw3_wall5b_lab.py) under `python3 -B -O -W error` produces a deterministic byte-for-byte [`results/krw3_wall5b_report.json`](../../experiments/krw3-beyond-cubic-lab/results/krw3_wall5b_report.json) and independently recomputes all headline witnesses (`6 / 6` unittest OK).

### 3.1 Protocol Zoo Audit — Foregrounding the Two Leaf-Optimal Killers (`22` Verified Protocols)

*(Note: The `≤ m L(g)` and `≤ m² L(g)` root caps follow directly from the degree bound $\|M_f\|_2 \le m$; the substantive tests below are the exact leaf-soundness refutation `90 > 88` and the `(S1)` violation counts across canonical vs. cross-block protocols. All `3L_*` rows evaluate a 3-layer composition $f \diamond g \diamond h$ at the 2-layer cut $(f \diamond g) \diamond h$ with $m = 4, k = 2$.)*

| Instance (exact JSON key) | `(m, k, N)` | Leaves | `α=1` root / viol (`m L(g)` cap) | `α=1/2` root / viol / max excess (`m² L(g)` cap) | `α=1/3` viol |
|---|---|---:|---|---|---:|
| **`Parity_3<>Parity_3/88leaf_P5xP4`** *(leaf-optimal killer)* | `(3,3,9)` | **`88`** | `30.0` / `0` (`30`) | **`90.0 (> 88!)`** / **`6`** / **`29.3106`** (`90`) | `24` |
| **`3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal`** *(leaf-optimal killer)* | `(4,2,8)` | **`64`** | `16.0` / `0` (`16`) | `64.0` / **`18`** / **`14.6274`** (`64`) | `30` |
| `Parity_3<>Parity_3/canonical_100leaf` | `(3,3,9)` | `100` | `30.0` / `0` (`30`) | `90.0` / `0` / `0.0` (`90`) | `9` |
| `3L_Parity2<>Parity2<>Parity2/canonical_64leaf` | `(4,2,8)` | `64` | `16.0` / `0` (`16`) | `64.0` / `0` / `0.0` (`64`) | `15` |
| `NPN_0x1bd8<>Parity_2/canonical` | `(4,2,8)` | `40` | `8.0` / `0` (`16`) | `16.0` / `0` / `0.0` (`64`) | `5` |
| `NPN_0x1bd8<>Parity_2/adv_2step_aniso` | `(4,2,8)` | `136` | `8.0` / `0` (`16`) | `16.0` / **`2`** / **`0.3701`** (`64`) | `10` |
| `NPN_0x177e<>Parity_2/canonical` | `(4,2,8)` | `48` | `9.798` / `0` (`16`) | `24.0` / `0` / `0.0` (`64`) | `9` |
| `NPN_0x177e<>Parity_2/adv_2step_aniso` | `(4,2,8)` | `156` | `9.798` / `0` (`16`) | `24.0` / **`2`** / **`4.3723`** (`64`) | `18` |
| `Mod3_4<>Parity_2/canonical` | `(4,2,8)` | `64` | `12.649` / `0` (`16`) | `40.0` / `0` / `0.0` (`64`) | `12` |
| `Mod3_4<>Parity_2/adv_2step_aniso` | `(4,2,8)` | `232` | `12.649` / `0` (`16`) | `40.0` / **`2`** / **`5.7209`** (`64`) | `24` |
| `MUX_3<>Parity_3/canonical` | `(3,3,9)` | `40` | `16.180` / `0` (`30`) | `26.180` / `0` / `0.0` (`90`) | `2` |
| `MUX_3<>Parity_3/adv_2step_aniso` | `(3,3,9)` | `130` | `16.180` / `0` (`30`) | `26.180` / **`2`** / **`1.8078`** (`90`) | `4` |
| `Parity_2<>NPN_0x1bd8/adv_2step_aniso` | `(2,4,8)` | `126` | `20.0` / `0` (`20`) | `40.0` / **`2`** / **`7.8176`** (`40`) | `8` |
| `Parity_2<>NPN_0x177e/adv_2step_aniso` | `(2,4,8)` | `140` | `24.0` / `0` (`24`) | `48.0` / **`2`** / **`10.2293`** (`48`) | `8` |
| `3L_XOR2<>AND2<>XOR2/adv_2step_aniso` | `(4,2,8)` | `104` | `11.314` / `0` (`16`) | `32.0` / **`2`** / **`8.1996`** (`64`) | `16` |
| `3L_AND2<>XOR2<>XOR2/adv_2step_aniso` | `(4,2,8)` | `104` | `11.314` / `0` (`16`) | `32.0` / **`2`** / **`1.6569`** (`64`) | `16` |
| `3L_XOR2<>XOR2<>AND2/adv_2step_aniso` | `(4,2,8)` | `92` | `8.0` / `0` (`8`) | `32.0` / **`2`** / **`3.1395`** (`32`) | `26` |

*(The remaining `5` canonical protocols—`Parity_2<>NPN_0x1bd8/canonical`, `Parity_2<>NPN_0x177e/canonical`, `3L_XOR2<>AND2<>XOR2/canonical`, `3L_AND2<>XOR2<>XOR2/canonical`, `3L_XOR2<>XOR2<>AND2/canonical`—all have `0` violations at $\alpha \in \{1, 1/2\}$ and `3..15` violations at $\alpha = 1/3$; full `22`-row ledger in JSON.)*

### 3.2 `Adv_q` Heuristic Lower Bounds (`W5B-3`), Geometric Capacity (`W5B-4`), and Arity-$3$ Census (`W5B-5`)

*(Important: Column 4 reports **heuristic lower bounds** from `approx_norm_qstar_to_q` + 24-step ascent, NOT upper bounds on $\mathrm{Adv}_q^q$; Column 7 counts **ordered** $(s=2, t=1)$ tuples with repetition on the largest non-trivial Alice split, whereas Column 8 counts **unordered distinct** Alice pairs $(\{a_1, a_2\}, b)$ across $A_h \times B_h$.)*

| Function | Exact DP $L$ | Certified $\mathrm{Adv}_2^2$ bracket | Heuristic LB $\mathrm{Adv}_2^2$ / $\mathrm{Adv}_3^3$ / $\mathrm{Adv}_4^4$ (`0` sanity viol.) | Unanch. MW viol. (`f⁻¹(1)`) | Anch. MW viol. / root÷lit (`f⁻¹(1)`) | Ordered `(s=2,t=1)` straddling (Alice split, `|B|`) | Unordered distinct `r=3` literal-uncoverable |
|---|---:|---|---|---:|---|---|---|
| `Parity_3` | `10` | `[9.000, 9.000]` | `9.000` / `7.745` / `6.147` | `3` | `0` / `1.316` | `50.0%` (`32/64`, `[2,2]`, `4`) | `12 / 24` (`50.0%`) |
| `MUX_3` | `4` | `[4.000, 4.000]` | `3.002` / `2.513` / `2.351` | `1` | `0` / `1.089` | `50.0%` (`32/64`, `[2,2]`, `4`) | `6 / 24` (`25.0%`) |
| `NPN_0x1bd8` | `10` | `[6.248, 6.253]` | `5.424` / `3.710` / `3.752` | `3` | `0` / `1.252` | `46.9%` (`180/384`, `[3,5]`, `6`) | `72 / 224` (`32.1%`) |
| `NPN_0x177e` | `12` | `[7.995, 8.003]` | `6.000` / `4.528` / `4.004` | `1` | `0` / `1.271` | `42.0%` (`210/500`, `[3,7]`, `5`) | `60 / 270` (`22.2%`) |
| `Mod3_4` | `16` | `[11.213, 11.313]` | `10.000` / `8.392` / `6.610` | `6` | `0` / `1.110` | `48.0%` (`72/150`, `[2,3]`, `6`) | `36 / 110` (`32.7%`) |

- **Exact DP certification of `Mod3_4` (`[Exact Certificate]`):** `solve_exact_demorgan_leaves(Mod3_4, max_leaves=15)` returns `None` and `max_leaves=16` returns a verified 16-leaf formula (`L(Mod3_4) = 16` exact).
- **Exact 2D/3D `MeanWidthCapacity` polytopes (`NG1 B1` exact, `[Exact Certificate]`):** 2D square/edge = `2.0` (anchored `1.171573 < 2.0`); 3D cube/face = `1.5` (anchored `1.202028 <= 1.5`). On the $m = 2..6$ coordinate-symmetric quadrature sweep (where unanchored face ratio $= m/(m-1)$ holds by symmetry construction), the anchored ratios lie in `1.147..1.203 < m/(m-1)`.
- **Pairwise Hamming $W_1$ leaf audit:** `min_leaf_hamming_w1_lower_bound = 1.0` across `88/88` leaves of `88leaf_P5xP4` and `40/40` leaves of `NPN_0x1bd8<>Parity_2` (reflecting Kantorovich–Rubinstein duality on valid KW leaves).
- **3-cycle parity-system witness (`[Exact Certificate]`):** All `3` singleton subsets and all `3` pair subsets (`6 / 6` proper nonempty subsets of the 3-cycle) admit global solutions, while the full 3-cycle has `0 / 8` global solutions and max satisfaction `2 / 3`.

---

## 4. `[Open]` Two Routes Not Closed by Wall 5B (Rule 2 Honesty)

Wall 5B obstructs cover-subadditive, pairwise fiber-local monotone, and anchored geometric leaf potentials at $\le O(m^2 \cdot L(g))$. Two prominent routes in the literature are **not** closed by Theorems W5B-1–W5B-5 (without claiming these are the only possible routes):

1. **Non-convex global $r \ge 3$ / holonomy / shrinkage formal measures:** A leaf-sum formal measure surpassing $O(m^2 \cdot L(g))$ must violate $\sqrt{\cdot}$-cover subadditivity across the $2m$ outer literals and avoid additive straddling loss on $r \ge 3$ tuples (for instance, global non-convex measures where cutting straddling multi-body or parity-gluing obstructions forces surviving structure in at least one child, as in Håstad–Tal random-restriction shrinkage or two-stage non-convex switches).
2. **Single-trajectory top-down predictability walks:** Dinur–Meir (2018) and Meir (FOCS 2023) bypass leaf-sum aggregation altogether via a single adversarial root-to-leaf walk in the $\theta = \infty$ min-entropy / predictability limit, leaving **Obstacle 1** (controlling cross-block false-block shortcuts along a single walk on standard $KW_{f \diamond g}$) as the active frontier.

*Non-entailment & open boundaries (`Finite ⊭ Eternal`):* Finite `c0 = 0` checks never prove asymptotic `c0 = O(1)`; $\Psi^{(\alpha)}$ for $\alpha \in (1/2, 1)$ and the general non-uniform asymptotic ceiling of $\mathrm{Adv}_q(h)^q$ for $q > 2$ remain `[Open]`.

---

## 5. Reproduction (`EXACT_LEAN=0`)

```bash
python3 -B -O -W error experiments/krw3-beyond-cubic-lab/krw3_wall5b_lab.py
python3 -B -O -W error -m unittest discover -s experiments/krw3-beyond-cubic-lab -v
```
