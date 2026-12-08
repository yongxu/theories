# Stage 2 Left-Arm Audit: Part I of `Exotic four-spheres detected by Khovanov homology`

> **Target Audited:** Part I (Sections 2–3, pp. 10–28) of OpenAI Family 381's 177-page preprint *Exotic four-spheres detected by Khovanov homology* (commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, Dec 4, 2026).  
> **Verifier Script:** [src/khovanov_part1_verifier.py](src/khovanov_part1_verifier.py) (dependency-free Python 3.11 stdlib, exact $\mathbb{Q}$, $\mathbb{F}_p$, and Laurent-polynomial arithmetic)  
> **Raw Output Ledger:** [outputs/khovanov_part1_verification.json](outputs/khovanov_part1_verification.json)

---

## 1. Executive Audit Verdict

1. **Part I Algebraic, Group-Theoretic & Matrix Backbone (`计算已核`): 5/5 Modules Passed.**
   Every explicit numerical table, slope conservation, polygon monodromy, $\mathrm{SL}_2$ double-twist identity, active $T(2, p)$ representation, characteristic-zero / mod-101 binary-quartic invariant, and matched-pin Jacobian claim in Part I (pp. 10–28) passes independent exact verification with zero discrepancies.
2. **Independent Discovery / Precision Note on $\deg(j) = 36$ (Page 26):**
   In the specialization `(q, Q, h, H') = (2, 3, 1, 2)`, exact $\mathbb{Q}[T]$ arithmetic shows $\deg(4 i^3) = 36$ while the discriminant $4 i^3 - j_4^2$ has degree **`34`** (the leading $T^{36}$ and $T^{35}$ terms cancel, placing a pole of order $2$ of $j(T)$ at $T = \infty$). Because we directly verified $\gcd_{\mathbb{Q}[T]}(i, j_4) = 1$, $\gcd(4 i^3, 4 i^3 - j_4^2) = 1$, so the rational map $j = 1728 \cdot 4 i^3 / (4 i^3 - j_4^2)$ still attains exact total degree $\max(36, 34) = 36$ across all four `(q^{\pm 1}, Q^{\pm 1})` translates, confirming Page 26's bound $12 \chi(\mathcal{O}) \ge \deg(j) = 36$.
3. **Honest Scope Boundary:**
   This audit verifies **Part I only** (construction of the homotopy 4-spheres $X(K_0, K_1)$ and the $\mathrm{PGL}_2$ character-variety rigidity obstruction on the knot-bar pieces). **Parts II–IV** (pp. 35–174: width reduction to vacuum sewing, annular Khovanov heart $\simeq \mathrm{PGL}_2$ arc-group representations, and the four-holed page gluing estimate) are **not** verified by this script and remain subject to independent human peer review.

---

## 2. Module-by-Module Verification Scorecard

| Module | Paper Target | Exact Independent Check Performed | Result |
|---|---|---|---|
| **M1 · Seams & Polygons** | §2.1–2.2, Tables 1–2, Eq. (2.3) (pp. 11–15) | Verified corner/node/midpoint relations, all 8 seam Euler equations $\sum x_r = e_i x_i$ in $H_1(O; \mathbb{Z}) \cong \mathbb{Z}^3$, all 4 bar twist sums `4,2,3,3`, cable-bar meridian preservation $2x_{10}-x_6 \mapsto 2x_{11}-x_7$, exact 11-interface partition, and $-(T(2)T(1))^2 = -(T(1)T(2))^2 = -T(1)^3 = -T(0)^2 = I$. | **PASS** |
| **M2 · $\pi_1$ & $\chi=2$** | §2.3–2.4, Lem. 2.1, Thm. 2.2, Prop. 2.3 (pp. 16–19) | Verified Lemma 2.1 commutator/conjugation reductions (`x_5^{-1} z = q^2 p^{-1}` etc.), exact $\mathbb{Z}$-matrix $4 \times 4$ minor gcd $= 1$ forcing $s = 0$ ($2s = 3s = 0$) in Theorem 2.2, free-group basis change $(m_0..m_3) \leftrightarrow (t_{03}..t_{67})$ with $\det = 1$, and $\chi(X) = (-2)(-1) = 2$. | **PASS** |
| **M3 · $D(n)$ & $T(2,p)$** | §3.1–3.2, Lem. 3.1, Eqs. (3.1)–(3.4) (pp. 20–23) | Over $\mathrm{SL}_2(\mathbb{F}_{10007})$ (50 random generic pairs), verified $w = [u,(u^{-1}v)^2]$, Eq. (3.2a–b), expansion of $w$, and Chebyshev $w^n = S_{n-1}(s)w - S_{n-2}(s)I$ for $n = 10, 14, -10$. Over $\mathbb{F}_{2311}$, verified Eq. (3.3)$\Leftrightarrow$(3.4) and constructed active $T(2,p)$ matrices for $p=5,7,11$ with $\mathrm{tr}(r)^2 = 2+\xi+\xi^{-1} \neq 4$. | **PASS** |
| **M4 · Quartic & Mod-101** | §3.3, Prop. 3.2 (pp. 24–26) | Derived $x(T), y(T), B(T)$ from `(q,Q,h,H')=(2,3,1,2)` matching lines 292–293 identically; verified conic Eq. (3.6); matched all 13 coeffs of $i \bmod 101$, all 19 coeffs of $j_4 \bmod 101$, and all 13 Euclidean leading coeffs `[85,57,17,70,26,75,64,5,31,58,93,49,75]` identically; verified $\gcd_{\mathbb{Q}[T]}(i, j_4)=1$, $\deg(j)=36$ ($\deg(4i^3)=36$, $\deg(4i^3-j_4^2)=34$), and all 4 `(q^{\pm 1}, Q^{\pm 1})` translates over $\mathbb{Q}$ and $\mathbb{F}_{103}, \mathbb{F}_{107}, \mathbb{F}_{1009}$. | **PASS** |
| **M5 · Pin & Jacobian** | §3.3, Prop. 3.2(1), Eqs. (3.6)–(3.8) (pp. 24–27) | At `(q,Q,h,H',T,U)=(2,3,4,25,11,20)` over $\mathbb{F}_{10007}$, built explicit $2\times 2$ $\mathrm{SL}_2(\mathbb{F}_{10007})$ matrices for bars `03`, `12`, `45` matching `(x,y,X,Y) = (9868,8264,9037,9677)` and `Z = 6920`; verified Eq. (3.8) and computed exact dual-number $4 \times 4$ Jacobian $\partial(x^2,y^2,X^2,Y^2)/\partial(T,U,q,Q)$ with **`rank = 4`** (`det = 9963`). | **PASS** |

---

## 3. Exact Mod-101 Transcript Verification (Page 26)

Our independent derivation from `(q, Q, h, H') = (2, 3, 1, 2)` reproduced every printed integer on Page 26:

- `x(T) = (-1/3)T + (-8/9) + (-169/27)T^{-1}`
- `y(T) = (-2/3)T + (-10/9) + (-169/54)T^{-1}`
- `B(T) = (-1/3)T + (-26/3) + (-169/108)T^{-1}`
- `i mod 101` (deg 12 to 0): `[85, 12, 91, 90, 95, 24, 23, 10, 48, 63, 72, 8, 22]` — **exact match**
- `j4 mod 101` (deg 18 to 0): `[33, 26, 59, 82, 57, 1, 45, 98, 16, 62, 96, 56, 65, 97, 57, 61, 0, 42, 77]` — **exact match**
- Euclidean `(j4, i) mod 101` degrees `12..0` leading coefficients: `[85, 57, 17, 70, 26, 75, 64, 5, 31, 58, 93, 49, 75]` — **exact match**

---

## 4. Structural Bridge to `Becoming` (`P1–P4`) & `TGS1`

This verification cements the exact correspondence between our Path B experimental findings ([RESULTS.md](RESULTS.md)) and Branch A's `TGS1` structural synthesis:

1. **Why our Path B single-knot probe hit a wall (`P1 FiberSplit`):** Single-knot invariants ($Kh$, $s_{\mathbb{Q}}/s_{\mathbb{F}_3}/s_{\mathbb{F}_2}$, Bar-Natan $H$-torsion) collapsed `11n34` and `11n42` identically; meanwhile $X(K_0, K_1)$ satisfies $\pi_1 = 1, \chi = 2, H_2 = 0$, so every single-surface homology reading is zero.
2. **How Part I breaks the blind spot (`TGS1 · GluingSplit + AntisymmetricProbe`):** Each piece (`03, 12, 45`) admits full-rank local variations (`rank = 4` Jacobian verified in Module 5) on squared traces `(x^2, y^2, X^2, Y^2)`, while Proposition 3.2's positive-genus $D(n)$ curve + non-uniruled elliptic surface ($\deg j = 36$ verified in Module 4) prevents any rational family through a generic pin from flattening those squared traces back to scalar constants—turning pairs of oppositely oriented parallel tori (whose linear charge cancels to zero) into an unbounded obstruction against collapsing to standard $S^4$.

---

## 5. Next Steps in the Three-Stage Roadmap

1. **Stage 2 Right-Arm:** Upgrade [src/khovanov_engine.cpp](src/khovanov_engine.cpp) to Bar-Natan local tangle scanning + delooping so 14+ crossing knots (`P(3,-3,-8)` vs. `-5_2`) and 2-cabled links run locally in milliseconds to reproduce Ren–Willis (2024).
2. **Stage 3 Modular Lean 4 Bridge:** Formalize the finite-algebraic core verified in Modules 1–2 (and the rational-function independence of squared-trace powers) atop Branch A's `TGS1` kernel while cleanly isolating external Part III / topological sphere-recognition interfaces.
