# Independent Rule-1 Audit of `KRW1` Overstatements & Six-Wall Rejection Filter Specification

*6 December 2026 · Independent Rule-1 Audit & Charter Calibration (`Seeing the Way / 见道`)*  
*Scope: Read-only audit of [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md), [`UNIFIED-KRW-FRONTIER-SYNTHESIS.md`](../2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md), [`strong-comp-beyond-cubic.md`](../2026-12-05-krw-frontier/strong-comp-beyond-cubic.md), [`dv-decoupling-attack.md`](../2026-12-05-krw-frontier/dv-decoupling-attack.md), and [`dm_nonlinear_probe.py`](../2026-12-05-krw-frontier/scripts-sc/dm_nonlinear_probe.py). Zero source files modified.*

> **Epistemic Hygiene (`AGENTS.md` Rules 1 & 2):** This document records three verified precision/attribution corrections to the 5 December `KRW1` frontier synthesis and specifies the **Six-Wall Rejection Filter** extending Charter §4 with **Wall 5 (Convexity & Single-Phase Leaf-Sum Barrier)** and **Wall 6 (Cook–Mertz Catalytic Reuse Mirror)**. Every line citation below was directly verified in this session; `lean` / `lake` was not invoked in this read-only audit (references to `FrontierBridge.lean` and `StrongComposition.lean` compilation receipts cite the observed text of `UNIFIED-KRW-FRONTIER-SYNTHESIS.md` `L9`, `L61`–`L63`, `L71`, `L73`–`L74`).

---

## Executive Summary of Audit Findings

| Audit Check | Verdict | Exact Gap Identified | Calibration Outcome |
|---|---|---|---|
| **Check 1: Universal Leaf-Sum $O(N^2)$ Claim** | **OVERSTATED (Refuted by Counterexample)** | `UNIFIED-KRW-FRONTIER-SYNTHESIS.md` (`L75`, `L106`, `L108`), `strong-comp-beyond-cubic.md` (`L332`, `L334`, `L336`), and `dv-decoupling-attack.md` (`L309`, `L366`) assert that *every* global sub-additive leaf-sum potential $\Psi(R) \le \Psi(R_0) + \Psi(R_1)$ caps at $O(N^2)$ and that a single-trajectory walk is *strictly necessary* to break $N^2$. Exact KW leaf count $L(R)$ itself is sub-additive and $=1$ on leaves yet reaches $2^{\Omega(N)}/N$ (and $N^{3-o(1)}$ in P), and CKM (STACS 2025, cited at `strong-comp-beyond-cubic.md` `L163`) breaks $N^2$ via a two-stage formal complexity measure switch without a single-trajectory walk. | Restrict the $O(N^2)$ ceiling strictly to **convex complexity measures** (Hrubeš–Jukna–Kulikov–Pudlák 2010) and our proved uniform-fiber / single-phase / spectral families (`O1`, `O2`, `O4`/`SC4`, `O5`, `O6`/`H2`). |
| **Check 2: `SC7` / `IP_{2r}` $N^{3-o(1)}$ Attribution** | **IMPRECISE ATTRIBUTION** | `UNIFIED-KRW-FRONTIER-SYNTHESIS.md` (`L44`, `L64`) and `strong-comp-beyond-cubic.md` (`L301`, `L326`) blur our $\mu^{\otimes r}$ reversible Hamming-1 coupling ($L(\mathrm{IP}_{2r}) \ge 2r^2$) with the $N^{3-o(1)}$ shrinkage bound on $f \diamond \mathrm{IP}_{2r}$. Because $\mathrm{IP}_{2r}(x,y) = \bigoplus_{i=1}^r x_i y_i$ restricts identically to $\mathrm{Parity}_r(x)$ under $y = 1^r$, the $N^{3-o(1)}$ exponent on $f \diamond \mathrm{IP}_{2r}$ comes directly from Dinur–Meir (2018) on $\mathrm{Parity}_r$ (`strong-comp-beyond-cubic.md` `L313`), while `SC7(4)` (`L314`) shows $\mu^{\otimes r}$ itself collapses on 1-bit interior conditioning ($2.000 \to 0.000$ at $r=2$). | Attribute the $N^{3-o(1)}$ exponent cleanly to Dinur–Meir (2018) via the $y=1^r$ `Parity_r` restriction, and claim `SC7` cleanly for exact $L(\mathrm{IP}_{2r}) \ge 2r^2$, $1$-bit resilience ($r\ge 2$), $(r-2)$-block residual resilience ($r\ge 3$), and $\Phi_{\mathrm{IP}_{2r}}(p) = 1-(1-p)^r$. |
| **Check 3: `P1` (`M_compat`) vs. LLS (2006) & FMT (2021)** | **INCOMPLETE LITERATURE ATTRIBUTION** | `dv-decoupling-attack.md` (`L51`, `L74`, `L204`–`L247`) and `UNIFIED-KRW-FRONTIER-SYNTHESIS.md` (`L30`, `L32`, `L61`, `L105`) present $L(f \diamond g) \ge \mathrm{Adv}(f)^2 \mathrm{Adv}(g)^2$, $L(\mathrm{IP}_{2r}) \ge 2r^2$, and $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16$ as `Theorem P1` breakthroughs, mentioning Laplante–Lee–Szegedy (2006) only once parenthetically in `dv-decoupling-attack.md` `L20` and never citing Filmus–Meir–Tal (2021 / *Theory of Computing* 2023). | Credit LLS (2006) for $L(h) \ge \mathrm{Adv}(h)^2$ and adversary composition $\mathrm{Adv}(f\diamond g) \ge \mathrm{Adv}(f)\mathrm{Adv}(g)$, and FMT (2021/2023) for adversary-tight KRW inner composition vs. random-projection cubic bounds; isolate our exact contribution as the $\alpha = 1/2$ variational DV characterization (`Lemma 4.1`), pure finite-sum `M_compat` proof (`FrontierBridge.lean`) dissolving CB4's two walls, and `SC3`/`SC8` beating $\mathrm{Adv}^2$ under Strong Composition. |

---

## 1. Detailed Rule-1 Audit & Exact `file:line` Citations

### 1.1 Check 1 — Overstated Universal Claim on Global Sub-Additive Leaf-Sum Potentials vs. Hrubeš–Jukna–Kulikov–Pudlák (2010)

#### Exact Observed Offending / Imprecise Lines

1. **`drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md`:**
   - **§1 Mermaid (`L35`, `L40`):**
     - `L35`: `P1R --> N2WALL["Level 3: The Exact N^2 Single-Phase & Leaf-Sum Barrier"]`
     - `L40`: `N2WALL --> O5["O5 & O6: 4-Bit Shallow Leaf R_sh caps even zero-drift theta=inf H2 at O(m^2)"]`
   - **§2.2 `O5 & O6` (`L75`):**
     > `Proves breaking $N^2$ requires a **single-trajectory top-down adversarial walk** (dodging $R_{\mathrm{sh}}$), not a global sub-additive leaf-sum bound.`
   - **§4 item 1 (`L106`) and item 2 (`L108`):**
     - `L106`: `**O2**, **O4/SC4**, **O5**, and **O6** prove that **neither** single-phase Rényi-$\gamma$/spectral bounds **nor** two-phase global sub-additive leaf-sum hybrids (even with exact factor-1 $\theta=\infty$ min-entropy coupling `H2`!) can surpass $O(N^2)$, because the 4-bit shallow leaf $R_{\mathrm{sh}}$ absorbs $\rho_{\mathrm{mono}}(g)^2 = \Omega(1)$ of outer edge mass.`
     - `L108`: `**Condition 1 (Top-Down Single-Trajectory Adversarial Walk at $\theta = \infty$):** By **O3 + O5 + O6**, the lower-bound engine MUST operate in the $\theta = \infty$ (min-entropy / predictability) limit AND follow a **single adversarial trajectory** down the protocol tree (dodging $R_{\mathrm{sh}}$ by stepping into the agreeing branch $(X_{i,r} = Y_{i,r})$ rather than summing over all leaves).`

2. **`drafts/2026-12-05-krw-frontier/strong-comp-beyond-cubic.md`:**
   - **§7 intro (`L332`):**
     > `pinpoint **with surgical precision** (i) why a single-trajectory top-down adversarial walk is strictly necessary to surpass $O(N^2)$`
   - **§7.1 heading (`L334`):**
     > `### 7.1 Why Single-Trajectory Walks Dodge O5/O6 While Global Leaf-Sum Potentials Stall at $O(N^2)$ ([Proved Structural Contrast])`
   - **§7.1 body (`L336`):**
     > `Every global sub-additive leaf-sum potential $\Psi$ obeying $\Psi(R) \le \Psi(R_0) + \Psi(R_1)$—even `@dv-theory`'s exact factor-1 $\theta = \infty$ diagonal-spectral hybrid $\Psi_{H2}(A, B) = \|D_A M_f D_B\|_2^2$ (Theorem `O6`)—must lower-bound the protocol by summing over **all** leaves simultaneously, so its ratio $\Psi(\mathrm{root}) / \max_{\mathrm{leaf}} \Psi(R_{\mathrm{leaf}})$ is capped by the worst-case **4-bit shallow Strong-Composition leaf** $R_{\mathrm{sh}} = \{u_0 = 1, X_{0,r} = b\} \times \{v_0 = 0, Y_{0,r} = \neg b\}$ (Theorem `O5(1)`), forcing $L \le O(m^2 / \rho_{\mathrm{mono}}(g)^2) = O(N^2)$.`

3. **Companion lines in `drafts/2026-12-05-krw-frontier/dv-decoupling-attack.md`:**
   - **§7.1 (`L309`):** `We prove three sharp obstructions showing why **no** leaf-sum / fiber-density peeling rule can achieve this—even under Strong Composition KW_{XOR_m} ⊛ KW_g and even for random inner g`
   - **§7.2 (`L366`):** `Breaking $N^2$ therefore provably requires abandoning global sub-additive leaf-sum bounds in favor of a **single-trajectory top-down adversarial walk** (as in Dinur–Meir 2018 and Meir FOCS 2023) that ignores the shallow monochromatic branch $(X_{0,r}=b, Y_{0,r}=1-b)$ and walks into the agreeing branch $(X_{0,r}=Y_{0,r})$.`

#### Mathematical Falsification of the Universal Claim

The universal claim that *"every global sub-additive leaf-sum potential $\Psi$ obeying $\Psi(R) \le \Psi(R_0) + \Psi(R_1)$ and $\Psi(R_{\mathrm{mono}}) \le 1$ is capped at $O(N^2)$"* is **false**, for two independent reasons:

1. **Exact KW Protocol Leaf Size $L(R)$ Is Itself an Explicit Counterexample:**
   For any rectangle $R = A \times B \subseteq h^{-1}(1) \times h^{-1}(0)$, define $\Psi(R) := L(R)$, the exact minimum number of leaves in a deterministic Karchmer–Wigderson protocol solving $\mathrm{KW}_h$ on $R$ (equivalently, minimum De Morgan formula leaf size separating $A$ and $B$).
   - **Exact sub-additivity:** For every Alice split $A = A_0 \sqcup A_1$, taking optimal protocols $P_0$ on $A_0 \times B$ and $P_1$ on $A_1 \times B$ and joining them under a 1-bit Alice root query gives a valid protocol on $A \times B$ with $L(A_0 \times B) + L(A_1 \times B)$ leaves, so $L(A \times B) \le L(A_0 \times B) + L(A_1 \times B)$ (and symmetrically for Bob splits $B = B_0 \sqcup B_1$).
   - **Monochromatic leaf $= 1$:** Every monochromatic rectangle $R_{\mathrm{mono}}$—including the 4-bit shallow leaf $R_{\mathrm{sh}}$—is solved by a single leaf, so $L(R_{\mathrm{mono}}) = 1$.
   - **Super-quadratic growth:** Yet $L(\text{root})$ is **not** capped at $O(N^2)$: for a random $N$-bit Boolean function, $L(\text{root}) = \Omega(2^N / \log N)$; for Andreev's explicit function in $\mathbf{P}$, $L(\text{root}) = N^{3-o(1)}$ (Håstad 1998; Tal 2014; Dinur–Meir 2018). In fact, *every* KW leaf lower bound is equivalent to a sub-additive leaf-sum potential normalized to $1$ on monochromatic rectangles, because $L(R)$ is the pointwise supremum of all such sub-additive potentials.
2. **Internal Contradiction with CKM (STACS 2025):**
   `strong-comp-beyond-cubic.md` (`L163`) itself cites Chukhin–Kulikov–Mihajlin (STACS 2025), which achieves $L(\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_{g_{\mathrm{rand}}}) \ge \widetilde{\Omega}(m^2 \cdot 2^k) = N^{3-o(1)}$ by switching mid-protocol between two formal complexity / leaf-sum measures (Khrapchenko in Stage 1 to an $\mathrm{OR} \circledast g_{\mathrm{rand}}$ measure in Stage 2)—demonstrating that even *non-single-trajectory* leaf-sum arguments can surpass $N^2$ once they leave the convex / uniform-fiber-mass regime.

#### What Actually Causes the $O(N^2)$ Cap (The True Theorem)

What **is** unconditionally capped at $O(N^2)$ is the intersection of two strictly stronger structural regimes:
1. **The Convexity Barrier (Hrubeš–Jukna–Kulikov–Pudlák 2010, *"On Convex Complexity Measures"*):** Any formal complexity measure $\mu$ that is sub-additive ($\mu(f \land g) \le \mu(f)+\mu(g)$, $\mu(f \lor g) \le \mu(f)+\mu(g)$), literal-normalized ($\mu(x_i), \mu(\neg x_i) \le 1$), **and convex** on function/weight space is universally bounded by $O(N^2)$ for every $N$-bit Boolean function.
2. **Our Concrete Proved Families (`O1`, `O2`, `O4`/`SC4`, `O5`, `O6`/`H2`):**
   - `O1`: Static linear DV partition function $Z_S(\theta) \le 2N \cdot \tau$.
   - `O2`: Linear total-correlation-augmented $\alpha$-DV (minimax optimum $\eta = 0$).
   - `O4`/`SC4`: Single-phase Rényi-$\gamma$ leaf-area measures ($\kappa_{\mathrm{prot},\gamma}(g)$ bounded on $P_{\mathrm{triv}}$, giving $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$).
   - `O5`: Area-threshold peeling on $P_{\mathrm{triv}}$ and any sub-additive outer/product potential $\Psi_1$ **assigning uniform inner fiber mass** (`dv-decoupling-attack.md` `L315`), which gives $\Psi_1(R_{\mathrm{sh}}) = \Omega(\rho_{\mathrm{mono}}(g)^2)$.
   - `O6`/`H2`: The coupled $\theta = \infty$ diagonal-spectral hybrid $\Psi_{\mathrm{H2}}(A, B) = \|D_A M_f D_B\|_2^2$, which compresses each inner fiber $A_u$ into a single scalar headroom $\alpha_A(u) \in [0,1]$ coupled to an outer spectral norm $\|M_f\|_2/\tau_f \le m$—so on $R_{\mathrm{sh}}$ (where only 1 coordinate of block $i^*$ is fixed), $\alpha_A(u) \ge \rho_{\mathrm{mono}}(g)$ forces $\Psi_{\mathrm{H2}}(R_{\mathrm{sh}}) \ge \rho_{\mathrm{mono}}(g)^2 \tau_f^2$, capping the ratio at $m^2 / \rho_{\mathrm{mono}}(g)^2 \le 4m^2 = O(N^2)$.

#### Exact Replacement Wording

- **`UNIFIED-KRW-FRONTIER-SYNTHESIS.md` (`L35`, `L40`, `L75`, `L106`, `L108`):**
  - `L35`: `N2WALL["Level 3: The N^2 Convexity & Uniform-Fiber Leaf-Sum Barrier (HJKP 2010 + O1-O6)"]`
  - `L40`: `N2WALL --> O5["O5 & O6: 4-Bit Shallow Leaf R_sh caps uniform-fiber & H2 spectral hybrids at O(m^2)"]`
  - `L75`: `Proves **convex / uniform-fiber-mass / single-phase spectral** leaf-sum hybrids (including H2) stall at $O(N^2)$ on $R_{\mathrm{sh}}$ (matching HJKP 2010), motivating either a **single-trajectory top-down adversarial walk** (Dinur–Meir; Meir 2023) or a **non-convex two-stage formal complexity measure switch** (CKM 2025).`
  - `L106`: `**O2**, **O4/SC4**, **O5**, and **O6** prove—matching the Hrubeš–Jukna–Kulikov–Pudlák (2010) Convexity Barrier—that **neither** single-phase Rényi-$\gamma$/spectral bounds **nor** uniform-fiber-mass / diagonal-spectral sub-additive leaf-sum hybrids (even with exact factor-1 $\theta=\infty$ min-entropy coupling `H2`!) can surpass $O(N^2)$, because the 4-bit shallow leaf $R_{\mathrm{sh}}$ absorbs $\rho_{\mathrm{mono}}(g)^2 = \Omega(1)$ of outer edge mass. (Sub-additivity + leaf $=1$ alone does *not* cap at $N^2$, as exact leaf size $L(R)$ and CKM 2025's non-convex two-stage formal measure switch show.)`
  - `L108`: `**Condition 1 (Escaping the Convex / Uniform-Fiber $N^2$ Regime at $\theta = \infty$):** By **O3 + O5 + O6** and HJKP (2010), a single-phase or uniform-fiber leaf-sum bound cannot pass $N^2$; the lower-bound engine must either follow a **single adversarial trajectory** in the $\theta = \infty$ (min-entropy / predictability) limit down the protocol tree (dodging $R_{\mathrm{sh}}$ by stepping into the agreeing branch $(X_{i,r} = Y_{i,r})$) or execute a non-convex multi-stage measure switch across a shrinking sub-rectangle frontier.`

- **`strong-comp-beyond-cubic.md` (`L332`, `L334`, `L336`):**
  - `L332`: `pinpoint **with surgical precision** (i) why single-trajectory top-down adversarial walks escape our `O5`/`O6` uniform-fiber and spectral `H2` obstructions (which, alongside HJKP 2010's Convexity Barrier for convex measures, stall at $O(N^2)$)`
  - `L334`: `### 7.1 Why Single-Trajectory Walks Dodge O5/O6 While Uniform-Fiber & Convex Leaf-Sum Potentials Stall at $O(N^2)$ ([Proved Structural Contrast])`
  - `L336`: `Sub-additivity $\Psi(R) \le \Psi(R_0) + \Psi(R_1)$ with $\Psi(R_{\mathrm{mono}}) \le 1$ does not by itself cap a potential at $O(N^2)$—exact KW leaf count $L(R)$ itself satisfies both properties yet reaches $\Omega(2^N/\log N)$ on random functions, and CKM (STACS 2025) reaches $N^{3-o(1)}$ on $\mathrm{KW}_{\mathrm{XOR}_m} \circledast \mathrm{KW}_{g_{\mathrm{rand}}}$ via a non-convex two-stage formal complexity measure switch. Rather, the $O(N^2)$ cap holds for **convex formal complexity measures** (Hrubeš–Jukna–Kulikov–Pudlák 2010) and for our proved uniform-fiber-mass / single-phase Rényi-$\gamma$ / diagonal-spectral families (`O4`/`SC4`, `O5`, and `@dv-theory`'s `O6` hybrid $\Psi_{H2}(A, B) = \|D_A M_f D_B\|_2^2$). Because those families compress inner fibers into uniform-mass or per-fiber scalar norms summed across **all** leaves, their ratio $\Psi(\mathrm{root}) / \max_{\mathrm{leaf}} \Psi(R_{\mathrm{leaf}})$ is capped by the **4-bit shallow Strong-Composition leaf** $R_{\mathrm{sh}} = \{u_0 = 1, X_{0,r} = b\} \times \{v_0 = 0, Y_{0,r} = \neg b\}$ (Theorem `O5(1)`), forcing $L \le O(m^2 / \rho_{\mathrm{mono}}(g)^2) = O(N^2)$.`

---

### 1.2 Check 2 — `SC7` / `IP_{2r}` $N^{3-o(1)}$ Exponent Attribution

#### Exact Observed Citations & Verification

1. **`drafts/2026-12-05-krw-frontier/scripts-sc/dm_nonlinear_probe.py`:**
   - `L32`–`L33`: `ip_fn(r)` defines $\mathrm{IP}_{2r}(x) = \bigoplus_{i=0}^{r-1} (x_{2i} \land x_{2i+1})$. Under the standard bipartite indexing $x_i := X_{2i}$, $y_i := X_{2i+1}$, setting $y = 1^r$ restricts $\mathrm{IP}_{2r}(x, y)$ **identically** to $\mathrm{Parity}_r(x) = \bigoplus_{i=0}^{r-1} x_i$.
   - `L128`–`L192`: `ip_weighted_mu(r)` and `verify_ip_reversible_coupling(r)` verify that $\mu^{\otimes r}$ ($\mu(11)=1/2, \mu(01)=\mu(10)=1/4, \mu(00)=0$) makes $\mathrm{IP}_{2r}$ balanced and induces an exact reversible Hamming-1 Markov coupling proving $W_{\mathrm{rev}}(\mathrm{IP}_{2r}) = 2r^2$ ($r \ge 1$).
   - `L289`–`L302`: `exact_random_restriction_survival_ip2r(r, p)` verifies $\Phi_{\mathrm{AND}_2}(p) \equiv p$ and $\Phi_{\mathrm{IP}_{2r}}(p) = 1 - (1-p)^r$.
   - `L365`–`L372`: Under $\mu^{\otimes 2}$ on `IP_4`, `max_bit_bias = 0.0`, `avg_I(Xj;g) = 0.0`, and `min_H(X | g=1, x_j) = 0.000` (single-bit conditioning pins one `AND_2` block to `01` and collapses `IP_4` interior entropy to `0`).
2. **`drafts/2026-12-05-krw-frontier/strong-comp-beyond-cubic.md`:**
   - `L301` (Table): `**$N^{3-o(1)}$** ($\alpha = 2$; also direct via $y=1^r$ restriction to Parity_r)`
   - `L308` (`SC7` heading): `#### Theorem SC7 ([Proved Theorem] — Exact Reversible Coupling & $N^{3-o(1)}$ Composition for Bent Inner Function IP_{2r})`
   - `L313` (`SC7(3)`): `Restricting $y = 1^r$ reduces $f \diamond \mathrm{IP}_{2r}$ to $f \diamond \mathrm{Parity}_r$, so Dinur–Meir (2018) (**[Literature]**) directly yields $L(f \diamond \mathrm{IP}_{2r}) \ge \widetilde{\Omega}(L(f) \cdot r^2)$, achieving **$N^{3-o(1)}$** for explicit random outer $f$ on $N = 2^m + 2mr$ bits`
   - `L314` (`SC7(4)`): Explicitly notes that conditioning on $x_s = 0$ collapses $H(X \mid \mathrm{IP}_4 = 1)$ from $2.000$ to $0.000$ bits at $r=2$ (while leaving $(r-2)$-block resilience for $r \ge 3$).
   - `L326` (`SC8(3)` synthesis): `Reaching $N^{3-o(1)}$ via Dinur–Meir requires an inner function $g$ with critical restriction threshold $p^*(g) = O(1/k)$ and quadratic shrinkage exponent $\alpha = 2$ (which IP_{2r} satisfies via $\mu^{\otimes r}$ / y=1^r, while MAJ_3^{⋄t} strictly fails).`
3. **`drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md`:**
   - `L44`: `DM["SC7 & SC8: Dinur-Meir N^{3-o(1)} on IP_{2r} vs MAJ_3^{⋄t} bias wall (rho_mono=3/4)"]`
   - `L64`: `Exact reversible Hamming-1 coupling on $\mathrm{IP}_{2r}$ proves $L(\mathrm{IP}_{2r}) \ge 2r^2$ ($r\ge 1$), 1-bit resilience ($r\ge 2$), $\Phi_{\mathrm{IP}_{2r}}(p) = 1-(1-p)^r$, and $L(f\diamond \mathrm{IP}_{2r}) \ge \tilde{\Omega}(L(f) r^2) \Rightarrow N^{3-o(1)}$ via Dinur–Meir.`

#### Precision Diagnosis

1. `UNIFIED-KRW-FRONTIER-SYNTHESIS.md` `L64` makes the reversible Hamming-1 coupling sound like the proof engine of $L(f \diamond \mathrm{IP}_{2r}) \ge \widetilde{\Omega}(L(f) r^2) \Rightarrow N^{3-o(1)}$. In reality (`strong-comp-beyond-cubic.md` `L313`), the $N^{3-o(1)}$ lower bound on $f \diamond \mathrm{IP}_{2r}$ follows **immediately from setting $y = 1^r$**, which restricts $\mathrm{IP}_{2r}(x, y)$ directly to $\mathrm{Parity}_r(x)$ and invokes Dinur–Meir (2018) on $f \diamond \mathrm{Parity}_r$ verbatim (losing only $r \mapsto k/2$, i.e., a constant factor of $4$ in $k^2$).
2. Likewise, `strong-comp-beyond-cubic.md` `L301` ("also direct via $y=1^r$ restriction") and `L326` ("which `IP_{2r}` satisfies via $\mu^{\otimes r}$ / $y=1^r$") imply that $\mu^{\otimes r}$ *independently* gives a non-linear Dinur–Meir $N^{3-o(1)}$ proof on $f \diamond \mathrm{IP}_{2r}$. That has **not** been proved—indeed `SC7(4)` (`L314`) shows that $\mu^{\otimes r}$ collapses block-interior entropy on single-bit conditioning ($2.000 \to 0.000$ at $r=2$, losing $\frac{3}{2}$ bits per block at $r\ge 3$), so a native $\mu^{\otimes r}$ Dinur–Meir walk would require a *block-level* rather than bit-level resilience proof that was not carried out.
3. **What IS cleanly proved and verified by `SC7` + `dm_nonlinear_probe.py`:**
   - Exact reversible Hamming-1 Markov coupling on $\mu^{\otimes r}$ giving the standalone tight quadratic leaf bound $L(\mathrm{IP}_{2r}) \ge 2r^2$ ($r \ge 1$);
   - Exact $1$-bit coordinate resilience ($r \ge 2$) and residual $(r-2)$-block resilience ($r \ge 3$) under $\mu^{\otimes r}$, alongside the exact single-bit interior entropy drop (`L314`);
   - Exact uniform random-restriction survival law $\Phi_{\mathrm{IP}_{2r}}(p) = 1 - (1-p)^r$ (matching $\mathrm{Parity}_r$ with critical threshold $p^* = 1/r = 2/k$).

#### Exact Corrected Wording

- **`UNIFIED-KRW-FRONTIER-SYNTHESIS.md` (`L44`, `L64`):**
  - `L44`: `DM["SC7 & SC8: IP_{2r} exact 2r^2 reversible coupling + y=1^r Parity_r -> N^{3-o(1)} vs MAJ_3^{⋄t} bias wall"]`
  - `L64`: `On $\mathrm{IP}_{2r}$, exact reversible Hamming-1 coupling under $\mu^{\otimes r}$ proves standalone $L(\mathrm{IP}_{2r}) \ge 2r^2$ ($r\ge 1$), 1-bit resilience ($r\ge 2$), and $\Phi_{\mathrm{IP}_{2r}}(p) = 1-(1-p)^r$ (while single-bit conditioning collapses $\mathrm{IP}_4$ interior entropy $2\to 0$); the $N^{3-o(1)}$ composition bound $L(f\diamond \mathrm{IP}_{2r}) \ge \tilde{\Omega}(L(f) r^2)$ follows directly from restricting $y=1^r$ to $\mathrm{Parity}_r$ and applying Dinur–Meir (2018). Sub-domain `SC3-slice` proves exact $L(\mathrm{XOR}_m \circledast \mathrm{AND}_k) \ge k m^2$ and **`L(XOR_2 ⊛ MAJ_3) ≥ 19`** (within 1 of naive $20$).`

- **`strong-comp-beyond-cubic.md` (`L301`, `L308`, `L313`, `L326`):**
  - `L301` (last col): `**$N^{3-o(1)}$** ($\alpha = 2$, directly via $y=1^r$ restriction to `Parity_r` + Dinur–Meir 2018)`
  - `L308`: `#### Theorem SC7 ([Proved Theorem] — Exact Reversible Coupling on `IP_{2r}` & `y=1^r` Restriction to Dinur–Meir $N^{3-o(1)}$)`
  - `L313`: `3. **Standard Composition $N^{3-o(1)}$ via $\mathrm{Parity}_r$ Restriction ([Literature Reduction]):** Because $\mathrm{IP}_{2r}(x, y) = \bigoplus_{i=1}^r x_i y_i$ restricts identically to $\mathrm{Parity}_r(x)$ upon fixing $y = 1^r$, Dinur–Meir (2018) (**[Literature]**) on $f \diamond \mathrm{Parity}_r$ immediately yields $L(f \diamond \mathrm{IP}_{2r}) \ge \widetilde{\Omega}(L(f) \cdot r^2)$, achieving **$N^{3-o(1)}$** for explicit random outer $f$ on $N = 2^m + 2mr$ bits (while still stalling at $N^{3-o(1)}$ since $L(\mathrm{IP}_{2r}) \le 2r^2$). Note that this $N^{3-o(1)}$ exponent comes directly from the $\mathrm{Parity}_r$ restriction rather than a standalone non-linear $\mu^{\otimes r}$ peeling proof (whose interior coordinate conditioning collapses at $r=2$ per Part 4).`
  - `L326`: `Reaching $N^{3-o(1)}$ via Dinur–Meir requires an inner structure supporting critical restriction threshold $p^*(g) = O(1/k)$ and quadratic shrinkage exponent $\alpha = 2$ (which `IP_{2r}` inherits directly via its $y=1^r$ restriction to `Parity_r`, while our $\mu^{\otimes r}$ coupling proves standalone $L(\mathrm{IP}_{2r}) \ge 2r^2$ and `MAJ_3^{⋄t}` fails both).`

---

### 1.3 Check 3 — `P1` (`M_compat`) Attribution vs. Laplante–Lee–Szegedy (2006) & Filmus–Meir–Tal (2021)

#### Exact Observed Citations & Verification

1. **`drafts/2026-12-05-krw-frontier/dv-decoupling-attack.md`:**
   - `L20` (Executive Summary table, Theorem `P1`): Credits `M_compat` for proving $L(f \diamond g) \ge \prod_r \mathrm{Adv}(g_r)^2$, $L(\mathrm{IP}_{2r}) \ge 2r^2$, and $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16$; mentions LLS (2006) only in the barrier column: `**Honesty boundary:** recovers the nonnegative Laplante–Lee–Szegedy (2006) adversary bound inside DV, provably capped at Adv(h)^2 <= N^2 (2 log_2 N depth).`
   - `L51` (Table 1.2): Attributes `Exact multiplicative composition L(f ⋄ g) >= Adv(f)^2 Adv(g)^2 on standard KW_{f ⋄ g}` solely to `Margin-Decoupled α-DV (C2/C4, this work)`.
   - `L74` (`C4_compat_spectral_dv`): Same omission of LLS (2006) and FMT (2021).
   - `L204`–`L247` (§4 `Theorem P1`): Full section titled *"Positive Compositional Breakthrough: Agreement-Compatible $\alpha = 1/2$ DV Lift (`Theorem P1`)"* with zero citation of Laplante–Lee–Szegedy (2006) or Filmus–Meir–Tal (2021 / 2023).
2. **`drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md`:**
   - `L30`, `L32` (Mermaid): `Theorem P1 (dv-theory): M_compat alpha=1/2 DV Lift on STANDARD KW_{f ⋄ g}` $\to$ `L(IP_{2r}) >= 2r^2 (exact), L(XOR_2 ⋄ MAJ_3) >= 16, D >= 4 (8,728 splits PASS)`.
   - `L61` (Master Table 2.1, `P1 (M_compat)`): Zero mention of LLS (2006) or FMT (2021).
   - `L105` (§4 item 1): Zero mention of LLS (2006) or FMT (2021).

#### Clean Literature vs. Repository Contribution Boundary

- **Laplante–Lee–Szegedy (2006, *"The Quantum Adversary Method and Classical Formula Size Lower Bounds"*, *Computational Complexity* 15(2), 163–196):**
  Established the classical formula size lower bound $L(h) \ge \mathrm{Adv}(h)^2$ (using the unweighted/weighted nonnegative adversary bound, unifying Khrapchenko and Koutsoupias inside the $O(N^2)$ barrier) and proved its multiplicativity under function composition $\mathrm{Adv}(f \diamond g) \ge \mathrm{Adv}(f)\mathrm{Adv}(g)$, yielding $L(f \diamond g) \ge \mathrm{Adv}(f)^2 \mathrm{Adv}(g)^2$—which already implies $L(\mathrm{IP}_{2r}) \ge 2r^2$ and $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16$ in classical complexity literature.
- **Filmus–Meir–Tal (ITCS 2021 / *Theory of Computing* 2023, *"Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$"*):**
  Proved that the KRW conjecture holds for inner functions where the unweighted adversary bound is tight, while showing that breaking $N^2$ for $\mathsf{AC}^0$ ($\widetilde{\Omega}(n^3)$) requires random-projection shrinkage rather than adversary multiplicativity (since $\mathrm{Adv}(h)^2 \le N^2$).
- **Our Verified Contribution (`P1` / `FrontierBridge.lean` / `dv-decoupling-attack.md` §4):**
  1. **Variational DV Characterization (`Lemma 4.1`):** Proves inside the kernel's `DonskerVaradhan` framework that margin-decoupled $\alpha$-DV equals $\log \|M_{A\times B}\|_{p\to p^*}$ with exact 1-bit sub-additivity for all $\alpha \in [0, 1)$, isolating $\alpha = 1/2$ ($p = p^* = 2$) as the unique scale-invariant composition fixed point (`||I_s||_{2\to 2} = 1`).
  2. **Pure Finite-Sum Constructive Formalization (`M_compat`, `FrontierBridge.lean`):** Replaces SVD/operator-norm machinery with 3 elementary `Finset` Cauchy–Schwarz lemmas (`specBound` Kronecker + Direct Sum + Submatrix Monotonicity) dissolving CB4's two specific Lean 4 walls (`unbalanced_xor_and_khrap_gap` and `krw_cross_block_correlation_wall`) directly on standard `SolvesKW (composeFn f g) p` without `StrongComp` or `BalancedWitness`, verified across `8,728` adversarial splits.
  3. **Strict Separation Beyond $\mathrm{Adv}^2$ Under Strong Composition (`SC3` / `SC8`):** Demonstrates that under Strong Composition (`KW_f ⊛ KW_g`), fiber-normalized $\kappa_{\mathrm{prot},1/2}(g)^2$ strictly beats $\mathrm{Adv}(g)^2 = 4$ on `MAJ_3` ($4.1481$ full, $4.5713$ slice) and `NAE_3` ($5.731 > 4$).

#### Exact Corrected Attribution Wording

- **`UNIFIED-KRW-FRONTIER-SYNTHESIS.md` (`L30`, `L61`, `L105`):**
  - `L30`: `L2 --> P1["Theorem P1 (dv-theory): alpha=1/2 DV Re-Derivation & Lean Lift of LLS (2006) Adversary on KW_{f ⋄ g}"]`
  - `L61`: `Variational $\alpha$-DV equals $\log\|M_{A\times B}\|_{p\to p^*}$ (`Lemma 4.1`); at critical $\alpha=1/2$, our finite-sum `M_compat` construction formalizes the nonnegative Laplante–Lee–Szegedy (2006) adversary composition bound $L(f\diamond g) \ge \mathrm{Adv}(f)^2 \mathrm{Adv}(g)^2$ inside DV on **standard** $KW_{f\diamond g}$ (recovering $L(\mathrm{IP}_{2r}) \ge 2r^2$ and $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16, D \ge 4$; cf. Filmus–Meir–Tal 2021 on adversary-tight KRW inner functions) without `StrongComp` or `BalancedWitness`, dissolving CB4's two open Lean walls.`
  - `L105`: `Margin-decoupled $\alpha=1/2$ DV (`M_compat`, **P1**) formalizes the Laplante–Lee–Szegedy (2006) nonnegative adversary composition bound $L(f\diamond g)\ge \mathrm{Adv}(f)^2\mathrm{Adv}(g)^2$ (cf. Filmus–Meir–Tal 2021) via pure finite-sum Cauchy–Schwarz inside DV on **standard** $KW_{f\diamond g}$ (dissolving both CB4 walls), while `SC3`/`SC8` strictly exceed $\mathrm{Adv}(g)^2 = 4$ under Strong Composition on `MAJ_3` ($19/20$) and `NAE_3` ($23/24$).`

- **`dv-decoupling-attack.md` (`L20`, `L51`, `L74`, `L204`):**
  - `L20`: `**Agreement-Compatible $\alpha=1/2$ DV Formalization of LLS Adversary (`M_compat` on STANDARD $KW_{f \diamond g}$):** ... At the unique critical point $\alpha=1/2$ ($p=p^*=2$), lifting any nonnegative $(M_f, M_g)$ to M_compat proves $L(f\diamond g) \ge (\|M_f\|_2/\tau_f)^2 \cdot (\|M_g\|_2/\tau_g)^2$ for **standard** $KW_{f\diamond g}$—recovering the multiplicative nonnegative Laplante–Lee–Szegedy (2006) adversary bound (and Filmus–Meir–Tal 2021's adversary-tight KRW inner regime) inside DV via pure finite-sum Cauchy–Schwarz with **no `StrongComp` and no `BalancedWitness` needed**`
  - `L204`: `### Theorem P1 (Pure Finite-Sum DV Formalization of LLS Adversary Composition via `M_compat` for Standard $KW_{f \diamond g}$)` (plus explicit attribution paragraph citing Laplante–Lee–Szegedy 2006 and Filmus–Meir–Tal 2021/2023 immediately after `L205`).

---

## 2. Complete Six-Wall Rejection Filter Specification

Expanding [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md) §4 from four walls to six ensures that no future `P vs NP`, `P vs NC^1`, `L vs P`, or super-quadratic formula lower-bound track spends Lean or compute budget on an approach blocked by known complexity-theoretic barriers or by the exact obstructions proved in `KRW1`.

### 2.1 The Six Walls (Canonical Specification)

Any conjecture toward $P \neq NP$, $P \not\subseteq NC^1$, $L \neq P$, super-quadratic De Morgan formula size, or unconditional CSP non-collapse is **rejected before Lean investment** unless it explicitly clears all six walls:

1. **Wall 1 — Relativization Wall (Baker–Gill–Solovay 1975):**  
   *Trigger:* Fails if the argument relies only on black-box query, diagonalization, or simulation properties that hold relative to every oracle $O$ (`ParamIndep` over `Oracle`, where $\exists A,\, P^A = NP^A$ and $\exists B,\, P^B \neq NP^B$).  
   *Verified kernel anchor:* `ComplexityBarriers.relativization_firewall_cannot_settle_P_vs_NP`, `Becoming.Kernel.Diagonal.gap_unsaid`.

2. **Wall 2 — Easy-Control Mirror Wall (`3-XOR` / Tardos 1988 / Lichter–Pago):**  
   *Trigger:* Fails if the proposed obstruction also triggers on tractable controls (`3-XOR` / affine equations over $\mathbb{F}_2$, Horn/2-SAT, bipartite matching, or monotone-only gaps broken by non-monotone cancellation).  
   *Verified kernel anchor:* `Becoming.FieldElimination.glues_iff`, `ProjectionVsComputation.monotone_lower_bound_cannot_entail_general_lower_bound`.

3. **Wall 3 — Natural Proofs Wall (Razborov–Rudich 1997):**  
   *Trigger:* Fails if the distinguishing Boolean circuit/formula property is (i) useful against $P/\mathrm{poly}$ (or target class), (ii) $P/\mathrm{poly}$-constructive on truth tables, and (iii) large ($2^{-O(n)}$ density over truth tables), which would break strong pseudorandom functions.  
   *Verified kernel anchor:* `CompositionalDepth.NaturalProofsAndMetaFirewall` (`CB4`).

4. **Wall 4 — Algebrization & Cancellation Wall (Aaronson–Wigderson 2009; Bürgisser 2000):**  
   *Trigger:* Fails if the proof extends through low-degree algebraic extensions of arbitrary oracles, or conflates arithmetic separation ($VP \neq VNP$) with Boolean separation ($P \neq NP$).  
   *Verified kernel anchor:* `ALGEBRAIC-CANCELLATION.md` (`CB3`).

5. **Wall 5 — Convexity & Single-Phase Leaf-Sum Barrier (Hrubeš–Jukna–Kulikov–Pudlák 2010; `KRW1` `O1`–`O6`, `SC4`):**  
   *Trigger:* Fails if a proposed De Morgan formula or Karchmer–Wigderson lower bound relies on:
   - a **convex formal complexity measure** (sub-additive, literal-normalized $\le 1$, and convex in function/weight space—universally bounded by $O(N^2)$ per HJKP 2010), OR
   - a **static linear DV partition function** (`O1`: capped at $2N$), OR
   - a **single-phase Rényi-$\gamma$ leaf-area measure** (`O4`/`SC4`: $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$ on $P_{\mathrm{triv}}$), OR
   - a **uniform-fiber-mass or per-fiber diagonal-spectral leaf-sum hybrid** (including $\Psi_{\mathrm{H2}}(A, B) = \|D_A M_f D_B\|_2^2$, `O5` & `O6`), which is capped at $O(m^2) = O(N^2)$ by the 4-bit shallow Strong-Composition leaf $R_{\mathrm{sh}}$.  
   *Honesty boundary & pass condition:* Sub-additivity + leaf $=1$ alone does **not** trigger Wall 5 (since exact leaf size $L(R)$ itself is sub-additive and $=1$ on leaves). Passing Wall 5 requires explicitly breaking convexity/uniform-fiber-mass invariance—for instance via (a) a non-convex multi-stage measure switch across a shrinking sub-rectangle frontier (e.g., CKM STACS 2025 on Strong Composition, or Håstad/Dinur–Meir random-restriction shrinkage), or (b) a $\theta = \infty$ (min-entropy / predictability) single-trajectory adversarial walk dodging $R_{\mathrm{sh}}$—while for explicit functions in $\mathbf{P}$ also clearing the 1-random-layer $\frac{4}{27} N^3$ ceiling (`Target A`) and the static-routing `SC5`/`SC6` entropy wall.

6. **Wall 6 — Cook–Mertz Catalytic Reuse Mirror (Cook–Mertz STOC 2024):**  
   *Trigger:* Fails if a proposed lower bound on **space, branching programs, hierarchical/tree-composition evaluation, or non-tree DAG computation** (e.g., targeting $\mathbf{L}$ vs. $\mathbf{P}$, $\mathbf{NC}^1$ vs. $\mathbf{L}$, or pebbling-style $\Omega(\log^2 n)$ separation) implicitly assumes **clean/no-overwrite register semantics**—that intermediate workspaces cannot temporarily borrow arbitrary pre-existing state and algebraically restore it—without proving that the target model forbids catalytic reuse.  
   *Mathematical anchor:* Cook and Mertz (STOC 2024, *"Tree Evaluation is in Space $O(\log n \cdot \log \log n)$"*) proved that $\mathsf{TreeEval}$—long conjectured to require $\Omega(\log^2 n)$ space by standard pebble games—can be computed in $O(\log n \cdot \log \log n)$ space by **catalytic storage** (temporarily borrowing arbitrary full memory and restoring it via polynomial interpolation / roots of unity).  
   *Model calibration:* Wall 6 does **not** collapse De Morgan formula lower bounds (because De Morgan formulas are strictly tree-structured without shared mutable registers or catalytic state restoration). However, it mirrors Wall 2 inside space/composition complexity: just as false-block witnesses (`SC2`) and cross-block parity (`O2`) defeat naive block-independent KW accounting by borrowing information across agreeing blocks, catalytic algorithms defeat naive pebbling/hierarchical accounting by borrowing and restoring full auxiliary registers. Any conjecture bridging tree composition (`KRW`, `TreeEval`) to space, branching programs, or $\mathbf{P}$ vs. $\mathbf{L}$ must state its exact register/tree-isolation constraint and prove why catalytic borrowing-and-restoration (or cross-block cancellation) is impossible in that model.

### 2.2 Calibration Matrix: How Current Tracks (`CB1`–`CB4`, `KRW1`) Stand Against All Six Walls

| Track / Artifact | Wall 1 (BGS) | Wall 2 (Easy Control) | Wall 3 (Nat. Proofs) | Wall 4 (Algebrization) | Wall 5 (HJKP Convexity) | Wall 6 (Cook–Mertz Catalytic) |
|---|---|---|---|---|---|---|
| **`CB1` (`ComplexityBarriers`)** | Proves BGS itself (`P ⊊ EXP` only) | Explicitly separated (`3-XOR` vs `3-SAT`, monotone vs general) | Documented external firewall | Documented external firewall | Out of scope (no $> N^2$ formula claim) | Out of scope (bit-stack time/Resolution) |
| **`CB3` (`ALGEBRAIC-CANCELLATION`)** | Clear | Clear | Clear | Explicitly isolates `VP ≠ VNP ⇏ P ≠ NP` | Out of scope | Out of scope |
| **`CB4` (`CompositionalDepth`) + `P1` (`M_compat`)** | Non-relativizing KW game | Checked on `XOR_2 ⋄ MAJ_3`, `NM3_Bal` | Does not inspect truth tables | Non-algebraic (`Finset` CS) | **Blocked at $N^2$** (`Adv^2 \le N^2`, `O1`–`O6`, `SC4`) — **honestly stays $\le N^2$** | Safe for De Morgan formulas (tree-only); blocks lifting to space/DAGs |
| **`KRW1` Phase-3 Open Target (`O1-ST`)** | Non-relativizing KW game | Checked against `Parity_3 ⋄ Parity_3` 88-leaf protocol (`31.25%` violation) | Random $g$ existential (non-constructive on TT; explicitness via 2-step TT input avoids Nat. Proofs for $N^{3+\gamma}$) | Non-algebrizing if combinatorial single-trajectory $\theta=\infty$ | **Explicitly designed to pass Wall 5** via $\theta=\infty$ single-trajectory walk + 2-step random layer ($> \frac{4}{27}N^3$) | Safe for De Morgan formulas; **blocks** extrapolating `O1-ST` to space/branching-program lower bounds without proving non-catalyticity |

---

## 3. Ready-to-Apply Patch Blocks (Do Not Apply Here — For Main Landing)

### 3.1 Proposed Patch for `theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md`

```diff
--- a/theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md
+++ b/theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md
@@ -1,10 +1,10 @@
-# Complexity Boundary & Four-Wall Rejection Filter Charter
+# Complexity Boundary & Six-Wall Rejection Filter Charter
 
 [Home](../../../README.md) · [Formal Kernel](../KERNEL.md) · [Canonical Map](CANONICAL-MAP.md) · [One Page](../ONE-PAGE.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [Tests](../../../TESTS.md) · [Option 1 Decision Record](../../../sources/15-codex-theory-conversations/2026-12-04-complexity-route-option1-audit-and-charter.md)
 
 *4 December 2026. Placed under `theories/becoming/topics/` per [`_process/RESTRUCTURING-PLAN.md`](../../../_process/RESTRUCTURING-PLAN.md) Layout Contract Rule 1. Authorized under Ren's Option 1 (`方案1`) decision following a four-agent read-only audit; strictly local per `AGENTS.md` Rule 7.*
 
-> **Epistemic floor (Rules 1 & 2):** This repository has **not** proved $P \neq NP$, and no theorem in the current formal kernel entails $P \neq NP$ or $P = NP$. This charter defines (1) what is already proved on `main`, (2) an explicit algebraic correction, (3) the single post-convergence surgical milestone that belongs to this repository's mission, and (4) the Four-Wall Rejection Filter governing any future `P vs NP` conjecture.
+> **Epistemic floor (Rules 1 & 2):** This repository has **not** proved $P \neq NP$, and no theorem in the current formal kernel entails $P \neq NP$ or $P = NP$. This charter defines (1) what is already proved on `main`, (2) an explicit algebraic correction, (3) the single post-convergence surgical milestone that belongs to this repository's mission, and (4) the Six-Wall Rejection Filter governing any future `P vs NP` or super-quadratic complexity conjecture.
 
 ---
 
@@ -50,15 +50,17 @@
 
 ---
 
-## 4. Route B — The Four-Wall Rejection Filter
+## 4. Route B — The Six-Wall Rejection Filter
 
-Route B is maintained strictly as a **rejection filter**, not an active proof-attempt track. Any conjecture toward $P \neq NP$ (or unconditional CSP non-collapse) is rejected before Lean investment unless it explicitly clears all four walls:
+Route B is maintained strictly as a **rejection filter**, not an active proof-attempt track. Any conjecture toward $P \neq NP$, $P \not\subseteq NC^1$, $L \neq P$, super-quadratic De Morgan formula size, or unconditional CSP non-collapse is rejected before Lean investment unless it explicitly clears all six walls:
 
 1. **Relativization Wall (Baker–Gill–Solovay 1975):** Fails if the argument relies only on black-box query/diagonalization properties that hold relative to every oracle.
 2. **Easy-Control Mirror Wall (`3-XOR` / Tardos 1988 / Lichter–Pago):** Fails if the proposed obstruction also triggers on tractable controls (`3-XOR` over $\mathbb{F}_2$, bipartite matching, or monotone-only gaps broken by non-monotone cancellation).
 3. **Natural Proofs Wall (Razborov–Rudich 1997):** Fails if the distinguishing circuit property is useful, $P/\mathrm{poly}$-constructive on truth tables, and large ($2^{-O(n)}$ density), which would break strong pseudorandom functions.
 4. **Algebrization & Cancellation Wall (Aaronson–Wigderson 2009; Bürgisser 2000):** Fails if the proof extends through low-degree algebraic oracles, or conflates algebraic separation (`VP ≠ VNP`) with Boolean separation (`P ≠ NP`). *(Unverified external context: November 2026 external preprints reported machine-checked arithmetic `VP ≠ VNP` proofs; this repository has neither audited those proofs nor verified their statement alignment, and Boolean $P$ vs. $NP$ remains open.)*
+5. **Convexity & Single-Phase Leaf-Sum Barrier (Hrubeš–Jukna–Kulikov–Pudlák 2010):** Fails if a formula/KW lower bound relies on a convex formal complexity measure (sub-additive, literal-normalized $\le 1$, and convex in function/weight space), a static linear DV potential, a single-phase Rényi-$\gamma$ leaf-area measure, or a uniform-fiber / diagonal-spectral leaf-sum hybrid—all of which stall at $O(N^2)$ (whereas non-convex multi-stage measure switches or $\theta = \infty$ single-trajectory walks escape this barrier).
+6. **Cook–Mertz Catalytic Reuse Mirror (Cook–Mertz STOC 2024):** Fails if a space, branching-program, or hierarchical tree-evaluation lower bound (`TreeEval` $\in \mathrm{SPACE}(O(\log n \log \log n))$) implicitly assumes clean/no-overwrite register semantics without proving why the target model forbids algebraic borrowing-and-restoration of auxiliary memory (or cross-block cancellation).
 
-**Reopen bar:** Route B reopens only when a single concrete, new quantitative lemma is written down stating (a) its exact computational model, (b) why it spares the easy controls above, and (c) what known lower bound it strictly improves.
+**Reopen bar:** Route B reopens only when a single concrete, new quantitative lemma is written down stating (a) its exact computational model (including tree vs. catalytic/DAG register rules), (b) why it spares the easy controls and barriers above, and (c) what known lower bound it strictly improves.
 
 ---
```

---

### 3.2 Proposed Patch for `drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md`

```diff
--- a/drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md
+++ b/drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md
@@ -27,21 +27,21 @@ flowchart TD
 
     W1 --> L2["Level 2: Single-Phase Compositional Breakthroughs (Dissolving CB4 Walls 1 & 2)"]
     W2 --> L2
-    L2 --> P1["Theorem P1 (dv-theory): M_compat alpha=1/2 DV Lift on STANDARD KW_{f ⋄ g}"]
+    L2 --> P1["Theorem P1 (dv-theory): alpha=1/2 DV Re-Derivation & Lean Lift of LLS (2006) Adversary on KW_{f ⋄ g}"]
     L2 --> SC3["Theorems SC3 & SC8 (strong-comp): Fiber-Normalized kappa_{1/2} on STRONG KW_f ⊛ KW_g"]
-    P1 --> P1R["L(IP_{2r}) >= 2r^2 (exact), L(XOR_2 ⋄ MAJ_3) >= 16, D >= 4 (8,728 splits PASS)"]
+    P1 --> P1R["Recovers L(IP_{2r}) >= 2r^2, L(XOR_2 ⋄ MAJ_3) >= 16, D >= 4 inside DV (8,728 splits PASS)"]
     SC3 --> SC3R["L(XOR_2 ⊛ NAE_3) >= 23, L(XOR_2 ⊛ MAJ_3) >= 19 (SC3-slice), L(XOR_m ⊛ AND_k) >= k*m^2"]
 
-    P1R --> N2WALL["Level 3: The Exact N^2 Single-Phase & Leaf-Sum Barrier"]
+    P1R --> N2WALL["Level 3: The N^2 Convexity & Uniform-Fiber Leaf-Sum Barrier (HJKP 2010 + O1-O6)"]
     SC3R --> N2WALL
     N2WALL --> O1["O1: Static DV <= log_2(2N)"]
     N2WALL --> O2["O2: Total-Correlation Arbitrage (opt eta = 0)"]
     N2WALL --> O4["O4 & SC4: Renyi-gamma Conservation 1/(1-g) + (1-2g)/(1-g) = 2"]
-    N2WALL --> O5["O5 & O6: 4-Bit Shallow Leaf R_sh caps even zero-drift theta=inf H2 at O(m^2)"]
+    N2WALL --> O5["O5 & O6: 4-Bit Shallow Leaf R_sh caps uniform-fiber & H2 spectral hybrids at O(m^2)"]
 
     N2WALL --> L4["Level 4: Beyond N^2 — Single-Trajectory Walk & Cubic N^{3-o(1)} Wall"]
     L4 --> O3["O3: Switching-Component Phase Transition (1+1/theta -> 1 bit iff theta = inf)"]
-    L4 --> DM["SC7 & SC8: Dinur-Meir N^{3-o(1)} on IP_{2r} vs MAJ_3^{⋄t} bias wall (rho_mono=3/4)"]
+    L4 --> DM["SC7 & SC8: IP_{2r} exact 2r^2 reversible coupling + y=1^r Parity_r -> N^{3-o(1)} vs MAJ_3^{⋄t} bias wall"]
     L4 --> N3["Target A: 1-Random-Layer Ceiling max(M^2 T) = (4/27) N^3 (2-step needed for > N^3)"]
 
     L4 --> OBS1["Level 5: True Open Frontier — Or Meir's Obstacle 1"]
@@ -58,8 +58,8 @@ flowchart TD
 | ID | Track | Exact Proved Statement | Scope / Game | Verification Receipt |
 |---|---|---|---|---|
 | **EIRS/HW** | `krw-lean` | Genuine two-stage $U_m \diamond U_k$ (`UnivCompose m k`): $2^{m+k} \le 4 \cdot p.\mathrm{leaves}$ and $m + k \le p.\mathrm{depth} + 2$ (matching upper bound `depth ≤ pm.depth + pk.depth`, tight at $m=k=1$), plus `DonskerVaradhan` bridge and `1/16` nonnegative leaf wall. | Two-stage Universal $U_m \diamond U_k$ | **Lean 4 COMPILED** (`-j1 -DwarningAsError=true`, EXIT 0, `#15`, `#25`). |
-| **P1 (`M_compat`)** | `dv-theory` + `krw-lean` | Margin-decoupled $\alpha$-DV equals $\log\|M_{A\times B}\|_{p\to p^*}$ with exact 1-bit sub-additivity (`Lemma 4.1`). At critical $\alpha=1/2$, lifting ANY nonnegative $(M_f, M_g)$ to `M_compat` on $S_{\mathrm{compat}} = \{(X,Y) : g(X_j)=g(Y_j)\Rightarrow X_j=Y_j\}$ proves $L(f\diamond g) \ge \mathrm{Adv}(f)^2 \mathrm{Adv}(g)^2$ (iterates to $\prod_r \mathrm{Adv}(g_r)^2$). Gives exact $L(\mathrm{IP}_{2r}) \ge 2r^2$ and $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16, D \ge 4$. | **Standard** $KW_{f \diamond g}$ (no `StrongComp`, no balance) | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, EXIT 0, `#60`/`#62`) + Python `-O` + **8,728 splits** (`#10`, `#18`). |
+| **P1 (`M_compat`)** | `dv-theory` + `krw-lean` | Variational $\alpha$-DV equals $\log\|M_{A\times B}\|_{p\to p^*}$ (`Lemma 4.1`). At critical $\alpha=1/2$, our finite-sum `M_compat` construction formalizes the nonnegative Laplante–Lee–Szegedy (2006) adversary composition bound $L(f\diamond g) \ge \mathrm{Adv}(f)^2 \mathrm{Adv}(g)^2$ (cf. Filmus–Meir–Tal 2021 on adversary-tight KRW inner functions) inside DV on **standard** $KW_{f\diamond g}$ (recovering $L(\mathrm{IP}_{2r}) \ge 2r^2$ and $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16, D \ge 4$) with no `StrongComp` or `BalancedWitness`, dissolving CB4's two open Lean walls. | **Standard** $KW_{f \diamond g}$ (no `StrongComp`, no balance) | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, EXIT 0, `#60`/`#62`) + Python `-O` + **8,728 splits** (`#10`, `#18`). |
 | **SC1–SC3 & P2** | `strong-comp` + `dv-theory` + `krw-lean` | Exact `KW_f ⊛ KW_g` spec (`g(X_i) ≠ g(Y_i) ∧ X_{i,j} ≠ Y_{i,j}`), sequential upper bound (`SC1`), and unconditional fiber-normalized lower bound $L(\mathrm{KW}_f \circledast \mathrm{KW}_g) \ge \mathrm{Khrap}(f) \cdot \kappa_{\mathrm{prot},1/2}(g)^2 \ge \mathrm{Khrap}(f)\mathrm{Khrap}(g)$ plus Rényi-$\gamma$ Pareto family $L(\mathrm{XOR}_m \circledast g) \ge (m \cdot \kappa_{\mathrm{prot},\gamma}(g))^{\frac{1}{1-\gamma}}$ (`P2`, $\gamma\in(0,1/2]$) and iterated `SC3-iter`. | **Strong** $KW_f \circledast KW_g$ (no balance needed for `SC3`) | **Lean 4 COMPILED** (`StrongComposition.lean` `759d1c97ea`, EXIT 0, `#60`/`#62`) + Python `-O` (`7/7` tests, `#18`/`#21`). |
 | **SC5 (sharpened)** | `strong-comp` + `krw-lean` | Under bounded side-block divergence $D_{\mathrm{KL}}(Q_{a,b} \| U_{Z_A}\otimes U_{Z_B}) \le B$ nats (equaling $I_{Q_{a,b}}(Z_A; Z_B)$ under uniform marginals), $L(\mathrm{KW}_f \circledast_B^{\mathrm{MI}} \mathrm{KW}_g) \ge e^{-B} \mathrm{Khrap}(f) \kappa_{\mathrm{prot},1/2}(g)^2$ (and $e^{-\frac{\gamma}{1-\gamma}B}(m\kappa_{\mathrm{prot},\gamma}(g))^{\frac{1}{1-\gamma}}$ for $\mathrm{XOR}_m$) — costing $1$ depth bit per bit of KL divergence. | Relaxed Strong $KW_f \circledast_B^{\mathrm{MI}} KW_g$ | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, EXIT 0, `#60`/`#62`) + Python `-O` (`#18`/`#21`). |
-| **SC7 & SC8** | `strong-comp` | Exact reversible Hamming-1 coupling on $\mathrm{IP}_{2r}$ proves $L(\mathrm{IP}_{2r}) \ge 2r^2$ ($r\ge 1$), 1-bit resilience ($r\ge 2$), $\Phi_{\mathrm{IP}_{2r}}(p) = 1-(1-p)^r$, and $L(f\diamond \mathrm{IP}_{2r}) \ge \tilde{\Omega}(L(f) r^2) \Rightarrow N^{3-o(1)}$ via Dinur–Meir. Sub-domain `SC3-slice` proves exact $L(\mathrm{XOR}_m \circledast \mathrm{AND}_k) \ge k m^2$ and **`L(XOR_2 ⊛ MAJ_3) ≥ 19`** (within 1 of naive $20$). | Standard ($\mathrm{IP}_{2r}$) & Strong (`SC3-slice`) | Python `-O` (`dm_nonlinear_probe.py`, `7/7` tests), `@verifier` `#32` PASS. |
+| **SC7 & SC8** | `strong-comp` | On $\mathrm{IP}_{2r}$, exact reversible Hamming-1 coupling under $\mu^{\otimes r}$ proves standalone $L(\mathrm{IP}_{2r}) \ge 2r^2$ ($r\ge 1$), 1-bit resilience ($r\ge 2$), and $\Phi_{\mathrm{IP}_{2r}}(p) = 1-(1-p)^r$ (while 1-bit interior conditioning collapses $\mathrm{IP}_4$ entropy $2\to 0$); $L(f\diamond \mathrm{IP}_{2r}) \ge \tilde{\Omega}(L(f) r^2) \Rightarrow N^{3-o(1)}$ follows directly by restricting $y=1^r$ to $\mathrm{Parity}_r$ and applying Dinur–Meir (2018). Sub-domain `SC3-slice` proves exact $L(\mathrm{XOR}_m \circledast \mathrm{AND}_k) \ge k m^2$ and **`L(XOR_2 ⊛ MAJ_3) ≥ 19`** (within 1 of naive $20$). | Standard ($\mathrm{IP}_{2r}$) & Strong (`SC3-slice`) | Python `-O` (`dm_nonlinear_probe.py`, `7/7` tests), `@verifier` `#32` PASS. |
 | **P3 & 1-Step Peel** | `dv-theory` + `adversarial-lab` | 1-step Cauchy–Schwarz slack peeling upgrades `MAJ_3` from `4 → 5` exact (`test_two_phase_peeling.py`) and unconditionally proves **`L(Parity_3 ⋄ Parity_3) ≥ 82 > 81`** via $\gcd(81, 256)=1$ across all 255 root splits (`two_phase_probe.py`); `D_∞ ≥ τ` peeling reaches `84 > 81` on the cross-block 88-leaf protocol. | **Standard** $KW_{f \diamond g}$ | Python `-O`, `@verifier` `#34`/`#38` PASS. |
 
 ### 2.2 Sharp Obstructions & Structural Barriers (Pinpointing Exactly Why Single-Phase & Leaf-Sum Methods Stall)
@@ -72,7 +72,7 @@ flowchart TD
 | **O2** | `dv-theory` | **Total-Correlation Arbitrage:** Adding $\eta(C(P_X)+C(P_Y))$ to $\alpha$-DV yields Alice drift $(1-\alpha)H(M) + \eta(\sum_i I(M;X_i)-H(M))$; unique minimax optimum is $\eta = 0$. | $\eta > 0$: correlated repetition ($X_1=\dots=X_m=Z$) inflates drift to $1-\alpha+(m-1)\eta$; $\eta < 0$: cross-block parity inflates drift to $1-\alpha+|\eta|$. | Python `-O`, `@verifier` `#18` PASS. |
 | **O3** | `dv-theory` + `krw-lean` | **Switching-Component Arbitrage & Exact $\theta$-DV Phase Transition:** Heavy-branch Rényi-$(1+\theta)$ DV drift is $\le (1+1/\theta)\log_2(1/p_b)$ across all $m$ blocks simultaneously, asymptotically exact as $s\to\infty$; hits $1$ bit iff $\theta=\infty$ (min-entropy / Dinur–Meir predictability). | L-shape $A=A_0\sqcup A_1 \subseteq [s]\times[s]$ ($I_A < 1$ bit): at $\theta=0$, BOTH branches jump $\frac{1}{2}\log_2 s + 1 \to \infty$ (`XOR_2⋄MAJ_3` fiber `|A|=7→4|3` jumps $1.6645>1$ bit at $\theta=0$ vs $0.8074\le\log_2(7/4)$ at $\theta=\infty$). | **Lean 4 COMPILED** (`FrontierBridge.lean` `759d1c97ea`, `#60`/`#62`) + Python `-O` (`#10`, `#18`). |
 | **O4 & SC4** | `dv-theory` + `strong-comp` + `krw-lean` | **Single-Phase $N^2$ Conservation Law:** For every non-constant $g$ and $\gamma\in(0,1/2]$, $\kappa_{\mathrm{prot},\gamma}(g) \le \sum_{t=0}^{k-1} 2^{(1-2\gamma)(t+1)}$ ($\le k$ at $\gamma=1/2$); at $m=2^k$, $\frac{1}{1-\gamma} + \frac{1-2\gamma}{1-\gamma} \equiv 2$. Likewise `P1` obeys $\mathrm{Adv}(h)^2 \le N^2$. | Trivial protocol $P_{\mathrm{triv}}$; proves every single-phase Rényi-$\gamma$ or spectral adversary measure stalls at $N^2$. | **Lean 4 COMPILED** (`StrongComposition.lean` `kappaHalf_triv_le_k` `759d1c97ea`, `#60`/`#62`) + Python `-O` (`#18`/`#21`). |
-| **O5 & O6** | `dv-theory` | **Two-Phase Leaf-Sum Barrier & Coupled $\theta=\infty$ Hybrid Cap:** (1) 4-bit shallow Strong-Comp leaf $R_{\mathrm{sh}}$ (`L=1`) absorbs $\rho_{\mathrm{mono}}(g)^2$ of outer edges; (2) bottom $2^k$ leaves of $P_{\mathrm{triv}}$ contribute $1$ to $\kappa_{1/2}$; (3) for balanced $g$, $\rho_{\mathrm{mono}}(g) = \frac{1}{2} + \max_r |\hat{g}(\{r\})| \ge \frac{1}{2}$ ($\tau(g) \le 1$ bit; $0.4150$ bits on `MAJ_3`); (4) coupled $\theta=\infty$ hybrid $\Psi_{\mathrm{H2}} = \|D_A M_f D_B\|_2^2$ has **exact factor-1 sub-additivity** (zero drift loss) yet is still capped at $m^2/\rho_{\mathrm{mono}}(g)^2 \le 4 m^2$ by $R_{\mathrm{sh}}$. | Proves breaking $N^2$ requires a **single-trajectory top-down adversarial walk** (dodging $R_{\mathrm{sh}}$), not a global sub-additive leaf-sum bound. | Python `-O` (`test_two_phase_peeling.py`), `@verifier` `#38` PASS. |
+| **O5 & O6** | `dv-theory` | **Two-Phase Leaf-Sum Barrier & Coupled $\theta=\infty$ Hybrid Cap:** (1) 4-bit shallow Strong-Comp leaf $R_{\mathrm{sh}}$ (`L=1`) absorbs $\rho_{\mathrm{mono}}(g)^2$ of outer edges; (2) bottom $2^k$ leaves of $P_{\mathrm{triv}}$ contribute $1$ to $\kappa_{1/2}$; (3) for balanced $g$, $\rho_{\mathrm{mono}}(g) = \frac{1}{2} + \max_r |\hat{g}(\{r\})| \ge \frac{1}{2}$ ($\tau(g) \le 1$ bit; $0.4150$ bits on `MAJ_3`); (4) coupled $\theta=\infty$ hybrid $\Psi_{\mathrm{H2}} = \|D_A M_f D_B\|_2^2$ has **exact factor-1 sub-additivity** (zero drift loss) yet is still capped at $m^2/\rho_{\mathrm{mono}}(g)^2 \le 4 m^2$ by $R_{\mathrm{sh}}$. | Proves **convex / uniform-fiber-mass / single-phase spectral** leaf-sum hybrids (including `H2`) stall at $O(N^2)$ on $R_{\mathrm{sh}}$ (matching HJKP 2010), motivating either a **single-trajectory top-down adversarial walk** (dodging $R_{\mathrm{sh}}$) or a non-convex multi-stage measure switch (CKM 2025). | Python `-O` (`test_two_phase_peeling.py`), `@verifier` `#38` PASS. |
 | **P3(2)** | `dv-theory` | **Cross-Block Equitable Zero-Slack Split on `XOR_2 ⋄ MAJ_3`:** Active `M_compat` graph ($30$ active = $18$ `C_6 □ C_6` core + $12$ boundary) admits non-outer split $M_{\mathrm{eq}}(X) = u_0 \oplus \mathbf{1}[X_0 = \neg X_1]$ (`|A_0|=|A_1|=16`) with exact $8.0 + 8.0 = 16.0$. | Proves 1-step spectral slack alone cannot force `XOR_2 ⋄ MAJ_3` past `16` (depth $\ge 2$ required). | Python `-O`, `@verifier` `#38` PASS. |
 | **SC2, SC6, Target A** | `strong-comp` | **Obstacle-1 Separation, Static Routing No-Go & Cubic Ceiling:** (a) Exponential sub-rectangle gap `L_std = 1` vs `L_strong = L(g)` (`SC2`); (b) static shared-variable/expander routing forces fiber-conditioned entropy $\ge (m-1)(d-1)$ bits, crossing SC5's $2\log_2 d$ budget at $m=2, d\ge 7$ and $m\ge 3, d\ge 3$ (`SC6`); (c) 1-random-layer explicit ceiling $\max_{T+M=N} M^2 T = \frac{4}{27} N^3$; (d) `MAJ_3^{⋄t}` fails DM-3 (`Φ(p)=(3/2)p-(1/2)p³`, bias $3^{-t} > 0$, explicit ceiling $N^{2.2619-o(1)}$). | Proves overcoming Obstacle 1 requires protocol-conditioned dynamic tracking, and breaking $N^3$ explicitly requires 2-step random composition $g_1 \diamond g_2$. | Python `-O` (`7/7` tests), `@verifier` `#21`/`#32` PASS. |
 
@@ -100,12 +100,12 @@ flowchart TD
 
 Synthesizing all four tracks yields one razor-sharp structural conclusion:
 
-1. **Everything up to $N^2$ is now cleanly unified inside Donsker–Varadhan + Strong Composition:**
+1. **Everything up to $N^2$ is now cleanly unified inside Donsker–Varadhan + Strong Composition (Charter Wall 5 Calibration):**
    - Static DV ($\alpha=0$) is capped at $2N$ (**O1**).
-   - Margin-decoupled $\alpha=1/2$ DV (`M_compat`, **P1**) achieves exact multiplicative composition $L(f\diamond g)\ge \mathrm{Adv}(f)^2\mathrm{Adv}(g)^2$ on **standard** $KW_{f\diamond g}$ (dissolving both CB4 walls), while `SC3`/`SC8` push strong composition even tighter on `MAJ_3` ($19/20$) and `NAE_3` ($23/24$).
-   - **O2**, **O4/SC4**, **O5**, and **O6** prove that **neither** single-phase Rényi-$\gamma$/spectral bounds **nor** two-phase global sub-additive leaf-sum hybrids (even with exact factor-1 $\theta=\infty$ min-entropy coupling `H2`!) can surpass $O(N^2)$, because the 4-bit shallow leaf $R_{\mathrm{sh}}$ absorbs $\rho_{\mathrm{mono}}(g)^2 = \Omega(1)$ of outer edge mass.
+   - Margin-decoupled $\alpha=1/2$ DV (`M_compat`, **P1**) formalizes the Laplante–Lee–Szegedy (2006) nonnegative adversary composition bound $L(f\diamond g)\ge \mathrm{Adv}(f)^2\mathrm{Adv}(g)^2$ (cf. Filmus–Meir–Tal 2021) via pure finite-sum Cauchy–Schwarz inside DV on **standard** $KW_{f\diamond g}$ (dissolving both CB4 walls), while `SC3`/`SC8` strictly beat $\mathrm{Adv}(g)^2 = 4$ under Strong Composition on `MAJ_3` ($19/20$) and `NAE_3` ($23/24$).
+   - **O2**, **O4/SC4**, **O5**, and **O6** prove—matching the Hrubeš–Jukna–Kulikov–Pudlák (2010) Convexity Barrier (Charter Wall 5)—that **neither** single-phase Rényi-$\gamma$/spectral bounds **nor** uniform-fiber-mass / diagonal-spectral sub-additive leaf-sum hybrids (even with exact factor-1 $\theta=\infty$ min-entropy coupling `H2`!) can surpass $O(N^2)$, because the 4-bit shallow leaf $R_{\mathrm{sh}}$ absorbs $\rho_{\mathrm{mono}}(g)^2 = \Omega(1)$ of outer edge mass. (Sub-additivity + leaf $=1$ alone does *not* cap at $N^2$, as exact leaf size $L(R)$ itself and CKM 2025's non-convex two-stage formal measure switch show.)
 2. **To break $N^2$ (toward $N^{3-o(1)}$ and $\mathbf{P} \not\subseteq \mathbf{NC}^1$), two exact conditions are mandatory:**
-   - **Condition 1 (Top-Down Single-Trajectory Adversarial Walk at $\theta = \infty$):** By **O3 + O5 + O6**, the lower-bound engine MUST operate in the $\theta = \infty$ (min-entropy / predictability) limit AND follow a **single adversarial trajectory** down the protocol tree (dodging $R_{\mathrm{sh}}$ by stepping into the agreeing branch $(X_{i,r} = Y_{i,r})$ rather than summing over all leaves).
+   - **Condition 1 (Escaping the Convex / Uniform-Fiber $N^2$ Regime at $\theta = \infty$):** By **O3 + O5 + O6** and HJKP (2010), breaking $N^2$ requires leaving convex / uniform-fiber leaf-sum accounting—either via a **single adversarial trajectory** in the $\theta = \infty$ (min-entropy / predictability) limit down the protocol tree (dodging $R_{\mathrm{sh}}$ by stepping into the agreeing branch $(X_{i,r} = Y_{i,r})$) or via a non-convex multi-stage measure switch over a shrinking frontier (and per Charter Wall 6, formula bounds do not transfer automatically to space/DAG models where Cook–Mertz catalytic reuse applies).
    - **Condition 2 (Dynamic Protocol-Conditioned Obstacle-1 Decoupling + 2-Step Random Composition):** By **SC6**, static input-routing/expander tricks cannot keep side-block entropy below SC5's $e^{-B}$ decay threshold; by **Target A**, breaking the $\frac{4}{27} N^3$ cubic barrier for an explicit function in $\mathbf{P}$ requires proving a log-leaf surplus $\log_2 L(g_1 \diamond g_2) \ge (1+\gamma)k - O(\log k)$ ($\gamma > 0$) for *standard* composition of two random $k$-bit inner functions—preventing cross-block false-block shortcuts (`SC2` / `Parity_3 ⋄ Parity_3` $31.25\%$ violation) along the single-trajectory walk.
 3. **Verified Phase-3 Single-Trajectory Finale (`296238a9f5` & `50607d6148`):**
    - **Exact Obstacle-1 Bottleneck Conjecture (`strong-comp-beyond-cubic.md §7`, `296238a9f5`, verified `#46`):** Isolates the single breaking step in Meir (FOCS 2023)—the **Terminal Leaf-Projection / Anti-False-Block Contradiction Step**—and formulates the self-contained open bottlenecks `O1-ST_bridge` ($\log_2 L(\mathrm{KW}_{f\diamond g}) \ge \log_2 L(\mathrm{KW}_f \circledast \mathrm{KW}_g) - o(k) \Rightarrow L \ge N^{3.04-o(1)}$ via Meir 2023 + Håstad–Tal / Dinur–Meir shrinkage) and `O1-ST_iter` (removing Obstacle 2's $-(1-\gamma)m$ loss $\Rightarrow F_t \in \mathbf{P}$ with $D(F_t) = \Omega((\log N)^{3/2}) \Rightarrow \mathbf{P} \not\subseteq \mathbf{NC}^1$).
```

---

## 4. Falsification & Verification Criteria for Applying These Patches

1. **Zero new overclaims (`AGENTS.md` Rule 1):** After applying the patches above, no sentence in `UNIFIED-KRW-FRONTIER-SYNTHESIS.md`, `strong-comp-beyond-cubic.md`, `dv-decoupling-attack.md`, or `COMPLEXITY-BOUNDARY-CHARTER.md` may assert that *all* sub-additive leaf-sum potentials cap at $O(N^2)$, that `SC7`'s reversible coupling alone proves $N^{3-o(1)}$ for $f \diamond \mathrm{IP}_{2r}$, or that `P1` originates $\mathrm{Adv}(f\diamond g) \ge \mathrm{Adv}(f)\mathrm{Adv}(g)$ independently of LLS (2006) / FMT (2021).
2. **Existing verification suites unaffected:** Because these patches tighten prose, attribution, and charter rejection gates without weakening any theorem statement or Lean/Python code, all verified Python `-O` suites (`verify_dv_theorems.py`, `verify_sc_theorems.py`, `dm_nonlinear_probe.py`, `test_sc_theorems.py`, `test_two_phase_peeling.py`) remain 100% consistent with the revised claims.
3. **Six-Wall Governance Check:** Any future complexity proposal (including any work aiming at `O1-ST`) must include an explicit 6-row clearance note against Walls 1–6 before any Lean file is opened.
