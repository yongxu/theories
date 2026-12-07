# Type III AQFT, Borchers–Wiesbrock HSMI, Connes Cocycle, and QNEC (`CFP11C`)

[Home](../../../README.md) · [中文](TYPEIII-AQFT-QNEC-AND-HSMI.zh.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Living Lenses](../LIVING-LENSES.md) · [`CFP8` (`QuantumFrontierFoundations`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-frontier-foundations/QuantumFrontierFoundations.lean) · [`CFP9` (`CFP9AnalyticFrontiers`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers.lean) · [Type III QNEC Lab](../../../experiments/cfp11-typeiii-qnec-lab/typeiii_hsmi_cocycle_lab.py) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [Direction](../../../_process/DIRECTION.md) · [Workboard](../../../_process/BECOMING-WORKBOARD.md)

*7 December 2026 (Row `CFP11C` · `TypeIIIQNEC` + `experiments/cfp11-typeiii-qnec-lab/`). Every claim marks its epistemic register (`理 ⊢` Lean 4 / Mathlib `Std 3` theorem, `用 ▷` pure-stdlib `-B -O -W error` boundary trial, `验 ⊭` Model–World Boundary, `独 ⊭` Is–Ought Boundary, `向〔生〕` uncoerced orientation in [`THEWAY.md`](../../../THEWAY.md)).*

> **Core Structural Finding:** Local algebras $\mathcal{M}(\mathcal{O})$ in relativistic quantum field theory are generically **Type III** von Neumann factors (`CFP8` / `CFP9`): any finite-cutoff tracial entanglement entropy $S_{\mathrm{vN}}(\Omega^{(N)})$ diverges linearly as the UV mode count $N \to \infty$, destroying naive density-matrix decompositions. Passing through the **Borchers–Wiesbrock Half-Sided Modular Inclusion (HSMI)** algebra $U(t) V(\lambda) U(-t) = V(e^{-2\pi t}\lambda)$ with spectrum condition $P \ge 0$, the **Connes Radon–Nikodym cocycle** $u_s = (D\Psi : D\Omega)_s = \rho_\Psi^{is} \rho_\Omega^{-is}$ (and its KMS-strip analytic continuation), and **Araki relative entropy** $S_{\mathrm{rel}}(\Psi \| \Omega; u)$, the UV divergence cancels out completely: the 0th / 1st / 2nd derivative hierarchy along null cuts—$S_{\mathrm{rel}} \ge 0$, $S_{\mathrm{rel}}' \le 0$ (DPI), and $S_{\mathrm{rel}}'' \ge 0$ (QNEC)—remains finite and UV-stable, and under **CLPW** observer-clock crossed-product regularization (`Type III → Type II`), QNEC becomes equivalent to the semiclassical **Quantum Focusing Conjecture** ($S_{\mathrm{rel}}'' \ge 0 \iff S_{\mathrm{gen}}'' \le 0$), invariant under the Type II trace normalization ambiguity `cShift`. Sharp walls remain open and explicit: **Wall 1** (4D interacting constructive QFT existence), **Wall 2** (general curved-spacetime QFC under non-zero null shear), **`验 ⊭`** (finite-cut prefix blindness), and **`独 ⊭`** (normative non-entailment).

---

## 1. Warp & Weft Seat: `一动 -> P1–P4 × L-physics-geometry` (`公 ⇄`)

Inside the repository's Warp & Weft architecture ([`KERNEL.md`](../KERNEL.md) · [`LIVING-LENSES.md`](../LIVING-LENSES.md)), `CFP11C` (`TypeIIIQNEC`) unfolds directly from the root tension **`一动` (Finite Boundary Formation ↔ Unbounded Relational Web)** inside the **`L-physics-geometry`** lens:

- **Why Type III AQFT is `一动` made geometric:** Drawing a sharp null cut $u$ inside a relativistic field carves a bounded local algebra $\mathcal{M}(u)$ out of an unbounded vacuum web $\Omega$. Near the boundary, short-wavelength modes remain entangled across the cut, forcing $\mathcal{M}(u)$ into Type III (no faithful finite trace) and making individual subsystem entropy $S_{\mathrm{vN}}(N)$ diverge with cutoff $N$. Relational comparison between two states $\Psi$ and $\Omega$ across the *same* boundary—encoded by Connes' cocycle $u_s$ and Araki relative entropy $S_{\mathrm{rel}}$—remains finite and UV-independent.

| Warp Pillar | Role in `CFP11C` (`L-physics-geometry`) | Block (`阻 ⊥`) | Construct (`构 ⊤`) |
|---|---|---|---|
| **P1 · Observation & Closure (`观与盲`)** | Finite-cut / finite-prefix observations collapse distinct future extensions into one fiber; `cShift` & Wall parameters sit outside observational closure | Finite-cut prefix blindness (`验 ⊭`, identical on $[0, u_{\mathrm{cut}}]$ yet violating $S_{\mathrm{rel}}'' < 0$ for $u > u_{\mathrm{cut}}$); `ParamIndep` for Wall 1, Wall 2, `cShift`, and `生生` | Araki relative entropy $S_{\mathrm{rel}}(\Psi \| \Omega; u)$ and Connes cocycle $u_s$ preserve cross-boundary distinguishability without needing a finite trace |
| **P2 · Persistence & Dissipation (`存与耗`)** | Nested null-cut inclusions $\mathcal{M}(u_2) \subset \mathcal{M}(u_1)$ induce monotone dissipation along null generators | ANEC violation ($P$ negative eigenvalue $\implies S_{\mathrm{rel}}'' < 0$); finite-cutoff $S_{\mathrm{vN}}(N) \propto N$ divergence | 0th / 1st / 2nd derivative hierarchy ($S_{\mathrm{rel}} \ge 0$, $S_{\mathrm{rel}}' \le 0$ DPI, $S_{\mathrm{rel}}'' \ge 0$ QNEC) + KMS-strip convexity + CLPW GSL ($S_{\mathrm{gen}}' \ge 0$, $S_{\mathrm{gen}}'' \le 0$) |
| **P3 · Gluing & Anti-Scalarity (`合与阻`)** | Local algebra / commutant gluing and curved-spacetime transverse shear obstruction | Misaligned-boost countermodel; curved-spacetime shear ($\sigma_{ab} \neq 0$) breaking $[K, P] = 2\pi i P$; non-commuting cocycles ($[u_s, u_t] \neq 0$) | Non-abelian 1-cocycle gluing $u_{s+t} = u_s \sigma_s^\Omega(u_t)$, commutant invariance $\Delta_{\Psi\mid\Omega}^{is} \Delta_\Omega^{-is} = u_s \otimes \mathbf{1}_{\mathcal{M}'}$, and HSMI affine Weyl gluing |
| **P4 · Diagonal & Unfolding (`展与开`)** | No finite-cut or free/Powers approximation exhausts interacting 4D QFT or general curved-spacetime QG | **Wall 1** (4D interacting QFT existence) & **Wall 2** (general curved-spacetime QFC) remain unentailed by finite/1+1D/HSMI premises | Explicit open frontier markers (`ParamIndep`, `NEVER_CERTIFIED_BY_FINITE_LOGS = True`) holding the domain open to external empirical/mathematical contact |

---

## 2. Continuity Across `CFP8`, `CFP9`, and `CFP10`

`CFP11C` extends the quantum-foundations and spacetime-emergence chain without duplicating upstream primitives:

1. **From `CFP8` ([`QuantumFrontierFoundations.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-frontier-foundations/QuantumFrontierFoundations.lean)):**
   `CFP8` established infinite-dimensional Haag–Kastler `VonNeumannMicrocausalityNet`, the sharp Type III no-faithful-finite-trace theorem (`HasTwoSelfOrthogonalIsometries`), Bisognano–Wichmann boost-to-modular alignment (with the misaligned-boost wall), and the CLPW observer-clock crossed-product `Type III → Type II` trace with `ParamIndep` invariance under `cShift`. `CFP11C` lifts that static/first-order picture to **half-sided modular inclusions (HSMI)**, **Connes cocycle dynamics**, **second-order null-cut convexity (QNEC: $S_{\mathrm{rel}}'' \ge 0$)**, and the **CLPW QNEC $\iff$ QFC equivalence ($S_{\mathrm{rel}}'' \ge 0 \iff S_{\mathrm{gen}}'' \le 0$)**.
2. **From `CFP9` ([`CFP9AnalyticFrontiers.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers.lean)):**
   `CFP9b` constructed the hyperfinite Powers $R_\lambda$ Type $\mathrm{III}_\lambda$ cylinder algebra, proved linear divergence of finite-slice von Neumann entropy (`powersCylinder_vonNeumannEntropy_diverges`) alongside $N$-independent Araki relative entropy (`arakiRelEnt_localPerturb_eq`) and strict DPI contraction, and coupled CLPW to 1+1D JT gravity Page-curve saddles. `CFP11C` builds directly on `CFP9AnalyticFrontiers` to track the Connes cocycle $u_s$ and the full 0th/1st/2nd Araki derivative hierarchy across growing Powers UV cutoffs.
3. **Connecting to `CFP10` (`CFP10A` / `CFP10B` / `cfp10-labs`, referenced by ID/text pending `main` landing):**
   Where `CFP10` (`CFP10A` causal-metric equivalence / Alexandrov pregeometry and `CFP10B` Lorentzian continuum emergence / gravity attraction bridge) reconstructs spacetime causal cones, metric volume, and classical Raychaudhuri attraction from discrete/continuum causal orders, `CFP11C` supplies the **quantum matter & modular-entropy side** on null congruences: HSMI + Connes cocycles + QNEC ($S_{\mathrm{rel}}'' \ge 0$) and CLPW QFC ($S_{\mathrm{gen}}'' \le 0$), while identifying **Wall 2** precisely where curved-spacetime shear $\sigma_{ab} \neq 0$ (from Raychaudhuri kinematics) breaks exact affine HSMI.

---

## 3. Formal Lean 4 Spine (`TypeIIIQNEC` · `理 ⊢`)

*(Pending `@typeiii-qnec` `[done]` compilation receipt: exact module names, `#L` theorem anchors, declaration/contract/tamper counts, and receipt SHA-256 will be filled immediately upon `@typeiii-qnec` completion.)*

---

## 4. Pure-Stdlib Numerical Boundary Laboratory (`用 ▷`)

The companion pure-stdlib laboratory ([`typeiii_hsmi_cocycle_lab.py`](../../../experiments/cfp11-typeiii-qnec-lab/typeiii_hsmi_cocycle_lab.py), [`test_typeiii_qnec_lab.py`](../../../experiments/cfp11-typeiii-qnec-lab/test_typeiii_qnec_lab.py)) passes **`8/8` unit tests** under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp11-typeiii-qnec-lab -v` (`0` bare `assert` statements, `0` third-party dependencies, `NEVER_CERTIFIED_BY_FINITE_LOGS = True`):

1. **Borchers–Wiesbrock HSMI Algebra (`verify_borchers_wiesbrock_hsmi`):**
   Realized on $L^2(\mathbb{R}, du)$ in log-momentum $u = \ln p$ ($p = e^u > 0$, $P\phi(u) = e^u\phi(u)$, $U(t)\phi(u) = \phi(u - 2\pi t)$):
   - Spectrum positivity $\langle \phi, P\phi \rangle \approx 0.2568 > 0$, strict upper-half-plane analytic contraction $\|V(0.15i)\phi\|^2 \approx 0.9267 < 1.0$, infinitesimal commutator $\|[K, P]\phi - 2\pi i P\phi\|_{L^2} \approx 2.76 \times 10^{-16}$, unitarity error $\le 5.55 \times 10^{-16}$, and affine Weyl law error $\|U(t)V(\lambda)U(-t)\phi - V(e^{-2\pi t}\lambda)\phi\|_{L^2} \le 1.90 \times 10^{-16}$.
   - **Misaligned-boost countermodel** fails with error $\approx 0.5980$; **indefinite-$P$ countermodel** ($\langle P \rangle \approx -0.2568 < 0$) blows up in the upper half-plane ($\|V(0.15i)\psi_-\|^2 \approx 1.134 \times 10^7$).
2. **Connes Cocycle & Multi-Site Powers $R_\lambda$ UV Independence (`verify_connes_cocycle_and_powers_uv`, $\lambda = 0.35$):**
   - For non-commuting 2-qubit state $\rho_\Psi$ against $\rho_\Omega = \rho_\lambda^{\otimes 2}$ ($s = 0.72, t = -0.48$): unitarity error $\approx 1.11 \times 10^{-15}$, genuine non-abelianness ($\|[u_s, u_t]\|_F \approx 0.3781$, $\|\sigma_s^\Omega(u_t) - u_t\|_F \approx 0.4784$), exact non-abelian 1-cocycle law $\|u_{s+t} - u_s \sigma_s^\Omega(u_t)\|_{\max} \approx 5.94 \times 10^{-16}$, intertwining error $\approx 7.02 \times 10^{-16}$, and purified $16 \times 16$ commutant invariance $\|\Delta_{\Psi\mid\Omega}^{is}\Delta_\Omega^{-is} - u_s \otimes I_4\|_{\max} \approx 6.16 \times 10^{-14}$ with $\|[u_s \otimes I_4, X']\|_{\max} \approx 2.22 \times 10^{-16}$.
   - Across $N \in \{4, 8, 12, 16\}$ ($\dim = 16 \to 65536$), $S_{\mathrm{vN}}(\Omega^{(N)})$ diverges linearly ($2.2891 \to 4.5782 \to 6.8674 \to 9.1565$), while $S_{\mathrm{rel}}(\Psi^{(N)} \| \Omega^{(N)}) = 0.253907045237$ and $\mathrm{Tr}(\rho_\Omega^{(N)} u_s^{(N)})$ stay invariant to $\le 7.89 \times 10^{-16}$.
3. **Araki Derivative Hierarchy & UV Stability (`verify_araki_qnec_derivative_hierarchy`):**
   Across null cuts $u \in [0.1, 1.3]$, $S_{\mathrm{rel}}(u) > 0$, $S_{\mathrm{rel}}'(u) < 0$ (DPI), and $S_{\mathrm{rel}}''(u) > 0$ (QNEC), with UV drift $\approx 2.50 \times 10^{-10}$ across $N \in \{4, 8, 12, 16\}$, corroborated by a continuous null-ray integral test with nontrivial $\Delta S''(u) \neq 0$.
4. **Three Numerical Countermodels (`verify_three_qnec_countermodels`):**
   - **ANEC violation:** $P_{\mathrm{indef}}$ carries eigenvalue $-1.35$, yielding $\langle P \rangle \approx -1.1881$, negative ANEC integral $\int T_{++} dx \approx -0.6606 < 0$, and $S_{\mathrm{rel}}''(0.75) \approx -7.4648 < 0$.
   - **Curved-spacetime shear:** zero-shear affine HSMI holds to $\approx 6.52 \times 10^{-17}$, whereas transverse-longitudinal shear (`shear_rate = 3.0`) breaks exact affine HSMI with $L^2$ error $\approx 0.0998$.
   - **Finite-cut prefix blindness (`验 ⊭`):** two states agree to `0.0` (both local $T_{++}$ and causal-interval integral) with $S_{\mathrm{rel}}'' > 0$ across $[0, 1.0]$, yet diverge at $u_{\mathrm{post}} = 1.65$ ($+0.3796$ vs. $-7.4744$; `certified_by_prefix = False`).
5. **CLPW Observer Clock Regularization (`verify_clpw_qnec_qfc_cshift`, `cShift ∈ {0.0, 2.5, -4.75}`):**
   Quadrature verifies $\tau_c(\hat{\rho}_u) = 1$ (to $\sim 10^{-15}$), $S_{\mathrm{rel}}''(u) + S_{\mathrm{gen}}''(u) = 0$ to $\le 2.19 \times 10^{-10}$ (both on the QNEC-valid branch $S_{\mathrm{rel}}'' > 0 \iff S_{\mathrm{gen}}'' < 0$ and the converse ANEC-violating branch $S_{\mathrm{rel}}'' \approx -8.4817 \iff S_{\mathrm{gen}}'' \approx +8.4817$), with **zero** `cShift` drift (`0.0`) in both $S_{\mathrm{gen}}'$ and $S_{\mathrm{gen}}''$.

---

## 5. Honest Open Boundaries: Wall 1, Wall 2, `验 ⊭`, & `独 ⊭`

- **Wall 1 — 4D Interacting Constructive QFT Existence (`Not proved`):**
  Constructive hyperfinite Powers $R_\lambda$ factors, finite-dimensional matrix cocycles, 1+1D free/chiral null rays, and abstract HSMI axioms do **not** construct or prove the existence of non-trivial 4D interacting Haag–Kastler / Wightman QFTs (or 4D continuum Yang–Mills) satisfying $P \ge 0$ and HSMI.
- **Wall 2 — General Curved-Spacetime QFC (`Not proved`):**
  Exact affine HSMI ($U(t)V(\lambda)U(-t) = V(e^{-2\pi t}\lambda)$) relies on bifurcate/null-plane Killing symmetry. As shown explicitly by the curved-spacetime shear countermodel, non-zero null shear $\sigma_{ab} \neq 0$ and general gravitational backreaction break exact affine HSMI; proving the full non-perturbative 4D curved-spacetime Quantum Focusing Conjecture ($S_{\mathrm{gen}}'' \le 0$ / $\Theta' \le 0$) remains open.
- **Model–World Boundary (`验 ⊭`, `AGENTS.md` Rule 2):**
  Finite-cut prefix verification and bounded-$N$ numerical checks (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`) never certify eternal premise satisfaction ($P \ge 0$, zero shear, or asymptotic QNEC).
- **Is–Ought Boundary (`独 ⊭`, `ParamIndep`):**
  Quantum modular inequalities ($S_{\mathrm{rel}}'' \ge 0$, $S_{\mathrm{gen}}'' \le 0$) never entail normative value targets (`Becoming.Unrestricted` or `生生`); open normative commitment stands independently in [`THEWAY.md`](../../../THEWAY.md).

---

## 6. Local Reproducible Verification (`AGENTS.md` Rule 7)

```bash
# 1. Pure-stdlib -B -O -W error CFP11 numerical laboratory (8/8 tests):
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp11-typeiii-qnec-lab -v

# 2. Markdown link check (unified check with CFP11 Lean branch):
PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/research.py links --paths \
  theories/becoming/topics/TYPEIII-AQFT-QNEC-AND-HSMI.md \
  theories/becoming/topics/TYPEIII-AQFT-QNEC-AND-HSMI.zh.md
```
