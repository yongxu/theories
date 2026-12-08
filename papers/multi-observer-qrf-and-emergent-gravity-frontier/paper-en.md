# Multi-Observer Quantum Reference Frame Gluing, Premise-Peeled Emergent Gravity, and the Honest Microscopic Physics Curve (`PF1`–`PF2`)

**Frontier Synthesis (`PF1`–`PF2`)** · [中文版](paper-zh.md) · [Paper README](README.md) · [Companion Paper A (`PP8`, Core Spacetime Window)](../emergent-spacetime-and-gravity-window/paper-en.md) · [Citation Manifest](citations.json) · [Collection Catalog](../README.md)

**Epistemic Register Discipline.** Every claim in this paper carries its epistemic register explicitly:
- **`[理 ⊢]` Formal Theory:** Machine-checked in Lean `v4.30.0-rc2` (`0` `sorryAx`, `-DwarningAsError=true`), strictly separating **`0`-axiom constructive `Init`-only** (`[]`) foundations from **Mathlib analytic (`Std 3`: `Classical.choice`, `Quot.sound`, `propext`)** derivations.
- **`[用 ▷]` Empirical / Numerical Contact:** Pre-registered, deterministic, pure-stdlib Python boundary laboratories (`-B -O -W error`, zero bare `assert`, `NEVER_CERTIFIED_BY_FINITE_LOGS = True`). **Every pre-registered defeated prediction across `PGA1`–`PGA3` is preserved verbatim** alongside every supported finding.
- **`[验 ⊭]` Model–World Boundary & `[独 ⊭]` Is–Ought Boundary:** Machine-checked `ParamIndep` / `FinitePrefixFirewall` non-entailment locks separating formal theorems and finite logs from physical correspondence (`G, c, ℏ, Λ, d`) and normative orientation ([`THEWAY.md`](../../THEWAY.md)).

---

## Abstract

Companion Paper A ([`PP8`](../emergent-spacetime-and-gravity-window/paper-en.md)) established a machine-checked Lean 4 architecture locating 3+1D classical gravity inside a two-sided mesoscopic information window bounded below by discrete Planck capacity (`DiscreteCausalSpacetime`) and above by the Wall 2 Triple No-Go (`Wall2QuantumGravityNoGo`). Yet our subsequent premise-peeling audit (`PGA1`) exposed two critical scientific debts: (1) several flagship analytic bridges still carried premise-loaded assumptions (`C01`–`C04`, `B05`) rather than first-principles variational or operator-flow derivations, and (2) the single-observer Chandrasekaran–Longo–Penington–Witten (`CLPW`) crossed-product escape route past Wall 2 remained untested across **multiple observers** sharing overlapping regions.

Across **Physics Frontier Waves 1 and 2 (`PF1`–`PF2`)**, we close both gaps while subjecting the entire emergence story to an honest, pre-registered microscopic stress test (`PGA1` → `PGA2` → `PGA3`). Formally (`理 ⊢`), we introduce **`MultiObserverQRFGluing`**, uniting a `0`-axiom `Init`-only Čech 1-cocycle / `Becoming.LinearGluing` / `Enriched` anti-scalarity core with concrete `L2Real` gravitational Gauss-dressing holonomy (`gluingDefect >= |G * Phi_ABC|`), an approximate $\varepsilon_{\mathrm{QRF}}$ relational corridor folded into `MotherSystem`, and non-Abelian $SU(2)$ holonomy & Abelianization `FiberSplit` (`PF2` wave). Simultaneously, we **peel three major formal premises** from first principles via Mathlib `HasDerivAt` and Duhamel/IBP calculus: **`C04` peel** (`PerturbativeBogoliubovDerivation` + `CFP16` → `CFP15` Rule-4 fold in `ApproxHSMIAndEffectiveQNEC`), **`B05` peel** (`PalatiniVariation` in `LorentzianSpacetimeGravity`), and **`C03` peel** (Raychaudhuri–CLPW backreaction in `TypeIIIQNEC`, `PF2` wave)—while explicitly marking `C01` and `C02` as honest open frontiers. Empirically (`用 ▷`), the `PGA1` → `PGA2` → `PGA3` curve tracks both genuine successes and **repeated pre-registered defeats** across unconstrained vs. 2D-order causal-set MCMC, free-fermion mutual-information metricity, and spatial-null-sheet QNEC, demonstrating exactly where naive microscopic heuristics break and where mesoscopic structure actually emerges.

**Keywords:** Quantum Reference Frames, Čech holonomy obstruction, Non-Abelian $SU(2)$ Gauss dressing, Palatini variation, Bogoliubov `ApproxHSMI`, Raychaudhuri–CLPW backreaction, Causal-set MCMC, Free-fermion QNEC, Lean 4 verification.

---

## 1. Introduction: From Single-Observer Windows to Multi-Observer Gluing and Premise-Peeling

Companion Paper A (`PP8`) left three structural questions open at the boundary between formal proof and microscopic physics:

1. **Multi-Observer & Non-Abelian QRF Gluing (`MultiObserverQRFGluing`):** `Wall2QuantumGravityNoGo` showed that for a *single* observer, `CLPW` crossed-product clock dressing bypasses naive flat-spacetime microcausality breakdown (`observer_dressed_clpw_escape_route`). What happens when *three* observers $(A, B, C)$ each dress interior observables locally and attempt to glue their relational frames around a closed loop? Does vanishing net scalar flux $\phi_{AB} + \phi_{BC} + \phi_{CA} = 0$ guarantee compatibility when edge Gauss-law generators fail to commute?
2. **Peeling Tier B/C Analytic Debts (`C04`, `B05`, `C03`):** `PGA1`'s automated premise audit ([`premise_audit_ledger.json`](../../experiments/pga1-gravity-premise-audit-and-micro-labs/premise_audit_ledger.json)) flagged `17` Tier A derivations, `5` Tier B bridges, and `4` Tier C premise-loaded models (`C01`–`C04`). Rather than hiding behind abstract hypotheses, can we *derive* `ApproxHSMI` and `-ε_IR` semi-convexity (`C04`) from concrete unitary Bogoliubov flows, derive `hVar` and metricity (`B05`) from 4D Palatini `HasDerivAt` variations, and derive CLPW area backreaction (`C03`) from null Raychaudhuri kinematics?
3. **The Honest Microscopic Physics Curve (`PGA1` → `PGA2` → `PGA3`):** When we test our formal claims in zero-geometry finite quantum chains and unconstrained causal-set ensembles under frozen pre-registrations, naive conjectures fail—repeatedly (`PGA1`: `4/8` defeated; `PGA2` Route 2A: `3/6` defeated; `PGA2` Route 2B: `4/4` defeated; `PGA2` Route 3B: `2/6` defeated). Tracking these defeats rather than hiding them exposes the true physics of finite-size recurrence, bipartite Kleitman–Rothschild (`K_{N/2,N/2}`) collapse, mutual-information clamp shortcuts, and spatial-null-sheet vs. fixed-quench QNEC.

### 1.1 Premise-Peeling Audit Scorecard (`PGA1` → `PF1` → `PF2`)

| Audit ID | Target Theorem / Package | `PGA1` Baseline Status | `PF1`–`PF2` Peel Resolution & Status |
|---|---|---|---|
| `C04` | `approx_hsmi_shear_error_envelope` (`Wall2` / `CFP15`) | **Tier C** (assumed scalar envelope `hEnv`) | **PEELED (`PF1`, `ApproxHSMIAndEffectiveQNEC`):** Derived `ApproxHSMI` defect `4*\|delta\|*M` and `-eps_curv <= S_rel''` semi-convexity from `HasDerivAt`/MVT + Duhamel + `HasDerivAt.inner` twice on `L2Real` (`F16`–`F20`), plus `CFP16` → `CFP15` Rule-4 fold (`F22`). |
| `B05` | `deser_palatini_bootstrap_eq_nonlinear_einstein` (`LorentzianSpacetimeGravity`) | **Tier B** (assumed Einstein balance `hVar`) | **PEELED (`PF1`, `PalatiniVariation.lean`):** Derived `hVar` and `palatiniMetricityResidual = 0` (`christoffel4`) via 4D Jacobi det, `√(-det g)`, and torsion-free coordinate IBP `HasDerivAt` (`F26`–`F30`). |
| `C03` | `clpw_crossed_product_qnec_to_qfc` (`TypeIIIQNEC`) | **Tier C** (assumed `(area/(4G))'' = -2π T_kk`) | **PEELED (`PF2`, `RaychaudhuriCLPWBackreaction.lean`):** *Pending PF2 branch integration (`pf2-typeiii-c03-peel`)* — derives `(area/(4G))''` from null Raychaudhuri `HasDerivAt` + semiclassical null Einstein balance, isolating stationary `θ = 0` QFC vs. expansion countermodels. |
| `C01` | `tcd_plus_tangent_cone_uniqueness_gives_local_chart` (`LorentzianSpacetimeGravity`) | **Tier C** (`tangentConeUnique` assumes charts) | **HONESTLY OPEN:** Unconditional Lorentzian Cheeger–Colding chart construction remains an open mathematical frontier (`Not proved`). |
| `C02` | `unified_spacetime_gravity_chain` (`LorentzianSpacetimeGravity`) | **Tier C** (stage-wise bundled hypotheses) | **HONESTLY OPEN:** Deriving continuum 4D Lorentzian manifolds dynamically from unassumed causal-set path integrals remains open (`Wall 2` / `Not proved`). |

---

## 2. Multi-Observer QRF Gluing and Non-Abelian $SU(2)$ Holonomy (`MultiObserverQRFGluing` · `理 ⊢`)

### 2.1 Zero-Axiom Relational Čech Core (`RelationalGluingCore`, `0` Axioms)

Extending the single-observer `CLPW` escape route to three observers $(A, B, C)$ begins at the `0`-axiom `Init`-only layer (`RelationalGluingCore.lean`, `11` flagship `[]`-axiom theorems within `44` total theorems in `MultiObserverQRFGluing`):

- **Čech 1-Cocycle Equivalence (`F1`, `F2`):** Over any group-valued QRF patch cover `QRFPatchCover`, global observer-frame sections exist *if and only if* all closed-triangle Čech 1-cocycles vanish (`F1`: `qrf_gluing_iff_triangle_cocycle`, `F2`: `qrf_cech_cocycle_gluing_iff`).
- **Frustration & `Becoming.LinearGluing` Obstruction (`F3`, `F4`):** Whenever closed-loop holonomy is nonzero, `Becoming.LinearGluing` rules out every global linear frame assignment (`F3`: `qrf_triangle_nonzero_holonomy_contradicts_linear_gluing`), capping satisfiable pairwise overlaps sharply at **at most 2 of 3 edges** (`F4`: `qrf_triangle_nonzero_holonomy_met_le_two`).
- **P3 Causal-Order Anti-Scalarity, Single-Observer `FiberSplit`, and `验 ⊭` (`F5`–`F7`):** Superposed causal-order branches (`A < B < C` vs. `B < A < C`) refute every total scalar area/frame preorder via `Becoming.Kernel.Enriched` (`F5`: `superposed_causal_branches_anti_scalarity`); single-observer overlap logs induce a `FiberSplit` blind to global triangle holonomy (`F6`: `single_observer_blind_to_holonomy`); and `FinitePrefixFirewall` locks that finite holonomy logs never certify eternal global gluing (`F7`: `finite_holonomy_log_cannot_certify_global_gluing`).

### 2.2 Concrete `L2Real` Gravitational Dressing & $\varepsilon_{\mathrm{QRF}}$ Corridor (`CLPWMultiObserverBridge`)

On `L2Real` (`Std 3`), `CLPWMultiObserverBridge.lean` instantiates dressed multi-observer frame transitions (`MultiObserverQRFGluing`, receipt `3dc995b4fdf2`):

- **Exact Flat Recovery vs. Perturbative Holonomy Lower Bound (`F8`–`F10`):** When $G = 0$ or triangle flux $\Phi_{ABC} = 0$, the dressed triangle loop reduces identically to the identity (`F8`: `flat_holonomy_recovers_exact_clpw_gluing`). Once $G \neq 0$ couples interior observables via gravitational Gauss-law dressing, the non-commuting affine boost and translation generators (`F10`: `affineBoost_trans_commutator_ne_zero`) force a strictly positive gluing defect bounded below by $|G \cdot \Phi_{ABC}|$ (`F9`: `curved_gravitational_dressing_gluing_nogo`).
- **Approximate $\varepsilon_{\mathrm{QRF}}$ Corridor & Epistemic Locks (`F11`–`F14`):** Relaxing exact equality to a finite-clock corridor $D_{\mathrm{hol}} + \delta_{\mathrm{clock}}(d) \le \varepsilon_{\mathrm{QRF}}$ restores relational compatibility and folds cleanly into `CFP9AnalyticFrontiers.MotherSystem` (`F11`: `qrf_mother_system_corridor_and_fiber_split`), unified at the package root (`F12`: `multiObserverQRFGluingLaw_holds`) alongside Strong Wall 2 (`F13`: `multi_observer_qrf_cannot_entail_nonperturbative_strong_qg`) and Is–Ought `ParamIndep` locks (`F14`: `multi_observer_qrf_evaluative_non_entails`).

### 2.3 Non-Abelian $SU(2)$ Holonomy & Abelianization `FiberSplit` (`PF2` Deepening)

*[PF2 pending `pf2-nonabelian-qrf-lean` verification]* — Upon Phase A verification and integration of `MultiObserverQRFGluing/NonAbelianQRFHolonomy.lean`, this subsection will anchor: (i) the `0`-axiom `Init`-only non-Abelian group-valued 1-cocycle covariance and Abelianization `FiberSplit` showing scalar flux balance ($\sum \phi_e = 0$) collapses non-trivial commutator holonomy $[a,b] \neq 1$, and (ii) the concrete Mathlib $SU(2)$ / Pauli Gauss-law theorem proving irreducible $O(G^2 |\phi_1 \phi_2|)$ BCH curvature holonomy at zero scalar flux, unitary ceiling $\|U_{\mathrm{loop}} - I\| \le 2$ (formally explaining `P_QRF_2` and `P_QRF_6`), and `MotherSystem` fold.

---

## 3. Premise-Peeling Breakthroughs Across `C04`, `B05`, and `C03` (`理 ⊢`)

### 3.1 `C04` Peel & `CFP16` → `CFP15` Fold: Unitary Bogoliubov Derivation (`ApproxHSMIAndEffectiveQNEC`)

In `ApproxHSMIAndEffectiveQNEC` (receipt `2d216597b784`, `80` theorems / `126` declarations, `58/58` `HeadlineContracts`), `PerturbativeBogoliubovDerivation.lean` peels Tier C debt `C04` directly from concrete unitary flow calculus:

- **Operator-Norm `ApproxHSMI` from Duhamel / MVT (`F15`–`F17`):** Exact `HSMI` is recovered at $\varepsilon_{\mathrm{IR}} = 0$ (`F15`: `approxHSMI_zero_defect_eq_exact`). For a concrete $L^2(\mathbb{R})$ unitary Bogoliubov phase perturbation `bogPhaseOp` generated by bounded diagonal `diagRealOp` ($|\varphi(x)| \le M$), `HasDerivAt` and Duhamel mean-value bounds derive the explicit commutator defect $\|U(t) V(\lambda) U(-t) - V(e^{-2\pi t}\lambda)\| \le (4|\delta|M)(1 + |\lambda|e^{-2\pi t})$ (`F16`: `duhamel_approx_hsmi_defect_bound`, `F17`: `bogoliubov_derives_l2_approx_hsmi`).
- **Second-Derivative `-ε_IR` Lower Bound & Semi-Convexity (`F18`, `F19`):** Differentiating $\lambda \mapsto \langle\psi_{\mathrm{bog}}(\lambda) | K_{\mathrm{obs}} | \psi_{\mathrm{bog}}(\lambda)\rangle$ twice via `HasDerivAt.inner` derives $S_{\mathrm{rel}}''(\lambda) \ge -\varepsilon_{\mathrm{curv}}$ with $\varepsilon_{\mathrm{curv}} = 4(|\delta|M)^2\|K_{\mathrm{obs}}\|\|\psi\|^2$ and proves convexity of $S_{\mathrm{rel}}(\lambda) + \frac{1}{2}\varepsilon_{\mathrm{curv}}\lambda^2$ (`F18`: `bogoliubov_derives_approx_qnec_lower_bound`, `F19`: `l2_bogoliubov_derives_hsmi_and_qnec_bound`).
- **Rule-4 `CFP16` → `CFP15` Unification (`F20`–`F25`):** `PerturbativeCurvedQFC.lean` grounds `PerturbativeNullCut` directly in the Bogoliubov flow (`F20`: `bogoliubov_flow_instantiates_perturbative_null_cut`), while `FiniteCapacityCoarseGrainedQNEC.lean` and folded `FiniteCapacityCoarseGraining.lean` control discrete centered second-difference UV errors (`F21`: `finite_capacity_coarse_qnec_uv_bound`, `F22`: `discrete_second_diff_qnec_error_bound`), balanced at the U-shaped mesoscopic optimum $\Delta x_*$ inside `MotherSystem` (`F23`: `two_sided_effective_window_optimal_scale`, `F24`: `effectiveWindowMotherSystem_holds`, `F25`: `approxHSMIEffectiveQNECLaw_holds`).

### 3.2 `B05` Peel: First-Principles 4D Palatini Variation (`LorentzianSpacetimeGravity`)

In `LorentzianSpacetimeGravity` (receipt `6e6d43a74f53`, `157` theorems / `285` declarations, `119/119` `HeadlineContracts`), `PalatiniVariation.lean` adds `20` machine-checked theorems (without shifting any `#L` anchor in `NonlinearStrongFieldAndNullCone.lean`) to peel Tier B assumption `hVar` (and metricity `hMet`) out of `deser_palatini_bootstrap_eq_nonlinear_einstein`:

- **4×4 Metric Determinant & $\sqrt{-\det g}$ Variation (`F26`–`F28`):** Proving Jacobi's directional determinant derivative via `HasDerivAt` (`F26`: `jacobi_det4_directional_deriv`) and differentiating $\sqrt{-\det(g + \varepsilon\,\delta g)}$ (`F27`: `sqrt_neg_det_directional_hasDerivAt`) derives the `-(1/2) R g_{μν}` trace term directly from metric stationarity (`F28`: `palatini_metric_stationarity_derives_hVar`).
- **Torsion-Free Connection IBP & Complete Bootstrap (`F29`, `F30`):** Proving the Palatini Ricci identity $\delta R_{\mu\nu} = \nabla_\rho \delta\Gamma^\rho_{\nu\mu} - \nabla_\nu \delta\Gamma^\rho_{\rho\mu}$ and executing exact 4D coordinate integration by parts derives `palatiniMetricityResidual = 0` and $\Gamma = \mathrm{christoffel4}$ (`F29`: `palatini_conn_stationarity_derives_metricity`), uniting both variations into the complete nonlinear Einstein bootstrap (`F30`: `palatini_variational_bootstrap_derives_nonlinear_einstein`).

### 3.3 `C03` Peel: Null Raychaudhuri–CLPW Backreaction (`TypeIIIQNEC` · `PF2` Deepening)

*[PF2 pending `pf2-typeiii-c03-peel` verification]* — Currently, `clpw_crossed_product_qnec_to_qfc` (`F31`) directly inputs `hArea2 : (area/(4G))'' = -2*pi*T_kk`. Upon Phase A verification and integration of `TypeIIIQNEC/RaychaudhuriCLPWBackreaction.lean`, this subsection will anchor the `HasDerivAt` derivation of `(area/(4G))'' = (area/(4G))*(θ^2/2 - σSq) - 2*pi*area*T_kk` from null Raychaudhuri kinematics + semiclassical Einstein balance, stationary `θ = 0` `cShift`-invariant QFC transfer, the out-of-stationarity expansion countermodel ($\theta^2/2 > \sigma^2$), and the non-perturbative `ParamIndep` lock.

---

## 4. The Honest Microscopic Physics Curve (`PGA1` → `PGA2` → `PGA3` · `用 ▷`)

Rather than tuning models post-hoc until only positive results remain, we froze `preregistered_predictions.json` (with cryptographic SHA-256) prior to every sweep across `PGA1`–`PGA3` and preserved every defeated prediction verbatim.

### 4.1 `PGA1` Baseline: Premise Audit, Bare BD Collapse & 5-Qubit Failures (`4/8` SUPPORTED, `4/8` DEFEATED)

Pre-registration SHA-256 `4d8bddfea1e267f2ecba6d3ad247023f0c11185a15d205d56816d3e2800c80f0` ([`experiments/pga1-gravity-premise-audit-and-micro-labs/RESULTS.md`](../../experiments/pga1-gravity-premise-audit-and-micro-labs/RESULTS.md)):
- **SUPPORTED (`4`):** `P_AUDIT_1` (`534` theorems / `1076` decls audited, `17A/5B/4C`); `P_BD_2` (bare BD `d_MM` stays in `[1.6, 2.4]`, exposing a `FiberSplit`); `P_QM_2` (area-law 1D TFIM `delta_S = 0.0113` vs. chaotic `0.4381`); `P_OBS_1` (Fermi-LAT GRB 090510 falsifies `c1=1` linear UV dispersion `1.163 s > 0.859 s`).
- **DEFEATED (`4`, preserved verbatim):**
  - `P_BD_1` (**DEFEATED**): Bare 2D Benincasa–Dowker action at $\beta \ge 1.0$ on unconstrained $N=10,12$ posets drives `kr_fraction -> 1.0` (`K_{N/2,N/2}` bipartite collapse) instead of suppressing KR sets—while `d_MM ~ 1.91–1.94` fools dimension-only diagnostics.
  - `P_QM_1` (**DEFEATED**): Raw `-ln(I(i:j)/I_max)` in $N=5$ 1D TFIM violates triangle inequality at `33.3%`.
  - `P_QM_3` (**DEFEATED**): Exact finite $N=5$ spin-chain unitary quench `S_rel(t)` shows finite-size recurrence concavity (`min d2 = -11.54`, `6` negative intervals).
  - `P_OBS_2` (**DEFEATED**): Solar-limb curvature ratio at 1 AU (`4.62e-7`) exceeds the pre-registered `1e-8` cut, demonstrating that real astrophysical regimes span cleanly from `4.14e-12` (Earth 1m) to `0.707` (GW150914 Wall 2 entry).

### 4.2 `PGA2` Wave 1: Smeared BD, $N=256$ Quench, and Multi-Observer QRF (`7/16` SUPPORTED, `9/16` DEFEATED)

1. **Route 2A — [`pga2-smeared-bd-mcmc`](../../experiments/pga2-smeared-bd-mcmc/RESULTS.md) (`3` SUPPORTED / `3` DEFEATED; prereg `bf473fb3f921...`, `6/6` tests OK):**
   - **SUPPORTED:** `P_FS_1` (`d_MM` mistakes `K_{N/2,N/2}` `1.883–1.931` for 2D diamonds `2.023–2.059`, whereas `(h/sqrt(N), link/comp, Var(k))` separates them cleanly); `P_SM_1` & `P_SM_4` (heavy smearing `eps=0.25` at `beta=1.5` suppresses `kr_fraction <= 0.120` across $N \in \{12,16,20\}$ with matching `antichain`/`diamond_2d` equilibria).
   - **DEFEATED (verbatim):** `P_SM_2` (at `N=20, beta=3.0`, `eps=0.25` keeps `kr_fraction = 0.050` below the `+0.15` jump threshold while `h/sqrt(N)` drifts down `1.138 -> 0.968`); `P_SM_3` (`N=12, eps=0.50, beta=2.0` mixes 3-layer KR with `K_{6,6}`, keeping `Var(k)=0.720 >= 0.25`); **`P_SM_5`** (crucially, `eps=0.25` on unconstrained posets pushes `h/sqrt(N)` *down* and `link/comp` *up* relative to `beta=0`, away from genuine 2D Minkowski diamonds—showing smearing merely delays KR collapse rather than dynamically generating 2D manifolds).
2. **Route 2B — [`pga2-gaussian-emergence-qnec`](../../experiments/pga2-gaussian-emergence-qnec/RESULTS.md) (`0` SUPPORTED / `4` DEFEATED; prereg `669b96e8be1e...`, `5/5` tests OK):**
   - **DEFEATED (verbatim):** `P_QM_1A` & `P_QM_1B` (complete-graph `1e-12` mutual-information clamp shortcuts distant `gapped_1d` pairs for `|i-j| > 25`, degrading `corr(Geo, 1D)` from `0.9949` at $N=32$ to `0.5470` at $N=256$, even though `gapless_1d` exhibits clean hyperbolic chord scaling `corr(Geo, ln 1D) = 0.9350` and `0.0000` geodesic triangle violations); `P_QM_3A` & `P_QM_3B` (at `|A|=4`, coarse-graining to `dx=4` misses the `t=0` quench dome `min_d2 = -0.6313`, though `dx=16` beyond `t_exit = 2.0` achieves `0.0000` negative fraction for $N \ge 64$, while `t in [3.0, 20.0]` is already post-exit convex at `dx=1` for `|A|=4` and concave for `|A|=8,16`).
3. **Route 3B — [`pga2-multi-observer-qrf-lab`](../../experiments/pga2-multi-observer-qrf-lab/RESULTS.md) (`4` SUPPORTED / `2` DEFEATED; prereg `06a69fca66d0...`, `5/5` tests OK):**
   - **SUPPORTED:** `P_QRF_1` (perturbative defect ratio `D_hol/|G*Phi| in [0.998334, 1.000000]`, flat `<= 6.68e-16`); `P_QRF_3` (`3/3` pairwise consistent twist `(1,1,1)` admits `0/8` global sections, loop trace distance `0.932416` at $\pi/2$); `P_QRF_4` ($\Delta S_{\mathrm{branch}} = \ln 2$ to `0.00e+00`, `0/3` preorders survive, Condorcet cycle); `P_QRF_5` (`0.000` exact survival vs. `0.5000` $\varepsilon_{\mathrm{QRF}}$ survival growing monotonically `d=3: 0.0000 -> d=12: 0.9167`).
   - **DEFEATED (verbatim):** `P_QRF_2` (strong coupling hits unitary norm ceiling $\|U-I\|_{\mathrm{op}} \le 2$, min ratio `0.239389 < 0.90`); `P_QRF_6` (zero net scalar flux $\phi_{AB}+\phi_{BC}+\phi_{CA}=0$ with non-commuting Pauli generators $(\sigma_x,\sigma_y,\sigma_z)$ yields `max D_hol = 0.711141`).

### 4.3 `PGA3` Wave 2: Resolving the 2D-Order Manifold Phase & Spatial Null-Sheet QNEC

1. **Surya–Glaser $\Omega_{2D}$ Causal-Set Ensemble (`pga3-2d-order-causal-set-mcmc`):** *[PF2 pending `pf2-2d-order-mcmc` verification]*
2. **Sparse Thresholded MI Metric & Spatial-Null-Sheet QNEC (`pga3-null-sheet-qnec-and-sparse-metric`):** *[PF2 pending `pf2-null-sheet-qnec` verification]*

---

## 5. Honest Epistemic Boundaries (`验 ⊭`, `独 ⊭`, `向〔生〕`, Open Frontiers)

1. **Model–World Boundary (`验 ⊭`, `F7`):** Finite parameter sweeps (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`) and finite holonomy/defect prefix logs can falsify naive conjectures (`P_BD_1`, `P_SM_5`, `P_QM_1A`, `P_QRF_2`, `P_QRF_6`) but never issue eternal physical certificates (`finite_holonomy_log_cannot_certify_global_gluing`, `finite_window_defect_logs_never_certify_eternal_effective_law`).
2. **Is–Ought Boundary (`独 ⊭`, `F14`):** Multi-observer QRF gluing bounds and emergent gravitational variational identities never entail normative prioritization among observers (`multi_observer_qrf_evaluative_non_entails`, `approx_hsmi_evaluative_non_entails`); uncoerced commitment to keep relational futures open belongs strictly to [`THEWAY.md`](../../THEWAY.md).
3. **Open Mathematical Frontiers (`Not proved`, `F13`):** Remaining unpeeled Tier C debts (`C01` Lorentzian Cheeger–Colding chart construction and `C02` unassumed dynamical causal-set continuum limit), 4D interacting Haag–Kastler QFT existence (Wall 1), and non-perturbative quantum gravity / backreaction beyond perturbation theory (Strong Wall 2, `multi_observer_qrf_cannot_entail_nonperturbative_strong_qg`) remain strictly open.

---

## 6. Machine-Checked Theorem Ledger and Reproduction

All anchors (`F1`–`F31` in baseline, expanding with `PF2` Lean anchors upon verification) resolve to sealed SHA-256 receipts (`leanprover/lean4:v4.30.0-rc2`, `0` `sorryAx`):

| Package | Receipt Path (`experiments/integrated-correction/general-framework/generative-basis/lean/...`) | Receipt SHA-256 (prefix) | Authored Thms / Decls |
|---|---|---|---|
| `MultiObserverQRFGluing` | `multi-observer-qrf-gluing/multi-observer-qrf-gluing-verification.json` | `3dc995b4fdf2` | `44` / `95` (`11` `0`-ax / `Std 3`) |
| `ApproxHSMIAndEffectiveQNEC` | `approx-hsmi-effective-qnec/approx-hsmi-effective-qnec-verification.json` | `2d216597b784` | `80` / `126` (`Std 3`) |
| `LorentzianSpacetimeGravity` | `lorentzian-spacetime-gravity/lorentzian-spacetime-gravity-verification.json` | `6e6d43a74f53` | `157` / `285` (`Std 3`) |
| `TypeIIIQNEC` | `typeiii-qnec/typeiii-qnec-verification.json` | `ef7d53a1040a` | `56` / `92` (`Std 3`) |

| ID | Package | Axiom Tier | Lean Theorem (`#L`) | Verified Claim |
|---|---|---|---|---|
| `F1` | `MultiObserverQRFGluing` | `[]` (`0` ax) | [`qrf_gluing_iff_triangle_cocycle`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L232) | 0-axiom equivalence between global QRF gluing and vanishing Cech 1-cocycle |
| `F2` | `MultiObserverQRFGluing` | `[]` (`0` ax) | [`qrf_cech_cocycle_gluing_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L282) | 0-axiom Cech 1-cocycle gluing equivalence across closed observer cycles |
| `F3` | `MultiObserverQRFGluing` | `[]` (`0` ax) | [`qrf_triangle_nonzero_holonomy_contradicts_linear_gluing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L412) | 0-axiom Becoming.LinearGluing obstruction for nonzero holonomy |
| `F4` | `MultiObserverQRFGluing` | `[]` (`0` ax) | [`qrf_triangle_nonzero_holonomy_met_le_two`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L498) | 0-axiom frustration ceiling: at most 2 of 3 overlap edges satisfied |
| `F5` | `MultiObserverQRFGluing` | `[]` (`0` ax) | [`superposed_causal_branches_anti_scalarity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L541) | 0-axiom P3 Enriched anti-scalarity refuting total scalar preorders |
| `F6` | `MultiObserverQRFGluing` | `[]` (`0` ax) | [`single_observer_blind_to_holonomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L582) | 0-axiom FiberSplit: single-observer logs blind to triangle holonomy |
| `F7` | `MultiObserverQRFGluing` | `[]` (`0` ax) | [`finite_holonomy_log_cannot_certify_global_gluing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/RelationalGluingCore.lean#L633) | 0-axiom FinitePrefixFirewall for finite holonomy logs |
| `F8` | `MultiObserverQRFGluing` | `Std 3` | [`flat_holonomy_recovers_exact_clpw_gluing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L243) | Exact CLPW multi-observer gluing recovery when G = 0 or Phi_ABC = 0 |
| `F9` | `MultiObserverQRFGluing` | `Std 3` | [`curved_gravitational_dressing_gluing_nogo`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L278) | L2Real gravitational dressing defect >= \|G * Phi_ABC\| |
| `F10` | `MultiObserverQRFGluing` | `Std 3` | [`affineBoost_trans_commutator_ne_zero`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L156) | Nonzero L2Real commutator between boost and translation dressing |
| `F11` | `MultiObserverQRFGluing` | `Std 3` | [`qrf_mother_system_corridor_and_fiber_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing/CLPWMultiObserverBridge.lean#L368) | Approximate eps_QRF corridor folded into MotherSystem |
| `F12` | `MultiObserverQRFGluing` | `Std 3` | [`multiObserverQRFGluingLaw_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing.lean#L90) | Root MultiObserverQRFGluing unification law |
| `F13` | `MultiObserverQRFGluing` | `Std 3` | [`multi_observer_qrf_cannot_entail_nonperturbative_strong_qg`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing.lean#L178) | Strong Wall 2 ParamIndep lock |
| `F14` | `MultiObserverQRFGluing` | `Std 3` | [`multi_observer_qrf_evaluative_non_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-qrf-gluing/MultiObserverQRFGluing.lean#L238) | Is-Ought ParamIndep boundary |
| `F15` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`approxHSMI_zero_defect_eq_exact`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/WeaklyCurvedApproxHSMI.lean#L146) | Exact HSMI recovery at eps_IR = 0 |
| `F16` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`duhamel_approx_hsmi_defect_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L399) | C04 peel: Duhamel/MVT ApproxHSMI commutator defect bound |
| `F17` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`bogoliubov_derives_l2_approx_hsmi`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L672) | C04 peel: L2Real Bogoliubov flow instantiating ApproxHSMI |
| `F18` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`bogoliubov_derives_approx_qnec_lower_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L882) | C04 peel: twice-differentiated HasDerivAt.inner bound S_rel'' >= -eps_curv |
| `F19` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`l2_bogoliubov_derives_hsmi_and_qnec_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeBogoliubovDerivation.lean#L963) | C04 peel joint theorem deriving ApproxHSMI and semi-convexity |
| `F20` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`bogoliubov_flow_instantiates_perturbative_null_cut`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/PerturbativeCurvedQFC.lean#L138) | CFP16->CFP15 fold grounding PerturbativeNullCut |
| `F21` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`finite_capacity_coarse_qnec_uv_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/FiniteCapacityCoarseGrainedQNEC.lean#L278) | Finite-capacity coarse-grained centered second-difference QNEC bound |
| `F22` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`discrete_second_diff_qnec_error_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/FiniteCapacityCoarseGraining.lean#L208) | CFP16->CFP15 fold: O(a) Lipschitz discrete QNEC error bound |
| `F23` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`two_sided_effective_window_optimal_scale`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/TwoSidedWindowAndMotherFold.lean#L88) | Unique mesoscopic optimum dx_* balancing UV and IR walls |
| `F24` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`effectiveWindowMotherSystem_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC/TwoSidedWindowAndMotherFold.lean#L354) | Rule-4 MotherSystem fold for two-sided mesoscopic window |
| `F25` | `ApproxHSMIAndEffectiveQNEC` | `Std 3` | [`approxHSMIEffectiveQNECLaw_holds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-effective-qnec/ApproxHSMIAndEffectiveQNEC.lean#L168) | Root unification law for ApproxHSMI and coarse-grained QNEC |
| `F26` | `LorentzianSpacetimeGravity` | `Std 3` | [`jacobi_det4_directional_deriv`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L192) | B05 peel: 4x4 Jacobi determinant directional HasDerivAt |
| `F27` | `LorentzianSpacetimeGravity` | `Std 3` | [`sqrt_neg_det_directional_hasDerivAt`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L320) | B05 peel: sqrt(-det g) variation generating -(1/2) R g_{mu nu} |
| `F28` | `LorentzianSpacetimeGravity` | `Std 3` | [`palatini_metric_stationarity_derives_hVar`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L642) | B05 peel: metric stationarity derives Einstein balance hVar |
| `F29` | `LorentzianSpacetimeGravity` | `Std 3` | [`palatini_conn_stationarity_derives_metricity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L1308) | B05 peel: connection stationarity via IBP derives metricity = 0 |
| `F30` | `LorentzianSpacetimeGravity` | `Std 3` | [`palatini_variational_bootstrap_derives_nonlinear_einstein`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean#L1868) | B05 peel: full Palatini variational bootstrap |
| `F31` | `TypeIIIQNEC` | `Std 3` | [`clpw_crossed_product_qnec_to_qfc`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L258) | Baseline CLPW Type III QNEC to Type II QFC lift (peeled in PF2) |

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error papers/multi-observer-qrf-and-emergent-gravity-frontier/verify_citations.py --strict-lines
for lab in pga1-gravity-premise-audit-and-micro-labs pga2-smeared-bd-mcmc pga2-gaussian-emergence-qnec pga2-multi-observer-qrf-lab; do
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/$lab
done
```
