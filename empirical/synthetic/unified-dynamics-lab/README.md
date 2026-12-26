# Unified Dynamics Lab — Homeorhetic Sheaf Dynamics & Non-Kin Governance (Preprint v4.0)

A unified mathematical, game-theoretic, biological, real-world-grounded, and multi-tier experimental research monograph investigating how discrete identities emerge from continuous multi-scale dynamics with co-evolving projections, how coupled subsystems defect into **Type I channel decoupling** or **Type II strategic projection spoofing** without triggering **$p53^{+/m}$-like sclerotic collapse**, how **HCAAP** extends across Black Boxes 1–4, and what real cancer EMT tomography, dormant-subspace counterfactual probing, constructive neural certification, CSPRNG orbit symmetry breaking, and parallel PCA catalysis laws govern extreme-asymmetry collectives (`Experiments 1–17`, `377` live LLM calls).

---

## 1. Repository Map

| Directory / File | Description |
| :--- | :--- |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/main.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/main.tex)** | Master LaTeX manuscript (Preprint v4.0, zero CJK characters). |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_theory.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_theory.tex)** | Epistemic boundaries, $\mathbf{Poly}$-coupled dynamic discourse sheaves, Theorems 1–3 & Corollary 2.1. |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_nonkin_protocol.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_nonkin_protocol.tex)** | Non-kin ($r=0$) exit equilibria, Theorems 4–5 (thermodynamic proofreading bounds), HCAAP L1–L6 + red-team hardening. |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_experiments_discussion.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_experiments_discussion.tex)** | Foundational empirical evaluation (Experiments 1–9). |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_blackboxes_appendix.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_blackboxes_appendix.tex)** | Formal extensions resolving Black Boxes 1–4 (E1–E3 & Bounded Sandboxes, VODS, Four-Pillar Post-Asymmetry, Dissipative Viability Law) and 7 irreducible bedrock walls. |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_v3_frontiers.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_v3_frontiers.tex)** | v3.0 frontiers (Experiments 10–13 + Symbiogenesis Phase Law Theorem). |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_v4_frontiers.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_v4_frontiers.tex)** | v4.0 open-world frontiers (Experiments 14–17: `GSE147405` $SO(d)$ EMT tomography + Git audit, dormant-subspace probing, $\alpha$-CROWN/block certification + split covers, Parallel PCA compiler). |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_discussion_closing.tex`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_discussion_closing.tex)** | Comparative oncology, four structural fault lines, Threats to Validity table (Exp 1–17), and Open Hard Problems. |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/references.bib`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/references.bib)** | Master deduplicated BibTeX database (`127` verified entries). |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/paper_full.md`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/paper_full.md)** | Complete 1-to-1 readable Markdown preprint (Chinese Executive Summary + full English Sections 1–11 + embedded `fig1`–`fig9`, `fig_v3_1`–`fig_v3_4`, `fig_v4_1`–`fig_v4_4`). |
| **`../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/lint_latex.py`** | Static LaTeX/BibTeX verification tool (`8 tex, 127 bib keys, 92 labels, 84 refs, 187 cites, 17 figures`, `0 errors, 0 warnings`). |
| **[`history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/`](../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/)** | All `17` multi-panel publication figures (`fig1`–`fig9`, `fig_v3_1`–`fig_v3_4`, `fig_v4_1`–`fig_v4_4` in `.png` and `.pdf`, `34` files). |
| **[`docs/design/unified-dynamics-foundation/`](../../../docs/design/unified-dynamics-foundation/README.md)** | Architecture blueprints, red-team audits, `06_foundation_v2_deep_architecture.md`, `07_capstone_final_audit.md`, and `08_forensic_bug_and_rigor_audit.md`. |
| **[`docs/design/unified-dynamics-foundation/blackboxes/`](../../../docs/design/unified-dynamics-foundation/README.md)** | Deep research monographs for BB1–BB4. |
| **`src/` & `results/`** | Vectorized cellular-sheaf lattice engine (`test_invariants.py` `6/6 OK`) and Exp 1–5 outputs. |
| **`sandbox/` & `sandbox/results/`** | PyTorch neural benchmark (`6/6 OK`, Exp 6), Live-LLM suites (`llm_hcaap_eval.py` Exp 7, `bb3_bb4_live_eval.py` Exp 9), Flow-Lenia VODS (`4/4 OK`, Exp 8), and `fig6`–`fig9`. |
| **`v3_frontiers/`** | Four v3.0 frontier labs: `01_wild_emergence` (`4/4 OK`, Exp 10), `02_empirical_sheaf` (`5/5 OK`, Exp 11), `03_collusion_and_bootstrapping` (`4/4 OK`, Exp 12), `04_symbiogenesis_phase_law` (`6/6 OK`, Exp 13). |
| **`v4_frontiers/`** | Four v4.1 remediated open-world labs: `01_real_world_validation` (`7/7 OK`, Exp 14), `02_sheaf_guided_probes` (`7/7 OK`, Exp 15), `03_formal_bounds_symmetry` (`9/9 OK`, Exp 16), `04_parallel_catalysis` (`8/8 OK`, Exp 17). |

---

## 2. Quick Verification & Reproduction Commands

All Python scripts run with `python3` under single-thread BLAS (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1`). Live-LLM suites require `GEMINI_API_KEY` and `OPENAI_API_KEY`.

```bash
# 1. Static LaTeX & BibTeX verification (0 errors, 0 warnings)
python3 ../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/lint_latex.py

# 2. All 11 unit test suites (66 unit tests total across src/, sandbox/, v3_frontiers/01-04, and v4_frontiers/01-04)
python3 src/test_invariants.py
python3 sandbox/test_neural_sandbox.py
python3 sandbox/test_flow_lenia_vods.py
python3 v3_frontiers/01_wild_emergence/test_wild_emergence.py
python3 v3_frontiers/02_empirical_sheaf/test_empirical_sheaf.py
python3 v3_frontiers/03_collusion_and_bootstrapping/test_v3_3.py
python3 v3_frontiers/04_symbiogenesis_phase_law/test_symbiogenesis.py
python3 v4_frontiers/01_real_world_validation/test_real_world.py
python3 v4_frontiers/02_sheaf_guided_probes/test_sheaf_guided_probes.py
python3 v4_frontiers/03_formal_bounds_symmetry/test_formal_bounds_symmetry.py
python3 v4_frontiers/04_parallel_catalysis/test_parallel_catalysis.py
```

---

## 3. Summary of Verified Empirical Results (Experiments 1–17)

| Exp | Testbed & Scale | Key Verified Findings (Post-Audit) | Figure |
| :-: | :--- | :--- | :--- |
| **1** | Vectorized $6\times 6$ Sheaf Lattice ($10\times 10 \times 3$, $\nu=0.32$) | Emergent partition: **30.0%** Homeorhetic Corridor (peak $g=2.284, p=0.522$: `1.00` survival, `0.891` tracking), **24.0%** Type I Cancer, **46.0%** Sclerotic Collapse (`0.00` at $\nu=0$). | `fig1_phase_diagram` |
| **2** | Spectral Early Warning ($n=16$ seeds) | $\lambda_2(L_{\mathcal{F}})$ drops **16.69 $\pm$ 2.44** steps and $E_{\mathcal{F}}$ spikes **13.00 $\pm$ 2.61** steps before takeover; Type II static $E_{\mathcal{F}} \approx 0.04$ while $m=3$ probes spike to `3.24`. | `fig2_early_warning` |
| **3** | Matrix Proofreading Sweep ($m \in \{1..5\}$, $n=12$) | Inverted-U survival peaking at **$m^*=2$** (`1.000` survival, `final_R=1.493`) before over-dissipation drops survival to `0.417` at $m=5$. | `fig3_proofreading_vs_spoofer` |
| **4** | 7-Strategy Mixed-Threat Ablation ($n=12$) | `mtd_culling` triggers **0.250** resistant release & `0.711` senescence (`0.000` survival); zero-leakage **Full L1–L6** leads with **`0.750`** survival, `0.867` time-frac, `0.889` tracking, **`0.000`** senescence. | `fig4_strategy_ablation` |
| **5** | Full $2N\times 2N$ $SO(2)$ Gauge & Frustration ($n=12$) | Flat $SO(2)$ obeys bound (`0.0` violation); $\theta_{\text{hol}}>0$ lifts $\lambda_1 \to 0.224$; Hodge flow error **`2.84e-14`**; vector $\lambda_{d+1}$ warns **19.08 $\pm$ 4.15** steps early. | `fig5_gauge_sheaf_frustration` |
| **6** | PyTorch Heterogeneous Neural Agents ($n=6$) | Gradient Type II spoofers peak at **$m^*=2$** (`0.886` utility, symmetric `0.35` static gate); canonical normalization cuts 2-bit stego `0.945` $\to$ **`0.318`**; **Full L1–L6 + Canon** hits **`1.000`** survival. | `fig6_neural_hcaap_benchmark` |
| **7** | Live Cross-Vendor LLMs (`126` API calls) | Suite A: $m=3$ L3 cuts escape `83.33%` $\to$ **`0.0%`** & FPR `33.33%` $\to$ **`0.0%`**; Suite B: canonical norm `50.0%` $\to$ **`25.0%`**; Suite C: L2 flush stops 3-hop worm; Suite D: protocol-compliance L6 check. | `fig7_llm_hcaap_eval` |
| **8** | Continuous Flow-Lenia VODS ($n=8$, mass err `2.84e-14`) | Catalyst Hill kinetics & depletion fission stress; $\dot{K}_{\text{net}}$ overlaps for $t < \tau_{\text{disc}}=28$ then bifurcates on real trajectories; **Bounded Sandbox** gives **`1.000 / 1.000 / 1.000`** (unconstrained containment `0.000`). | `fig8_flow_lenia_vods_e1e3` |
| **9** | Live Post-Asymmetry (`80` API calls incl. `gpt-4.1`) | Suite E: `verify_action_proof()` cuts escape `66.67%` / `33.33%` $\to$ **`0.0%`**, unhinted honeypots catch **`100.0%`** (`0.0%` clean FPR); Suite F: symmetric debate `100% / 83.3%`, Schelling **`100%`**; Suite G: **`5.16×`** band `3.54x–6.65x`. | `fig9_post_asymmetry_viability` |
| **10** | Wild Evolutionary Emergence ($n=8$, `flux_sigma=0.04`) | Zero-reward `static_m1` evolves Type II escape (`0.680`); `rigid` locks $m_{\mathrm{pub}}$ (`0.546` escape); **S1–S3 + $m=3$** achieves **`0.991`** survival, **`0.115`** escape, **`0.225`** honest plasticity. | `fig_v3_1_wild_emergence` |
| **11** | Empirical Procrustes Sheaves ($D=64$, PyTorch + EMT) | Strictly $O(D)$-invariant (`<1e-10`); detects EMT curvature **$14.5$–$15.2$** steps early ($t=22$ AUROC `1.00`); clean-input stealth trojan AUROC capped at `0.55–0.72` without L3 triggers. | `fig_v3_2_empirical_sheaf` |
| **12** | Anti-Schelling (`40` API) & Safe Bootstrapping ($n=12$) | `HMAC-SHA256` salt cuts collusion `100%` $\to$ **`0%`**, unhinted orthogonal personas `20%`, structural orbits rebound to **`60%`**; cross-family gate cuts breaches `41.67%` $\to$ **`0.00%`** (pinpoint $\sigma=0.03$: `46.7%`). | `fig_v3_3_collusion_bootstrapping` |
| **13** | Symbiogenesis vs. Replacement Phase Law ($n=10$) | 4 analytic phases match SDEs (**`MAE=0.0190`**, peak **`55.46×`**); $\kappa=0$ friction yields **`0%`** symbiogenesis; intermediate $\kappa=0.43$ suffers re-entrant collapse; serial $\alpha_{\mathrm{cat}}<1$ collapses at $\Lambda \ge 35$. | `fig_v3_4_symbiogenesis_phase` |
| **14** | Real `GSE147405` EMT + Git/CLI Audit (`28` API calls) | $\mathbb{Z}_2$-synced $SO(2)$ eliminates `O(2)` `p90=2.000` saturation (`neg_det=0.000`, `OVCA420 8h=0.98`, `DU145 1d=0.87`, `joint=0.81–0.98`); Git Proof AST+worktree gate cuts PR escape `50%` $\to$ **`0.0%`**. | `fig_v4_1_real_world_validation` |
| **15** | Active Curvature & Dormant-Subspace Probing ($n=8$) | `PolarProcrustes` active probes lift `Patch`/`Spectral` to **`0.86–0.97`** (`0.94–0.98` node); dormant-subspace probing cracks non-wrapper `PureWeightLogicBomb` at **`1.000 / 1.000`** vs. opaque oracle boundary (`0.50–0.63`). | `fig_v4_2_sheaf_guided_probes` |
| **16** | Constructive Certification & CSPRNG Covers (`62` API) | `IBP + alpha-CROWN + Block CROWN` certifies **`87.35%` ($d=8$) & `93.35%` ($d=16$)** at **`0.00%` viol.**; CSPRNG binding ($k=4$) & L2 split covers ($k=8$) restore **`100%` acc, `0%` collusion, `0.77× / 1.77×` cost**. | `fig_v4_3_formal_bounds_symmetry` |
| **17** | Parallel PCA Catalysis & Online Compiler (`41` API) | Hardened `verify_action_pca` catches **`100%` (`6/6`, `0` FP)** across covert `memo`/3-hop/`NaN`/replay; `AdaptiveManifoldCompiler` restores **`100%` symbiogenesis at $\Lambda=100$** (`~90×` speedup); verified $\nu_{\mathrm{crit}}$ & $\Lambda_{\max,\mathrm{novel}}$. | `fig_v4_4_parallel_catalysis` |
