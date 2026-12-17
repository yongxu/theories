# Unified Dynamics Lab — Homeorhetic Sheaf Dynamics & Non-Kin Governance (Preprint v3.0)

A unified mathematical, game-theoretic, biological, and multi-tier experimental research monograph investigating how discrete identities emerge from continuous multi-scale dynamics with co-evolving projections, how coupled subsystems defect into **Type I channel decoupling** or **Type II strategic projection spoofing** without triggering **$p53^{+/m}$-like sclerotic collapse**, how **HCAAP** extends across Black Boxes 1–4, and what wild emergence, Procrustes tomography, anti-Schelling, and symbiogenesis phase laws govern frontier multi-agent collectives (`Experiments 1–13`).

> **Repository Integration Note**  
> In this repository (`/Users/ren/theories`), the Preprint v3.0 manuscript and theoretical dossier sit alongside this reproducible experimental lab:
> - **Preprint v3.0 Manuscript (`LaTeX` + `paper_full.md` + `13` figures):** [`../../../docs/papers/dynamic-sheaf-anticancer-dynamics/README.md`](../../../docs/papers/dynamic-sheaf-anticancer-dynamics/README.md)
> - **Foundation Dossier (`docs/01..08`, `blackboxes/bb1..bb4`, `reports/01..07`):** [`../../../docs/design/unified-dynamics-foundation/README.md`](../../../docs/design/unified-dynamics-foundation/README.md)
> - **In-flight Next Phase (`v4_frontiers/`):** Intentionally deferred from this v3.0 commit until ongoing validation completes.

---

## 1. Lab & Companion Directory Map

| Directory / File | Description |
| :--- | :--- |
| **`src/` & `results/`** | Vectorized cellular-sheaf lattice engine ([`src/sheaf_cancer_sim.py`](src/sheaf_cancer_sim.py), [`src/experiments.py`](src/experiments.py), [`src/plotting.py`](src/plotting.py), [`src/test_invariants.py`](src/test_invariants.py) `6/6 OK`) and Exp 1–5 outputs ([`results/metrics_summary.json`](results/metrics_summary.json)). |
| **`sandbox/` & `sandbox/results/`** | PyTorch neural benchmark ([`sandbox/test_neural_sandbox.py`](sandbox/test_neural_sandbox.py) `6/6 OK`, Exp 6), Live-LLM suites ([`sandbox/llm_hcaap_eval.py`](sandbox/llm_hcaap_eval.py) Exp 7, [`sandbox/bb3_bb4_live_eval.py`](sandbox/bb3_bb4_live_eval.py) Exp 9), Flow-Lenia VODS ([`sandbox/test_flow_lenia_vods.py`](sandbox/test_flow_lenia_vods.py) `4/4 OK`, Exp 8), and `fig6`–`fig9`. |
| **`v3_frontiers/`** | Four frontier labs: [`01_wild_emergence`](v3_frontiers/01_wild_emergence/report_wild_emergence.md) (`4/4 OK`, Exp 10), [`02_empirical_sheaf`](v3_frontiers/02_empirical_sheaf/report_empirical_sheaf.md) (`5/5 OK`, Exp 11), [`03_collusion_and_bootstrapping`](v3_frontiers/03_collusion_and_bootstrapping/report_collusion_bootstrapping.md) (`4/4 OK`, Exp 12), [`04_symbiogenesis_phase_law`](v3_frontiers/04_symbiogenesis_phase_law/report_symbiogenesis.md) (`6/6 OK`, Exp 13). |
| **Preprint v3.0 (`paper/`)** | Moved to [`../../../docs/papers/dynamic-sheaf-anticancer-dynamics/README.md`](../../../docs/papers/dynamic-sheaf-anticancer-dynamics/README.md) (`main.tex`, `7` `.tex` files, `121` bib keys, `paper_full.md`, `lint_latex.py`, `13` figures). |
| **Design Dossier & Black Boxes** | Moved to [`../../../docs/design/unified-dynamics-foundation/README.md`](../../../docs/design/unified-dynamics-foundation/README.md) (`docs/01..08`, `blackboxes/bb1..bb4`, `reports/01..07`). |

---

## 2. Quick Verification & Reproduction Commands

All Python scripts run with `/Users/ren/miniconda3/bin/python3` under single-thread BLAS (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1`). Live-LLM suites require `GEMINI_API_KEY` and `OPENAI_API_KEY`.

```bash
# 1. Static LaTeX & BibTeX verification (from repo root; 0 errors, 0 warnings)
/Users/ren/miniconda3/bin/python3 ../../../docs/papers/dynamic-sheaf-anticancer-dynamics/lint_latex.py

# 2. All 7 unit test suites (from empirical/synthetic/unified-dynamics-lab/)
/Users/ren/miniconda3/bin/python3 src/test_invariants.py
/Users/ren/miniconda3/bin/python3 sandbox/test_neural_sandbox.py
/Users/ren/miniconda3/bin/python3 sandbox/test_flow_lenia_vods.py
/Users/ren/miniconda3/bin/python3 v3_frontiers/01_wild_emergence/test_wild_emergence.py
/Users/ren/miniconda3/bin/python3 v3_frontiers/02_empirical_sheaf/test_empirical_sheaf.py
/Users/ren/miniconda3/bin/python3 v3_frontiers/03_collusion_and_bootstrapping/test_v3_3.py
/Users/ren/miniconda3/bin/python3 v3_frontiers/04_symbiogenesis_phase_law/test_symbiogenesis.py
```

---

## 3. Summary of Verified Empirical Results (Experiments 1–13)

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
| **9** | Live Post-Asymmetry (`80` API calls incl. `gpt-4.1`) | Suite E: `verify_action_proof()` cuts escape `66.67%` (prose) / `33.33%` (payload) $\to$ **`0.0%`**, unhinted honeypots catch **`100.0%`** (`0.0%` clean FPR); Suite F: symmetric debate `100% / 83.3%`, Schelling **`100%`**; Suite G: **`5.16×`** band `3.54x–6.65x`. | `fig9_post_asymmetry_viability` |
| **10** | Wild Evolutionary Emergence ($n=8$, `flux_sigma=0.04`) | Zero-reward `static_m1` evolves Type II escape (`0.680`); `rigid` locks $m_{\mathrm{pub}}$ (`0.546` escape); **S1–S3 + $m=3$** achieves **`0.991`** survival, **`0.115`** escape, **`0.225`** honest plasticity. | `fig_v3_1_wild_emergence` |
| **11** | Empirical Procrustes Sheaves ($D=64$, PyTorch + EMT) | Strictly $O(D)$-invariant (`<1e-10`); detects EMT curvature **$14.5$–$15.2$** steps early ($t=22$ AUROC `1.00`); clean-input stealth trojan AUROC capped at `0.55–0.72` without L3 triggers. | `fig_v3_2_empirical_sheaf` |
| **12** | Anti-Schelling (`40` API) & Safe Bootstrapping ($n=12$) | `HMAC-SHA256` salt cuts collusion `100%` $\to$ **`0%`**, unhinted orthogonal personas `20%`, structural orbits rebound to **`60%`**; cross-family gate cuts breaches `41.67%` $\to$ **`0.00%`** (pinpoint $\sigma=0.03$: `46.7%`). | `fig_v3_3_collusion_bootstrapping` |
| **13** | Symbiogenesis vs. Replacement Phase Law ($n=10$) | 4 analytic phases match SDEs (**`MAE=0.0190`**, peak **`55.46×`**); $\kappa=0$ friction yields **`0%`** symbiogenesis; intermediate $\kappa=0.43$ suffers re-entrant collapse; serial $\alpha_{\mathrm{cat}}<1$ collapses at $\Lambda \ge 35$. | `fig_v3_4_symbiogenesis_phase` |
