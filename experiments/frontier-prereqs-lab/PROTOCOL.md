# Frontier Prerequisites Boundary Lab (`FP1`): Pre-Registered Protocol

- **Study ID:** `frontier-prereqs-fp1-v1`
- **Row:** `FP1` (Frontier Prerequisites for `PF1`, `KRW5`, and `TC0-2` / `PNP2 × PNP3`)
- **Formal Anchors:** `InfiniteDimOperational` (`HighDimProbAndSmoothing`, `CompactGroupHaarAndPolar`), `OverlapGapGluing` (`ApproximateGluingOplaxRG`), `PnPFrontierBridge` (`WhiteBoxSeamAndDepth3TC0`)
- **Epistemic Boundary (`验 ⊭` / `独 ⊭`):** Every script exports `NEVER_CERTIFIED_BY_FINITE_LOGS`; finite CPU numerical checks can falsify false universality claims or verify concrete finite-scale witnesses, but **never** prove `P ≠ NP`, `NEXP ⊄ TC^0`, 4D continuum Yang–Mills existence, general Tomita–Takesaki outside AF/UHF limits, or any normative choice (`独 ⊭`).

---

## 1. Pre-Registration & Freeze Discipline

1. **Zero-shortcut Python hygiene (`python3 -B -O -W error`):**
   - Pure Python 3 standard library only (`math`, `cmath`, `random`, `json`, `hashlib`, `fractions`, `pathlib`, `sys`, `unittest`).
   - `sys.dont_write_bytecode = True` in every module.
   - Zero bare `assert` statements (use explicit `require(...)` raising `ValueError`/`RuntimeError`).
   - Zero local home-path string literals.
2. **Calibration vs. Held-Out Split:**
   - Calibration runs use seeds `101..105` prior to locking `FREEZE-SPEC.json`.
   - `python3 -B -O -W error experiments/frontier-prereqs-lab/run_lab.py freeze` locks SHA-256 digests of `PROTOCOL.md`, `pnp_seam_and_wall1b2_lab.py`, `haar_polar_rg_holonomy_lab.py`, and `run_lab.py` into `FREEZE-SPEC.json`.
   - `python3 -B -O -W error experiments/frontier-prereqs-lab/run_lab.py run` verifies all frozen SHA-256 digests first, then executes deterministic structural checks and held-out seeds `5001..5005` once, writing `RESULTS.json`.
   - Any post-freeze failure is preserved verbatim; zero silent edits or threshold relaxation after freezing.

---

## 2. Pre-Registered Hypotheses (`H1–H6`)

### Part A: Complexity Seam & `Wall 1B-2` (`pnp_seam_and_wall1b2_lab.py`)

- **H1 (`FourierCFCAPP_Gain_vs_Wall1B2`):**
  - *Gain regimes:* On low-rank regular `THR ∘ THR` ($n=18, r=2, s_1=6$) and mutually orthogonal Sylvester–Hadamard `THR ∘ THR` ($n=16, s_1 \in \{4, 8\}$), deterministic characteristic-function CAPP (`fourier_cf_capp_depth2` / `orthogonal_cf_dp_capp`) achieves speedup `> 2.0x` (and `> 5.0x` for orthogonal CF-DP) over $2^n$ with absolute error `<= 0.05` against independent Gray-code ground truth.
  - *Failure / `Wall 1B-2` regimes (honestly recorded):*
    1. On non-regular superincreasing weights ($n=16, s_1=4, W=128$), Gaussian/CF smoothing suffers error `> 0.05` (regularity $\eta$ violates Berry–Esseen assumption).
    2. On dense full-rank perturbed Sylvester–Hadamard expanders (`AdvDenseExpander`, $n=16, s_1 \in \{8, 12\}$), full-rank multivariate Fourier quadrature exceeds $2^n$ (`WALL_1B2_FOURIER_GRID_EXCEEDS_2N`), while independent-marginal CF-DP suffers elevated error due to cross-gate correlations (`WALL_1B2_CORRELATED_ERROR`).
- **H2 (`Depth3_ISCollapse_s2_ge_3`):**
  - On superlinear-width sparse-wire depth-3 `THR ∘ THR ∘ THR` circuits ($n = 18$, $s_1 = 19 > n$, $s_2 \in \{3, 4, 5\}$), `depth3_is_collapse_exact` matches independent Gray-code ground truth with `0.0` error (`sat_count` bit-exact) while using strictly `< 2^n` ops (`speedup_vs_2n > 1.25`), and `depth3_is_collapse_quantile_hoeffding` obeys its certified additive error bound `<= s_2 / (2 * B)` at `> 1.25x` speedup.
  - On dense full-rank `Wall 1B-2` depth-3 ($d_1 = n$), `|K| <= 1` and `IS-Collapse` reports `WALL_1B2_EXCEEDS_2N`.
- **H3 (`Joint_PNP2_x_PNP3_Wall1C_vs_pKt`):**
  - Across Cook–Levin tableau circuits $D_{x,E}(j)$ ($m \in \{8, 10, 12\}$):
    1. `A_structured_tc0` and `B_sparse_local` have split-half rank `<= 4` and admit fast bilinear `Targeted-CAPP` (`>= 10x` op speedup vs black-box at $m=12$, `0` missed faults).
    2. `C_spn_incompressible_wall1c` exhibits near-full split-half rank `>= 60 / 64` AND resists bounded `pK^t` witness compression (`Wall 1C` holds).
    3. `D_spn_low_pkt_witness` exhibits near-full split-half rank `>= 60 / 64` (defeating naive bilinear `Targeted-CAPP`), yet white-box `pK^t` witness de-obfuscation recovers the short generating seed (`K_PF^t <= 16` bits, `>= 5x` op speedup over black-box at $m=12$, `0` missed faults).
    4. Exact `PrefixFreeLevinMachine` obeys Kraft inequality (`Z_marg <= 1.0`), `pK^t` restores SoI defect (`delta_SoI` drops sharply), and `GAP_2` Murray–Williams `NQP` crossovers track `delta < 1` vs `delta = 1` stall.

### Part B: Infinite-Dim Prob/Haar/Polar, Oplax RG, & `KRW5` Holonomy (`haar_polar_rg_holonomy_lab.py`)

- **H4 (`Haar_Orthogonality_and_BlockSpin_RG`):**
  - Exact $U(1)$ quadrature and $SU(2)$ radial Haar quadrature achieve Peter–Weyl orthogonality error `< 1e-11` across $m,n \in \{-3..3\}$ and $j,k \in \{0, 1/2, 1, 3/2, 2\}$, while Haar MC converges at $O(1/\sqrt{M})$ and a biased non-Haar $S^3$ measure violates orthogonality (`> 0.05`).
  - Across $T=6$ block-spin coarse-graining steps, when cumulative Oplax RG truncation defect stays below the bare spectral gap $\Delta_0$, the renormalized mass gap $\Delta_t$ remains strictly positive (`> 0.1`), whereas in the excessive-defect / near-critical countermodel the gap closes (`<= 0.0` or envelope violated).
- **H5 (`AF_UHF_ModularFlow_and_Polar_Decomposition`):**
  - On the UHF chain $\mathbb{M}_2 \hookrightarrow \mathbb{M}_4 \hookrightarrow \mathbb{M}_8$ with faithful Powers product state $\omega_\lambda$ ($\lambda = 0.35$), Tomita's $S_0(X) = \rho^{-1/2} X^\dagger \rho^{1/2}$, $\Delta(X) = \rho X \rho^{-1}$, and $J(X) = X^\dagger$ satisfy `||S_0 - J \Delta^{1/2}|| < 1e-12`, `||S_0^2 - I|| < 1e-12`, `||J^2 - I|| < 1e-12`, $\lambda_{\min}(\Delta) > 0$, inductive-limit compatibility `||\sigma_t^{(k+1)}(A \otimes I) - \sigma_t^{(k)}(A) \otimes I|| < 1e-12`, KMS identity error `< 1e-12`, and Connes cocycle identity `||u_{s+t} - u_s \sigma_s^\rho(u_t)|| < 1e-12`.
  - A rank-deficient non-faithful control ($\lambda = 0$) fails separatingness (`min_eig == 0.0`).
- **H6 (`Dynamic_Plaquette_Holonomy_KRW5_Door1`):**
  - On `Parity_3` (`6` 4-cycle plaquettes on $E_1$) and `XOR_2` (`1` plaquette):
    1. `zero_holonomy_coherent` walk maintains `max_log_hol == 0.0` (`< 1e-12`) and `broken_twist == 0` across all `8` steps.
    2. `bounded_oplax_rg_walk` satisfies `max_log_hol <= cumulative_oplax_bound` with `broken_twist == 0` across all `8` steps.
    3. `krw5_door1_adversarial_twist` triggers nonzero holonomy spike (`max_log_hol > 0.5`) and/or `broken_twist >= 1`, breaking global coboundary gluing.
