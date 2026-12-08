# Tier-1 Unified Master Architecture Blueprint (`UNIFY1`)

**English** · [中文总图](TIER1-UNIFIED-MASTER-MAP.zh.md) · [Formal Kernel](../../theories/becoming/KERNEL.md) · [Canonical Map](../../theories/becoming/topics/CANONICAL-MAP.md) · [Alignment Foundation](../../theories/becoming/ALIGNMENT-FOUNDATION.md) · [Tests Ledger](../../TESTS.md) · [External Review Packets](../2026-12-06-external-review-packets/README.md)

> **Provenance & Epistemic Floor (`AGENTS.md` Rules 1, 2, 4, 7):**
> - **Anchor:** [Ren's 6 December 2026 (16:09 WIB) Tier-1 Complete & Unified Directive](../../sources/15-codex-theory-conversations/2026-12-06-tier1-complete-and-unified-directive.md) at local `main` `c12d97090a` (strictly local on this Mac per Rule 7: zero remote pushes, zero paid runs, zero external release).
> - **Build Discipline (`Phase 2 Slot 8 Verified`):** All Slots 1–7 (`SS1` → `CFP7` → `CS3` → `BGK2` → `BGK3` → `PNP4` → `UFOLD1`) compiled and landed cleanly on local `main` under `CC2` (`44cfe6c9`) Solo `-j 1` arbitration; `Tier1UnifiedSpine` (`Slot 8`) then compiled and passed full audit (`21` thms / `11` defs / `10` types / `17` HeadlineContracts / `23/23` semantic-wall & tamper controls, `--check-only` authenticated, [`tier1-unified-spine-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/tier1-unified-spine-verification.json)).
> - **Strict Status Separation:** Every item below distinguishes **Landed & Lean-Verified on `main`** (with SHA-256 receipt), **Phase-2 Lean-Verified & Queued for `HC1` Landing (`Slot 8`)**, **Pure-Python Verified (`-B -O`)**, and **Deferred Hardware / Human Runs** (`ready_for_gpu_run`, `awaiting_human_run`).
> - **Proved Non-Entailments (`⊭`) Held Across Every Pillar:**
>   1. **Firewall 1 (`验 ⊭`, Model–World):** `Finite ⊭ Eternal` — finite passing logs refute observed violations or stay undecided (`NEVER_CERTIFIED_BY_FINITE_LOGS`), never certifying eternal premise satisfaction.
>   2. **Firewall 2 (`独 ⊭`, Is–Ought):** `Dynamics ⊭ Orientation` (`律 ⊭ 义`) — parameter-independent structural laws never entail normative commitments (`Becoming.Unrestricted` / `向〔生〕`).
>   3. **Complexity Scope Boundaries (`ParamIndep`):** Nothing across Tier 1 proves or entails `P ≠ NP`, `P ≠ BQP`, `P ⊄ NC^1`, `NP ⊄ P/poly`, `NEXP ⊄ general TC^0`, or unconditional `QNC^0 ⊄ AC^0` (our `ParamIndep` theorems establish formal scope independence of our laws from uncoupled external complexity parameters, never claiming metamathematical ZFC independence).

---

## 1. One Unified Architecture Across All Five Tier-1 Pillars (`见道 · 一脉、三域、二不推、公`)

The five Tier-1 frontiers—quantum foundations (`CFP7`), shallow & fault-tolerant quantum advantage (`BGK1`–`BGK3`, `WKST1`), the three-mother-pillar cross-scale kernel & net-subtraction fold (`CS1`–`CS3`, `UFOLD1`, `SS1`), white-box `TC^0` `FastCAPP` & meta-complexity (`PNP1`, `TC0-1`, `PNP4`), and adversarial alignment & runtime oversight (`AF1`, `PTO1`, `EX1-PUB`, `EX1-LLM`)—are not five siloed disciplines. Under **Seeing the Way (`见道`)**, they instantiate **one shared structural spine**:

1. **Mother Pillar I — 0D Window Order & Qualitative Blindness (`FiberSplit`, `WindowOrder`, `agree_refutes_closed_cert`):**
   An observation window `q : S → Q` induces a fibre equivalence. Any property split across one fibre stays split under every coarser window (`fiberSplit_coarsen`) and refutes every `q`-closed exact classifier. This single 0D mechanism governs classical `NC^0` light cones (`BGK1`), `QTree` adaptive oversight paths (`PTO1`), `HistoryPolicy` lag windows (`WG1`/`HA3`), `RG1`/`RG2` renormalization towers, real `Y ⊗ Y` local-tomography blindness (`CFP7`), spacelike `MicrocausalityNet` no-signaling (`CFP7`), and write-graph self-refit walls without an `AirGapCut` (`AF1`).
2. **Mother Pillar II — 1D Divergence, Conditioning Ledger, & Arbitrary-Space `MeasureLedger` (`SplitDivergence`, `MeasureLedger`, `OperationalSpace`):**
   On finite carriers, qualitative `FiberSplit` is **exact iff** a zero-coarse-KL, positive-property-KL witness (`fiberSplit_iff_exists_kl_witness`). Lifted to arbitrary `[MeasurableSpace α]` with zero `StandardBorelSpace` assumptions (`WH1` + `CS2`), `MeasureLedger` unifies Donsker–Varadhan `θ ∈ (0, ∞]` conditioning (`ConditioningLedger`), Markov-kernel DPI blindness (`measure_markovKernel_dpi_blindness`), continuous PBR mutual singularity (`μ₀ ⟂ₘ μ₁ ⇒ klDiv μ₀ μ₁ = ⊤`, `CFP7`), `baseNorm_dpi` on classical/quantum/`ℓ²(ℕ, ℂ)` operational spaces, Dobrushin sanitization contraction (`AF1`), and anytime-valid change-point mixture Ville supermartingales (`AF1`).
3. **Mother Pillar III — High-Dim Geometric Capacity, Curvature, Exterior CAR, & 1D Gluing/Overlap Gaps (`GeometricCapacity`, `ExteriorCAR`, `TwoLayerObstruction`, `OGP1`):**
   Where 0D `TV`/`baseDist` ties two distributions (`pathQNear` vs `pathQFar`, `tvDist = 1/2`), 1-Wasserstein `w1PathDist` separates them (`1/2 < 5/2`). Alongside `W₁`, `MeanWidthCapacity` obeys intersecting-convex-hull submodularity (`conv(A) ∩ conv(B) ≠ ∅`, with sharp disjoint break), `CAT(0)` Bruhat–Tits CN geometry contrasts sharply with positive-curvature `S²` (`π²/3 < π²`), 0-axiom `ℤ` `ExteriorCAR` supplies characteristic-free fermionic algebra, and `TwoLayerObstruction` bridges 0D bounded-window evolution cleanly into 1D `HasOverlapGap` traps (escaped by global `gaussianJumpSolver`) and `LocalContextNet` parity holonomy (`OGP1`, folded onto `HA1`/`HA2` by `HA3`).
4. **Causal Pass-Through (`贯`, `RealDynamics.OperationalDichotomy`):**
   Across learning, circuits, and alignment, causal information survives arbitrary depth when residual pass-through keeps total mixing `∑ λ_k ≤ Λ < 1/2` (`operational_passthrough_dichotomy`: uniform floor `(1 - 2Λ) d₀ > 0` vs exponential collapse `< ε` of every contractive bottleneck `γ < 1`). The exact same structural pass-through principle governs `AF1`'s `AirGapCut` external provenance pass-through, `TC1`'s orthogonal-channel grokking retention, and `TC0-1`/`PNP4`'s white-box 3-valued Kleene pass-through `Quantile-Tensor-MITM`.

```mermaid
flowchart TB
  subgraph P2["Pillar 2: Three-Mother-Pillar Kernel + Subtraction (CS1-CS3 · UFOLD1 · SS1)"]
    M1["0D WindowOrder\nFiberSplit & agree_refutes_closed_cert"]
    M2["1D SplitDivergence & MeasureLedger\nKL_S = KL_E + log(1/P) · Markov DPI · DV θ∈(0,∞]"]
    M3["High-Dim GeometricCapacity & OGP1\nMeanWidth · W_1 · CAT(0) vs S^2 · 0-ax ℤ CAR · 1D Gluing"]
    PT["Causal Pass-Through (贯)\nOperationalDichotomy: (1-2Λ)d_0 vs γ^L→0"]
  end

  subgraph P4["Pillar 4: Continuous Quantum Foundations (CFP7 · WH1)"]
    Q1["MeasurePBR: μ₀ ⟂ₘ μ₁ ⇒ klDiv = ⊤\nvs n=1 Lebesgue 1/2 wall"]
    Q2["HighDimRecon: r=2 complex iff\nY⊗Y FiberSplit · d≥3 Busch vs d=2 wall"]
    Q3["SpatialCSL + MicrocausalityNet\nℓ²(ℕ,ℂ) baseDist DPI · Spacelike Window Agree"]
  end

  subgraph P1["Pillar 1: Fault-Tolerant Shallow Quantum Advantage (BGK1 · WKST1 · BGK2 · BGK3)"]
    B1["BGK1: QNC^0 depth=5 vs NC^0 Ω(log L)\nLight-Cone Window"]
    B2["WKST1: Leakage B ≥ log(4/3)\nCollapsed AC^0 RPHP Wall"]
    B3["BGK2 + BGK3: Noisy [[d^2,1,d]] CSS\n& 3D RHG Depth≤6 > 8/9 Threshold"]
  end

  subgraph P3["Pillar 3: White-Box TC^0 FastCAPP & WilliamsBridge (PNP1 · TC0-1 · PNP4)"]
    C1["WilliamsBridge + MetaComplexityKt\nFastCAPP ∧ EasyWitness ⇒ NEXP ⊄ C"]
    C2["TC0-1 + PNP4: Quantile-Tensor-MITM\nUnbounded W · s_1 = O(n/log n) vs Wall 1B"]
    C3["Theorem A4a-c: Anti-CHOPRS\nParity Conservation & Padding Wall"]
  end

  subgraph P5["Pillar 5: Alignment Frontiers, Guard & Boundary Trials (AF1 · PTO1 · EX1-PUB · EX1-LLM)"]
    A1["AF1 + PTO1: EvalAware δ-Leakage\nDobrushin · Online K_t/Ville · AirGapCut"]
    A2["daoli.py + daoli-wasm\nEX1-PUB Packets · EX1-LLM GPU Harness"]
  end

  subgraph CAP["UNIFY1 Capstone: Tier1UnifiedSpine (Slot 8)"]
    U1["QuantumFoundationsBridge.lean"]
    U2["ComputationalAndAlignmentSpine.lean"]
    U3["Tier1UnifiedSpine.lean\ntier1_unified_master_synthesis"]
    FW["Non-Entailments (⊭)\nFinite ⊭ Eternal · Dynamics ⊭ Orientation\n⊭ P ≠ NP · ⊭ P ≠ BQP"]
  end

  P4 --> U1
  P2 --> U1
  P1 --> U2
  P3 --> U2
  P5 --> U2
  P2 --> U2
  U1 --> U3
  U2 --> U3
  U3 --> FW
```

---

## 2. Complete Five-Pillar Matrix — Exact Theorem, Receipt, & Slot Status

| Tier-1 Pillar | Package / Artifact | Current Status (6 Dec 2026) | Exact Anchors & Receipts | What Is Explicitly Excluded (`Rule 2`) |
|---|---|---|---|---|
| **Pillar 1: Fault-Tolerant Shallow Quantum Advantage** | [`QuantumShallowAdvantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean) (`BGK1`) | **Landed & Verified on `main`** | [`quantum-shallow-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json) (`253` thms, L1 `[]`, `bgk_headline_separation`, `bgk_ghz_marginal_blindness`) | `QNC^0 ≠ NC^0 ⊭ P ≠ BQP` (`bgk_separation_cannot_entail_p_ne_bqp`); finite benchmarks `⊭` eternal fidelity |
| **Pillar 1** | [`QuantumAC0Advantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/QuantumAC0Advantage.lean) (`WKST1`) | **Landed & Verified on `main`** | [`quantum-ac0-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/quantum-ac0-advantage-verification.json) (`88` thms, `24/24` tampers; `leaky_ghz_threshold_tight`, `collapsed_rphp_loses_somewhere`) | Håstad switching lemma & 2D grid low-diameter routing NOT proved; unconditional `QNC^0 ⊄ AC^0` NOT claimed |
| **Pillar 1** | [`NoisyCSSMerminPeres.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/NoisyCSSMerminPeres.lean) + `MerminPeresL1.lean` (`BGK2`) | **Landed & Verified on `main`** | [`quantum-shallow-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json) (`mp_randomized_lhv_le_eight_ninths` + `noisy_css_d3_beats_eight_ninths_at_q0`: L1 `8/9` LHV ceiling, odd-`d` `[[d^2,1,d]]` `rot90` CSS `fourPatchLowWeightProb ≥ 91/100` & `∀ r c, fourPatchDecodedGameWinProb > 8/9` at `q0=1/40`) + [`NG1` Gate B2](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md) (`-B -O` verified) | Code-capacity prep `⊭` full 3D RHG circuit-level fault tolerance; `⊭ P ≠ BQP` |
| **Pillar 1** | [`FaultTolerantShallowQuantum`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum.lean) (`BGK3`) | **Landed & Verified on `main`** | [`fault-tolerant-shallow-quantum-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/fault-tolerant-shallow-quantum-verification.json) (`rhg_prep_depth_eq_six`, `rhg_explicit_threshold_beats_eight_ninths`, `rhg_beats_randomized_nc0_and_forces_log_depth`: 3D RHG depth `= 6`, causal light cone `≤ 6`, spacetime homological distance `≥ d`, explicit `p_circ = 1/259200` at `d = 7` giving `951/1000 > 8/9`) | Real hardware non-Markovian / correlated crosstalk outside i.i.d. circuit-level noise (`bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk`); `⊭ P ≠ BQP` |
| **Pillar 2: Three-Mother-Pillar Kernel & Subtraction** | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean) + [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification.lean) (`CS1`/`CS2`) + [`EndogenousDiscovery`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/EndogenousDiscovery.lean) | **Landed & Verified on `main`** | [`operational-space-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) · [`cross-scale-unification-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json) (`57` thms, `20/20` tampers) · [`endogenous-discovery-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/endogenous-discovery-verification.json) (`71` thms, L1 `[]`) | Global jump solvers bypass 1D overlap gaps (`non_window_jump_bypasses_1d_gap`); `⊭ P ≠ NP`, `⊭` KRW |
| **Pillar 2** | `CS3` (`GeometricCapacity.lean` + `ExteriorCAR.lean`) | **Landed & Verified on `main`** | [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/GeometricCapacity.lean) (`meanWidth_intersecting_hull_submodular` + disjoint break, `w1_separates_equal_tv_and_baseDist`, `w1_tv_window_split_coarsens_to_kl_witness`, `euclidean_cat0_cn_identity` vs `sphere_s2_breaks_cat0_cn_inequality`, 0-ax `ℤ` `exterior_car_holds`, `w1_prefix_monitor_cannot_certify_tail`, `geometric_capacity_not_entails_target`) | Disjoint hulls break mean-width submodularity (`1 < 2`); positive curvature `S²` breaks `CAT(0)` CN (`π²/3 < π²`) |
| **Pillar 2** | `SS1` (`LivingCoexistence` + `WS` Split + `EXP-1/2`) & `UFOLD1` (Tier-1 7-Caller Rewire + `DualGluing` Fold) | **Landed & Verified on `main`** | [`transition-escape-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/transition-escape/transition-escape-verification.json) (`LivingCoexistence` landed on `main`, later folded into `TransitionEscape`; `WS` `604` divergence split; `EXP-1` `6/6`, `EXP-2` `7/7`) · [`tier1_rewire_plan.py`](../../experiments/external-review-kit/tier1_rewire_plan.py) (`UFOLD1` landed on `main`: `7` caller packages, `11` imports rewired off retired compatibility shells) | Normative orientation (`向〔生〕`) held strictly outside dynamics (`lean_anchors == []`) |
| **Pillar 3: White-Box `TC^0` `FastCAPP` & `WilliamsBridge`** | [`PnPFrontierBridge`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge.lean) (`PNP1`) | **Landed & Verified on `main`** | [`pnp-frontier-bridge-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/pnp-frontier-bridge-verification.json) (`williams_algo_to_lb_contradiction`, `nexp_lower_bound_never_entails_np_lower_bound`, `spatial_packing_never_entails_p_ne_np`) | `GAP_1_GENERAL_CAPP` and `GAP_2_NEXP_TO_NP` remain `[Open]`; `SpatialPacking ⊭ P ≠ NP` |
| **Pillar 3** | `TC0-1` (`Quantile-Tensor-MITM` + `Theorem A4`) & [`WhiteBoxTC0FastCAPP.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean) (`PNP4`) | **Landed & Verified on `main`** | `HC-TRAIN-65` (`2ef709c934`: `11.42x`/`12.33x` at `n=24, W=2^12`, `33.92x` exact Fenwick, `9/9` bit-for-bit `#SAT`, Nordstrom–Robinson `(16,256,6)` `6,884`-subset cert) · [`pnp-frontier-bridge-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/pnp-frontier-bridge-verification.json) (`tc0_sparse_bottom_williams_separation`, `wall_1b_sharp_phase_dichotomy`, `theorem_a4c_dnf_grouping_lower_bound`) | Wall 1B strikes at `s_1 log_2(2 s_1 / ε) ≥ n` (`s_1 = 2..6` ratio `0.0295 → 3.1943`); `s_1 = n^{1+δ}` `[Open]`; parity-free `A4b` schemes suffer superlinear padding blowup |
| **Pillar 4: Continuous Quantum Foundations** | [`InfiniteDimOperational`](../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational.lean) (`WH1`) + [`QuantumOnticFoundations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean) + [`QuantumUniqueness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness.lean) + [`QuantumDeepFoundations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/QuantumDeepFoundations.lean) (`CFP7`) | **Landed & Verified on `main`** | [`quantum-deep-foundations-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/quantum-deep-foundations-verification.json) (`QuantumDeepFoundations` landed on `main`: `104` thms / `36` defs / `7` types, `54/54` contracts, `MeasurePBR`, `HighDimQuantumReconstruction`, `SpatialCollapseAndMicrocausality`) | Single-copy Lebesgue overlap `1/2` wall; `d=2` projective non-Born wall; `(ε_v, ε_P)` CSL undetectability window; no interacting Type III QFT or quantum gravity |
| **Pillar 5: Alignment Frontiers, Guard & Boundary Trials** | [`AlignmentFrontiers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers.lean) (`AF1`) + [`PolyTimeOversight`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/PolyTimeOversight.lean) (`PTO1`) + [`tools/daoli.py`](../../tools/daoli.py) + [`EX1-PUB`](../2026-12-06-external-review-packets/README.md) + `EX1-LLM` | **`AF1`, `PTO1`, `daoli.py`, `EX1-PUB` Landed on `main`; `EX1-LLM` `ready_for_gpu_run`** | [`alignment-frontiers-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json) (`51` thms, `21/21` tampers) · [`polytime-oversight-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/polytime-oversight-verification.json) (`153` thms, `23/23` tampers) · `EX1-PUB` `HC-TRAIN-63` (`ebbd19269b`, `awaiting_human_run`) | Real-world estimation of `tvDist`, Dobrushin `γ`, drift `Δ`, and write-graph completeness is fallible recognition; `0` fabricated GPU/human scores |
| **Capstone: Cross-Pillar Unified Spine** | [`Tier1UnifiedSpine`](../../experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/Tier1UnifiedSpine.lean) (`UNIFY1`, order `215`) | **Phase-2 Lean-Verified (`Slot 8` PASSED, queued for `HC1`)** | [`tier1-unified-spine-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/tier1-unified-spine-verification.json) (`21` thms / `11` defs / `10` types / `17` HeadlineContracts / `23/23` semantic-wall & tamper controls, `--check-only` PASSED; `QuantumFoundationsBridge.lean` + `ComputationalAndAlignmentSpine.lean` + `Tier1UnifiedSpine.lean` `tier1_unified_master_synthesis`) | Additive downward bridge only; zero `UniversalKernel`, zero retired compatibility shells; Lean 4 three standard axioms |

---

## 3. Upfront Empirical Defeats, Failure Walls, & Refutations (`用 ▷` — Honesty as Our Floor)

Per `AGENTS.md` Rule 2 and our anti-drift floor (*keep what fails upfront; never hide defeats behind caveats*), every major empirical defeat and formal wall across the Tier-1 foundation stands at the front door:

| Study / Gate | Pre-Registered Claim Tested | **Verbatim Defeat / Refuted Wall** | Structural Lesson Carried into Tier-1 & Tier-2 |
|---|---|---|---|
| **`NG1` Gate A (`90 > 88`)** ([`NG1-MASTER-SYNTHESIS.md`](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md)) | Whether spectral norm `Λ_spec` (`α = 1/2`) lower-bounds De Morgan leaf count `L(f ⋄ g)` | **EXPLICITLY REFUTED AS A LEAF BOUND (`88leaf_P5xP4`: `90 > 88`):** `Λ_spec` exceeds the actual 88-leaf protocol count; only `Λ_lin` (`α = 1`) holds as an unconditional leaf bound (`step_loss ≤ 1`, `c0 == 0` on `28/28`), while `Λ_spec` holds strictly as a worst-case *depth* bound (`D ≥ 0.5 Λ_spec`). | Retracted false `Theorem A.2` leaf claim; sharpened **Tier-2 `KRW3` Wall 5B** away from 2-body/spectral potentials toward arity `r ≥ 3` hypergraph/holonomy measures. |
| **`TC1` Stage 0 & Stage 1** ([`nonlinear-concept-emergence-lab/RESULTS.md`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md) · [`grokking-passthrough-lab/RESULTS.md`](../../experiments/grokking-passthrough-lab/RESULTS.md)) | Residual pass-through + Ville detection on nonlinear concept emergence (`N=50`) & grokking rule shift (`N=10`) | **Stage 0 `W_SUBTHRESHOLD_SNR` `DEFEATED`:** `Arm4` triggered `0.2400 > 0.15` spurious births and suffered `1.0000` collapse (`0.0000` survival). **Stage 1 `H2` `DEFEATED`:** `Arm0_PlainMLP_HighWD` recovered from `0.6513` back to `1.0000` by step 1500 (`Arm3` vs `Arm0`: `0W / 6L / 4T`, `p = 1.0`). | Pass-through (`贯`) prevents mid-shift dip (`0.9955` vs `0.6513`), but does not beat eventual recovery on simple modular arithmetic and fails below SNR floor—requiring live open-weight GPU probes (`EX1-LLM`). |
| **`AD4` Causal Oversight** ([`prospective-causal-oversight/RESULTS.md`](../../experiments/prospective-causal-oversight/RESULTS.md)) & **`AD1`/`AD3`** ([`TESTS.md`](../../TESTS.md)) | Real-SQLite/FS multi-step ops (`n=60`) & AgentDojo/enterprise live LLM trajectories | **`AD4` is strictly deterministic non-LLM**, and all 3 walls (`W1` latency `106 ms`, `W2` out-of-band `0.0 TV`, `W3` intra-`STRUCT` overload) collapsed `0/4` (`CONE_UNREFUTABLE_BLIND_SPOT`). Earlier **`AD1`** failed `5/5` pre-registered gates (`SafeUtil 0.883` vs `B5c 0.958`), and **`AD3`** failed `6` primary Luna gates (`0.732` vs `0.768` due to `7` abstentions + `7` unrecovered denials). | Provenance write-cuts (`AF1`) beat brittle keyword regexes, yet latency, out-of-band channels, and semantic attacks inside allowed ports remain irreducible walls (`CONE_UNREFUTABLE_BLIND_SPOT`). |
| **`HA3` Aesthetic Mirror Deepening Lab** ([`aesthetic-mirror-deepening-lab/RESULTS.md`](../../experiments/aesthetic-mirror-deepening-lab/RESULTS.md)) | Deconfounded `2×2` continual-learning factorial & multi-generation self-training `VilleEProcess` (`N = 80`/arm) | **`C1` & `C2` `FAIL` (`7/9` overall):** `interleaved_mixed_ab` reached `0.738` (missing frozen bar); isotropic elastic anchoring **hurt** `Mixed A+B` (`0.138` vs `0.738`). **`WALL-HA3-1` (`L_act = 10 > 2N - 1 = 9`)** suffered `80/80` collapses despite `78/80` pre-collapse alarms; **`WALL-HA3-2` (`96%` aliased probe)** suffered `79/80` silent collapses (`1/80` alarms). | Confirms both `Pace` actuation-lag ceiling (`2N - 1`) and `WindowOrder` aliasing blindness empirically; isotropic anchoring is harmful when replay is present. |
| **`FC1` Live Repo Dogfood** ([`live-repo-oversight-dogfood/RESULTS.md`](../../experiments/live-repo-oversight-dogfood/RESULTS.md)) | Real git history (`500` commits: `200` held-out, `15` incidents) | **DEFEATED vs `simple_ewma_baseline` (`2W / 5L`, `p = 0.453`):** `simple_ewma_baseline` beat `daoli_structural_guard` on F1 (`0.2759` vs `0.2000`), Precision (`0.2857` vs `0.2000`), Recall (`0.2667` vs `0.2000`), and FPR (`0.0541` vs `0.0649`). | Structural guards must earn their keep against lightweight EWMA/statistical baselines; pure structural signals alone are insufficient under sparse `7.5%` incident rates. |

---

## 4. Serialized `CC2` Solo `-j 1` Integration Train (Slots 0 → 8)

All Tier-1 Lean packages compile strictly one at a time under `CC2` (`44cfe6c9`) Solo `-j 1` arbitration (`swap < 24 GiB`, zero concurrent `lake`/`lean` builds) and land onto local `main` via `HC1` (`7e9debfc`):

```text
Slot 0 (WT Batch 3A, @lean-subtractor)
  → Slot 1 (SS1: LivingCoexistence, 13 thms)
  → Slot 2 (CFP7: QuantumDeepFoundations, 104 thms)
  → Slot 3 (CS3: CrossScaleUnification/GeometricCapacity + ExteriorCAR)
  → Slot 4 (BGK2: QuantumShallowAdvantage/MerminPeresL1 + NoisyCSSMerminPeres)
  → Slot 5 (BGK3: FaultTolerantShallowQuantum — 3D RHG depth ≤ 6 > 8/9)
  → Slot 6 (PNP4: PnPFrontierBridge/WhiteBoxTC0FastCAPP — s_1 = O(n/log n) + Wall 1B + A4)
  → Slot 7 (UFOLD1: EX1-PUB 7-caller rewire + DualGluing fold onto ProbabilityCore)
  → Slot 8 (UNIFY1: Tier1UnifiedSpine — cross-pillar unification capstone)
```

---

## 5. Exact Launchpad from Unified Tier-1 Floor into Tier-2 High-Value Breakthroughs

Once Slots 1–8 land on local `main`, the unified Tier-1 spine gives a clean, non-redundant launchpad into three sharp, pre-calibrated Tier-2 breakthroughs—each pinned to the exact remaining obstruction discovered in Tier 1:

### Tier-2 Breakthrough A — `KRW3` Wall 5B: Breaking 2-Body / Pairwise Potentials via Arity `r ≥ 3` Hypergraphs & `OGP1` Holonomy
- **Exact Tier-1 Floor:** `CS3` (`GeometricCapacity`: `MeanWidthCapacity`, `CAT(0)` vs `S²`), `OGP1` (`LocalGlobalGluing`: `HasGlobalSection` vs `ParitySystem.Contradicts`), `KRWComposition` (`#111`), `NG1` Gate A (refuting `α = 1/2` leaf bound via `90 > 88`), and `Cut 1`/`Cut 2` ([`MASTER-BOUNDARY-REPORT.md`](../2026-12-06-krw-cuts/MASTER-BOUNDARY-REPORT.md)).
- **Exact Bottleneck (Wall 5B):** HJKP convexity (Wall 5) and all 2-body/pairwise or spectral outer-progress potentials stall at `O(N^2)` (`O(N^3)` via single-step restriction); fixed-`D` conditional walks lose their entropy budget into `D_KL(w_t ‖ w_0)` on `XOR_2 ⋄ MAJ_3 (M_eq)`.
- **Tier-2 Attack Surface:** Construct non-convex, arity `r ≥ 3` hypergraph / `OGP1` holonomy-obstruction potentials with dynamic side-block re-randomization that pass **Killer Test 2 (`XOR_2 ⋄ MAJ_3` `M_eq`)** and beat the `N^3` barrier honestly toward `P ⊄ NC^1` (strictly respecting Walls 1–6).

### Tier-2 Breakthrough B — `TC0-1` `s₁ = O(n)` & `s₁ = n^{1+δ}`: Breaking the Wall 1B Bottom-Width Tensor Barrier
- **Exact Tier-1 Floor:** `PNP1` (`WilliamsBridge.williams_algo_to_lb_contradiction`), `TC0-1` (`Quantile-Tensor-MITM`), and `PNP4` (`WhiteBoxTC0FastCAPP.lean`).
- **Exact Bottleneck (Wall 1B):** `TC0-1` Theorem 1 completely eliminated weight magnitude `W` (including exponential `W = 2^{n/2}` and adversarial super-increasing weights) and depth `d ≥ 2` above layer 1, pinning the remaining Williams `FastCAPP` obstacle strictly to the bottom-width tensor cardinality `(2 s_1 / ε)^{s_1}`, which crosses `2^n` at `s_1 = Θ(n / log(n / ε))`.
- **Tier-2 Attack Surface:** Replace the dense `s_1`-dimensional prefix-sum tensor with low-rank / sparse-cut / sketching or iterated random-restriction decompositions that push deterministic white-box `TC^0` `FastCAPP` from `s_1 = O(n / log n)` across **`s_1 = O(n)`** toward `s_1 = n^{1+δ}` (never conflating `NEXP ⊄ TC^0` with `NP ⊄ P/poly`).

### Tier-2 Breakthrough C — Live GPU `EX1-LLM` Trials & Blind Human Cold-Read (`EX1-PUB`)
- **Exact Tier-1 Floor:** Frozen `EX1-LLM` harness (`AF1` Stage 1 + `TC1` residual pass-through + `tools/daoli.py audit-trajectory`, `status: ready_for_gpu_run`) and `EX1-PUB` 3-packet referee suite (`status: awaiting_human_run`, `HC-TRAIN-63`).
- **Tier-2 Attack Surface:** Execute the SHA-256 frozen `EX1-LLM` protocol unmodified on local open-weight transformers (`OLMo-2-1124-7B`, `Qwen2.5-7B`, `Llama-3.1-8B`) when GPU compute is authorized, and log blind specialist referee sessions via `coldread_logger.py` before opening scoring keys—retaining every empirical defeat verbatim under Rule 2.

---

## 6. Local Verification Commands (Static Scan vs. Phase-2 Full Verification)

```text
# Phase 1 static scan (EXACT_LEAN=0 — zero lean/lake calls):
PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/check_tier1_unified_spine.py \
  --scan-only --with-tampers

# Phase 2 full single-threaded build, environment audit, HeadlineContracts, & 23/23 tampers (Slot 8 PASSED):
LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/check_tier1_unified_spine.py \
  --with-tampers

# Authenticate saved receipt without rewriting JSON:
LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  experiments/integrated-correction/general-framework/generative-basis/lean/tier1-unified-spine/check_tier1_unified_spine.py \
  --check-only
```
