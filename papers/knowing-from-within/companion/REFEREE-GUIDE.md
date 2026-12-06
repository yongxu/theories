# Independent Referee Verification Guide (`PP1` / *Knowing From Within*)

This guide provides step-by-step commands for an independent referee to audit every formal proof, verification receipt, empirical exhibit, companion branch claim, and quarantined boundary across the three-paper `PP1` portfolio:

- [Paper 1 — *Knowing From Within: Coupling, Structural Blindness, and Non-Certifying Monitors in Embedded Modeling*](../paper1-immanent-modeling-and-monitors.md)
- [Paper 2 — *Immanent Evaluation Without Transcendent "Should": One-Way Externalities, Coexisting Equilibria, and Anti-Domination*](../paper2-immanent-evaluation-without-transcendent-should.md)
- [Paper 3 — *Knowing and Valuing From Within: A Machine-Checked Account of Embedded Modeling, Self-Reinforcing Capture, and Open Evaluation*](../paper3-knowing-and-valuing-from-within.md)

All formal and empirical claims are anchored in [CITATION-MANIFEST.json](CITATION-MANIFEST.json), audited programmatically by [verify_paper_claims.py](verify_paper_claims.py), and documented alongside Phase 3 referee resolutions in [REFEREE-AUDIT-LOG.md](REFEREE-AUDIT-LOG.md).

---

## 0. One-Command Automated Portfolio Audit

From the repository root (`/Users/ren/theories` or active worktree root):

```sh
python3 -B -O papers/knowing-from-within/companion/verify_paper_claims.py --require-papers
```

*(Backwards compatibility: `--ob1-root`, `--pt-root`, and `--fs-root` remain accepted as deprecated no-op flags; all `OB1`, `PT1`, `PT2`, and `FS1`–`FS4` citations are now landed and verified directly on `main` via `--root`, leaving zero unmerged `PP1`-cited companion Lean branches.)*

### Layer A vs. Layer B Automated Checks (`-O`-safe, zero bare `assert`s)

**Layer A — Hard Formal, Receipt, SHA-256 & Empirical Metric Checks:**
1. **Declaration, Kind, Axiom & Zero-`sorry` Scan (`main`):** Every `main` declaration (`861/861` entries across `128` cited `.lean` files, including `FS1` `ResourceSpectrum`, `FS2` `Becoming.Catalytic*`, `OB1` `OverlappingBoundaries.*`, `PT1` `PassThrough.*` + `Becoming.PassThroughDiscovery`, and `WS2` `03adabfe85`) is verified against BOTH its `.lean` source (`line` + exact `kind`) AND its `main` JSON receipt (exact qualified ID, exact `kind`, exact recorded transitive axiom profile). Every cited `.lean` file must contain `0` uncommented occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
2. **Strict Receipt & SHA-256 Integrity (`main`):** All `20` `main` JSON receipts (`15` Groups 1–7 core receipts with `Becoming` updated for `FS2` + `PT1` `PassThroughDiscovery`, `2` auxiliary `GenerativeViability` / `ObservationalFidelity` receipts, `FS1` `ResourceSpectrum`, `OB1+OB2` `OverlappingBoundaries`, and `PT1` `PassThrough`) must carry `status == "passed"`, matching `toolchain`, non-empty `utc`, non-empty `modules`/`declarations`/axiom records, `sorryAx == 0`, non-empty `source_paths`/`source_sha256`, and `100%` matching `source_sha256` digests (unless `--skip-sha` is passed, which prints a visible warning banner).
3. **`FS1`–`FS4`, `OB1`, `PT1`–`PT2` (All Landed on `main`):**
   - `FS1`–`FS4`, `OB1` (`OB-TRAIN @ 6f2db6b244`), `PT1` (`PassThrough.*` + `Becoming.PassThroughDiscovery`), and `PT2` are all verified directly on `--root` (`861/861` `main` decls, `20/20` `main` receipts, `FS3` & `PT2` `FREEZE-SPEC.json` `code_sha256` + `RESULTS.json` verdicts, and `FS4` `5/5` Figure 1 artifacts).
4. **Structured Empirical Metric Assertions (`main`, `19` exhibits):** Verifies file existence AND validates structured JSON/MD key metrics (`UE31`, `UE31b`, `MQ1`, `MQ2`, `MQ6`, `UE32`, `ECL-B1..B4`, `Phase 2 R3`, `CAHR`, `LSO-TCLAB-1/2`, `RAD-GZIP-1`, `RT Stage 2`, `NASL-B5`, `PL-P1`, `LLM-AUDIT-RESULTS`, `THEWAY 0/19`, `FS3`, `PT2`) against expected values in [CITATION-MANIFEST.json](CITATION-MANIFEST.json).

**Layer B — Manuscript & Companion Prose Lint, Token Coverage & Quarantine:**
5. Scans `paper1-*.md`–`paper3-*.md`, `README.md`, and `companion/REFEREE-GUIDE.md` for:
   - non-empty 4-column Premise-to-Claim Audit Tables (`>= 1` non-empty data row) on manuscripts;
   - zero unregistered backticked Lean-style tokens (expanding brace groups such as `OperationalSpace.Models.{ClassicalL2, QuantumL3}` while keeping `Small.{u}` universe annotations, verifying single-token PascalCase names, and disambiguating bare leaf names via local context);
   - strictly sentence/row-scoped checks prohibiting unnegated banned phrases (`"ghost outside a stone"`, `"machines within nature"`, `"wisdom writing about wisdom"`), unflagged `perturbation_absorbed` / `ReadsShare`, unquarantined `IN1` / `NASL-B4` / `B4` / synthetic lab citations, oversold L0 combinator claims across both groups, affirmative `x + f(x)` erasure-prevention / guarantee / theorem claims, and any unreceipted symbol citations if present.

> **Scope Boundary — Automated Checks vs. Human Interpretation Review:** `verify_paper_claims.py` Layer A verifies formal receipt integrity, source SHA-256s, declaration IDs/kinds/axioms, and structured empirical values; Layer B enforces syntactic lint and quarantine hygiene. Neither automated Lean checking nor `verify_paper_claims.py` verifies whether informal philosophical prose accurately characterizes mathematical hypotheses or empirical causality without human expert review (documented in [REFEREE-AUDIT-LOG.md](REFEREE-AUDIT-LOG.md)).

---

## 1. Part (a) — Verifying `main` Lean 4 Declarations, Axiom Profiles & Receipts

**Pinned Toolchain & Mathlib:**
- Lean toolchain (`experiments/integrated-correction/general-framework/generative-basis/lean/lean-toolchain`): `leanprover/lean4:v4.30.0-rc2`
- Mathlib commit (`experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml`): `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`

### 1.1 Direct `lake build` Verification

```sh
cd /Users/ren/theories/.claude/worktrees/pp1-three-papers/experiments/integrated-correction/general-framework/generative-basis/lean

lake +leanprover/lean4:v4.30.0-rc2 build \
  BecomingKernel Becoming \
  OperationalSpace ConstructiveSynthesis \
  ScaleIrreducibility InterfaceBits \
  OpenOntology OpenConcern \
  GenerativeViability ObservationalFidelity \
  FreeEnergy LinearInternalModel DualGluing LayerJoins \
  ResourceSpectrum OverlappingBoundaries PassThrough
```

### 1.2 Re-running Package Verification Checkers (`main`)

Each receipt in [DOSSIER-FORMAL.md §0](DOSSIER-FORMAL.md) was produced by an `-O`-safe Python checker that compiles the target import closure under `leanprover/lean4:v4.30.0-rc2`, runs `#print axioms`, `#check @`, environment constant reconciliation, and source scans, and emits a SHA-256-bound `.json` receipt.

From `experiments/integrated-correction/general-framework/generative-basis/lean/`:

| Group / Package | Exact Checker Command (`python3 -O`) | Receipt Path (under `lean/`) & UTC | Axiom Profile Summary |
|---|---|---|---|
| **Core `Becoming.*`** | `python3 -O becoming/check_becoming.py` | `becoming/becoming-verification.json` (`20261202T164633.825741Z`, `605/605` SHA OK) | `[]` (`0` axioms on all authored decls; `Init`-only; compiler `*.injEq` uses `propext`) |
| **Linear Blankets** | `python3 -O free-energy/check_linear_blankets.py` | `free-energy/linear-blankets-verification.json` (`20261202T172028.406341Z`, `60/60` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`62` thms) |
| **MP8/MP9 Linear Internal Model** | `python3 -O internal-model/check_linear_internal_model.py` | `internal-model/linear-internal-model-verification.json` (`20261130T204402.642100Z`, `1/1` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`64` thms) |
| **MP9 Robust Internal Model** | `python3 -O internal-model/check_robust_internal_model.py` | `internal-model/robust-internal-model-verification.json` (`20261130T205155.384316Z`, `2/2` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`48` thms) |
| **MP10 Learned Internal Model** | `python3 -O internal-model/check_learned_internal_model.py` | `internal-model/learned-internal-model-verification.json` (`20261130T215213.880401Z`, `3/3` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`20` thms) |
| **Dual Gluing** | `python3 -O consequence-duality/check_dual_gluing.py` | `consequence-duality/dual-gluing-verification.json` (`20261201T133009.886742Z`, `3/3` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`8` thms) |
| **Layer Joins: Pauli** | `python3 -O quantum-operator-layer/check_quantum_operator_layer.py` | `quantum-operator-layer/quantum-operator-layer-verification.json` (`20261202T175118.696533Z`, `193/193` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`7` thms) |
| **Layer Joins: Dephasing** | `python3 -O quantum-operator-layer/check_quantum_operator_layer.py` | `quantum-operator-layer/quantum-operator-layer-verification.json` (`20261202T175204.274749Z`, `197/197` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`11` thms) |
| **Layer Joins: Global Tables** | `python3 -O quantum-operator-layer/check_quantum_operator_layer.py` | `quantum-operator-layer/quantum-operator-layer-verification.json` (`20261202T175243.988079Z`, `195/195` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`18` thms) |
| **Core Kernel II (`OperationalSpace`)** | `python3 -O operational-space/check_operational_space.py` | `operational-space/operational-space-verification.json` (`20261202T172559.408501Z`, `220/220` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`12` modules) |
| **`ConstructiveSynthesis`** | `python3 -O constructive-synthesis/check_constructive_synthesis.py` | `constructive-synthesis/constructive-synthesis-verification.json` (`20261202T175315.375986Z`, `213/213` OK) | `ReflectiveCaptureAndOpenFuture`: `[]`; Mathlib modules: `['Classical.choice', 'Quot.sound', 'propext']` (`11` modules) |
| **`ScaleIrreducibility`** | `python3 -O scale-irreducibility/check_scale_irreducibility.py` | `scale-irreducibility/scale-irreducibility-verification.json` (`20261202T175309.629504Z`, `221/221` OK) | `Core`: `[]` (`79` thms); `ContinuousMargin` / `OperatorBoundary`: `Std 3` (`5` modules) |
| **`InterfaceBits`** | `python3 -O interface-bits/check_interface_bits.py` | `interface-bits/interface-bits-verification.json` (`20261201T133058.229900Z`, `4/4` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`55` thms) |
| **`OpenOntology`** | `python3 -O open-ontology/check_open_ontology.py` | `open-ontology/open-ontology-verification.json` (`20261202T175324.813468Z`, `235/235` OK) | `Core`: `authored_axioms = []` (`*.injEq` `propext`); `OperatorTower`: `Std 3` (`6` modules) |
| **`OpenConcern`** | `python3 -O concern-emergence/check_concern_emergence.py` | `concern-emergence/concern-emergence-verification.json` (`20261202T175710.716983Z`, `307/307` OK) | `Core`: `authored_axioms = []` (`*.injEq` `propext`); `OperatorConcern`: `Std 3` (`8` modules) |
| **Aux: `GenerativeViability`** | `python3 -O generative-viability/check_generative_viability.py` | `generative-viability/generative-viability-verification.json` (`20261202T180806.322757Z`, `235/235` OK) | `Core`..`NonPossessiveSupport`: `[]`; L2/L3 bridges: `Std 3` |
| **Aux: `ObservationalFidelity`** | `python3 -O observational-channels/check_observational_channels.py` | `observational-channels/observational-channels-verification.json` (`20261202T172519.939295Z`, `165/165` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`1` module) |

| **`FS1`: `ResourceSpectrum`** | `python3 -O resource-spectrum/check_resource_spectrum.py` | `resource-spectrum/resource-spectrum-verification.json` (`20261202T180027.804576Z`, `153/153` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`139` thms / `205` decls; landed `dc6c9921d7`) |
| **`OB1`+`OB2`: `OverlappingBoundaries`** | `python3 -O overlapping-boundaries/check_overlapping_boundaries.py` | `overlapping-boundaries/overlapping-boundaries-verification.json` (`20261202T180028.476529Z`, `229/229` OK) | `Core` + `StoppingConflictCore`: `[]` (`0` authored axioms, `*.injEq` `propext`); `DynamicsAndRegimes` + `StoppingConflictDynamics`: `Std 3` (`36` thms / `61` decls / `157` env constants; landed `OB-TRAIN` `6f2db6b244`) |
| **`PT1`: `PassThrough`** | `python3 -O real-dynamics/check_real_dynamics.py` | `real-dynamics/real-dynamics-verification.json` (`20261202T180027.946021Z`, `192/192` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`35` thms / `50` decls; `Becoming.PassThroughDiscovery` `17` thms / `40` decls `[]` in `Becoming` receipt) |

*(Note: to run any `check_*.py` script without mutating the repository working tree, set `BECOMING_OUT=/tmp/referee-out` before invoking `python3 -O`.)*

---

## 2. Part (b) — Landed `FS1`–`FS4`, `OB1`/`OB2`, `PT1`–`PT2` & `WS2` Details on `main`

`FS1`–`FS4` (`FS-TRAIN` @ `dc6c9921d7`), `OB1` + `OB2` (`OB-TRAIN` @ `6f2db6b244`), `PT1` (`PassThrough.*` + `Becoming.PassThroughDiscovery`), `PT2`, and `WS2` (`03adabfe85`) are all landed and verified directly on `main`, leaving **zero unmerged `PP1`-cited companion Lean branches**.

### 2.1 `OB1` + `OB2` (`OverlappingBoundaries`) — Landed on `main` (`OB-TRAIN @ 6f2db6b244`)

- **Landing Train:** `OB-TRAIN` @ `6f2db6b244` (incorporating prior `OB1` snapshot `e5f1ceb81f`).
- **Status:** **Landed and Verified on `main`**.
- **Receipt:** `experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/overlapping-boundaries-verification.json` (`"status": "passed"`, `"utc": "20261202T180028.476529Z"`, `229/229` SHA-256 OK, `"python_optimize": true`).
- **Full Package Counts (`36` theorems, `61` declarations, `157` environment constants across `5` modules):**
  - `OverlappingBoundaries.Core` (`L1`, `Core.lean`): `9` theorems, `18` declarations, `37` environment constants, strictly `[]` (`0` authored axioms; `BoundarySystem.mk.injEq` uses `propext` only).
  - `OverlappingBoundaries.DynamicsAndRegimes` (`L2`, `DynamicsAndRegimes.lean`): `10` theorems, `15` declarations, `67` environment constants, `['Classical.choice', 'Quot.sound', 'propext']`.
  - `OverlappingBoundaries.StoppingConflictCore` (`L1`, `OB2`, developed in companion **Paper 4** [../../stopping-conflict-zhige/paper4-stopping-conflict-from-within.md](../../stopping-conflict-zhige/paper4-stopping-conflict-from-within.md)): `9` theorems, `16` declarations, `37` environment constants, `[]` (`0` axioms).
  - `OverlappingBoundaries.StoppingConflictDynamics` (`L2`, `OB2`): `8` theorems, `12` declarations, `16` environment constants, `['Classical.choice', 'Quot.sound', 'propext']`.
  - `OverlappingBoundaries` (import-only root): `0` constants.
  ```sh
  cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
  lake +leanprover/lean4:v4.30.0-rc2 build OverlappingBoundaries
  BECOMING_OUT=/tmp/ob-out python3 -O overlapping-boundaries/check_overlapping_boundaries.py
  ```

### 2.2 `FS1`–`FS4` — Landed on `main` (`FS-TRAIN` `dc6c9921d7`)

- **Status:** **Landed on `main`** via `FS-TRAIN` (`dc6c9921d79ad960503b72b83f13c084e5262753`).
- **Distinct Component Commands (from `main`):**
  1. **`FS1` (`ResourceSpectrum`):** `ResourceSpectrum.AsymptoticSpectrum` (`95` theorems, `132` decls) + `ResourceSpectrum.SharedObservationGeometry` (`44` theorems, `73` decls) = `139` theorems (`205` decls), `['Classical.choice', 'Quot.sound', 'propext']`, `10/10` `-O` tamper tests (`test_resource_spectrum_tampers.py`), receipt `resource-spectrum/resource-spectrum-verification.json` (`"status": "passed"`, `"utc": "20261202T180027.804576Z"`, `153/153` SHA-256).
     ```sh
     cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
     lake +leanprover/lean4:v4.30.0-rc2 build ResourceSpectrum
     BECOMING_OUT=/tmp/fs1-out python3 -O resource-spectrum/check_resource_spectrum.py
     python3 -O resource-spectrum/test_resource_spectrum_tampers.py
     ```
  2. **`FS2` (`Becoming.CatalyticDiagonal` & `Becoming.CatalyticBlockViability`):** `29 + 40 = 69` theorems (`34 + 57 = 91` decls), strictly `[]` (`0` axioms, `Init`-only), receipt `becoming/becoming-verification.json` (`"status": "passed"`, `"utc": "20261202T164633.825741Z"`, `605/605` SHA-256).
     ```sh
     cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
     BECOMING_OUT=/tmp/fs2-out python3 -O becoming/check_becoming.py
     ```
  3. **`FS3` Result Check (`experiments/multiparty-geometric-oversight/`):** Pre-registered freeze `52f31cfd55` (`FREEZE-SPEC.json` SHA-256 `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`), results `18db2ce3b9`: `6/8 PASS` (`H1a`, `H2`, `H3` live SQLite WAL, `W1`–`W3`) and `2/8 FAIL` (`H0` `4/60 = 0.067` at `T=300` & `2/30 = 0.067` Track C; `H1b` McNemar `p = 0.0547`), `9/9` `-O` unit tests.
     ```sh
     cd /Users/ren/theories
     python3 -O experiments/multiparty-geometric-oversight/test_multiparty_oversight.py
     python3 -O tools/daoli.py audit-trajectory experiments/multiparty-geometric-oversight/track_a_ville_trace.json
     ```
  4. **`FS4` Figure Tests (`frontier-synthesis-20261202`):** Verifies SVG generation, layout bounds, and XML security checks (`6/6` tests).
     ```sh
     cd /Users/ren/theories
     python3 -O tools/research/frontier_figure1.py --check
     python3 -O tools/research/test_frontier_figure1.py
     ```

### 2.3 `PT1` & `PT2` — Landed on `main` (Companion Follow-On in Paper 5)

- **Status:** **Landed and Verified on `main`** (incorporating prior `PT1` commit `007ac7919e` and `PT2` freeze `9e3ade99c8` / execution `e5234f87b2`; extended in companion **Paper 5** [../../beyond-prestated-frames/paper5-beyond-prestated-frames.md](../../beyond-prestated-frames/paper5-beyond-prestated-frames.md)).
- **Component 1 — `PT1` Part A (`PassThrough.*`, `main`-verified):**
  - `PassThrough.OperationalDichotomy` (`28` decls / `18` thms) + `PassThrough.WaldChernoffBridge` (`22` decls / `17` thms) = **`50` declarations / `35` theorems**, `['Classical.choice', 'Quot.sound', 'propext']`.
  - Receipt `real-dynamics/real-dynamics-verification.json` (`"status": "passed"`, `"utc": "20261202T180027.946021Z"`, `192/192` SHA-256 matched, `3/3` tamper tests):
    ```sh
    cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
    lake +leanprover/lean4:v4.30.0-rc2 build PassThrough
    BECOMING_OUT=/tmp/pt1-out python3 -O real-dynamics/check_real_dynamics.py
    python3 -O real-dynamics/check_real_dynamics.py
    ```
- **Component 2 — `PT1` Part B (`Becoming.PassThroughDiscovery`, `main`-verified):**
  - `becoming/Becoming/PassThroughDiscovery.lean` (`483` lines, **`40` declarations / `17` theorems**, `0` axioms `[]` `Init`-only) is now wired into `Becoming.lean` and verified inside `becoming/becoming-verification.json` (`"status": "passed"`, `"utc": "20261202T164633.825741Z"`, `605/605` SHA-256):
    ```sh
    cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
    BECOMING_OUT=/tmp/becoming-out python3 -O becoming/check_becoming.py
    ```
- **Component 3 — `PT2` Lab Tests (`experiments/passthrough-cancellation-lab/`, `status = "main"`):**
  - Pre-registered freeze `9e3ade99c8` (`FREEZE-SPEC.json`), held-out results `e5234f87b2` (`960` trained nonlinear MLPs across `N = 60` seeds × `4` depths × `4` arms): `W1 SUPPORTED` (`60/0/0`, `p = 8.67e-19`), `W2 FALSIFIED` (`25/0/35` vs `bottleneck_mlp`, `0/0/60` tie vs Xavier `unconstrained_resnet`, `p = 1.0`), `W3 SUPPORTED` (`57/60` = `95.0%` collapse, `p = 6.94e-18`).
    ```sh
    cd /Users/ren/theories
    python3 -B -O -m unittest discover -s experiments/passthrough-cancellation-lab/tests
    ```

---

## 3. Part (c) — Cross-Index to `/Users/ren/theories-spike` (`v2` Clean-Core Companion)

For a rapid (~2-minute) structural audit of the distilled public architecture without navigating `v1`'s 662+ module Mathlib workspace, inspect the `v2` clean-core spike at `/Users/ren/theories-spike`:

- **Git State:** `HEAD` @ `b211389` (*"Sync reference/HORIZON-MAP (fix 7 broken links + Waves 6/CB-6/Pillar 5), book/05 hysteresis precision, and DIRECTION archive list"*), clean working tree, 1 commit past tag `book-and-core-v1-ready` (`8bb5eaf`, 2 Dec 2026) and 3 commits past `core-v2-complete` (`c80dcd7`).
- **Lean Spine (`lean/` + `manifest.jsonl`):** `38` modules (`19` `Core/*.lean` + `19` `Models/*.lean`), **`279` theorems**, **`745` declarations**:
  - `Core` (`Core/*.lean`): strictly `0` axioms (`[]`), `171` theorems, `513` declarations.
  - `Models` (`Models/*.lean`): standard `3` axioms (`['propext', 'Classical.choice', 'Quot.sound']`), `108` theorems, `232` declarations.
- **Public Companion Doors:** 6-chapter `book/01`–`06` (EN + 中文), `README.md` / `GUIDE.md`, `12` Situation Maps (`laws/*.md`), `AI-WISDOM-PROTOCOL.md` + `reference/ai_guard_kit.py`, `THEWAY.md`, `wisdom_links.jsonl`, and `tests.yaml` (`17` entries: `3` refuted, `9` baseline_tied including `TEST-A-BLIND-AUDIT` [`12/12` vs Google SRE] and `TEST-B-AI-PROTOCOL` [`15/15` vs Principal Engineer], `5` corroborated).

### 3.1 Exact 2-Minute Verification Commands (from `/Users/ren/theories-spike/README.md`)

```sh
cd /Users/ren/theories-spike/lean
lake +leanprover/lean4:v4.30.0-rc2 build Core Models
lake +leanprover/lean4:v4.30.0-rc2 env lean --run Export.lean
cd .. && python3 -B tools/check.py --check && python3 -B tools/views.py
python3 -B -O reference/test_ai_guard_kit.py
python3 -B tools/map_cli.py locate "blind monitor"
```

### 3.2 `v2` Clean-Core ↔ `v1` Mathlib-Grade Spine Crosswalk (Do NOT Conflate)

| Conceptual Pillar | `v2` Quick-Audit Module (`/Users/ren/theories-spike/lean/`) | `v1` Full Mathlib-Grade Spine (`PP1` Primary Proof Base) | Important Difference |
|---|---|---|---|
| **Fiber & Proxy Blindness** | `Core.FiberBlindness`, `Core.InteractiveCalibration` | `Becoming.{Selection, CausalAbstraction, PremiseRecognition}`, `ObservationalFidelity`, `LinearInternalModel` / `RobustInternalModel` | `v1` proves full polynomial divisibility (`MP8–MP10`) & constructive `WitnessPort` Class 3→2 promotion |
| **Finite Counting & Capacity** | `Core.FiniteCounting`, `Core.Irreducibility`, `Core.CatalyticClosure` | `Becoming.Context` (`Specker`/`Square`), `ScaleIrreducibility.*`, `InterfaceBits`, `OpenOntology.*` | `v1` adds `DualGluing` Fredholm duality, `OperatorTower` (`2^k` centers), and `FS1`/`FS2` companions |
| **Operational Contraction & Quantum Cut** | `Models.BaseNormDPI`, `Models.ConeDiversity`, `Models.HarmonicCoordination` | `OperationalSpace.{Base, Classicality, DonskerVaradhan, RelativeEntropyDPI, PureMarginalFactorization, Models.QuantumL3}`, `LayerJoins.*` | `v1` proves `2η² ≤ 1` (`unsharp_xz_joint_iff`), smooth `partialPinch`, Bell CHSH break, and rank-2 mixed pair no-broadcasting |
| **Ville E-Processes, Clocks & SGD** | `Models.VilleMartingale`, `Models.WaldChernoff`, `Models.LivingBand` | `ConstructiveSynthesis.{PartialObsSynthesis, VilleSupermartingale, ExponentialBarrierCrossing, WaldChernoffDetection, NonStationarySGDTracking, ReflectiveCaptureAndOpenFuture}`, `OperationalSpace.WillemsDissipative` | `v1` adds computable policy synthesis (`finite_exec_synthesis`), `0`-ax reflective self-blinding (`active_self_blinding_rewrite_witness`), & non-stationary SGD kernel |
| **Firewall 2 & Open Metaethics** | `Core.OneWayEscrow`, `Core.WayPartners`, `Models.CoBecomingTrustAndInner`, `THEWAY.md` | `Becoming.{Kernel.Modal, EvaluativeIndependence, Significance, Standpoints, Continuation, PersistingChoices, BeyondCoupling, Weightings}`, `ConstructiveSynthesis.APSSelfGeneration`, `GenerativeViability.NonPossessiveSupport`, `OpenConcern.*`, `OverlappingBoundaries` (`OB1`) | `v1` adds `APSSelfGeneration` PPE coexistence, Route (b) `Clearing`/`Drawing`/`de se` proofs, `OpenConcern` 3-layer condensation, and `OB1` 4-regime synthesis |
| **Empirical & Blind-Audit Ledger** | `tests.yaml` (`17` entries, including `TEST-A` / `TEST-B` `baseline_tied`) | `TESTS.md` + `DOSSIER-EMPIRICAL-AND-COMPANIONS.md` (`UE31/31b`, `MQ1/2/6`, `UE32`, `ECL-B1..B4`, `R3`, `CAHR`, `LSO-1/2`, `RAD-GZIP-1`, `RT Stage 2`, `NASL-B5`, `PL-P1`, `LLM-AUDIT-RESULTS`, `0/19` `r-way-theway/read.json`, `FS3`, `PT2`) | `v1` preserves raw pre-registered freeze manifests, biology/OS/ML defeats, and `0/19` wisdom audit |

---

## 4. Auditing Empirical Exhibits, `0/19` Disclosure & Quarantine Rules

1. **Pre-Registered Empirical Defeats & Ties:** Inspect [TESTS.md](../../../TESTS.md) and [DOSSIER-EMPIRICAL-AND-COMPANIONS.md](DOSSIER-EMPIRICAL-AND-COMPANIONS.md) directly against the underlying freeze specs and JSON verdicts (`UE31b`, `MQ1`/`MQ2`/`MQ6`, `UE32`, `ECL-B1..B4`, `R3_SUB_CADENCE_STEALTH_BURST`, `CAHR`, `LSO-TCLAB-1/2`, `RAD-GZIP-1`, `RT Stage 2`, `NASL-B5`, `PL-P1`, `LLM-AUDIT-RESULTS`).
2. **`THEWAY.md` `0/19` Blind Audit:** Verify in [`theories/becoming/results/wisdom/passes/r-way-theway/read.json`](../../../theories/becoming/results/wisdom/passes/r-way-theway/read.json) (`2026-11-30`: `19` sayings, `21` links: `14` `divergence`, `4` `scope`, `3` `no-counterpart`, `0` `agreement`, `0` `contrary-reading`) and [`theories/becoming/daoli/THE-MAP-OF-WISDOM.md`](../../../theories/becoming/daoli/THE-MAP-OF-WISDOM.md).
3. **Quarantined Items:** Inspect `quarantined_items` in [CITATION-MANIFEST.json](CITATION-MANIFEST.json) to confirm none of the banned items (`perturbation_absorbed` as a general stateful lock, `IN1` or `NASL-B4` or single-commit synthetic labs as empirical validation, `"ghost outside a stone"`, `"machines within nature"`, `"wisdom writing about wisdom"`, or `x + f(x)` as a Lean theorem or unconditional erasure prevention) enter unflagged in any manuscript.
