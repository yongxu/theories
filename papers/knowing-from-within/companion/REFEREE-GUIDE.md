# Independent Referee Verification Guide (`PP1` / *Knowing From Within*)

This guide provides step-by-step commands for an independent referee to audit every formal proof, verification receipt, empirical exhibit, companion branch claim, and quarantined boundary across the three-paper `PP1` portfolio:

- [Paper 1 — *Knowing From Within: Coupling, Structural Blindness, and Non-Certifying Monitors in Embedded Modeling*](../paper1-immanent-modeling-and-monitors.md)
- [Paper 2 — *Immanent Evaluation Without Transcendent "Should": One-Way Externalities, Coexisting Equilibria, and Anti-Domination*](../paper2-immanent-evaluation-without-transcendent-should.md)
- [Paper 3 — *Knowing and Valuing From Within: A Machine-Checked Account of Embedded Modeling, Self-Reinforcing Capture, and Open Evaluation*](../paper3-knowing-and-valuing-from-within.md)

All formal and empirical claims are anchored in [CITATION-MANIFEST.json](CITATION-MANIFEST.json), audited programmatically by [verify_paper_claims.py](verify_paper_claims.py), and documented alongside Phase 3 referee resolutions in [REFEREE-AUDIT-LOG.md](REFEREE-AUDIT-LOG.md).

---

## 0. One-Command Automated Portfolio Audit

From the `PP1` portfolio worktree root (`/Users/ren/theories/.claude/worktrees/pp1-three-papers`):

```sh
python3 -O papers/knowing-from-within/companion/verify_paper_claims.py --require-papers
```

To cross-verify all sibling companion worktrees explicitly (`OB1 @ e5f1ceb81f`, `FS1`–`FS4 @ dc6c9921d7`, `PT1 @ 007ac7919e`, `PT2 @ e5234f87b2`):

```sh
python3 -O papers/knowing-from-within/companion/verify_paper_claims.py \
  --require-papers \
  --ob1-root /Users/ren/theories/.claude/worktrees/ob1-overlapping-boundaries \
  --fs-root /Users/ren/theories/.claude/worktrees/train-fs-20261202 \
  --pt-root /Users/ren/theories/.claude/worktrees/passthrough-discovery
```

### Layer A vs. Layer B Automated Checks (`-O`-safe, zero bare `assert`s)

**Layer A — Hard Formal, Receipt, SHA-256 & Empirical Metric Checks:**
1. **Declaration, Kind, Axiom & Zero-`sorry` Scan (`main`):** Every `main` declaration (`493` entries across `119` cited `.lean` files, expanding the Phase-2 `113`-file / `453`-entry baseline and reconciled with the Phase-1 `15`-receipt / `61`-file formal dossier) is verified against BOTH its `.lean` source (`line` + exact `kind`) AND its JSON receipt (exact qualified ID, exact `kind`, exact recorded transitive axiom profile). Every cited `.lean` file must contain `0` uncommented occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
2. **Strict Receipt & SHA-256 Integrity (`main`):** All `17` `main` JSON receipts (`15` Groups 1–7 core receipts + `2` auxiliary `GenerativeViability` / `ObservationalFidelity` receipts) must carry `status == "passed"`, matching `toolchain`, non-empty `utc`, non-empty `modules`/`declarations`/axiom records, `sorryAx == 0`, non-empty `source_paths`/`source_sha256`, and `100%` matching `source_sha256` digests (unless `--skip-sha` is passed, which prints a visible warning banner).
3. **Companion Workstreams (`OB1`, `FS1`–`FS4`, `PT1`–`PT2`):**
   - `OB1` is checked cleanly at pinned commit `e5f1ceb81f` via `git show` / `git cat-file --batch` (ignoring stacked `OB2` commits on worktree `HEAD`).
   - `FS1`–`FS4` are verified on `train-fs-20261202` (`FS1` + `FS2` receipts/decls, `FS3` freeze SHA-256 + `RESULTS.json` verdicts, `FS4` Figure 1 artifacts).
   - `PT1` is verified in split state (`PassThrough.*` `50` decls against `pass-through-verification.json` `20261202T134922.890374Z`, plus `Becoming.PassThroughDiscovery` `40` decls / `17` thms checked on source and confirmed unimported/unreceipted in `Becoming.lean`).
   - `PT2` is verified against `FREEZE-SPEC.json` `code_sha256` and `RESULTS.json` wall verdicts (`W1 SUPPORTED`, `W2 FALSIFIED`, `W3 SUPPORTED`).
   - Any absent companion root is flagged visibly in the top `Notices / Skips` banner.
4. **Structured Empirical Metric Assertions (`main`, `FS3`, `PT2`):** Verifies file existence AND validates structured JSON/MD key metrics (`UE31`, `UE31b`, `MQ1`, `MQ2`, `MQ6`, `UE32`, `ECL-B1..B4`, `Phase 2 R3`, `CAHR`, `LSO-TCLAB-1/2`, `RAD-GZIP-1`, `RT Stage 2`, `NASL-B5`, `PL-P1`, `LLM-AUDIT-RESULTS`, `THEWAY 0/19`, `FS3`, `PT2`) against expected values in [CITATION-MANIFEST.json](CITATION-MANIFEST.json).

**Layer B — Manuscript & Companion Prose Lint, Token Coverage & Quarantine:**
5. Scans `paper1-*.md`–`paper3-*.md`, `README.md`, and `companion/REFEREE-GUIDE.md` for:
   - non-empty 4-column Premise-to-Claim Audit Tables (`>= 1` non-empty data row) on manuscripts;
   - zero unregistered backticked Lean-style tokens (expanding brace groups such as `OperationalSpace.Models.{ClassicalL2, QuantumL3}` while keeping `Small.{u}` universe annotations, verifying single-token PascalCase names, and disambiguating bare leaf names via local context);
   - strictly sentence/row-scoped checks prohibiting unnegated banned phrases (`"ghost outside a stone"`, `"machines within nature"`, `"wisdom writing about wisdom"`), unflagged `perturbation_absorbed` / `ReadsShare`, unquarantined `IN1` / `NASL-B4` / `B4` / synthetic lab citations, oversold L0 combinator claims across both groups, affirmative `x + f(x)` erasure-prevention / guarantee / theorem claims, and unflagged `Becoming.PassThroughDiscovery` citations without an unreceipted/in-flight disclaimer.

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
  FreeEnergy LinearInternalModel DualGluing LayerJoins
```

### 1.2 Re-running Package Verification Checkers (`main`)

Each receipt in [DOSSIER-FORMAL.md §0](DOSSIER-FORMAL.md) was produced by an `-O`-safe Python checker that compiles the target import closure under `leanprover/lean4:v4.30.0-rc2`, runs `#print axioms`, `#check @`, environment constant reconciliation, and source scans, and emits a SHA-256-bound `.json` receipt.

From `experiments/integrated-correction/general-framework/generative-basis/lean/`:

| Group / Package | Exact Checker Command (`python3 -O`) | Receipt Path (under `lean/`) & UTC | Axiom Profile Summary |
|---|---|---|---|
| **Core `Becoming.*`** | `python3 -O becoming/check_becoming.py` | `becoming/becoming-verification.json` (`20261201T132058.226185Z`, `599/599` SHA OK) | `[]` (`0` axioms on all authored decls; `Init`-only; compiler `*.injEq` uses `propext`) |
| **Linear Blankets** | `python3 -O free-energy/check_linear_blankets.py` | `free-energy/linear-blankets-verification.json` (`20261201T132822.395916Z`, `58/58` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`62` thms) |
| **MP8/MP9 Linear Internal Model** | `python3 -O internal-model/check_linear_internal_model.py` | `internal-model/linear-internal-model-verification.json` (`20261130T204402.642100Z`, `1/1` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`64` thms) |
| **MP9 Robust Internal Model** | `python3 -O internal-model/check_robust_internal_model.py` | `internal-model/robust-internal-model-verification.json` (`20261130T205155.384316Z`, `2/2` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`48` thms) |
| **MP10 Learned Internal Model** | `python3 -O internal-model/check_learned_internal_model.py` | `internal-model/learned-internal-model-verification.json` (`20261130T215213.880401Z`, `3/3` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`20` thms) |
| **Dual Gluing** | `python3 -O consequence-duality/check_dual_gluing.py` | `consequence-duality/dual-gluing-verification.json` (`20261201T133009.886742Z`, `3/3` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`8` thms) |
| **Layer Joins: Pauli** | `python3 -O layer-joins/check_pauli_compatibility.py` | `layer-joins/pauli-compatibility-verification.json` (`20261201T133824.433487Z`, `192/192` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`7` thms) |
| **Layer Joins: Dephasing** | `python3 -O layer-joins/check_dephasing.py` | `layer-joins/dephasing-verification.json` (`20261201T133842.717264Z`, `196/196` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`11` thms) |
| **Layer Joins: Global Tables** | `python3 -O layer-joins/check_global_tables.py` | `layer-joins/global-tables-verification.json` (`20261201T133848.135625Z`, `194/194` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`18` thms) |
| **Core Kernel II (`OperationalSpace`)** | `python3 -O operational-space/check_operational_space.py` | `operational-space/operational-space-verification.json` (`20261201T133122.415588Z`, `219/219` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`12` modules) |
| **`ConstructiveSynthesis`** | `python3 -O constructive-synthesis/check_constructive_synthesis.py` | `constructive-synthesis/constructive-synthesis-verification.json` (`20261201T134318.506387Z`, `212/212` OK) | `ReflectiveCaptureAndOpenFuture`: `[]`; Mathlib modules: `['Classical.choice', 'Quot.sound', 'propext']` (`11` modules) |
| **`ScaleIrreducibility`** | `python3 -O scale-irreducibility/check_scale_irreducibility.py` | `scale-irreducibility/scale-irreducibility-verification.json` (`20261201T133906.319055Z`, `220/220` OK) | `Core`: `[]` (`79` thms); `ContinuousMargin` / `OperatorBoundary`: `Std 3` (`5` modules) |
| **`InterfaceBits`** | `python3 -O interface-bits/check_interface_bits.py` | `interface-bits/interface-bits-verification.json` (`20261201T133058.229900Z`, `4/4` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`55` thms) |
| **`OpenOntology`** | `python3 -O open-ontology/check_open_ontology.py` | `open-ontology/open-ontology-verification.json` (`20261201T133924.673834Z`, `234/234` OK) | `Core`: `authored_axioms = []` (`*.injEq` `propext`); `OperatorTower`: `Std 3` (`6` modules) |
| **`OpenConcern`** | `python3 -O concern-emergence/check_concern_emergence.py` | `concern-emergence/concern-emergence-verification.json` (`20261201T135008.806544Z`, `306/306` OK) | `Core`: `authored_axioms = []` (`*.injEq` `propext`); `OperatorConcern`: `Std 3` (`8` modules) |
| **Aux: `GenerativeViability`** | `python3 -O generative-viability/check_generative_viability.py` | `generative-viability/generative-viability-verification.json` (`20261201T135949.767719Z`, `234/234` OK) | `Core`..`NonPossessiveSupport`: `[]`; L2/L3 bridges: `Std 3` |
| **Aux: `ObservationalFidelity`** | `python3 -O observational-fidelity/check_observational_fidelity.py` | `observational-fidelity/observational-fidelity-verification.json` (`20261201T133045.424970Z`, `164/164` OK) | `['Classical.choice', 'Quot.sound', 'propext']` (`1` module) |

*(Note: to run any `check_*.py` script without mutating the repository working tree, set `BECOMING_OUT=/tmp/referee-out` before invoking `python3 -O`.)*

---

## 2. Part (b) — Verifying Companion Workstreams by Exact Branch & Commit Status

All companion citations in Papers 1–3 are explicitly segregated from `main` (at `8bf1a97e29` recording `PT2` board results) by branch, commit hash, and verification status.

### 2.1 `OB1` — Verified on `antigravity/ob1-overlapping-boundaries-20261202 @ e5f1ceb81f`

- **Worktree:** `/Users/ren/theories/.claude/worktrees/ob1-overlapping-boundaries`
- **Commit:** `e5f1ceb81fb55dd35200336b20312d6deaeb96a2` (*"OB1: OverlappingBoundaries Lean 4 package (0-ax Core + L2 DynamicsAndRegimes) and conceptual completion"*)
- **Status:** **Companion-Verified** (not yet merged onto `main`).
- **Receipt:** `experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/overlapping-boundaries-verification.json` (`"status": "passed"`, `"utc": "20261202T133334.451665Z"`, `221/221` SHA-256 OK, `"python_optimize": true`).
- **Modules & Axiom Profiles:**
  - `OverlappingBoundaries.Core` (`L1`, `Core.lean`): `9` theorems, `18` declarations, `37` environment constants, strictly `[]` (`0` authored axioms; `BoundarySystem.mk.injEq` uses `propext` only).
  - `OverlappingBoundaries.DynamicsAndRegimes` (`L2`, `DynamicsAndRegimes.lean`): `10` theorems, `15` declarations, `67` environment constants, `['Classical.choice', 'Quot.sound', 'propext']`.
- **Stacked-`OB2` Worktree Isolation Note:** Subsequent `OB2` commits (`7db3a63ef8`) sit on top of `e5f1ceb81f` in the worktree's `HEAD`. Inspecting via `git show e5f1ceb81f:...` (as `verify_paper_claims.py` does automatically) verifies the exact `OB1` commit cleanly without `OB2` contamination:
  ```sh
  git -C /Users/ren/theories/.claude/worktrees/ob1-overlapping-boundaries \
    show e5f1ceb81f:experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries.lean

  # Optional clean detached checkout into /tmp to re-run lake build & checker on exact e5f1ceb81f:
  git -C /Users/ren/theories/.claude/worktrees/ob1-overlapping-boundaries worktree add --detach /tmp/ob1-pin e5f1ceb81f
  cd /tmp/ob1-pin/experiments/integrated-correction/general-framework/generative-basis/lean
  lake +leanprover/lean4:v4.30.0-rc2 build OverlappingBoundaries
  BECOMING_OUT=/tmp/ob1-out python3 -O overlapping-boundaries/check_overlapping_boundaries.py
  ```

### 2.2 `FS1`–`FS4` — Verified on `antigravity/train-fs-20261202 @ dc6c9921d7` (`cf5e0b6640`)

- **Worktree:** `/Users/ren/theories/.claude/worktrees/train-fs-20261202`
- **Branch / HEAD:** `antigravity/train-fs-20261202` @ `dc6c9921d79ad960503b72b83f13c084e5262753` (refreshing directory indexes after merging `main` `8bf1a97e29` over receipt-wiring commit `cf5e0b6640` and `FS4` merge `cff82371e5`).
- **Status:** **Companion-Verified** (integration branch, distinct from `main`).
- **Distinct Component Commands:**
  1. **`FS1` (`ResourceSpectrum`):** `ResourceSpectrum.AsymptoticSpectrum` (`95` theorems, `132` decls) + `ResourceSpectrum.SharedObservationGeometry` (`44` theorems, `73` decls) = `139` theorems (`205` decls), `['Classical.choice', 'Quot.sound', 'propext']`, `10/10` `-O` tamper tests (`test_resource_spectrum_tampers.py`), receipt `resource-spectrum/resource-spectrum-verification.json` (`"status": "passed"`, `"utc": "20261202T130722.721620Z"`, `152/152` SHA-256).
     ```sh
     cd /Users/ren/theories/.claude/worktrees/train-fs-20261202/experiments/integrated-correction/general-framework/generative-basis/lean
     lake +leanprover/lean4:v4.30.0-rc2 build ResourceSpectrum
     BECOMING_OUT=/tmp/fs1-out python3 -O resource-spectrum/check_resource_spectrum.py
     python3 -O resource-spectrum/test_resource_spectrum_tampers.py
     ```
  2. **`FS2` (`Becoming.CatalyticDiagonal` & `Becoming.CatalyticBlockViability`):** `29 + 40 = 69` theorems (`34 + 57 = 91` decls), strictly `[]` (`0` axioms, `Init`-only), receipt `becoming/becoming-verification.json` (`"status": "passed"`, `"utc": "20261202T130650.810973Z"`, `601/601` SHA-256).
     ```sh
     cd /Users/ren/theories/.claude/worktrees/train-fs-20261202/experiments/integrated-correction/general-framework/generative-basis/lean
     BECOMING_OUT=/tmp/fs2-out python3 -O becoming/check_becoming.py
     ```
  3. **`FS3` Result Check (`experiments/multiparty-geometric-oversight/`):** Pre-registered freeze `52f31cfd55` (`FREEZE-SPEC.json` SHA-256 `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473`), results `18db2ce3b9`: `6/8 PASS` (`H1a`, `H2`, `H3` live SQLite WAL, `W1`–`W3`) and `2/8 FAIL` (`H0` `4/60 = 0.067` at `T=300` & `2/30 = 0.067` Track C; `H1b` McNemar `p = 0.0547`), `9/9` `-O` unit tests.
     ```sh
     cd /Users/ren/theories/.claude/worktrees/train-fs-20261202
     python3 -O experiments/multiparty-geometric-oversight/test_multiparty_oversight.py
     python3 -O tools/daoli.py audit-trajectory experiments/multiparty-geometric-oversight/track_a_ville_trace.json
     ```
  4. **`FS4` Figure Tests (`frontier-synthesis-20261202`):** Verifies SVG generation, layout bounds, and XML security checks (`6/6` tests).
     ```sh
     cd /Users/ren/theories/.claude/worktrees/train-fs-20261202
     python3 -O tools/research/frontier_figure1.py --check
     python3 -O tools/research/test_frontier_figure1.py
     ```

### 2.3 `PT1` (`007ac7919e` Split-State) & `PT2` (`e5234f87b2` / Freeze `9e3ade99c8`)

- **Worktree:** `/Users/ren/theories/.claude/worktrees/passthrough-discovery`
- **Branch / HEAD:** `antigravity/passthrough-discovery-20261202` @ `e5234f87b2` (stacked above `PT2` freeze `9e3ade99c8` and `PT1` commit `007ac7919e`).
- **Component 1 — `PT1` Part A (`PassThrough.*`, Companion-Verified):**
  - `PassThrough.OperationalDichotomy` (`28` decls / `18` thms) + `PassThrough.WaldChernoffBridge` (`22` decls / `17` thms) = **`50` declarations / `35` theorems**, `['Classical.choice', 'Quot.sound', 'propext']`.
  - Receipt `pass-through/pass-through-verification.json` (`"status": "passed"`, `"utc": "20261202T134922.890374Z"`, `191/191` SHA-256 matched, `3/3` tamper tests), awaiting merge to `main`:
    ```sh
    cd /Users/ren/theories/.claude/worktrees/passthrough-discovery/experiments/integrated-correction/general-framework/generative-basis/lean
    lake +leanprover/lean4:v4.30.0-rc2 build PassThrough
    BECOMING_OUT=/tmp/pt1-out python3 -O pass-through/check_pass_through.py
    python3 -O pass-through/test_pass_through_tampers.py
    ```
- **Component 2 — `PT1` Part B (`Becoming.PassThroughDiscovery`, Companion-Compiled-Unreceipted):**
  - `becoming/Becoming/PassThroughDiscovery.lean` (`483` lines, **`40` declarations / `17` theorems**, `0` axioms `[]` `Init`-only) compiles directly with Lean `v4.30.0-rc2`, yet is **not** wired into `Becoming.lean` and carries **no** verification receipt in `becoming-verification.json`:
    ```sh
    cd /Users/ren/theories/.claude/worktrees/passthrough-discovery/experiments/integrated-correction/general-framework/generative-basis/lean
    lake +leanprover/lean4:v4.30.0-rc2 env lean becoming/Becoming/PassThroughDiscovery.lean
    ```
- **Component 3 — `PT2` Lab Tests (`experiments/passthrough-cancellation-lab/`):**
  - Pre-registered freeze `9e3ade99c8` (`FREEZE-SPEC.json`), held-out results `e5234f87b2` (`960` trained nonlinear MLPs across `N = 60` seeds × `4` depths × `4` arms): `W1 SUPPORTED` (`60/0/0`, `p = 8.67e-19`), `W2 FALSIFIED` (`25/0/35` vs `bottleneck_mlp`, `0/0/60` tie vs Xavier `unconstrained_resnet`, `p = 1.0`), `W3 SUPPORTED` (`57/60` = `95.0%` collapse, `p = 6.94e-18`).
    ```sh
    cd /Users/ren/theories/.claude/worktrees/passthrough-discovery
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
2. **`THEWAY.md` `0/19` Blind Audit:** Verify in [`theories/becoming/results/wisdom/passes/r-way-theway/read.json`](../../../theories/becoming/results/wisdom/passes/r-way-theway/read.json) (`2026-11-30`: `19` sayings, `21` links: `14` `divergence`, `4` `scope`, `3` `no-counterpart`, `0` `agreement`, `0` `contrary-reading`) and [`theories/becoming/THE-MAP-OF-WISDOM.md`](../../../theories/becoming/THE-MAP-OF-WISDOM.md).
3. **Quarantined Items:** Inspect `quarantined_items` in [CITATION-MANIFEST.json](CITATION-MANIFEST.json) to confirm none of the banned items (`perturbation_absorbed` as a general stateful lock, `IN1` or `NASL-B4` or single-commit synthetic labs as empirical validation, `"ghost outside a stone"`, `"machines within nature"`, `"wisdom writing about wisdom"`, or `x + f(x)` as a Lean theorem or unconditional erasure prevention) enter unflagged in any manuscript.
