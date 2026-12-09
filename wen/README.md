# `daoli-wasm` — Seeing the Way (见道) WASM Micro-Kernel, Self-Hosting Compiler & Classical「文」Stack

> **Status**: Landed on `main` across Phase 4A/4B (`PRC4`) + `WEN1–WEN9` + `WFB2` + `WENLI1–WENLI5` + converged **`04c-first-principles` Seed Engine Stack** (frozen `daoli_kernel_wasm.wasm`: `178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`, `0` imports; `daoli_seed_wasm.wasm`: `277,600 B`, `0` imports, `0` floats).
> **Canonical Architecture & Specs**: [`../docs/ONTOLOGY-100.zh.md`](../docs/ONTOLOGY-100.zh.md) (100% pure non-dual ontology & `04c` canon) · [`DESIGN.md`](DESIGN.md) (Phase 4 WASM spec) · [`WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md`](WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) (unified `L0–L5` self-verification & four-generation map) · [`wen-li/WENLI-SELF-VERIFICATION-REPORT.md`](wen-li/WENLI-SELF-VERIFICATION-REPORT.md) *(pre-cutover deep archive specs live read-only under git tag `archive/v1-final`)*.

## Architecture Overview (Rust Crates & Self-Hosted WASM)

1. **`crates/daoli-kernel`** (`#![no_std]`, `extern crate alloc`, `#![forbid(unsafe_code)]`, zero external crates) & **`crates/daoli-kernel-wasm`** (`178,251 B`, pure `wasm32-unknown-unknown`, zero imports):
   - Independent `Daoli-μCIC` micro-kernel (permanent frozen dual-referee TCB anchor, never replaced by self-hosting).
   - Complete symbolic universe level algebra (`0, succ, max, imax, param`), Firewall-2 taint lattice without `Ord` traps, strict normalized positivity, Lean-4-aligned `Prop` subsingleton elimination, total-only logical environment (`partial` exiled), explicit continuation-frame traversal/WHNF under shared `KernelBudget`, `"DCERT\x01"` root-bound binary certificates, and `0`-axiom `Init`-only Lean 4 export (`op 2` / `op 6`).
2. **`crates/daoli-goal`** (`#![no_std]`, `#![forbid(unsafe_code)]`, zero `daoli-elab` dependency):
   - Independent Unified Classical Wen 3.0 header/goal decoder producing `goal_origin === "daoli-goal"` frames for kernel root-equivalence checking.
3. **`crates/daoli-elab`** & **`crates/daoli-elab-wasm`** (non-TCB producer):
   - Three-surface elaborator, LCF tactic engine (`引/施/确/分/归/算/化/得/链/推`), module-graph reachable-cone pruning (`compile_module_graph`), `op 5`/`op 6` budget controls, `op 7` `fiber_ir` SealGate lowering, and `op 8` `slot_dispatch`.
4. **`crates/daoli-core`**, **`crates/daoli-stage0`**, **`crates/daoli-smt`**, **`cgg/daoli-cgg`**:
   - Exact `BigNat`/`Rat`, lossless envelope, CDCL/polynomial witnesses (`daoli-smt`), typed relevance erasure + `Wen-ANF` + deterministic `wasm32` emitter (`daoli-stage0`), compositional glyph/slot CGG + `Op 17` abducer (`daoli-cgg`), and offline browser playground ([`web/`](web/index.html)) — see [`STEP4.md`](STEP4.md).
5. **`wen-compiler/` & `wen-kernel/`** *(Self-hosted WASM binaries)*:
   - [`wen-compiler/`](wen-compiler/main.wen): Bit-exact self-hosting compiler (`wen-stage2.wasm == wen-stage3.wasm`, `112,967 B`, `0` imports, `0` floats; [Step 6A receipt](STEP6A.md)).
   - [`wen-kernel/`](wen-kernel/bundle.mjs): Minimal LCF `wen-kernel.wasm` written in Unified Wen 3.0 (`194,449 B`, `0` imports, `0` floats), verified differentially against frozen `daoli_kernel_wasm.wasm`.
6. **Compiler soundness, Wall-4 & Seed Machine proofs**:
   - [`proofs/KernelSoundness.lean`](proofs/KernelSoundness.lean) & [`STEP6B.md`](STEP6B.md), extended by [`wen-meta/`](wen-meta/verify_m4.py) (`6/6` Wall-4 `Sort (u+1)` over `Sort u` modules, `293` live `0`-axiom Lean theorems).
   - [`proofs/SeedMachineSoundness.lean`](proofs/SeedMachineSoundness.lean): standalone `import Init` zero-axiom soundness proof (`3,048` lines, `72` theorems, **`282/282` `#print axioms` = `[]`**) covering the `daoli-seed` evaluator, `CursorLin` scoped hygiene & overflow absorption, and all five meta-theorems (`meta1`–`meta5`), cleanly isolated from pure `formal/Dao/Core/`.
7. **`crates/daoli-seed` & `crates/daoli-seed-wasm`** *(Converged `04c-first-principles` zero-story Seed Engine)*:
   - Pure 14-atom + 4-mode (`理·验·愿·闻`) zero-story-word solver ([`crates/daoli-seed/src/canon.rs`](crates/daoli-seed/src/canon.rs)) compiling to `daoli_seed_wasm.wasm` (`277,600 B`, `0` imports, `0` floats, `< 1 MiB`), paired with offline [`web/seed_workbench.html`](web/seed_workbench.html) (coexisting cleanly alongside the existing 3-screen `web/index.html` / `web/living_workbench.mjs`), [`bridge/seed_bridge.py`](bridge/seed_bridge.py) (`205` LOC), and `0`-TCB exact-`Fraction` witness replayer [`referee-py/wen_witness_replay.py`](referee-py/wen_witness_replay.py) (`197` LOC).

## Four-Generation Wen Stack & Directory Guide

Each landed Wen directory under `wen/` holds a distinct, non-overlapping role verified by automated gates:

| Directory | Milestone | Role & Entry Point | Key Verified Scope |
|---|---|---|---|
| **`crates/daoli-seed*` + `web/seed_workbench.*`** | **`04c` Convergence** | **Zero-story `04c-first-principles` Seed Stack**: 14-atom solver + WASM (`277,600 B`), offline [`seed_workbench.html`](web/seed_workbench.html), [`seed_bridge.py`](bridge/seed_bridge.py), [`wen_witness_replay.py`](referee-py/wen_witness_replay.py), [`SeedMachineSoundness.lean`](proofs/SeedMachineSoundness.lean) | `11/11` `cargo test`, Gates `1–7` PASS (`12/12` blind holdout `0` false `定`), `11/11` Python bridge/replayer, `282/282` `[]` standalone Lean axioms |
| **`wen-li/`** | `WENLI1–WENLI5` | **Canonical converged entry**: purified `文理` 4 laws (`境·衡·迭·格` + `表/里`), 28-glyph × 19-slot orthogonal atlas mirror, self-hosted `文理执核.wen` ([`verify_wen_li_self.py`](wen-li/verify_wen_li_self.py)) | `6/6` `daoli-goal` `S1` modules (`146` source `律` / `222` exported `0`-ax Lean thms), `37/37` tampers, `文理执核.wen` `7,818 B` WASM; see [`WENLI-SELF-VERIFICATION-REPORT.md`](wen-li/WENLI-SELF-VERIFICATION-REPORT.md) |
| **`wen-core/`** *(archived)* | `WEN7` | **Generative 4-pillar L0 core** *(archived in read-only git tag `archive/v1-final`)* | `15/15` modules `< 16 MiB`, `361 → 28` cone pruning, `210/210` cross-module swap rejections, `220` live `0`-ax `↔` bridges |
| **`wen-ideal/`** | `WEN8` + `WEN9` | **Ideal Wen surface & MDL workshop**: `34`-primitive `B_0` mapping, AST/DAG MDL compressor, `(定\|略\|缺\|探)` omission frontend, `P4` `SeamLoop` probe, `6` showcase essays [`篇章/`](wen-ideal/篇章/缝环简篇.wen) | `193,813 → 50,161` DAG nodes (`140` verified abstractions), `guitu_registry.json`, `wen-refine`; see [`IDEAL-WEN-ARCHITECTURE.zh.md`](wen-ideal/IDEAL-WEN-ARCHITECTURE.zh.md) & [`MDL-COMPRESSION-REPORT.md`](wen-ideal/MDL-COMPRESSION-REPORT.md) |
| **`wen-becoming/`** | `WEN6` + `WFB2` | **Exhaustive L0 theorem mirror archive**: full theorem-by-theorem parity baseline + [`文基自述.wen`](wen-becoming/文基自述.wen) (`FiniteBasisRefinement`) | `373/373` Init-only `Becoming.Kernel.*` targets (`374` `↔` bridges in [`wen-equivalence/`](wen-equivalence/check_wen_equivalence.py)) + `29/29` `WFB2` bridges |
| **`wen-meta/`** | `WEN6` M4 | **Wall-4 stratified self-proofs** (`Sort (u+1)` over `Sort u`) ([`verify_m4.py`](wen-meta/verify_m4.py)) | `6/6` modules, `293` live `0`-ax Lean theorems, `6/6` dual-kernel tamper probes |
| **`wen-kernel/` & `wen-compiler/`** | `WEN5` + `WEN6` | **Self-hosted WASM binaries & differential harnesses** | `wen-stage2 == stage3` (`112,967 B`), `wen-kernel.wasm` (`194,449 B`), `K-ATK-15` negative suite |

## Verify the Converged `04c` Seed Stack

From the repository root, run the zero-story `04c-first-principles` Rust/WASM/Python/JS gates and standalone zero-axiom Lean proof:

```sh
# 1. Rust unit & integration suite (11/11 PASS) + release WASM bundle (277,600 B, 0 imports, 0 floats)
cargo test --manifest-path wen/Cargo.toml -p daoli-seed
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown -p daoli-seed-wasm
node --no-maglev wen/web/copy_wasm.mjs

# 2. Integrated 7-gate engine, 12/12 blind holdout, offline workbench E2E/SLA & Python bridge/referee suites
node --no-maglev wen/tests/test_seed_engine_7gates.mjs --require-wasm
node --no-maglev wen/tests/test_gate7_holdout.mjs
node --no-maglev wen/tests/test_seed_workbench.mjs
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest wen/referee-py/test_referee_py.py

# 3. Standalone Init-only zero-axiom SeedMachine soundness check (282/282 declarations = [])
LEAN_NUM_THREADS=1 lean -DwarningAsError=true wen/proofs/SeedMachineSoundness.lean
```

## Verify the Release

From the repository root, run the fast offline self-verification gates (`EXACT_LEAN=0`, zero Lean processes) or the full seal suite (includes live Lean `4.30.0-rc2` zero-axiom replay):

```sh
# Fast Stage 24 Wen self-verification suite (WEN5-WEN9, WFB2, WENLI1-5, zero Lean)
EXACT_LEAN=0 node --no-maglev daoli-wasm/tests/run_all.mjs --only 24

# Fast full inner tier (zero Lean)
EXACT_LEAN=0 node --no-maglev daoli-wasm/tests/run_all.mjs --tier inner

# Standalone core & WenLi verifiers (zero Lean)
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-core/verify_wen_core.py --no-lean
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-li/verify_wen_li_self.py

# Full seal tier (builds/checks everything including live Lean 4.30.0-rc2 replay)
node --no-maglev daoli-wasm/tests/run_all.mjs --tier all
```

*(For `--plan` inspection or incremental CI runs, see [`tests/run_all.mjs`](tests/run_all.mjs) and `tools/research/tests/test_daoli_wasm_runner.py`.)*

## Python WASM backend

The single-shot bridge uses Python's standard library and Node 23's built-in WASM engine. After the release build and Stage 2 bootstrap, a Python caller with `daoli-wasm/` on its import path can use the seven functions below. The bridge resolves artifacts relative to its own location. [Python API](bridge/wasm_backend.py) · [End-to-end examples](bridge/test_wasm_backend.py)

| Python call | Result |
|---|---|
| `check_tri_surface(case_dict)` | PRC2 elaboration report. Supply the resolved scope object. |
| `run_prc1_envelope(envelope_dict)` | Lossless envelope and query result. |
| `run_prc3_audit(case_dict)` | Projection-audit report. |
| `run_fb4_monitor(request_dict)` | Pointwise or exact-rational Ville monitor report. |
| `verify_dcert(cert_bytes, goal_bytes)` | Independent kernel verdict with `ok` and either verification evidence or a rejection code. |
| `export_dcert_lean4(cert_bytes)` | Checked Lean source as a string. |
| `compile_wen(source, compiler="stage0", profile="mvp")` | Executable WASM bytes. Both `stage0` and `stage2` support `mvp` and `tail-call`. |

Compile and export diagnostics raise `ValueError`. The transport preserves UTF-8, binary certificates and integer precision. Stage 2 uses op 4 for native tail calls, op 1 for MVP output, op 2 for its ANF audit and op 3 for metadata.

```sh
PYTHONPATH=daoli-wasm PYTHONDONTWRITEBYTECODE=1 python3 -B -O -c 'from bridge import compile_wen; print(len(compile_wen("函 main() -> i64 { 返 42; }", compiler="stage2")))'
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s daoli-wasm/bridge -p 'test_*.py'
```

Core WASM op 4 accepts `mode: "ville"` with exact rational observations. For the landed FB4 trace, `bet_fraction` is the fraction of the maximum nonnegative stake, so the coefficient multiplying `x - mu0` is `bet_fraction / mu0`. Pass `coefficient` to specify that multiplier directly. The response reports wealth and the zero-based index of the first crossing.
