# `wen/` — Seeing the Way (见道) Wen 4.0 (`05-wen4-first-principles`) Native Micro-Kernel, Live Holographic Engine & Bracketless Classical「文」Stack

> **Status**: **Wen 4.0 (`05-wen4-first-principles` / `wen4_grammar_v1`)** full stack landed alongside the historical Phase 4A/4B (`PRC4`) + `WEN1–WEN9` + `WFB2` + `WENLI1–WENLI5` + `04c` convergence stack:
> - **Native `daoli-kernel-v2` & `daoli_kernel_v2_wasm.wasm`** (`199,215 B`, `0` imports, `0` floats): `"DCERT\x02"` / `"DGOAL\x02"` lossless binary certificates, 4-dimensional orthogonal `WallTaint` (`理/验/愿/闻/运`), unbounded `PrecondHeader` antitone refinement & root-frame anti-tampering, `ExecDecl` (`运`) isolation + kernel-checked `RankProof` promotion to `用`, Wall-4 stratified `Quote` (`述`, $v < n$), `HostAnalysisBridge` (`归图`, binary tag `6`), `AnalogyBridge` (`立喻曰`, binary tag `7`) + transitive `E-YU-BEYOND-BOUND` (`喻逾其界`), and native `0`-axiom `Init`-only Lean 4 export (`export_v2_to_lean4`).
> - **Bracketless Classical「文 4.0」Goal Decoder, Elaborator & Retired Turing Compiler**: `daoli-wen4-goal` (`#![no_std]`, zero elab/seed/smt dependency, native `"DGOAL\x02"`), `daoli-wen4-elab` (`"DCERT\x02"` covering all `30` corpus files, `10` [`wen4_algebra_yu_corpus/`](tests/wen4_algebra_yu_corpus/verify_wen4_algebra_yu_corpus.py) combinator/`喻` modules, & all 15 M3 modules / `155` kernel certificates, of which `2` check the written sentence; overall `84` of `256` theorems check the written sentence and the other `172` are historical template or skeleton certificates, per [`spec/statement_fidelity_ledger.json`](spec/statement_fidelity_ledger.json)) with deterministic `I × 临` particle combinator lowering (`所/者/使·令/以·于/其/零省略/倒装`), while the retired `(C)` `daoli-wen4-exec` / `wen4-kernel` / `wen4-compiler` stack is archived under [`history/wen4-archive/`](history/wen4-archive/README.md) (replaced by [`daoli-verdict-wasm`](crates/daoli-verdict-wasm/src/lib.rs) and [`daoli-wen-m0`](crates/daoli-wen-m0/src/lib.rs)).
> - **Live Holographic Information-Flow Engine (`daoli-seed` & `daoli_seed_wasm.wasm`, built locally)**: `05` canon upgrade (`L0=16`, `L0+=2` `混/并`, `L0+_calc=5` `导/夹/逼/指/取对`, `L1_yu=1` `喻` lax functor dual ledger + `FocusStack` `临`) with compiler-enforced Delta-IS-Execution (`mod sealed_slab`), unbounded open `PrecondNode` DAG, lossless four-account `FullGlyphDelta` (`ΔΦ · Δ信 · Δ变 · Δ子` + recursive `ZoomSpan`), cross-scale `ZiRippleEngine`, exact `BigRat` `F5` (`混/并`) & `Op 16` `F7` interval calculus, and offline four-pane [`web/wen4_workbench.html`](web/wen4_workbench.html) with 18 presets, live `I × 临 FocusStack` & `喻` dual-ledger cards, and read-only 91-glyph Kangxi radical lens ([`spec/kangxi_214_operators.json`](spec/kangxi_214_operators.json)).
> - **56 Pure Bracketless Classical「文 4.0」Active Modules**: `tests/wen4_corpus/` (30) · `tests/wen4_algebra_yu_corpus/` (10) · `lib/` (1) · `wen4-li/` (6) · `wen4-meta/` (6 Wall-4 `理二 > 理一`) · `wen4-seed-spec/` (3) — `0` Western brackets/ASCII, `0` retired tokens, `0` fixed-bit compression (`12` retired `wen4-kernel` + `wen4-compiler` modules archived under [`history/wen4-archive/`](history/wen4-archive/README.md)).
> - **M6 & Phase C-2 Legacy Retirement & Salvage Anchors**: All 8 bracketed Wen 3.0 directories (`wen-li`, `wen-meta`, `wen-kernel`, `wen-compiler`, `wen-becoming`, `wen-ideal`, `wen-equivalence`, `wen-sitop`) are cleanly archived under [`history/wen3-archive/`](history/wen3-archive/README.md) (`refs/salvage/wen3-pre-retirement-20261210`), and all 3 retired `(C)` Phase C-2 directories (`daoli-wen4-exec`, `wen4-kernel`, `wen4-compiler`) are cleanly archived under [`history/wen4-archive/`](history/wen4-archive/README.md) (`refs/salvage/wen4-c2-pre-retirement-20261218`), verified by [`tests/verify_m6_zero_western_gate.py`](tests/verify_m6_zero_western_gate.py) (`56/56` active `.wen4` files, `0` Western skeleton, `0` new root entries) and unified runner [`tests/run_wen4_all.mjs`](tests/run_wen4_all.mjs).
> - **Canonical Specs & Anchors**: [`spec/wen4_canon_05.json`](spec/wen4_canon_05.json) · [`spec/wen4_grammar_v1.json`](spec/wen4_grammar_v1.json) · [`proofs/Wen4TraceSoundness.lean`](proofs/Wen4TraceSoundness.lean) (`import Init`, `0`-ax) · [`../formal/Dao/Core/CoproductAndCovering.lean`](../formal/Dao/Core/Structure/CoveringAndGluing.lean) · [`../formal/Dao/Analysis/RationalStochasticSlice.lean`](../formal/Dao/Analysis/Probability/RationalStochastic.lean) · [`DESIGN.md`](DESIGN.md) · [`WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md`](WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) · [`history/wen3-archive/wen-li/WENLI-SELF-VERIFICATION-REPORT.md`](history/wen3-archive/wen-li/WENLI-SELF-VERIFICATION-REPORT.md).

---

## Wen 4.0 (`05-wen4-first-principles`) Full-Stack Architecture

1. **`crates/daoli-kernel-v2`** (`#![no_std]`, `#![forbid(unsafe_code)]`, zero external crates) & **`crates/daoli-kernel-v2-wasm`** (`web/dist/daoli_kernel_v2_wasm.wasm`, `199,215 B`, `0` imports, `0` floats):
   - Native Wen 4.0 μCIC micro-kernel with `"DCERT\x02"` and independent `"DGOAL\x02"` lossless envelopes (SHA-256 trailer, strict trailing-byte rejection).
   - Native 4-channel orthogonal `WallTaint` (`has_s2 / has_s3 / has_u / has_eff`), unbounded recursive `PrecondExpr` / `PrecondHeader` antitone refinement checking and goal-frame exact-match verification, native `ExecDecl` (`运`) totality isolation + pure `理 [S1]` `RankProof` promotion to `用`, native Wall-4 `Term::Quote` ($v < n$), strict positivity & subsingleton large-elimination for inductives (including first-class coproduct `分` and `Nat`), `HostAnalysisBridge` (`归图`), `AnalogyBridge` (`立喻曰` / `YuDualLedger`) with transitive `E-YU-BEYOND-BOUND` (`喻逾其界`), and direct zero-rewrite `0`-axiom Lean 4 export (`export_v2_to_lean4`).
2. **`crates/daoli-wen4-goal`** (`#![no_std]`, `#![forbid(unsafe_code)]`, depends strictly on `daoli-kernel-v2` only) & **`crates/daoli-wen4-elab`**:
   - Pure bracketless `wen4_grammar_v1` goal decoder (`daoli-wen4-goal`): enforces zero Western skeleton/retired tokens, explicit `曰/具/入/凡/有/令` symbol registration, deterministic `I × 临` combinator lowering (`所/者/使·令/以·于/其/倒装`), mandatory `之` field projection, tie-strict unique `其` / zero-ellipsis binding (`E-WEN4-PRONOUN-AMBIG`), single-counter $O(n)$ `SkipProofBody` / `SkipExecDecl`, `立喻曰`/`施喻` dual-ledger enforcement, shared stateless `universe_head`, and direct `"DGOAL\x02"` emission.
   - Elaborator (`daoli-wen4-elab`): produces kernel-verified `"DCERT\x02"` bundles cross-checked against independent `"DGOAL\x02"` frames across all `19` [`tests/wen4_corpus/`](tests/wen4_corpus/verify_wen4_corpus.py) benchmarks, all `10` [`tests/wen4_algebra_yu_corpus/`](tests/wen4_algebra_yu_corpus/verify_wen4_algebra_yu_corpus.py) combinator/`喻` benchmarks, and all `15` M3 modules (`155` kernel certificates, of which `2` check the written sentence). The [statement ledger](spec/statement_fidelity_ledger.json) governs which sentences qualify for a pure badge and Lean export. Certificates for unresolved sentences remain available for historical replay.
3. **`crates/daoli-seed`** (`#![no_std]`, `#![forbid(unsafe_code)]`) & **`crates/daoli-seed-wasm`** (`web/dist/daoli_seed_wasm.wasm`, built locally):
   - Upgraded to `05-wen4-first-principles` (`16` pure `L0` atoms + `2` `L0+` `混/并` + `5` `L0+_calc` `导/夹/逼/指/取对` + `1` `L1` `喻` lax functor + `I × 临` combinator algebra + 4-channel `WallTaint`).
   - Compiler-enforced Delta-IS-Execution (`mod sealed_slab`: private `SessionSlab`, `&ReadOnlyStateView<'_>` evaluators, sole `commit_delta` mutator with pre-commit `WriteFootprint` gate and post-commit bitwise Frame Assertion).
   - Unbounded open `PrecondNode` DAG (`定 / 缺 / 逾 / 悖 / 物理定∧愿警`, zero hardcoded domain nouns, α-renaming invariant), lossless four-account `FullGlyphDelta` (`ΔΦ · Δ信 · Δ变 · Δ子` + recursive `ZoomSpan`), cross-scale `ZiRippleEngine` (5-criteria health, horizontal light-cone vs side-channel tear, vertical green-shield early stop vs red-chain penetration), `F5` exact `BigRat` stochastic engine (`TV = 1/2` & rational Bayes recovery), `Op 16` `导`/`F7` exact interval calculus, first-class `分` / `覆` (`环贯/环阻/环戾`), `FocusStack` `临` & `YuDualLedger` (`E-YU-BEYOND-BOUND`).
4. **`history/wen4-archive/daoli-wen4-exec`** *(retired in Phase C-2; replaced by `daoli-verdict-wasm` & `daoli-wen-m0`)*:
   - Legacy bracketless `wen4_grammar_v1` `立运曰…乃止。` → `wasm32` compiler (`exec_noop_ledger.json`: `368/4,038` silent drops, `DE-28`), archived alongside the self-hosted [`wen4-kernel/`](history/wen4-archive/wen4-kernel/verify_wen4_kernel_src.py) & [`wen4-compiler/`](history/wen4-archive/wen4-compiler/verify_wen4_compiler_src.py) sources under [`history/wen4-archive/`](history/wen4-archive/README.md).
5. **Offline Four-Pane Wen 4.0 Live Workbench ([`web/wen4_workbench.html`](web/wen4_workbench.html))**:
   - Zero `innerHTML`, zero external URLs/CDN, strict CSP (`default-src 'self'`), IME-friendly Chinese editor, live 7-polarity & Four-Wall highlighting, cursor time-travel across lossless `FullGlyphDelta` (`ΔΦ · Δ信 · Δ变 · Δ子`) + `ZoomSpan` drilldown, `I × 临 FocusStack` (`#w4-focus-stack-card`) & `喻` (`契/裂/量容`, `#w4-yu-ledger-card`) live panels across `18` presets (`c01..c24` + `syntax` + `yu`), `daoli_seed_wasm.wasm` / `daoli_kernel_v2_wasm.wasm` verification panels, and read-only 91-glyph Kangxi radical lens served via [`web/serve_local.mjs`](web/serve_local.mjs) (`/spec/kangxi_214_operators.json`, strictly isolated from logical evaluation).
6. **Lean 4 Mathematical Anchors (Zero-Axiom Core & Exact Rational Slice)**:
   - [`proofs/Wen4TraceSoundness.lean`](proofs/Wen4TraceSoundness.lean): standalone `import Init` zero-axiom proof of `deltaIsExecutionDeterministic`, `commitListPreservesAllOutside`, `ZoomClosure`, `linRollbackRestoresSnapshot`, `retireWitnessNoFalseContradiction`, and `quoteStratumStrictLtEnforced`.
   - [`../formal/Dao/Core/CoproductAndCovering.lean`](../formal/Dao/Core/Structure/CoveringAndGluing.lean): `HeytingFive` independence of `分`, `CoverSite` gluing universal property (`覆`), `WallTaint`, `StepMachine` / `rankedExecPromotesToTotal`, and `PrecondFiber` antitone refinement.
   - [`../formal/Dao/Analysis/RationalStochasticSlice.lean`](../formal/Dao/Analysis/Probability/RationalStochastic.lean): exact rational `混/并`, `corrJointTvToProductEqHalf` (`TV = 1/2`), `ratBayesRecoverSound`, and `ratSupermartingaleVilleBound`.
   - [`proofs/SeedMachineSoundness.lean`](proofs/SeedMachineSoundness.lean): standalone `import Init` zero-axiom proof covering `daoli-seed` `meta1`–`meta5` and `CursorLin` scoped hygiene & overflow absorption.

---

<a id="countdown"></a>
### What counts as a step in C09?

Start with ten units, spend two while the remaining stock exceeds two, and return the number of iterations. The [source loop](tests/wen4_corpus/09_ranked_exec_promote_yong.wen4) visits 10, 8, 6, 4, 2 and returns **4**. The old certificate returned 10. Both answers satisfy the stated upper bound.

In the [workbench](web/wen4_workbench.html), choose **运·算器历步**. Four subtractions and a final return take five preview ticks. The two arguments are the initial stock and the drain. The promoted example requires a positive drain. For **运·更相减损运**, the third argument is the program's own fuel. Reaching the preview budget only suspends the run.

The [Seed reader](crates/daoli-seed/src/live_engine.rs) recognizes three complete loop shapes from C07–C09, subject to document diagnostics. Op 10 reports each program's `kind`, `params` and `arity`. Reloading the source after a run resets its checkpoints. Send the exact natural arguments to Op 13 in `args`, with a separate `fuel_steps` budget. Omit `args` only to resume. Invalid arguments leave the previous session intact and return an error without a state. Op 12 replays ticks already reached. The [offline JS reader](web/wen4_execution.mjs) accepts only the original C08 and C09 examples. Unsupported edits or inconsistent replays produce no result. These previews establish no theorem about arbitrary programs.

The two ledger entries for this loop include the [second spelling](wen4-meta/停机升格可靠.wen4#L81). The [source receiver](crates/daoli-wen4-goal/src/countdown.rs) checks the positive cost, program, rank, total function and a trace that stops exactly at the first successful test. Use `daoli_wen4_goal::verify_countdown` when replaying a promotion. The ordinary kernel can still verify the same theorem after a change to the stored recursive body alone. [The ledger test](history/wen4-archive/crates/daoli-wen4-elab/tests/fidelity_ledger.rs) requires both checks for this route. The [Lean readback](history/wen4-archive/crates/daoli-wen4-elab/tests/countdown.lean.in) takes each freshly exported theorem and proves that the loop has exactly its returned value.

From `wen/`, run `cargo test -p daoli-wen4-elab --test countdown` with Lean available. The interpreter charges four units of fuel plus three per iteration. The archived [Wasm checks](history/wen4-archive/daoli-wen4-exec/tests/countdown.rs) run with Node from that crate via `cargo test --test countdown`. They cover signed 64-bit inputs by examples, including the entry guard. [Live preview](crates/daoli-seed/tests/wen4_live_engine_suite.rs) recognizes this limited syntax. Both use the same [edits](tests/fixtures/countdown_edits.tsv) as the proof tests. The proof covers natural-number loop semantics. Compiler correctness, arbitrary ranked recursion and the effect on human readers remain open.

## Wen Stack Directory Guide (Wen 4.0 + Legacy Reference Generations)

| Directory | Generation | Role & Entry Point | Verified Scope |
|---|---|---|---|
| **`crates/daoli-kernel-v2*`** | **Wen 4.0 (`05`)** | Native `"DCERT\x02"`/`"DGOAL\x02"` micro-kernel & WASM ([`daoli-kernel-v2/Cargo.toml`](crates/daoli-kernel-v2/Cargo.toml), `web/dist/daoli_kernel_v2_wasm.wasm`) | `16/16` + `4/4` Rust tests, `0` imports / `0` floats (`199,215 B`), `HostAnalysisBridge` + `AnalogyBridge` |
| **`crates/daoli-wen4-goal` & `daoli-wen4-elab`** | **Wen 4.0 (`05`)** | Independent bracketless goal decoder & legacy elaborator ([`daoli-wen4-goal/Cargo.toml`](crates/daoli-wen4-goal/Cargo.toml), [`daoli-wen4-elab/Cargo.toml`](history/wen4-archive/crates/daoli-wen4-elab/Cargo.toml)) | `16/16` decoupled goal tests (`daoli-wen4-goal`); `daoli-wen4-elab` moved behind `--with-legacy-wen4-elab` in Phase C-2 (`daoli-wen-port` compatibility kept intact) |
| **`crates/daoli-wen-m0` & `daoli-verdict-wasm`** | **Native M2/M3 & `L4`** | Native M2/M3 engine ([`daoli-wen-m0/Cargo.toml`](crates/daoli-wen-m0/Cargo.toml)) & decoupled Lock A micro-kernel ([`daoli-verdict-wasm/Cargo.toml`](crates/daoli-verdict-wasm/Cargo.toml)) | Promoted mandatory CI & `run_wen4_all.mjs` gates replacing `(C)` `daoli-wen4-exec` |
| **`history/wen4-archive/`** | Wen 4.0 `(C)` Archive (Phase C-2) | Retired `(C)` Turing compiler (`daoli-wen4-exec`, [`Cargo.toml`](history/wen4-archive/daoli-wen4-exec/Cargo.toml)), self-hosted kernel ([`verify_wen4_kernel_src.py`](history/wen4-archive/wen4-kernel/verify_wen4_kernel_src.py)), & 6-stage compiler ([`verify_wen4_compiler_src.py`](history/wen4-archive/wen4-compiler/verify_wen4_compiler_src.py)) | Archived with salvage ref `refs/salvage/wen4-c2-pre-retirement-20261218` ([`history/wen4-archive/README.md`](history/wen4-archive/README.md)) |
| **`crates/daoli-seed*` + `web/wen4_workbench.*`** | **Wen 4.0 (`05`)** | Live holographic engine (`mod sealed_slab`, `FullGlyphDelta`, `PrecondNode`, `ZiRipple`, `F5`, `F7`, `I × 临`, `喻`) + offline 4-pane [`wen4_workbench.html`](web/wen4_workbench.html) | `37` `daoli-seed` unit/integration/`compile_fail` suites, `daoli_seed_wasm.wasm` (built locally), [`test_wen4_workbench.mjs`](tests/test_wen4_workbench.mjs) + Gates `1–7` |
| **`wen4-li/` & `wen4-meta/` & `wen4-seed-spec/`** | **Wen 4.0 (`05` M3)** | Pure bracketless 4-law core (`6`), Wall-4 `理二 > 理一` self-proofs (`6`), & Seed specs (`3`) ([`verify_wen4_port.py`](wen4-li/verify_wen4_port.py)) | `15` modules (`1,658` lines, `155` main theorem declarations, i.e. kernel certificates of which `2` check the written sentence / `134` sublemmas), `0` Western/ASCII/retired tokens, `6/6` Wall-4 strict stratification |
| **`crates/daoli-wen-core` + `wen-core/`** | **Compression Tree (`v1`)** | Zero-prelude representation-agnostic `Core DAG` elaborator, bijective `zh ↔ en` skins, `EarnsCoalescence` MDL gate & 5 self-proved `.wenc` modules ([`daoli-wen-core/Cargo.toml`](crates/daoli-wen-core/Cargo.toml), [`compression_tree_v1.json`](spec/compression_tree_v1.json)) | `6/6` [`bootstrap_gates`](crates/daoli-wen-core/tests/bootstrap_gates.rs) tests, `24` measured contracts (`13` earning, `3` terminal, `8` cited-not-earning; `435` `0`-ax `S1` theorems exported to Lean 4, incl. `Int`/`Rat`/`RatInterval` and signed `Rat`; all `437` theorems round-trip through the external [`skin_map.json`](wen-core/skin_map.json) byte-identically; `3` `立封` opaque barriers), Rust + WASM + Lean [`test_wen_core_3kernel.mjs`](tests/test_wen_core_3kernel.mjs) over `00..04`, [`verify_compression_tree.py`](spec/verify_compression_tree.py) (`33` nodes / `68` edges acyclic) |
| **`crates/daoli-kernel` (v1 frozen) & `daoli-goal/elab/core/stage0/smt`** | Phase 4A/4B + `WEN1–9` | Frozen v1 dual-referee anchor (`daoli_kernel_wasm.wasm`, `0` imports) + historical three-surface Wen 3.0 stack ([`STEP4.md`](STEP4.md), [`STEP6A.md`](STEP6A.md), [`STEP6B.md`](STEP6B.md)) | Permanent frozen v1 dual-referee & backward-compatible regression anchor |
| **`history/wen3-archive/`** | Wen 3.0 Archive (M6) | Retired bracketed Wen 3.0 stack (`8` directories) ([`history/wen3-archive/README.md`](history/wen3-archive/README.md), [`WENLI-SELF-VERIFICATION-REPORT.md`](history/wen3-archive/wen-li/WENLI-SELF-VERIFICATION-REPORT.md), [`M4-SELF-PROOF-REPORT.md`](history/wen3-archive/wen-meta/M4-SELF-PROOF-REPORT.md)) | Preserved intact for provenance (`refs/salvage/wen3-pre-retirement-20261210`); zero active `.wen` leakage |

---

## Verify the Wen 4.0 (`05-wen4-first-principles`) Full Stack

Run from the repository root:

```sh
# 0a. Per change: only the gates for what you touched (names from --list)
node --no-maglev wen/tests/run_wen4_all.mjs --list
node --no-maglev wen/tests/run_wen4_all.mjs --only wen4-spec-gate,wen4-corpus-gate

# 0b. End of a big phase, or before a push or release: the full acceptance suite, once
#     (heavy: cargo, Lean and node; see AGENTS.md rule 6)
node --no-maglev wen/tests/run_wen4_all.mjs

# 1. Architecture, M6 zero-Western retirement, spec, corpus & M3 port gates
PYTHONDONTWRITEBYTECODE=1 python3 -B -O formal/scripts/check_architecture.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/tests/verify_m6_zero_western_gate.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/spec/verify_wen4_spec.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/tests/wen4_corpus/verify_wen4_corpus.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/tests/wen4_algebra_yu_corpus/verify_wen4_algebra_yu_corpus.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/wen4-li/verify_wen4_port.py

# 2. Native Wen 4.0 Rust crates & promoted M2/M3 + L4 crates
RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml \
  -p daoli-kernel-v2 -p daoli-wen4-goal -p daoli-seed -p daoli-wen-m0 -p daoli-verdict-wasm

# 3. v2 WASM kernel
cargo build --manifest-path wen/crates/daoli-kernel-v2-wasm/Cargo.toml --release --target wasm32-unknown-unknown

# 4. Offline Wen 4.0 workbench, Seed 7-gate & holdout, Python bridge & exact-Fraction replayer
node --no-maglev wen/tests/test_wen4_workbench.mjs
node --no-maglev wen/tests/test_seed_engine_7gates.mjs --require-wasm
node --no-maglev wen/tests/test_gate7_holdout.mjs
node --no-maglev wen/tests/test_seed_workbench.mjs
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s wen/referee-py -p test_referee_py.py

# 5. Launch the offline Wen 4.0 four-pane workbench locally (strict CSP + 91-glyph Kangxi lens)
node wen/web/serve_local.mjs
# Then open http://127.0.0.1:8787/wen4_workbench.html

# 6. Standalone Init-only zero-axiom Lean 4 soundness proofs
LEAN_NUM_THREADS=1 lean -DwarningAsError=true wen/proofs/Wen4TraceSoundness.lean
LEAN_NUM_THREADS=1 lean -DwarningAsError=true wen/proofs/SeedMachineSoundness.lean
```

---

## Historical Wen 3.0 Release & Python WASM Backend

For legacy Wen 3.0 (`WEN5–WEN9`, `WFB2`, `WENLI1–5`) regression suites (`EXACT_LEAN=0` offline or full `--tier all`):

```sh
EXACT_LEAN=0 node --no-maglev wen/tests/run_all.mjs --only 24
EXACT_LEAN=0 node --no-maglev wen/tests/run_all.mjs --tier inner
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/history/wen3-archive/wen-li/verify_wen_li_self.py
```

*(See [`tests/run_all.mjs`](tests/run_all.mjs), [`bridge/wasm_backend.py`](bridge/wasm_backend.py), [`bridge/seed_bridge.py`](bridge/seed_bridge.py), and [`referee-py/wen_witness_replay.py`](referee-py/wen_witness_replay.py) for Python integration entry points.)*

| Python call (`bridge/wasm_backend.py`) | Result |
|---|---|
| `check_tri_surface(case_dict)` | PRC2 elaboration report. Supply the resolved scope object. |
| `run_prc1_envelope(envelope_dict)` | Lossless envelope and query result. |
| `run_prc3_audit(case_dict)` | Projection-audit report. |
| `run_fb4_monitor(request_dict)` | Pointwise or exact-rational Ville monitor report. |
| `verify_dcert(cert_bytes, goal_bytes)` | Independent kernel verdict with `ok` and verification evidence or rejection code. |
| `export_dcert_lean4(cert_bytes)` | Checked Lean source as a string. |
| `compile_wen(source, compiler="stage0", profile="mvp")` | Executable WASM bytes (`mvp` or `tail-call`). |
