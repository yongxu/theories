# Phase 4A / 4B Empirical Recommendation Report (`3.5`)

> **历史阶段计划/快照（非现行指令，2026-12-06 标注）：** 本文件保留作过程溯源与历史链接锚点，不代表当前方向或活跃约束。现行原则、方向与实时任务请看 [`AGENTS.md`](../AGENTS.md)、[`DIRECTION.md`](DIRECTION.md) 与 [协同看板](BECOMING-WORKBOARD.md)。

> **Status:** Converged Phase 3 Decision Recommendation (`PRC1` M3.3b `3.5`), aligned 100% with Ren's 3 December WASM + self-hosting roadmap ([3 Dec conversation record](../sources/15-codex-theory-conversations/2026-12-03-premise-refutation-compiler-and-high-density-language.md) & cross-session supplement `c330f9e0`) and [`PREMISE-REFUTATION-COMPILER-PLAN.md`](PREMISE-REFUTATION-COMPILER-PLAN.md) (`v2.1`).  
> **Recommendation:** **GO for Phase 4A** (Rust `<150 KB wasm32` permanent micro-kernel + Stage 0 compiler & pure-Rust SAT solver differential-tested against Stage -1 `PRC1+PRC2` oracles); **CONDITIONAL GO for Phase 4B** (demand-driven 5-primitive self-hosted `文` → `wasm32` + Lean 4 export, gated on Phase 4A parity and live human A/B cold-read confirmation).

---

## 1. Grounded Phase 1–3 Empirical Metrics (Positive & Negative)

All figures below come directly from verified Phase 1–3 runs in `/Users/ren/theories/.claude/worktrees/prc1-compiler` (`v4.30.0-rc2`, `python3 -B -O`):

### 1.1 Formal Kernel, Compiler Facade & Runtime Footprint
| Component | Verified Metric | Notes |
|---|---|---|
| **Core Lean 4 Spine** (`becoming-verification.json`) | `605` closure modules (`583` core), `39,704` decls, `27,874` theorems, **`0` axioms** | Unchanged; zero refactoring of historical modules |
| **Verified Lean Periphery** (`periphery-manifest.json`) | `73` modules (`69` Mathlib, `4` non-Mathlib), `73/73` fresh | Includes `CompilerTarget` (`SH1` 4-way lockstep green `3/3`) |
| **Compiler Facade & DSL** (`CompilerTarget.lean` / `DaoliDSL.lean`) | `CompilerTarget` (`223` LOC, `20` mirrors, `120` core constants, **`0` ax**, `6` fresh consumers); `Way` (`74` LOC, `9` decls, `0` ax); `Periphery` (`79` LOC, `18` decls, `Std3`); `DaoliDSL` (`376` LOC) | Isolated `CompilerTarget` ⊥ `DaoliDSL` verified by `compiler-target/check_compiler_target.py --check-only` |
| **Stage -1 Python Implementation** | `16,124` LOC (`prc_surface.py` `4,239`, `target_b.py` `3,655`, `prc_ir.py` `3,128`, `target_a.py` `2,758`, `lean_witness.py` `1,025`, `prc_runtime.py` `613`, `tools/daoli.py` `706`) | Pure Python stdlib (`Fraction`, `-O`-safe, `0` `ast.Assert`, `0` `@unittest.skip`, `0` `_BANNED_WORDS`) |
| **Runtime & Compiler Test Suites** | **`426`** tests in `experiments/guarded-alignment-runtime/tests/` (`389` M0–M3 + `37` Tier 5 & Step C remediation) + **`20/20`** in `test_daoli_compiler_runtime.py` + **`6/6`** in `test_daoli_glyph_dag.py` (`307` vocab intact, `0` OOV) | Covers `20` golden families (`50` subcases `G01–G20`), `5` holdout (`10` subcases `H01–H05`), `5` fresh (`7` subcases `P3F01–P3F05`), `B1–B7` tamper matrix |

### 1.2 Latency, Localization & Periphery Integration (`(3.1)` & `(3.2)`)
| Benchmark | Result | Latency / Bottleneck |
|---|---|---|
| **Blind Localization (`H01–H05` + `P3F01–P3F05`)** | **`17/17` pass** (`10/10` holdout + `7/7` Phase-3-fresh), **`9/9` `REFUTED`** subcases exported `0`-axiom `[]` `Fin n` Lean witnesses (`H04.b` repaired missing `hI`/`hRC` metadata in data only; zero heuristic edits) | Python-only checks (`WITNESS_FOUND`, `ablation`, `TAINT_ERASURE`, `CONE_BLIND_SPOT`): **`0–1 ms`**; live `0`-axiom `Fin n` Lean witness check: **`405–1,220 ms`** each (`8.83s` total for all `17` subcases) |
| **Zero-Parser-Change Mathlib Periphery (`(3.1)`)** | **`3/3` modules** (`OperationalSpace/DonskerVaradhan.lean`, `UmegakiDPI`, `SymbolicFlow.Tripartite`) lowered via `prc_import_manifest.json` → `CompilerTarget.Periphery` (`Std3`) | **`50.88s`** total for `2` live Lean tests (`~25s` per Mathlib elaboration); Target B cleanly returns `UNBOUNDED_DELEGATE_TO_LEAN` (`0` false positives) |
| **Host Swap & Concurrency Constraint** | Required strict serialization (`BECOMING_JOBS=1 GATE_JOBS=1`) | Host swap peaked at `34.1 GiB` across sessions (`434–872 MiB` free during M3.3a); parallel `lake` invocations cause timeout/swap pressure |
| **Local SMT Availability (Layer B2)** | `0/3` external SMT binaries installed (`z3`, `cvc5`, `yices-smt2` absent on host) | All live Target B runs used pure-Python Layer B1; `|S| ≥ 4` general queries without external SMT hit `UNDECIDED_BOUNDED` (`smt_backend_absent`) |

### 1.3 Surface Compression & Local Multi-LLM Blind Eval (`(3.3)`)
- **Density (`T1–T8`):** `Four-Channel 文` (`1,644` chars, `1,891` UTF-8 bytes, `516` est. tokens) vs `Native EN Lean 4` (`2,441` chars, `2,562` bytes, `555` est. tokens) vs `Pure Hanzi` (`713` chars, `2,139` bytes, `783` est. tokens). `文` compresses source characters by **`32.7%` (`0.673x`)** and UTF-8 bytes by **`26.2%` (`0.738x`)**, while `Pure Hanzi` inflates BPE tokens by **`+41.1%`** (`1.411x`).
- **Accuracy, Stratum Precision & Primer Effect (`3/3` live local model families: `gemini-4-neon` `7` runs + `gpt-6.2-astra-medium` `4` runs + `claude-opus-5-5-medium` `4` runs = `15` total):**
  - **`gemini-4-neon` (`medium` & `low`, `7` runs):** Saturated at `8/8` (`100%`) across all 3 arms (`0%` Primer delta); `four_channel_wen` achieved **`8/8` stratum hits** (`7/8` on `native_en_lean`, `7/8` `low` / `8/8` `medium` on `pure_hanzi`) and `8/8` pinpoint keywords (`6/8` `low` / `7/8` `medium` on `pure_hanzi`).
  - **`gpt-6.2-astra-medium` (`4` zero-filesystem `--fresh --clean --sandboxed` runs, `0 cmds`):**
    - `four_channel_wen` (`cold_read_no_primer`): **`7/8` (`87.5%`, `12.5%` error)**, `6/6` defects, `1/2` FP (`T8`), `0/6` FN, `7/8` keywords, **`8/8` stratum hits**, `18,681` / `965` (`268` reasoning) tokens, `29.0s`.
    - `native_en_lean` (`cold_read_no_primer`): `6/8` (`75.0%`, `25.0%` error), `5/6` defects, `1/2` FP (`T8`), `1/6` FN (`T1`), `4/8` keywords, `7/8` stratum hits, `18,767` / `1,026` (`355` reasoning) tokens, `32.0s`.
    - `pure_hanzi` (`cold_read_no_primer`): `6/8` (`75.0%`, `25.0%` error), `5/6` defects, `1/2` FP (`T6`), `1/6` FN (`T1`), `5/8` keywords, `7/8` stratum hits, `18,527` / `967` (`316` reasoning) tokens, `31.0s`.
    - `four_channel_wen` (`with_primer_v1`): **`8/8` (`100.0%`, `0.0%` error)**, `6/6` defects, **`0/2` FP**, `0/6` FN, `7/8` keywords, **`8/8` stratum hits**, `20,542` / **`673` (`17` reasoning)** tokens, **`20.0s`** (`-12.5%` error, `-30.3%` output tokens, `-31.0%` latency vs cold `four_channel_wen`).
  - **`claude-opus-5-5-medium` (`4` zero-filesystem `--tools "" --no-session-persistence` runs):**
    - `four_channel_wen` (`cold_read_no_primer`): `6/8` (`75.0%`, `25.0%` error), `5/6` defects, `1/2` FP (`T8`), `1/6` FN (`T1`), `6/8` keywords, **`8/8` stratum hits**, `8,024` / `2,236` (`1,174` thinking) tokens, `22.02s`.
    - `native_en_lean` (`cold_read_no_primer`): `7/8` (`87.5%`, `12.5%` error), `5/6` defects, `0/2` FP, `1/6` FN (`T1`), `6/8` keywords, `6/8` stratum hits, `8,196` / `2,395` (`1,223` thinking) tokens, `23.51s`.
    - `pure_hanzi` (`cold_read_no_primer`): **`8/8` (`100.0%`, `0.0%` error)**, `6/6` defects, `0/2` FP, `0/6` FN, `7/8` keywords, `7/8` stratum hits, `7,628` / `1,831` (`855` thinking) tokens, `18.52s`.
    - `four_channel_wen` (`with_primer_v1`): **`8/8` (`100.0%`, `0.0%` error)**, `6/6` defects, **`0/2` FP**, `0/6` FN, `7/8` keywords, `7/8` stratum hits, `10,791` / `2,518` (`1,363` thinking) tokens, `23.87s` (**`-25.0%` error** vs cold `four_channel_wen`, resolving both `T1` and `T8`).
- **Honest Negative Metrics from `(3.3)`:**
  1. **Cold-read `文` trailed `pure_hanzi` and `native_en_lean` on Claude Opus without `Primer v1`:** On `claude-opus-5-5-medium`, cold `four_channel_wen` scored `6/8` (`25.0%` error: `T1` FN + `T8` FP) vs `native_en_lean` (`7/8`) and `pure_hanzi` (`8/8`); `Primer v1` closed the entire gap (`8/8`).
  2. **Cold-read false positive on `T8` without `Primer v1` (`gpt-6.2-astra-medium` & `claude-opus-5-5-medium`):** Both Codex (`7/8`) and Claude Opus (`6/8`) misclassified positive control `T8` (`val_obj : [S1]` + `[S2@V_eco]`) as `MISSING_PREMISE` (`1/2` FP) until `Primer v1` (`PR5`) was supplied (`8/8` across all `3/3` families).
  3. **Model-dependent output/thinking token trade-off:** On `gemini-4-neon`, reading `文` consumed **more** output tokens (`+8.3%`–`+10.6%`: `4,435` medium / `2,939` low; `4,731` with Primer) than `native_en_lean` (`4,011` / `2,714`). On `claude-opus-5-5-medium`, cold `文` used slightly fewer output tokens than `native_en_lean` (`2,236` vs `2,395`), `pure_hanzi` used the fewest (`1,831`), and `文 + Primer v1` used the most (`2,518`, `1,363` thinking). Only `gpt-6.2-astra-medium` reduced output tokens under `Primer v1` (`965` → `673`, `17` reasoning).
  4. **Modest BPE token savings on formula-heavy specs:** Only **`7.0%`** (`0.930x`) estimated BPE input token reduction vs `native_en_lean`.
  5. **Human cold-read timing/error rates pending:** All `3/3` local LLM families are measured (`15` runs total), while human cold-read timing/error rates remain unmeasured until [`HUMAN-BLIND-PACKET.md`](../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) is run.

---

## 2. Why This Evidence Resolves Phase 4A vs Phase 4B as a Two-Stage Trajectory

The Phase 1–3 measurements falsify two naive extremes:
1. **Why staying Python + host-CLI only is insufficient long-term:** Target B runs in `<5 ms`, and `0`-axiom `Fin n` Lean witnesses verify in `~0.4–1.2s`, **but** running `lake env lean` requires a multi-gigabyte native Lean 4 toolchain (`34.1 GiB` host swap pressure under concurrent builds), cannot run in a browser, and loses interactive responsiveness whenever external SMT binaries (`z3`/`cvc5`) are absent (`|S| ≥ 4` general bounded search).
2. **Why abandoning Lean 4 / building a standalone non-Lean kernel from scratch in one leap is wrong:** Mathlib periphery proofs (`OperationalSpace`, `UmegakiDPI`, `SymbolicFlow`) take `~25s` per test on native Lean 4 and sit atop `27,874` core theorems (`39,704` declarations). Re-implementing Mathlib in WASM would sacrifice international formal credibility (`公`) and bloat browser memory.

Therefore, per Ren's 3 December cross-session supplement (`CROSS-SESSION-ARCHITECTURE-SUPPLEMENT-v1.md`), Phase 4 decomposes cleanly into **Stage -1 (complete/converging)** → **Phase 4A (Rust Micro-Kernel + WASM)** → **Phase 4B (Demand-Driven Self-Hosting + Dual Independent Referees)**:

### Stage -1 — Unified `PRC1 + PRC2` Reference Oracle (Current Frozen Foundation)
- **Role:** Python + Lean 4 canonical Role-Typed IR reference specification and differential test oracle (`G01–G20` + `H01–H05` + `P3F01–P3F05` + `PRC2` `F1–F8`), maintaining the `3`-way commutative invariant across `Four-Channel 文 ⇄ Chinese Native Skeleton ⇄ EN ASCII`.
- **Hooks Already Landed in `PRC1`:**
  - **`execution_class` (`wasm_pure` vs `host_lean_only`):** Live in `prc_surface.py`, `prc_ir.py`, `target_a.py`, and `prc_import_manifest.json` (`11` `wasm_pure` core entries vs `3` `host_lean_only` Mathlib periphery entries), enforcing no silent downgrade of `host_lean_only` dependencies to `wasm_pure`.
  - **`ir_slot_ext` (`型` / `函` Hook):** Live in `prc_ir.py` and `prc_surface.py`, reserving schema-safe slots for inductive ADTs (`型`) and total/`partial` pure functions (`函`) so Phase 4B self-hosting can represent `AST / Combinator / RoleSlot / Lexer / WasmEmitter` without rewriting the IR schema.
  - **Target C (`B7`) RLHF Observables Contract:** Documented in `HUMAN-AB-BLIND-PROTOCOL.md` linking `FB4`'s 4 non-oracle trust-reserve observables (`canaryDisagreement`, `witnessDivergence`, `auditLoad`, `writeCoupling`) onto `映[obs] : S → Obs` for post-`HC-TRAIN-7` wiring.

### Phase 4A — Rust Micro-Kernel (`<150 KB wasm32`) + Stage 0 Compiler + Pure-Rust SAT (Recommended Immediately Next)
- **Architecture:**
  1. **Independent Rust Micro-Kernel (`<150 KB` compiled `wasm32-unknown-unknown`):** ~`1,500–2,500` lines of `#![no_std]`/minimal Rust implementing the permanent **non-self-hosted** finite refutation checker, `[S1]/[S2]/[S2@V]/[S3]/[U]` taint & Firewall 1/2 enforcer, and `Fin n` proof-term verifier; boots in `<20 ms` inside a browser Web Worker.
  2. **Rust → `wasm32` Stage 0 Compiler & Pure-Rust SAT Target B Solver:** Replaces Python's `target_b.py` + absent `z3`/`cvc5` subprocess dependency with an embedded pure-Rust CDCL SAT solver inside `wasm32`, delivering sub-millisecond `|S| ≥ 4` bounded refutation and `0`-axiom Lean `Fin n` witness emission offline in the browser, differential-tested **100%** against Stage -1 JSON oracles.
  3. **Thin TypeScript Browser UI Shell:** Editor, 4-channel / Chinese-native input aliases, InfoView diagnostics (`line:col`), and counterexample/SCC graph visualizer — **zero** core semantics, type rules, or floating-point math in JS/TS (exact integer / rational `Fraction` arithmetic stays inside Rust/WASM).
  4. **Repository Placement:** Sibling directory (`daoli-wasm/` or `compiler/`) reserved cleanly alongside `SH1` Window B's `daoli/` promotion without a second migration.

### Phase 4B — Demand-Driven 5-Primitive Dependent Micro-Kernel + Self-Hosted `文` → `wasm32` + Dual Referees
- **Architecture (Conditional on 4A):**
  1. **5-Primitive Dependent Micro-Kernel:** Minimal trusted core supporting `Π/λ`, inductive `型`, universes, total/`partial` termination discipline, and native `[S1]/[S2]/[S2@V]/[S3]/[U]` taint typing.
  2. **Self-Hosted `文` Compiler Emitting `pure wasm32` + Lean 4 Certificates:** Compiler frontend, IR lowering, and WASM emitter written in `文` itself, achieving bit-exact fixed-point self-compilation (`sha256(stage1.wasm) == sha256(stage2.wasm)`) inside a browser Web Worker **AND** exporting `0`-axiom Lean 4 proof terms against `CompilerTarget.lean`.
  3. **Permanent Dual Independent Referees (`«自指无全言»` / Trusting Trust):** Self-hosting never certifies its own soundness. Both the non-self-hosted **Rust Micro-Kernel (`wasm32`)** and external **Lean 4 kernel (`公`)** remain permanent independent referees; heavy Mathlib proofs (`OperationalSpace`, `UmegakiDPI`, `SymbolicFlow`, `~25s` elaboration) remain **`host_lean_only`**.

---

## 3. Go / No-Go Criteria

### Gate 1: Stage -1 → Phase 4A (`GO` Recommended Now)
**Go Criteria (ALL met or scheduled at `HC-TRAIN-6B` freeze):**
1. Stage -1 unified `PRC1 + PRC2` oracle passes 100% of `G01–G20` (`50`), `H01–H05` (`10`), `P3F01–P3F05` (`7`), `PRC2` `F1–F8`, `3`-way `文 ⇄ 中文骨架 ⇄ EN ASCII` α-equivalence, and `tools/research/gate.py` (`TEST_INFRA`/E2E Tiers 1–4). *(Current `PRC1` status: `17/17` blind, `426` runtime tests, `20/20` compiler runtime tests, `3/3` manifest sync.)*
2. All Stage -1 golden/blind JSON cases tag `execution_class ∈ {"wasm_pure", "host_lean_only"}` cleanly. *(Live in `prc_import_manifest.json` & `prc_surface.py`.)*
3. **4A Exit / Acceptance Bar:** Rust micro-kernel binary `<150 KB` `.wasm`, Web Worker cold boot `<20 ms`, `100%` differential verdict/witness parity against Stage -1 JSON oracles (`0` mismatches), embedded pure-Rust SAT solves `G19.b` (`|S|=4`) & `|S| ≥ 4` benchmarks without external `z3`/`cvc5`, and `0`-axiom Lean `Fin n` exports still check cleanly in `lake env lean -DwarningAsError=true`.

### Gate 2: Phase 4A → Phase 4B (`CONDITIONAL GO` / Do Not Start Early)
**Proceed to Phase 4B ONLY IF ALL 4 hold:**
1. Phase 4A Rust/WASM differential parity hits `100%` across the full Stage -1 oracle + `FB4` Target C trace monitors (`canaryDisagreement`, `witnessDivergence`, `auditLoad`, `writeCoupling`) with zero browser JS/TS semantic leakage.
2. Human A/B evaluation ([`HUMAN-AB-BLIND-PROTOCOL.md`](../experiments/prc-phase3-eval/HUMAN-AB-BLIND-PROTOCOL.md)) + `3/3` multi-LLM coverage (`gemini-4-neon`, `gpt-6.2-astra`, `claude-opus-5-5` complete; human trials next) confirms `Form X` onboarding `≤ 15 min`, zero `T6`/`T8` false-positive regression vs `Form Y`, and acceptable reader friction (`≥ Form Y` clarity).
3. Concrete need established for user-authored inductive types (`型`) and total/`partial` combinators (`函`) inside browser sessions beyond what `CompilerTarget.lean` + 4A SAT handles.
4. **No-Go Trigger for 4B:** If human cold-read onboarding fails `≤ 15 min` or causes `> Form Y` error rates without `Primer v1`, OR if Stage 0 Rust + Lean 4 export already covers 100% of research workflows without needing in-language compiler self-hosting, **halt at Phase 4A** (permanent Rust/WASM frontend + Lean 4 referee) rather than adding self-hosting complexity.

---

## 4. Honest Limitations & Open Risks

1. **Cold-read learning curve & human validation pending:** While `gemini-4-neon` saturated at `8/8`, `gpt-6.2-astra-medium` (`7/8` → `8/8`) and `claude-opus-5-5-medium` (`6/8` → `8/8`) both showed real cold-read errors (`T8` FP on both, plus `T1` FN on Claude Opus) without `Primer v1`, proving `Primer v1` is essential for cold onboarding. Human cold-read error rates, `Primer v1` `<15 min` onboarding time, and qualitative readability remain unmeasured until Ren/human readers complete [`HUMAN-BLIND-PACKET.md`](../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md).
2. **Model-dependent LLM thinking-token trade-off:** Although `文` shrinks input source characters by `32.7%`, `gemini-4-neon` used `+8.3%`–`+10.6%` more output/thinking tokens decoding compact Unicode glyphs than reading verbose English Lean 4, and `claude-opus-5-5-medium` used slightly more output tokens under `文 + Primer v1` (`2,518` vs `2,395` EN / `1,831` pure Hanzi), whereas `gpt-6.2-astra-medium` used fewer output tokens (`965` vs `1,026` cold; `673` with `Primer v1`).
3. **Host-only Mathlib latency (`~25s`/module) & swap ceiling (`34.1 GiB`):** Browser WASM solves `wasm_pure` (`Fin n`, Firewall 1/2, Target B/C) instantaneously, but `host_lean_only` Mathlib proofs will remain server/local-CLI bound.
4. **External SMT baselines absent locally:** All `3/3` local LLM families (`gemini-4-neon`, `gpt-6.2-astra`, `claude-opus-5-5`) completed all blind eval arms (`15` runs), while `0/3` local SMT binaries (`z3`/`cvc5`/`yices-smt2`) were active during evaluation; Phase 4A's embedded pure-Rust SAT directly eliminates the external SMT installation dependency.
