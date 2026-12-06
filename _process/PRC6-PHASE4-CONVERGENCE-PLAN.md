# Phase 4 Convergence Plan (`PRC6`): Unified `文` 1.0, Single-Track WASM CLI & Offline Browser IDE

> **历史阶段计划/快照（非现行指令，2026-12-06 标注）：** 本文件保留作过程溯源与历史链接锚点，不代表当前方向或活跃约束。现行原则、方向与实时任务请看 [`AGENTS.md`](../AGENTS.md)、[`DIRECTION.md`](DIRECTION.md) 与 [协同看板](BECOMING-WORKBOARD.md)。

> **Board Row:** [`PRC6`](BECOMING-WORKBOARD.md) (`order: 171`, branched post-`HC-TRAIN-22` `main @ 948864b323`).  
> **Verbatim Authorization:** [`2026-12-05-phase4-unified-wen-convergence.md`](../sources/15-codex-theory-conversations/2026-12-05-phase4-unified-wen-convergence.md).  
> **Anti-Duplication Principle (`AGENTS.md` Rule 4):** Build **zero** new parallel engine islands. Converge what already landed (`PRC1–5`, `daoli-wasm` 12 crates, `wen-compiler`, `CGG5`, `SK1`, `CP1`) into **one coherent language, one CLI track, and one offline browser IDE**.

---

## 1. Ground-Truth Scope & Coordination Boundaries

- **Already Landed on `main` (reused, never duplicated):**
  - `612` closure (`590` core `0`-ax), `97/97` periphery, frozen [`CompilerTarget.lean`](../experiments/integrated-correction/general-framework/generative-basis/lean/compiler-target/CompilerTarget.lean) (`0` ax).
  - Promoted top-level [`daoli/`](../daoli/) package (`PRC1 M4` + `PRC2` + `PRC3` + `CGG5`) & thin [`tools/daoli.py`](../tools/daoli.py) shim (`HC-TRAIN-22`).
  - [`daoli-wasm/`](../daoli-wasm/README.md) (`12` `#![no_std]` zero-float zero-WASI Rust/WASM crates: `daoli-kernel`, `daoli-core`, `daoli-stage0`, `daoli-elab`, `daoli-smt`, `daoli-cgg`), self-hosted [`wen-compiler/`](../daoli-wasm/wen-compiler/syntax.wen), [`STEP6B.md`](../daoli-wasm/STEP6B.md) compiler proofs, [`bridge/`](../daoli-wasm/bridge/FRONTDOOR.md), and [`web/`](../daoli-wasm/web/README.md).
- **Strict Disjointness Boundaries (`CC1` Ruling):**
  - **Zero edits** to `experiments/formal-chinese-contract/`, `tools/research/daoli_glyph_dag.py`, or `daoli-glyph-dag.json` until Wave D `NDB1` lands on `main`.
  - **Zero TCB expansion** in frozen `daoli-kernel` (`152 KB` `Daoli-μCIC` dual referee).
  - **Zero heavy Mathlib/Lean builds** (`CARGO_BUILD_JOBS=2`, Rust/WASM/Node 23/Python `-B -O` only; strictly local per Rule 7).

---

## 2. Unified `文` 1.0 Lexical & Keyword Standard (`CP1` `FiberContextDisjoint`-Verified)

1. **Unified Comments Across All Parsers (`prc_surface.py`, `daoli-stage0`, `daoli-elab`, `wen-compiler`):** Accept `--`, `//`, `#` line comments and `/* ... */` block comments uniformly.
2. **Disjoint Top-Level Declaration Glyphs ($H(M \mid S, C) = 0$, zero stratum cross-contamination):**
   - **Register 1 Formal Specs (`S1`):** `域` (`domain`), `系` (`sys`), `尺` (`scale`), `耦` (`couple`), `映` (`map`), `律` (`theorem`/`law`, supporting both declarative `前[H] ⊩ C` and tactic body `:= 证 { ... }`), `锚` (`lean_anchor`).
   - **Register 1 Constructive Data & Computation:** `型` (`inductive`, accepted alongside `归纳` in `daoli-elab`), `函` (`fn`/`def`, accepted both top-level and as lambda across `daoli-stage0`, `wen-compiler`, and `daoli-elab`).
   - **Register 2 Empirical Checks (`S2` / `S2@V`):** `测` (`check`), `监` (`monitor`), `行` (`run`), `几[C]` (`threshold[C]`).
   - **Register 3 Normative Offers (`S3`, schema-banned `lean_anchors == []`):** `愿` (`offer`).
   - **Hermeneutic Layer (`U`, non-importable by `S1/S2`):** `读` (`reading`, `正读`/`竞读`).
   - **Module Prelude:** `序` (`prelude`).
3. **Unified Terms & Tactics:**
   - Terms: `令` (`let`), `若` (`if` — both `若(c, t, e)` and `若 c 则 t 否 e`), `配` (`match`), `返` (`return`), `前[H] ⊩ C` (`pre[H] |- C`), `∀`/`凡`, `∃`/`存`.
   - Tactics (`证 { ... }` / `by { ... }`): canonical 1-char Wen tactics `引` (`intro`), `施` (`apply` — canonical printer output, deprecating `用` to parse-only alias to avoid collision with 2D Skeleton Register 2 `用`), `确`/`正` (`exact`), `分` (`cases`), `归` (`induction`), `自反` (`rfl`), `决` (`decide`), `改写` (`rw`), `合一` (`unify`).
   - Automated `CP1` `FiberContextDisjoint` unit test enforces uniqueness per syntactic fiber (`DeclHead | ExprHead | TacticHead | RegisterTag`) and marks unknown symbols `unmapped_yet` per Rule 2.

---

## 3. Milestones & Acceptance Gates

- **M4.1 — Post-`HC-TRAIN-22` WASM Parity & Single-Track `daoli` CLI:**
  - Build all 6 `.wasm` binaries + `wen-stage2.wasm` (`0` imports) and pass `daoli-wasm/tests/run_all.mjs --tier inner`.
  - Sync `PRC1 M4` (`bc6a75d89a`) fixes into `daoli-core` (`100%` differential parity across `G01–G20`, `H01–H05`, `P3F01–P3F05`, `PRC2`, `PRC3`, `FB4`, `test_prc_tier5_adversarial`).
  - Wire `--backend {python,wasm,both}` on `daoli refute/run/monitor/compile/parse/roundtrip` plus first-class `daoli prove`, `daoli smt`, and `daoli wasm-exec`.
- **M4.2 — Unified `文` 1.0 Front-End & Self-Hosting Closure:**
  - Unify lexer/keywords across `daoli-elab`, `daoli-stage0`, `wen-compiler`, and `daoli/prc_surface.py`.
  - Build unified multi-section `.wen` driver (`daoli/unified_wen.py` + `daoli wen` CLI) routing spec/exec/proof sections with global Firewall 1/2 taint enforcement and `文 ⇄ 中文骨架 ⇄ EN ASCII` round-trip.
  - Promote `Acc.rec` (recursive callback) & `Shared DAG` (`promote`) into `wen-compiler/` while maintaining byte-exact `sha256(stage2.wasm) == sha256(stage3.wasm)` (`0` imports) and all `STEP6B` compiler proofs.
- **M4.3 — Offline Browser "Seeing the Way" IDE v1 (`daoli-wasm/web/`):**
  - Copy all 6 `.wasm` binaries + `wen-stage2.wasm` into `web/dist/` (`0` imports).
  - Upgrade `web/` (zero-npm local ES module Web Worker) with unified `文` 1.0 editor, live tri-surface toggle, `Primer v1` card, `daoli-elab` goal InfoView + `daoli-kernel` DCERT badge, `daoli-smt`/hidden-premise audit, SVG counterexample/SCC/Ville visualizations, and 1-click `.lean`/`.dcert`/`.wasm` downloads + headless worker E2E tests.
  - Independent Claude `--model opus --effort high` adversarial review, full test & `gate.py` verification, pin `refs/salvage/prc6-phase4-convergence-20261205`, enqueue via `HC1`.
