# `wen/` — Native Living「文」Stack (`daoli-wen-ti` · `daoli-wen-li` · `.gwen` · `daoli-wen-dong` · `daoli-wen-referee`)

> **Status**: Converged around a **single live native kernel** for authoring and type-checking (`.gwen` / `.wenz` on `daoli-wen-ti` + `daoli-wen-li`), while `mirror/wen4_bridge.py`'s dual-engine cross-check (and `workbench.html` View 3 `隔`) still runs `daoli-verdict-wasm` (Lock A) and `daoli-seed-wasm` (pre-native Lock B). `.gwen` (General Wen via `daoli-wen-skin::classical::general`) is the live authoring surface; `.wenz` (`wen/wen-native/00..04*.wenz`) serves both as the frozen foundation library embedded via `include_str!` in [`library.rs`](crates/daoli-wen-skin/src/classical/general/library.rs) (`NATIVE_LIBRARY`, imported by `.gwen` via `引`) and as the canonical interchange / compatibility IR (no new manual `.wenz` corpora). Legacy Wen 4.0, v1, Wen 3.0, sidecar facilities, and archived generations live in a separate section below.
> - **Single Live Kernel**: [`crates/daoli-wen-ti`](crates/daoli-wen-ti/src/lib.rs) (logic-blind, content-addressed `FaceId` / `RootId` membrane, 4-bit orthogonal wall lattice `理 0x00 / 验 0x01 / 愿 0x02 / 闻 0x04 / 运 0x08`) + [`crates/daoli-wen-li`](crates/daoli-wen-li/src/lib.rs) (`#![no_std]`, `#![forbid(unsafe_code)]`, zero-float dependent type checker `Xing` with `β + ζ + δ + ι + Π-η` conversion via NbE).
> - **Authoring Surface & IR**: `.gwen` (General Wen, `21` live examples under [`examples/general/`](examples/general/), including `6` consolidated canons under `canon/` and [`elegant_showcase.gwen`](examples/general/elegant_showcase.gwen)) compiles through `daoli-wen-skin::classical::general` with `记法` / `句曰` / `定读` / `问读` / `推曰`, implicit binders (`{...}`), bidirectional Miller pattern unification (`unify.rs`), single-step equational rewrite & predicate transport sugar (`rewrite.rs`), implicit-aware readable printing (`printer.rs`), transitive `Posited` rejection, and dual-edition `Skin::Zh` / `Skin::En` empty-store readback verification. `.wenz` (`5` files / `31` admitted units / `1,097` items / `541` laws / `539` pure laws under [`wen-native/`](wen-native/00_c0_bootstrap.wenz)) is both the frozen foundation library embedded via `include_str!` in [`library.rs`](crates/daoli-wen-skin/src/classical/general/library.rs) for `.gwen`'s `引` and the canonical interchange / compatibility IR (no new manual `.wenz` corpora).
> - **Understand, Dual-Key Check & Dynamic Heart**: [`crates/daoli-wen-dong`](crates/daoli-wen-dong/src/lib.rs) (`telescope` / `usage` / `shift` / `ablate` / `recognize` / `situation` / `speak` / `probe_split` + `wen_dong_shuo` CLI, Wave 7 docs: [`DONG-AND-SHUO-ENGINE.zh.md`](../docs/design/wen-unification/DONG-AND-SHUO-ENGINE.zh.md), backed by Rank-0 `#[]` [`BeliefFilter.lean`](../formal/Dao/Core/Kernel/BeliefFilter.lean)), [`crates/daoli-wen-referee`](crates/daoli-wen-referee/src/lib.rs) (dual-key check against `daoli-kernel-v2` + zero-axiom `Init`-only Lean 4 export: `30` native bridges in [`bridges/`](bridges/README.md) + `59` general bridges in [`bridges/general/`](bridges/general/general_bridges_ledger.json)), [`crates/daoli-wen-m0`](crates/daoli-wen-m0/src/lib.rs) (dynamic heart CLI supporting both `--gwen` and `--wenz`), [`crates/daoli-wen-native-wasm`](crates/daoli-wen-native-wasm/src/lib.rs) (zero-import, zero-float 3-function WASM ABI, Ops `0..4` including Op 4 `gwen_source`), and [`web/workbench.html`](web/workbench.html) (Unified Offline 4-View Workbench: `文` / `懂` / `隔` / `镜`).
> - **Two Permanent Firewalls**: `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) · `独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`).
> - **Which spec to read**: [`WEN-CORE-SPEC-V1`](../docs/design/wen-unification/WEN-CORE-SPEC-V1.zh.md) describes the core as implemented now: the Level-0 kernel, the `.gwen`/`.wenz` boundary, and what is still open. [`ONE-WEN`](../docs/design/wen-unification/ONE-WEN.zh.md) is a design for the whole, not the aim itself (for that, see [below](#aim)): a research draft, implemented only in part (parts of its §5–§6 are built in [`DONG-AND-SHUO-ENGINE`](../docs/design/wen-unification/DONG-AND-SHUO-ENGINE.zh.md)). [`KERNEL-0`](../docs/design/wen-unification/KERNEL-0.zh.md) is a design whose work is paused. For earlier generations, see [`DESIGN.md`](DESIGN.md) and [`WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md`](WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) (Wen 3.0).

---

<a id="aim"></a>
## 目标 · Aim

Ren，2026-12-24（前一段节录）：

> ……从这个角度上来讲，我们不能说我们在还原文言文，我们在做一个可以把文言文，和现代中文，或者说在某些情景下英文和数学的读者可以直接读懂的这样的一个纯粹的一种 dynamics 的这样的表达的可编程的语言，或者说它就是对于道理、因果、情景的一套完整表达和变化的 dynamics 的这样的一套系统。

> 但是这不是文的唯一目标，文可以“描述万物”，才是目标，要有这个开放性，文以后也可以像lean一样使用，或者作为一种独特的文言文使用，甚至自己编译自己

我们这样理解（AI 起草，Ren 看过后同意）：《文》要能描述万物，并一直开放。它可以写清处境、因果和变化，可以像 Lean 那样证明，可以成为一种独特的文言，将来也可以自己编译自己。这些都不是它唯一的用途。新的领域和说法，应当能由使用者用《文》自己加进来。能描述，不等于说得对。

**今天还做不到的：**

- 直接读平常的文言、白话或英文。能读的是固定的语法，加上使用者自己登记的句子模板（句式，`句曰`）。
- 一句话有几种读法时，把读法全部列出来。现在多于一种就拒收，通常写出其中两种（只因算符先后未定，或不知一段止于何处时，只说缘由）；只有一串算符的各种加括号法，能用 `问读` 列全。
- 按意思分辨读法。读法按[核心规范](../docs/design/wen-unification/WEN-CORE-SPEC-V1.zh.md)第 4 节写明的语法来数，多于一种就拒收；它不管哪一种更通情理。
- 用读者的语言，把一句话的意思用平常的句子说回去。现在能印出中英两种核对稿，不是平常的句子。
- 让使用者自己加的句式带出新的名字。「对每个 x」（写作 `凡` 或 `∀`）是内置的，使用者还不能自己加这样的句式。
- 自己编译自己。已存档的 [Wen 3](history/wen3-archive/) 和 [Wen 4.0](history/wen4-archive/README.md) 都曾逐比特重建自己的编译器，但 Wen 4.0 的源文件里有句子被悄悄丢掉：逐比特相同，不等于意思没丢。

*In English:* Wen is meant to describe anything, and to stay open. Writing situations, causes and change is one use; proving as in Lean, a literary Chinese of its own, and one day compiling itself are others. None is the only one. Being able to describe something does not make it true. Not yet possible: reading ordinary prose, listing every reading of a sentence (only the bracketings of an operator chain can be listed, with `问读`), saying a meaning back in plain words, user patterns that introduce a name, choosing a reading by its sense (readings are counted by the grammar of section 4 of the core spec, and a sentence with more than one is refused), and compiling itself.

---

## Live Native Stack Architecture

| Component | Path & Entry Point | Role & Verified Scope |
|---|---|---|
| **Membrane (`体`)** | [`crates/daoli-wen-ti/`](crates/daoli-wen-ti/src/lib.rs) ([`wall.rs`](crates/daoli-wen-ti/src/wall.rs)) | Logic-blind, string-free, content-addressed unit store (`FaceId` / `RootId` two-band SHA-256 DAG). 4-bit monotone orthogonal wall lattice: `LI` (`理 = 0x00`), `YAN` (`验 = 1 << 0`), `YUAN` (`愿 = 1 << 1`), `WEN` (`闻 = 1 << 2`), `YUN` (`运 = 1 << 3`). Scoped rehearsal overlay (`Store::lin`) and bitwise `Store::replay`. |
| **Judgment Law (`理`)** | [`crates/daoli-wen-li/`](crates/daoli-wen-li/src/lib.rs) | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-float dependent type checker `Xing` (`Sort` with `imax` / impredicative `Prop`, `Pi`/`Lam`/`App`/`Let`, strictly positive `Ind`/`Rec`, `YUN`-walled `Fix`). Exact `β + ζ + δ + ι + Π-η` conversion via NbE, fuel- and depth-bounded. |
| **Authoring Surface (`.gwen`) & Foundation/IR (`.wenz`)** | [`crates/daoli-wen-skin/`](crates/daoli-wen-skin/src/lib.rs) (`classical::general`) · [`examples/general/`](examples/general/) · [`library/`](library/README.md) · [`wen-native/`](wen-native/00_c0_bootstrap.wenz) | `.gwen` is the primary authoring surface (`21` live files under `examples/general/`, incl. `6` consolidated canons in `canon/` and [`elegant_showcase.gwen`](examples/general/elegant_showcase.gwen); `31` `篇`/`续篇` units, `416` `律曰` declarations; note `elegant_showcase.gwen` intentionally re-presents `6` `FiniteLog` names from `finite_log_readable.gwen`), supporting `记法`, `句曰`, `定读`, `问读`, `推曰`, `设`/`改`/`例曰` (what a chapter states once is carried on by name and refused where it could be taken two ways, [core spec §4.1](../docs/design/wen-unification/WEN-CORE-SPEC-V1.zh.md)), implicit binders (`{...}`) with `Sem`-backed omission, elaborator-side metavariables & bidirectional Miller pattern unification ([`unify.rs`](crates/daoli-wen-skin/src/classical/general/unify.rs) — `Tm`/`Level` carry no `Meta`, unsolved metas fail closed with `E-GEN-UNSOLVED-META` and ambiguities with `E-GEN-AMBIGUOUS`), strict + fluent single-step equational rewrite & predicate transport sugar ([`rewrite.rs`](crates/daoli-wen-skin/src/classical/general/rewrite.rs) — Rule A1 refusal `E-GEN-REWRITE-AMBIGUOUS`, single-constructor `成(...)`/`⟨...⟩` sugar), implicit-aware readable printing ([`printer.rs`](crates/daoli-wen-skin/src/classical/general/printer.rs), `render_chapter_readable`), bundle G2 implicit-mask / import-order drift checks ([`bundle.rs`](crates/daoli-wen-skin/src/classical/general/bundle.rs)), transitive `Posited` rejection, and dual-edition `Skin::Zh`/`Skin::En` empty-store `FaceId`/`RootId` equality. Covered by [`general_elegance.rs`](crates/daoli-wen-skin/tests/general_elegance.rs) (`13` tests), [`general_elegance_wasm.rs`](crates/daoli-wen-native-wasm/tests/general_elegance_wasm.rs) (`8` tests over `OP_COMPILE_GENERAL` / `OP_COMPARE_BUNDLES` / `OP_DONG_ASK_RECHECK`), and `dong_shuo_e2e.rs` (`dong_over_elegant_showcase_gwen_recheck_and_readable`). `.wenz` (`5` files, `31` admitted units, `1,097` items, `541` laws, `539` pure laws per [`spec/native_port_ledger.json`](spec/native_port_ledger.json)) is both the frozen foundation library embedded via `include_str!` in [`library.rs`](crates/daoli-wen-skin/src/classical/general/library.rs) for `.gwen`'s `引` and the canonical interchange / compatibility IR; no new manual `.wenz` corpora are added. |
| **Understand & Shift (`懂` / `说`)** | [`crates/daoli-wen-dong/`](crates/daoli-wen-dong/src/lib.rs) · [`examples/wen_dong_shuo.rs`](crates/daoli-wen-dong/examples/wen_dong_shuo.rs) · [`DONG-AND-SHUO-ENGINE.zh.md`](../docs/design/wen-unification/DONG-AND-SHUO-ENGINE.zh.md) | Derives `telescope`, `usage`, `shift` (incl. `ShiftOptions::inline_interior`), `ablate` (`plan_ablation` / `ablate_all_entries` / `certify_ablation_bei`), `recognize`, `situation`, `proofs`, `speak`, and `probe_split` (`certify_fiber_split_que` / `extract_coarsest_probe` / `compare_history_vs_memoryless` / `evaluate_deadline` / `three_layer_frontier` / `select_with_yuan_stance`) from checked terms, exposed via the `wen_dong_shuo` CLI (`dong` / `shuo` / `scenario`). Wave 7 adds the Rank-0 `#[]` belief-filter core [`formal/Dao/Core/Kernel/BeliefFilter.lean`](../formal/Dao/Core/Kernel/BeliefFilter.lean). Every `定`, `缺`, and `悖` answer carries a sealed `Witness` rechecked by `WenLiLaw` inside `Store::lin` (no bare booleans, no store mutation). |
| **Dual-Key Referee & Lean Bridges (`证`)** | [`crates/daoli-wen-referee/`](crates/daoli-wen-referee/src/lib.rs) · [`bridges/`](bridges/README.md) · [`bridges/general/`](bridges/general/general_bridges_ledger.json) | Linearizes transitive import cones to `daoli-kernel-v2` (`DCERT\x02` vs face-band goal) and exports zero-axiom `import Init` Lean 4 cones. **30 native bridges** in `wen/bridges/` (`30` `.lean` files incl. `Common.lean`; `30` records in [`spec/bridges_ledger.json`](spec/bridges_ledger.json): `3` verified, `6` verified / usage differs, `19` grade-c instance, `2` grade-c weakening; `23/23` `stable_list`; `488` exported cones in `bridges/export/NativeCorpus.lean`). **59 general bridges** in `wen/bridges/general/` (`18` `.lean` bridge modules + `Common.lean`; `59` records covering `59` distinct Dao theorems in `general_bridges_ledger.json`: `55` grade-c instance both directions, `4` grade-c instance `wen_from_dao`; `449` exported cones across `34` units / `17` `.gwen` files in `bridges/general/export/GeneralCorpus.lean`, `sha256: 8786d9ff5d5e8ef6…`). |
| **Dynamic Heart CLI** | [`crates/daoli-wen-m0/`](crates/daoli-wen-m0/src/bin/wen_m0.rs) | Native dynamic and interactive heart atop `daoli-wen-ti/li/dong/skin/referee` (`check-receipt`, `ingest-draft`, `live-evolve`, `cut-gate`, `read-bools`, `ask`, `explain`, `evolve`, `workspace`, `cover-check`, `genesis-probe`), supporting both `--gwen` and `--wenz` inputs. |
| **Native WASM Host** | [`crates/daoli-wen-native-wasm/`](crates/daoli-wen-native-wasm/src/lib.rs) | `#![no_std]` `wasm32-unknown-unknown` zero-import, zero-float 3-function ABI (`daoli_alloc`, `daoli_reset`, `daoli_invoke`). Ops: `0` metadata, `1` compile `.gwen`, `2` G2 bundle compare, `3` G7 definition compare, `4` `daoli-wen-dong` ask/shift/recheck (supporting `gwen_source` alongside compatibility `wenz_source`). |
| **Unified Offline Workbench** | [`web/workbench.html`](web/workbench.html) · [`web/README.md`](web/README.md) | Primary browser entry: offline 4-view client (**文** Author & Compare, **懂** Understand & Shift, **隔** Runtime AirGap, **镜** Typed Receipt Inspector) with `.gwen` in both `文` and `懂` views, strict CSP, zero external requests, and no JS-forged verdicts. |
| **Lean Metatheory of `Xing` Models** | [`../formal/Dao/Core/WenSemantics/`](../formal/Dao/Core.lean) · [`../formal/Dao/Analysis/Logic/AczelUniverse.lean`](../formal/Dao/Analysis/Logic/AczelUniverse.lean) · [`scripts/audit_kernel0_inductive_coverage.py`](scripts/audit_kernel0_inductive_coverage.py) · [`SelfReferenceBoundary.lean`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) | **Gen-2 active `Xing` foundation on `main` (Line A)**: `#[]` zero-axiom (`Init`-only) [`XingDesc`](../formal/Dao/Core/WenSemantics/XingDesc.lean) (curried dependent inductive families `IndDesc` with parameter/index telescopes, dependent constructor fields, checked `Hidden` definitions, format-level `indDescAlwaysStrictlyPositive` / `indDescAlwaysParamUniform` / `nonUniformCtorUnrepresentable` / `negArrowCtorUnrepresentable`, and `wenCoreDescEnvWf`), [`XingDescTyping`](../formal/Dao/Core/WenSemantics/XingDescTyping.lean) (`DHasType` / `DEqTm` with typed function `η` and indexed `ι`, domain-erased `erConvChurchRosser`, structural typing metatheory, `dWallTaintMonotonic`, and `dXingSubjectReduction` under explicit `DTypeInj`), [`XingDescCheck`](../formal/Dao/Core/WenSemantics/XingDescCheck.lean) (`levelEqDecSound` / `levelLeqDecSound` and `η`-aware `dWhnfFuelSound` / `dConvFuelSound` / `dInferFuelSound` / `dCheckFuelSound`), [`AczelUniverse`](../formal/Dao/Analysis/Logic/AczelUniverse.lean) (Rank-1 standard-axiom `[propext, Classical.choice, Quot.sound]` bounded `Sort 0..3` quotiented Aczel set universe with `zMemExt`, `zPi_mem_zU`, `zBeta`, `zEta`, `zPropInd_lfp`, `zPropSubsingleton_largeElim_iota`, `zTypeInd_mem_zU`, `zTypeIndRec_iota`), and [`audit_kernel0_inductive_coverage.py`](scripts/audit_kernel0_inductive_coverage.py) (KERNEL-0 §2.3 `IndDesc` corpus coverage auditor). **Frozen Gen-1 anchor** (no new features; retained for existing bridges, 36 shared parity vectors, and `nanoda_fourth_kernel_receipt.json`): `#[]` [`XingUnifiedMeta`](../formal/Dao/Core/WenSemantics/XingUnifiedMeta.lean), [`XingConvSound`](../formal/Dao/Core/WenSemantics/XingConvSound.lean) (`uConvFuelSound`, `uConvFuelMissesEqual`), [`XingInferSound`](../formal/Dao/Core/WenSemantics/XingInferSound.lean) (`uInferFuelSound` / `uCheckSound`), and [`XingEnvBoundary`](../formal/Dao/Core/WenSemantics/XingEnvBoundary.lean) (`largeElimGateNeeded`, `ctorUniverseNeeded`, `declOrderNeeded`, ported legacy boundary witnesses/laws, plus Nederpelt's counterexample `untypedAnnotatedEtaBreaksCR` harvested from Line B). The legacy split modules (`CoreKernelMeta`, `XingDependentMeta`, `XingInductiveMeta`) remain archived verbatim at `refs/salvage/xing-legacy-meta-pre-retire-20261225`, and Line B (`XingEtaMeta` + `XingParamIndMeta`) is archived verbatim at `refs/salvage/xing-eta-paramind-line-b-20261225` (`051fc0b846`). **Honest scope**: `Dao.Analysis.Logic.XingConsistency` (bounded `Sort 0..3` relative consistency connecting `XingDesc*` to `AczelUniverse`) is **still in progress** in a separate worktree and is **not yet merged on `main`**, so relative consistency is not yet closed on `main`; strong normalization and refinement to Rust `daoli-wen-li` are not proved (only finite shared-vector/differential parity checks exist). |

---

<a id="build-workbench"></a>
## Verify the Live Native Stack

Run focused checks from the repository root (per `AGENTS.md` rule 6; full suites run on a server before a release, not on this Mac). On the shared Mac, put [`formal/scripts/in_slot.sh`](../formal/scripts/in_slot.sh) before each command so that sessions take turns:

```sh
# 1. Native kernel, skin, dong, referee, m0, and native-wasm crates
RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-ti -p daoli-wen-li -p daoli-wen-skin -p daoli-wen-dong \
  -p daoli-wen-referee -p daoli-wen-m0 -p daoli-wen-native-wasm

# 2. Build daoli-wen-native-wasm for the Unified Offline 4-View Workbench
cargo build --manifest-path wen/Cargo.toml -p daoli-wen-native-wasm \
  --release --target wasm32-unknown-unknown
cp wen/target/wasm32-unknown-unknown/release/daoli_wen_native_wasm.wasm wen/web/dist/

# 3. Verify native (30) and general (59) Lean bridges (requires Lean modules built)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridges/verify_bridges.py --check --require-fresh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridges/general/verify_general_bridges.py --check

# 4. Launch the Unified Offline 4-View Workbench locally
node --no-maglev wen/web/serve_local.mjs
# Open http://127.0.0.1:8787/workbench.html

# 5. Architecture, static links, and single-gate Wen runner
PYTHONDONTWRITEBYTECODE=1 python3 -B -O formal/scripts/check_architecture.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/scripts/cutover_verify.py --static-only
node --no-maglev wen/tests/run_wen4_all.mjs --list
```

Before a whole release (on the server, not the shared Mac), run `node --no-maglev wen/tests/run_wen4_all.mjs` once (heavy: cargo, Lean, and Node).

---

## Frozen Compatibility, Sidecar Facilities & Archived Generations

These components remain in the repository strictly for dual-referee compatibility, runtime mirror locks, static reference data, honest debt baselines, or historical provenance. **Do not extend them with new features or new manual `.wenz` / `.wen4` / `.wenc` corpora.**

| Component | Path | Status & Bounded Role |
|---|---|---|
| **Dual-referee target (`daoli-kernel-v2`)** | [`crates/daoli-kernel-v2/`](crates/daoli-kernel-v2/Cargo.toml) · [`crates/daoli-kernel-v2-wasm/`](crates/daoli-kernel-v2-wasm/Cargo.toml) | Frozen dual-referee verification target (`"DCERT\x02"` / `"DGOAL\x02"`, `0` imports, `0` floats, `HostAnalysisBridge`, `AnalogyBridge`, `export_v2_to_lean4`) consumed by `daoli-wen-referee` and `daoli-wen4-goal`. |
| **Mirror Lock A (`daoli-verdict-wasm`)** | [`crates/daoli-verdict-wasm/`](crates/daoli-verdict-wasm/src/lib.rs) | Standalone `#![no_std]` `wasm32` micro-kernel decoupled from `(C)` `daoli-wen4-exec`; powers [`../mirror/wen4_bridge.py`](../mirror/wen4_bridge.py) Lock A (`17` scalar verdict fns, `WriteClosure` / `AirGapCut`, `WireNodeCert`) and `workbench.html` View 3 (`隔`). |
| **Mirror Lock B (`daoli-seed`)** | [`crates/daoli-seed/`](crates/daoli-seed/Cargo.toml) · [`crates/daoli-seed-wasm/`](crates/daoli-seed-wasm/Cargo.toml) · [`proofs/SeedMachineSoundness.lean`](proofs/SeedMachineSoundness.lean) | Live holographic engine (`mod sealed_slab`, `FullGlyphDelta`, `PrecondNode`, `ZiRipple`, `F5`/`F7`, `I × 临`, `喻`); powers `mirror/wen4_bridge.py` Lock B (`Op 10`), `workbench.html` View 3 (`隔`), and legacy `seed_workbench.html` / `wen4_workbench.html`. `SeedMachineSoundness.lean` is its standalone `import Init` zero-axiom Lean proof (`meta1`–`meta5`, `CursorLin` hygiene; models `daoli-seed`, not `daoli-wen-li`). |
| **Compression Tree v1 (`daoli-wen-core`)** | [`crates/daoli-wen-core/`](crates/daoli-wen-core/Cargo.toml) · [`wen-core/`](wen-core/skin_map.json) | Frozen `.wenc` (`5` modules + `skin_map.json`) Core DAG elaborator, `EarnsCoalescence` MDL gate, and Lean export ([`spec/compression_tree_v1.json`](spec/compression_tree_v1.json)). |
| **Static Atlas (`wen/atlas/`)** | [`atlas/README.md`](atlas/README.md) · [`atlas/views/coverage_report.md`](atlas/views/coverage_report.md) | The generated report counts glyphs, senses, leaf Lean modules and public-name anchors. It includes quarantined modules for audit and flags retracted and narrowed claims. |
| **Older Python wrappers (`wen/bridge/`)** | [`bridge/seed_bridge.py`](bridge/seed_bridge.py) · [`bridge/wasm_backend.py`](bridge/wasm_backend.py) | Kept for replaying old results. `seed_bridge.py` calls the Seed engine and is still used by tests. `wasm_backend.py` calls the v1 modules; [below](#legacy-python) says which of them need building. Not to be confused with [`bridges/`](bridges/README.md), the live links to Lean. |
| **Wen 4.0 Remaining Goal/Test Corpus** | [`crates/daoli-wen4-goal/`](crates/daoli-wen4-goal/Cargo.toml) · [`tests/wen4_corpus/`](tests/wen4_corpus/verify_wen4_corpus.py) · [`tests/wen4_algebra_yu_corpus/`](tests/wen4_algebra_yu_corpus/verify_wen4_algebra_yu_corpus.py) · [`proofs/Wen4TraceSoundness.lean`](proofs/Wen4TraceSoundness.lean) | Frozen independent `"DGOAL\x02"` decoder (`daoli-wen4-goal`), remaining `.wen4` test fixtures (`30` corpus + `10` algebra/`喻` + `1` `lib/`), and standalone `import Init` zero-axiom trace model `Wen4TraceSoundness.lean` (models Wen 4.0 traces, not `daoli-wen-li`). Honest debt baselines remain frozen in [`spec/statement_fidelity_ledger.json`](spec/statement_fidelity_ledger.json) (`84` typed / `172` not_yet_formalised) and [`spec/exec_noop_ledger.json`](spec/exec_noop_ledger.json) (`368/4,038` dropped clauses, `482` fallback reads). |
| **`.wenv5` Surface Prototype** | [`../docs/design/nature-of-wen/exp_b/`](../docs/design/nature-of-wen/exp_b/SURFACE-SPEC.zh.md) | Design-archive Python prototype (`surface_wen.py`, `tb1_tb3_examples.wenv5`) retained for reference under [`30-wen4-vs-v5-disposition.zh.md`](../docs/design/nature-of-wen/30-wen4-vs-v5-disposition.zh.md). |
| **Frozen v1 Stack** | [`crates/daoli-kernel/`](crates/daoli-kernel/Cargo.toml) · `web/dist/daoli_kernel_wasm.wasm` | Permanent frozen v1 dual-referee anchor (`178,251 B`, `0` imports, SHA-256 locked by `cutover_verify.py`) + legacy `daoli-goal/elab/core/stage0/smt` crates. A plain `cargo build` or `cargo test` skips the ones no current tool needs; [`crates/README.md`](crates/README.md) lists every crate and who still uses it. |
| **Wen 4.0 Archive (`history/wen4-archive/`)** | [`history/wen4-archive/README.md`](history/wen4-archive/README.md) | Phase C-2 archived `(C)` `daoli-wen4-exec`, `wen4-kernel/`, `wen4-compiler/` (`refs/salvage/wen4-c2-pre-retirement-20261218`); Phase C-3 archived `daoli-wen4-elab` and `daoli-wen-port` (`refs/salvage/wen4-c3-pre-archive-20261222`); **Phase C-4** archives M3 directories `wen4-li/` (`6`), `wen4-meta/` (`6`), and `wen4-seed-spec/` (`3`) into `wen/history/wen4-archive/` (`refs/salvage/wen4-c4-m3-archive-20261222`, pinned to `ad84de7ab41e4a4c6ea7ea3ed9420604fd3f68db`). |
| **Legacy Classical Signature Skin (`daoli-wen-skin-legacy`)** | [`crates/daoli-wen-skin-legacy/`](crates/daoli-wen-skin-legacy/src/lib.rs) | Frozen compatibility crate for the bracketless classical signature skin (S0–S3), extracted from `daoli-wen-skin` (`refs/salvage/wen-skin-art-pre-archive-20261225`) with private frozen snapshots of `tm.rs` and `engine.rs`. In `[workspace].members` only (not `default-members`); runs `classical_gates` and supports `daoli-wen-dong`'s `read_ask` / `read_ask_golden`. |
| **Runtime Probes & Oracle Certifier (`daoli-wen-probe`)** | [`crates/daoli-wen-probe/`](crates/daoli-wen-probe/src/lib.rs) | Standalone `#![no_std]` + `alloc` + zero-float + `#![forbid(unsafe_code)]` crate extracted from `daoli-wen-skin`, holding `grammar_runtime`, `counterexample`, and `oracle` plus CLI examples (`wen_probe`, `wen_counterexample`, `wen_oracle_certify`). Strictly one-way dependency on `daoli-wen-skin`; `daoli-smt`/`daoli-core` live only in `[dev-dependencies]`. In `[workspace].members` only (not `default-members`). |
| **Stage-0 `art` Archive (`history/wen-skin-art-archive/`)** | [`history/wen-skin-art-archive/README.md`](history/wen-skin-art-archive/README.md) | Archived single-domain `classical/art/*` prototype (`18` src files, `ART.zh.md`, `examples/wen_art.rs`, `7` art-only tests; `refs/salvage/wen-skin-art-pre-archive-20261225`). |
| **Wen 3.0 Archive (`history/wen3-archive/`)** | [`history/wen3-archive/README.md`](history/wen3-archive/README.md) | Retired bracketed Wen 3.0 stack (`8` directories: `wen-li`, `wen-meta`, `wen-kernel`, `wen-compiler`, `wen-becoming`, `wen-ideal`, `wen-equivalence`, `wen-sitop`; `refs/salvage/wen3-pre-retirement-20261210`). |

<a id="countdown"></a>
### What counts as a step in C09?

Start with ten units, spend two while the remaining stock exceeds two, and return the number of iterations. The [source loop](tests/wen4_corpus/09_ranked_exec_promote_yong.wen4) visits 10, 8, 6, 4, 2 and returns **4**. The old certificate returned 10. Both answers satisfy the stated upper bound.

In the [legacy Wen 4.0 workbench](web/wen4_workbench.html), choose **运·算器历步**. Four subtractions and a final return take five preview ticks. The two arguments are the initial stock and the drain. The promoted example requires a positive drain. For **运·更相减损运**, the third argument is the program's own fuel. Reaching the preview budget only suspends the run.

The [Seed reader](crates/daoli-seed/src/live_engine.rs) recognizes three complete loop shapes from C07–C09, subject to document diagnostics. Op 10 reports each program's `kind`, `params` and `arity`. Reloading the source after a run resets its checkpoints. Send the exact natural arguments to Op 13 in `args`, with a separate `fuel_steps` budget. Omit `args` only to resume. Invalid arguments leave the previous session intact and return an error without a state. Op 12 replays ticks already reached. The [offline JS reader](web/wen4_execution.mjs) accepts only the original C08 and C09 examples. Unsupported edits or inconsistent replays produce no result. These previews establish no theorem about arbitrary programs.

The two ledger entries for this loop include the [second spelling](history/wen4-archive/wen4-meta/停机升格可靠.wen4#L81). The [source receiver](crates/daoli-wen4-goal/src/countdown.rs) checks the positive cost, program, rank, total function and a trace that stops exactly at the first successful test. Use `daoli_wen4_goal::verify_countdown` when replaying a promotion. The ordinary kernel can still verify the same theorem after a change to the stored recursive body alone. [The ledger test](history/wen4-archive/crates/daoli-wen4-elab/tests/fidelity_ledger.rs) requires both checks for this route. The [Lean readback](history/wen4-archive/crates/daoli-wen4-elab/tests/countdown.lean.in) takes each freshly exported theorem and proves that the loop has exactly its returned value.

The proof test and the Wasm checks belong to two archived crates, [`daoli-wen4-elab`](history/wen4-archive/crates/daoli-wen4-elab/tests/countdown.rs) and [`daoli-wen4-exec`](history/wen4-archive/daoli-wen4-exec/tests/countdown.rs). They are no longer in the workspace and do not build from this checkout; read them as a record. To run them again, start from the state before they were archived (`refs/salvage/wen4-c3-pre-archive-20261222` for the first, `refs/salvage/wen4-c2-pre-retirement-20261218` for the second). The interpreter charges four units of fuel plus three per iteration. The Wasm checks cover signed 64-bit inputs by examples, including the entry guard. [Live preview](crates/daoli-seed/tests/wen4_live_engine_suite.rs) recognizes this limited syntax. Both use the same [edits](tests/fixtures/countdown_edits.tsv) as the proof tests. The proof covers natural-number loop semantics. Compiler correctness, arbitrary ranked recursion and the effect on human readers remain open.

### Legacy Regression & Python Compat Reference

```sh
# Legacy Wen 3.0 offline regression suites
EXACT_LEAN=0 node --no-maglev wen/tests/run_all.mjs --only 24
EXACT_LEAN=0 node --no-maglev wen/tests/run_all.mjs --tier inner
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/history/wen3-archive/wen-li/verify_wen_li_self.py

# Legacy Seed bridge & Python witness replayer
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s wen/referee-py -p test_referee_py.py
```

*(See [`tests/run_all.mjs`](tests/run_all.mjs) and [`referee-py/wen_witness_replay.py`](referee-py/wen_witness_replay.py).)*

<a id="legacy-python"></a>
#### Calling the older modules from Python

`import wen.bridge` from the repository root gives the calls below. They need Python 3.11 or later and Node 23 or later, and each call starts Node once. Only the kernel module ships with the repository, so only the two certificate calls work in a fresh checkout. The others say which module is missing until you build it:

```sh
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-core-wasm -p daoli-stage0-wasm -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm
```

| Call | Module | Result |
|---|---|---|
| `verify_dcert(cert_bytes, goal_bytes)` | kernel (included) | The kernel's verdict on a certificate, with `ok` and either its digest or a rejection code. |
| `export_dcert_lean4(cert_bytes)` | kernel (included) | Lean source for a certificate the kernel accepts. |
| `check_tri_surface(case_dict)` | core | One statement in its three written forms. You supply the resolved scope. |
| `run_prc1_envelope(envelope_dict)` | core | The envelope unchanged, and the answer to its query. |
| `run_prc3_audit(case_dict)` | core | A projection-audit report. |
| `run_fb4_monitor(request_dict)` | core | A pointwise or exact-rational Ville monitor report. |
| `compile_wen(source, compiler="stage0", profile="mvp")` | stage0 | WebAssembly bytes, as `mvp` or `tail-call`. `compiler="stage2"` needs an archived module that this checkout cannot build. |
| `run_elab(...)`, `run_smt_audit(...)`, `run_cgg(...)` | elab, smt, cgg | Reports from the older elaborator, solver and contract checker. |

New work should use the current engine instead: `python3 -B -O -m mirror wen --help` from the repository root, or [the workbench](web/README.md).
