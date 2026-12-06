# `v8+` Native Lowering Design: `semantic_compiler` -> `#![no_std]` Rust/WASM (`daoli-cgg`) & Bootstrapped `wen-compiler`

> **Status (`M8-3`, Bounded `v8+` Wave 1)**: Grounded engineering blueprint paired with the tested `#![no_std]` prototype [`daoli-wasm/cgg/daoli-cgg/src/trajectory_ir.rs`](../../daoli-wasm/cgg/daoli-cgg/src/trajectory_ir.rs) and [`daoli-wasm/cgg/daoli-cgg/tests/trajectory_ir_tests.rs`](../../daoli-wasm/cgg/daoli-cgg/tests/trajectory_ir_tests.rs).
>
> **Hard Constraints**:
> - **`EXACT_LEAN=0`**: Zero `lean`/`lake` invocations, zero edits to `.lean` files or `lakefile.toml`.
> - **Frozen TCB**: Zero byte changes to `daoli-kernel` (`daoli_kernel_wasm.wasm == 155,753 B`, SHA-256 `ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa`), `daoli-kernel-wasm`, `daoli-smt`, `daoli-goal`, and `daoli-stage0`.
> - **Two Proved Non-Entailments & Rule 2**: Every lowered path preserves `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), rejects `S3`/`U` `lean_anchors` (`REJECTED_FW2`, `独 ⊭`), isolates `[U]` (`REJECTED_READING_U`), delegates unbounded instances (`WALL_UNDECIDABLE_DELEGATE`), and keeps `如` / unseen glyphs as `UNDECIDED_UNMAPPED_YET` (`依然未知`).

---

## 1. Measured Repository Baseline & Artifact Sizes

All sizes below are directly measured on the `prc9-v7-unification` worktree (`wc -c` / release `wasm32-unknown-unknown` outputs):

### 1.1 Python `semantic_compiler` & Authoritative Lexicon Spine
| Module | Size (bytes) | Role in Current Pipeline |
|---|---:|---|
| `daoli/canonical_lexicon.py` | `99,161` | Single source of truth: 8 `UnfoldingMode`s, 4 `PositionalShiftMode`s, `当@即/今/应`, `常@恒/频/纲`, 28 `F5_TEMPORAL_LEXICON`, `23->11->8` roles, school aliases |
| `daoli/zh_grammar.py` | `104,239` | Lossless 115-symbol compatibility surface & `wall3_census.json` enum anchor |
| `daoli/semantic_compiler/parser.py` | `139,940` | Full Chinese segmentation, multi-clause frames, `名动/意动/使动`, `否则`, nested negation, non-bool comparisons |
| `daoli/semantic_compiler/evaluator.py` | `121,348` | AST Kleene-4 evaluator (`0` non-docstring CJK, `0` `_collect_text`) |
| `daoli/semantic_compiler/bridge_cgg.py` | `92,618` | `Op 12/13/14` wire serializers, `Fraction` -> `"p/q"`, Python `Op 14` oracle, Node 23 differential check |
| `daoli/semantic_compiler/situation.py` | `90,187` | `UnfoldingState` (`Locus`, `Coupling`, `TransitionStep`, `SupportFlow`) <-> 5-domain `RelationalState` |
| `daoli/semantic_compiler/cli.py` | `60,585` | `zh-compile`, `zh-judge`, `zh-target-b`, `zh-verify-transition` |
| `daoli/semantic_compiler/verb_schemas.py` | `53,027` | 13 `GraphOp`s (`11` core + `BindCoupling`, `UpdateSupport`), `X者，Y也` definition compiler |
| `daoli/semantic_compiler/algebra.py` | `43,098` | `SemExpr`, `BranchTaint`, `polarity_check_fw2`, `check_fw1_promotion` |
| `daoli/semantic_compiler/bridge_zh_grammar.py` | `21,692` | `zh_grammar` <-> `semantic_compiler` adapter |
| `daoli/semantic_compiler/bridge_target_b.py` | `20,063` | `Target B` & `export_unfolding_correspondence` |
| `daoli/semantic_compiler/lexicon.py` | `10,217` | `LexEntry` materialization & school disambiguation |

### 1.2 Rust `#![no_std]` `daoli-cgg` & Release WASM Modules
| Artifact | Size (bytes) | Notes |
|---|---:|---|
| `daoli_kernel_wasm.wasm` (FROZEN) | `155,753` | 0 imports; SHA-256 `ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa` |
| `daoli_cgg_wasm.wasm` | `1,029,099` | Hosts `Op 1..=14` (`daoli-cgg`, 0 imports, 0 floats) |
| `daoli_elab_wasm.wasm` | `834,321` | Tri-surface `文` / `中文骨架` / `EN ASCII` elaborator + `M5.3` DAG |
| `daoli_core_wasm.wasm` | `563,311` | Core `CGG` / modal finite-witness generator |
| `daoli_smt_wasm.wasm` | `536,703` | Untrusted `daoli-smt` solver |
| `daoli_stage0_wasm.wasm` | `484,085` | Stage 0 bootstrap compiler |
| `daoli-cgg/src/unfolding_cert.rs` | `95,320` | `Op 14` `"DCERT\x01"` proof builder for 4 `见道` theorems |
| `daoli-cgg/src/lower_ucic.rs` | `94,763` | `cgg_prelude_decls` (`ConstId 1..=34`) & μCIC lowering |
| `daoli-cgg/src/wire_v1.rs` | `68,168` | `Op 12` (`SemExpr`) & `Op 13` (`VerbSchema`) consumers |
| `daoli-cgg/src/ir.rs` | `59,371` | `CGGExpr`, `CombinatorSymbol` (`1..=23`), `23->11->8` roles |
| `daoli-cgg/src/trajectory_ir.rs` (NEW) | `41,358` | `v8+` native unfolding trajectory IR + compact lexicon -> `Op 14` |
| `daoli-cgg/src/lib.rs` | `15,619` | `Op 1..=14` dispatch (unchanged except `pub mod trajectory_ir;`) |

### 1.3 Self-Hosted `wen-compiler` (`daoli-wasm/wen-compiler/*.wen`)
| Source / Binary Artifact | Size (bytes) | Measured Role |
|---|---:|---|
| `taint_anf.wen` | `39,202` | ANF lowering, `OfferSet`, `Ledger`, erased proof tracking, `Eq.rec`, `promote` shapes |
| `runtime.wen` | `19,586` | Mnemonic WASM assembler, bump/Result arenas, closures, trampoline, `Bytes`/`Vec` |
| `wasm_emit.wen` | `15,585` | LEB128/section emitter, `br_table`, tail-call & native `return_call_indirect` |
| `parser.wen` | `10,941` | Bilingual recursive-descent parser (`fn/函`, `inductive/型`, `match/配`, depth `< 128`) |
| `lexer.wen` | `7,295` | UTF-8 validator (`lexMultibyte`), BMP CJK + `λ` lexer, delimiter tree |
| `syntax.wen` | `2,075` | AST & `Ops` IR ADTs |
| `main.wen` | `2,018` | `Op 1..=4` ABI (`MVP`, `ANF audit`, `metadata`, `tail-call`), `Acc.rec` prelude |
| **Total `.wen` sources (7 files)** | `96,702` | (`96,708 B` joined with `\n` by `bundle.mjs`) |
| `wen-stage1.wasm` | `423,757` | Stage 0-compiled `wen-compiler` |
| `wen-stage2.wasm` == `wen-stage3.wasm` | `92,012` | Bit-exact self-hosting fixed point (`Buffer.compare == 0`, 0 imports) |

---

## 2. (a) What Lowers Cleanly to `#![no_std]` Rust/WASM (`daoli-cgg` `trajectory_ir.rs`)

The `M8-3` prototype in `daoli-wasm/cgg/daoli-cgg/src/trajectory_ir.rs` demonstrates that the **structural core** of `semantic_compiler` unfolding & certification lowers cleanly to `#![no_std]`, `#![forbid(unsafe_code)]`, zero-float Rust inside `daoli-cgg` without Python intermediate steps:

1. **Unfolding & Shift Spine (`UnfoldingMode`, `PositionalShiftMode`, `COMPACT_LEXICON`)**:
   - All `8` `UnfoldingMode` variants (`CouplingBearing` .. `SustainingDissipating`) map 1:1 to `CombinatorSymbol` (`ConstId 1..=23`) and `Stratum` (`S1`/`S2`/`S3`).
   - All `4` `PositionalShiftMode` variants (`None`, `MingDong` `名动`, `YiDong` `意动`, `ShiDong` `使动`) encode positional coupling specialization without Indo-European POS tables.
   - `COMPACT_LEXICON` stores a static UTF-8 slice table covering exemplars of all `8` modes, shift markers (`以`/`使`/`令`), dual-firewall split tokens (`当@即/今/应`, `常@恒/频/纲`), and Rule 2 markers (`如`, `依然未知`). Any unseen glyph resolves via `is_unmapped_glyph` to an explicit `UNMAPPED_YET` slot—never dropped.
2. **Exact Arithmetic & Immanent State (`ExactRational`, `ScalarValue`, `LocusState`, `CouplingEdge`, `TrajectoryStep`, `UnfoldingTrajectoryIR`)**:
   - `ExactRational { num: i64, den: i64 }` enforces `den > 0` at construction and serializes to exact JSON integers or `"p/q"` strings, matching `unfolding_cert.rs` and Python `Fraction` wire rules with zero `f32`/`f64` opcodes.
   - `CouplingEdge` keeps `fiber_map` and `disturbance` explicit so zero-backaction (`disturbance.is_empty()`) vs. performative backaction (`!disturbance.is_empty()`) are distinguished directly in Rust.
3. **Direct `Op 14` `"DCERT\x01"` Pipeline**:
   - `UnfoldingTrajectoryIR::lower_to_op14_value` and `lower_sequence_to_op14_json` construct a valid `cgg-wall3-v1` payload (preserving `unmapped_slots` before bounds checks, preserving `lean_anchors` for independent FW2 checks).
   - `lower_verb_sequence_to_ir` compiles a multi-step verb sequence (`&["观", "开", "养"]` vs. `&["闭", "锁"]`) directly into a bounded `TrajectoryGraph` (`N <= 64`, `edges <= 256`) and lowers straight into `unfolding_cert::execute_verb_transition_cert_op` -> `"DCERT\x01"` -> frozen `daoli_kernel::verify_dcert_against_goal_bundle`.
   - Verified in `trajectory_ir_tests.rs` (`5/5` passed): `open_future` + Lean 4 export, `post_fixed_capture` (`自盲吸锁`), `REJECTED_BACKACTION_PRESENT`, `UNDECIDED_UNMAPPED_YET`, `REJECTED_FW2`, and Wall 4 `E-CGG-WALL4-UNBOUNDED` (`65` verbs).

### What Intentionally Remains in Python (`v7`/`v8` Host Layer)
- **Dynamic Chinese definition compilation (`X者，Y也` in `verb_schemas.py` + `parser.py`)** and **open multi-clause rhetorical frames** (`互文`, `愈A愈B`, nested `否则` / `不以为不真` AST rewriting).
- **Arbitrary-precision `Fraction` beyond signed 64-bit** (`i64` in `ExactRational` covers practical bounded trials, while `evaluator.py` allows unbounded Python `int`/`Fraction`).
- **LSP (`daoli/lsp.py`), CLI (`tools/daoli.py`), and multi-situation runners** (`boundary_trials.py` / `trajectory_composer.py` host orchestration).

---

## 3. (b) What `wen-compiler` Already Provides vs. Remaining Bootstrapping Gaps

`daoli-wasm/wen-compiler/` already compiles itself to a `92,012 B` bit-exact Stage 2/3 WASM fixed point (`wen-stage2.wasm == wen-stage3.wasm`) and passes `K-ATK-15` source mutation tests. Comparing its 7 `.wen` modules directly against `semantic_compiler` + `trajectory_ir.rs` yields a concrete gap inventory:

### 3.1 Already Available in `wen-compiler`
| Capability | Source Module | Concrete Mechanism |
|---|---|---|
| **UTF-8 & BMP CJK Lexing** | `lexer.wen` | `lexMultibyte` rejects surrogates/overlongs; `lexNameWidth` covers CJK (`0x3400..0x4DBF`, `0x4E00..0x9FFF`) + `λ`; `→` (`257`), `=>` (`256`), `:=` (`258`) |
| **Bilingual AST & ADTs** | `syntax.wen`, `parser.wen` | `型` / `inductive`, `函` / `fn`, `配` / `match`, `令` / `let`, `若` / `if`, bounded syntax/delimiter depth `< 128` |
| **ANF Taint & Erasure Audit** | `taint_anf.wen` | `OfferSet` sorted IDs, `Ledger(kept, dropped, sit)`, proof erasure (`@P`/`Prop`/`True`/`False`), transitive worker taint (`expandEffect`), JSON audit (`op 2`) |
| **Zero-Import WASM Backend** | `runtime.wen`, `wasm_emit.wen`, `main.wen` | `Scratch` + `16 MiB` `Result` arena with `promote`, `br_table` matching, trampoline & native `return_call_indirect` (`op 4`), `daoli_alloc`/`daoli_reset`/`daoli_invoke` ABI |

### 3.2 Concrete Gaps Preventing Full `semantic_compiler` Hosting in `.wen` Today
1. **No Exact Rational (`Fraction`) Type or Bigint Arithmetic**:
   - `wen-compiler` supports only `i64`, `i32`, `Bytes`, `Vec` (byte vector), `Closure`, and user ADTs.
   - `SupportFlow`, `DeltaAttr`, and `ExactRational` require `(num, den)` normalized rationals (`gcd`, cross-multiplication overflow safety, `"p/q"` decimal parsing/formatting). Adding a small `.wen` `Rat` ADT (`Rat(num:i64, den:i64)`) handles `i64`-bounded cases matching `trajectory_ir.rs`; unbounded bigints would require limb arrays in `Bytes`.
2. **No Generic Typed Collections (`Vec<T>`, `Map<Bytes, V>`, Queue)**:
   - `Vec` in `runtime.wen` is strictly a growable `u8` buffer (`vec.push` writes 1 byte, `vec.bytes` freezes to `Bytes`), and `Symbols` is an ADT binary search tree (`Fork(hash, name, def, left, right)`).
   - `UnfoldingState` lowering (`LocusState[]`, `CouplingEdge[]`, BFS reachability for `AG EF`, and `CGGClosed` checks) needs either ADT cons-lists with explicit tail-recursive helpers + `promote` shape support or an indexed scratch-arena table helper.
3. **Lexicon Size vs. `92,012 B` Code Footprint**:
   - `daoli/canonical_lexicon.py` is `99,161 B` (`parser.py` is `139,940 B`), already larger than the entire `92,012 B` self-hosted compiler binary.
   - Embedding the full lexicon as `.wen` `Bytes` comparisons would bloat Stage 2 and stress `runtime.wen`'s static data layout (`emitLiteral` + `emitNullary` table). A compact trie or packed static `Bytes` table (matching `COMPACT_LEXICON` in `trajectory_ir.rs`, `~50` entries) is realistic inside `.wen`, while full classical phrase frames stay in Rust (`daoli-cgg`) or Python.
4. **No JSON Parser & Strict TCB Separation from `daoli-kernel`**:
   - `taint_anf.wen` serializes JSON (`workerJson`, `auditEffect`), but `wen-compiler` has no JSON parser (`json.rs` is `11,600 B` in `daoli-cgg`).
   - Crucially, `wen-compiler` MUST NOT absorb `daoli-kernel` (`155,753 B`): the kernel must remain an independent, frozen verifier. Therefore `.wen` lowering should emit either `cgg-wall3-v1` JSON (for `daoli_cgg_wasm` `Op 14`) or `"DCERT\x01"` binary bytes directly (checked by `daoli_kernel_wasm` `Op 1`).
5. **WASM Stack Safety for `N <= 64` Graph Traversals**:
   - Non-tail recursive calls in `wen-compiler` consume native WASM stack frames (`STEP6A.md`). Any `AG EF` BFS or `QNode.rec` term builder written in `.wen` must use tail-recursive accumulator loops (`op 4` native tail calls / trampoline) to stay deterministic up to `N = 64` nodes and `256` edges.

---

## 4. (c) Staged `v8` Cutover Plan (`v8a` -> `v8b` -> `v8c`)

| Stage | Scope & Owner Crate | Invariant & Verification Gate |
|---|---|---|
| **`v8a` (Current `M8-3` Prototype)** | `daoli-cgg/src/trajectory_ir.rs`: `#![no_std]` `UnfoldingTrajectoryIR` + `COMPACT_LEXICON` + `lower_sequence_to_op14_json` calling `Op 14` directly (`Op 1..=14` ABI unchanged). | `cargo test --locked -p daoli-cgg` (`35/35`); `daoli-kernel` `0` bytes changed (`155,753 B`); `EXACT_LEAN=0`. |
| **`v8b` (WASM Direct `Op 15` / Sequence Entry & Differential Lock)** | Expose `trajectory_ir` through a dedicated `Op 15` (after `v7b`/`v8` wave freeze lifts) so `daoli_cgg_wasm.wasm` accepts compact `UnfoldingTrajectoryIR` / verb sequences directly without Python building the `Op 14` graph, and lock differential parity against `trajectory_composer.py`. | `assertZeroFloats` + `0` WASM imports; Python `trajectory_composer` ⇄ Rust `trajectory_ir` differential parity `100%`; `verify_wall3_fixed_point.py --fixed-point` green. |
| **`v8c` (Targeted `.wen` Frontend Lowering)** | Add a `Rat(i64, i64)` module + packed `COMPACT_LEXICON` table in `.wen` that lowers `UnfoldingMode` / `Coupling` source fragments to `cgg-wall3-v1` payloads (or `"DCERT\x01"` frames) verified independently by frozen `daoli_kernel_wasm.wasm`, preserving `wen-stage2.wasm == wen-stage3.wasm` and `K-ATK-15`. | Stage 2 == Stage 3 bit-exact fixed point; `K-ATK-15` mutation test; independent `daoli_kernel_wasm` verification; `EXACT_LEAN=0`. |
