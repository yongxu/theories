# Step 4: browser-native front end, evidence engines, and referee handoff

Step 4 joins the frozen PRC1 envelopes, PRC2 typed surfaces and PRC3 projection audits in Rust. The browser can elaborate, monitor, find finite evidence and produce a kernel-checkable refutation without a host import. Step 5 code generation and Step 6 self-hosting remain separate work.

The implementation continues row PRC4 on `antigravity/prc4-wasm-bootstrap-20261203`, after Step 3 commit `8b2eafb958`. Peer files are read only. PRC2 was checked at frozen HEAD `df08df5285`. All implementation, tests and receipts are inside `daoli-wasm/`; no commit or push is made.

## Components

- `daoli-core`: `no_std` + `alloc`, forbids unsafe code, no machine floating-point types. Base-2^30 natural arithmetic uses per-product carries, normalized Knuth division and Euclid GCD. Rational operations normalize; PRC2/PRC3 wire decoding rejects zero/negative denominators and noncanonical fractions. PRC1 integer and fraction-string decoding normalizes.
- `json`: iterative exact-number JSON with duplicate-key rejection and lexically ordered object serialization. Schema dispatch retains the entire envelope, including metadata and declaration IDs, and rejects the ambiguous PRC1 `decls` spelling.
- `tri_surface`: heap continuation parsing with explicit fuel, role typing, Chinese maximal-munch lexing, five construction combinators, ambiguity retention, dependent indices, scoped function types and deterministic printers. Input caps are 1 MiB, 65,536 tokens, 256 syntactic nesting levels and 1,024 literal digits. A long associative left spine does not consume parenthesis nesting. `byte_span_to_line_col` returns `start_line/start_col/end_line/end_col` in 1-based Unicode scalars.
- `target_b`, `finite`, `prc1`: Modal box/Gfp, Enriched non-expansion, exact clocks and coupled storage scales, iterative Tarjan SCCs and lassos, bounded SAT with conflict-clause learning and model replay, premise ablation and PRC3 audits. The evidence engine uses `REFUTED`, `WITNESS_FOUND` or `UNDECIDED_BOUNDED`, with an explicit host delegation status. The PRC1 adapter additionally preserves its established diagnostic/status vocabulary and exit codes, such as `CONE_BLIND_SPOT`, `CONTESTED_READING` and `OBSTRUCTED`.
- `target_c`: explicit observation maps and complete premise inventories; finite passing prefixes remain undecided. FB4 consumes only `canaryDisagreement`, `witnessDivergence`, `auditLoad` and `writeCoupling`. Violations identify the observable, index, exact value and threshold. Run mode obtains the trajectory from a deterministic transition table before applying the same monitor.
- `certificate`: constructs a finite Modal refutation as real μCIC terms, then replays it through `daoli-kernel`. The root proposition contains the actual model tables, preventing a different model with the same constant IDs from supplying an interchangeable goal. It also emits an Init-only theorem on `Fin n`; the fixed-model Lean type oracle checks its type and empty axiom set independently.

The production crates contain no corpus lookup tables and do not read `expect` or `expected_*` as execution authority. Golden outputs appear only in tests. Unsupported finite-query shapes report an error or bounded undecided result; they do not become theorem certificates.

## Buffer ABI

The core and kernel modules each export `memory` plus three functions: `daoli_alloc(len)`, `daoli_reset()` and `daoli_invoke(op, ptr, len)`. Invocation returns an `i64` with the output pointer in its upper 32 bits and length in its lower 32 bits. Copy the response before resetting. The kernel ABI is unchanged.

The core wrapper confines unsafe pointer/allocator operations to its WASM module. Temporary allocations are recycled within a request using size bins, with a 64 MiB heap cap. Reset reclaims the complete request, including retained input and result buffers. No external allocator crate is used.

All core requests and responses are UTF-8 JSON. The module rejects fractional JSON numeric tokens; exact rationals use decimal strings.

| Op | Request | Response |
|---|---|---|
| 1 | PRC2 case with `scope` resolved to its object; `source`, `entry`, optional `expected_type`, `input`, `fuel`, execution flags | `ok: {ast,type,math,zh,ascii}`, or structured `error`; register/lower/evaluate entries preserve their peer output shapes |
| 2 | PRC1 envelope or import manifest | `envelope` with every field preserved, plus execution `result` when a query exists |
| 3 | PRC3 audit case | verdict, exit code, situational/attribution/turn results and evidence |
| 4 | `{kind:"FB4",observation_map,premises,trajectory}`; each premise has `observable` and exact `max` | bounded verdict and complete premise inventory; violation details when present |
| 5 | `{mode:"strict"|"normalize",num,den}` or `{mode:"add"|"sub"|"mul"|"div",a,b}` | canonical tagged `Rat` or error |
| 6 | `{n,edges:[[from,to],...],predicate:[bool,...]}` with a real closure violation | `certificate` and matching `goal` as byte arrays, `lean4`, witness edge and `REFUTED` |

Op 6 byte arrays decode directly to binary `DCERT\x01` bundles. The Node harness passes these actual bytes to **the separate kernel WASM instance**, tests a mismatched model goal, and does not substitute a prebuilt fixture.

For op 4, an observation map maps each premise observable to its trajectory field. Run mode additionally accepts `initial`, `actions`, `transitions` as `[state,action,next]` triples and an indexed `observations` table. It rejects missing or nondeterministic steps. Architectural premises cannot be silently substituted for observations.

Host-only Umegaki requests first traverse the same front end. Their result carries `UNBOUNDED_DELEGATE_TO_LEAN` and an explicit `UmegakiDPI.Core` adapter. This adapter is an external standard-axiom-profile obligation; it is not a zero-axiom WASM certificate. Running it requires the existing Umegaki Lean package and its built imports.

## Phase 4B wire additions

Legacy inductives elaborate with default `Type 0 = Sort (Succ Zero)` while the source envelope remains unchanged. Total and partial `FunctionDecl` records retain lowercase `totality`; only total functions appear in the logical-function selection view. `OfferDecl` has no body or Lean anchors. Effects keep `offers` separate from `eff_vars`.

The additional executable nodes are tagged inside `Term.node`:

- `Lam`: `params:[{role,ty},...]`, `body:Expr`. The body sees all parameters.
- `Let`: `ty`, `value:Expr`, `body:Expr`. Only the body gains one binder.
- `Match`: `scrutinee:Expr`, `branches:[{constructor,arity,body},...]`. Each body gains its declared arity; duplicate constructors are rejected.
- `BytesLit`: `bytes:[0..255,...]`.

These are preserved and scope-validated by Step 4. Executable lowering belongs to Step 5. `Apply.fn` is a `Term`; indexed types require at least one index. `schema_v4::validate_phase4_expr` checks de Bruijn scope with an explicit work stack.

## Reproduce

From the repository root:

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cargo test --manifest-path daoli-wasm/Cargo.toml -p daoli-kernel -p daoli-kernel-wasm -p daoli-core -p daoli-core-wasm
cargo build --manifest-path daoli-wasm/Cargo.toml -p daoli-core-wasm --target wasm32-unknown-unknown --release
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/diff_harness.mjs
python3 daoli-wasm/scripts/verify_step4_lean.py
```

If the Step 3 kernel binary is absent, build `-p daoli-kernel-wasm` for the same target first. The harness reads sibling peer worktrees first and falls back to landed repository paths. It checks all 132 PRC2 cases (131 pure and one host-only), all 67 PRC1 subcases (50 G, 10 H and 7 fresh), the complete import manifest, and all 15 PRC3 cases. Separate negative tests cover fuel, source/token/depth/digit caps, strict Rat decoding, FB4 completeness, wrong-goal certificates and host elaboration failure.

`tests/fixtures/prc2_extended.json` contains 27 additional oracle-generated regression cases from the peer's tests, including dependent function domains, 32 omitted binder domains and a 257-term flat left spine. Regenerate it with `PYTHONDONTWRITEBYTECODE=1 python3 daoli-wasm/scripts/generate_extended_oracles.py`; the peer module is read only. The runtime contains none of these expected results.

Machine-readable results are in `tests/diff_results.json`; Rust output is in `tests/rust-test.log`. The harness regenerates the finite and Umegaki Lean exports, and `verify_step4_lean.py` regenerates the independent finite type-oracle file. The finite theorem must report `axioms == []`; its source contains no `propext`.

## Verified receipt (3 December 2026)

- Required four-crate Rust run: **51 passed, 0 failed** (32 core unit, 4 core integration, 5 core-wrapper unit, 10 kernel attack/fixture tests).
- Pinned Node **23.11.0**: **264/264 checks passed**, including PRC2 **132/132** (131 pure + one elaborated host delegation), PRC1 **67/67** plus its manifest, PRC3 **15/15**, 27 additional grammar regressions, FB4 and real cross-module certificate handoff.
- Release core WASM: **515,699 bytes, 0 imports**; existing kernel WASM: **148,560 bytes, 0 imports**. Each exports one memory and three ABI functions.
- Lean **4.30.0-rc2**: generated `Fin 3` refutation and independent fixed-model type oracle pass with **no axioms**. The external Umegaki adapter is emitted but was not replayed here; its package imports are unavailable in this worktree.
- Workspace dependency lock contains four local crates and no registry dependencies. All source changes stay inside `daoli-wasm/`; nothing is committed.

Exact artifact hashes and counts: [`tests/step4_verification.json`](tests/step4_verification.json).
