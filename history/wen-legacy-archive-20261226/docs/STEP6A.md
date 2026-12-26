# Step 6A — a compiler that rebuilds itself

On Node `v23.11.0`, the compiler written in 文 compiled its own 78,427-byte source bundle. Its output compiled that source again in a fresh instance and produced the same 75,925 bytes. Changing the instruction emitted for `xor` changed what a separately compiled program did. The bootstrap and both mutation assertions are executable in the [Phase 4B harness](tests/test_bootstrap_phase4b.mjs).

The figures below record the Step 6A build. The integrated release adds native tail-call emission through Stage 2 op 4. [Final release sizes and hashes](STEP6B.md#certificates-and-release-artifacts)

## Bootstrap receipt

The [bundler](history/wen3-archive/wen-compiler/bundle.mjs) concatenates seven UTF-8 source files in a fixed order. The baseline source SHA-256 is `1d67b30860d41eeb98209c5407869ae8c19ae2c7700ddc7b9c96d91af80315fc`. Each row came from feeding source bytes to the preceding compiler's buffer ABI. Each binary passed WASM validation and exposed exactly `memory`, `daoli_alloc`, `daoli_reset`, `daoli_invoke`, and `run`, with zero imports and section IDs `1,3,4,5,6,7,9,10,11`.

| Source | Output | Bytes | SHA-256 |
|---|---|---:|---|
| Baseline | Stage 1 | 347,462 | `0a484b59c5b0f48eea79ad4c087694294f966b94fdd90db4603a372a46c32087` |
| Baseline | Stage 2 | 75,925 | `05b5108a90474d0691d5f980ac8f5f98f89f10e6cb6abe204d4105647c1cb4cc` |
| Baseline | Stage 3 | 75,925 | `05b5108a90474d0691d5f980ac8f5f98f89f10e6cb6abe204d4105647c1cb4cc` |
| Mutated | Stage 1 | 347,462 | `fd685bb3e064324b3b5f16797964bf4a1c22e787bfd5f9cd8034f611d51dd257` |
| Mutated | Stage 2 | 75,925 | `c2ea1975554a4022580344a9f3ad350f635b941a53c5b546f4687694ea095d21` |
| Mutated | Stage 3 | 75,925 | `c2ea1975554a4022580344a9f3ad350f635b941a53c5b546f4687694ea095d21` |

Both builds passed `Buffer.compare(stage2, stage3) === 0`. For K-ATK-15 the harness changed two source literals in memory. The emitter's `xorOpcode()` returned `132` (`i64.or`) in place of `133` (`i64.xor`), and the metadata version advanced from `6A.1` to `6A.2`. The two Stage 2 binaries differ at three zero-based offsets. At 1,703 and 59,330 the byte changes from `85` to `84` in hex. At 75,878 it changes from `31` to `32`.

| Same target source, separately compiled and executed | Baseline | Mutated |
|---|---|---|
| Compiler op 3 version | `6A.1` | `6A.2` |
| Target `run()` for `xor(13,7)` | `10` | `15` |
| Target WASM SHA-256 | `e302c0cbf733e648323618010368b699252a32686f9e48d18feaa75c301c654a` | `5192957609c675e618a808c44a8f179feed9361569d70e48ba5879035e48de3f` |

## Compiler and supported language

The [lexer](history/wen3-archive/wen-compiler/lexer.wen) validates UTF-8 and groups delimiters. The [parser](history/wen3-archive/wen-compiler/parser.wen) reads executable Chinese and English text, including ADTs, matches, bindings, lambdas, partial applications, literals and recursive functions. Signatures support machine integers, byte buffers, builders, ADTs, closures and erased binders, including a proof dependent on a preceding `P:Prop`. A closure call needs a statically known signature. Identifiers accept ASCII, the supported BMP CJK ideograph ranges and `λ`. Strings and comments accept well-formed UTF-8. Delimiter nesting is bounded at 128 and recursive syntax depth must be below 128. Forward result inference is bounded and accepts explicit annotations.

[Lowering](history/wen3-archive/wen-compiler/taint_anf.wen) assigns registers to retained values, lifts closures, checks constructor coverage and carries offers from erased arguments, dead bindings and captured bindings into each function's ANF effect. The [emitter](history/wen3-archive/wen-compiler/wasm_emit.wen) converts this IR into native worker functions, including `br_table` for matches and a trampoline for mutual and indirect tail calls. The [runtime](history/wen3-archive/wen-compiler/runtime.wen) encodes its byte, builder, closure, allocation and ABI routines from mnemonic instructions in the same source bundle. Deep non-tail program calls use the engine's native stack. Stage 0 continues to handle the larger language's JSON modules, kernel-backed dependent terms, exact Nat/Fin and native tail-call profile.

| Self-hosted ABI operation | Response |
|---|---|
| 1 | MVP WASM for executable source |
| 2 | JSON with entry, inferred result types, captures and per-function `anf_eff`, including lifted functions |
| 3 | Compiler metadata with stage `self-hosted` and version |

Stage 0 gained a bounds-checked `bytes.put_u32_le`, continuation frame reuse, temporary storage for saturated calls and direct promotion of leaf results. The bootstrap runs within Stage 0's existing memory limit. Its rebuilt WASM is 480,588 bytes with zero imports and SHA-256 `ced887009982cb85a7e2ab0d52e3b8fa0c5f4b88ed1e097f02a44609aec5e4cd`.

## Executed checks

All six commands exited 0. Run from the repository root with the Cargo environment below. A fresh checkout also needs the Step 3 and Step 4 kernel and core release binaries for their own tests and the playground.

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cargo test --manifest-path daoli-wasm/Cargo.toml
cargo build --manifest-path daoli-wasm/Cargo.toml -p daoli-stage0-wasm --target wasm32-unknown-unknown --release
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_bootstrap_phase4b.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_stage0_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_kernel_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/diff_harness.mjs
```

| Check | Observed result |
|---|---|
| Cargo tests | 65 passed across six nonempty suites (32, 4, 5, 10, 7, 7), 0 failed |
| Stage 0 build | ``Finished `release` profile [optimized] target(s) in 0.14s`` |
| Bootstrap | `PASS Phase 4B bootstrap, mutation and functional parity` |
| Stage 0 WASM | `140/140 checks passed` |
| Independent kernel WASM | 148,560 bytes, valid, 0 imports, 10 PASS groups |
| Differential harness | `264/264 checks passed`, including PRC2 132/132, PRC3 15/15 and PRC1 67 lossless envelopes with execution |

Cross-compiler tests executed both compilers' targets for ADT matching, closures/PAPs, recursive calls, buffer operations and all 13 inputs of the three-surface finite-check probe. The byte-emitter example produced identical target bytes for each tested digit and those binaries executed. Function effects matched for clean code, dead proof lets, erased arguments, dependent thunks and lifted closures. The headless playground test loaded the copied release binaries through the worker, selected each compiler and observed `2` for the finite closure example.

The harness writes the six bootstrap binaries under `target/phase4b/` and copies the baseline Stage 2 into the optional offline playground distribution. The verification establishes an executable fixed point and these differential results. The three compiler-correctness theorems in DESIGN §3 belong to later work.
