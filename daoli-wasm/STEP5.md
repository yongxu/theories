# Step 5 — executable browser substrate and verification receipt

The working tree contains a direct WASM compiler, its zero-import WASM wrapper,
and the offline four-tab playground. It continues the existing PRC4 claim on
`antigravity/prc4-wasm-bootstrap-20261203`. All edits stay inside `daoli-wasm/`.
This Step 5B follow-up is uncommitted. Nothing was pushed, published, or installed.

**Status: Step 5 is complete against the requested DESIGN §2.1 implementation
and adversarial checks.** Step 5B closes the three gaps recorded in Step 5A:
normalized dependent erasure now uses the actual μCIC kernel, dependent Eq
transport handles ADTs and closures, and proof-carrying Fin uses exact Nat
representation. This is tested compiler implementation, not the Step 6
compiler-correctness proof or self-hosting receipt.

The new path is `lower_ucic_to_anf(&Env, &Term, &mut KernelBudget)`. The WASM
wrapper exposes it through `wen-ucic-v1` DCERT input, replaying every declaration
before lowering. [LANGUAGE.md](LANGUAGE.md) specifies this interface alongside
executable text/JSON syntax, Nat operations, object layout and resource limits.

## Step 5B closure

| Previous gap | Implementation and executed evidence |
|---|---|
| Kernel-normalized dependent erasure | `classify_ucic_term` calls kernel inference and WHNF for the type and its sort. A genuinely varying Sigma family normalizes its second field to Bool and retains it; Sigma/Subtype Prop fields disappear. Type/evidence effects survive erasure. |
| General dependent Eq transport | Checked recursor metadata supplies source arity and relevance. Saturated Eq returns the same runtime word for ADTs/closures; the erased proof boundary remains a PAP. A dependent motive is forced after a let-bound partial application. Kernel Acc callbacks execute recursively; discarded False elimination remains delayed. |
| Proof-carrying Fin and exact Nat | A valid proof of `2 < 5` is checked before erasure. Forged `Fin.mk 3 5 bad_proof` fails with `E-KERNEL-TYPE-MISMATCH` before codegen. A checked dynamic constructor uses `v < succ v`, computes `v = 2^65 + 7` in emitted WASM, and returns decimal `36893488147419103239` with limbs `[7, 0, 32]`. |

Text literal Fin construction also synthesizes kernel-checked structural-order
evidence over compact bijective binary numerals. The small immediate path
additionally checks `bound < 2^30`; all other Nat values use kind 3/tag 1 with
base-2^30 limbs. Live checks cross 30/60/64/65/127/256-bit carry boundaries,
exercise runtime decimal input, exact multiplication, decimal/limb output,
JSON literals, closure capture and promotion of tagged values. The committed
[DCERT fixtures](tests/fixtures/step5b/) are regenerated and byte-compared by
the Rust integration tests; Node replays them through the real compiler WASM
in both profiles. Declaration spelling is not trusted by the bridge.

## Implemented

- `daoli-stage0`: `#![no_std]`, `alloc`, `forbid(unsafe_code)`, no machine
  floating-point types, and only local dependencies. The source and ANF graphs
  are flat arenas. Parsing, lexical capture analysis, effect propagation,
  lowering, and code emission use explicit heap work frames.
- Typed source relevance and source arity remain separate through closures,
  PAPs and erased-only thunks. Proof fields disappear; computational second
  fields remain. Actual recursive `Acc.rec` callbacks and delayed False
  elimination execute in the generated WASM. Dependent kernel `Eq.rec` preserves the shared runtime representation and
  waits for saturation; the text integer shorthand remains available.
- Every ANF instruction and function header carries an aggregate `anf_eff`.
  The dependency worklist includes erased arguments, dead proof bindings,
  binder types, lexical captures and recursive callees. Named offer/effect IDs
  have a deterministic, separated symbol map. Clean S1 stays clean in the
  tested supported fragment. This is implementation evidence for Step 6,
  not a claim that its compiler theorem has been proved.
- The emitter writes exactly sections `1,3,4,5,6,7,9,10,11`, with native
  `br_table` match dispatch and typed joins. MVP uses a shared dispatch loop
  and explicit continuation frames; the tail-call profile uses direct and
  indirect native tail dispatch. Both profiles handle 5,000-deep syntax and
  non-tail calls without consuming the native call stack.
- Runtime objects have the specified 8-byte header and contiguous pointer
  slots. Result/Scratch allocation uses widened bounds and checked growth.
  Promotion uses an iterative queue and open-addressed forwarding map;
  previously copied objects are reused across all edges in the batch. Failed
  promotion restores its Result checkpoint. Mutable builders promote new
  backing storage before storing it in a Result object.
- Executable ADTs, matches, bindings, captured closures, PAPs, machine integer
  operations, byte operations, geometrically growing buffers, ABI input,
  loops and tail calls are available. A [compiler probe written in 文](examples/byte-emitter.wen)
  reads a digit through the emitted buffer ABI and generates runnable WASM;
  changing the input changes the generated result. It is not the Step 6
  self-hosted compiler or three-stage bootstrap test.
- `daoli-stage0-wasm` ops 1/2 compile raw source, versioned Phase 4B
  JSON, or replayed μCIC DCERT modules to MVP/tail-call bytes; op 3 returns ANF and effect/relevance metadata;
  op 4 returns compiler metadata. The buffer ABI matches the four named
  exports in Step 4: memory plus alloc/reset/invoke. Emitted programs add
  `run`, giving five exports including memory.
- `web/` has local ES modules, a Web Worker, stop/time-budget controls, examples,
  `.dcert`/`.lean`/`.wasm` downloads, a loopback server and validated binary
  copying. Core, kernel and Stage 0 use separate WASM instances. PRC3 audits
  retain their own verdicts; finite Modal certificates receive actual separate
  kernel replay. No general PRC3-to-μCIC certificate translation is asserted.

## Exact verification outputs

All Cargo commands used:

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
```

| Required command | Observed output / exit status | Complete output |
|---|---|---|
| `cargo test --manifest-path daoli-wasm/Cargo.toml` | **65 passed, 0 failed**, exit 0 (32 + 4 + 5 + 10 + 7 + 7; remaining test/doc-test groups have zero tests) | [Rust log](tests/step5-rust-test.log) |
| `cargo build --manifest-path daoli-wasm/Cargo.toml -p daoli-stage0-wasm --target wasm32-unknown-unknown --release` | `Finished release profile [optimized] target(s) in 8.41s`, exit 0 | [Build log](tests/step5-build.log) |
| `/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_stage0_wasm.mjs` | **`140/140 checks passed`**, exit 0 | [Stage 0 log](tests/stage0-test.log) |
| `/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_kernel_wasm.mjs` | **10 `PASS` groups**, valid WASM, 0 imports, exit 0 | [Kernel log](tests/step5-kernel-test.log) |
| `/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/diff_harness.mjs` | **`264/264 checks passed`**, including PRC2 132, PRC3 15, PRC1 67, exit 0 | [Differential log](tests/step5-diff-test.log) |

Stage 0 artifact: **479,730 bytes**, `WebAssembly.validate == true`, **0 imports**.

```text
sha256 0ae74592b839a871d4225b48ca5cd4b51d043e5df8e4e34b970d036f67710fbe
```

The [machine-readable receipt](tests/step5_verification.json) records Node
`v23.11.0`, counts, failures (empty), artifact size and hash. Every program
compiled by the suite is checked for the canonical nine sections, zero imports,
byte-identical recompilation, and the profile's actual decoded tail opcodes.
Both profiles exercise all K-ATK-14 scenarios, recursive callbacks, ADT matches,
30-deep shared DAGs (31 reachable objects), actual memory-growth exhaustion,
partial-copy Result rollback, 5,000-deep source trees, 5,000-deep non-tail calls,
buffer input/output, and taint preservation. Test-only exports observe allocator
cursors without changing production runtime code or its ABI.

The same worker handler is driven headlessly across all four tabs, including
PRC3 and real cross-module certificate replay. JavaScript syntax checks pass;
`copy_wasm.mjs` validates and copies all three artifacts into ignored `web/dist/`.
Cargo.lock contains exactly six local packages and no registry dependencies.
Tracked/untracked changed paths are all within `daoli-wasm/`.

## Preview and next phase

The local preview server was attempted but the environment denied binding
`127.0.0.1:8787` with `EPERM`. No graphical browser inspection was completed.
Run the commands in [web/README.md](web/README.md) in a shell that permits a
loopback listener. No permission escalation or publication was attempted.

The three Step 5A implementation gaps are closed by the code and checks above.
Step 6 still owns the actual `wen-compiler/`, three-stage bit-exact self-hosting,
source-mutation gate and three non-vacuous compiler proofs. The independent
kernel WASM and external Lean referee remain separate authorities; this
compiler change does not claim a new Lean theorem.
