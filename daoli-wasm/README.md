# `daoli-wasm` — Seeing the Way (见道) Phase 4 WASM Micro-Kernel & Self-Hosting Compiler

> **Status**: Active implementation on branch `antigravity/prc4-wasm-bootstrap-20261203` (Board Row `PRC4`, order `131`).
> **Architecture Spec**: [`DESIGN.md`](DESIGN.md) (`v2.0`, audit-closed across 29 findings from 3 parallel `gpt-6.2-astra/high` audits).

## Architecture Overview

1. **`crates/daoli-kernel`** (`#![no_std]`, `extern crate alloc`, `#![forbid(unsafe_code)]`, zero external crates):
   - Independent `Daoli-μCIC` micro-kernel (permanent dual-referee TCB, never replaced by self-hosting).
   - Complete symbolic universe level algebra (`0, succ, max, imax, param`), Firewall-2 taint lattice without `Ord` traps, strict normalized positivity, Lean-4-aligned `Prop` subsingleton elimination, total-only logical environment (`partial` exiled), explicit continuation-frame traversal/WHNF under shared `KernelBudget`, `"DCERT\x01"` root-bound binary certificates, and `0`-axiom `Init`-only Lean 4 export.
2. **`crates/daoli-kernel-wasm`** (`cdylib`, pure `wasm32-unknown-unknown`, zero WASI imports, `<150 KiB`):
   - Zero-WASI buffer ABI (one `memory` export and three functions: `daoli_alloc`, `daoli_reset`, `daoli_invoke`).
3. **`crates/daoli-core`** *(Phase 4A Step 4)*:
   - Exact base-$2^{30}$ `BigNat`/`Rat`, lossless Stage -1 v4 Role-Typed ADT envelope (`PRC1` + `PRC2` + `PRC3`), Tri-Surface `文` ⇄ Chinese Native Skeleton ⇄ `EN ASCII`, 3-valued Target B polynomial + CDCL SAT witness engine, Target C `行/监` + `FB4` 4-observable monitor.
4. **`crates/daoli-stage0`** & **`crates/daoli-stage0-wasm`** *(Phase 4A Step 5)*:
   - Typed relevance erasure, `Wen-ANF` with checked `anf_eff`, DAG-forwarding Dual Arena, explicit continuation frames, deterministic 9-section `wasm32` emitter (MVP + `tail-call` profiles), offline browser playground (`web/`).
5. **`wen-compiler/`** *(Phase 4B Step 6A)*:
   - The executable 文 compiler rebuilds itself byte for byte. K-ATK-15 changes both the compiler metadata and the executed output of a program it compiles. [Step 6A receipt and reproduction commands](STEP6A.md)
6. **Compiler proofs** *(Phase 4B Step 6B)*. Pinned Lean and the independent kernel replay taint preservation, three-surface round trip and finite-witness certificate soundness on their formalized fragments. [Proof domains, executable checks and Step 6B receipt](STEP6B.md)

Step 4 implementation, ABI, wire additions and verification receipts: [STEP4.md](STEP4.md).

## Local Verification Commands

```bash
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cd daoli-wasm
cargo test -p daoli-kernel -p daoli-kernel-wasm -p daoli-core -p daoli-core-wasm
cargo build -p daoli-kernel-wasm -p daoli-core-wasm --target wasm32-unknown-unknown --release
/opt/homebrew/Cellar/node/23.11.0/bin/node tests/diff_harness.mjs
```

From the repository root, run all twelve verification stages with `node daoli-wasm/tests/run_all.mjs`.

Core WASM op 4 accepts `mode: "ville"` with exact rational observations. For the landed FB4 trace, `bet_fraction` is the fraction of the maximum nonnegative stake, so the coefficient multiplying `x - mu0` is `bet_fraction / mu0`. Pass `coefficient` to specify that multiplier directly. The response reports wealth and the zero-based index of the first crossing.
