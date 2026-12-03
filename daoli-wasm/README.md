# `daoli-wasm` — Seeing the Way (见道) Phase 4 WASM Micro-Kernel & Self-Hosting Compiler

> **Status**: Active implementation on branch `antigravity/prc4-wasm-bootstrap-20261203` (Board Row `PRC4`, order `131`).
> **Architecture Spec**: [`DESIGN.md`](DESIGN.md) (`v2.0`, audit-closed across 29 findings from 3 parallel `gpt-6.2-astra/high` audits).

## Architecture Overview

1. **`crates/daoli-kernel`** (`#![no_std]`, `extern crate alloc`, `#![forbid(unsafe_code)]`, zero external crates):
   - Independent `Daoli-μCIC` micro-kernel (permanent dual-referee TCB, never replaced by self-hosting).
   - Complete symbolic universe level algebra (`0, succ, max, imax, param`), Firewall-2 taint lattice without `Ord` traps, strict normalized positivity, Lean-4-aligned `Prop` subsingleton elimination, total-only logical environment (`partial` exiled), explicit continuation-frame traversal/WHNF under shared `KernelBudget`, `"DCERT\x01"` root-bound binary certificates, and `0`-axiom `Init`-only Lean 4 export.
2. **`crates/daoli-kernel-wasm`** (`cdylib`, pure `wasm32-unknown-unknown`, zero WASI imports, `<512 KiB`):
   - Zero-WASI buffer ABI (one `memory` export and three functions: `daoli_alloc`, `daoli_reset`, `daoli_invoke`).
3. **`crates/daoli-core`** *(Phase 4A Step 4)*:
   - Exact base-$2^{30}$ `BigNat`/`Rat`, lossless Stage -1 v4 Role-Typed ADT envelope (`PRC1` + `PRC2` + `PRC3`), Tri-Surface `文` ⇄ Chinese Native Skeleton ⇄ `EN ASCII`, 3-valued Target B polynomial + CDCL SAT witness engine, Target C `行/监` + `FB4` 4-observable monitor.
4. **`crates/daoli-stage0`** & **`crates/daoli-stage0-wasm`** *(Phase 4A Step 5)*:
   - Typed relevance erasure, `Wen-ANF` with checked `anf_eff`, DAG-forwarding Dual Arena, explicit continuation frames, deterministic 9-section `wasm32` emitter (MVP + `tail-call` profiles), offline browser playground (`web/`).
5. **`wen-compiler/`** *(Phase 4B Step 6A)*:
   - The executable 文 compiler rebuilds itself byte for byte. K-ATK-15 changes both the compiler metadata and the executed output of a program it compiles. [Step 6A receipt and reproduction commands](STEP6A.md)
6. **Compiler proofs** *(Phase 4B Step 6B)*. Pinned Lean and the independent kernel replay taint preservation, three-surface round trip and finite-witness certificate soundness on their formalized fragments. [Proof domains, executable checks and Step 6B receipt](STEP6B.md)

Step 4 implementation, ABI, wire additions and verification receipts: [STEP4.md](STEP4.md).

## Verify the release

From the repository root, run all 13 stages with Node 23.11.0, the local Rust WASM target, Python 3.11 and Lean 4.30.0-rc2. The differential stage reads the latest Phase 3 cases and import manifest from the sibling `prc1-compiler` worktree, the frozen `767fc52789` grammar from `prc2-zh-grammar`, and the landed projection and FB4 data from this repository.

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/run_all.mjs
```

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
PYTHONPATH=daoli-wasm python3 -B -O -c 'from bridge import compile_wen; print(len(compile_wen("函 main() -> i64 { 返 42; }", compiler="stage2")))'
python3 -B -O -m unittest discover -s daoli-wasm/bridge -p 'test_*.py'
```

Core WASM op 4 accepts `mode: "ville"` with exact rational observations. For the landed FB4 trace, `bet_fraction` is the fraction of the maximum nonnegative stake, so the coefficient multiplying `x - mu0` is `bet_fraction / mu0`. Pass `coefficient` to specify that multiplier directly. The response reports wealth and the zero-based index of the first crossing.
