# `wen/history/wen3-archive/` — Retired Wen 3.0 Bracketed Stack Archive (M6)

> **Salvage & Provenance Anchor (`AGENTS.md` Rule 5)**:
> Before retirement, the pre-move repository state was snapshotted to local immutable git ref:
> `refs/salvage/wen3-pre-retirement-20261210` (`8c6e27cf6973db348758fc740d953d92642cb5aa`).
> Inspect any pre-retirement path via `git show refs/salvage/wen3-pre-retirement-20261210:wen/<path>`.
>
> This archive lives strictly inside `wen/history/wen3-archive/` (zero new repository root entries, preserving the `v1.0` seven-entry root layout verified by `formal/scripts/check_architecture.py`).

## Retirement Rationale

The legacy Wen 3.0 (`WEN5–WEN9` / `WENLI1–WENLI5`) source directories carried Western type-theory syntax skeletons (`() {} [] -> => : ; .{u,v}`, ASCII identifiers, and retired `04c` tokens `化/称/迭/略/谬/并证`). Under **Wen 4.0 (`05-wen4-first-principles` / `wen4_grammar_v1`)**, every active formal module, Wall-4 stratified self-proof, Seed engine spec, self-hosted kernel, and self-hosted compiler has been rewritten in pure bracketless Classical Chinese (`.wen4`, verified by `wen/tests/verify_m6_zero_western_gate.py`).

[`wen-core/素序.wen`](wen-core/素序.wen) was left out of the move and restored on 2026-12-24 from `archive/v1-final:daoli-wasm/wen-core/素序.wen`, byte for byte: tests of `daoli-goal` and of the old web pages read it.

## Wen 3.0 → Wen 4.0 Replacement Table

| Retired Wen 3.0 Archive Directory | Historical Role | Active Wen 4.0 (`05-wen4-first-principles`) Replacement |
|---|---|---|
| [`wen-li/`](wen-li/WENLI-SELF-VERIFICATION-REPORT.md) | Bracketed Four-Law core (`6` modules) | [`../wen4-archive/wen4-li/`](../wen4-archive/wen4-li/verify_wen4_port.py) (`6` pure bracketless `.wen4` modules, `72` main theorems — later archived in Phase C-4) |
| [`wen-meta/`](wen-meta/M4-SELF-PROOF-REPORT.md) | Bracketed Wall-4 self-proofs (`6` modules) | [`../wen4-archive/wen4-meta/`](../wen4-archive/wen4-meta/层次代数.wen4) (`6` Wall-4 `理二 > 理一` `.wen4` modules targeting `daoli-kernel-v2`, `60` main theorems — later archived in Phase C-4) |
| [`wen-kernel/`](wen-kernel/bundle.mjs) | Bracketed self-hosted v1 kernel | [`../wen4-archive/wen4-kernel/`](../wen4-archive/wen4-kernel/verify_wen4_kernel_src.py) (`6` pure bracketless `daoli-kernel-v2` mirror modules, `66/66` core routines — later archived in Phase C-2, replaced by `daoli-verdict-wasm` & `daoli-kernel-v2`) |
| [`wen-compiler/`](wen-compiler/main.wen) | Bracketed self-hosted v1 compiler | [`../wen4-archive/wen4-compiler/`](../wen4-archive/wen4-compiler/verify_wen4_compiler_src.py) (`6` pure bracketless 6-stage compiler modules, `43/43` pipeline routines) + [`../wen4-archive/daoli-wen4-exec/`](../wen4-archive/daoli-wen4-exec/Cargo.toml) (later archived in Phase C-2, replaced by `daoli-wen-m0` & `daoli-verdict-wasm`) |
| [`wen-sitop/`](wen-sitop/) | Legacy `04c` situation-operator mirror | [`../wen4-archive/wen4-seed-spec/`](../wen4-archive/wen4-seed-spec/种机五律.wen4) (`3` pure bracketless Seed/Precond/FullGlyphDelta modules — later archived in Phase C-4) + [`../../crates/daoli-seed/`](../../crates/daoli-seed/Cargo.toml) |
| [`wen-becoming/`](wen-becoming/) | Exhaustive `Becoming.Kernel.*` theorem mirror | [`../wen4-archive/wen4-li/`](../wen4-archive/wen4-li/文理四律.wen4) + [`../../../formal/Dao/Core/`](../../../formal/Dao/Core.lean) |
| [`wen-ideal/`](wen-ideal/) | Legacy Ideal Wen MDL workshop | [`../../tests/wen4_corpus/`](../../tests/wen4_corpus/verify_wen4_corpus.py) (`16` bracketless benchmarks) + [`../../spec/wen4_grammar_v1.json`](../../spec/wen4_grammar_v1.json) |
| [`wen-equivalence/`](wen-equivalence/) | Legacy `Becoming` ↔ Wen 3.0 bridge harness | [`../../crates/daoli-wen4-goal/`](../../../history/wen-legacy-archive-20261226/crates/daoli-wen4-goal/Cargo.toml) × [`../../crates/daoli-wen4-elab/`](../../history/wen4-archive/crates/daoli-wen4-elab/Cargo.toml) × [`../../crates/daoli-kernel-v2/`](../../crates/daoli-kernel-v2/Cargo.toml) (`"DGOAL\x02"` × `"DCERT\x02"` + native `export_v2_to_lean4`) |

## Retained Regression Anchors (Untouched Outside Archive)

- `wen/crates/daoli-kernel/` & `wen/web/dist/daoli_kernel_wasm.wasm` (frozen v1 dual-referee anchor)
- `wen/web/living_workbench.mjs` & `wen/web/seed_workbench.*` (backward-compatible SLA-6 regression workbenches)
- `wen/examples/` (frozen `include_str!` regression fixtures referenced by `wen/crates/daoli-elab/tests/slot_dispatch_suite.rs` and `wen/tests/test_stage0_wasm.mjs`)
