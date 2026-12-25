# Archived Stage-0 `classical/art` Prototype

This directory archives the Stage-0 single-domain self-map prototype (`classical/art/*`) previously housed inside `wen/crates/daoli-wen-skin`.

- **Salvage ref (pre-archive snapshot):** `refs/salvage/wen-skin-art-pre-archive-20261225` (commit `ba3773430a22ba61479bb2ffe52af021227e32ba`)
- **Why archived:** Stage-0 `art` was a fixed single-domain prototype for authored definitions, pointwise equations, and proofs on self-maps, with zero external callers in the live workspace. It was superseded by the general dependent-type authoring and self-extension layer (`daoli-wen-skin::classical::general`). See [`docs/design/wen-unification/WEN-SOUL-AND-GENERAL-COMPILER.zh.md`](../../../docs/design/wen-unification/WEN-SOUL-AND-GENERAL-COMPILER.zh.md).

## Contents

- `ART.zh.md` — original Stage-0 design notes
- `src/` — 18 Rust modules previously under `wen/crates/daoli-wen-skin/src/classical/art/`
- `examples/wen_art.rs` — standalone example/WASM entrypoint (previously built with `--example wen_art`)
- `tests/` — 7 art-only integration test files (`art.rs`, `carry.rs`, `make.rs`, `order.rs`, `reading.rs`, `readings_all.rs`, `rules.rs`)

These files are kept as a read-only historical record and are not part of the Cargo workspace build. To build or run them again, check out `refs/salvage/wen-skin-art-pre-archive-20261225`.
