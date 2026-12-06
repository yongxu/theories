# Handoff: `WEN2` → `FC1` (`tools/lean_to_dcert/`)

- **From:** `WEN2` (`9eea79dd`, branch `antigravity/wen2-unified-living-surface-20261207`)
- **To:** `FC1` (`21879ea5`, `tools/lean_to_dcert/`)
- **Status:** Active interface lock (`allow_lean: false` on `WEN2`).

## Commitments
1. **`daoli-kernel` v1.1 & `"DCERT\x01"` 100% Frozen:** `daoli-wasm/crates/daoli-kernel/` and `daoli_kernel_wasm.wasm` (`178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`) will NOT be modified in any byte by `WEN2`.
2. **Disjoint Paths:** `WEN2` does NOT touch `tools/lean_to_dcert/`, `Becoming/**`, or `experiments/wall3-fixed-point/lean-dcert-census.json`.
3. **Zero Heavy Lean Contention:** `WEN2` runs zero Lean/Lake builds while `swap > 14 GiB`.
4. **Canonical 文 → Kernel Smoke Link:** `WEN2`'s brace-free classical specimens (`daoli-wasm/examples/wen_living_canon/`) elaborate via `daoli_elab_wasm` to `"DCERT\x01"` verified by `daoli_kernel_wasm` `Op 1` and export 0-axiom Lean 4 without touching `tools/lean_to_dcert/`.
