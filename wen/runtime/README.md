# `daoli-wasm/runtime/daoli_host.mjs`

Zero-npm ES module WASM host shared across Node 23 (`fs`/stdio) and Browser Web Workers (`fetch`/`Uint8Array`).

- **0-import / 0-float / 4-export ABI enforcement** on every module load (`memory`, `daoli_alloc`, `daoli_reset`, `daoli_invoke`).
- **Instantiates once & caches** WASM modules per resolved path/stat or module alias.
- **Node 23 CLI modes**:
  - `node daoli_host.mjs` (or `--server`): persistent NDJSON stdio server (zero per-call Node spawn).
  - `node daoli_host.mjs --batch`: single-shot JSON-array batch execution.
  - `node daoli_host.mjs --single`: single-shot JSON-object execution.
