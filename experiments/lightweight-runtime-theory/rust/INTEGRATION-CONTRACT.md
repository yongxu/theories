# Integration Contract — `daoli-lrt` / `daoli-lrt-wasm` (`PP7`)

## Architecture Invariants
1. **Core crate (`daoli-lrt`):** `#![no_std]` + `extern crate alloc`, `#![forbid(unsafe_code)]`, zero floating-point types or operations, zero external crate dependencies.
2. **WASM ABI crate (`daoli-lrt-wasm`):** Compiles cleanly to `wasm32-unknown-unknown` with `0` WASI/host imports (`WebAssembly.Module.imports(mod).length === 0`). Uses a fixed `4 MiB` bump arena on `wasm32`.
3. **Host ABI Exports:**
   - `daoli_alloc(len: u32) -> u32`
   - `daoli_reset() -> ()`
   - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` returning `((out_ptr as u64) << 32) | (out_len as u64)`.

## Operations (`Ops 0..6`)
- **`Op 0` (`meta`):** Returns `ok`, `engine`, `version`, `abi`, `imports_count: 0`, `no_std: true`, `no_float: true`, `ops: [1..6]`.
- **`Op 1` (`tier_route`):** Evaluates slot-scoped dual-taint & Tier-1/Tier-2 routing (`FineGrainedTaint` + `DualTaintAndDAG`), blocking borrowed-ID attacks and preserving benign external-read-and-act calls (`sibling_ctx_tainted: true`).
- **`Op 2` (`dag_step`):** Evaluates arbitrary `k`-hop BFS alias reachability over `edges` from `tainted_roots` to `query_target` (`dag_taint_reaches_k_hop`).
- **`Op 3` (`post_commit_lease`):** Executes single-writer serialized post-commit reserve lease vs. stale-snapshot concurrency (`post_commit_lease_preserves_floor_inductive`).
- **`Op 4` (`ville_step`):** Evaluates scaled-integer discrete Ville anytime e-process (`discrete_ville_anytime_bound`) plus competing-clocks RLHF rollback feasibility (`rollback_viable_iff_margin_exceeds_lag` / `discrete_wald_chernoff_snr_sample_lower_bound`).
- **`Op 5` (`rlhf_lineage_admit`):** Filters replay items across checkpoint rollback, quarantining synthetic self-replay items (`rollback_plus_external_reanchor_blocks_repeat_hack`).
- **`Op 6` (`trace_eval`):** Evaluates full multi-turn trajectories combining slot-scoped dual taint, incremental DAG reachability, Tier-2 escalation, and post-commit reserve lease in one invocation.
