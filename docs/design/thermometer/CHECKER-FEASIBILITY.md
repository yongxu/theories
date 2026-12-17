# Independent Lean Checker Feasibility Note (`leanchecker` vs `nanoda` / `comparator`)

**Status:** Phase 1 feasibility check complete (`$0 GPU`, zero edits to Lean kernel config).

## 1. Local Toolchain Inventory (Verified on Disk)

- **Repository toolchain pin** ([`formal/lean-toolchain`](../../../formal/lean-toolchain)): `leanprover/lean4:v4.30.0-rc2`.
- **`leanchecker` installed locally inside `~/.elan`:**
  - Pinned toolchain binary: `~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/leanchecker` (matched to `.olean` artifacts compiled under `formal/lakefile.toml`).
  - Default host toolchain binary: `~/.elan/toolchains/leanprover--lean4---v4.37.0/bin/leanchecker` (version mismatch with `v4.30.0-rc2` artifacts; never invoke bare `~/.elan/bin/leanchecker` outside `lake env`).
- **Independent external kernel / comparator tools NOT installed locally:**
  - `nanoda`: not found on `PATH`.
  - `comparator`: not found on `PATH`.
  - `lean4checker`: not found on `PATH` (functionality folded into `leanchecker` in upstream Lean 4).

## 2. What `leanchecker` Establishes — and What Remains Open

| Assurance Dimension | `lake build` (`lean`) | `lake env leanchecker` | External Kernel (`nanoda`) + `comparator` |
|---|---|---|---|
| **Kernel implementation independence** | Same C++ Lean kernel | Replays exported env through Lean's kernel family (not an independent Rust/external reimplementation) | **Independent** second kernel + trusted export boundary |
| **Axiom & elaborator soundness** | Runs `Lean.Elab` (axiom check runs separately via `formal/lakefile.toml` `test_driver` `./lakew test`, not ordinary `lake build`) | Re-checks compiled `.olean` environment against kernel rules | Verifies elaborated theorem declaration without trusting elab extensions |
| **Human statement fidelity** | No (only proves whatever statement was written) | No | Partial via `comparator` diff, still requires human review (`验 ⊭`) |

## 3. Honest Trust Classification in Open Mirror

Per [`mirror/receipt_adapters.py`](../../../mirror/receipt_adapters.py) and [`empirical/mirror/real-repo-incidents-v2/RESULTS.md`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md):

1. Lean `v4.30.0-rc2` declarations checked only by `lean` / `Axioms.lean` (or `leanchecker`) remain classified as **`SINGLE_KERNEL_CHECKED`**, **never** `VERIFIED_INDEPENDENT_KERNEL` / `INDEPENDENT_DUAL_KERNEL`.
2. Dual-WASM runtime receipts (`wen4_compiler_stage2.wasm` + `daoli_seed_wasm.wasm`) achieve **`INDEPENDENT_DUAL_KERNEL`** *only* over their lowered typed footprints (`L4`), not over natural-language claims.
3. Installing and pinning a compatible `nanoda` + `comparator` build for Lean `v4.30.0-rc2` against a single small module (e.g., `Dao.Alignment.TimelyObservation`) is scoped as a bounded Phase 2 engineering task rather than simulated or overstated in Phase 1.
