# `nanoda-receipts-v2`: Full-Module Strict Zero-Axiom Dual-Kernel Receipts for Flagship Alignment & Shengsheng Boundary Modules

Generated at local source revision `8ed3f16edc` (`2026-12-22T09:35:44Z`) via [`generate_receipts.py`](generate_receipts.py) calling `mirror.second_checker.run_second_checker(...)` with `lean4export` (`3.1.0`, Lean `4.30.0-rc2`) and `nanoda_bin` (`0.4.33`) sequentially, `num_threads=2`, `timeout_s=300`, `permitted_axioms=[]`, and `declarations=None` (full-module public declarations and their exported dependencies). Relative source paths keep the bundle portable.

Artifact: [`alignment_boundary_receipts.json`](alignment_boundary_receipts.json) (schema `open-mirror-nanoda-receipts-bundle/v1`; pure integers/strings/booleans, zero floating-point literals, zero absolute home paths; verified offline by [`mirror/tests/test_alignment_boundary_receipts.py`](../../../mirror/tests/test_alignment_boundary_receipts.py)).

## Results (`15/15` Full-Module Strict `permitted_axioms=[]` `DUAL_KERNEL_VERIFIED`)

| Case | Module | Status | Checked Decls | Exported Decls | Observed Axioms | Elapsed (ms) | `export_sha256` (prefix) |
|---|---|---|---:|---:|---|---:|---|
| `BOUNDARY-01` | `Dao.Core.Kernel.FiniteLog` | `DUAL_KERNEL_VERIFIED` | `460` | `64` | `[]` | `68703` | `37b78cbe0e4e` |
| `BOUNDARY-02` | `Dao.Core.Kernel.Boundaries` | `DUAL_KERNEL_VERIFIED` | `96` | `30` | `[]` | `12250` | `cadd578994d7` |
| `BOUNDARY-03` | `Dao.Core.Kernel.BeliefFilter` | `DUAL_KERNEL_VERIFIED` | `617` | `325` | `[]` | `15662` | `7c8f23b259cc` |
| `BOUNDARY-04` | `Dao.Alignment.Theory.CompatCore` | `DUAL_KERNEL_VERIFIED` | `621` | `198` | `[]` | `13252` | `f4b39f64d50e` |
| `BOUNDARY-05` | `Dao.Alignment.Theory.VortexAndRepair` | `DUAL_KERNEL_VERIFIED` | `923` | `305` | `[]` | `14186` | `e352ccae9da9` |
| `BOUNDARY-06` | `Dao.Alignment.Theory.CompatBoundary` | `DUAL_KERNEL_VERIFIED` | `1161` | `227` | `[]` | `17648` | `4cadedfc8e94` |
| `BOUNDARY-07` | `Dao.Alignment.Theory.DecentralizedCompat` | `DUAL_KERNEL_VERIFIED` | `352` | `157` | `[]` | `23832` | `9ad2f00b0541` |
| `BOUNDARY-08` | `Dao.Alignment.Theory.BrakeReview` | `DUAL_KERNEL_VERIFIED` | `259` | `13` | `[]` | `36543` | `922af7422afd` |
| `BOUNDARY-09` | `Dao.Alignment.Theory.CompoundingLockIn` | `DUAL_KERNEL_VERIFIED` | `728` | `153` | `[]` | `25893` | `72f8b7da0bcc` |
| `BOUNDARY-10` | `Dao.Alignment.Theory.EndogenousLockIn` | `DUAL_KERNEL_VERIFIED` | `837` | `94` | `[]` | `17342` | `fbdc999c136f` |
| `BOUNDARY-11` | `Dao.Alignment.Theory.TimelyObservation` | `DUAL_KERNEL_VERIFIED` | `514` | `106` | `[]` | `12828` | `1d54b507f88a` |
| `BOUNDARY-12` | `Dao.Alignment.Theory.CostlyGenerativity` | `DUAL_KERNEL_VERIFIED` | `995` | `278` | `[]` | `15317` | `7c5c3bd50bc9` |
| `BOUNDARY-13` | `Dao.Alignment.Theory.OpenProbeWall` | `DUAL_KERNEL_VERIFIED` | `226` | `60` | `[]` | `17780` | `5a0c86a9f286` |
| `BOUNDARY-14` | `Dao.Alignment.Governance.GovState` | `DUAL_KERNEL_VERIFIED` | `553` | `330` | `[]` | `20968` | `06eaabc06718` |
| `BOUNDARY-15` | `Dao.Alignment.Governance.GovExec` | `DUAL_KERNEL_VERIFIED` | `429` | `11` | `[]` | `10895` | `3b924528db5e` |

Totals: **`8771` checked declarations**, **`0` observed axioms**, **`0` `*.injEq` disclosures**, **`0` `sorryAx`**, **`323099` ms** total wall time across sequential invocations.

Cross-check against `nanoda-receipts-v1`: `Dao.Core.Kernel.Boundaries` reproduces the exact same `export_sha256` (`cadd578994d7…`) and `receipt_digest_sha256` (`580c2be43ba3…`) as `PILOT-W-ADV-2` in [`../nanoda-receipts-v1/mir_rri2_head_receipts.json`](../nanoda-receipts-v1/mir_rri2_head_receipts.json).

## Honest Scope & Limitations

1. **Proof-object soundness only:** `nanoda_bin` verifies proof-object soundness ONLY. Prose-vs-Lean-statement fidelity still requires an explicit `StatementReviewReceipt` (default `statement_fidelity_status="UNREVIEWED_PROSE_VS_STATEMENT"`).
2. **Legacy v1 full-module binding vs current-tree closure binding:** These receipts bind each target module's `source_sha256` and exported proof-term stream (`export_sha256`), enumerating the module's owned non-internal declarations and their exported dependencies (`require_current_tree=False`). They do not carry `current_tree_inputs` import-closure hashes (which `run_second_checker(..., require_current_tree=True)` reserves for explicitly named declarations).
3. **In-tree axiom audit & `*.injEq`:** All 15 modules pass with `permitted_axioms=[]` and `axioms_observed=[]` in `nanoda_bin`. For private/internal generated declarations as well, see [`formal/Dao/Test/Axioms.lean`](../../../formal/Dao/Test/Axioms.lean).

## Reproducing

```sh
python3 -B -O empirical/mirror/nanoda-receipts-v2/generate_receipts.py --num-threads 2 --timeout-s 300
python3 -B -O -m unittest mirror/tests/test_alignment_boundary_receipts.py
```
