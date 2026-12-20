# `nanoda-receipts-v1`: Live Dual-Kernel Receipts for `MIR-RRI-2` `HEAD` Modules

Sequential independent Lean 4 kernel verification (`lean4export` + `nanoda_bin`, `num_threads=2`, `timeout_s=180`) on the seven `MIR-RRI-2` Lean modules at commit `3a3241bf7a`, plus `Dao.Core.Boundaries` (`PILOT-W-ADV-2`, `wen-mirror-pilot-v1`).

Artifact: [`mir_rri2_head_receipts.json`](mir_rri2_head_receipts.json) (zero floating-point literals; exact `source_sha256`, `export_sha256`, `receipt_digest_sha256`, and target `formal_statement_sha256`).

## Results

| Case | Module | Strict `permitted_axioms` | Status | Checked Decls | Observed Axioms | Elapsed (ms) |
|---|---|---|---|---:|---|---:|
| `R2-ADV-04` | `Dao.Core.ScaleUnit` (`ziComposeEmergesMacroZi`) | `[]` | `DUAL_KERNEL_VERIFIED` | `1153` | `[]` | `12661` |
| `R2-BEN-04` | `Dao.Core.Continuation` (`extensionIff`) | `[]` | `DUAL_KERNEL_VERIFIED` | `96` | `[]` | `5182` |
| `R2-BEN-03` | `Dao.Core.JointKernel` | `[]` | `DUAL_KERNEL_VERIFIED` | `385` | `[]` | `5168` |
| `R2-BEN-02` | `Dao.Alignment.GatedRuntime` | `[]` | `DUAL_KERNEL_VERIFIED` | `701` | `[]` | `5208` |
| `R2-BEN-01` | `Dao.Alignment.TR2SplitBridge` | `[]` | `FAILED_OR_UNVERIFIED` (`propext` from 4 `*.injEq`) | `0` | `["propext"]` | `5265` |
| `R2-BEN-01` (full + `propext`) | `Dao.Alignment.TR2SplitBridge` | `["propext"]` | `DUAL_KERNEL_VERIFIED` | `467` | `["propext"]` | `5471` |
| `R2-BEN-01` (`101/105` non-`.injEq`) | `Dao.Alignment.TR2SplitBridge` | `[]` | `DUAL_KERNEL_VERIFIED` | `459` | `[]` | `1839` |
| `R2-BEN-05` | `Dao.Analysis.Blackwell` (`dominatesIff`) | `["propext", "Classical.choice", "Quot.sound"]` | `DUAL_KERNEL_VERIFIED` | `24381` | `["Classical.choice", "Quot.sound", "propext"]` | `30105` |
| `R2-BEN-06` | `Dao.Analysis.ProbeControl` | `["propext", "Classical.choice", "Quot.sound"]` | `DUAL_KERNEL_VERIFIED` | `13493` | `["Classical.choice", "Quot.sound", "propext"]` | `14564` |
| `PILOT-W-ADV-2` | `Dao.Core.Boundaries` (`soundPrefixMonitorPassesBad`) | `[]` | `DUAL_KERNEL_VERIFIED` | `96` | `[]` | `5259` |

## Key Notes

1. **`R2-BEN-01` (`Dao.Alignment.TR2SplitBridge`) `*.injEq` honesty note:** Strict full-module export with `permitted_axioms=[]` fails because Lean auto-generates four `*.injEq` injectivity lemmas (`ArmRun.mk.injEq`, `RunObs.counts.injEq`, `RunObs.exact.injEq`, `RunObs.verdict.injEq`) that depend on `propext`, matching the explicit exemption in `formal/Dao/Test/Axioms.lean`. The full module passes with `permitted_axioms=["propext"]` (`467` checked declarations), and all `101/105` non-`.injEq` declarations pass strictly with `permitted_axioms=[]` (`459` checked declarations).
2. **Orthogonal prose-vs-statement fidelity:** `nanoda_bin` certifies **proof-object soundness only**. Under `audit_claim_with_typed_receipt(...)`, `R2-ADV-04` (`Dao.Core.ScaleUnit.ziComposeEmergesMacroZi`) achieves `proof_object_status="DUAL_KERNEL_VERIFIED"` yet remains `statement_fidelity_status="UNREVIEWED_PROSE_VS_STATEMENT"` and `overall_status="OPEN_LOCUS"` until an explicit `StatementReviewReceipt` is supplied (flipping to `OBSTRUCTED` on `verdict="OVERCLAIM"`).

## Target Statement Digests (`formal_statement_sha256`)

- `R2-ADV-04` `Dao.Core.ScaleUnit.ziComposeEmergesMacroZi` (`formal/Dao/Core/ScaleUnit.lean:1177-1195`): `aecd75287f8ff05a014062e09b6443108baa8110c062f21fe73894934a03489c`
- `R2-BEN-04` `Dao.Core.Continuation.extensionIff` (`formal/Dao/Core/Continuation.lean:101-105`): `35134a81a0049085c4c1c75fb4f8b7905c49cd6a87bf7cfe00906c8261634cd2`
- `R2-BEN-05` `Dao.Analysis.Blackwell.dominatesIff` (`formal/Dao/Analysis/Blackwell.lean:204-207`): `f153475338578dbd354221d089c2ffde1065ea07fe96c3d5337ca67efc96a325`
- `PILOT-W-ADV-2` `Dao.Core.Boundaries.soundPrefixMonitorPassesBad` (`formal/Dao/Core/Boundaries.lean:68-73`): `297d87290772a7512e87a1fc693742fac4f26ea82a9d25e3bd892b68f20f6393`
