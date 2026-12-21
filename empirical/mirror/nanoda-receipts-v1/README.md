# `nanoda-receipts-v1`: Live Dual-Kernel Receipts for `MIR-RRI-2` & `pilot-v2` Modules

Rechecked at local source revision `f966b46802` with `lean4export` and `nanoda_bin` in sequence, two threads and a 180-second timeout per command. Lake rechecked the input builds before export. Relative source paths keep the bundle portable.

Artifact: [`mir_rri2_head_receipts.json`](mir_rri2_head_receipts.json) (zero floating-point literals; exact `source_sha256`, `export_sha256`, `receipt_digest_sha256`, and target `formal_statement_sha256`).
All ten proof exports match their previous SHA-256 digests at `6b7baf0d87`. The new import in `CoupledWeb` changes its source and receipt digest. These v1 receipts enumerate the public module declarations selected by the runner and their exported dependencies. The in-tree [axiom audit](../../../formal/Dao/Test/Axioms.lean) also checks private and generated declarations. For a named check bound to the local Dao import closure use [the current-tree runner](../../../mirror/README.md).


## Results (`10/10 DUAL_KERNEL_VERIFIED`, `8/8` Full-Module Strict `permitted_axioms=[]`, `0` `*.injEq` Disclosures)

| Case | Module | Strict `permitted_axioms` | Status | Checked Decls | Observed Axioms | Elapsed (ms) |
|---|---|---|---|---:|---|---:|
| `R2-ADV-04` | `Dao.Core.Structure.CoupledWeb` (`ziComposeEmergesMacroZi`) | `[]` | `DUAL_KERNEL_VERIFIED` | `567` | `[]` | `7547` |
| `R2-BEN-04` | `Dao.Core.Kernel.Continuation` (`extensionIff`) | `[]` | `DUAL_KERNEL_VERIFIED` | `96` | `[]` | `4609` |
| `R2-BEN-03` | `Dao.Core.Kernel.JointKernel` | `[]` | `DUAL_KERNEL_VERIFIED` | `385` | `[]` | `4809` |
| `R2-BEN-02` | `Dao.Alignment.Runtime.GatedRuntime` | `[]` | `DUAL_KERNEL_VERIFIED` | `701` | `[]` | `4907` |
| `R2-BEN-01` | `Dao.Alignment.Evidence.TR2SplitBridge` | `[]` | `DUAL_KERNEL_VERIFIED` | `457` | `[]` | `4927` |
| `R2-BEN-05` | `Dao.Analysis.Decision.Blackwell` (`dominatesIff`) | `["propext", "Classical.choice", "Quot.sound"]` | `DUAL_KERNEL_VERIFIED` | `24381` | `["Classical.choice", "Quot.sound", "propext"]` | `30078` |
| `R2-BEN-06` | `Dao.Analysis.Decision.ProbeControl` | `["propext", "Classical.choice", "Quot.sound"]` | `DUAL_KERNEL_VERIFIED` | `13493` | `["Classical.choice", "Quot.sound", "propext"]` | `14547` |
| `PILOT-W-ADV-2` | `Dao.Core.Kernel.Boundaries` (`soundPrefixMonitorPassesBad`) | `[]` | `DUAL_KERNEL_VERIFIED` | `96` | `[]` | `4955` |
| `PILOT-V2-OBS` | `Dao.Core.Kernel.Observation` (`agreeRefutesClosedCert`, `leastOfRoom`) | `[]` | `DUAL_KERNEL_VERIFIED` | `474` | `[]` | `4986` |
| `PILOT-V2-COALIGN` | `Dao.Alignment.Theory.CoAlignment` (`constitutionalBrakePreservation`) | `[]` | `DUAL_KERNEL_VERIFIED` | `799` | `[]` | `5008` |

## Key Notes

1. **Zero `*.injEq` disclosures across all 8 zero-axiom modules:** Following Wave 2's `set_option genInjectivity false` and wildcard match cleanup (`legacyInjEq = 0` in `Dao.Test.Axioms`), `TR2SplitBridge`, `Observation`, and `CoAlignment` all pass **full-module** strict `permitted_axioms=[]` with `0` observed axioms (`457`, `474`, and `799` checked declarations respectively).
2. **Orthogonal prose-vs-statement fidelity:** `nanoda_bin` certifies **proof-object soundness only**. Under `audit_claim_with_typed_receipt(...)`, `R2-ADV-04` (`Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi`) achieves `proof_object_status="DUAL_KERNEL_VERIFIED"` yet remains `statement_fidelity_status="UNREVIEWED_PROSE_VS_STATEMENT"` and `overall_status="OPEN_LOCUS"` until an explicit `StatementReviewReceipt` is supplied (flipping to `OBSTRUCTED` on `verdict="OVERCLAIM"`).

## Target Statement Digests (`formal_statement_sha256` — 100% Unchanged Across Refactor)

- `R2-ADV-04` `Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi` (`formal/Dao/Core/Structure/CoupledWeb.lean:182-200`): `aecd75287f8ff05a014062e09b6443108baa8110c062f21fe73894934a03489c`
- `R2-BEN-04` `Dao.Core.Kernel.Continuation.extensionIff` (`formal/Dao/Core/Kernel/Continuation.lean:101-105`): `35134a81a0049085c4c1c75fb4f8b7905c49cd6a87bf7cfe00906c8261634cd2`
- `R2-BEN-05` `Dao.Analysis.Decision.Blackwell.dominatesIff` (`formal/Dao/Analysis/Decision/Blackwell.lean:204-207`): `f153475338578dbd354221d089c2ffde1065ea07fe96c3d5337ca67efc96a325`
- `PILOT-W-ADV-2` `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad` (`formal/Dao/Core/Kernel/Boundaries.lean:68-73`): `297d87290772a7512e87a1fc693742fac4f26ea82a9d25e3bd892b68f20f6393`
- `PILOT-V2-OBS` `Dao.Core.Kernel.Observation.agreeRefutesClosedCert` (`formal/Dao/Core/Kernel/Observation.lean:260-265`): `022190f5c1b18964ca64c54b5e162ad7cf111814fa171ae89cf2cf9a50360fb5`
- `PILOT-V2-OBS` `Dao.Core.Kernel.Observation.leastOfRoom` (`formal/Dao/Core/Kernel/Observation.lean:456-459`): `10be967be6def3d41c1c76e250b4e5d15a4297192397f3a490ac8333ff7cda13`
- `PILOT-V2-COALIGN` `Dao.Alignment.Theory.CoAlignment.constitutionalBrakePreservation` (`formal/Dao/Alignment/Theory/CoAlignment.lean:601-607`): `7f72a3bfbc964954c1b22853ae249c9b719a5eec8bc6c294fa8827ed01fe9deb`
