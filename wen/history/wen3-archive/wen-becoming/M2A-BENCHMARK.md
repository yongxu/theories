# Milestone M2a Benchmark Report (`验界.wen` & `观盲.wen`, Wave 3)

## Status & Verification Scope

- **Pre-BO10 Offline Verified (`EXACT_LEAN=0`, dual-kernel WASM + static audit PASS)**: All WASM elaboration (`daoli_elab_wasm` + `daoli-goal`), dual-kernel `op 1` & `op 2` cross-verification (frozen `daoli_kernel_wasm.wasm` AND self-hosted `wen-kernel.wasm` compiled from `./daoli-wasm/wen-kernel/bundle.mjs` via `wen-stage2.wasm` with `0` imports and `WebAssembly.validate=true`), deterministic Lean 4 export matching (`WenExport/{Firewall,Modal}Export.lean`), and pure `Init`-only static non-vacuity/zero-axiom audits (`WenEquivalence/{Firewall,Modal}Equiv.lean`, `bad_refs = 0`, zero `propext`/`funext`/`simp`/`sorry`/`axiom`/`Mathlib`) passed 100% via `verify_m2a.py --no-lean`.
- **Live Lean compilation (`lean -DwarningAsError=true`)**: Deferred to `BO10` under the `EXACT_LEAN=0` hold.

## Dual-Kernel Pipeline & Integrity Receipts

- Frozen `daoli_kernel_wasm.wasm` (`178,251 B`): SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`.
- Self-hosted `wen-kernel.wasm` (`194,449 B`, `0` imports, `WebAssembly.validate=true`): SHA-256 `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4`.

| Artifact | Origin / Verdict | `DCERT\x01` | `goal_dcert` | Dual-Kernel `op 1` (`S1`) MATCH & SHA-256 | Dual-Kernel `op 2` Export |
| --- | --- | ---: | ---: | --- | ---: |
| `验界.wen` (`FinitePrefixFirewall`) | `daoli-goal` (`ok: true`) | `22,524 B` | `3,564 B` | `root_id=54`, `3,606` steps / `702,696 B` arena (`b1c4c1a0...51442e0`) | `17,268 B` (`10` exported) |
| `观盲.wen` (`Becoming.Kernel.Modal`) | `daoli-goal` (`ok: true`) | `315,874 B` | `19,573 B` | `root_id=185`, `51,275` steps / `7,812,336 B` arena (`0463a417...4a3d5b1`) | `260,589 B` (`91` exported) |

- Both `WenExport/FirewallExport.lean` and `WenExport/ModalExport.lean` match deterministic dual-kernel `op 2` output byte-for-byte with `0` `sorry`, `0` `axiom`, and `0` `Mathlib`.

## Honest Compression & Coverage Metrics (Wave 1 vs Wave 3 vs Lean 4)

### Wave 3 vs Lean 4 Source

| Suite | Theorems | Total LOC (Lean → Wen) | Code LOC (Lean → Wen) | Total UTF-8 Bytes (Lean → Wen) | Code UTF-8 Bytes (Lean → Wen) | Total Tokens (Lean → Wen) | Code Tokens (Lean → Wen) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `FinitePrefixFirewall` (`验界.wen`) | **6 / 6 (100%)** | `105 → 41` (**2.56x**) | `44 → 36` (**1.22x**) | `6,059 → 2,714` (**2.23x**) | `2,691 → 2,640` (**1.02x**) | `1,379 → 1,119` (**1.23x**) | `709 → 1,100` (`0.64x`) |
| `Becoming.Kernel.Modal` (`观盲.wen`) | **75 / 75 (100%)** | `871 → 308` (**2.83x**) | `536 → 293` (**1.83x**) | `49,862 → 28,621` (**1.74x**) | `31,366 → 28,315` (**1.11x**) | `13,828 → 11,354` (**1.22x**) | `9,232 → 11,269` (`0.82x`) |

### Wave 1 vs Wave 3 Comparison (`compress-v2`: `域.{u}`, `{...}`, `⟨a, b⟩`, `拆/立/推`, `->`)

| Suite | Wave 1 Theorems | Wave 3 Theorems | Wave 1 Bytes / Tokens | Wave 3 Bytes / Tokens | Per-Theorem Density (W1 → W3) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `FinitePrefixFirewall` (`验界.wen`) | `6 / 6 (100%)` | **6 / 6 (100%)** | `4,827 B` / `1,621` tok | **`2,714 B` / `1,119` tok** | `804.5 → 452.3 B/thm` (**1.78x**), `270.2 → 186.5 tok/thm` (**1.45x**) |
| `Becoming.Kernel.Modal` (`观盲.wen`) | `48 / 67 (71.6%)` | **75 / 75 (100%)** | `30,266 B` / `11,590` tok | **`28,621 B` / `11,354` tok** | `630.5 → 381.6 B/thm` (**1.65x**), `241.5 → 151.4 tok/thm` (**1.60x**) |

### Coverage & Compression Findings (Reported Without Padding)

1. **Full `75 / 75` (`100%`) `Modal.lean` coverage in a single `观盲.wen` file**:
   - Expanding from Wave 1's `48/67` to **all `75/75` theorems** across all 6 sections (`Box`/`Closed` 8/8, Indistinguishability/Summaries 15/15, `ParamIndep` 12/12, `Gfp`/Step Viability/`BestSound` 14/14, `Diamond`/`Lfp`/`relClosure` 18/18, and `FiberSplit` 8/8) elaborates cleanly in the `128 MiB` `daoli_elab_wasm` arena (`315,874 B` `dcert`, `goal_origin === "daoli-goal"`), AND remains compatible with the W2-2 single-file stress splice (`test_wen6_w2_compress.mjs`).
   - Using Wave 3 `compress-v2` syntax (`域.{u}` hoisting, `{...}` implicit arguments, `⟨a, b⟩` constructor sugar, `拆`/`立`/`推` tactics, and `->` arrows) fits **56% more theorems (`+27`)** into **fewer total UTF-8 bytes (`28,621 B < 30,266 B`) and tokens (`11,354 < 11,590`)** than Wave 1's partial file.
2. **Honest byte & token gap vs Lean 4**:
   - `验界.wen` exceeds `2x` vs Lean on both total LOC (**2.56x**) and total UTF-8 bytes (**2.23x**).
   - `观盲.wen` achieves **2.83x** total LOC and **1.74x** total UTF-8 bytes vs Lean `Modal.lean`, while total tokens (`1.22x`) and code tokens (`0.82x`) remain constrained by explicit `Type u` arguments on `定` (`daoli-goal` requires explicit `Type` parameters on definitions like `Closed`, `ParamIndep`, `FiberSplit`), explicit universe annotations (`@{...}`), and explicit `Modal_all` dependency sink references (`~1.6 KB`).

## Structural Zero-Axiom `↔` Equivalence Bridges (`81/81` = `100%`)

- `WenEquivalence/FirewallEquiv.lean`: pure `Init`-only Lean 4 (`set_option autoImplicit false`, `0` `propext`/`funext`/`simp`/`sorry`/`axiom`), `bad_refs = 0`, `6/6` `_equiv` theorems, `#print axioms` = `18`.
- `WenEquivalence/ModalEquiv.lean`: pure `Init`-only Lean 4 (`set_option autoImplicit false`, `0` `propext`/`funext`/`simp`/`sorry`/`axiom`), `bad_refs = 0`, **`75/75` (`100%`)** `_equiv` theorems bridging `DNat`, `DEq`, `DAnd`, `DOr ↔ ∨`, `dnot`, `Exists`, `Prod ↔ ×`, `List ↔ List`, `Mem ↔ ∈`, `Dec ↔ Decidable`, `Process ↔ Generative.Process`, `Trace ↔ Generative.Trace`, `Le ↔ Nat.le`, and all 20 Modal definitions (`Box`, `Closed`, `procStepRel`, `fiberDecode`, `quotRel`, `ContextEq`, `ExactSummary`, `ParamIndep`, `MonotoneOp`, `PostFixed`, `Gfp`, `guardBoxOp`, `SoundFor`, `BestSound`, `Diamond`, `PreFixed`, `Lfp`, `relClosure`, `seqRel`, `FiberSplit`), `#print axioms` = `81`.

## Reproduction

```bash
# Under EXACT_LEAN=0 hold (daoli-elab + daoli-goal + dual-kernel op1/op2 + static audit):
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2a.py --no-lean

# Post-BO10 full verification (adds lean -DwarningAsError=true + #print axioms):
LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2a.py
```
