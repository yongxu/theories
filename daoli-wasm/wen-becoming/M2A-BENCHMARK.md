# Milestone M2a Benchmark Report (`观盲.wen` & `验界.wen`)

## Status & Verification Scope

- **Active Hold (`EXACT_LEAN=0` / `BO10`)**: All WASM elaboration (`daoli-elab` + `daoli-goal`), frozen `daoli-kernel` `op 1` & `op 2` verification, Lean 4 export generation (`WenExport/*.lean`), and static non-vacuity/zero-axiom audits (`WenEquivalence/*.lean`) were executed and passed via `verify_m2a.py --no-lean`.
- **Pending `BO10` slot**: Live `lean -DwarningAsError=true` `#print axioms` execution on `WenExport/{FirewallExport,ModalExport}.lean` and `WenEquivalence/{FirewallEquiv,ModalEquiv}.lean` is ready in `check_wen_equivalence.py` and deferred until `@coordinator` clears `BO10`.

## Pipeline & Kernel Integrity

| Artifact | Origin / Verification | `dcert` | `goal_dcert` | Frozen `op 1` (`S1`) | Lean Export (`op 2`) |
| --- | --- | ---: | ---: | --- | ---: |
| `验界.wen` (`FinitePrefixFirewall`) | `daoli-goal` (`ok: true`) | `22,196 B` | `4,899 B` | `3,696` steps / `654,560 B` arena | `17,020 B` (`7` thms) |
| `观盲.wen` (`Becoming.Kernel.Modal`) | `daoli-goal` (`ok: true`) | `128,479 B` | `23,230 B` | `21,239` steps / `3,304,296 B` arena | `102,249 B` (`49` thms) |

- Frozen `daoli_kernel_wasm.wasm` SHA-256 verified: `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`.
- `FirewallExport.lean` SHA/content and `ModalExport.lean` SHA/content match deterministic frozen `op 2` output byte-for-byte with `0` `sorry`, `0` `axiom`, and `#print axioms` checks present.

## Honest Compression & Coverage Metrics

| Suite | Theorems | Total LOC (Lean → Wen) | Code LOC (Lean → Wen) | Total UTF-8 Bytes (Lean → Wen) | Code UTF-8 Bytes (Lean → Wen) | Total Tokens (Lean → Wen) | Code Tokens (Lean → Wen) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `FinitePrefixFirewall` (`验界.wen`) | **6 / 6 (100%)** | `105 → 40` (**2.62x**) | `44 → 32` (**1.38x**) | `6,059 → 4,822` (**1.26x**) | `2,578 → 4,639` (`0.56x`) | `1,533 → 1,622` (`0.95x`) | `752 → 1,601` (`0.47x`) |
| `Becoming.Kernel.Modal` (`观盲.wen`) | **48 / 67 (71.6%, all 5 sections)** | `737 → 179` (**4.12x**) | `430 → 174` (**2.47x**) | `43,013 → 30,183` (**1.43x**) | `24,698 → 29,837` (`0.83x`) | `13,129 → 11,564` (**1.14x**) | `8,379 → 11,501` (`0.73x`) |

### Coverage & Compression Findings (Reported Without Padding)

1. **Why `观盲.wen` contains `48/67` core mother theorems in one file**:
   - All `67/67` theorems of `Modal.lean` individually elaborate with `goal_origin === "daoli-goal"` in two batches (`1..46` and `deps + 47..67`), **however** `daoli_elab_wasm.wasm` hardcodes a `32 MiB` `RequestArena` (`daoli-elab-wasm/src/lib.rs`, frozen/unmodifiable in M2a).
   - Combining elaboration + `daoli-goal` verification + JSON `[byte, ...]` `dcert` serialization inside that `32 MiB` arena panics (`unreachable`) around `~131 KB` `dcert`.
   - Keeping **48/67 core mother theorems** across **all 5 sections** (`Box`/`Closed` 8/8, Indistinguishability/Summaries 9/15, `ParamIndep` 6/12, `Gfp`/Step Viability/`BestSound` 13/14, `Diamond`/`Lfp`/`relClosure` 12/18) with a sink-only `Modal_all` dependency root yields `128,479 B` `dcert`, fitting comfortably in a single `daoli_elab_wasm` call (`ok: true`, `goal_origin: "daoli-goal"`) and exporting all 48 theorems + `Modal_all` via frozen `op 2`.
2. **Why UTF-8 byte & token ratios are `< 1.5x` on code metrics despite `2.62x`–`4.12x` total LOC compression**:
   - **Universe polymorphism works** end-to-end (`Box.{u}`, `Prod.{u, v}`, `Process.{u, v}`, `Trace.{u, v}`, `merged_refutes_judge.{u, v, w, x}`), so missing universe polymorphism did *not* block equivalence.
   - Instead, `daoli-elab` / `daoli-goal` currently lacks (a) `variable`/`section` binder hoisting (`S`, `R`, `P` repeated on every `律`), (b) implicit `{...}` type inference and `⟨...⟩` constructor sugar (`Exists.mk.{succ u} (由 U 至 命) _ K` instead of `⟨K, ...⟩`), and (c) Wen CJK keywords (`为`, `由`, `至`, `命`, `即`, `凡`) cost 3 UTF-8 bytes/char vs 1-byte ASCII in Lean.

## Structural Zero-Axiom `↔` Equivalence Bridge

- `WenEquivalence/FirewallEquiv.lean`: pure `Init`-only Lean 4 (`set_option autoImplicit false`, `0` axioms, `0` `sorry`) bridging `DBool ↔ Bool`, `DNat ↔ Nat`, `DEq ↔ Eq`, `DAnd ↔ And`, `dnot ↔ Not`, `Exists ↔ Exists`, `Box`/`Closed` ↔ `Becoming.Kernel.Modal.{Box,Closed}`, proving `_wen_witness`, `_becoming_witness`, and non-vacuous structural `_equiv : wen_stmt ↔ becoming_stmt` for all **6/6** `FinitePrefixFirewall` theorems.
- `WenEquivalence/ModalEquiv.lean`: pure `Init`-only Lean 4 (`set_option autoImplicit false`, `0` axioms, `0` `sorry`) bridging `DNat`, `DEq`, `DAnd`, `dnot`, `Exists`, `Prod ↔ ×`, `List ↔ List`, `Process ↔ Becoming.Process`, `Trace ↔ Becoming.Trace`, `Le ↔ Nat.le`, and all 16 Modal definitions (`Box`, `Closed`, `procStepRel`, `fiberDecode`, `ContextEq`, `ExactSummary`, `ParamIndep`, `MonotoneOp`, `PostFixed`, `Gfp`, `guardBoxOp`, `SoundFor`, `BestSound`, `Diamond`, `PreFixed`, `Lfp`, `relClosure`), proving `_wen_witness`, `_becoming_witness`, and non-vacuous structural `_equiv` for all **48/48** exported `Modal` theorems.

## Reproduction

```bash
# Under EXACT_LEAN=0 hold (WASM + daoli-goal + frozen op1/op2 + static equivalence audit):
EXACT_LEAN=0 LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2a.py --no-lean

# Post-BO10 full verification (adds lean -DwarningAsError=true + #print axioms):
LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2a.py
```
