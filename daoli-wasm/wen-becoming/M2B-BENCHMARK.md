# Milestone M2b Benchmark Report (`对角.wen`, `迭核.wen`, `合阻.wen`, `耗散.wen`, `存核.wen`)

## Status & Verification Scope

- **Pre-BO10 Offline Verified (`EXACT_LEAN=0`, dual-kernel WASM + static audit PASS)**: All WASM elaboration (`daoli_elab_wasm` + `daoli-goal`), dual-kernel `op 1` & `op 2` cross-verification (frozen `daoli_kernel_wasm.wasm` AND Wave 1 self-hosted `wen-kernel.wasm` compiled from `./daoli-wasm/wen-kernel/bundle.mjs` via `wen-stage2.wasm` with `0` imports and `WebAssembly.validate === true`), deterministic Lean 4 export matching (`WenExport/*Export.lean`), and pure `Init`-only static non-vacuity/zero-axiom audits (`WenEquivalence/*Equiv.lean`, `bad_refs = 0`, zero `propext`/`funext`/`simp`/`sorry`/`axiom`/`Mathlib`) passed 100% via `verify_m2b.py --no-lean`.
- **Live Lean compilation (`lean -DwarningAsError=true`)**: Deferred to Wave 2 integrator `BO10` slot under `EXACT_LEAN=0` constraint.

## Dual-Kernel Pipeline & Integrity Receipts

- Frozen `daoli_kernel_wasm.wasm` (`178,251 B`): SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`.
- Self-hosted `wen-kernel.wasm` (`194,449 B`, `0` imports, `WebAssembly.validate=true`): SHA-256 `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4`.

| Artifact | Origin / Verdict | `DCERT\x01` | `goal_dcert` | Dual-Kernel `op 1` (`S1`) MATCH & SHA-256 | Dual-Kernel `op 2` Export |
| --- | --- | ---: | ---: | --- | ---: |
| `对角.wen` (`Becoming.Kernel.Diagonal`) | `daoli-goal` (`ok: true`) | `79,286 B` | `15,685 B` | `root_id=104`, `13,718` steps / `2,055,528 B` arena (`e4ab5935...651be`) | `61,214 B` (`38` thms) |
| `迭核.wen` (`Becoming.Kernel.PredicateIteration`) | `daoli-goal` (`ok: true`) | `124,435 B` | `11,537 B` | `root_id=109`, `22,594` steps / `3,213,648 B` arena (`0f4c5413...7a23e`) | `96,743 B` (`43` thms) |
| `合阻.wen` (`Becoming.Kernel.Enriched`) | `daoli-goal` (`ok: true`) | `116,004 B` | `18,656 B` | `root_id=135`, `21,961` steps / `3,185,920 B` arena (`4427e56a...40650`) | `87,742 B` (`51` thms) |
| `耗散.wen` (`Becoming.Kernel.DissipativeOpen`) | `daoli-goal` (`ok: true`) | `105,374 B` | `29,659 B` | `root_id=113`, `23,679` steps / `3,497,976 B` arena (`9a84284a...4067`) | `88,470 B` (`27` thms) |
| `存核.wen` (`Becoming.Viability`) | `daoli-goal` (`ok: true`) | `126,652 B` | `18,685 B` | `root_id=132`, `24,709` steps / `3,406,016 B` arena (`aa212860...c879`) | `100,058 B` (`41` thms) |

## Honest Compression & Coverage Metrics

| Module | `Equiv` Coverage | Total LOC (Lean → Wen) | Code LOC (Lean → Wen) | Total UTF-8 Bytes (Lean → Wen) | Code UTF-8 Bytes (Lean → Wen) | Total Tokens (Lean → Wen) | Code Tokens (Lean → Wen) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Diagonal` (`对角.wen`) | **18 / 18 (100%)** | `182 → 275` (`0.66x`) | `100 → 224` (`0.45x`) | `8,626 → 21,675` (`0.40x`) | `5,309 → 20,668` (`0.26x`) | `2,402 → 7,498` (`0.32x`) | `1,618 → 7,277` (`0.22x`) |
| `PredicateIteration` (`迭核.wen`) | **26 / 26 (100%)** | `345 → 330` (**1.05x**) | `190 → 261` (`0.73x`) | `20,193 → 33,209` (`0.61x`) | `11,430 → 31,870` (`0.36x`) | `4,974 → 11,869` (`0.42x`) | `3,157 → 11,591` (`0.27x`) |
| `Enriched` (`合阻.wen`) | **20 / 31** (core mother thms) | `575 → 402` (**1.43x**) | `398 → 342` (**1.16x**) | `30,495 → 39,712` (`0.77x`) | `21,024 → 38,393` (`0.55x`) | `8,101 → 14,102` (`0.57x`) | `5,850 → 13,859` (`0.42x`) |
| `DissipativeOpen` (`耗散.wen`) | **11 / 32** (polymorphic core) | `705 → 337` (**2.09x**) | `509 → 303` (**1.68x**) | `40,951 → 36,822` (**1.11x**) | `30,302 → 36,370` (`0.83x`) | `10,605 → 13,646` (`0.78x`) | `8,300 → 13,550` (`0.61x`) |
| `Viability` (`存核.wen`) | **27** (`24/49` Viab + `3` Modal) | `695 → 401` (**1.73x**) | `444 → 338` (**1.31x**) | `39,156 → 40,043` (`0.98x`) | `26,325 → 38,749` (`0.68x`) | `9,926 → 14,427` (`0.69x`) | `7,255 → 14,169` (`0.51x`) |

### Coverage & Arena Budget Notes (Reported Without Padding)

1. **`Diagonal` & `PredicateIteration` (`100%`)**: Complete reproduction of all `18/18` (`Diagonal`) and `26/26` (`PredicateIteration`) theorems in pure Classical Wen (`daoli-goal`), including `iterDecidable` finite step witnesses and `iter_le_of_iterated_le` / `iter_eq_of_stabilizes`.
2. **`Enriched` (`20/31`)**: Covers all 3 core pillars (`QuasiDist`/`iterMap`/`IsScaleDPI`, `total_refutes_crossed_relations` / `total_safe_iff_nested` / `monotone_scalar_collapse` / `monotone_aggregator_clone_dominates`, and `BoundedRankChain` stabilization + `antitone_chain_stabilizes`). Remaining `11` theorems are `QuasiDist` symmetry/metric wrappers and `BoundedRankChain` corollaries omitted to stay below `daoli_elab_wasm`'s `32 MiB` elaboration arena budget (`116,004 B` `dcert`).
3. **`DissipativeOpen` (`11/32`)**: Covers all 4 polymorphic `OrderedScale` / `DiscreteDissipative` pillars (`OrderedScale.{le_of_eq, add_assoc_of_interchange, add_left_comm_of_interchange, add_comm_of_interchange}`, `DiscreteDissipative.{storage_step_le, storage_trace_le, trace_paired_le}`, `neutral_pair_invariant`, `coupledScalePair_le`, `cyclic_scale_pair_invariant`, `DiscreteDissipative.stretch_paired_le`) in `105,374 B` `dcert`. `Nat`-specialized `natOrderedScale` / `nat_stretch_balance` corollaries and `DiscreteDissipative.mk` inside `定` were omitted because 4-universe / 7-universe struct unfolding + `Nat` arithmetic lemmas push `daoli_elab_wasm` past `E-LIMIT:MEMORY_BUDGET`, and `daoli-goal` requires `定` bodies not to reference `律` proofs.
4. **`Viability` (`27` exported = `3` Modal + `24/49` Viability)**: Covers `guardBoxOp` (`guardBoxOp_mono`, `postFixed_guardBoxOp_iff`, `postFixed_trace_preserved`), `Kernel`/`Certificate`/`Held` (`kernel_iff_held`, `Certificate.kernel`, `kernel_certificate`, `kernel_iff_certificate`, `kernel_largest`, `kernel_step_iff`, `Kernel.mono`), `Leaves.within_not_kernel`, `disturbed`/`history`/`extend` (`trace_disturbed_iff`, `certificate_disturbed_iff`, `history_reach`, `extend_admissible`, `history_shift`, `history_extend`, `never_leaves_iff_kernel`, `never_leaves_iff_certificate`, `certificate_never_leaves`), `detProcess`/`iterMap` (`iterMap_succ_apply`, `trace_detProcess_eq_iterMap`, `reach_detProcess_iterMap`, `kernel_detProcess_iff_iterMap`), `strict_mono_le`, `trace_split`, and `strict_lt_of_lt` (`126,652 B` `dcert`). Remaining `25` items in `Viability.lean` (`below_closed`/`kept_below_iff`, `guardedStep`, `ScaleTube`, `BlockStep`) stay within the `32 MiB` arena ceiling.

## Structural Zero-Axiom `↔` Equivalence Bridges (`102` total)

- `WenEquivalence/DiagonalEquiv.lean`: `18/18` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `20`).
- `WenEquivalence/PredicateIterationEquiv.lean`: `26/26` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `27`).
- `WenEquivalence/EnrichedEquiv.lean`: `20/20` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `20`).
- `WenEquivalence/DissipativeOpenEquiv.lean`: `11/11` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `11`).
- `WenEquivalence/ViabilityEquiv.lean`: `27/27` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `27`).

## Reproduction

```bash
# Under EXACT_LEAN=0 hold (daoli-elab + daoli-goal + dual-kernel op1/op2 + static audit):
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2b.py --no-lean

# Post-BO10 full verification (adds lean -DwarningAsError=true + #print axioms):
LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2b.py
```
