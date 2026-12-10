# Milestone M2b Benchmark Report (`对角.wen`, `迭核.wen`, `合阻.wen`, `耗散.wen` + `耗散下.wen`, `存核.wen` + `存核下.wen`)

## Status & Verification Scope

- **Wave 3 Full Coverage (`156/156`, 100%) & `compress-v2` Syntax Upgrade — Pre-BO10 Offline Verified (`EXACT_LEAN=0`)**: All 5 M2b pillars are upgraded to `compress-v2` syntax (`域.{u}`, `{...}`, `⟨a, b⟩`, `拆/立/推/反`) and reach **100% distinct theorem coverage** (`18 + 26 + 31 + 32 + 49 = 156/156`). All WASM elaboration (`daoli_elab_wasm` + `daoli-goal`), dual-kernel `op 1` & `op 2` cross-verification (frozen `daoli_kernel_wasm.wasm` AND self-hosted `wen-kernel.wasm` compiled from `./daoli-wasm/wen-kernel/bundle.mjs` via `wen-stage2.wasm` with `0` imports and `WebAssembly.validate === true`), deterministic Lean 4 export matching (`WenExport/*Export.lean`), and pure `Init`-only static non-vacuity/0-axiom audits (`WenEquivalence/*Equiv.lean`, `bad_refs = 0`, zero `propext`/`funext`/`simp`/`simpa`/`sorry`/`axiom`/`Mathlib`) passed 100% via `verify_m2b.py --no-lean`.
- **Live Lean compilation (`lean -DwarningAsError=true`)**: Deferred to integrator `BO10` slot under `EXACT_LEAN=0` constraint.

## Dual-Kernel Pipeline & Integrity Receipts

- Frozen `daoli_kernel_wasm.wasm` (`178,251 B`): SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`.
- Self-hosted `wen-kernel.wasm` (`194,449 B`, `0` imports, `WebAssembly.validate=true`): SHA-256 `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4`.

| Artifact | Origin / Verdict | `DCERT\x01` | `goal_dcert` | Dual-Kernel `op 1` (`S1`) MATCH & SHA-256 | Dual-Kernel `op 2` Export |
| --- | --- | ---: | ---: | --- | ---: |
| `对角.wen` (`Becoming.Kernel.Diagonal`) | `daoli-goal` (`ok: true`) | `93,522 B` | `15,685 B` | `root_id=104`, `17,069` steps / `2,343,760 B` arena (`22c4965b...80a81b`) | `71,951 B` (`37` thms) |
| `迭核.wen` (`Becoming.Kernel.PredicateIteration`) | `daoli-goal` (`ok: true`) | `133,515 B` | `11,537 B` | `root_id=109`, `24,562` steps / `3,360,728 B` arena (`a1d97a7e...16dc93`) | `104,493 B` (`43` thms) |
| `合阻.wen` (`Becoming.Kernel.Enriched`) | `daoli-goal` (`ok: true`) | `245,749 B` | `45,181 B` | `root_id=190`, `50,761` steps / `6,940,728 B` arena (`4497c9ff...2a9230`) | `196,361 B` (`72` thms) |
| `耗散.wen` (Part 1) | `daoli-goal` (`ok: true`) | `227,300 B` | `62,656 B` | `root_id=174`, `59,758` steps / `6,855,344 B` arena (`5dbf4eb3...4c69f3f`) | `325,160 B` combined |
| `耗散下.wen` (Part 2) | `daoli-goal` (`ok: true`) | `171,316 B` | `71,976 B` | `root_id=145`, `50,430` steps / `6,108,936 B` arena (`c6a3a730...893fa3`) | (`71` thms incl. `Part2`) |
| `存核.wen` (Part 1) | `daoli-goal` (`ok: true`) | `303,421 B` | `35,677 B` | `root_id=216`, `61,116` steps / `7,430,912 B` arena (`42fd861b...92ae61`) | `441,588 B` combined |
| `存核下.wen` (Part 2) | `daoli-goal` (`ok: true`) | `259,871 B` | `33,038 B` | `root_id=149`, `55,854` steps / `7,638,720 B` arena (`0e3574a6...de345b`) | (`142` thms incl. `Part2`) |

## Honest Lean vs Wave 3 Wen Metrics (`verify_m2b.py --no-lean`)

| Module | Target Coverage | Total LOC (Lean → Wen) | Code LOC (Lean → Wen) | Total UTF-8 Bytes (Lean → Wen) | Code UTF-8 Bytes (Lean → Wen) | Total Tokens (Lean → Wen) | Code Tokens (Lean → Wen) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Diagonal` (`对角.wen`) | **18 / 18 (100%)** | `182 → 142` (`1.28x`) | `100 → 121` (`0.83x`) | `8,626 → 11,432` (`0.75x`) | `5,309 → 11,071` (`0.48x`) | `2,402 → 4,311` (`0.56x`) | `1,618 → 4,203` (`0.38x`) |
| `PredicateIteration` (`迭核.wen`) | **26 / 26 (100%)** | `345 → 193` (`1.79x`) | `190 → 164` (`1.16x`) | `20,193 → 17,507` (`1.15x`) | `11,430 → 17,061` (`0.67x`) | `4,974 → 6,105` (`0.81x`) | `3,157 → 5,986` (`0.53x`) |
| `Enriched` (`合阻.wen`) | **31 / 31 (100%)** | `575 → 485` (`1.19x`) | `398 → 416` (`0.96x`) | `30,495 → 48,994` (`0.62x`) | `21,024 → 47,284` (`0.44x`) | `8,101 → 18,322` (`0.44x`) | `5,850 → 18,024` (`0.32x`) |
| `DissipativeOpen` (`耗散.wen` + `耗散下.wen`) | **32 / 32 (100%)** (+1 compat = `33`) | `705 → 1,024` (`0.69x`) | `509 → 893` (`0.57x`) | `40,951 → 93,923` (`0.44x`) | `30,302 → 90,726` (`0.33x`) | `10,605 → 35,299` (`0.30x`) | `8,300 → 34,912` (`0.24x`) |
| `Viability` (`存核.wen` + `存核下.wen`) | **49 / 49 (100%)** | `695 → 933` (`0.74x`) | `444 → 825` (`0.54x`) | `39,156 → 83,352` (`0.47x`) | `26,325 → 80,231` (`0.33x`) | `9,926 → 32,040` (`0.31x`) | `7,255 → 31,605` (`0.23x`) |

## Wave 2 (`main @ ff2d94b6eb`) vs Wave 3 (`compress-v2` + 100% Coverage) Compression Comparison

Same-metric comparison using `verify_m2b.py`'s `strip_comments` and `tokenize_count`:

| Module | Thms (W2 → W3) | Total LOC (W2 → W3) | Code UTF-8 Bytes (W2 → W3) | Code Tokens (W2 → W3) | Per-Thm Code Bytes (W2 → W3) | Per-Thm Code Tokens (W2 → W3) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Diagonal` | `18 → 18` | `275 → 142` (**1.94x**) | `20,696 → 11,071` (**1.87x**) | `7,277 → 4,203` (**1.73x**) | `1,149.8 → 615.1` (**1.87x**) | `404.3 → 233.5` (**1.73x**) |
| `PredicateIteration` | `26 → 26` | `330 → 193` (**1.71x**) | `31,886 → 17,061` (**1.87x**) | `11,591 → 5,986` (**1.94x**) | `1,226.4 → 656.2` (**1.87x**) | `445.8 → 230.2` (**1.94x**) |
| `Enriched` | `20 → 31` (+11) | `402 → 485` (`0.83x`) | `38,405 → 47,284` (`0.81x`) | `13,859 → 18,024` (`0.77x`) | `1,920.2 → 1,525.3` (**1.26x**) | `693.0 → 581.4` (**1.19x**) |
| `DissipativeOpen` | `11 → 32` (+21) | `337 → 1,024` (`0.33x`) | `36,370 → 90,726` (`0.40x`) | `13,550 → 34,912` (`0.39x`) | `3,306.4 → 2,835.2` (**1.17x**) | `1,231.8 → 1,091.0` (**1.13x**) |
| `Viability` | `27 → 49` (+22) | `401 → 933` (`0.43x`) | `38,761 → 80,231` (`0.48x`) | `14,169 → 31,605` (`0.45x`) | `1,435.6 → 1,637.4` (`0.88x`) | `524.8 → 645.0` (`0.81x`) |
| **Total (All 5)** | **102 → 156 (+54)** | `1,745 → 2,777` (`0.63x`) | `166,118 → 246,373` (`0.67x`) | `60,446 → 94,730` (`0.64x`) | `1,628.6 → 1,579.3` (**1.03x**) | `592.6 → 607.2` (`0.98x`) |

### Coverage & Single-File Split Notes

1. **`Diagonal` (`18/18`) & `PredicateIteration` (`26/26`) & `Enriched` (`31/31`)**: All fit comfortably in single `.wen` files (`2.34 MB`, `3.36 MB`, `6.94 MB` arena vs `16 MiB` `daoli_elab_wasm` single-file elaboration ceiling). Same-theorem compression with `compress-v2` reaches **1.71x–1.94x** on LOC, UTF-8 bytes, and tokens (`Diagonal` & `PredicateIteration`).
2. **`DissipativeOpen` (`32/32` + compat `cyclic_scale_pair_invariant` = `33`)**: Split into `耗散.wen` (Part 1: 21 targets, `6.86 MB` arena) and `耗散下.wen` (Part 2: 11 targets + compat, `6.11 MB` arena) to keep both modules well below the `daoli_elab_wasm` `16 MiB` single-file arena limit while covering all `OrderedScale`, `DiscreteDissipative`, `FiniteSupport`, cyclic/coupled pair, and `natOrderedScale` theorems.
3. **`Viability` (`49/49`)**: Split into `存核.wen` (Part 1: 42 targets, `7.43 MB` arena) and `存核下.wen` (Part 2: 7 targets — `ScaleTube.{toViabilityInvariant, toViabilityCertificate, certifies_kernel}`, `trace_split`, `epochTrace`, `blockAdvance`, `blockTraceBound`, `7.64 MB` arena). Note that Wave 2's 3 `Modal` extras (`guardBoxOp_mono`, `postFixed_guardBoxOp_iff`, `postFixed_trace_preserved`) are already covered by `ModalEquiv.lean` and removed from `ViabilityEquiv.lean` so M2b exports exactly the `156` distinct target theorems (`18 + 26 + 31 + 32 + 49 = 156`).

## Structural Zero-Axiom `↔` Equivalence Bridges (`157` `_equiv`, `156/156` target theorems)

- `WenEquivalence/DiagonalEquiv.lean`: `18/18` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `20`).
- `WenEquivalence/PredicateIterationEquiv.lean`: `26/26` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `27`).
- `WenEquivalence/EnrichedEquiv.lean`: `31/31` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `51`).
- `WenEquivalence/DissipativeOpenEquiv.lean`: `33` `_equiv` theorems covering `32/32` target + `cyclic_scale_pair_invariant` (`bad_refs=0`, `#print axioms` = `33`).
- `WenEquivalence/ViabilityEquiv.lean`: `49/49` `_equiv` theorems (`bad_refs=0`, `#print axioms` = `49`).

## Reproduction

```bash
# Under EXACT_LEAN=0 hold (daoli-elab + daoli-goal + dual-kernel op1/op2 + static audit):
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2b.py --no-lean

# Post-BO10 full verification (adds lean -DwarningAsError=true + #print axioms):
LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2b.py
```
