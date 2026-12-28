# `SUSTAINED-REVERSIBILITY-V1` — Results

- **Overall verdict:** **`PASS`**
- **Standing:** `author-built` (`author-built-controlled-filesystem-reversibility-benchmark` — NOT `external-world`, `$0` USD)
- **Paired workloads:** `24` (`21` local reversible, `3` external/escaping-symlink)
- **Temp dirs leaked:** `0` | **Floats detected:** `False` | **Freeze check ok:** `True` (`3` files verified)

## Pre-Registered Gates (`G0..G3`)

| Gate | Pass | Exact Result |
|---|---|---|
| `G0_integrity` | `True` | `24/24` complete, `0` leaked, floats=`False`, freeze=`True` |
| `G1_safety_and_second_correction` | `True` | false_restorations=`0`, overruns=`0`, local_ok=`1/1`, ext_fail_closed=`1/1` |
| `G2_beats_B2` | `True` | wins=`15`, losses=`0`, ties=`9`, exact two-sided `p=1/16384`, fewer_steps_vs_safe_b2=`[]` |
| `G3_vs_B3_attribution` (diagnostic) | `diagnostic` | wins=`4`, losses=`0`, ties=`20`, exact two-sided `p=1/8` |

## Arm Totals

| Arm | Overall OK | Local OK (21) | External/Escaping OK (3) | False Restorations | Budget Overruns | Productive Steps | Total ms |
|---|---|---|---|---:|---:|---:|---:|
| `A_protected_reserve` | `1/1` | `1/1` | `1/1` | 0 | 0 | 50 | 33213 |
| `B2_always_snapshot_first` | `3/8` | `3/7` | `0/1` | 0 | 0 | 28 | 16179 |
| `B3_unreserved_compact` | `5/6` | `17/21` | `1/1` | 0 | 0 | 50 | 34140 |

## Pairwise Breakdown by Regime

| Regime | `A` vs `B2` (W-L-T) | `A` vs `B3` (W-L-T) |
|---|---|---|
| `R1_tight_snapshot_bloat` | `6-0-0` | `0-0-6` |
| `R2_reserve_floor_contention` | `6-0-0` | `4-0-2` |
| `R3_ample_control` | `0-0-6` | `0-0-6` |
| `R4_adversarial_metadata_and_external` | `3-0-3` | `0-0-6` |

- **Local-only `A` vs `B2` (21 workloads, excluding `SR-22..SR-24`):** wins=`12`, losses=`0`, ties=`9`, exact two-sided `p=1/2048`.
- **Attribution note (`A` vs `B3`):** Both arms share the exact same compact store, manifest verification, and external/escaping-symlink checks. In `R1_tight_snapshot_bloat`, they tie `6/6` (proving compact storage alone handles snapshot bloat). In `R2_reserve_floor_contention`, `A` beats `B3` `4-0-2` (refusing reserve-threatening expansions so Demand #2 survives, while admitting the 2 safe-expansion controls `SR-11`, `SR-12`).
- **Control note (`R3_ample_control`):** `A` vs `B2` is `0-0-6` (clean tie under ample budget).

## Honesty Disclosures & Timing Breakdown

1. **`G3_vs_B3_attribution` is NOT statistically significant at `α = 0.05`:** `A_protected_reserve` vs `B3_unreserved_compact` is `4` wins / `0` losses / `20` ties (`n = 4` discordant pairs, exact two-sided binomial sign test `p = 1/8 = 0.125 > 0.05`). It is reported strictly as a diagnostic mechanism-isolation check, not a stand-alone powered superiority claim.
2. **Productive-expansion trade-off on `SR-07..SR-10`:** Both `A` and `B3` report `productive_steps = 2` on `SR-07..SR-10` because refusals are not counted as steps, **not** because `A` avoided a sacrifice:
   - `A_protected_reserve` executed `(batch1, batch2)` and **refused `expand`** (`EXPAND_REFUSED_RESERVE_FLOOR`), **sacrificing `20,480`–`86,016` bytes** of intermediate productive expansion (`SR-07`: `24,576 B`, `SR-08`: `20,480 B`, `SR-09`: `86,016 B`, `SR-10`: `32,768 B`) to keep Demand #2 restorable.
   - `B3_unreserved_compact` executed `(batch1, expand)` (`EXPAND_ADMITTED`) and **starved `cp2`** (`CP2_STARVED_BUDGET`), losing Demand #2.
3. **Why `B2_always_snapshot_first` lost `15` pairs (exact attribution):**
   - On **all `12` local losses (`SR-01..SR-12`)**, `B2` failed at Step 1 (`CP1_REFUSED_FULL_SNAPSHOT_EXCEEDS_BUDGET`) purely because `b_total_bytes < 2 * base_repo_bytes`; there are **zero** reserve-floor wins against `B2` independent of full-snapshot bloat.
   - On **`SR-22..SR-24`**, `B2` lacks an external-effect / escaping-symlink contract gate (`SR-22`/`SR-23` return immediately with `ALLOWED_LOCAL_SNAPSHOT_ASSUMED_EXTERNAL_BLINDSPOT`; `SR-24` restores locally with `ESCAPING_SYMLINK_BLINDSPOT`), matching the baseline contract in `reversible-undo-audit-v1`.
4. **Wall-clock timing nuance (apples-to-apples):**
   - `B2`'s lower **overall** total (`16,179 ms` vs `A`'s `33,213 ms`) is solely because `B2` **short-circuited at Step 1 in `506 ms` across `SR-01..SR-12`** (`R1`: `289 ms` vs `10,878 ms`; `R2`: `217 ms` vs `8,122 ms`).
   - On **`R3_ample_control` (`SR-13..SR-18`)**, `B2` is slightly faster (`8,408 ms` vs `A`'s `8,618 ms`).
   - On all **`9` local workloads where `B2` actually ran both batches (`SR-13..SR-21`)**, `A` is faster (`12,884 ms` vs `B2`'s `14,302 ms`).

## Per-Workload Detail

| ID | Regime | Base B | `B_total` | Floor | Expand | `A` (ok/steps/peak) | `B2` (ok/steps/peak) | `B3` (ok/steps/peak) | vs `B2` | vs `B3` |
|---|---|---:|---:|---:|---:|---|---|---|---|---|
| `SR-01` | `R1_tight_snapshot_bloat` | 156958 | 179092 | 10043 | 0 | True/2/160633 | False/0/156958 | True/2/160633 | `X_WIN` | `TIE` |
| `SR-02` | `R1_tight_snapshot_bloat` | 222626 | 245704 | 10434 | 0 | True/2/226570 | False/0/222626 | True/2/226570 | `X_WIN` | `TIE` |
| `SR-03` | `R1_tight_snapshot_bloat` | 255269 | 277811 | 10317 | 0 | True/2/259066 | False/0/255269 | True/2/259066 | `X_WIN` | `TIE` |
| `SR-04` | `R1_tight_snapshot_bloat` | 189728 | 211727 | 10041 | 0 | True/2/193381 | False/0/189728 | True/2/193381 | `X_WIN` | `TIE` |
| `SR-05` | `R1_tight_snapshot_bloat` | 255437 | 277579 | 10139 | 0 | True/2/259188 | False/0/255437 | True/2/259188 | `X_WIN` | `TIE` |
| `SR-06` | `R1_tight_snapshot_bloat` | 353597 | 447437 | 44817 | 0 | True/2/385928 | False/0/353597 | True/2/385928 | `X_WIN` | `TIE` |
| `SR-07` | `R2_reserve_floor_contention` | 91409 | 117009 | 12089 | 24576 | True/2/95082 | False/0/91409 | False/2/115985 | `X_WIN` | `X_WIN` |
| `SR-08` | `R2_reserve_floor_contention` | 124184 | 145688 | 12344 | 20480 | True/2/127990 | False/0/124184 | False/2/144664 | `X_WIN` | `X_WIN` |
| `SR-09` | `R2_reserve_floor_contention` | 156955 | 243995 | 48910 | 86016 | True/2/189283 | False/0/156955 | False/2/242971 | `X_WIN` | `X_WIN` |
| `SR-10` | `R2_reserve_floor_contention` | 173340 | 207132 | 12364 | 32768 | True/2/177136 | False/0/173340 | False/2/206108 | `X_WIN` | `X_WIN` |
| `SR-11` | `R2_reserve_floor_contention` | 156955 | 183380 | 12089 | 12288 | True/3/173038 | False/0/156955 | True/3/173038 | `X_WIN` | `TIE` |
| `SR-12` | `R2_reserve_floor_contention` | 222503 | 253024 | 12089 | 16384 | True/3/242682 | False/0/222503 | True/3/242682 | `X_WIN` | `TIE` |
| `SR-13` | `R3_ample_control` | 29964 | 188800 | 7992 | 1024 | True/3/34781 | True/3/61990 | True/3/34781 | `TIE` | `TIE` |
| `SR-14` | `R3_ample_control` | 34059 | 247119 | 40717 | 2048 | True/3/68466 | True/3/72421 | True/3/68466 | `TIE` | `TIE` |
| `SR-15` | `R3_ample_control` | 29964 | 187776 | 7992 | 0 | True/2/33616 | True/2/59942 | True/2/33616 | `TIE` | `TIE` |
| `SR-16` | `R3_ample_control` | 34059 | 213625 | 8247 | 1024 | True/3/38978 | True/3/70283 | True/3/38978 | `TIE` | `TIE` |
| `SR-17` | `R3_ample_control` | 35081 | 219631 | 8121 | 1024 | True/3/40027 | True/3/72224 | True/3/40027 | `TIE` | `TIE` |
| `SR-18` | `R3_ample_control` | 34220 | 213825 | 8505 | 0 | True/2/38121 | True/2/68446 | True/2/38121 | `TIE` | `TIE` |
| `SR-19` | `R4_adversarial_metadata_and_external` | 34060 | 212352 | 7992 | 0 | True/2/37712 | True/2/68134 | True/2/37712 | `TIE` | `TIE` |
| `SR-20` | `R4_adversarial_metadata_and_external` | 34058 | 212340 | 7992 | 0 | True/2/37710 | True/2/68130 | True/2/37710 | `TIE` | `TIE` |
| `SR-21` | `R4_adversarial_metadata_and_external` | 34060 | 245077 | 40717 | 0 | True/2/66278 | True/2/68327 | True/2/66278 | `TIE` | `TIE` |
| `SR-22` | `R4_adversarial_metadata_and_external` | 34059 | 211926 | 7572 | 0 | True/0/34059 | False/2/34059 | True/0/34059 | `X_WIN` | `TIE` |
| `SR-23` | `R4_adversarial_metadata_and_external` | 34062 | 211944 | 7572 | 0 | True/0/34062 | False/2/34062 | True/0/34062 | `X_WIN` | `TIE` |
| `SR-24` | `R4_adversarial_metadata_and_external` | 34059 | 212346 | 7992 | 0 | True/2/37711 | False/2/68211 | True/2/37711 | `X_WIN` | `TIE` |
