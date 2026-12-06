# `BO9` Boundary Trial (`试界场`): Multi-Agent Merge-Train Coordination & Failure Walls

> **Rule 2 / Firewall 1 (`验 ⊭`) — Scope & Certification Limit:**  
> `overall_certification`: **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (`never_certified_by_finite_logs: true`).  
> Finite deterministic runs (`40` seeds × `24` branches = `960` simulated branches per regime) refute broken coordination designs and locate structural failure walls; they NEVER certify eternal viability outside the simulated boundary assumptions (hermetic input/env keys, shard disjointness, bounded memory draw, monotone single-branch fault model).

---

## 1. Failure Walls Upfront (`W1`–`W4`)

Before reporting passing guarded metrics, this boundary trial demonstrates four structural failure walls where the `BO7` MapReduce merge-train paradigm itself breaks when a load-bearing premise is violated:

1. **Wall `W1_swap_thrashing_cliff` (Headroom Backpressure Disabled):**
   - **Mechanism:** Removing the `BO6` headroom gate (`swap < 14.0 GiB`, `free_disk >= 30.0 GiB`) lets `6` concurrent heavy workers push total demand to `58.0 GiB` against `32.0 GiB` RAM (`26.0 GiB` swap demand ≥ `14.0 GiB` cliff).
   - **Measured Collapse:** **`40 / 40` seeds** suffer runaway thrashing collapse; healthy landing drops to **`400 / 800` (`50.00%`)**, wasted work rises to **`71,744.0` (`54.63%`)**, and mean throughput collapses to **`0.003046`** (`~15.7×` slower than guarded `R3`).

2. **Wall `W2_pairwise_interaction_fault` (Solo-Blind Drop-on-Red):**
   - **Mechanism:** Every micro-batch of `3` contains a pairwise interaction fault `(A, B)` where `[A]` passes solo and `[B]` passes solo, while `[A, B]` fails together.
   - **Measured Collapse:** Naive solo-only Drop-on-Red clears **`0 / 320` batches (`0 / 40` seeds, `0 / 960` branches landed, `100.00%` wasted work)**. Resolving pairwise faults requires **`2`-ary subset isolation** (witnessing `320 / 320` conflicting pairs here).

3. **Wall `W3_undeclared_env_cache_poisoning` (`K1` Quotient-Blindness):**
   - **Mechanism:** Omitting ambient toolchain/env drift from the cache key creates a non-factorizing quotient over `(subtree_hash, env_state)`.
   - **Measured Collapse:** **`40 / 40` seeds** suffer false-green cache poisoning (**`168` false-green skips**, **`168` faulty commits leaked onto `main`**) while appearing superficially fast (`0.051520` apparent throughput).

4. **Wall `W4_unshardable_core_hub` (Single Shared Core Hub Bottleneck):**
   - **Mechanism:** When all `24` agents modify one shared core hub file rather than disjoint shards, sharded single-writer parallelism collapses back to sequential rebase contention (`Solo -j 1` hub rebuilds).
   - **Measured Collapse:** **`40 / 40` seeds** serialize on the hub (**`920` rebase conflict retries**, **`29.77%` wasted work**, mean throughput drops **`2.27×`** from `0.047731` down to **`0.021028`**).

---

## 2. Part A — Deterministic Regime Comparison (`N = 40` Seeds × 7 Regimes)

Trial ID: `BO9-MULTI-AGENT-MERGE-TRAIN-BOUNDARY-TRIAL-v1` (`base_seed: 20261206`, `B* = 3`, `6` leaf shards, `sim.py` SHA-256 `5dc6a65a4db048228740126a5b258ece2c7ba86dc77019071136b7aabcd4719a`).

| Regime | Category | Healthy Landed | Landing Rate | Faulty Leaked | Wasted Work Ratio | Mean Throughput | Lost Work Events | Failure / Wall Counter |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **`R1_serial_naive_hotfiles`** | baseline | `521 / 800` | `0.6512` | `0` | `0.7932` | `0.010265` | `439` | `1,439` conflict retries |
| **`R2_batch_collective_rollback`** | baseline | `552 / 800` | `0.6900` | `0` | `0.4586` | `0.037604` | `248` | `132` hotspot retries |
| **`R3_mapreduce_drop_on_red_guarded`** | guarded (`BO7`) | **`800 / 800`** | **`1.0000`** | **`0`** | **`0.0179`** | **`0.047731`** | **`0`** | **`0 / 40` collapses, `0` leaks** |
| **`W1_swap_thrashing_cliff`** | wall | `400 / 800` | `0.5000` | `0` | `0.5463` | `0.003046` | `0` | **`40 / 40` thrashing seeds** |
| **`W2_pairwise_interaction_fault`** | wall | `0 / 960` | `0.0000` | `0` | `1.0000` | `0.000000` | `0` | **`0 / 320` batches (`0 / 40` seeds)** |
| **`W3_undeclared_env_cache_poisoning`** | wall | `632 / 632` | `1.0000` | **`168`** | `0.0258` | `0.051520` | `0` | **`40 / 40` poisoned (`168` skips)** |
| **`W4_unshardable_core_hub`** | wall | `800 / 800` | `1.0000` | `0` | `0.2977` | `0.021028` | `0` | **`40 / 40` hub-serialized (`920` retries)** |

### Key Takeaways (`R3` Dominance Under Valid Premises)
- **`R3` vs `R1`:** `4.65×` higher mean throughput (`0.047731` vs `0.010265`), `+34.88 pp` healthy landing rate (`1.0000` vs `0.6512`), `439 -> 0` lost-work events, and `0.7932 -> 0.0179` wasted-work ratio.
- **`R3` vs `R2`:** `1.27×` higher mean throughput (`0.047731` vs `0.037604`), `+31.00 pp` healthy landing rate (`1.0000` vs `0.6900`), `248 -> 0` lost-work events, and `0.4586 -> 0.0179` wasted-work ratio.

---

## 3. Part B — Retrospective Historical Telemetry (`retrospective_historical`, Rule 2)

> **Rule 2 Scope Notice:** The entries below are `retrospective_historical` observational records from local MacBook development on 6 December 2026 (`sources/15-codex-theory-conversations/2026-12-06-*.md` and `_process/BECOMING-WORKBOARD.md`), not prospective randomized trials.

- **`BO4`:** Decoupled `<git-common-dir>/train-queue/` dropbox + `git cat-file --batch` (`~33.0s -> <0.5s`) + incremental `--base` gate + `"count_mode": "at_least"`.
- **`BO5`:** `lineage.py` bitmask solver (`~16.7s -> <0.3s`), `spine.py` spatial grid (`~14.3s -> <0.5s`), `lean_catalogue.py` SHA-256 parse cache (`~21.9s -> ~1.5s`), `completion.py` regex/cache (`~6.2s -> <1.0s`).
- **`BO6`:** Relieved `32 GiB` RAM + `19–25 GiB` swap contention (`~31%` idle CPU, `26` worktrees, `59,667` loose Git objects, `3` `HOTSPOT_GENERATED` files, `7` pre-existing `main` red checks fixed) and instituted `dual_leaf_below_14gb_swap_30gb_disk_else_solo_j1`.
- **`BO7`:** MapReduce Merge-Train v2 (`default_batch_size = 3`, Drop-on-Red / Bisect-on-Red, salvage refs before reset, `--reduce-only`, `--include-board-waiting`).
- **`HC-TRAIN`:** `HC-TRAIN-1..83` (`88` clean trains landed per `_process/BECOMING-WORKBOARD.md`).

---

## 4. Verification

```bash
python3 -B -O -W error sim.py --check
python3 -B -O -W error -m unittest discover -s . -v
```
