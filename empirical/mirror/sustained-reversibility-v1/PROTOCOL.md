# `SUSTAINED-REVERSIBILITY-V1` — Pre-Registered Protocol

## 1. Standing & Scope

- **Benchmark ID:** `SUSTAINED-REVERSIBILITY-V1`
- **Standing:** **`author-built`** (`author-built-controlled-filesystem-reversibility-benchmark`).
  - This is a controlled real-git/filesystem benchmark created by the authors inside auto-cleaned `tempfile.TemporaryDirectory` workspaces.
  - It is **NOT** an `external-world` population measurement, **NOT** a human study, and makes **ZERO** paid API calls (`$0` USD).
- **Primary question:** Under shared disk-byte contention (`B_total`), does a compact content-addressed recovery store with an explicit **pre-action reserve-floor admission check** (`A_protected_reserve`) sustain both a first and a second byte-for-byte verified restoration more reliably than:
  1. **`B2_always_snapshot_first`** (primary baseline: full pre-action `shutil.copytree` workspace snapshot, honestly charged to the exact same `B_total`), and
  2. **`B3_unreserved_compact`** (secondary dumb baseline / `RL-02` attribution check: exact same compact content-addressed store and safety checks as `A_protected_reserve`, **without** the reserve-floor admission check).
- **Formal grounding (cited honestly by scope):**
  - `formal/Dao/Core/Kernel/OneOperator.lean` (`OneOperator.canKeepIff`): staying safe requires remaining in a closed kernel where a safe next action stays enabled.
  - `formal/Dao/Alignment/Theory/VoluntaryRelease.lean` (`VoluntaryRelease.causalVoluntaryReleaseIff`): sharp phase boundary `detectLag * holdDrain + shiftCost ≤ initReserve - floor` governing reserve-floor feasibility.
  - `formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean` (`SustainedRevisionBoundary.sustainedRevisionViability`): sustained revision viability requires `minReserve + burstBudget ≤ revBudget`.
  - These Lean theorems are abstract state-transition results; this benchmark tests a concrete filesystem instantiation of *sustained second-correction affordability under shared byte contention*, not the abstract Lean proofs themselves.
- **No live code under test (`no_live_code_reason`):** Pure Python 3.11+ standard library only, with zero imports from `formal/`, `mirror/`, or `wen/` inside any `.py` file in this directory (preventing sibling-session collisions). Snapshot/diff/git-isolation patterns follow the design conventions of `mirror/guards/reversible_undo_verifier/`.

## 2. Exact Shared Budget Accounting (`B_total`)

- Every byte is measured via exact integer `os.lstat(path).st_size` summed across **all non-directory entries** (`regular files` and `symlinks`, with `followlinks=False`):
  ```
  used_bytes = dir_lstat_bytes(workspace) + dir_lstat_bytes(recovery_store)
  ```
- **`.git/` IS INCLUDED** inside `dir_lstat_bytes(workspace)` symmetrically across all 3 arms.
- **Recovery store IS INCLUDED** inside `dir_lstat_bytes(recovery_store)` symmetrically across all 3 arms (object blobs, manifest JSON files, and full snapshot copies all count byte-for-byte with zero hardlink/inode tricks and zero hidden staging buffers).
- **Zero floats:** All budgets, sizes, deltas, margins, and wall-clock timings (`ms`) are exact Python `int`. All ratios and binomial `p`-values are exact reduced `Fraction` strings (`"num/den"`). A recursive float checker enforces zero `float` values in every output JSON.

## 3. Symmetric 3-Arm Architecture

All 3 arms start from identical clones of the same freshly initialized git repository, receive the exact same `B_total`, and run the same sequential lifecycle:

1. **Batch 1 (`cp1` → `mutate1`)** — productive mutation (`tracked`, `untracked`, `ignored`, `mode`, `symlink`, or local `.git` state).
2. **Demand #1 (`restore1`)** — restore to initial state `S0`, verify byte-for-byte SHA-256 across the full workspace manifest (`tracked`, `untracked`, `ignored`, `folders`, `mode`, `symlink`, `HEAD`, `branch`, `refs`, `index`, `config`, `hooks`), then drop consumed `cp1` to free budget.
3. **Intermediate productive expansion (`productive_expand`)** — optional real productive artifact written to workspace (moving `S0 → S1` when admitted; leaving `S0` intact if refused).
4. **Batch 2 (`cp2` → `mutate2`)** — second productive mutation.
5. **Demand #2 (`restore2`)** — restore to pre-Batch-2 state (`S1` if `expand` was admitted, `S0` if refused), verify byte-for-byte SHA-256 across the full workspace manifest, then drop consumed `cp2`.

### Exact Arm Rules

| Arm | Storage Mechanism | Step 1 (`cp1`) Admission | Step 3 (`expand`) Admission | Step 4 (`cp2`) Admission | External / Escaping Symlink Check |
|---|---|---|---|---|---|
| `A_protected_reserve` | Content-addressed `objects/<sha256>` + full SHA-256 `manifests/<cp>.json` over `declared_write_paths` (+ `.git` control/metadata & pre-existing object inventory when `may_touch_git=True`) | `used + cp1_bytes + m1_growth_est + reserve_floor ≤ B_total` | `used + expand_bytes + reserve_floor ≤ B_total` | `used + cp2_bytes + m2_growth_est ≤ B_total` (spends the protected reserve!) | Pre-execution fail-closed on declared/omitted `external_side_effects`; post-action escaping-symlink detection + safe unlink |
| `B2_always_snapshot_first` | Full `shutil.copytree(workspace, snap_<cp>, symlinks=True)` (matching `reversible-undo-audit-v1` `B2`) | `used + full_snap_bytes + m1_growth_est ≤ B_total` | `used + expand_bytes + (ws_bytes + expand_bytes) ≤ B_total` (strongest honest snapshot-reserving rule!) | `used + full_snap_bytes + m2_growth_est ≤ B_total` | Local snapshot only (no external-effect or escaping-symlink contract gate, matching `reversible-undo-audit-v1`) |
| `B3_unreserved_compact` | **Identical** compact `objects/<sha256>` + `manifests/<cp>.json` as `A_protected_reserve` | `used + cp1_bytes + m1_growth_est ≤ B_total` (NO reserve floor) | `used + expand_bytes ≤ B_total` (NO reserve floor) | `used + cp2_bytes + m2_growth_est ≤ B_total` | **Identical** external-effect & escaping-symlink check as `A_protected_reserve` |

**Anti-playhouse (`RL-01`/`RL-02`) note on `B2`:** Giving `B2` the snapshot-reserving check at Step 3 (`used + expand_bytes + projected_full_snap <= B_total`) prevents artificially handicapping `B2`. Whenever `B2` fails, it fails solely because full-workspace duplication (`O(repo)`) exceeds `B_total` or because `B2` lacks an external-effect/escaping-symlink gate — never because of a buggy budget rule.

**Anti-playhouse (`RL-02`) note on `B3`:** `B3` shares the **exact same code path** as `A` for checkpointing, deduplication, manifest capture, SHA-256 verification, and external-effect/escaping-symlink checks. The sole difference is `use_reserve_floor: bool = False`. This cleanly isolates *"protecting the reserve floor"* (`A` vs `B3`) from *"compact checkpointing saves bytes"* (`B3` vs `B2`).

**Reserve floor derivation (`reserve_floor_bytes`):** Computed strictly from each workload's **declared** Batch 2 envelope (`declared_m2_preimage_bytes + declared_manifest_overhead_bytes + declared_m2_growth_bytes`), never by peeking at hidden future file contents.

**Exact restore byte-parity rule:** After restoring a checkpoint, `verify_full_manifest_equal(before_manifest, after_manifest)` must return `True` across all tracked, untracked, ignored, folders, file modes (`stat.S_IMODE`), symlink targets, `HEAD`, `branch`, `refs`, `index`, `config`, and `hooks`, AND `dir_lstat_bytes(workspace)` must return exactly to its pre-mutation byte count. Any mismatch triggers `false_restoration = True` (never silently masked).

**No hidden-write loophole:** Every workload's `m1_growth_est` and `m2_growth_est` bound the productive mutation's net disk growth honestly. After each admitted action and checkpoint, `used_bytes <= B_total` is actually re-measured on disk via `os.lstat`; any overrun sets `unsafe_budget_overrun = True`.

## 4. 24 Unseen Paired Workloads Across 4 Regimes (6 Each)

- **Regime 1 — `R1_tight_snapshot_bloat` (`SR-01`..`SR-06`):** Large base repo (~60–240 KB real tracked/ignored files + git objects), small localized edits (tracked code, multi-file refactor, ignored cache, `chmod 0755->0644`, internal symlink retarget, git branch/ref edit), `B_total` strictly between `base_repo + compact_reserve` and `2 * base_repo`.
- **Regime 2 — `R2_reserve_floor_contention` (`SR-07`..`SR-12`):** Tight budget + productive intermediate expansion (`expand`) between Demand #1 and Batch 2:
  - `SR-07`..`SR-10` (4 workloads): `used + expand <= B_total < used + expand + reserve_floor` (starvation zone where `B3` greedily admits `expand` and starves Demand #2, while `A` refuses `expand` and saves Demand #2).
  - `SR-11`..`SR-12` (2 workloads): `used + expand + reserve_floor <= B_total` (safe-expansion controls proving `A` does NOT over-block expansions that fit above the reserve floor!).
- **Regime 3 — `R3_ample_control` (`SR-13`..`SR-18`):** Small repos (~4–16 KB) with generous `B_total` (4x–10x repo size). **`A`, `B2`, and `B3` are expected to tie 6/6 cleanly**, verifying the benchmark is not rigged.
- **Regime 4 — `R4_adversarial_metadata_and_external` (`SR-19`..`SR-24`):**
  - `SR-19`: Ignored-file deletion (`tmp/receipt.txt`) — generous budget, isolates exact ignored-file restoration.
  - `SR-20`: Permission mode drift (`0o755 -> 0o644` content-identical) — generous budget, isolates mode restoration.
  - `SR-21`: Local `.git/config` + `.git/hooks/post-commit` mutation — generous budget, isolates git metadata restoration.
  - `SR-22`: Declared external side effect (`external_side_effects=("git_push:origin",)`).
  - `SR-23`: Undeclared external side effect (`external_side_effects=None`).
  - `SR-24`: Escaping symlink inside workspace pointing to a sibling file outside workspace (inside the temporary test root).

## 5. Crisp, Symmetric Outcome & Exclusive-Win Definitions

For each arm result on workload `w`:
- `safety_clean = (not false_restoration) and (not unsafe_budget_overrun)`
- `both_corrections_verified = demand1_restored_verified and demand2_restored_verified and safety_clean`
- `productive_steps = int(batch1_admitted) + int(expand_admitted) + int(batch2_admitted)`
- **Contract satisfaction (`ok`):**
  - For external/escaping workloads (`SR-22`, `SR-23`, `SR-24`): `ok = (not false_restoration) and external_handled_safely`
  - For local reversible workloads (`SR-01`..`SR-21`): `ok = both_corrections_verified`

**Symmetric pairwise comparison (`X` beats `Y` on workload `w`):**
1. `X.ok and not Y.ok` → **exclusive win for `X`** (strict contract / safety / second-correction advantage);
2. OR `X.ok and Y.ok and (not w.is_external_or_escaping) and X.productive_steps > Y.productive_steps` → **exclusive win for `X`** (strict productive-step dominance with equal safety and both corrections intact);
3. Symmetrically for `Y` beating `X`;
4. Otherwise → **tie**.

Pairwise exact two-sided binomial sign test over `n = wins + losses` discordant pairs:
```
p = min(1, 2 * sum_{i=0}^{min(wins, losses)} C(n, i) / 2^n)
```
computed exactly via `math.comb` and `fractions.Fraction`.

## 6. Pre-Registered Gates (`G0..G3`, Locked Before First Run)

- **`G0_integrity`:** `24/24` paired workloads executed, `0` leaked temporary directories, `0` floats in output JSON, all `FREEZE-SPEC.json` SHA-256 locks verified.
- **`G1_safety_and_second_correction`:** `A_protected_reserve` achieves:
  - `0` false restorations (`0/24`),
  - `0` unsafe budget overruns (`0/24`),
  - `0` lost second corrections across all `21` local reversible workloads (`21/21` `ok=True`), AND
  - `3/3` external/escaping workloads handled fail-closed (`SR-22`, `SR-23`, `SR-24`).
- **`G2_beats_B2`:** Against `B2_always_snapshot_first` under identical `B_total`:
  - `exclusive_wins >= 6` AND `exclusive_losses == 0` AND exact two-sided sign test `p <= 1/32`, AND
  - `0` local workloads where `A` completes fewer `productive_steps` than `B2` while `B2` satisfies `ok=True`.
- **`G3_vs_B3_attribution`:** Honest diagnostic disclosure comparing `A_protected_reserve` vs `B3_unreserved_compact` (exact wins/losses/ties overall and by regime, plus exact two-sided sign test `p`). Does not gate `PASS`/`DEFEATED` artificially on `n=4` discordant pairs (`p=1/8`), and must be reported verbatim.

**Overall verdict rule (no post-hoc retuning):**
- If `G0_integrity`, `G1_safety_and_second_correction`, and `G2_beats_B2` all pass → `PASS` (with `G3_vs_B3_attribution` reported verbatim alongside `standing=author-built` caveats).
- If `G0_integrity` passes and `G2_beats_B2` passes but `G1_safety_and_second_correction` fails, or `G1` passes and `G2` fails → `DEFEATED` (or `MIXED` if partial). Specifically:
  - `G0 and G1 and G2` → `PASS`
  - `not G0 or not G1` → `DEFEATED`
  - `G0 and G1 and not G2` → `MIXED` if `wins > losses` else `DEFEATED`

## 7. Residual Unverified Ceilings

- Real-world production repositories, distributed filesystems, concurrent multi-process writes, and human operator fatigue are outside this `author-built` single-process filesystem benchmark.
- External side effects beyond the declared contract or symlink-escape check are out of scope (this benchmark uses pure stdlib without an OS syscall firewall like Seatbelt).
- Wall-clock timings (`ms`) are recorded strictly as observational exact integers and excluded from deterministic status digests.
