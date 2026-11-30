All six findings are done. The module builds clean through `mpq.sh` (`unclean: []`, `with_axioms: {}`, 50 theorems, 60 declarations). One thing is still owed: the harness again blocks this subagent from writing `REPORT.md`, so the lane folder has none. Please save the text below as `/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/conley/REPORT.md`. The build output is in `last-build.log`.

---

# Lane `conley`: the split at a resolution, with separation (`Becoming.ConleyResolution`)

Module: `/Users/ren/theories/tmp/mp-round2-2026-11-30/lanes/conley/overlay/Becoming/ConleyResolution.lean`. It imports `Becoming.ConleySplit` and `Becoming.Kernel.Enriched`.

## 1. What the lane proves

Take a process on listed configurations, with decided equality and decided steps. Its `reachCode` is the sum of `2^i` over the places `i` of the list that a configuration reaches. The code:
- is below `2^length`;
- never rises along a step;
- falls along a step exactly where the step cannot be undone;
- is equal at two configurations exactly when each reaches the other.

**Calibration.** A reading whose equal values mean mutual reach decides mutual reach. This needs no list. On a listed type, a separating reading exists exactly when mutual reach has a decision. This needs neither decided equality nor decided steps.

**Chains.** Take a law `T`, any distance `d : S → S → V` into an `OrderedScale`, and a resolution `ε`. The ε-chain process steps from `x` to any `y` with `d (T x) y ≤ ε`.
- It has the split with separation at every `ε`, once the order is decided.
- Chain reach and chain return grow as `ε` gets coarser. This uses only `le_trans`.
- Every law step is a chain step when `d x x = 0` and `0 ≤ ε`.
- When moreover `d x y ≤ ε` forces `x = y`, the chain readings are the law's.
- A three-point line witness returns at a coarse `ε` and not at a fine one. The exact theorems are tested on it.

## 2. Theorems (50)

**Arithmetic helpers (local, axiom-free):**
- `succ_add_eq`, `succ_ne_zero'`, `double_ne_odd`, `half_eq`, `bit_split`, `cond_le_one`, `decide_congr'`.
- `bits_le`, `bit_lt`, `bits_lt`.
- `bits_congr`: `bits_le` both ways.
- `count_congr`: `Continuity.count_le_of_imp` both ways.
- `bits_agree`: one binary reading per number.
- `bits_lt_pow`: `bits p l < 2^l.length`.

**Separation:**
- `reachCode_lt_pow`: the bound.
- `reachCode_le`: calls `reachB_iff`.
- `reachCode_eq_iff`: calls `bits_agree`, `reachB_iff`, `level_where_undone`.
- `reachCode_along`: falls exactly where the step cannot be undone. It uses the same argument as `reach_along`, through `level_where_undone` and `bits_lt`.
- `reach_separate` (target 1): never rises, falls exactly where the step cannot be undone, and is equal exactly on mutual reach.
- `code_falls_iff_count_falls`: by proof term through `ConleySplit.reach_split`.
- `reachB_eq`: two decided processes with the same reach have the same `reachB`.

**Calibration:**
- `separating_decides`: `(∀ x y, V x = V y ↔ R x y) → R x y ∨ ¬ R x y`, with no list.
- `separatingDecidable`: the same decision, as data.
- `classCode` and `classCode_separates`: a decided equivalence on a listed type has a separating reading. No decided equality is used.
- `separating_iff_decided`: on a listed type, `(∃ V, separating) ↔ Nonempty (∀ x y, Decidable (R x y))`.
- `separating_decides_mutual` (finding 1a) and `separating_iff_decided_mutual` (finding 1b): the cases at mutual reach.

**Chains:**
- `chainProcess M T d ε`, `chainEdge`, `chainEdge_decides`.
- `chain_separate` (target 2): the case of `reach_separate`.
- `chain_step_mono`, `chain_reach_mono` (through `Reach.map`), `chain_returns_mono` (target 3).
- `law_step_chain`, `law_reach_chain`, `returns_chain_returns`: under `d x x = 0` and `0 ≤ ε`. Call `law_returns_iff_reach`.
- `quasi_returns_chain_returns`: the `QuasiDist` case, from `D.refl`.

**Exact below the least distance:**
- `chain_step_iff_law`, `chain_reach_iff_law` (target 4).
- `exact_law_split` (target 4): by proof term through `ConleySplit.law_split`, with `count_congr` and `reachB_eq`.
- `exact_law_separate` (target 4): through `reach_separate` at `Law.process T`.
- `quasi_exact_law_separate`: the `QuasiDist` case.

**Witness:** the points `a, b, c` sit at places `0, 1, 2` of a line, under `a ↦ b ↦ c ↦ c`.
- `line`: the line distance is a `QuasiDist`. Its triangle law is checked by cases.
- `coarse_returns`, `fine_not_returns`, `law_not_returns`.
- `line_exact`: `dist x y ≤ 0 → x = y`.
- `exact_at_zero`: at `ε = 0`, both the chain count and the chain code fall at `a`. It goes through `exact_law_split` and `quasi_exact_law_separate`.
- `codes`: `(7,6,6)` at `ε = 1` and `(7,6,4)` at `ε = 0`.
- `merge_at_coarse`, `count_merges`.
- `reversedScale` and `zero_le_needed`: a scale whose zero is not least. There, with `dist x x = 0`, the law step `a → b` is not a chain step at `1`.

## 3. Last build

- Run through `mpq.sh`: `unclean: []`, `with_axioms: {}`, 50 theorems, 60 declarations, no errors or warnings. Output in `last-build.log`.
- 9 module builds and 1 probe build so far.
- In this toolchain the core lemmas `Nat.succ_ne_zero`, `Nat.succ_add` and `Nat.add_left_cancel` bring in `propext`, so local lemmas replace them.
- The previous version is kept as `ConleyResolution.round1.lean.bak` in the lane folder.

## 4. Frozen targets

1. **Separation:** proved as frozen, and now pushed to its calibration (see §6, finding 1).
2. **Chains:** proved.
3. **Coarser `ε` keeps more:** proved.
   - Coarsening uses only `le_trans`.
   - Real steps need `d x x = 0` and `0 ≤ ε`, and `zero_le_needed` shows `0 ≤ ε` is needed.
   - The triangle law is not carried as a premise.
4. **Exact below the least distance:** proved. It needs `d x x = 0` and `0 ≤ ε` beside `exact`. It goes through `law_split` and `reach_separate` by proof term, and is tested on the witness.
5. **Witness:** proved.
6. **Reading:** marked as a reading, in the module docstring and in `returns_chain_returns`.

## 5. Already in the stock

- **From `ConleySplit`**, called and not reproved: `reach_split`, `law_split`, `level_where_undone`, `reachB_iff`, `lawEdge_decides`, `branchReturnsB_iff`, `law_returns_iff_reach`, and `Merge3`.
- **Elsewhere:** `Frame.Reach.map`, `Continuity.cond_le_cond`, `Continuity.count_le_of_imp`.
- **Not found** in what was read: a separation by binary weight, an ε-chain process, or chain recurrence. I swept `Becoming/`, `stmts.jsonl` and the record names. The hits (`Resolution.lean`, `rest-at-every-resolution`, `recurrent-chain-assembly`) are about other things.

## 6. Unproved, and doubts

**Unproved:**
- The usual chain-recurrent set (the intersection over `ε > 0`, with `< ε`) and the passage `ε → 0`.
- Conley's theorem: on a compact metric space a complete Lyapunov function exists.
- Attractor–repeller pairs and the Morse decomposition.

**Doubts:**
- **Calibration gap.** A Type-valued decision suffices for a separating reading, and its `Prop` form `∨` is necessary. Whether the `Prop` form alone suffices is not settled. This is the same gap `ConleySplit` leaves for `split_needs_wem`.
- **No list.** Without a list, the backward direction is not attempted.
- **Citation.** Kalies, Mischaikow and VanderVorst (2005) is cited from memory and not checked against the text.
- **`≤ ε` versus `< ε`.** Chains here use `≤ ε`; on scales other than `Nat` the two are not compared.

**Findings from the independent read:**
1. **Separation to its end.**
   - (a) `separating_decides_mutual`: no list, no decision premise.
   - (b) `separating_iff_decided_mutual`: holds as an exact iff on listed configurations, from a decision of mutual reach alone. Neither decided steps nor decided equality is needed. The proof goes through the general `separating_iff_decided` for any equivalence. It is placed beside `split_needs_wem` and `zero_level_decides` in the module docstring.
2. **The bound.** Added `bits_lt_pow` and `reachCode_lt_pow`.
3. **The unused triangle law.**
   - The chains are restated over `d : S → S → V`; `d x x = 0` is a premise only where it is used.
   - `quasi_returns_chain_returns` and `quasi_exact_law_separate` give the `QuasiDist` cases.
   - The cost was the scale `M` becoming an explicit argument of `chainProcess`.
   - The optional wall was added as `Witness.zero_le_needed`, about 20 lines.
4. **Header.** Reworded: the intersection over `ε > 0` is called the usual definition, and Conley's theorem is called the existence of a complete Lyapunov function. The `≤ ε` sentence is kept.
5. **`reachCode_along` docstring.** Now says "the same argument as `reach_along`"; it does not call `reach_along`.
6. **Witness and exact theorems.** Added `line_exact` and `exact_at_zero`, which instantiate `exact_law_split` and `quasi_exact_law_separate`. `law_not_returns`'s docstring now says what its proof uses: `quasi_returns_chain_returns` at `0` against `fine_not_returns`.

**Folds:**
- `congr2` is removed in favour of core `congr (congrArg f hb) hc`.
- `bits_congr` and `count_congr` now come from `Nat.le_antisymm` with `bits_le` and `Continuity.count_le_of_imp`.
- The axiom report stays empty.
