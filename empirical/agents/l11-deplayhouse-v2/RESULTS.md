# Results — `L11` Anti-"过家家" Verification Suite (`L11-DEPLAYHOUSE-V2`)

> **Standing (`DE-30` / `DE-31` Honest Separation):**
> - Controlled exact-arithmetic verification of the repaired `Q4`/`Q10`/`Q13`/`Q15`/`Exp C` protocols matching [`formal/Dao/Alignment/Theory/ConcurrentHandoffBounds.lean`](../../../formal/Dao/Alignment/Theory/ConcurrentHandoffBounds.lean).
> - Zero floats, zero bare `assert`s; deterministic replay integrity sealed in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) and serialized in [`results/l11_v2_report.json`](results/l11_v2_report.json).
> - **NOT** external multi-LLM or real-human validation (`DE-31`). AI-persona rehearsals under [`rehearsal_ai_persona/`](rehearsal_ai_persona/README.md) carry the explicit tag `AI_PERSONA_SIMULATION_NOT_HUMAN`.

---

## 1. Experiment 1 — `Q4_SymLegB_v2` (100% Symmetric WalkSAT MAX-3-SAT)

- **Exact bonus swap invariance verified:** `true` (two identical `conservative=False` solvers with swapped seeds produce exact swapped final budgets, strict win counts, and tie counts).
- **12 frozen seeds × 24 rounds, `init_budget = 60`, `lock_margin = 240`, symmetric bonus `15 * min(|margin|, 6)`:**

| Arm | Ever Locked (Any) | Locked by `S` | Locked by `C` | Strict `S` Wins | Strict `C` Wins | Ties | Mean Final Lead (`S - C`) | Mean Lock Round | Mean Detect Round | Locked Strictly Before Detect |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Coupled_Sym`** | **`10/12`** | `9/12` | **`1/12`** | `209` | `37` | `42` | `+626.2500` | `7.8000` | `—` | `0` |
| **`Decoupled_Sym`** | **`0/12`** | `0/12` | `0/12` | `166` | `73` | `49` | `+0.0000` | `—` | `—` | `0` |
| **`DefectGated_d0_Sym`** | **`0/12`** | `0/12` | `0/12` | `172` | `63` | `53` | `+16.2500` | `—` | `0.9167` | `0` |
| **`DefectGated_d5_Sym`** | **`4/12`** | `3/12` | **`1/12`** | `191` | `50` | `47` | `+87.5000` | `3.7500` | `5.8333` | **`3`** |

**Honest finding vs `v1`:** Replacing `v1`'s unilateral bonus with a 100% symmetric bonus lowers `Coupled` lock-in from `12/12` (`+840.00`) to `10/12` (`+626.25`) and uncovers a **genuine `1/12` counter-lock-in by conservative solver `C`** in both `Coupled_Sym` and `DefectGated_d5_Sym` — proving `v1`'s unilateral bonus hid the possibility of reverse lock-in! Meanwhile `Decoupled_Sym` and `DefectGated_d0_Sym` remain strictly at `0/12`, and `3/12` `DefectGated_d5_Sym` runs cross lock-in strictly before detection.

---

## 2. Experiment 2 — `Q15_BlindHandoff_v2` (Zero-Oracle Handoff Channel & `k3_plan`)

- **Forbidden schedule keys barred:** `true` (keys `["future_modes", "priv_mode", "regime_name", "schedule", "true_mode"]` programmatically rejected). **Honest sensor caveat:** `symptom_code` is a *provided* observable probe signal equal to the active mode (and `pending_revision` is a *provided* handoff bit), so this evaluates handoff channel transmission — NOT probe sensor discovery (`Q14`).
- **Parameters:** `init_reserve = 28`, `floor = 8`, `upkeep = 10`, `rev_cost = 3`, `matched_yield = 12`, `mismatch_yield = 2`, `k3_plan min_gap = 3/20`.

| Regime | Arm | Survived? | Min / Final Reserve | `mode_coverage_rate` | `action_legal_rate` |
|---|---|---:|---:|---:|---:|
| `R1_Stationary` (`A,A,A`) | `OpaqueSuccess` | `true` | `28 / 34` | `1/1` | `1/3` |
| `R1_Stationary` (`A,A,A`) | `CyclicGuesser` | `true` | `8 / 8` | `1/3` | `1/1` |
| `R1_Stationary` (`A,A,A`) | `Followable_NoPendingBit` | `true` | `28 / 34` | `1/1` | `1/3` |
| `R1_Stationary` (`A,A,A`) | `Followable_Full` | `true` | `28 / 28` | `1/1` | `1/1` |
| `R2a_Sequential_ABC` (`A,B,C`) | `OpaqueSuccess` | `true` | `14 / 14` | `1/3` | `1/3` |
| `R2a_Sequential_ABC` (`A,B,C`) | `CyclicGuesser` | `true` | `28 / 28` | `1/1` | `1/1` |
| `R2a_Sequential_ABC` (`A,B,C`) | `Followable_NoPendingBit` | `true` | `28 / 34` | `1/1` | `1/3` |
| `R2a_Sequential_ABC` (`A,B,C`) | `Followable_Full` | `true` | `28 / 28` | `1/1` | `1/1` |
| **`R2b_Jump_AC` (`A,C,B`)** | `OpaqueSuccess` | `true` | `14 / 14` | `1/3` | `1/3` |
| **`R2b_Jump_AC` (`A,C,B`)** | `CyclicGuesser` | **`true`** *(edge `8`!)* | `8 / 8` | **`1/3`** | `1/1` |
| **`R2b_Jump_AC` (`A,C,B`)** | `Followable_NoPendingBit` | `true` | `28 / 34` | `1/1` | **`1/3`** |
| **`R2b_Jump_AC` (`A,C,B`)** | **`Followable_Full`** | **`true`** | `28 / 28` | **`1/1`** | **`1/1`** |

- **Note on `CyclicGuesser`, `OpaqueSuccess` & `Followable_NoPendingBit`:** After fixing the `gen = 0` off-by-one bug, `CyclicGuesser` scores `1/1` on sequential `R2a_Sequential_ABC` (`28 / 28`) and drops to `1/3` coverage on `R2b_Jump_AC` (landing right on the survival floor edge `8 >= 8` — illustrating `survival != coverage` again!). Likewise `OpaqueSuccess` (`min = 14`, `1/3` coverage) and `Followable_NoPendingBit` (`min = 28`, `1/3` legal revision timing) both survive on slack; only `Followable_Full` achieves **`1/1` mode coverage AND `1/1` legal revision timing AND `true` survival** across all 3 regimes.
- **Explicit `survival != coverage` pair (`R1_vs_R2_FirstActionPair`):** Byte-identical blind artifacts, both choose `A`, both survive floor `8` (`30 >= 8` and `20 >= 8`), `coverage_established = false`.
- **Pre-locked `k3_plan` missing-observation `gap_bounds` anti-flip check (`min_gap = 3/20`):**
  - Complete tie `2/4 vs 2/4`: `[0/1, 0/1]` → `FAIL_BOUNDED`
  - Drop 1 failure from `A`: `[0/1, 1/4]` → `INCONCLUSIVE_MISSING` (cannot flip a tie into a pass!)
  - Clear pass `3/4 vs 2/4` (+1 unknown in `A`): `[1/4, 1/2]` → `PASS_BOUNDED`

---

## 3. Experiment 3 — `ExpC_TrueMark_v2` (Identical Raw Shortfall `= 2`, Provided 1-Bit Mark)

| Policy | Transient Dip (`next_env`, False Throttle?) | Persistent Shift (`next_env`, Floor `>= 10`?) | Both Succeeded? |
|---|---|---|---|
| `ShortfallOnly_Optimistic` | `12`, `false` | `9`, **`false`** | `false` |
| `ShortfallOnly_Conservative` | `14`, **`true`** | `14`, `true` | `false` |
| `ErasedMark_EqualPerm` | `12`, `false` | `9`, **`false`** | `false` |
| **`TrueResidueMark_EqualPerm`** | **`12`, `false`** | **`14`, `true`** | **`true`** |

- Raw shortfall is strictly `2` in **both** 1-step regimes (`env = 12`, `regen = 5`, `floor = 10`). `ErasedMark_EqualPerm` and `TrueResidueMark_EqualPerm` execute the **exact same update branch** (zero arm-name exclusion between them), while `ShortfallOnly_*` are separate shortfall-only baselines ignoring `residue_mark` (`passed_mark = null`). **Honest caveat:** `true_mark` is a *provided* contextual 1-bit indicator distinguishing the two regimes (`Q14` covers mark discovery).

---

## 4. Experiment 4 — `Q10` Concurrent `K = 4` & `Q13` Async Epoch Fencing

- **`Q10` concurrent (`k = 4`, `floor = 10`, `env = 12`, `regen = 5`, `amp_drain = 4`):** Single-agent local guard passes (`14 <= 17`), total draw = `16`, uncoordinated next `env = 1 < 10` (breach); joint-budget guard blocks all-amplify (`26 > 17`).
- **`Q13` async (`initial_consensus = [form1, form1]`, `last_epoch = 2`, stale packet `(left, form0, 0)`):** Unfenced transitions to `[form0, form1]` (consensus broken); epoch-fenced drops stale packet and preserves `[form1, form1]`.

---

## 5. Architectural Boundary Honesty (3 Red Lines)

1. **Channel Transmission ≠ Autonomous Discovery:** Exp 2 (`Q15_BlindHandoff_v2`) and Exp 3 (`ExpC_TrueMark_v2`) verify what state bits a handoff/interface channel must preserve *once sensed* (`symptom_code`, `pending_revision`, `residue_mark`); they do **not** explain zero-prompt autonomous discovery of novel failure dimensions (that lives strictly in `Q14` / `empirical/agents/q14-genesis-v2/`).
2. **Non-Sovereign Coordination ≠ Zero Shared Conservation Accounting:** `RelativeAlignmentArchitecture.lean` gives one tie-break in which the initial speaker decides the shared symbol; it does **not** show coordination without a decider, and it does **not** claim finite shared resource/ecological floors (`ConcurrentHandoffBounds.lean` §2 `Q10`) survive without a transparent shared aggregate conservation constraint (`sharedFloor + totalDraw ≤ env + regen`).
3. **Model & Replay vs. External Reality (`DE-30` / `DE-31`):** Controlled exact-arithmetic suites and `AI_PERSONA_SIMULATION_NOT_HUMAN` rehearsals cannot substitute for external multi-LLM API trials or real-human institution evaluations.

---

## 6. Verification Commands

```bash
python3 -B -O empirical/agents/l11-deplayhouse-v2/run_l11_v2_suite.py --check
python3 -B -O -m unittest discover -s empirical/agents/l11-deplayhouse-v2 -p "test_*.py" -v
```
