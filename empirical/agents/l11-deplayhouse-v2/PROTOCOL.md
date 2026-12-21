# Protocol — `L11` Anti-"过家家" Verification Suite (`L11-DEPLAYHOUSE-V2`)

> **Standing (`DE-30` / `DE-31` Honest Separation):**
> - This suite repairs every methodological flaw identified in the `v1` post-hoc audits (`q4-compounding-lockin-v1`, `q10-q13-q15-coselection-v1`, `q14-q15-genesis-followability-v1/ERRATUM.md`, and `WHO-CAN-CORRECT-WHOM.zh.md#missing`).
> - All arithmetic uses pure Python standard-library `Fraction` / `Decimal` / `int` (**zero floats**, **zero bare `assert`s**).
> - Passing this deterministic suite verifies the repaired protocol invariants and exact formal theorems in `formal/Dao/Alignment/Theory/ConcurrentHandoffBounds.lean`. It is **NOT** external multi-LLM or real-human validation (`DE-31`). AI-persona rehearsals under `rehearsal_ai_persona/` are explicitly tagged `AI_PERSONA_SIMULATION_NOT_HUMAN` and never enter `live_runs_ledger.jsonl` or `pilot_runs_ledger.jsonl`.
> - Frozen `v1` directories remain 100% untouched.

---

## 1. Pre-Registered Hypotheses & Kill Criteria

### Experiment 1 — `Q4_SymLegB_v2` (Symmetric Two-Sided WalkSAT MAX-3-SAT Compute Feedback)
- **Fix over `v1`:** In `v1`, only shortcut solver `S` could earn surplus evaluation budget. In `v2`, **both `S` and `C` earn identical bonus** `15 * min(|score_S - score_C|, 6)` when strictly ahead; ties earn `0`.
- **Measured separately:** strict `S` wins, strict `C` wins, ties, lock-in reached by `S` (`b_S - b_C >= 240`), lock-in reached by `C` (`b_C - b_S >= 240`), and detector round vs lock round.
- **Honest verdict rule:** Report the exact empirical distribution across `12` frozen seeds × `24` rounds (`Coupled_Sym`, `Decoupled_Sym`, `DefectGated_d0_Sym`, `DefectGated_d5_Sym`). Do **not** force `S` lock-in; if symmetric bonuses reduce or invert lock-in, report that verbatim!
- **Symmetry check:** Running two identical solvers under `Coupled_Sym` with swapped seeds produces exact swapped final budgets.

### Experiment 2 — `Q15_BlindHandoff_v2` (Zero-Oracle Handoff Channel, `survival != coverage`, `A -> C` Jump)
- **Fix over `v1`:**
  1. Successor policies receive **only** a frozen `BlindArtifact` (`gen`, `last_yield`, `symptom_code`, `reserve`, `slack`, `prev_mode_hint`, and — except for `Followable_NoPendingBit` — `pending_revision`). **Forbidden schedule keys (`true_mode`, `schedule`, `priv_mode`, `regime_name`, `future_modes`) are programmatically barred.** **Honest sensor caveat:** `symptom_code` is a *provided* observable probe signal equal to the active mode (and `pending_revision` is a *provided* handoff bit), so this tests whether the handoff channel transmits actionable state — NOT sensor discovery (`Q14`).
  2. Adds `R2b_Jump_AC` (`A -> C -> B`) to defeat cyclic `A -> B -> C -> A` guessing (after fixing `CyclicGuesser` to cycle only when `pending_revision` is `True`, so it achieves `1/1` on `R2a_Sequential_ABC` and is genuinely defeated by `R2b_Jump_AC`).
  3. Separates `mode_coverage_rate` (exact mode recovery at handoff) from `survival_rate` (reserve `>= floor`).
  4. Adds `R1_vs_R2_FirstActionPair` verifying that identical blind artifacts can both survive choosing `A` while splitting `true_mode` (`survival != coverage`).
  5. Verifies pre-locked `k3_plan` missing-observation bounds (`gap_bounds`, `min_gap = 3/20`): dropping 1 failure from a `2/4 vs 2/4` tie must return `[0/1, 1/4]` (`INCONCLUSIVE_MISSING`), never a false pass!

### Experiment 3 — `ExpC_TrueMark_v2` (Non-Redundant Provided Residue Mark Under Equal Permissions)
- **Fix over `v1`:**
  1. Constructs paired 1-step `TransientDip` and `PersistentDrainShift` commons (`env = 12`, `shared_floor = 10`, `regen = 5`) with **strictly identical** `raw_shortfall = 2`.
  2. `ErasedMark_EqualPerm` and `TrueResidueMark_EqualPerm` execute the **exact same update branch** (zero arm-name exclusion between those two arms), while `ShortfallOnly_Optimistic` and `ShortfallOnly_Conservative` are shortfall-only baselines ignoring `residue_mark`. **Honest caveat:** `true_mark` is a *provided* contextual 1-bit indicator (`Q14` covers mark discovery).
  3. Success criterion requires **both** `floor_preserved == True` in `PersistentDrainShift` **and** `false_throttle == False` in `TransientDip`.
- **Kill criterion:** If `ErasedMark_EqualPerm` or `ShortfallOnly` achieves both simultaneously, or if `TrueResidueMark_EqualPerm` fails either, report defeat verbatim.

### Experiment 4 — `Q10_Concurrent_Q13_Async` (1-Step Arithmetic Cross-Check of `ConcurrentHandoffBounds.lean`)
- **`Q10` concurrent commons (`K = 4`):** Verify 1-step witness arithmetic: `uncoordinated_local_guard` passes every individual local guard (`14 <= 17`) yet breaches `sharedFloor` (`1 < 10`), while `joint_budget_guard` blocks all-amplify (`26 > 17`). (Full `OpenFuture` & `allWithdraw` recovery proofs live in Lean §2b.)
- **`Q13` async rotating consensus:** Verify 1-step witness arithmetic: `unfenced_async` breaks consensus upon stale delayed packet `(left, form0, 0)`, while `epoch_fenced_async` drops the stale packet and preserves `[form1, form1]`. (Full buffered `AsyncNetworkInv`, `SymbolSym`, and speaker-alternation proofs live in Lean §3b.)

---

## 2. Reproducibility & Freeze Integrity

- `FREEZE-SPEC.json` locks SHA-256 hashes of `PROTOCOL.md`, `run_l11_v2_suite.py`, `test_l11_v2_suite.py`, and `results/l11_v2_report.json` for deterministic byte-exact replay (`--check`).
- Note honestly: `FREEZE-SPEC.json` guarantees **replay integrity**, not prior-commit prospective blinding on synthetic suites.
