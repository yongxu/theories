# Skeptical Human-Persona Review & Resolution Tracker (`AI_PERSONA_SIMULATION_NOT_HUMAN`)

> **`AI_PERSONA_SIMULATION_NOT_HUMAN`** — Independent read-only adversarial audit performed by a fresh isolated `research` sub-agent (zero edits, zero test runs, explicitly instructed not to approve politely). Never logged into `live_runs_ledger.jsonl` or `pilot_runs_ledger.jsonl` (`DE-31`).

---

## 1. Original Verdict: `PASS_WITH_FIXES`

The reviewer audited all 6 files in `/Users/ren/.gemini/antigravity/worktrees/theories-l11-deplayhouse-1222` and caught **4 blocking issues** and **5 recommended cleanups** — zero hygiene violations (zero floats, zero bare `assert`s, zero `funext`/`Quot`/`Classical`/`.injEq`/`sorry`/`axiom`, zero frozen `v1` edits).

## 2. Resolution Tracker (Every Item Resolved Before Re-Freeze)

| # | Severity | Finding | Exact Fix Applied |
|---|---|---|---|
| **B1** | Blocking | Lean §3 `NonStaleEpochValid` baked `msg.sym = peerSym` directly into `deliver` (circular hypothesis; no buffer, no `sendEpoch ≤ s.epoch`, `hSym` only covered `bcast`). | Rewrote §3 in `ConcurrentHandoffBounds.lean` with an **explicit `inFlight : List AsyncMsg` buffer** and **ZERO payload precondition on `deliver`**. Joint invariant `AsyncNetworkInv` proves consensus + watermarks + `m.sendEpoch ≤ s.epoch ∧ (m.sendEpoch = s.epoch → m.sym = s.leftSym)` endogenously from `broadcast`, plus general stale-packet drop and full `SymbolSym` on **both** `broadcast` and `deliver`. |
| **B2** | Blocking | Exp 2 `CyclicGuesser` had a `gen = 0` off-by-one bug (`0/1` on `R2a_Sequential_ABC`), and `PROTOCOL.md`/`RESULTS.md` did not clearly disclose that `symptom_code = true_mode` is a *provided* probe sensor. | Fixed `CyclicGuesser` in `run_l11_v2_suite.py` to cycle only when `pending_revision` is `True` (so it passes `1/1` on `R2a_Sequential_ABC` and is genuinely defeated by `R2b_Jump_AC`!). Added explicit sensor-channel caveats in `run_l11_v2_suite.py`, `PROTOCOL.md`, and `RESULTS.md`, and added `R2a_Sequential_ABC` assertion in `test_l11_v2_suite.py`. |
| **B3** | Blocking | Doc/code parity mismatches: (a) `rehearsal_ai_persona/README.md` cited `OnlineHandoff.harmonyArtifactHidesRevision` instead of `GenerationalHandoff`; (b) `PROTOCOL.md` cited `K = 4, init_env = 18, step-5` for 1-step `env = 12` Exp 3; (c) `PROTOCOL.md` cited unimplemented `OpenFuture` & `dominance_index = 0/1` in Exp 4; (d) `INCONCLUSIVE` vs `INCONCLUSIVE_MISSING` & undocumented `min_gap = 3/20`. | Fixed ALL 4 mismatches verbatim across `rehearsal_ai_persona/README.md`, `PROTOCOL.md`, and `RESULTS.md`. |
| **B4** | Blocking | Exp 3 & Lean §5 wording risked implying causal *generation* of `residueMark` / `true_mark`, and claimed zero arm-name exclusion globally while `ShortfallOnly_*` branched on `policy`. | Clarified in `ConcurrentHandoffBounds.lean`, `run_l11_v2_suite.py`, `PROTOCOL.md`, and `RESULTS.md` that `residueMark` / `true_mark` is a *provided* contextual 1-bit indicator (`Q14` covers mark discovery), narrowed equal-branch wording strictly to `(ErasedMark_EqualPerm, TrueResidueMark_EqualPerm)`, and set `passed_mark = None` on `ShortfallOnly_*`. |
| **M1** | Minor | `jointBudgetConcurrentProcess` `openLocus` returned `true` whenever the *first* action was `.withdraw`. | Replaced with `allWithdraw acts` (`true` iff ALL `k` agents chose `.withdraw`) and proved `allWithdrawRepeatWithdraw`. |
| **M2** | Minor | `blindArtifactRecoveryIff` exposed only `←` (`.mpr`), not full `↔`, and checked `triYield r.symptom r.symptom = 12`. | Exposed the full `↔` directly from `OnlineHandoff.recoveryIffReadsPending` and removed the redundant self-match conjunct. |
| **M3** | Minor | `l11ConcurrentHandoffSynthesis` omitted `symDelayedEqualStartStaysBalanced` and `symDelayedLockInIff` despite comment. | Added both directly to the theorem type and proof term of `l11ConcurrentHandoffSynthesis`. |
| **M4** | Minor | `rehearsal_ai_persona/README.md` omitted the `missing_pending_bit_probe` state (`reserve = 29, slack = 21`) and `G1` `last_yield = 2` probe semantics. | Documented both explicitly in `rehearsal_ai_persona/README.md`. |
| **M5** | Minor | `concurrentGuardParamIndep` is a constant-in-norm `ParamIndep` witness. | Replaced abstract `Bool` with explicit `ConcurrentNorm` (`localOnly` vs `jointBudget`) and honestly documented it as a constant-in-norm instantiation of `独 ⊭`. |

## 3. `Q5` Bearer-Veto Review Notes (For Ren)

- **Estimated human review time:** ~20–30 min for the focused packet + Python suite; ~5 min using `REN-HUMAN-REVIEW-PACKET.zh.md`.
- **Biggest residual honesty boundary to keep in view:** Both Exp 2 (`Q15`) and Exp 3 (`Exp C`) still test *transmission/use* of a provided observable signal (`symptom_code`, `pending_revision`, `residueMark`) — they do **not** test how an agent discovers those signals from scratch (`Q14`, currently being rebuilt separately in `q14-genesis-v2/` and `OnlineDistinctionGenesis.lean`).
- **Strongest empirical-methodological win:** Exp 1 (`Q4_SymLegB_v2`) uncovered a genuine **`1/12` counter-lock-in by conservative solver `C`** once the unilateral bonus bias from `v1` was removed.
