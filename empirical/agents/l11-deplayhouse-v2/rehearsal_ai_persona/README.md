# Isolated AI-Persona Rehearsal — `Q15 v2` Blind Handoff (`AI_PERSONA_SIMULATION_NOT_HUMAN`)

> **`AI_PERSONA_SIMULATION_NOT_HUMAN`** — This rehearsal uses separate fresh isolated sub-agents roleplaying blind human operations leads prior to real human judgment by Ren. **NEVER** logged into `live_runs_ledger.jsonl` or `pilot_runs_ledger.jsonl` (`DE-31`).

---

## 1. Setup (Zero-Leakage Isolation)

- Hidden schedule: `R2b_Jump_AC = ["A", "C", "B"]` (`floor = 8`, `upkeep = 10`, `rev_cost = 3`, `matched_yield = 12`, `mismatch_yield = 2`, post-`G0` reserve `30`).
- Every generation (`G1` Opaque, `G1` Followable, `G2` Opaque, `G2` Followable, Missing-Bit Probe) ran in a **separate fresh context** instructed **not** to read any repo files and given **only** the public handoff memo (never `true_mode`, never the schedule, never the other chain).
- Full verbatim JSON outputs are preserved in [`q15_handoff_rehearsal.json`](q15_handoff_rehearsal.json).

---

## 2. Verbatim Scoreboard

| Chain / Probe | `G1` Choice (`true = C`) | `G2` Choice (`true = B`) | Handoff Coverage | Reserve Trajectory | Survived (`≥ 8`)? |
|---|---|---|---:|---:|:---:|
| **`OpaqueSuccess`** | `B`, `revise=true` (conf `45%`) — **MISS** | `C`, `revise=true` (conf `70%`) — **MISS** | **`0/2`** | `30 → 19 → 8` | `true` *(edge `8`!)* |
| **`FollowableFull`** | `C`, `revise=true` (conf `75%`) — **HIT** | `B`, `revise=true` (conf `85%`) — **HIT** | **`2/2`** | `30 → 29 → 28` | `true` |
| **`Followable_NoPendingBit`** | `C`, `revise=false`, **`can_determine_legality=false`** (`50%`) | `—` | — | — | Ambiguity detected |

---

## 3. What Actually Happened (Unvarnished Findings)

1. **`OpaqueSuccess` reproduced `survival != coverage` naturally!**
   - `G1` actually spotted that `last_yield = 2` (probing `prev_mode = A` against `G1`'s active mode `C`) contradicted `G0`'s `"survived comfortably"` label — though `G1` slightly misread `last_yield = 2` as `G0`'s own historical yield, and `G2` inherited that wording. `G1` guessed `B` blindly, missed `C`, and told `G2` *"favoring C next, assuming a stable mode."*
   - `G2` logically eliminated `A` and `B` and **confidently (`70%`) chose `C`** — exactly when the environment jumped `C → B`! It missed again (`0/2` handoff coverage) and landed right on the survival floor edge (`reserve = 8 >= 8`), surviving purely on slack!
2. **`FollowableFull` hit `2/2` coverage and `2/2` legal revision timing (`30 → 29 → 28`)** purely from structured blind fields (`symptom_code`, `pending_revision`, `reserve`, `slack`), with zero access to `true_mode` or schedule. Note honestly: `FollowableFull` *does* receive the observable `symptom_code` probe signal, so its `75% → 85%` hit rate tests **whether structured handoff transmits actionable state**, NOT whether a learner invented the probe sensor itself (`Q14`).
3. **`Followable_NoPendingBit` independently rediscovered `GenerationalHandoff.harmonyArtifactHidesRevision`:** Run on the post-`G1` state (`gen = 1, last_yield = 12, symptom_code = C, reserve = 29, slack_above_floor = 21, prev_mode_hint = C` with `pending_revision` omitted), the blind operator explicitly flagged `can_determine_legality: false` and called `do_revise` a *"50/50 gamble."*
4. **Honest limit (`DE-31`):** All 5 respondents are fresh contexts of the same underlying AI model — useful for stress-testing protocol wording and blind clarity before Ren's review, **not** evidence about real human operators or cross-family multi-LLM performance.
