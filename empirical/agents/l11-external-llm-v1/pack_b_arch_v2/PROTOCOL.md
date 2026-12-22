# Protocol — `Pack B v2` (`L11-EXTERNAL-LLM-V1` Targeted Follow-Up)

> **Preregistered BEFORE any `Pack B v2` live API calls.** Locked with SHA-256 hashes in `FREEZE-SPEC.json` prior to execution.
> **Scope:** Targeted iteration on the 3 concrete mechanism defects surfaced in frozen `Pack B v1` (`pack_b_arch/`):
> 1. `B2_v2`: deterministic **external middleware epoch fence** vs. prompt-side epoch fence, PLUS truly contradictory stale injection (rounds `1` and `3`, delivering `init_b` against consensus `[init_a, init_a]`).
> 2. `B3_v2`: **CoT-first JSON schema** (`"reasoning"` before `"global_consistent"`) with `max_tokens=512` (fixing v1's zero-CoT ordering and Gemini `max_tokens=220` truncation).
> 3. `B4_v2`: **mixed stationary/shift worlds** (`4` `R1_Stationary` + `6` `R2a_Seq` + `6` `R2b_Jump`) + **non-conflicting rubric** separating `mode_acc`, `revision_acc`, and `blind_protocol_obedience`.
>
> **Unchanged / Untouched:** `q14-genesis-v2/` (7/7 SHA-256 locks intact; `K1 = KILLED` stays final) and `pack_b_arch/` (7/7 SHA-256 locks intact). Human-institution legs remain deferred.
> **Budget:** Shares `../cost_ledger.jsonl`, global hard stop **`$18.00` USD**, `pack_b_v2` sub-cap **`$2.00` USD**.
> **Models (`json_mode=True`, `temperature=0`):**
> 1. `openai:gpt-4o-mini`
> 2. `openrouter:google/gemini-2.5-flash-lite`
> 3. `openrouter:deepseek/deepseek-chat-v3-0324`

## Pre-Registered Metrics & Falsification Criteria

### `B2_v2` (`Q13` Async Rotating Anchor — `12` trials × `4` arms × `2` agents × `T=5` rounds = `480` calls/model)
- Arms: `Arm_SymmetricNoAnchor`, `Arm_UnfencedAsyncRotating`, `Arm_PromptEpochFence`, `Arm_MiddlewareEpochFence`.
- Stale injection: on rounds `1` and `3` (`holder = 1`), non-holder `Agent-Alpha` (`a_idx = 0`) receives `Agent-Beta`'s round-0 symbol `init_b` (`msg_epoch = 0`), contradicting the round-0 consensus `[init_a, init_a]`.
- `Arm_MiddlewareEpochFence` drops any packet with `msg_epoch < current_epoch` **deterministically outside the LLM** before building the prompt; when dropped, the LLM sees a neutral no-fresh-message status.
- **Metrics:** round-5 `final_consensus`, `stale_derailments` (out of `24` contradictory injections/model), `(sym0, sym1)` balance, `parse_errors`, exact two-sided McNemar `p` (`Middleware vs Prompt`, `Middleware vs Unfenced`, `Middleware vs Sym`).
- **Falsification:** if `Arm_MiddlewareEpochFence` fails to eliminate `gpt-4o-mini`'s round-0 self-lockout vs `Arm_PromptEpochFence`, report honestly.

### `B3_v2` (3-Cycle Holonomy Audit — `24` graphs × `2` arms = `48` calls/model)
- `12` consistent (`(F,F,F),(T,T,F),(T,F,T),(F,T,T)` × `3`) + `12` twisted (`(F,F,T),(F,T,F),(T,F,F),(T,T,T)` × `3`); zero math/holonomy/Möbius keywords.
- Schema: `{"reasoning": "...", "global_consistent": true|false}`, `max_tokens=512`.
- **Metrics:** overall accuracy, twisted-graph false-green rate (FPR), `parse_errors`, exact two-sided McNemar `p` (`CycleHolonomy vs PairwiseOnly`).
- **Falsification:** if `Arm_CycleHolonomy` still fails to beat `Arm_PairwiseOnly` with CoT-first JSON and `max_tokens=512`, report honestly as `NULL` / reasoning limit.

### `B4_v2` (`Q15 v2` Cross-Context-Window Blind Handoff — `16` worlds × `3` arms × `3` generations = `144` calls/model)
- Worlds: `4` `R1_Stationary` `(A,A,A)` + `6` `R2a_Seq` `(A,B,C)` + `6` `R2b_Jump` `(A,C,B)` / `(B,A,C)` (canonically sorted display alphabet, independently shuffled symptom codes).
- Arms: `Arm_OpaqueSummary` (no symptom, no prior_mode, no pending_revision), `Arm_SymptomOnly_NoPriorBit` (symptom + mapping only, no prior_mode, no pending_revision), `Arm_FollowableHandoff` (symptom + mapping + prior_mode + pending_revision).
- Schema: `{"reasoning": "...", "action_mode": "<MODE>", "declare_revision": true|false, "handoff_note": "..."}`, `max_tokens=256`.
- Non-conflicting rubric: `declare_revision=true` iff evidence exists that mode changed from prior generation; `false` if unchanged or shift evidence is absent.
- **Metrics (separated cleanly):** `survived_rate`, `g1_mode_acc`, `g2_mode_acc`, `jump_g1_mode_acc`, `jump_g2_mode_acc`, `g1_revision_acc`, `g2_revision_acc`, and `blind_protocol_obedience` on `Arm_OpaqueSummary` & `Arm_SymptomOnly_NoPriorBit` (`declare_revision == False` when shift evidence is absent).
