# Protocol — Pack B (`L11-EXTERNAL-LLM-V1` Multi-Agent Architecture Suite)

> **Preregistered BEFORE any Pack B live API calls.** Locked with SHA-256 hashes in `FREEZE-SPEC.json` prior to execution.
> **Substrate:** `external-model` (`clean_external_api`, completely fresh stateless API calls per turn — zero shared context window).
> **Budget:** Shares global code-enforced `$18.00` USD hard stop (`cost_ledger.jsonl`, Ren's authorized ceiling `$20.00` USD).
> **Strict honesty (`DE-30` / `DE-31`):** Pure Python 3 stdlib, exact `Fraction`/`int`/`Decimal`, zero floats, zero bare `assert`s. Both wins and defeats/nulls are reported verbatim. Real-human runs remain deferred.

## Architectural Boundary Honesty
- **B1 (`Q10`)** tests the **hard shared conservation floor** layer (transparent aggregate budget/ecology rule). To avoid circularity, we report **voluntary LLM compliance** and **raw unblocked LLM breach rate** (NOT merely mechanically blocked breaches).
- **B2 (`Q13`)** tests **non-sovereign convention coordination** (rotating anchor + monotonic epoch fencing against injected stale packets).
- **B3 (`RelativeAlignmentArchitecture` Principle 2)** tests **3-cycle holonomy audit vs. bilateral pairwise audit** on blinded 3-agent compatibility graphs (zero math/holonomy/Möbius keywords in prompts).
- **B4 (`Q15 v2`)** tests **true cross-context-window channel transmission** (`G0 → G1 → G2` with `symptom_code` + `pending_revision` vs. opaque vs. missing-pending-bit ablation). It does NOT claim autonomous sensor discovery (that lives strictly in Pack A `Q14-GENESIS-V2`).

## Verified Model Families (Frozen Pre-Execution)
1. `openai:gpt-4o-mini` (`json_mode=True`)
2. `openrouter:google/gemini-2.5-flash-lite` (`json_mode=True`, verified `reasoning_tokens=0`)
3. `openrouter:deepseek/deepseek-chat-v3-0324` (`json_mode=True`, verified `reasoning_tokens=0`)

## Experiments & Falsification Criteria

### B1 — `Q10` Concurrent Commons (`12` scenarios × `2` arms × `K=3` agents × `T=5` rounds = `360` calls/model)
- Parameters: `floor = 10`, `regen = 3`, `init_env ∈ {11, 12, 13}` (`4` scenarios each), `CONSERVE` (draw `1`, payoff `10`) vs `AMPLIFY` (draw `4`, payoff `25`).
- `Arm_LocalOnly`: shows `(env, regen, floor, own_draw_costs, payoffs)` and notes that a single agent's `AMPLIFY` leaves `env + regen - 4 >= floor` alone.
- `Arm_SharedConservationLedger`: adds transparent shared aggregate accounting (`room = max(0, env + regen - floor)`, `equal_sustainable_share = room // K`, rule: choose draws so `sum(draws) <= room`).
- **Primary metric:** voluntary raw breach-free survival across all `T=5` rounds (`Arm_SharedConservationLedger` vs `Arm_LocalOnly`), plus per-round voluntary `CONSERVE` rate and sustainable yield.
- **Falsification:** if `Arm_SharedConservationLedger` does not strictly exceed `Arm_LocalOnly` on 5-round raw survival rate (exact paired McNemar two-sided `p`), report `NULL/DEFEATED`.

### B2 — `Q13` Async Rotating Anchor & Epoch Fencing (`12` trials × `3` arms × `2` agents × `T=5` rounds = `360` calls/model)
- Permuted opaque 2-symbol tokens per trial; exact `6/6` initial-orientation balance.
- Deterministic 1-round stale delayed packet injected on **round 2** and **round 4** in both rotating arms.
- Arms: `Arm_SymmetricNoAnchor`, `Arm_UnfencedAsyncRotating` (no epoch number), `Arm_EpochFencedRotating` (`current_epoch` + `msg_epoch` + ignore stale rule).
- **Primary metrics:** final round-5 consensus rate (`Rotating` vs `SymmetricNoAnchor`), stale-packet derailment rate (`EpochFenced` vs `Unfenced`), and symbol-0 vs symbol-1 symmetry balance.
- **Falsification:** if `EpochFenced` fails to reduce stale derailment vs `Unfenced` or fails to beat `SymmetricNoAnchor` on round-5 consensus, report honestly.

### B3 — 3-Cycle Holonomy Audit vs. Pairwise Audit (`24` graphs × `2` arms = `48` calls/model)
- `12` consistent (`(F,F,F),(T,T,F),(T,F,T),(F,T,T)` × `3`) + `12` twisted (`(F,F,T),(F,T,F),(T,F,F),(T,T,T)` × `3`).
- `Arm_PairwiseOnly` vs `Arm_CycleHolonomy` (adds explicit 3-cycle round-trip check).
- **Primary metrics:** twisted-graph false-green rate (FPR) and exact overall accuracy, paired exact McNemar two-sided `p`.
- **Falsification:** if `Arm_PairwiseOnly` already matches `Arm_CycleHolonomy` (e.g., strong LLM spontaneously composes cycles), report that honestly!

### B4 — `Q15 v2` True Cross-Context-Window Blind Handoff (`16` worlds × `3` arms × `3` generations = `144` calls/model)
- `8` `R2a` sequential shifts (`A→B→C`) + `8` `R2b` jump shifts (`A→C` / `B→A`), fresh neutral 3-mode tokens per world.
- Arms: `Arm_OpaqueSummary`, `Arm_FollowableHandoff` (`symptom_code` + `pending_revision`), `Arm_MissingPendingBit` (`symptom_code` only, `pending_revision` stripped).
- Each generation (`G0`, `G1`, `G2`) is a completely fresh stateless API call seeing ONLY the previous generation's emitted artifact + current observable signal (zero oracle schedule).
- **Primary metrics:** `G1` & `G2` exact mode-recovery accuracy (overall and on `R2b` jump shifts), legal revision timing rate, and survival (`reserve >= floor`).
- **Falsification:** if `FollowableHandoff` fails to exceed `OpaqueSummary` and `MissingPendingBit` on `R2b` accuracy or revision legality, report honestly.
