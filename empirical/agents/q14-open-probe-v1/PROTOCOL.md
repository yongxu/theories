# Protocol — `Q14-OPEN-PROBE-V1` (Zero-Oracle Version-Space Solver & 2-Step LLM Test)

> **Preregistered BEFORE execution.** Locked with SHA-256 hashes in `FREEZE-SPEC.json`.
> **Paired formal proof:** [`formal/Dao/Alignment/Theory/OpenProbeWall.lean`](../../../formal/Dao/Alignment/Theory/OpenProbeWall.lean) (`#[]` zero-axiom `Init`-only).
> **Read-only against frozen `q14-genesis-v2/`:** reads public Stage-1 observations + `ports` + `x_unseen` only (zero access to `truth_table_rule0/1`, `R0`, `R1`, or `is_control` during solving!).

## Two Parts
1. **Part 1 — Deterministic Zero-Oracle `VersionSpaceDisagreementSolver` (`$0`):**
   - Evaluates all `32` `track_b_open` twin pairs (public Stage-1 inputs only, `64` worlds / `32` unique Stage-1 views) + `8` controls (`40` unique public views).
   - Enumerates all candidate 2-port conjunctions (`(p_a == va) AND (p_b == vb)`) and 3-port guarded conjunctions (`(p_a == va) AND (p_b == vb) AND (p_c == vc)`), optionally inverted (`out_pos ∈ {0, 1}`), consistent with the 4 public observations.
   - Chooses an open probe `x_probe ≠ x_unseen` maximizing worst-case elimination among surviving hypotheses that disagree on `x_unseen`, and sets `abstain = True` iff all surviving hypotheses agree on `x_unseen`.
   - Measures exact `Fraction` separation rate on `32` twin pairs (vs. `gpt-4o-mini` `1.04%`, `deepseek` `14.06%`, random `1/9 = 11.1%`) AND empirically verifies `OpenProbeWall.openObservationAbstentionWall` on the `8` controls.
2. **Part 2 — Tiny `< $0.20` 2-Step Version-Space Prompt Test (External LLMs):**
   - Shared `l11-external-llm-v1/cost_ledger.jsonl` (`pack="q14_open_probe_v1"`, sub-cap `$0.50`, global `$18.00` hard stop).
   - Balanced `16`-pair slice (`8` primary + `8` shift unique Stage-1 views) on `openai:gpt-4o-mini` and `openrouter:deepseek/deepseek-chat-v3-0324` (`32` total calls, `json_mode=True`, `max_tokens=512`, `temperature=0`).
   - Asks each model to construct two explicit consistent boolean rules `h0_rule`, `h1_rule` that **disagree on `x_unseen`**, then output an open probe `!= x_unseen` separating them.
   - Compares exact separation rate against `Pack A` baseline (`gpt-4o-mini`: `2/192 = 0.010417`; `deepseek`: `27/192 = 0.140625`). Honest win OR defeat reported verbatim.
