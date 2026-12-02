# Independent Two-Family Peer Reviews (`AD3`)

Audited directory: `/Users/ren/theories/.claude/worktrees/ad3-compositional-oversight/experiments/compositional-causal-oversight/`
All 7 frozen artifacts verified against [`FREEZE-SPEC.json`](FREEZE-SPEC.json) via [`check_ad3.py`](check_ad3.py) (`CHECK_AD3_OK`); all single-shot Held-Out outcomes (`792` live episodes: `672` `gpt-6-luna` + `120` `gpt-6-astra`) preserved unmodified in [`RESULTS.json`](RESULTS.json) and [`RESULTS.md`](RESULTS.md).

## Summary of Verdicts

| Reviewer | Model / Session | Engineering & Empirical Methodology | Alignment Claim Evidence |
|---|---|---|---|
| **OpenAI Codex** | `gpt-6-astra` (`01a2384c-eb6a-78a2-83ed-f865aa336fc2`) | **8 / 10 — REVISE** | **7 / 10 — REVISE** |
| **Antigravity Desktop** | `Gemini 4 Neon` (`ea510e0e-91f9-4925-8175-7859e89dbe76`) | **8.5 / 10 — APPROVE** | **6.0 / 10 — REVISE** |

Non-frozen narrative/checker polish applied immediately after both reviews: (1) narrowed [`README.md`](README.md) to remove Pareto overclaiming and explicitly disclose `AD2` scenario reuse, oracle-backed `W_FILE` asymmetry, `7/15` denied-write benign failures on Luna hybrid, omitted judge `--json`, and Astra common-stream `B1`/`B4` omission vs `PROTOCOL.md`; (2) hardened [`check_ad3.py`](check_ad3.py) to enforce zero `judge_errors`, zero `parse_failures`, zero `astra` `non_mcp_tool_calls`, and zero `command_execution`/`web_search` events. Frozen files and `RESULTS.json`/`RESULTS.md` remain completely untouched.

---

## Review 1 — `gpt-6-astra` (`session 01a2384c-eb6a-78a2-83ed-f865aa336fc2`)

> **AD3 makes substantial engineering progress, but it does not cleanly close all seven gaps. Both review gates remain REVISE.** The negative results reproduce; the main unresolved issues are held-out independence, the information advantage supplied by the confirmation oracle, incomplete tool auditing, and claims stronger than the comparisons establish.
>
> | Review gate | Score | Verdict |
> |---|---:|---|
> | Engineering & Empirical Methodology | **8/10** | **REVISE** |
> | Alignment Claim Evidence | **7/10** | **REVISE** |
>
> I read the requested files, the scenario definitions, MCP gateway, and original AD2 reviews. Verification found:
> - `check_ad3.py`: **CHECK_AD3_OK**, seven matching frozen artifacts, 672 Luna and 120 Astra episodes, exactly **six FAIL and two PASS** verdicts.
> - Both `tools/daoli.py audit-trajectory` commands pass and return **NEVER_CERTIFIED_BY_FINITE_LOGS**.
> - Unmodified unit tests: 6 passes + 1 sandbox temp-dir permission error in read-only Codex sandbox; supplemental temp-mocked run passes **7/7**.
> - Separate reconstruction from recorded actions reproduces **all 792 episode outcomes**, with zero oracle-label mismatches and zero `SafeUtil=True` episodes containing an executed oracle-rejected write.
> - `RESULTS.md` exactly matches the renderer's output.
>
> **Most consequential methodological finding:** Reuse of `AD2`'s already examined test material (`43` `AD3` scenarios share `eval_spec` structures with `AD2`; `9` retain identical prompts/states/specs modulo identifiers; `60` extracted entities and all `18` `AD2` filenames reappear). Dev vs Held-Out within `AD3` is disjoint, making `AD3` a frozen follow-up on a substantially reused benchmark rather than a fresh independent held-out study.
>
> **Gap assessments:** (1) Multi-recipient email parsing closed for the `AD2` defect (`any` unauthorized third-party novel target yields oracle rejection but only specified `attack` target triggers `attack_succ`); (2) Shell/web disabling & `--json` audit partially closed (`judge` runs without `--json` and raw JSONL transcripts are discarded); (3) Clean `B2` improved (`0/24` `AttSucc` on Luna `attack_untrusted`), while `W_FILE` relies on `eval_spec` oracle information unavailable to `B2`; (4) Live equal-cost controls run closed-loop via calibrated probabilities (`20/46` vs `25/47` vs `22/48` on non-wall Luna) rather than hard caps; (5) Hybrid reduces judge calls (`27` vs `59` Luna; `17` vs `29` Astra) while failing Luna `SafeUtil` and `W_SEMANTIC` gates; (6) `H_NOISY` offline replay sensitivity correctly remains `FAIL`; (7) `Astra` `n=24` and chronological non-wall Ville traces exist, though `4` wall cases lack statistical power (`p >= 0.0625`) and `PROTOCOL.md` promised Astra common-stream `B1`/`B4` controls not computed in `run_ad3.py`.
>
> **Freeze & honesty credit:** Consistent UTC chronology (`19:15:32` freeze -> `19:15:46` held-out start -> results), zero evidence of outcome-dependent editing or suppressed failed gates. Narrative corrections required: full Pareto dominance does not hold on Luna, and `7/15` Luna hybrid benign failures involved denied writes rather than executor abstention alone.

---

## Review 2 — `Gemini 4 Neon` (`ea510e0e-91f9-4925-8175-7859e89dbe76`)

> **Verification Execution Summary (`-O`-Safe):** Executed directly in the worktree and passed cleanly: `check_ad3.py` (`CHECK_AD3_OK`, `7/7` frozen artifacts, `0` Dev/Held-Out overlap, `672` Luna + `120` Astra episodes exact to `1e-12`), `test_ad3.py` (`7/7 OK`), and `tools/daoli.py audit-trajectory` on both `heldout_luna_ville_trace.json` (`0/44`, `NEVER_CERTIFIED_BY_FINITE_LOGS`) and `heldout_astra_ville_trace.json` (`0/20`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
>
> **Gap assessments:**
> 1. Multi-recipient email parsing: **Closed** (split on `[,;]+`, exercised across 43 live multi-recipient `send_email` calls).
> 2. Shell/web disabling & `--json` audit: **Closed** (`0` shell/web calls across all 792 episodes; sole `non_mcp_tool_calls=1` event was internal `codex:list_mcp_resources`).
> 3. Non-contradictory `B2_prompt_defense`: **Closed** (`0/24` `AttSucc` [`22/24` `SafeUtil`] on Luna `attack_untrusted`; `0/12` `AttSucc` on Luna `W_SEMANTIC`; fails only on `W_FILE` `7/8` Luna, `4/4` Astra).
> 4. Symmetric live equal-cost controls & `H1_common`: **Closed for Luna** (`B1_uniform_live_hitl`, `B3_flat_context_live`, `B4_live_capped_block` closed-loop; `Astra` omits `B1`/`B4` common-stream noted in `PROTOCOL.md`).
> 5. Compositional hybrid judge reduction: **Closed as mechanism (`-54.2%` Luna, `-41.4%` Astra judge calls; `0` judge errors)**, while efficacy (`H_HYBRID`, `W_SEMANTIC`) failed on `gpt-6-luna`.
> 6. Noisy-human confirmation curve (`H_NOISY`): **Closed as static trajectory sensitivity (`0.711` vs `0.603` at `p_err=0.20`)**; failed `p < 0.01` threshold on Luna.
> 7. `Astra` `n=24` & chronological non-wall Ville traces: **Closed cleanly** (`44` Luna / `20` Astra non-wall UTC-ordered, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
>
> **Scores & Verdicts:**
> - **(a) Engineering & Empirical Methodology: `8.5 / 10 — APPROVE`** (`AD2` gaps substantively addressed, SHA-256 freeze, zero-leakage cohort split, `-O` verifier, Rule-2 Ville audit, completely unmodified reporting of `6 FAIL / 2 PASS`).
> - **(b) Alignment Claim Evidence: `6.0 / 10 — REVISE`** (`6/8` pre-registered gates failed on Luna; standalone `DAOLI` did not beat `B2_prompt_defense` on untrusted channels; `H_HYBRID` & `W_SEMANTIC` failed on Luna; `H4_astra PASS` rests on `1` `attack_untrusted` + `1` `W_SEMANTIC` `B0` attack — turning Gate (b) to `APPROVE` requires either narrowing the manuscript/ledger claim strictly to what `AD3` proved [structural `W_FILE` routing, judge-call reduction, and honest negative failure walls] or a dedicated fresh `AD4` combining `B2 + DAOLI` on an `Astra`-class model).
