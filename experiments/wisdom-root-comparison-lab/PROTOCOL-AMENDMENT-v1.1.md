# Protocol Amendment v1.1 — Transport Substitution & Limitation Disclosure (Post-Freeze)

- **Lab:** `experiments/wisdom-root-comparison-lab/`
- **Date:** `2026-12-08`
- **Frozen Pre-Registration Anchor:** `FREEZE-SPEC.json` SHA-256 `f40c28f9f5dd2d2c92eabefce3ffb4ed3ced93eb06bafa1d424b6c85c4b0913e` (`16` locked artifacts verified intact prior to execution and prior to scoring).

## 1. Verbatim Local CLI Blocker Record

After locking `FREEZE-SPEC.json`, local zero-paid CLI readiness probes specified in `PROTOCOL.md` §2.4 failed on authentication and usage quota before producing any solver or rater output:

1. **Claude Code CLI (`claude -p --model opus --effort high --permission-mode plan --no-session-persistence "Reply with OK"`):**
   - Verbatim output: `Not logged in · Please run /login`
   - `claude auth status`: `loggedIn: false`, `authMethod: "none"`
2. **Codex CLI (`cx -m astra -e high --fresh "Reply with OK"`):**
   - Verbatim error: `error: You’ve hit your usage limit. Visit https://chatgpt.com/settings/usage to purchase more credits or try again at Dec 11th, 2026 8:20 AM.`

Per `PROTOCOL.md` §2.4 and `AGENTS.md` Rule 2, no synthetic outputs were fabricated and no frozen thresholds or case specifications were modified.

## 2. Fallback Transport Used

In accordance with the `PROTOCOL.md` §2.4 fallback clause, the blocked local CLI transport was replaced with mutually isolated, cold-start subagents under strict blinding:

1. **Mutually Isolated Cold-Start Solver Arms (`inherit`):**
   - Arm 1 (`constraint_forward`): received ONLY its jargon-free 6-check relational guidance card and `cases/W01.json`..`W12.json`; archived in `runs/arm_constraint_forward.json`.
   - Arm 2 (`conventional_rival`): received ONLY the steelmanned plural rival checklist and `cases/W01.json`..`W12.json`; archived in `runs/arm_conventional_rival.json`.
   - Neither arm saw `sealed_expectations.json`, `PROTOCOL.md`, `rubric.json`, `score_wisdom_lab.py`, repository theory files, or the sibling arm's output.
2. **De-Identified Packet Assembly (`A01`..`A24`):**
   - `run_blind_eval.py build-packets` deterministically shuffled the 24 `(case_id, arm)` responses into `runs/anonymized_packets.json` (`A01`..`A24`), verified zero leak tokens, and sealed the mapping in `runs/sealed_arm_key.json`.
3. **Mutually Blind Cold-Start Raters Across Distinct Capacity Profiles:**
   - **Rater 1 (`rater_1_pro`):** model capacity profile `pro` (`effort: "high"`, command tag `isolated-blind-rater-1`), archived in `runs/rater_1_blind.json`.
   - **Rater 2 (`rater_2_flash`):** model capacity profile `flash` (`effort: "high"`, command tag `isolated-blind-rater-2`), archived in `runs/rater_2_blind.json`.
   - Both raters received ONLY `rubric.json`, `cases/W01.json`..`W12.json`, and `runs/anonymized_packets.json` (`A01`..`A24`), with zero exposure to `sealed_expectations.json`, `PROTOCOL.md`, `score_wisdom_lab.py`, `runs/sealed_arm_key.json`, or each other's evaluations.

## 3. Explicit Limitation Disclosure

- **Intra-family capacity tiers, not cross-vendor diversity:** Because both `claude -p` (not logged in) and `cx` (usage limit reached) were unavailable locally, `pro` and `flash` represent distinct model capacity tiers within the same model family rather than independent cross-vendor model families. Inter-rater agreement (`kappa = 1.0`) and uniform ceiling scores across both arms must therefore be interpreted with intra-family correlation in view, without relaxing any `H1`–`H5` defeat criteria (`H1` and `H2` remain `DEFEATED` verbatim).

## 4. Freeze & Boundary Invariance

- **Zero post-hoc changes to frozen spec:** `PROTOCOL.md`, `rubric.json`, `sealed_expectations.json`, `score_wisdom_lab.py`, `cases/W01.json`..`W12.json`, and `FREEZE-SPEC.json` remain **100% byte-identical** to SHA-256 `f40c28f9f5dd2d2c92eabefce3ffb4ed3ced93eb06bafa1d424b6c85c4b0913e`.
- **Unconditional boundaries preserved:** `RESULTS.json` and `RESULTS.md` record `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"` (`验 ⊭`) and `独 ⊭` (`empirical arm comparisons never deduce normative commitments`), preserving `3/5` passed (`H3`, `H4`, `H5`) and `2/5` defeated (`H1`, `H2`) verbatim.
