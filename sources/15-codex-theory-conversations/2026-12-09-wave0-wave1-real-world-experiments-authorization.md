# 2026-12-09 · Wave 0 & Wave 1 Real-World Experiments Authorization (`EWV1`)

## Verbatim User Prompt

> 好的，请先把第0波和第1波跑完吧。

## Scope & Guardrails (Rule 7)

Explicit user authorization for executing **Wave 0** (public real-world scientific datasets on local CPU, `$0` GPU) and **Wave 1** (Modal cloud GPU real-LLM and real-gradient experiments) with strict local repository discipline (no `git push`, no external publication) and hard spend guards:

- **Modal Cloud GPU Spend Cap:** `<= $35.00 USD` cumulative across all Wave 1 tracks (`TR2 Stage B`, `EMP1-E2`, `EMP1-E1`, `D1/D2/D3` real-LLM probes).
- **OpenRouter API Spend Cap:** `<= $10.00 USD` (only for `CMT` non-theory-family design-only coding where public design documents exist).
- **Zero Lean (`EXACT_LEAN=0`):** Host swap exceeds 24 GiB (`lean_slots_recommended = 0`); zero edits to `.lean` files and zero Lean builds.
- **Epistemic Firewalls:** Preserve `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`), pre-registered SHA-256 locks (`no-peeking` before held-out execution), and verbatim reporting of every `DEFEATED` / `VOID` / `REFUSED` outcome.
