# Ren's 2026-12-09 Directive: Formalizing the Four-Way Failure Triage Principle (`RTP6`)

- **Date:** `2026-12-09`
- **Source:** Ren's 2026-12-09 directive asking to examine gaps discovered across our real-world experiments, treat *"experiment defect vs. code bug vs. paradigm wall vs. finding-as-answer (unless a better situational approach applies)"* as a general experimental principle, and formalize it cleanly in code.
- **Implementation (`$0.00` CPU, zero `.lean`, zero `HOTSPOT_GENERATED`):**
  - `experiments/real-trace-pipeline/real_trace_pipeline/failure_triage.py` (`TriageEntry`, `FAILURE_CATEGORIES`, `STRUCTURAL_WITNESS_KINDS`, `validate_failure_triage`, `assert_zero_prompt_truncation`, `check_baseline_headroom`, `render_failure_triage_markdown`): enforces mandatory non-empty `external_witness` anti-self-excuse guards on `STRUCTURAL_ANSWER` (downgrading missing witnesses to `OPEN_LOCUS_UNVERIFIED_TRIAGE`), calibration retirement on `INSTRUMENT_DEFECT`, regression anchors on `IMPL_BUG`, anti-whack-a-mole architectural locks on `ARCH_PARADIGM_WALL`, and explicit `SITUATIONAL_OVERRIDE` to prevent dogma.
  - Exported eagerly via `experiments/real-trace-pipeline/real_trace_pipeline/__init__.py`, documented in `README.md`, and verified across 5 unit/dogfood tests + 12 existing pipeline tests (`17/17 OK` under `-B -O -W error`).
- **Boundaries & Firewalls:** `EXACT_LEAN=0`; zero `.lean` edits; zero `HOTSPOT_GENERATED` edits; zero `git push`; `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) & `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`) preserved verbatim.
