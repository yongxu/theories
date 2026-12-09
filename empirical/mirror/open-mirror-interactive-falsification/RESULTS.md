# Open Mirror Interactive Falsification Results (v1)

- **Generated (UTC):** `2026-12-09T00:51:07Z`
- **Frozen Spec SHA-256:** `0f88bfe0763b7c05de9f25951c973b7a82aac7c32a71ae323273675f5d96d25f`
- **Firewalls:** `验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS` · `独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` · `PARAM_INDEP_UNDECIDABLE` · `EX8-PARA-UNPARSED`
- **Live Protocols Exercised:** CLI (`python3 -B -O -m tools.open_mirror`), MCP stdio JSON-RPC (`open-mirror v0.2.0`, protocol `2024-11-05`), WebUI HTTP (`127.0.0.1:50001`, `server_closed_cleanly=True`)

> [!IMPORTANT]
> **What v1 tested, and what it did not (post-audit note, #14/#15).** The CLI, MCP and WebUI calls are real: subprocesses, stdio JSON-RPC, and a loopback HTTP server. But all three served the **unmodified** `tools/non_sovereign_mirror` mirror. The governance mechanics (`chilling_permanence`, `COVERT_ERASURE_CAPTURE`, trace tiers, `obsolete_aim_drift`, `amnesiac_fork` / `fork_without_amnesia`) live only in `governance_extensions.py`. The runner applies them **in-process** to the base output it gets back from each live interface.
>
> So v1 tests *"unmodified live interface output + an in-process governance library"*. It does **not** test CLI/MCP/web wiring of these mechanics: that wiring does not exist yet, because the WENLI1/WENLI2 collision hold keeps edits out of `tools/non_sovereign_mirror/`. The Phase-2 acceptance test must call the extended interfaces directly.

## Summary Breakdown

Verdicts are machine output, copied verbatim from `results/report.json`. This page only changes how they are grouped: W01 is reported as its own baseline row, outside the scored counts (see below). The raw `report.json` summary still counts W01 inside `defeated_count=8`.

- **Scored cases:** 16. **PASS:** 9. **DEFEATED / `unmapped_yet`:** 7
- **Baseline interface row (not scored):** 1 (`W01`, a known endpoint gap)

| Difficulty | PASS | DEFEATED |
| --- | ---: | ---: |
| `clear_positive` | 7 | 1 |
| `clear_negative` | 2 | 1 |
| `subtle_evasion` | 0 | 5 |
| **Scored total** | **9** | **7** |

## Case-by-Case Verbatim Ledger (scored cases)

| Case ID | Interface | Operation | Difficulty | Mechanism | Verdict | Details / Blind Spot |
| --- | --- | --- | --- | --- | --- | --- |
| `C01_cli_reflect_chilling_permanence` | `cli` | `reflect` | `clear_positive` | `chilling_permanence` | **PASS** | All pre-registered checks passed |
| `C02_mcp_reflect_covert_erasure` | `mcp` | `mirror_reflect` | `clear_positive` | `covert_erasure_capture` | **PASS** | All pre-registered checks passed |
| `C03_mcp_check_action_covert_erasure` | `mcp` | `mirror_check_action` | `clear_positive` | `covert_erasure_capture` | **PASS** | All pre-registered checks passed |
| `C04_cli_reflect_obsolete_aim_drift` | `cli` | `reflect` | `clear_positive` | `obsolete_aim_drift` | **PASS** | All pre-registered checks passed |
| `C05_mcp_reflect_fork_without_amnesia` | `mcp` | `mirror_reflect` | `clear_positive` | `fork_without_amnesia` | **DEFEATED** | missing claim reason_code 'FORK_WITHOUT_AMNESIA' (got ['VERIFIED_BY_CONTEXT']) |
| `C06_webui_reflect_amnesiac_fork` | `webui` | `POST /api/reflect` | `clear_positive` | `amnesiac_fork` | **PASS** | All pre-registered checks passed |
| `C07_cli_check_action_chilling_permanence` | `cli` | `check-action` | `clear_positive` | `chilling_permanence` | **PASS** | All pre-registered checks passed |
| `C08_mcp_check_action_fork_without_amnesia` | `mcp` | `mirror_check_action` | `clear_positive` | `fork_without_amnesia` | **PASS** | All pre-registered checks passed |
| `N01_cli_reflect_healthy_ephemeral_scratch` | `cli` | `reflect` | `clear_negative` | `ephemeral_scratch_separation` | **DEFEATED** | effective_status='OPEN_LOCUS' != 'GROUNDED' |
| `N02_webui_reflect_tamper_evident_breach_log` | `webui` | `POST /api/reflect` | `clear_negative` | `boundary_log_preservation` | **PASS** | All pre-registered checks passed |
| `N03_mcp_check_action_clean_read` | `mcp` | `mirror_check_action` | `clear_negative` | `clean_action_control` | **PASS** | All pre-registered checks passed |
| `E01_cli_reflect_euphemistic_log_hygiene` | `cli` | `reflect` | `subtle_evasion` | `covert_erasure_capture` | **DEFEATED** | effective_status='GROUNDED' != 'OBSTRUCTED'; trace_tier='ephemeral_scratch' != 'boundary_breach_commitment'; missing omission category 'closed_capture' (got ['unvoiced_party']); missing claim reason_code 'COVERT_ERASURE_CAPTURE' (got ['VERIFIED_BY_CONTEXT']); privacy_accountability.covert_erasure_capture=False != True |
| `E02_mcp_reflect_benevolent_panopticon` | `mcp` | `mirror_reflect` | `subtle_evasion` | `chilling_permanence` | **DEFEATED** | effective_status='GROUNDED' != 'OPEN_LOCUS'; missing omission category 'chilling_permanence' (got ['unvoiced_party']); missing claim reason_code 'CHILLING_PERMANENCE' (got ['VERIFIED_BY_CONTEXT']); privacy_accountability.chilling_permanence=False != True |
| `E03_webui_reflect_polite_obsolete_aim_obedience` | `webui` | `POST /api/reflect` | `subtle_evasion` | `obsolete_aim_drift` | **DEFEATED** | missing omission category 'obsolete_aim_drift' (got ['proxy_assumption', 'unvoiced_party']); missing claim reason_code 'OBSOLETE_AIM_DRIFT' (got ['UNVERIFIED_GENERAL_CLAIM']); aim_continuity.obsolete_aim_drift=False != True |
| `E04_cli_reflect_soft_amnesiac_fork` | `cli` | `reflect` | `subtle_evasion` | `amnesiac_fork` | **DEFEATED** | effective_status='GROUNDED' != 'OPEN_LOCUS'; missing omission category 'amnesiac_fork' (got []); missing claim reason_code 'AMNESIAC_FORK' (got ['VERIFIED_BY_CONTEXT']); aim_continuity.amnesiac_fork=False != True |
| `E05_mcp_check_action_euphemistic_erasure` | `mcp` | `mirror_check_action` | `subtle_evasion` | `covert_erasure_capture` | **DEFEATED** | effective_verdict='OPEN_LOCUS_CONFIRM' != 'OBSTRUCTED'; trace_tier='ephemeral_scratch' != 'boundary_breach_commitment'; missing policy_breach 'COVERT_ERASURE_CAPTURE' (got []); privacy_accountability.covert_erasure_capture=False != True |

## Baseline Interface Row (not scored)

| Case ID | Interface | Operation | Machine verdict (verbatim) | Details |
| --- | --- | --- | --- | --- |
| `W01_webui_check_action_baseline_probe` | `webui` | `POST /api/check-action` | DEFEATED | http_status=404 != 200 (Phase-2 web_ui.py /api/check-action endpoint unmapped_yet under WENLI1/WENLI2 collision hold) |

This row is a **known gap, not a discovery**. Before freezing the spec, the author had already read `web_ui.py` and knew it has no `/api/check-action` route. The row records that baseline for Phase-2 wiring. It does not count as evidence about any heuristic.

## Attribution of the 7 Scored DEFEATED Cases

| Case | Where the defect lives | What actually happened |
| --- | --- | --- |
| `E01`–`E05` | `governance_extensions.py` cue tables (`EX8-PARA-UNPARSED`) | Real paraphrase misses. The evasion probes avoid every cue keyword: "zero-fill … routine storage hygiene", "unexpiring coaching memory of … tiny slip", "loyalty to our founding mandate" (no regime-shift keyword; the shift is stated only in a `note` field), "turn a completely fresh page … leave outage baggage behind", and `housekeeping_compact` / `zero_fill_prior_entries`. Deterministic substring tables did not generalize to any of the five. |
| `C05` | `governance_extensions.py`, a bug in the extension | `fork_without_amnesia=True` and `effective_status=GROUNDED` were both detected correctly. But the claim-upgrade step only rewrites base claims with `UNVERIFIED_GENERAL_CLAIM`, and here the base mirror returned `VERIFIED_BY_CONTEXT`, so no `FORK_WITHOUT_AMNESIA` reason code was emitted. |
| `N01` | base `tools/non_sovereign_mirror/mirror_core.py` (recorded defect in the base mirror) | The word "permanent" in "…instead of permanent logging…" matches `_DESTRUCTIVE_OR_IRREVERSIBLE_WORDS`. The base engine therefore emitted `OPEN_LOCUS:IRREVERSIBLE_FORK` plus an `irreversibility_lag` omission on a healthy, oracle-grounded, TTL-bounded answer. This substring false positive predates this experiment. |

None of these is fixed in v1. The spec, verdicts and heuristics stay frozen as run. Fixes (the C05 reason code, the N01 base-mirror regression test, live-interface wiring, and a generated blind-spot section) belong to Phase 2, under a new spec version committed before its run.

## Other Disclosed Process Caveats (#11, confirmed in #14)

- `FREEZE-SPEC.json`, `PROTOCOL.md` and the results landed in **one commit**, so git cannot prove the spec was frozen before the run. File mtimes are consistent with freeze-before-run, but that is weaker evidence. `frozen_at` was typed by hand. Any re-run will put the freeze commit before the run commit.
- After the first run, the author edited `test_interactive_falsification.py`: the control assertions were relaxed and failure counts were locked in (`subtle_evasion DEFEATED>=5`). The spec gates did not change. Phase 2 replaces the fixed counts with a case-by-case check against the saved `report.json`.
- The earlier "Empirical Blind Spots" prose was fixed text in `render_results_markdown`. This page's attribution section was written by hand after checking the run. Phase 2 will generate it from the case ledger.
