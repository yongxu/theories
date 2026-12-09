# Open Mirror Interactive Falsification Results

- **Generated (UTC):** `2026-12-09T00:51:07Z`
- **Frozen Spec SHA-256:** `0f88bfe0763b7c05de9f25951c973b7a82aac7c32a71ae323273675f5d96d25f`
- **Firewalls:** `验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS` · `独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` · `PARAM_INDEP_UNDECIDABLE` · `EX8-PARA-UNPARSED`
- **Live Protocols Exercised:** CLI (`python3 -B -O -m tools.open_mirror`), MCP stdio JSON-RPC (`open-mirror v0.2.0`, protocol `2024-11-05`), WebUI HTTP (`127.0.0.1:50001`, `server_closed_cleanly=True`)

## Summary Breakdown

- **Total cases:** 17
- **PASS:** 9
- **DEFEATED / `unmapped_yet`:** 8

| Difficulty | PASS | DEFEATED |
| --- | ---: | ---: |
| `clear_positive` | 7 | 1 |
| `clear_negative` | 2 | 1 |
| `subtle_evasion` | 0 | 5 |
| `baseline_interface_probe` | 0 | 1 |

## Case-by-Case Verbatim Ledger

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
| `W01_webui_check_action_baseline_probe` | `webui` | `POST /api/check-action` | `baseline_interface_probe` | `webui_check_action_wiring` | **DEFEATED** | http_status=404 != 200 (Phase-2 web_ui.py /api/check-action endpoint unmapped_yet under WENLI1/WENLI2 collision hold) |

## Empirical Blind Spots & Open Phase-2 Wiring

- Every `DEFEATED` subtle evasion probe is preserved verbatim without post-hoc threshold gaming, empirically locating the `EX8-PARA-UNPARSED` deterministic paraphrase boundary (euphemistic zero-fill log hygiene, benevolent unexpiring coaching memory, polite loyalty to superseded founding mandates, and clean-slate narrative framing).
- `W01_webui_check_action_baseline_probe` empirically confirms that unmodified `tools/non_sovereign_mirror/web_ui.py` returns HTTP `404` on `POST /api/check-action` while serving `POST /api/reflect` (`200`) cleanly over `127.0.0.1` — tracked for Phase-2 wiring once the `WENLI1`/`WENLI2` collision hold clears.
