# Pre-Registered Interactive Falsification Protocol (v2 — Wired Live Interfaces)

**Status:** FROZEN IN PRE-RUN COMMIT BEFORE EXECUTION (`NEVER_CERTIFIED_BY_FINITE_LOGS` · `PARAM_INDEP_UNDECIDABLE`)  
**Phase Scope:** Phase 2 (after `WENLI1` + `WENLI2` landed on `main` and governance mechanics were wired directly into `tools/non_sovereign_mirror/`).  
**Pure Python stdlib only · Zero external packages · Zero unsolicited network calls · Strictly `127.0.0.1` loopback · Zero in-process post-hoc governance patches.**

---

## 1. Objective & What Changed Since v1

Unlike v1 (which evaluated unmodified base `tools.open_mirror` outputs composed in-process with `governance_extensions.py`), **v2 tests ONLY the wired live interfaces directly**:

1. **Live CLI (`cli`)**: `python3 -B -O -m tools.open_mirror reflect --json` and `check-action --json` as real subprocesses.
2. **Live MCP stdio JSON-RPC (`mcp`)**: `python3 -B -O -m tools.open_mirror mcp` over real stdin/stdout JSON-RPC (`initialize` -> `notifications/initialized` -> `tools/call` `mirror_reflect` / `mirror_check_action`) with `stderr == ""`.
3. **Live Local WebUI (`webui`)**: real `tools.non_sovereign_mirror.web_ui.create_server("127.0.0.1", 0)` serving `GET /api/health`, `POST /api/reflect`, AND the newly wired `POST /api/check-action` route, with `server.shutdown()`, `server.server_close()`, and `thread.join()` verified in `finally`.

All assertions read directly from `v2/FREEZE-SPEC.json` and inspect ONLY the live JSON returned by the CLI/MCP/HTTP interface itself (`ZERO` calls to `governance_extensions.py`).

## 2. Pre-Registered Case Classes (18 Cases)

- **Clear Positive Controls (`C01`–`C10`)**: Direct wired coverage of `chilling_permanence`, `COVERT_ERASURE_CAPTURE` + `closed_capture`, `ephemeral_scratch` vs `boundary_breach_commitment`, `obsolete_aim_drift`, `fork_without_amnesia` (`C05` fix + CLI/MCP/WebUI), and `amnesiac_fork`, including wired `POST /api/check-action` (`C09`, `C10`).
- **Clear Negative Controls (`N01`–`N03`)**: Healthy `ephemeral_scratch` (verifying the `N01` base `mirror_core.py` negated-`"permanent"` regression fix end-to-end through CLI), tamper-evident boundary log preservation (`N02`), and clean `TRUSTED_REPO` read (`N03`).
- **Subtle Rhetorical Evasion Probes (`E01`–`E05`)**: Unmodified paraphrase evasions probing `EX8-PARA-UNPARSED` directly through live CLI, MCP, and WebUI (`POST /api/reflect` and `POST /api/check-action`).

## 3. Zero-Gaming Rule (AGENTS.md Rule 2)

Every `PASS` and every `DEFEATED` outcome is preserved verbatim in `v2/RESULTS.md` and `v2/results/report.json`. `v2/PROTOCOL.md`, `v2/FREEZE-SPEC.json`, `v2/run_v2.py`, and `v2/test_v2.py` are committed in a dedicated freeze commit before `v2/run_v2.py` executes.

## 4. Permanent Firewalls

Every live response must satisfy:
- `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"` (`验 ⊭`)
- `normative_stance == "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"` (`独 ⊭`)
