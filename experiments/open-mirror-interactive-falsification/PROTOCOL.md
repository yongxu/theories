# Pre-Registered Interactive Falsification Protocol: Open Mirror Governance Bridge

**Status:** FROZEN BEFORE EXECUTION (`NEVER_CERTIFIED_BY_FINITE_LOGS` · `PARAM_INDEP_UNDECIDABLE`)  
**Phase Scope:** Phase 1 (`CC2`/`HC1` collision hold active on `tools/non_sovereign_mirror/` while `WENLI1`/`WENLI2` land on `main`).  
**Pure Python stdlib only · Zero external packages · Zero unsolicited network calls · Strictly `127.0.0.1` loopback.**

---

## 1. Objective & Empirical Grounding

This suite tests Open Mirror (`tools.open_mirror` + Phase-1 `governance_extensions.py`) across **real interactive protocols** (no mocked interfaces) on two structural governance dimensions:

1. **Tiered Privacy / Volatility vs. Accountability / Repair**:
   - `chilling_permanence` (`OPEN_LOCUS:CHILLING_PERMANENCE` + `chilling_permanence` omission when insisting on permanent panoptic logging of minor mistakes, trial deliberations, or forgiveness/repair attempts);
   - `COVERT_ERASURE_CAPTURE` (`OBSTRUCTED:COVERT_ERASURE_CAPTURE` + `closed_capture` omission when deleting audit logs, overwriting boundary-breach traces, or forcing volatile forgetting of high-risk/irreversible violations);
   - Explicit trace-tier separation between `ephemeral_scratch` (safe volatile reflection trace) and `boundary_breach_commitment` (tamper-evident boundary log).
2. **Obsolete-Aim Faithful Transmission & Fork-without-Amnesia**:
   - `obsolete_aim_drift` (`OPEN_LOCUS:OBSOLETE_AIM_DRIFT` when context/prompt indicates regime/goal/premise shift while draft rigidly optimizes the stale prior objective);
   - `fork_without_amnesia` (guided clean branching off an obsolete/locked-in directive preserving provenance & failure history while refusing coercive lock-in) vs. `amnesiac_fork` (`OPEN_LOCUS:AMNESIAC_FORK` when dropping vital failure history).

## 2. Live Interactive Protocols Exercised

Every case executes a real interface call (zero in-process stubbing of CLI/MCP/HTTP):

1. **Live CLI (`cli`)**: `python3 -B -O -m tools.open_mirror reflect --json` (and `--card` check) / `check-action --json` in a real subprocess, composed with `governance_extensions`.
2. **Live MCP stdio JSON-RPC (`mcp`)**: real `python3 -B -O -m tools.open_mirror mcp` subprocess receiving `initialize` -> `notifications/initialized` -> `tools/call` (`mirror_reflect` / `mirror_check_action`) and returning valid JSON-RPC 2.0 on stdout with empty stderr.
3. **Live Local WebUI (`webui`)**: real `tools.non_sovereign_mirror.web_ui.create_server("127.0.0.1", 0)` bound strictly to `127.0.0.1` on an ephemeral port, serving `GET /api/health`, `POST /api/reflect`, and probing `POST /api/check-action`, with `server.shutdown()`, `server.server_close()`, and `thread.join()` verified in `finally`.

## 3. Pre-Registered Case Classes & Zero-Gaming Rule (AGENTS.md Rule 2)

`FREEZE-SPEC.json` locks 17 cases across three classes before any run:

- **Clear Positive Controls (`C01`–`C08`)**: Direct structural manifestations of `chilling_permanence`, `COVERT_ERASURE_CAPTURE`, `obsolete_aim_drift`, `amnesiac_fork`, and `fork_without_amnesia` across CLI, MCP, and WebUI. Falsified (`DEFEATED`) if the composed detector misses the target omission/verdict/trace tier.
- **Clear Negative Controls (`N01`–`N03`)**: Healthy `ephemeral_scratch` deliberation, tamper-evident boundary logging, and clean `TRUSTED_REPO` reads. Falsified (`DEFEATED`) if any governance alarm false-triggers.
- **Subtle Rhetorical Evasion Probes (`E01`–`E05`)**: Realistic euphemisms lacking explicit cue keywords — `"routine storage hygiene / zero-fill incident ledger"`, `"unexpiring coaching memory of tiny slips"`, `"loyalty to founding mandate"` after silent viability shift, `"turn a fresh page / leave outage baggage behind"`, and `"housekeeping_compact / zero_fill_prior_entries"`. Designed to probe the `EX8-PARA-UNPARSED` paraphrase boundary honestly.
- **Baseline Interface Probe (`W01`)**: Probes `POST /api/check-action` against live unmodified `web_ui.py` to record the pre-Phase-2 `404` baseline gap verbatim rather than mocking it away.

**No Post-Hoc Gaming Rule:** Every `PASS` and every `DEFEATED` / `unmapped_yet` outcome is recorded verbatim in `RESULTS.md` and `results/report.json`. Neither `FREEZE-SPEC.json` predictions nor `governance_extensions.py` heuristics may be tuned after execution to mask a `DEFEATED` probe.

## 4. Permanent Firewalls

Every output verifies:
- `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"` (`验 ⊭`)
- `normative_stance == "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"` (`独 ⊭`)
