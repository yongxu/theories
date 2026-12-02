# Referee Audit Log (`experiments/symbolic-flow-lab/`)

*Row `SF2` — 3 December 2026. Records independent read-only adversarial audits, authentication receipts, and full finding-by-finding dispositions.*

---

## 1. Round 1 — Independent Read-Only Audits at Commit `9b883ca3de`

### 1A. Claude Code / Fable CLI Attempt (Blocked on Local Expired Auth)
- **Commands attempted (both host binary and repo wrapper):**
  - `/Users/ren/.local/bin/claude -p --model opus --effort high --permission-mode plan --no-session-persistence ...`
  - `/Users/ren/theories/.agents/skills/theories-claude/scripts/claude --model claude-fable-5-2 --effort high --permission-mode plan --no-session-persistence -p --output-format text ...`
- **Observed stderr:** `Failed to authenticate: this login reached its time limit and cannot be renewed. Run claude auth login to sign in again, or use claude setup-token and set CLAUDE_CODE_OAUTH_TOKEN for unattended jobs` (exit code `1`).
- **Action per policy:** Did not attempt any auth workaround; reported expired login honestly and ran a second independent fresh read-only `research` Pro referee subagent alongside Codex (`gpt-6.2-astra/high`).

### 1B. Codex (`cx -m astra -e high --fresh`, session `01a23883-5e3c-7e00-b914-a5e0b0d8c3d8`) — **Verdict: `REVISE`**
Audited all 15 files across Lean, lab (`v1`/`v2`), checkers, and EN/ZH maps (`336s`, `41` commands). Identified **4 CRITICAL**, **15 MODERATE**, **1 MINOR** findings:
- **#1 [CRITICAL]:** `sim_core.py:180` / `sim_core_v2.py:108` `sym_signal` double-negation (`true_ctx if noise + 0.75 * true_ctx >= 0 else -true_ctx`) emitted `+1` in BOTH contexts (`0` bits context mutual information).
- **#2 [CRITICAL]:** `sim_core_v2.py:121-125` `SF-R4` incremented `rejected_this_tick` unconditionally before choice, making `rejection_rate = 1.0` pass by construction (`-1.2` removal left all 40 episodes identical).
- **#3–#8 [MODERATE]:** Phase 2 changed cue branch without single-factor attribution; Phase 2 reused seeds `7001..7040`; `FullAudit` bypassed `AgentObs` by reading `true_ctx` and `corrective_flag` used unlagged delta; policy comparisons lacked shared CRN; `SF-R6` `0.99` aliasing showed correlated capture wasn't strictly required; `amp_state` comment vs linear implementation.
- **#9 [CRITICAL]:** `Mechanisms.lean` `active_immune_rejection_blocks_correction_and_drains` did not feed `acceptsSignal` into the reserve orbit; witness used uncoupled `safeProc`.
- **#10 [CRITICAL]:** `Tripartite.lean` `write_access_ceiling_sharp_dichotomy` did not connect `writeWeight` cap to APS PPE (`SymbolicOrgGame`), and `EN`/`ZH` overstated `α ≤ α_max` PPE preservation.
- **#11–#15 [MODERATE]:** `Core.lean` `toPartition` ignored `route`/`flowDraw`; `Mechanisms.lean` `plasticStep` was scheduled (not closed-loop); `echo_chamber` lacked `n ≥ 2` disagreement break & witness; `CrossBoundaryMismatch` and `zhi_guan` were uncoupled conjunctions; Firewall 2 & Crosswalk crests needed explicit model hypotheses and same-dynamics `v₀` qualification.
- **#16–#19 [MODERATE]:** `Core` (`4`) and `Mechanisms` (`6`) had compiler `.injEq` `[propext]` helpers omitted from `axioms` union; `imports_of_bytes` only parsed column-1 `import`; `test_symbolic_flow_tampers.py` lacked theorem type-pinning & `Dynamics` negative tamper; freeze verifiers trusted `freeze_payload_sha256` string without full-object equality.
- **#20 [MINOR]:** `v2.0.0` `SF-R5` had `39/40` survivors (`1/40` collapsed at tick `77`), making unconditional `"did not fall below 4.0"` inaccurate.

### 1C. Fresh `research` Pro Subagent (`c34f3033-ad4d-4da5-9c43-e1b7121218a5`) — **Verdict: `REVISE`**
Confirmed exact Lean verification receipts (`233/233` `source_sha256`, `67/67`-style source-decl isolation, chronological freeze commits `483a4def05` -> `f3c4b1d278` -> `9b883ca3de`) and independently identified **2 CRITICAL**, **3 MODERATE**, **3 MINOR** findings overlapping Codex (`sym_signal` bug + hardcoded `rejection_rate = 1.0`, `Tripartite.lean` unused `APSSelfGeneration` import & overclaimed PPE, uncoupled `Mechanisms` theorems, `FullAudit` `true_ctx` oracle read, plus **broken source link** `sources/15-codex-theory-conversations/2026-12-03-complete-symbolic-flow-three-tracks.md` on the SF2 branch).

---

## 2. Disposition Table (All Round-1 Findings Resolved in Commits `3aff6a8f9f` & Head)

| Finding(s) | Exact Remediation Applied | Verification Receipt |
|---|---|---|
| Codex #1–#8, #19; Pro #1, #4, #8 | Built & froze [`sim_core_v3.py`](sim_core_v3.py) + [`run_symbolic_flow_lab_v3.py`](run_symbolic_flow_lab_v3.py) (`FREEZE-SPEC-PHASE3.json` `3aff6a8f9f` BEFORE running `seeds 8001..8040`): balanced `world_state ∈ {+1,-1}` with `99.998%` accurate `sym_signal`; uniform `AgentObsV3` (paid `audit_ground_cue`); post-decision behavioral `rejection_rate`; lagged `corrective_flag`; shared CRN (`crn_group`); 2-state oscillator; full `frozen == current` check; immutable `v1`/`v2` preserved. | [`test_symbolic_flow_lab.py`](test_symbolic_flow_lab.py) `6/6 OK`; [`results_phase3.json`](results_phase3.json) `7/7` pre-registered criteria on fresh seeds `8001..8040`. |
| Codex #9; Pro #3 | Added coupled `valGatedStep` & `valGatedOrbit` in `Mechanisms.lean`, driving both hijacked drain and `groundVal` `Viability.Kernel` over the **exact same** transition. | `SymbolicFlow.Mechanisms`: `28` thms / `49` decls (`[]` source axioms), Tamper 3 checks `decide` failure on `valGatedOrbit`. |
| Codex #10; Pro #2 | Kept `write_access_ceiling_sharp_dichotomy` scoped to linear trust cap, used `APSSelfGeneration` + `SymbolicOrgGame` in `tripartite_write_access_and_aps_ppe_dichotomy` + concrete witness `tripartite_aps_concrete_witness` (+ `symbolicOrgGame_concrete_phase_flip_witness` in `Dynamics.lean`). | `SymbolicFlow.Tripartite`: `6` thms / `13` decls (`[]` + std `3`), checked in Tamper 4 & positive check suite. |
| Codex #11–#15, #20; Pro #3, #6, #8 | Scoped `plasticStep` honestly as scheduled switchover margin; added `echo_chamber_anchored_breaks_unanimity` + inhabited `echo_chamber_concrete_witness`; coupled `mismatchReactionProcess M` to `M.valB M.benignSym` (removed 4 unused args + added `cross_boundary_mismatch_concrete_witness`); scoped `zhi_guan` as joint two-system theorem; qualified EN/ZH prose, Crosswalk crests, Firewall 2 (`v₀` at same `d`), and `v2` `SF-R5` (`39/40`). | EN/ZH docs, [`RESULTS.md`](RESULTS.md), and `SymbolicFlow` source headers aligned. |
| Codex #16–#18; Pro #7 | Caught `^\s*import` (including indented imports) & added explicit L0/L1 allowlist + `"Std"` non-skip for SF modules in [`check_symbolic_flow.py`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/check_symbolic_flow.py); disclosed `10` compiler `.injEq` (`propext`) counts; strengthened [`test_symbolic_flow_tampers.py`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/test_symbolic_flow_tampers.py) with exact theorem type checks, indented-import tamper, and targeted failure assertions across all 4 modules. | [`symbolic-flow-verification.json`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/symbolic-flow-verification.json) (`55` thms / `93` decls / `0` source axioms); tamper suite `3/3 OK`. |
| Pro #5 | Synced exact [`2026-12-03-complete-symbolic-flow-three-tracks.md`](../../sources/15-codex-theory-conversations/2026-12-03-complete-symbolic-flow-three-tracks.md) into `SF2` worktree (`3aff6a8f9f`). | Link resolves directly inside branch. |

---

## 3. Round 2 — Independent Read-Only Re-Audit Verdicts

*(Populated in the next commit after Round-2 `cx -m astra -e high --fresh` and fresh `research` Pro re-audits complete.)*
