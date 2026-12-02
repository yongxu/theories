# Referee Audit Log (`experiments/symbolic-flow-lab/`)

*Row `SF2` — 3 December 2026. Complete record of all independent read-only adversarial audits, authentication receipts, and exact finding-by-finding dispositions.*

---

## 1. Round 1 — Independent Read-Only Audits at Commit `9b883ca3de`

### 1A. Claude Code / Fable CLI Attempt (Blocked on Local Expired Auth)
- **Commands attempted (both host binary and repo wrapper):**
  - `/Users/ren/.local/bin/claude -p --model opus --effort high --permission-mode plan --no-session-persistence ...`
  - `/Users/ren/theories/.agents/skills/theories-claude/scripts/claude --model claude-fable-5-2 --effort high --permission-mode plan --no-session-persistence -p --output-format text ...`
- **Observed stderr:** `Failed to authenticate: this login reached its time limit and cannot be renewed. Run claude auth login to sign in again, or use claude setup-token and set CLAUDE_CODE_OAUTH_TOKEN for unattended jobs` (exit code `1`).
- **Action per policy:** Did not attempt any auth workaround; reported expired login honestly and ran a fresh read-only `research` Pro referee subagent alongside Codex (`astra`/`high`).

### 1B. Codex (`cx -m astra -e high --fresh`, session `01a23883-5e3c-7e00-b914-a5e0b0d8c3d8`) — **Verdict: `REVISE`**
Audited all 15 files across Lean, lab (`v1`/`v2`), checkers, and EN/ZH maps (`336s`, `41` commands). Identified **4 CRITICAL** (`#1, #2, #9, #10`), **15 MODERATE** (`#3`–`#8`, `#11`–`#19`), and **1 MINOR** (`#20`):
- **#1 [CRITICAL]:** `sim_core.py` / `sim_core_v2.py` `sym_signal` double-negation (`true_ctx if noise + 0.75 * true_ctx >= 0 else -true_ctx`) emitted `+1` in BOTH contexts (`0` bits context mutual information).
- **#2 [CRITICAL]:** `sim_core_v2.py` `SF-R4` incremented `rejected_this_tick` unconditionally before choice (`rejection_rate = 1.0` even if `-1.2` hijack term removed) and crashed low-proxy `Hijacked` in `SF-R1`.
- **#3–#8 [MODERATE]:** `v2` changed `R4` cue branch without single-factor attribution; `v2` reused seeds `7001..7040`; `FullAudit` read `true_ctx` outside `AgentObs` and `corrective_flag` read unlagged reserve delta; paired runs did not share CRNs; `SF-R6` `0.99` aliasing; `amp_state` oscillator docstring vs linear implementation.
- **#9 [CRITICAL]:** `Mechanisms.lean` `active_immune_rejection_blocks_correction_and_drains` did not feed `acceptsSignal` into the reserve orbit; witness used uncoupled `safeProc`.
- **#10 [CRITICAL]:** `Tripartite.lean` `write_access_ceiling_sharp_dichotomy` was disconnected from APS PPE (`SymbolicOrgGame`); EN/ZH overstated PPE under `α ≤ α_max`.
- **#11–#15 [MODERATE]:** (#11) `Core.lean` `SymbolicFlowSystem.toPartition` ignored `route`/`flowDraw`; (#12) `Mechanisms.lean` `plasticStep` is a scheduled switchover rather than closed-loop; (#13) `echo_chamber` lacked `n ≥ 2` disagreement break & witness; (#14) `CrossBoundaryMismatch` & `zhi_guan` were uncoupled conjunctions; (#15) Crosswalk & Firewall-2 crests needed exact model hypotheses and same-`d` `v₀`.
- **#16–#19 [MODERATE]:** (#16) `Core`/`Mechanisms` compiler `.injEq` `[propext]` helpers needed transparent disclosure; (#17) `imports_of_bytes` only parsed column-1 imports; (#18) `test_symbolic_flow_tampers.py` needed typed checks & `Dynamics`/`Tripartite` negative tampers; (#19) freeze verifier checked stored digest string instead of full payload equality.
- **#20 [MINOR]:** `v2` `SF-R5` had `39/40` survivors (`1/40` collapsed at tick `77`), making `"did not fall below 4.0"` inaccurate.

### 1C. Fresh `research` Pro Subagent (`c34f3033-ad4d-4da5-9c43-e1b7121218a5`) — **Verdict: `REVISE`**
Confirmed exact Lean verification receipts (`233/233` `source_sha256`, `67/67` `Core`+`Mechanisms` source declarations `[]`, chronological freeze commits) and identified **2 CRITICAL**, **3 MODERATE**, **3 MINOR** findings (`#1`–`#8`):
- **#1 [CRITICAL]:** `sim_core.py`/`sim_core_v2.py` `sym_signal` constant-bias bug + `SF-R4` pre-decision hardcoded `rejection_rate = 1.0`.
- **#2 [CRITICAL]:** `Tripartite.lean` imported unused `APSSelfGeneration` / `SymbolicOrgGame` concepts while `EN`/`ZH` overclaimed coupled APS PPE.
- **#3 [MODERATE]:** `Mechanisms.lean` decoupled active-rejection, `CrossBoundaryMismatch`, and un-witnessed `echo_chamber` unanimity breaking.
- **#4 [MODERATE]:** `FullAudit` bypassed `AgentObs` by reading `true_ctx` directly + `corrective_flag` unlagged delta.
- **#5 [MODERATE]:** Broken repo link `sources/15-codex-theory-conversations/2026-12-03-complete-symbolic-flow-three-tracks.md` on `SF2` branch.
- **#6 [MINOR]:** Firewall 2 EN/ZH needed explicit same-dynamics `v₀` and `hHolds` qualification; Crosswalk crests needed explicit premise scoping.
- **#7 [MINOR]:** `test_symbolic_flow_tampers.py` lacked per-module targeted semantic tampers (`Mechanisms` / `Dynamics` / `Tripartite`).
- **#8 [MINOR]:** `v2` `SF-R5` `1/40` breach at tick `77` and `SF-R4` v1 `12.0` raw sum vs v2 `1.0` rate needed explicit documentation.

### Round-1 Disposition Summary (Commits `3aff6a8f9f` & `52f9c0d750`)
- Fixed `sym_signal` (`world_state ∈ {+1,-1}`), CRN (`crn_group`), uniform `AgentObsV3` (paid `audit_ground_cue`), post-decision `rejection_rate`, and full-object freeze equality in `v3.0.0` (`seeds 8001..8040`).
- Added coupled `valGatedStep`/`valGatedOrbit`, `echo_chamber_anchored_breaks_unanimity` + witness, `mismatchReactionProcess M`, `symbolicOrgGame_concrete_phase_flip_witness`, and `tripartite_write_access_and_aps_ppe_dichotomy` in Lean. *(Note: Codex #11 on `Core.lean` `toPartition` was scoped/preserved as backward-compatible rather than rewritten, and documented explicitly in EN/ZH.)*
- Hardened `check_symbolic_flow.py` (`^\s*import`, L0/L1 positive allowlist, explicit `10` compiler `.injEq` `propext` disclosure: `67/67` L1 source declarations strictly `[]`, plus `L2` `Dynamics` & `Tripartite` with `3` standard Mathlib axioms) and `test_symbolic_flow_tampers.py` (Tamper 1–2 = `Core`, Tamper 3 = `Mechanisms`, Tamper 4 = `Dynamics`, Tamper 5 = `Tripartite`).
- Synced `sources/15-codex-theory-conversations/2026-12-03-complete-symbolic-flow-three-tracks.md` into branch.

---

## 2. Round 2 — Independent Read-Only Audits at Commit `52f9c0d750`

### 2A. Codex (`cx -m astra -e high --fresh`, session `01a2389b-9d93-78d2-b127-b9d7841a9ad8`) — **Verdict: `REVISE`**
Confirmed exact Lean axiom audit (`18/18` Core + `49/49` Mechanisms `[]`), `valGatedStep`, anchored dissent witness, and `v3` `world_state`/CRN fixes, while identifying **2 CRITICAL**, **7 MODERATE**, **3 MINOR**:
1. **[CRITICAL] `SF3-R4` causal proxy attribution:** Neither `PureFlow` nor un-proxied `Hijacked` read `corr_action_hint`, so setting `proxy_write_weight = 0` in `v3` still left `Hijacked` at `rejection_rate = 1.0` and `40/40` collapses.
2. **[CRITICAL] `Tripartite.lean` `writeWeight` vs APS PPE:** `tripartite_write_access_and_aps_ppe_dichotomy` passed `accountability` into APS independently of `writeWeight`, so `S_bad` (`writeWeight = 1`) and `S_good` (`writeWeight = 1/4`) had identical APS PPE feasibility.
3. **[MODERATE] Uncounted `AgentObsV3` hints & boundary leaks:** `FullAudit` populated `7,429/12,828` uncounted hints; `used_audit` & `recal_triggered` ran outside `AgentObsV3`.
4. **[MODERATE] `check_symbolic_flow.py` import & bare-`Std` gaps:** Bare `Std` skip applied to any non-SF transitive module instead of only `GenerativeCore`, and regex missed Lean modifier prefixes (`public import ...`).
5. **[MODERATE] `test_symbolic_flow_tampers.py` looseness:** Positive checks used untyped `#check @...`; Tamper 2 matched generic `"error:"`; Tamper 4 (`Dynamics`) was mislabeled as `Tripartite` in `REFEREE-AUDIT-LOG.md`.
6. **[MODERATE] `FREEZE-SPEC-PHASE3.json` omitted `run_symbolic_flow_lab.py`:** Imported helper module was not in `source_sha256`.
7. **[MODERATE] `Mechanisms.lean` & `Core.lean` cleanups:** §5 header kept stale `SharedPoolProcess` phrasing; `mismatchReactionProcess` clean-decode `true` branch was unreachable under `CrossBoundaryMismatch.hMisreadB`; `Core.lean` #11 (`toPartition`) needed honest disposition.
8. **[MODERATE] Crosswalk & EN/ZH accuracy:** `名/实` unread-loss vs reserve drain; `信/伪` coupled `writeWeight` + incentive inequality; `止/观` `judgeStationaryOrbit` vs `judgeMovingOrbit`; `止戈` imperatives (`勿`/`毋`); `道可道` finite-prefix soundness/horizon vs Firewall 1; `和实生物` `world 0 ≠ s₀, j ≠ i₀, t + 1`; ZH Firewall 2 missing `hHolds`.
9. **[MODERATE] `v2` cue-branch attribution & `v3` `damping_mu = 0` invariance:** `amp_x = amp_y = 0` kept `DualPath` `280/280` identical regardless of `damping_mu = 0.60` vs `0.0`.
10. **[MINOR] Env-level axioms, unit tests & typo:** `environment_audit` `axioms` omitted `.injEq` `propext` at env level; lab unit tests reimplemented cue/CRN instead of testing `run_episode`; `RESULTS.md` noted v1 R4 as `1.0` instead of `12.0` raw sum; `REFEREE-AUDIT-LOG.md` compressed Pro Round-1 `#1`–`#8` and said `"93 decls zero source axioms"`.

### 2B. Fresh `research` Pro Subagent (`65744dab-f8b6-458c-a73c-671cc59b46a0`) — **Verdict: `REVISE`**
Confirmed `0` Critical findings and independently flagged **0 CRITICAL**, **1 MODERATE**, **3 MINOR**:
1. **[MODERATE] `SF3-R4` & unit-test comment:** Setting `proxy_write_weight = 0.0` in `v3` left `Hijacked` at `rejection_rate = 1.0`, making the `test_symbolic_flow_lab.py` comment `"check specifically that rejection_rate drops"` inaccurate.
2. **[MINOR] `Core.lean` Codex #11 disposition:** Clarify explicitly as scoped/preserved backward-compatible.
3. **[MINOR] `止戈` Classical crest:** Imperatives `勿`/`毋` should avoid prescriptive imperative tone.
4. **[MINOR] ZH Firewall 2:** State `law d v` satisfiability premise `hHolds` explicitly.

### Round-2 Disposition Table (Resolved in Commit `93cc9bf625` & Commit B)

| Finding(s) | Exact Remediation Applied | Verification Receipt |
|---|---|---|
| Codex #2 (Critical) | Added `tripartitePassthrough S := S.accountability * (1 - S.writeWeight)` in [`Tripartite.lean`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/SymbolicFlow/Tripartite.lean), proving single-parameter `writeWeight` flip (`S_bad` vs `S_good` identical except `writeWeight = 1` vs `1/4`) simultaneously switches trust sustainability AND `IsPublicPerfectEq`. | [`symbolic-flow-verification.json`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/symbolic-flow-verification.json) + Tamper 6 (`test_symbolic_flow_tampers.py`). |
| Codex #1, #3, #6, #9, #10 (Critical + Moderate + Minor); Pro #1 | Built & froze [`sim_core_v4.py`](sim_core_v4.py) + [`run_symbolic_flow_lab_v4.py`](run_symbolic_flow_lab_v4.py) at `93cc9bf625` BEFORE executing [`results_phase4.json`](results_phase4.json) (`seeds 9001..9040`): strict `AgentObsV4` boundary; `corr_action_hint = None` on `used_audit` ticks (`min_flow_cue_coverage = 1.0`); `PureFlow` & `DualPath` follow `corr_action_hint` (`rej = 0.0`, `surv = 1.0`) while only `eff_proxy_w > write_cap` `Hijacked` rejects (`rej = 1.0`, `surv = 0.0`); nonzero `(0.45, 0.45)` oscillator separates `damping_mu = 0.60` vs `0.0`; `run_symbolic_flow_lab.py` hashed in `FREEZE-SPEC-PHASE4.json`; unit tests exercise `run_episode_v4` directly (`8/8 OK`). | [`test_symbolic_flow_lab.py`](test_symbolic_flow_lab.py) (`8/8 OK`); [`results_phase4.json`](results_phase4.json) (`7/7` criteria met, `1,240` episodes). |
| Codex #4, #5, #7, #10 | [`Mechanisms.lean`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/SymbolicFlow/Mechanisms.lean): fixed §5 header & added `valenceReactionProcess` + `0`-axiom `valenceReactionProcess_clean_stays_peace`; [`check_symbolic_flow.py`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/check_symbolic_flow.py): modifier-prefixed `import` regex, restricted bare-`Std` exception strictly to `["GenerativeCore"]`, added `environment_all_axioms`; [`test_symbolic_flow_tampers.py`](../integrated-correction/general-framework/generative-basis/lean/symbolic-flow/test_symbolic_flow_tampers.py): typed `example` assertions, `public import` tamper, exact `"Tactic \`rfl\` failed"` check on Firewall 2, Tamper 6 (`Tripartite` PPE). | `57` thms / `97` decls / `407` env constants; `Core` (`18`) + `Mechanisms` (`51`) = `69/69` `[]` source axioms; tamper suite `3/3 OK`. |
| Codex #8, #10; Pro #2–#4 | Fixed all Crosswalk rows, non-imperative `止戈` crest, ZH Firewall 2 `hHolds` + `ParamIndep`, v1 R4 `12.0`, v2 cue-branch note, `Core.lean` #11 note, Pro Round-1 `#1`–`#8`, Tamper labels, and exact `69/69` L1 count across [`SYMBOLIC-FLOW-AND-LIVE-DUALITY.md`](../../theories/becoming/SYMBOLIC-FLOW-AND-LIVE-DUALITY.md), [`SYMBOLIC-FLOW-AND-LIVE-DUALITY.zh.md`](../../theories/becoming/SYMBOLIC-FLOW-AND-LIVE-DUALITY.zh.md), [`_process/DIRECTION.md`](../../_process/DIRECTION.md), [`RESULTS.md`](RESULTS.md), and this log. | Verified on Commit B. |

---

## 3. Round 3 — Final Independent Read-Only Audits

*(Populated in Commit C after Round-3 `cx -m astra -e high --fresh` and fresh `research` Pro audits on Commit B complete.)*
