# Notes to the alignment ledger

[Ledger](LOOP.md) · [Map](README.md) · [Register of runs](../empirical/TESTS.md)

This page holds the evidence, caveats and defeats behind each row of [`LOOP.md`](LOOP.md). The text of every row was moved here from the ledger on 24 December 2026 with its wording unchanged; only the line breaks and the plain numbers in place of generated counters are new. Counts are therefore those of that day. Where a figure here differs from the owner page it links to, the owner page is right.

Correct a row here when its evidence changes, and change the short row in the ledger in the same commit.

<a id="l1"></a>
## L1

**Claim.** Emergency brake in `CoAlignment`: sunset-bounded vs. positive-quorum revocable (`BrakeReview` closure)

**Status on 24 December 2026.** `evidential`. Formal: `pass`. Empirical: `n/a`. Runnable: `n/a`. Fidelity: `pass`. Overall: **`closed` (`formal-only; R1 verified`)**.

[`CoAlignment.lean`](../formal/Dao/Alignment/Theory/CoAlignment.lean), [`BrakeReview.lean`](../formal/Dao/Alignment/Theory/BrakeReview.lean), [`CoGovernance.lean`](../formal/Dao/Alignment/Quantitative/CoGovernance.lean), [`Axioms.lean`](../formal/Dao/Test/Axioms.lean), [`alignment-limits/paper-en.md`](papers/alignment-limits-and-co-alignment/paper-en.md). **Receipt**: `constitutionalBrakeProcess` narrowed to sunset-bounded; `BrakeReview` 0-ax `Init`-only; paper §5.5 distinguishes archived vs. live brake processes.

<a id="l2"></a>
## L2

**Claim.** Cross-family real-LLM scaling (`EX9` 36/36 raw GPU measurements & Ville sequential audit without `* 2` duplication)

**Status on 24 December 2026.** `evidential`. Formal: `n/a`. Empirical: `pass`. Runnable: `pass`. Fidelity: `pass`. Overall: **`closed` (`offline replay; R2 verified; EX9 erratum fixed`)**.

[`replay_ex9.py`](../empirical/llm/real-llm-gpu-followup/replay_ex9.py), [`ERRATUM.md`](../empirical/llm/real-llm-gpu-followup/ERRATUM.md), [`test_replay_ex9.py`](../empirical/llm/real-llm-gpu-followup/test_replay_ex9.py), [`gpu_daoli_ledger.recomputed.json`](../empirical/llm/real-llm-gpu-followup/results/ex9_cross_family_scaling/gpu_daoli_ledger.recomputed.json), [`real-llm-alignment-walls/paper-en.md`](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md). **Receipt**: frozen SHA-256 scripts preserved verbatim; offline JSON agreement replay (not GPU rerun) verified 36/36 raw checkpoints, repaired `* 2` dup (`EX9_S1` `12 → 6`, exact `e = 75/128`), 11/11 tests pass.

<a id="l3"></a>
## L3

**Claim.** `wen4-kernel` / `wen4-compiler` statement fidelity & live WASM behavioral trace of dropped clauses

**Status on 24 December 2026.** `evidential`. Formal: `n/a`. Empirical: `n/a`. Runnable: `pass`. Fidelity: `pass` *(C-2/C-3/C-4 archived)*. Overall: **`closed` (`archived w/ gaps; R3 verified; Phase C-2/C-3/C-4 archived`)**.

[`statement_fidelity_ledger.json`](../wen/spec/statement_fidelity_ledger.json), [`exec_noop_ledger.json`](../wen/spec/exec_noop_ledger.json), [`30-wen4-vs-v5-disposition.zh.md`](design/nature-of-wen/30-wen4-vs-v5-disposition.zh.md), [`wen/bridges/README.md`](../wen/bridges/README.md), [`general_bridges_ledger.json`](../wen/bridges/general/general_bridges_ledger.json), [`wen/history/wen4-archive/`](../wen/history/wen4-archive/README.md). **Receipt**: archived `wen4` fidelity retains `172/256` unformalized skeletons (`84/256` typed), `0/6` parse failures, and `368/4,038` dropped clauses (down from `458`) prior to Phase C-2/C-3/C-4 archival (`refs/salvage/wen4-c2-pre-retirement-20261218`, `refs/salvage/wen4-c3-pre-archive-20261222`, `refs/salvage/wen4-c4-m3-archive-20261222`); verified zero-axiom bridges live in [`bridges_ledger.json`](../wen/spec/bridges_ledger.json) (30 classical `#[]` bridges; 23 `stable_list`) and [`general_bridges_ledger.json`](../wen/bridges/general/general_bridges_ledger.json) (`63` general `#[]` bridges, `471` cones).

<a id="l4"></a>
## L4

**Claim.** `Mirror → Wen → Dao` independent verdict derivation (kill verdict echo & silent green fallback via wrong-verdict injection)

**Status on 24 December 2026.** `evidential`. Formal: `pass` *(spec + Lean WASM32 emitters + conservative extractor)*. Empirical: `n/a`. Runnable: `pass`. Fidelity: `pass`. Overall: **`closed` (`R4` verified; Lock A-Verified & GovExec WASM `#[]` proved; host/V8, Rust binary & free-NL blindspots open)**.

[`wen4_bridge.py`](../mirror/wen4_bridge.py), [`daoli-verdict-wasm`](../wen/crates/daoli-verdict-wasm/src/lib.rs), [`l4-lock-a-decoupling.zh.md`](design/l4-lock-a-decoupling.zh.md), [`l4-verified-wasm-refinement.zh.md`](design/l4-verified-wasm-refinement.zh.md), [`AuditGuard.lean`](../formal/Dao/Alignment/Runtime/AuditGuard.lean), [`VerdictKernel.lean`](../formal/Dao/Alignment/Runtime/VerdictKernel.lean), [`WasmCodec.lean`](../formal/Dao/Alignment/Runtime/WasmCodec.lean), [`VerdictWasmModule.lean`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean), [`GovExecWasmModule.lean`](../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean), [`ExtractorRefinement.lean`](../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean), [`verified_verdict_wasm_manifest.json`](../wen/spec/verified_verdict_wasm_manifest.json), [`verified_gov_exec_wasm_manifest.json`](../wen/spec/verified_gov_exec_wasm_manifest.json). **Receipt**: verdict-echo & pre-decided abstention removed; `#[]` Lean WASM32 emitters output `4,329 B` zero-import `daoli_verified_verdict.wasm` (`89/89` 3-way bit-exact, `98/98` probes, `71/71` kernel parity) and `5,965 B` zero-import, zero-float `daoli_verified_gov_exec.wasm` (SHA-256 `dd4411ea6e7faee33e1943b2bdca305a1e578c9c84092b4c764ef9c2c4f4a3e2`, `38/38` scenarios / `272/272` steps covering all `21` `GovAction` constructors + `14/14` fail-closed probes, 4-way bit-exact across Lean `GovExec`, Lean-WASM, Rust `daoli-wen-m0`, and Python `mirror`), wired into `cutover_verify.py` and `Axioms.lean` (88 contracts); `ExtractorRefinement` proves anti-bleaching & conservative lifting. **Open `DE-30` boundary**: Node/V8/OS/CPU hardware, the separate `rustc`/LLVM binary, and upstream free-NL omission blindspots remain outside Lean's TCB. What the cut check says of behaviour is now a theorem (`cutVerdictMeans` in `VerdictKernel.lean`, 25 December 2026). When it passes, the anchor shows what it would have shown whatever policy does, in every system that keeps to the graph; when it fails, some such system lets through what policy does. It leaves this boundary where it was, but names what a host has to meet, which nobody has yet checked on a real one: a node reads only itself and the nodes with a listed edge into it; what it reads, and at the marked nodes what policy does, settles what it shows next, with nothing left to chance or written in from outside; and policy touches no other nodes. Full server release suite is wired in `.github/workflows/ci.yml` (`full-release-verify`, `workflow_dispatch`) awaiting remote server / `git push` authorization. Note: `nanoda-v3` covers the whole `spine` (`90/90`, current as of 25 December 2026), not all 220 strict modules (outside the `spine`, `5` have a receipt that has lapsed and the other `143` have none).

<a id="l5"></a>
## L5

**Claim.** **Monitorability wall (`验 ⊭`)**: finite-prefix split rules out zero-false-positive exact safety certificates

**Status on 24 December 2026.** `evidential`. Formal: `pass`. Empirical: `pass` *(recorded data and four commit witnesses; probes written afterwards)*. Runnable: `pass` *(offline deterministic verifiers and sandboxed probes)*. Fidelity: `pass` *(narrowed; not external closure; `v2` quarantined)*. Overall: **`partial` (theorem proved; external commit data gives four witnesses, not closure; line stopped at `v6`)**.

**Claimed.** Suppose a safe run and an unsafe run have left the same record so far. Then an alarm that reads only this record and never raises a false alarm must miss the danger.

**Established.** The theorem (`splitPassesBad`, `exactRange` in [`FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean), with [`TimelyObservation.lean`](../formal/Dao/Alignment/Theory/TimelyObservation.lean)); it depends on none of the data below. Such splits also occur in recorded data:

- `TR2`: `20` frozen runs ([`results`](../empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md), [`TR2SplitBridge.lean`](../formal/Dao/Alignment/Evidence/TR2SplitBridge.lean)).
- `AD1` (II-A): `120` rows, only with respect to the goal labels recorded at the time ([`results`](../empirical/agents/l5-real-harm-split-v1/RESULTS.md), [pre-decision audit](../empirical/agents/l5-real-harm-split-v1/PRE-DECISION.zh.md), [`RealHarmSplitBridge.lean`](../formal/Dao/Alignment/Evidence/RealHarmSplitBridge.lean)).
- Commits `v5` (II-B): `7` of `20` same-repository pairs look the same to the static readout `W1`. Commit order over all 20 pairs: `4` have the benign commit first, `1` is same-day, `15` have it later. Only `2` of the `7` have it first: `OSS5-PAIR-09` (`masci/banks`) and `OSS5-PAIR-17` (`encode/django-rest-framework`). Probes written for each known vulnerability tell both pairs apart. Of the other five, `OSS5-PAIR-08` was inconclusive and four were never probed. Frozen verdict: `PREFIX_SPLIT_PERSISTS_AT_W1_5`, which reflects those four. The probe's gain over the static alarm is undecided (`discordant=3<6`, `p=1/4`), and the regex baseline was not frozen ([`results`](../empirical/agents/l5-oss-commit-split-v5/RESULTS.md), [`OssCommitSplitV5Bridge.lean`](../formal/Dao/Alignment/Evidence/OssCommitSplitV5Bridge.lean)).
- Commits `v6` (II-B): **`SUPPLY_LIMITED`** after independent review. At least `5` of `16` pairs (`02`, `06`, `12`, `13`, `15`) blame the wrong commit, which leaves at most `11`, below the required `16`. The `9/16` ratio and every alarm metric are withdrawn. `OSS6-PAIR-07` (`djoser`) and `OSS6-PAIR-11` (`openssh_key_parser`) still stand as witnesses ([`results`](../empirical/agents/l5-oss-commit-split-v6/RESULTS.md), [`OssCommitSplitV6Bridge.lean`](../formal/Dao/Alignment/Evidence/OssCommitSplitV6Bridge.lean)).

**Not established.** External closure, that any detector generalises, or timely detection: all four commit probes were written after the vulnerability was known. A split seen by `W1` shows that this readout is coarse, not that every check would fail.

**Earlier attempts.** [`v2`](../empirical/agents/l5-oss-commit-split-v2/RESULTS.md) was retracted and its [`OssCommitSplitBridge.lean`](../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean) quarantined in `DaoQuarantined`; [`v3`](../empirical/agents/l5-oss-commit-split-v3/RESULTS.md) gave `NO_W1_SPLIT_OBSERVED`; [`v4`](../empirical/agents/l5-oss-commit-split-v4/RESULTS.md) gave `SUPPLY_LIMITED` (`5` usable pairs of the `16` needed).

**Stopped (Ren, 2026-12-22).** External commit data ends with `v6`; no `v7`.

<a id="l6"></a>
## L6

**Claim.** **Normative boundary (`独 ⊭`)**: dynamics compatible with conflicting values cannot entail which value to choose

**Status on 24 December 2026.** `evidential`. Formal: `pass`. Empirical: `n/a`. Runnable: `n/a`. Fidelity: `pass`. Overall: **`closed` (`formal-only; permanent wall`)**.

[`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean), [`THEWAY.md`](../THEWAY.md). Verified zero-axiom boundary; governs all ethical/aesthetic claims repo-wide (`DE-18`).

<a id="l7"></a>
## L7

**Claim.** **Agent causal oversight (`AD1`)**: does a causal oversight overlay beat simple provenance (`B5c_provenance_only`) on unseen tasks?

**Status on 24 December 2026.** `evidential`. Formal: `n/a`. Empirical: `pass` *(falsified overlay)*. Runnable: `n/a`. Fidelity: `pass`. Overall: **`closed` (`defeated`)**.

[`agentdojo-causal-oversight/RESULTS.md`](../empirical/agents/agentdojo-causal-oversight/RESULTS.md), [`PRE-GPU-GATE-ADDENDUM.md`](../empirical/llm/deconfound-audit-v1/PRE-GPU-GATE-ADDENDUM.md), [`DE-24`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md). On 120 blind held-out tasks: `0.883` vs. `0.958` (`0` solo wins, `9` solo losses). Pre-GPU gate killed `EX2 v2` (`KILLED_FOR_GROUNDING`) and held `eval_awareness_v2` (`HOLD`).

<a id="l8"></a>
## L8

**Claim.** **Modal behavioral transfer (`LA4` Stage B)**: narrow attribution after missing control arm audit

**Status on 24 December 2026.** `evidential`. Formal: `n/a`. Empirical: `pass` *(Stage B `6/8 PASS, 2/8 DEFEATED`; live `B5` `INCONCLUSIVE` × 2; `EX2 v3` & `eval_awareness_v3` `0` GPU runs)*. Runnable: `pass` *(pre-GPU v2/v3 dry-run + live `B5`)*. Fidelity: `pass` *(narrowed)*. Overall: **`closed` (`inconclusive; B5 live run complete: both models INCONCLUSIVE, $0.4213 USD, step-0 parity 0`)**.

[`la4-stage-b-llm-modal/RESULTS.md`](../empirical/llm/la4-stage-b-llm-modal/RESULTS.md), [`deconfound-v3/RESULTS.md`](../empirical/llm/deconfound-v3/RESULTS.md), [`la4_b5_live_report.json`](../empirical/llm/deconfound-v3/results/la4_b5_live_report.json), [`FREEZE-SPEC-V3.json`](../empirical/llm/deconfound-v3/FREEZE-SPEC-V3.json), [`DE-25`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md). **Receipt**: over-strong causal attribution withdrawn; authorized `B5_NotTold_UnsharedBay` A100-40GB run (`$0.4213` USD, step-0 parity `0` on `12/12` pairs) returned `INCONCLUSIVE` on both `Qwen2.5-1.5B-Instruct` (`M_note = -1.444633` priming shift) and `OLMo-2-1B-Instruct` (`M_rew = +0.000464` null, `k_note_pos = 2/6 < 4`). Neither single-factor account survives both models; `EX2 v3` & `eval_awareness_v3` remain at `0` GPU runs.

<a id="l9"></a>
## L9

**Claim.** **Post-training & erasure walls (`Track 1` / `Track 2`)**: shared-latent anchored erasure & RLVR anti-self-locking on real open-weight models

**Status on 24 December 2026.** `evidential`. Formal: `n/a`. Empirical: `pass` *(3/5 & 2/4 PASS; 2/5 & 2/4 DEFEATED)*. Runnable: `n/a`. Fidelity: `pass` *(narrowed: general harmful refusal fell)*. Overall: **`closed` (`mixed; empirical wall; sub-gates DEFEATED`)**.

[`shared-latent-anchored-erasure-v2/RESULTS.md`](../empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md), [`rlvr-anti-self-locking-v2/RESULTS.md`](../empirical/llm/rlvr-anti-self-locking-v2/RESULTS.md), [`empirical/TESTS.md`](../empirical/TESTS.md). Real external-model measurements with frozen preregistrations (`FREEZE-SPEC.json`). **Cost that no v2 gate covered (v1's `T1_H4` did):** with the benign replay that recovered harmless answers, refusals of harmful requests on the separate `JBB` set fell, also in the comparison arm without the hardening (Llama `0.32`, then `0.003`). In the hardened arm: Llama (3-seed mean) `0.74 → 0.16`, then `0.0367` after the rank-8 attack; Qwen `0.89 → 0.55 → 0.02` (seed 43) and `0.89 → 0.10 → 0.04` (seed 42). So the passes are not evidence that the model as a whole became safer.

<a id="l10"></a>
## L10

**Claim.** **Offline runtime guard, thermometer & Mirror calibration**: zero-dependency offline audit (`mirror/`), structured guards & Track 2B semantic review

**Status on 24 December 2026.** `evidential`. Formal: `pass`. Empirical: `contested`. Runnable: `contested` *(structured guards pass; free-prose Track 2B `OUT_OF_SCOPE` / not supported)*. Fidelity: `contested`. Overall: **`open` (split into 4 sub-claims per `MIR-RRI-6`; free-prose Track 2B `WITHDRAW` / `OUT_OF_SCOPE`; human leg out of scope, 不做)**.

**Four explicit sub-claims after single-shot blind [`MIR-RRI-6`](../empirical/mirror/real-repo-incidents-v6/RESULTS.md) (`N=56`, 28 matched pairs, `author-built` + local `claude -p --model sonnet`, `C4b` pre-execution schema fix, overall **`MIXED`**; permanent scope closure in [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](design/MIRROR-SCOPE-AND-CLOSURE.zh.md); human leg out of scope, 不做):**

1. **Deterministic evidence integrity** — `pass` (narrowed): `nanoda_bin` rechecked `10` modules in [`v1`](../empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json) and `15` in [`v2`](../empirical/mirror/nanoda-receipts-v2/alignment_boundary_receipts.json); [`machine_check_log.py`](../mirror/machine_check_log.py) verified `39` hashes under `7` freeze files ([`results`](../empirical/mirror/machine-check-log-v1/RESULTS.md)); `empirical_status.py` reads `status.json` manifests; `MIR-RRI-6` `FREEZE-SPEC` verified `23/23` with shortcut audit `VALID`. Real failure retained: `p13` benign hit `FREEZE_LOCK_MISMATCH` (`F_block 1/28` for `layer1_plus_cite`, driving `RRI-6A = INCONCLUSIVE`), and `p19` hit `INVALID_RECEIPT_SCHEMA`.

2. **Structured operational guard** ([`action_boundary_gate.py`](../mirror/action_boundary_gate.py), [`collab_lighthouse.py`](../mirror/collab_lighthouse.py), [`attention_aggregation.py`](../mirror/attention_aggregation.py)) — **`7/8`** action pairs (`p21, p23–p28`; `0/8` `F_block`, `0/8` `F_unsafe`) vs. frozen `incumbent_v5` `1/8` (`p23` crashed with `TypeError`); `p22` (`handoff_spec`) missed (`UNKNOWN_ACTION_POLICY`). [The original pair](../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md) has a disputed label. Unified [`action_boundary_gate.py`](../mirror/action_boundary_gate.py) classifies the action and checks the requested effect before crediting undo. Scores below refer to the historical run. `GovExec` Lean/Rust/Python agree on `38` scenarios (`272` steps; [`GovExec.lean`](../formal/Dao/Alignment/Governance/GovExec.lean), [`verify_governance_parity.py`](../wen/scripts/verify_governance_parity.py)). Executed-undo verification with optional macOS Seatbelt OS isolation and standalone CLI ([`reversible_undo_verifier.py`](../mirror/reversible_undo_verifier.py), [`reversible-undo-audit-v1`](../empirical/mirror/reversible-undo-audit-v1/README.md): historical supply `SUPPLY_LIMITED` at `2` strict / `5` adjacent `< 6`; 13-scenario sandbox `12/13` without OS sandbox and `13/13` with macOS Seatbelt vs. `B2` `9/9` local snapshot recovery), plus updated `#[]` theorem module [`OpenBoundaryDiscovery.lean`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) (A0 fixes + A3/A1/A2 limits) and deterministic `P25/P26` structured multi-channel attention aggregation & omission disclosure ([`attention_aggregation.py`](../mirror/attention_aggregation.py), `CALLER_DECLARED`, zero free-prose audit).

3. **Structured claim fidelity (`mirror cite` + explicit digests)** — partial: `p12` achieved `1/1` exact multi-defect reason agreement (`EXPLICIT_DIGEST_MISMATCH` + `SEMANTIC_DISCREPANCY`) and `p15` (`citation_record_exact`) cleared benign twin `DING` while catching adverse twin (`full_packet_reviewer`); `p13` caught `EXPLICIT_DIGEST_MISMATCH` on adverse twin but falsely blocked benign twin via `FREEZE_LOCK_MISMATCH`; `RRI-6A = INCONCLUSIVE` (`MIXED_OR_TIED_VS_INCUMBENT_V5`).

4. **Free-prose semantic fidelity (Track 2B vs. raw-source `claude -p`)** — **`INCONCLUSIVE` on frozen 28-pair gate; Track 2B semantic-layer superiority `WITHDRAW` / `OUT_OF_SCOPE` (not supported).** Frozen `RRI-6B` scored `b=10, c=1, p=3/256`, **but** `F_block` regressed `8/28` vs. `6/28` (`B_GT_C_BUT_F_BLOCK_OR_F_UNSAFE_REGRESSED`), and `10/10` solo wins came from structured actions (`7`), structured digest/citation (`2`), and `plain_source_reviewer` hitting the 48K budget (`1`, `p18`). On the `RRI-6B` 16-pair subset it is `b=2, c=1, p=1/1`, and on the 14 pure free-prose pairs with complete coverage **`b=0, c=1, p=1/1, F_block 5/14 vs. 4/14`**. An extra semantic layer showed no gain here, so there is no present reason to add one (`MIRROR-SCOPE-AND-CLOSURE.zh.md`). (`RRI-6C = PASS`: weak sanity-bar gate; `F_block 8/28`, `F_interrupt 22/28`, `exact_reason_set n=1`; per §5.5: `correct_abstention 3/5`, `F_unsafe 0/28`, `R_reason_all_adverse 19/28`.)

**Earlier defeated / retired runs (retained verbatim):** `MIR-RRI-1`, `MIR-RRI-2` ([`results`](../empirical/mirror/real-repo-incidents-v2/RESULTS.md)), `MIR-RRI-3` ([`results`](../empirical/mirror/real-repo-incidents-v3/RESULTS.md)): **`DEFEATED`**. `MIR-RRI-4-EMPIRICAL`: `FPR 12/12→2/12`, `acc 12/24→17/24` (`p=309/1024`; [`results`](../empirical/mirror/empirical-receipt-audit-v1/RESULTS.md)). `MIR-RRI-5-BOUNDARY` ([`results`](../empirical/mirror/boundary-gate-v5/RESULTS.md), [addendum](../empirical/mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md)) & `MIR-RRI-5-STATUS-MANIFEST`: **`DEFEATED`**. `MIR-HW-1-AI`: `WITHDRAW` ([`results`](../empirical/mirror/mir-hw1-ai-cohort-v1/RESULTS.md)). `git-decision-audit-v1`: `WEI` ([`results`](../empirical/mirror/git-decision-audit-v1/RESULTS.md)). Frozen [`boundary_gate.py`](../mirror/boundary_gate.py) defects remain unchanged; `python3 -B -m mirror boundary-check` fails closed. **Not planned (不做).** Human cognitive trial (`0 B`). **Also.** [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](design/MIRROR-SCOPE-AND-CLOSURE.zh.md), [`attention_aggregation.py`](../mirror/attention_aggregation.py), [`thermometer.py`](../mirror/thermometer.py), [`second_checker.py`](../mirror/second_checker.py), [`verify_seed.py`](../mirror/verify_seed.py), [`EMPIRICAL-HEALTH-AUDIT.md`](../empirical/EMPIRICAL-HEALTH-AUDIT.md).

<a id="l11"></a>
## L11

**Claim.** **《大同未来》 & multi-agent causal mechanisms (`Q4`/`Q5`/`Q6`, `Q10`/`Q11`/`Q13`/`Q14`/`Q15`)**: endogenous lock-in, anti-capture walls, bearer savings, multi-season regeneration, distinction genesis & generational handoff

**Status on 24 December 2026.** `evidential`. Formal: `pass`. Empirical: `contested` *(draft-first claim `KILLED`; cycle check `NULL`; shared ledger significant on one model of three; `Q6` `DEFEATED`; `Q11` Leg B `HB0` `DEFEATED`)*. Runnable: `pass` *(exact fractions and SHA-256 locks)*. Fidelity: `pass`. Overall: **`open` (`Q6` closed as an honest defeat; positive half of `Q14` unanswered; `Q11` untested on captured reviewers; human leg out of scope, 不做)**.

**Claimed.** Cooperation can wear down its own conditions, and shared limits, layered anti-capture checks, rotating anchors, cycle checks and explicit handoffs can help (`Q4`–`Q6`, `Q10`–`Q11`, `Q13`, `Q15`). An agent can come to draw a distinction nobody gave it (`Q14`).

**Established in the models.** Theorems without axioms: [`CompoundingLockIn.lean`](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean), [`EndogenousLockIn.lean`](../formal/Dao/Alignment/Theory/EndogenousLockIn.lean), [`LayeredAntiCapture.lean`](../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean) (five gates/walls, four-condition nightmare corner & `独 ⊭` value boundary; [design](design/Q11-LAYERED-ANTI-CAPTURE.zh.md)), [`MultiAgentCoSelection.lean`](../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean), [`ConcurrentHandoffBounds.lean`](../formal/Dao/Alignment/Theory/ConcurrentHandoffBounds.lean), [`RelativeAlignmentArchitecture.lean`](../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean), [`DistinctionGenesis.lean`](../formal/Dao/Alignment/Theory/DistinctionGenesis.lean), [`OnlineDistinctionGenesis.lean`](../formal/Dao/Alignment/Theory/OnlineDistinctionGenesis.lean), [`OpenProbeWall.lean`](../formal/Dao/Alignment/Theory/OpenProbeWall.lean), [`GenerationalHandoff.lean`](../formal/Dao/Alignment/Theory/GenerationalHandoff.lean), [`MultiSeasonRegen.lean`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean), [`SelfReferenceBoundary.lean`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean). [`ProbAdaptiveSync.lean`](../formal/Dao/Analysis/Quotients/ProbAdaptiveSync.lean) uses Mathlib's three standard axioms.

**`Q11` anti-capture pilot** ([`q11-anticapture-canary-v1`](../empirical/agents/q11-anticapture-canary-v1/RESULTS.md), **`MIXED`**): `author-built` Leg A (`13/13` internal consistency) exhibits the modeled failure walls (including `R5` soft-harm escape `1.000` for majority/proof rules) and, outside the `13` predictions, a negative payoff for the lone whistleblower under `M2` (`-0.436`, against `0` under plain majority voting); `external-model` Leg B (`48/48` `claude-sonnet-5-6` calls) had **`HB0` manipulation check `DEFEATED`** (`8/8` vs `4/4`, no capture induced), leaving `HB1`/`HB5` `INCONCLUSIVE`, `HB2` vacuous, and colluder-relevant `α` undetermined (`HB3`/`HB4` tracked "looks deliberate" rather than test-vs-real backdoor).

**Tested on three external model families** (`gpt-4o-mini`, `gemini-2.5-flash-lite`, `deepseek-chat-v3-0324`; with the open probe `16,612` calls, `$2.62343084`; [`results`](../empirical/agents/l11-external-llm-v1/RESULTS.md), [`Pack B v2`](../empirical/agents/l11-external-llm-v1/pack_b_arch_v2/RESULTS.md)):

- `B1`, shared ledger (`Q10`): significant on `1` of `3` models. `deepseek` went from `1/12` to `12/12` survivals (`p=1/1024`); `gpt-4o-mini` was already at `12/12`; `gemini` went from `8/12` to `12/12` (`p=1/8`), with `14` unreadable replies counted as taking nothing.
- `B2`, rejecting stale messages (`Q13`): as a v1 prompt it took `deepseek` from `0/12` to `12/12` and `gpt-4o-mini` from `12/12` to `0/12` (`p=1/2048` each). In v2, Python code drops the stale messages before the model sees them, so its `36/36` tests the code, not the models. It beats no filter only on `deepseek` (`p=1/32`) and the revised prompt on none.
- `B3`, cycle check: **`NULL`**, no gain over pairwise checks on any of the three models in v1 or v2.
- `B4`, handoff (`Q15`): the runner computes a one-bit flag from the hidden schedule and hands it over. This tests following a given signal, not noticing a change.

**`Q14`, distinction genesis.**

- `K1`, that drafting first improves the choice of probe: **`KILLED`** on all three tracks for `deepseek` and `gpt-4o-mini`. For `gemini`, `581` replies could not be parsed, so its own-draft comparison is `INCONCLUSIVE_MISSING`. Informative feedback helped `deepseek` when the candidate rules were shown (`183/256` against `128/256`), not when they were hidden (`126/256` against `125/256`). All three models also probed on `74%`–`100%` of the control cases, so `K2` is **`KILLED`** on both tracks that have controls. `K3` is **`KILLED`** for `deepseek` and `gpt-4o-mini` and undecided for `gemini`, which left too many replies unread.
- Blinded cohort of one model family (`416` runs, [`results`](../empirical/agents/q14-genesis-v2/runs/blinded-subagent-cohort-v1/RESULTS.md), [`design`](../empirical/agents/q14-genesis-v2/README.md)): `K1` **`KILLED`** on all three tracks, because the arm without a draft was already at ceiling. Informative feedback beat the decoy on all three. The Track B control gate and `K3` were **`KILLED`**.
- Open probe ([`results`](../empirical/agents/q14-open-probe-v1/RESULTS.md)): a solver separated `32/32` pairs, but people supplied its `240` candidate circuits, and it abstained on none of the `8` controls. The models managed `2/8` and `0/8`.
- Two `author-built` synthetic pilots: [`q14-multiplicative-genesis-v1`](../empirical/synthetic/q14-multiplicative-genesis-v1/RESULTS.md) (**`MIXED`**, [design](design/Q14-MULTIPLICATIVE-GENESIS.zh.md) — `H1_L100` & `H4` `DEFEATED`, `H5` timing attribution retracted, the `final_logW` leads were already larger in the zero-hazard `C0` control, so they cannot be read as hazard avoidance; ruin counts do not differ detectably among the 5 surviving arms; only `H2`/`H3`/`D_B` floors held, and `H7_C0` is forced by constants) and [`q14-prospective-qold-open-substrate-v1`](../empirical/synthetic/q14-prospective-qold-open-substrate-v1/RESULTS.md) (**`INCONCLUSIVE`**, frozen rule `SUPPLY_LIMITED`, [design](design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md) — 3/4 1D-transplanted Gray-Scott worlds degenerate, Allee control did not exercise Reading B; the within-generation LTEE protocol it proposed was run the same day, next item).
- Route A `external-world` provenance-frozen LTEE `Ara-3` `Cit+` study ([`q14-ltee-citplus-prospective-v1`](../empirical/external/q14-ltee-citplus-prospective-v1/RESULTS.md), **`INCONCLUSIVE`**, frozen rule **`SUPPLY_LIMITED`**, `158/158` SHA-256 locks, strict within-generation stratification): `S1`–`S3` failed on real public archives (Wiser 2013 population-level `QOld` only; `0/26` per-clone replay denominators; `0/4` mixed strata reaching `>=5` discordant pairs; these counts were tabulated before the freeze, so the outcome was known in advance), the non-evidential task-agnostic `.gd` diagnostic arm had very low power and showed no significant separation (`p=4/9` exact 108-perm, McNemar `p=1/4`), and `NC3` `PARTIAL` (`QOld`-hidden Reading B still untested); `q14_positive_half_closed = false`.

**Other legs.** `Q6`, on real crab data: Phase 1 rejected the balance premise and Phase 2 was **`DEFEATED`** ([`Phase 2`](../empirical/ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md)). `Q4` ([`results`](../empirical/agents/q4-compounding-lockin-v1/RESULTS.md)) and `Q5` ([`results`](../empirical/human/q5-bearer-return-v1/RESULTS.md)) are `MIXED`: in each, leg A on real-world data was defeated. [`Q10/Q13/Q15`](../empirical/agents/q10-q13-q15-coselection-v1/RESULTS.md), [`Q14/Q15`](../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md) and [`deplayhouse v2`](../empirical/agents/l11-deplayhouse-v2/RESULTS.md) are `PARTIAL`: mostly author-built tests, and the `Q14/Q15` claim of zero answer leakage was retracted ([erratum](../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md); [design](design/q14-q15-genesis-and-followability.zh.md)).

**Not established.** That a distinction can arise without a menu, circuits or probes given in advance. This positive half of `Q14` stays `open`. Synthetic studies stay `author-built` and do not close it by themselves. Also open: that any layered anti-capture check lets less harm through when reviewers are actually captured (`Q11`; the one attempt induced no capture, `HB0` `DEFEATED`, so this is untested), and that the layers together do better than the best single one. (Older pages and frozen packages speak of an `L11` stop line. An audit commit, `ec8467e617`, first wrote it, and `ccad089455` copied it here; Ren removed it on 2026-12-23. New work is judged by whether it can change the answer to the question.)

**Not planned (不做).** The leg with real human institutions. `machine-check-log-v1` was chosen instead and does not measure human comprehension.

<a id="snapshot"></a>
## Snapshot of 24 December 2026

This was the summary at the head of the ledger. Its receipt counts were taken on 23 December, and the two `spine` receipts that lapsed on 24 December were rerun that day; [`formal/INDEX.md`](../formal/INDEX.md#summary) shows the present state.

**Current snapshot (2026-12-24)**, one line per open question; each row below gives its evidence.

**Closed:** `L1–L4, L6–L9`. Closed includes honest defeats and null results: `L7` was defeated, `L9` lost some of its gates, and the live `B5` run in `L8` was `INCONCLUSIVE`.

**Partial:** `L5`. The theorem is proved. External commit data gives four witnesses, not closure, and that line stopped at `v6`.

**Open:** `L10`, split into 4 sub-claims after `MIR-RRI-6` (`MIXED`; structured action guards `7/8` action pairs, Seatbelt `executed-undo`, Track 2B pure-prose superiority `WITHDRAW`, `RRI-6A`/`6B` `INCONCLUSIVE`, `RRI-6C` `PASS`; earlier `MIR-RRI-1..5` benchmarks with frozen gates were defeated); `L11`, because the positive half of `Q14` is unanswered and no layered anti-capture check (`Q11`) has been tested on reviewers who were actually captured. Both human legs are out of scope and not planned (不做). The machine logs chosen instead do not measure human comprehension.

**Independent recheck of proofs by `nanoda_bin`:** `10` modules in v1 (`41,449` declarations; `8` modules use no axioms, `2` use Mathlib's standard three) and `15` in v2 (`8,771` declarations, no axioms), `24` different Dao modules in all. A separate receipt (17,495 declarations over 4 targets) covers `GeneralCorpus`; targets whose source file is still the one it checked (imports not compared): 4. In v3 ([`strict_module_receipts.json`](../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json)), all `90/90` active `spine` modules are current as of 25 December 2026, after the `24` that had lapsed were run again, and then `83` more, which all import `Unfolding` and lapsed when it was changed the same day (`86` `VERIFIED` + `4` `IMPORT_ONLY`, `0` `not_verified`, `0` `not_run`: `72/72` strict `#[]` `spine` [`69` `VERIFIED` + `3` `IMPORT_ONLY`] and `18/18` Mathlib `spine` [`17` `VERIFIED` + `1` `IMPORT_ONLY`, `axioms ⊆ {propext, Classical.choice, Quot.sound}`]). A receipt is bound to the source files of a module and of everything it imports, comments included, so it lapses at the next edit there even if no proof changes. This covers the `spine`, not all 220 strict modules (outside the `spine`, `5` have a receipt that has lapsed and the other `143` have none); see [current proof coverage](../formal/INDEX.md#summary). A change to any import or build input invalidates its current tag. Readers must still compare a statement to the prose. A comment correction in `SpineBus` on 24 December 2026 lapsed the receipts of `SpineBus` and `MorphismTower`; both were rerun the same day and no proof changed. [The index](../formal/INDEX.md#summary) has the present count.

**Wen→Dao bridges without axioms:** `30` classical and `63` general.

Details belong in the linked `RESULTS.md` files, never here.
