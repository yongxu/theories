# Frontiers Convergence (`frontiers-convergence-2026-11-25`) — Coordination, Collision Audit & Scope

*AI-written coordination and scope specification (`25 November 2026`, branch `frontiers-convergence-2026-11-25`, worktree `.claude/worktrees/frontiers-convergence-2026-11-25`, anchored off `main` `fd2868daf`). Follows [`AGENTS.md`](../../../../../../AGENTS.md) Rules 1–7, [`_process/DIRECTION.md`](../../../../../DIRECTION.md), [`_process/BECOMING-WORKBOARD.md`](../../../../../BECOMING-WORKBOARD.md), and [`_process/RESULT-WORKFLOW.md`](../../../../../RESULT-WORKFLOW.md).*

---

## 1. Branch Topology & `main` (`fd2868daf`) Re-Grounding

Inspection of the main repository checkout is not assumed from stale baselines; live `git` inspection at branch creation confirmed:

1. **`main` has already advanced from `dbed85180` to `fd2868daff6e3d79851143fccb93a6e4086d9053`** (`Merge main (dbed85180) into core-gaps-integration and re-render`).
   - `core-gaps-integration` (`6088646d8`, Tracks 1–4 + hardening) is **already merged onto `main` (`fd2868daf`)**, and its former worktree and branch ref are retired.
   - Core receipt on `main`: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json` (`20261125T134442.125070Z`, `status: passed`, `core_compiles_from_prelude: true`, `444` closure / `423` `core` / `441` `spine` modules, `22,388` total / `21,242` core theorems, `31,746` declarations, `0` nonempty authored core axioms).
2. **`frontiers-convergence-2026-11-25` (this branch & worktree):**
   - Branched cleanly from `main` at `fd2868daff6e3d79851143fccb93a6e4086d9053` into `.claude/worktrees/frontiers-convergence-2026-11-25`.
   - Never pushes to remote, sends externally, licenses, or runs paid services (`AGENTS.md` Rule 7).
3. **Active sibling branches & worktrees:**
   - **`lean-foundation-v1-stage` (`.claude/worktrees/lean-foundation-v1-stage`):** Audited at both `fc7e219ff` (`Merge main (dbed85180 empirical-closed-loop R2) and close Astra r5 freeze-verifier edge cases`) and its newly committed tip `5b62e5fff` (`Merge main (fd2868daf T1-T4), refresh combined receipts, close Astra r6 findings, and pass strict post-surgery freeze`), with 3 uncommitted generated JSON files in its worktree (`THEOREM-CONNECTIVITY.json`, `atlas/proof-uses/INDEX.json`, `data/shared-laws.json`).
   - **`four-open-frontiers-astra-2026-11-25` (`.claude/worktrees/four-open-frontiers-astra-2026-11-25`):** At `93d4fcd6c` (`4` commits ahead of `main` `fd2868daf`, `0` behind), plus active uncommitted P1 files (`P1-PAPER-ATTACK.md`, `lean/Becoming/EndogenousHeadroomDP.lean.txt`, `p1_headroom_queues/`, and modified `LEAN-PROTOTYPES-VERIFICATION.md`).
   - **`empirical-closed-loop-round2-2026-11-25` (`dbed85180`, merged into `main`)** and **`empirical-closed-loop-round3-2026-11-26` (`fd2868daf`)**.
   - Parked/historical worktrees: `inquiry-before-commitment` (`d749af845`), `integrator-main` / `landing1-cleanup-a1` / `landing2-track-b` / `rep-v1-stage` (`9143d4048`), `swarm-lf-freeze-spec-a99eb9e2` (`925eeab02`), `swarm-lf-wave2-compress-9a963b1e` (`6d929235`).

---

## 2. Cross-Pollination Findings Across Active Branches

### 2.1 From `core-gaps-integration` (`6088646d8` → `main` `fd2868daf`)

1. **Atlas / Store Baseline (`Track 1`):**
   - All `23` pending premise extractions noted in pre-integration snapshots (`CANONICAL-MAP.md:39` is stale at `073030`) are **already closed on `main`** (`227 of 227` dynamics read for their premises in `theories/becoming/results/atlas/JOINS.md:22`).
   - `tools/research/atlas_index.py` already carries the 11-line `honesty_metadata` warning (`JOINS.md` lines `32–33`, `formal-reuse` edges `1,466 of 7,685` flagged as non-Lean-verified). Because `core-gaps-integration` is merged, `atlas_index.py` has no active branch lock, and Frontier 6 (`R4`) cleanly targets the genuinely open Atlas gaps: **`280 of 575` uncited live theorem records**, **`7` recordless dynamics**, and **`1,354` distinct hypothesis wordings across `1,382` live hypotheses**.
2. **Core Surgery & Frontier 5 Baseline (`Track 2`):**
   - `Becoming/MasterSpine.lean` was compressed `-1,147` lines (`WholeArchitecture` `214 -> 136` fields) via `EndogenousOrder.{CoupledEndingOrderCase, CourseMenuGateCase}`, de-stubbed `WholeBecomingWitness.wWideKids`, and specialized `wholeArchitecture_cannot_entail_unrestricted` to `WholeArchitectureViableProp`.
   - `Becoming/EndogenousEmergence.lean` gained `learnedByFour` (`L1135`) and `runToFlatSpanFrom_guarded_oplax_sound` (`L1507–1536`) bridging `DoubleKernel.guarded_oplax_sound` out of `apart`. Note that `EndogenousEmergence.lean:1160` passes `(fun _ _ _ => True)` to `ScopeDynamics.scopeLaw_admits_rival`.
3. **Learner Bridge (`Track 3`):**
   - `ObservationalFidelity.lean` Part 6 (`70` thms / `99` audits) + `real_trajectories.py` (`audit-real` B5 CLI bridge, clustered Wilson bounds) proved `30/30` frozen cells `< 0.45` while online `lr=0.25` broke (`0.62038 > 0.24643`).
4. **Endogenous Discovery Baseline (`Track 4`, `07bba2d86`):**
   - `Becoming/EndogenousDetectionRace.lean` Part C (`4,573` lines total; `154` thms / `234` decls at `0` axioms) proves world-free `Watch` (`watch_quiet_iff_fits`, `watch_earliest`, `watch_respond_until_alarm`), 3 identification/execution walls (`healthy_twin_same_course`, `remedy_not_identified`, `exo_no_rescue`), `capture_locks_registration`, `multi_site_local`, and `watch_registration_metaethical_firewall`.
   - Critically, `endogenous-discovery-2026-11-25/PAPER-ATTACK.md` showed a failed naive application: removing truth feedback (`reply == truth`) from `protocol_8slot_benchmark.py` caused the requester-slot `Watch` to false-alarm on **`40/40` intact trials** despite `1,600/1,600` correct replies.

### 2.2 From `lean-foundation-v1-stage` (`fc7e219ff` / `5b62e5fff`)

1. **Lean Foundation v1 Freeze Bar (`_process/FOUNDATION-FREEZE-v1.{json,md}` & `tools/research/check_foundation_freeze.py`):**
   - Pins **`8` flagship Lean files** (`MasterSpine.lean`, `SeamLoop.lean`, `PremiseRecognition.lean`, `PerformativeRecognition.lean`, `CausalConeDownstream.lean`, `HandoffOptionEntry.lean`, `EndogenousDetectionRace.lean`, `OpenEndedComposition.lean`), **`9` surgery-tracked files** (`flagship` + `EndogenousEmergence.lean`), strict SHA-256 closure over all **`423` core modules** (`becoming-verification.json`), and **`18/18` periphery modules** (`periphery-manifest.json`, `0` stale).
   - Eliminates `3` unpinned `market_names` (`Becoming.MergeClass.spent_consumed`, `Becoming.Weighting.Restraint.pays`, `Becoming.Coverage.charge`, reducing debt `8 -> 5`) via Wave 2 compressions across `7` core `.lean` modules.
   - Enforces zero `sorry`/`admit`/`native_decide`, zero hollow `fun _ : Unit => True` firewalls, and zero absolute home-directory local-path leaks in authored or rendered docs, specs, source, and tests.
   - Partitions open items into three buckets: `outside_lean_by_theorem` (`A1`–`A3`), `deferred_post_v1` (`B1` unbounded-domain scope/order = Frontier 5 dynamical, `B2` novel `Site`/`cap` discovery = Frontier 2, `B3`–`B7`), and `empirical_crack_maintenance_channel` (`C1`–`C4`).

### 2.3 From `four-open-frontiers-astra-2026-11-25` (`93d4fcd6c` + Untracked P1)

1. **Frontier 2 (`P2`) Already Prototyped on `93d4fcd6c` (`39e94b372`):**
   - `PulseSiteCapDiscovery.lean.txt` (`749` lines, `22` thms / `58` decls, `0` axioms via `scratch_build.py`) + `p2_two_pool_pipes/` (`5/5` passed, `1,920/1,920` alias judgments, `992/992` OS pipes, `640/640` broken-lease failures) + `SeamLoopSwitchoverBridge.lean.txt` (`261` lines, `8` thms / `16` decls, `0` axioms).
   - **Open Frontier 2 delta beyond `PulseSiteCapDiscovery` (M4 target):** `PulseSiteCapDiscovery` requires a static probe-to-commit route (`post_probe_rewire_double_spends`), fungible per-class tickets, externally trusted `unitAvail`, and deterministic known `switchDraw`. Genuinely open beyond it: **(a)** dynamic post-probe rewiring / lease-epoch re-verification & safe re-probing, **(b)** hidden shared-cap / non-fungible multi-resource bottleneck discovery via joint probing (`hidden_shared_cap_beats_pairwise_checks`), and **(c)** unknown bounded `switchDraw ∈ [lo, hi]` conservative certificate + impossibility witness feeding `OpenEndedComposition.SwitchoverHandoffGate`.
2. **Frontier 1 (`P1`) Active Prototype in `four-open-frontiers-astra-2026-11-25` Worktree (Do Not Duplicate):**
   - Read-only inspection of `P1-PAPER-ATTACK.md` and `lean/Becoming/EndogenousHeadroomDP.lean.txt` (`590` lines, `24` thms / `61` decls, `0` axioms; accompanied by `p1_headroom_queues/`) confirms Astra's branch already implements the minimax headroom DP `V_k(d_h) ≤ H`:
     - Types/defs: `ExtNat`, `extLe`, `ExtLe`, `extAdd`, `extMax`, `extMin`, `foldExtMax`, `foldExtMin`, `pickMin`, `optNatMax`, `TransEntry`, `stepBelief`, `stateRemCost`, `remedyCost`, `V0`, `V`, `VStep`, `Strategy`, `StrategyValid`, `stratCost`, `synthStrategy`, `quietLoopDebit`, `bRemCaptured`.
     - Theorems: `extLe_refl`, `extLe_trans`, `extLe_total`, `extLe_fin_iff`, `le_extMax_left`, `le_extMax_right`, `extMax_le`, `extMin_le_left`, `extMin_le_right`, `extMin_le_iff`, `foldExtMax_le_of_all`, `le_foldExtMax_of_mem`, `fin_zero_le_foldExtMax`, `foldExtMin_le_of_mem`, `pickMin_mem`, `pickMin_le`, `V_le_V0`, `V_le_stratCost`, `synthStrategy_valid`, `synthStrategy_cost_le`, `minHeadroom_le_iff_exists_strategy`, `CorrelatedTwoWorldWitness.correlated_headroom_2_vs_naive_sum_4`, `silent_positive_debit_cycle_no_finite_headroom`, `captured_action_breaks_winning_strategy`.
   - **Disjoint M5 target (R5):** Do NOT duplicate `EndogenousHeadroomDP`. Instead, build an additive module above `EndogenousDetectionRace` Part C (and disjoint from `EndogenousHeadroomDP`) formalizing **affected-party pre-capture local verification & repair** (`t_verify + t_act < t_lock ∧ t_breach` vs periodic global audit) and **the exact truth-port vs intact varying-task `40/40` false-alarm boundary** exposing the `protocol_8slot_benchmark.py` mechanism.
3. **Frontier 5 (`P4` / `08 §12` Item 12) Completely Unbuilt on `93d4fcd6c` (M3 Target):**
   - `ASTRA-ULTRA-FOUR-FRONTIERS.md` specifies `P4` (`E(b)` chain-context mask acquisition, prefix & threshold theorem, paid crossover `0 < c < G`, and decisive reversed-efficacy twin countermodel preserving `not_entails`), plus `b6_veto_timing/` (`1/3` pre-registered passed). Nothing for `P4` / Frontier 5 has been built on `93d4fcd6c`, making Frontier 5 cleanly unclaimed for M3.

---

## 3. Exact Collision-Free Surfaces (`fc7e219ff` & `5b62e5fff`)

All paths below were verified by `git diff --name-only` across `dbed85180..fc7e219ff` and `fd2868daf..5b62e5fff` in `.claude/worktrees/lean-foundation-v1-stage`.

### 3.1 Frozen / Held Lean Modules (`Becoming/*.lean` & Periphery)

**Rule for M3, M4, M5:** Zero edits to ANY file in `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/*.lean`, `Becoming.lean`, `becoming-verification.json`, or `periphery-manifest.json`. All new Lean prototypes MUST live as `.lean.txt` files under `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/frontiers-convergence-2026-11-25/` and be compiled/audited via `scratch_build.py` in isolated `TREE` directories.

1. **`Becoming/*.lean` modified in BOTH `dbed85180..fc7e219ff` AND `fd2868daf..5b62e5fff` (`7` files):**
   - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CodeAcquisition.lean`
   - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ContinuedClasses.lean`
   - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Coverage.lean`
   - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GrammarConditionals.lean`
   - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OptimumSeason.lean`
   - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RoutesToC.lean`
   - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WitnessRefinementRuns.lean`
2. **Additional Freeze-Pinned Core Modules (`FOUNDATION-FREEZE-v1.json`, `9` surgery-tracked + `423`-module closure + `18` periphery):**
   - `MasterSpine.lean`, `SeamLoop.lean`, `PremiseRecognition.lean`, `PerformativeRecognition.lean`, `CausalConeDownstream.lean`, `HandoffOptionEntry.lean`, `EndogenousDetectionRace.lean`, `OpenEndedComposition.lean`, `EndogenousEmergence.lean`, plus the entire `423`-module `becoming-verification.json` core closure and `18` `periphery-manifest.json` modules.

### 3.2 `theories/becoming/results/` Collision Surface (`dbed85180..fc7e219ff` & `fd2868daf..5b62e5fff`)

1. **`theories/becoming/results/atlas/entries/*.json`:**
   - **Modified in `dbed85180..fc7e219ff`: `[]` (0 files).**
   - **Modified in `fd2868daf..5b62e5fff`: `[]` (0 files).**
   - Safe for M2 to edit `theories/becoming/results/atlas/entries/dynamics.json` (and `premises.json`/`vocabulary.json` if needed).
2. **`theories/becoming/results/records/*.json` modified in `dbed85180..fc7e219ff` (`26` files — M2 MUST NOT EDIT ANY OF THESE):**
   *(Entries marked `[5b62e5fff]` remain modified in `fd2868daf..5b62e5fff`; the remaining `12` were also modified in `dbed85180..fc7e219ff` via `main` integration.)*
   1. `theories/becoming/results/records/classes-along-a-continuation.json` `[5b62e5fff]`
   2. `theories/becoming/results/records/comparing-two-courses-on-what-they-admit.json` `[5b62e5fff]`
   3. `theories/becoming/results/records/composition-route.json` `[5b62e5fff]`
   4. `theories/becoming/results/records/conditional-laws-of-the-corpus.json` `[5b62e5fff]`
   5. `theories/becoming/results/records/confined-rise-within-a-whole.json`
   6. `theories/becoming/results/records/continuation-relative-to-a-class.json` `[5b62e5fff]`
   7. `theories/becoming/results/records/copied-witnesses-change-nothing.json` `[5b62e5fff]`
   8. `theories/becoming/results/records/drift-offspring-sampled.json`
   9. `theories/becoming/results/records/eventual-widening.json` `[5b62e5fff]`
   10. `theories/becoming/results/records/fallible-witness-diagnosability.json` `[5b62e5fff]`
   11. `theories/becoming/results/records/fixation-by-drift.json`
   12. `theories/becoming/results/records/fixation-with-selection.json`
   13. `theories/becoming/results/records/groups-formed-by-descent.json`
   14. `theories/becoming/results/records/identity-across-steps.json` `[5b62e5fff]`
   15. `theories/becoming/results/records/laws-with-noise.json`
   16. `theories/becoming/results/records/selection-with-returns-to-groupmates.json`
   17. `theories/becoming/results/records/selection-within-and-among-groups-of-any-sizes.json`
   18. `theories/becoming/results/records/selection-within-and-among-groups.json`
   19. `theories/becoming/results/records/shaping-read-by-readers-drawn-from-the-selected.json`
   20. `theories/becoming/results/records/shaping-the-rule-selected-by-what-comes-back.json`
   21. `theories/becoming/results/records/the-test-season-meets-the-optimum-laws.json` `[5b62e5fff]`
   22. `theories/becoming/results/records/the-world-represented-both-ways.json` `[5b62e5fff]`
   23. `theories/becoming/results/records/what-discrete-steps-and-whole-amounts-represent.json`
   24. `theories/becoming/results/records/what-keeping-widening-needs.json` `[5b62e5fff]`
   25. `theories/becoming/results/records/what-would-give-c.json` `[5b62e5fff]`
   26. `theories/becoming/results/records/widening-along-a-reading.json` `[5b62e5fff]`
3. **Generated views & derived files under `theories/becoming/results/` (`dbed85180..fc7e219ff` & `lean-foundation-v1-stage` worktree):**
   - `LEAN-DECLARATIONS.md`, `LEAN-INDEX.md`, `architecture.svg`, `architecture.zh.svg`, `atlas/JOINS.md`, `atlas/TERRAIN.md`, `atlas/proof-uses/Becoming.{CodeAcquisition,ContinuedClasses,GrammarConditionals,OptimumSeason,WitnessRefinementRuns}.jsonl`, `atlas/proof-uses/INDEX.json` (also dirty in `lean-foundation-v1-stage`), `completion/COMPLETION.md`, `data/{atlas,lean-index,shared-laws,theory-graph}.json` (`shared-laws.json` also dirty in `lean-foundation-v1-stage`), `lean-declarations/becoming-core-part-{1,3,5,7,8}.md`, `lean-declarations/becoming-core.md`, `lean-declarations/becoming-ring.md`, and the `.md` views matching the edited `.json` records above.
   - **Rule for M2:** Never hand-edit any generated view. Edit only `dynamics.json` and non-colliding `records/*.json` (respecting the Schema-1 growth ratchet in `tools/research/research.py:89-110`), then regenerate via `make research-render` (note `research-render` uses `render_lock()`).

---

## 4. `scratch_build.py` Concurrency Verdict

Full audit of `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py` (`140` lines) and `check_becoming.py` (`lines 4241–4525`):

- **Verdict: CONCURRENCY-SAFE across parallel M3, M4, and M5 workers, PROVIDED each worker passes a distinct `TREE` directory.**
- **Why:**
  1. `scratch_build.py` sets `build = tree / ".build"` (`L69`), so generated `.lean` drivers, logs, and `.olean` outputs are strictly isolated per `TREE`.
  2. The shared cache (`CACHE = Path(os.environ.get("BECOMING_LEAN_CACHE") or Path.home() / ".cache" / "becoming-lean")`) is protected by:
     - **Per-step file locks:** `step_lock(step.key)` (`check_becoming.py:4363–4420`) acquires `fcntl.flock(LOCK_EX | LOCK_NB)` on `CACHE/locks/<key>.lock` with a `10s` heartbeat (`beat()`) and `120s` stale guard, so two parallel workers needing the same dependency step do not corrupt or duplicate work; the waiter restores from cache once the holder stores it.
     - **Machine-wide Lean slot throttling:** `lean_slot(beat)` (`check_becoming.py:4430–4462`) acquires one of `LEAN_SLOTS` (`os.cpu_count()` by default) `fcntl.flock` locks in `CACHE/slots/lean-<i>.lock`, preventing CPU oversubscription across concurrent processes.
     - **Atomic cache stores:** `store()` (`check_becoming.py:4295–4317`) writes to `.{name}.{pid}.{tid}.tmp` and atomically swaps via `os.replace(temporary, path)`.
- **Operational requirement for M3/M4/M5:** Each milestone MUST use its own dedicated scratch `TREE` path (e.g., under `<scratch_tmp>/m3-f5`, `<scratch_tmp>/m4-f2`, `<scratch_tmp>/m5-f1`, cleaned up before handoff) and never pass the same `TREE` concurrently. No manual serialization or extra `-o` flags are required when `TREE`s are distinct.

---

## 5. Prioritization & Scope Summary Across `R2`–`R7`

| Track / Req | Frontier / Scope | Status in Plan | Non-Collision & Deliverable Contract |
|---|---|---|---|
| **M1 (`R1`)** | Isolation, collision audit, cross-pollination & workboard claim | **Active (This Milestone)** | Worktree `.claude/worktrees/frontiers-convergence-2026-11-25` off `main` `fd2868daf`; `COORDINATION-AND-SCOPE.md`; active claim row in `_process/BECOMING-WORKBOARD.md`. |
| **M2 (`R4`)** | **Frontier 6: Atlas / Store Convergence** | **Primary — Planned** | `23` pending premises already `0` (`227/227` on `main`); target **`280 of 575` uncited live theorem records**, **`7` recordless dynamics**, and normalizing **`1,354` distinct hypothesis wordings (`1,382` live hypotheses)** in `dynamics.json` + non-colliding `records/*.json`, avoiding all `26` `fc7e219ff` records and regenerating cleanly via `make research-render` + `make research-check-strict`. |
| **M3 (`R3`)** | **Frontier 5: Endogenous Emergence & One-Way Downstream Concern (`08 §12` #12)** | **Primary — Planned** | Additive `0`-axiom `.lean.txt` + CPU falsifier under `f5-downstream-concern/`: Astra `P4` chain-context mask acquisition + paid crossover + reversed-efficacy twin countermodel (`not_entails` even with acquired disposition), tripartite separation (epistemic detection vs self-concerned return vs `StepOfInvariance`), and mediated multi-step return vs true one-way drain. |
| **M4 (`R2`)** | **Frontier 2: Dynamic `Site`/`cap` Discovery Beyond `PulseSiteCapDiscovery`** | **Primary — Planned** | Additive `0`-axiom `.lean.txt` + CPU falsifier under `f2-dynamic-site-cap/`: extends beyond `93d4fcd6c`'s `PulseSiteCapDiscovery` to post-probe rewiring / lease-epoch re-verification, hidden shared-cap multi-resource bottleneck discovery via joint probing, and unknown bounded `switchDraw ∈ [lo, hi]` `SwitchoverHandoffGate` certificate. |
| **M5 (`R5`)** | **Frontier 1 Additive: Affected-Party Pre-Capture Verification** | **Additive — Planned** | Additive `0`-axiom `.lean.txt` + CPU check under `f1-affected-party-verification/`, strictly disjoint from `EndogenousDetectionRace.lean` and `93d4fcd6c`'s `EndogenousHeadroomDP.lean.txt`: pre-capture local verification + actuation race (`t_verify + t_act < t_lock ∧ t_breach`) and exact truth-port vs intact varying-task `40/40` false-alarm boundary. |
| **M6 (`R1, R7`)** | Final integration, full checks & workboard sync | **Planned** | Full `make research-render`, `make research-check-strict`, `make research-links`, `scratch_build.py` checks, collision audit vs `fc7e219ff`/`5b62e5fff`, and `BECOMING-WORKBOARD.md` sync. |
| **R6** | Optional Round 3 Empirical Closed Loop (`27 > 20` stationary FAs, EWMA lag, `14/30` live lag at `K=1`) | **Explicitly Deferred** | Deferred so primary frontiers M2–M5 land 100% verified with zero half-done claims (note separate branch `empirical-closed-loop-round3-2026-11-26` already exists at `fd2868daf`). |
| **R7 (Item 4)** | Live deployed LLM testing outside local CPU labs & external push/send/license/paid actions | **Completely Excluded** | Strictly local CPU on this Mac; zero pushes, zero external sends, zero paid runs (`AGENTS.md` Rule 7). |
