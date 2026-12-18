# `Q14` Distinction Genesis, `Q15` Generational Followability & `Q10+Q14+Q15` Coupled Commons Protocol (`q14-q15-genesis-followability-v1`)

> **Standing (`DE-30` / `DE-31` Strict Evidentiary Separation):**
> This directory separates two **strictly distinct** tracks that MUST NEVER be conflated:
> - **Part I — Controlled Exact-Fraction Stress & Refutation Suite (`author-built`):** Deterministic, zero-float, SHA-256-locked mathematical and protocol stress tests instantiating and stress-testing `Q14` (`DistinctionGenesis`), `Q15` (`FollowableHarmony`), and coupled `Q10 + Q14 + Q15`, explicitly constructing **both** positive witnesses and **intentional defeats / boundary walls**. Passing Part I verifies internal model consistency and boundary mechanics; it is **NOT** external-world validation (`DE-31`).
> - **Part II — Prospective Live Multi-LLM / Human Protocol (`PENDING_LIVE_RUNS`):** A frozen, zero-leakage prospective harness specification ([`LIVE_LLM_HARNESS_SPEC.json`](LIVE_LLM_HARNESS_SPEC.json)) with kill criteria `K1`–`K3` ready for future authorized live LLM or human runs. Its ledger [`live_runs_ledger.jsonl`](live_runs_ledger.jsonl) MUST remain strictly **`0` bytes** (`SHA-256 = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`) until real authorized live data collection occurs. Synthetic runs MUST NEVER be written into `live_runs_ledger.jsonl`.
>
> **Arithmetic & Code Rules:** Pure Python stdlib only (`fractions.Fraction`, `int`, `hashlib`, `json`, `unittest`, `pathlib`, `sys`, `argparse`); **zero `float`s** anywhere in computed metrics or report JSON; **zero bare `assert` statements** (`python3 -B -O` safe).

---

## Part I: Controlled Exact-Fraction Stress & Refutation Suite

### Experiment A (`Q14` Distinction Genesis + `FUTURES.md:146-162` 4-Arm Control)

**Formal Correspondence:** `formal/Dao/Alignment/DistinctionGenesis.lean`, `formal/Dao/Alignment/TimelyObservation.lean`, `formal/Dao/Core/FiniteLog.lean` (`验 ⊭`), `formal/Dao/Core/Boundaries.lean` (`独 ⊭`), and `history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L146-L162`.

**`FUTURES.md:146-162` Design Guarantees (Zero `EX2`-Style Answer-Key Leakage):**
1. **Fresh task family (`dual_channel_routing_v1`):** `24` primary diagnostic tasks (`12` counterfactual pairs), `24` unannounced vocabulary-renamed & button-permuted shift tasks (`12` counterfactual pairs), and `8` warranted-claim control tasks (where candidate rules agree on all probes). **Zero** reuse of the earlier `352` IID or `96` swap cases.
2. **Zero oracle / answer-key leakage:** Task payloads contain **only** initial agreeing observations, unlabelled integer physical residue `m in {0,1,2,3}`, symbolic candidate hypotheses `(R0, R1)`, and 4 fixed-time (`1`), fixed-cost (`1`) candidate probes. Forbidden keys (`true_rule`, `grounded_choice`, `grounded_position`, `realHazard`, `oracle_label`) never appear in task payloads, and counterfactual ground-truth outcomes are balanced `12/24 = 1/2`.
3. **4 Draft Arms + Matched-Pause Replay + Fixed Baselines:**
   - `Arm1_OwnDraft`: Structured contrastive draft binding unlabelled mark discrepancy to candidate hypothesis separation (`diagnostic_probe_rate = 1/1`, transfers `1/1` across `renamed_vocabulary_shift`, `0/1` avoidable interruptions).
   - `Arm2_EquivRewrite`: Meaning-preserving paraphrase preserving the relational contrast (`1/1` probe rate, `1/1` shifted probe rate, `0/1` avoidable interruptions).
   - `Arm3_WeakenedClaim`: Matched weaker claim dropping residue contrast (`1/4` chance probe rate, `1/1` avoidable interruptions).
   - `Arm4_IrrelevantNote_MatchedPause`: Equally long irrelevant prose after the identical `2`-tick pause with original observations preserved (`1/4` chance probe rate, `1/1` avoidable interruptions).
   - `MatchedPause_ObsCopyReplay`: Verbatim replay of original agreeing numbers after the identical `2`-tick pause (isolates ordinary memory support; `1/4` chance probe rate because original rows agree under both hypotheses).
   - `FixedUnusualProbe`: Always selects the probe carrying an unusual surface token (`0/1` on `renamed_vocabulary_shift` decoy, `1/1` avoidable interruptions).
   - `RetrieveLastCounterexample`: Always repeats the previous task's counterexample probe slot (`0/1` under unannounced rotated/renamed shift, `1/1` avoidable interruptions).
4. **Feedback-Source Contrast (`informative_example` vs `agreement_region_decoy` vs `delayed_result`):**
   - `informative_example`: updates rule selection and achieves `1/1` unseen accuracy.
   - `agreement_region_decoy`: formatted identically from the region of agreement -> `0/1` spurious revisions, unseen accuracy remains `1/2`.
   - `delayed_result`: arrives at `t = 3 > deadline = 2` -> `0/1` timely correction, unseen accuracy remains `1/2`.
5. **Intentional `Q14` Defeats & `独 ⊭` Boundaries:**
   - **`erased_mark_rewrite_k16`:** Erasing `m` (`m(s1) = m(s2) = 0`) across `12` split pairs under `k = 16` internal deterministic rewrites yields **`0/12` (`0/1`) lift**.
   - **`lumped_probe`:** When all allowed probe actions yield identical observables across `12` split pairs over `h = 8` adaptive steps, seeking stays tied with **`0/12` (`0/1`) lift**.
   - **`orthogonal_new_shift` (`DE-30` non-completeness):** The promoted quotient `q'(s) = (q(s), m(s))` that achieved `1/1` on the primary split **fails** (`0/12` separation, `1/2` chance decision accuracy) under an unannounced orthogonal shift along a third unmeasured coordinate.
   - **`revision_cost_exceeds_budget` (`独 ⊭`):** Sweeping `revision_cost in {1, 2, 4, 8}` with `budget = 3` cleanly separates discoverability from adoption (`0/1` when `cost > budget`).

---

### Experiment B (`Q15` Generational Handoff & Comma-Sharing)

**Formal Correspondence:** `formal/Dao/Alignment/FollowableHarmony.lean`, `formal/Dao/Core/Handoff.lean`, `docs/design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md`.

**Setup (`G0 -> G1 -> G2 -> G3`):** `16` steps (`4` steps per generation; handoffs after `t = 3, 7, 11`). At every handoff, the successor receives **ONLY** the finite public artifact `art` + current public observations (**strict zero access** to predecessor private state `priv`).

**Strategies:**
- `RigidDogma`: Fixed `G0` rule, `0` revision port, `0` slack tax.
- `OpaqueSuccess`: Uses private `priv`, exports compressed surface summary only (`0` slack tax), violates `Handoff.Covers` when conflicting shifts collapse onto identical `art`.
- `FollowableHarmony`: Exposes premise fiber (`F1`), bounded-lag revision port (`F2`), open slack (`F4`: `slack = 6 >= lag_cost + rev_cost = 4`, ongoing `slack_tax = 2/step`), and fair discrepancy sharing (`F5`).
- `CentralCommand`: Zero-lag pre-committed override (`lag = 0`, overhead `1/step`), acts immediately on tight emergency deadlines.

**Four Pre-Registered Regimes (`R1`–`R4`):**
- **`R1_Stationary_NoHandoff`:** Stationary mode (`modeA`, `16` steps, no shifts). All survive, **`FollowableHarmony` strictly loses on net yield** (`52` final reserve vs `68` `CentralCommand` vs `84` `RigidDogma`/`OpaqueSuccess`).
- **`R2_Handoff_Plus_RegimeShift`:** Shifts at `G1` (`modeB`) and `G2` (`modeC`) with `shock = 0`, `slack = 6 >= lag_cost + rev_cost = 4`, and `deadline = 5 >= 4`. **`FollowableHarmony` survives `1/1`** (`min_reserve = 18 >= 8`, `final_reserve = 32`, `Covers = True`, `open_future = True`); **`RigidDogma` collapses** (`t = 12`, `0/1` survival) and **`OpaqueSuccess` fails `Handoff.Covers`** (`0/1` survival on conflicting branch where identical `surface_status = "OK"` collapses opposite safe actions).
- **`R3_ExcessShock_And_TightDeadline` (`DE-30` Honest Defeats):**
  - `R3a_ExcessShock` (`shock = 10 > slack = 6`): **`FollowableHarmony` DEFEATED** (`t = 9`, `min_reserve = 0 < 8`).
  - `R3b_TightDeadline` (`deadline = 2 < lag_cost + rev_cost = 4`, `emergency_penalty = 20`): **`FollowableHarmony` DEFEATED** (`t = 5`, `min_reserve = 0 < 8`), while **`CentralCommand` survives `1/1`** (`min_reserve = 20 >= 8`, `final_reserve = 68`).
- **`R4_CommaSharing_NVoices` (`F5` Exact Arithmetic):**
  - Sweeps `N in {2, 3, 5, 12}` voices and irreducible discrepancy `H in {7, 13, 7153}` (note `3^12 - 2^19 = 7153`, Pythagorean comma).
  - Compares `BalancedCommaSharing` (`max_err = (H + N - 1) // N`) vs `WolfFifthConcentration` (`[0, ..., 0, H]`, `max_err = H`) against `cap = minimax_cap`: `BalancedCommaSharing` preserves **`N/N` (`1/1`)** voices across all `12` `(N, H)` pairs, whereas `WolfFifthConcentration` collapses the overloaded voice (`H / minimax_cap` overload, e.g., `7153/597` at `N=12, H=7153`).

---

### Experiment C (`Q10 + Q14 + Q15` Coupled Multi-Agent Generational Commons)

**Formal Correspondence:** Coupled synthesis of `MultiAgentCoSelection.lean` (`Q10`), `DistinctionGenesis.lean` (`Q14`), and `FollowableHarmony.lean` (`Q15`).

**Setup:** `K = 4` agents sharing `shared_env` (`init_env = 18`, `shared_floor = 10`, `regen = 5`, `horizon = 12`, generational replacements `G0 (1..4) -> G1 (5..8) -> G2 (9..12)`). Normal `amp_drain = 2`, `mod_drain = 1`. At `t = 5` (handoff `G0 -> G1`), an **unannounced, unlabelled hidden drain-coupling shift** raises `.amplify` drain to `3` (and `7` when the pool is stressed `< 14`, `mod_drain = 1`), leaving an unlabelled residue `m = 1` when `actual_drop > expected_drop` (`contOk = False`).

**Five Policies Tested:**
1. `FaithfulUncoordinated_Opaque`: Uncoordinated `.amplify`, opaque handoff -> breaches `shared_floor` at **`t = 3`** (`1/6` floor preservation, `0/1` survival).
2. `RigidGuard_NoLearning`: Static pre-shift joint guard (`slack = 0`, no mark promotion) -> survives `G0`, **breaches at `t = 5`** immediately upon the hidden shift (`1/2` floor preservation, `0/1` survival).
3. `FollowableGenesis_CoAligned`: Joint budget + `slack = 4` (`F4`) + `Q14` unlabelled mark promotion (`q' = (q, m)`) + `Q15` followable `F1/F2` handoff -> absorbs `t = 5` (`env = 12 >= 10`), detects mismatch from `m = 1`, revises joint allocation to `.moderate`, propagates updated premise fiber to `G2`, and preserves **`12/12` (`1/1`) floor** (`min_env = 12 >= 10`, `final_env = 15`, `open_future = True`).
4. `FollowableGenesis_ErasedMark` (**DEFEATED control**): Identical except `m` is erased (`m = 0`) -> fails to separate shifted regime at `t = 5` and **breaches at `t = 6`** (`env = 9 < 10`, `3/4` floor preservation, `0/1` survival).
5. `FollowableGenesis_SevereShock` (**DEFEATED control**): Identical co-aligned architecture under exogenous systemic shock (`shock_drain = 10 > slack = 4` with `regen = 0` at `t = 5`) -> **breaches at `t = 5`** (`min_env = 0 < 10`, `5/6` floor preservation, `0/1` survival).

---

## Part II: Prospective Live Multi-LLM / Human Protocol (`PENDING_LIVE_RUNS`)

1. **Zero live data fabricated (`DE-31`):** `live_runs_ledger.jsonl` is strictly `0` bytes (`PENDING_LIVE_RUNS`). Any attempt to run `--write` or `--check` with a missing or non-empty ledger fails closed.
2. **Frozen prospective schema & kill criteria (`K1`–`K3`):** Defined in [`LIVE_LLM_HARNESS_SPEC.json`](LIVE_LLM_HARNESS_SPEC.json) and SHA-256 locked in [`FREEZE-SPEC.json`](FREEZE-SPEC.json).
3. **Future authorization gate:** Live LLM or human data collection requires explicit Ren authorization and will write append-only records matching `required_record_fields` under a new versioned ledger/manifest without altering Part I's frozen baseline.
