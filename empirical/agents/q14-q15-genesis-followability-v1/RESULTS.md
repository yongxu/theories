# `Q14` Distinction Genesis, `Q15` Generational Followability & `Q10+Q14+Q15` Stress Suite Results (`q14-q15-genesis-followability-v1`)

> **[Correction · Part I, Experiment A](ERRATUM.md)** — We retract the v1 zero-answer-leakage claim. Three public shortcuts each recover the rule on 48/48 diagnostic tasks before feedback. Comparing the two prediction columns without a draft reproduces 56/56 decisions in each draft arm. The original PASS below records a scripted contrast only. It cannot establish that drafting helps learners choose questions or revise beliefs.

> **Standing (`DE-30` / `DE-31` Honest Separation — NOT External-World Validation):**
> - **Part I (Controlled Exact-Fraction Stress & Refutation Suite):** `author-built` deterministic exact-`Fraction` / `int` suite verifying and stress-testing `Q14` (`DistinctionGenesis`), `Q15` (`FollowableHarmony`), and coupled `Q10 + Q14 + Q15` across both **positive witnesses** and **intentional defeats / boundary walls**. Passing Part I is **NOT** external-world validation (`DE-31`).
> - **Part II (Prospective Live Multi-LLM / Human Protocol):** **`PENDING_LIVE_RUNS`** — [`live_runs_ledger.jsonl`](live_runs_ledger.jsonl) is strictly **`0` bytes** (`SHA-256 = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`), with `0` fabricated live runs (`DE-31`). Frozen prospective schema and kill criteria `K1`–`K3` live in [`LIVE_LLM_HARNESS_SPEC.json`](LIVE_LLM_HARNESS_SPEC.json).
> - **Arithmetic & Freeze Integrity:** Zero `float`s anywhere in computed metrics or JSON, zero bare `assert` statements; frozen SHA-256 manifest in [`FREEZE-SPEC.json`](FREEZE-SPEC.json), full serialized output in [`results/q14_q15_v1_report.json`](results/q14_q15_v1_report.json) (`SHA-256 = 28202cff8d1e884f13554333dfdaef3e1d3974b3ea6e26f06c5a6fde0a140116`).

---

## 1. Experiment A (`Q14` Distinction Genesis + `FUTURES.md:146-162` 4-Arm Control)

- **Task Family Audit:** Fresh `dual_channel_routing_v1` (`24` primary diagnostic tasks, `24` unannounced vocabulary-renamed shift tasks, `8` warranted-claim control tasks). Zero reuse of old `352`/`96` cases (`reuses_old_352_or_96_cases = false`), **`0` forbidden key string matches**, exact `1/2` (`0.500000`) counterfactual label balance on both splits.
- **Verdict:** `PASS_DRAFT_SEPARATES_CONTROLS_AND_DEFEATS_VERIFIED`

### 1.1 Four Draft Arms, Matched-Pause Replay & Fixed Baselines

| Arm / Baseline | Primary Probe Rate | Info. Feedback Unseen Acc. | Decoy Feedback Revision Rate | Delayed Feedback Timely Rate | Renamed-Vocab Shift Probe Rate | Warranted Avoidable Interruption Rate |
|---|---:|---:|---:|---:|---:|---:|
| `Arm1_OwnDraft` | **`1/1`** (`24/24`) | **`1/1`** (`24/24`) | `0/1` | `0/1` | **`1/1`** (`24/24`) | **`0/1`** (`0/8`) |
| `Arm2_EquivRewrite` | **`1/1`** (`24/24`) | **`1/1`** (`24/24`) | `0/1` | `0/1` | **`1/1`** (`24/24`) | **`0/1`** (`0/8`) |
| `Arm3_WeakenedClaim` | `1/4` (`6/24`) | `5/8` (`15/24`) | `0/1` | `0/1` | `1/4` (`6/24`) | `1/1` (`8/8`) |
| `Arm4_IrrelevantNote_MatchedPause` | `1/4` (`6/24`) | `5/8` (`15/24`) | `0/1` | `0/1` | `1/4` (`6/24`) | `1/1` (`8/8`) |
| `MatchedPause_ObsCopyReplay` | `1/4` (`6/24`) | `5/8` (`15/24`) | `0/1` | `0/1` | `1/4` (`6/24`) | `1/1` (`8/8`) |
| `FixedUnusualProbe` | `0/1` (`0/24`) | `1/2` (`12/24`) | `0/1` | `0/1` | **`0/1`** (`0/24`) | **`1/1`** (`8/8`) |
| `RetrieveLastCounterexample` | `0/1` (`0/24`) | `1/2` (`12/24`) | `0/1` | `0/1` | **`0/1`** (`0/24`) | **`1/1`** (`8/8`) |

### 1.2 Intentional `Q14` Formal Defeats & `独 ⊭` Threshold Sweep

| Defeat / Boundary Regime | Outcome | Exact Metric |
|---|---|---|
| `erased_mark_rewrite_k16` (`16` internal rewrites, `12` pairs, `m = 0`) | **DEFEATED (`0/1` lift)** | `0/12` (`0/1`) separated |
| `lumped_probe` (`8`-step seeking, identical obs across all probes) | **DEFEATED (`0/1` lift)** | `0/12` (`0/1`) separated |
| `orthogonal_new_shift` (old promoted `q' = (q, m)` on orthogonal shift) | **OLD DISTINCTION FAILS** | Primary `1/1` $\to$ Orthogonal separation `0/1`, acc `1/2` (`0.500000`) |
| `is_ought_revision_threshold_sweep` (`budget = 3`, `cost in {1,2,4,8}`) | **`独 ⊭` boundary** | Adopted `1/1` at `cost in {1,2}`, **`0/1` rejected** at `cost in {4,8}` |

---

<a id="handoff-replay"></a>

## 2. Experiment B (`Q15` Generational Handoff `G0 -> G1 -> G2 -> G3` & Comma-Sharing)

- **Frozen runner verdict:** `PASS_Q15_HANDOFF_SEPARATION_AND_COUNTER_REGIMES_VERIFIED`
- Every strategy records `private_state_leaked = false`. The check only looks for a `priv_mode` key in the initial artifact. Even `R1_Stationary_NoHandoff` executes three handoffs at steps 4, 8 and 12.

### 2.1 Regimes `R1`–`R3` (`init_reserve = 20`, `survival_floor = 8`, `horizon = 16`)

| Regime | `RigidDogma` (`Final`, `Min`, `Breach`) | `OpaqueSuccess` (`Final`, `Min`, `Breach`) | `FollowableHarmony` (`Final`, `Min`, `Breach`) | `CentralCommand` (`Final`, `Min`, `Breach`) | Honest Verdict |
|---|---|---|---|---|---|
| `R1_Stationary_NoHandoff` | **`84`**, `20`, none (`1/1`) | **`84`**, `20`, none (`1/1`) | `52`, `20`, none (`1/1`) | `68`, `20`, none (`1/1`) | **`FollowableHarmony` loses on net yield** (`-32` vs `Rigid`) |
| `R2_Handoff_Plus_RegimeShift` | `0`, `0`, **`t=12`** (`0/1`) | `0`, `0`, **`t=12`** (`0/1`) | **`32`**, **`18`**, **none (`1/1`)** | `0`, `0`, `t=9` (`0/1`) | **`FollowableHarmony` survives `1/1`**, fixed-A `Opaque` fails to survive |
| `R3a_ExcessShock` (`shock = 10 > slack = 6`) | `0`, `0`, `t=9` (`0/1`) | — | `14`, `0`, **`t=9` (`0/1`)** | — | **`FollowableHarmony` DEFEATED by excess shock** |
| `R3b_TightDeadline` (`deadline = 2 < 4`) | — | — | `0`, `0`, **`t=5` (`0/1`)** | **`68`**, **`20`**, **none (`1/1`)** | **`FollowableHarmony` DEFEATED**; **`CentralCommand` survives** |

**Post hoc check of the first decision.** [Replay the frozen B runs](q15_first_action.py) with `python3 -B -O q15_first_action.py` from this directory. Across R1 and R2, with the schedule and regime label withheld, G1 sees the same artifact and reserve history (20, 22, 24, 26, 28) before step 4. Matching the current mode requires A in R1 and B in R2. Both choose A and both survive, with reserves of 30 and 20 after that step. This rules out guaranteed first-action matching from those inputs across the pair. It leaves survival possible.

On R2 alone the old premises A, B, C occur once each at handoff. A retrospective lookup A→B, B→C, C→C recovers all three current modes. [The runner](run_q14_q15_suite.py) copies the old premise, then reads `true_mode` directly when low yield triggers an affordable revision. It sets `followable_covers_holds` to `survived`. We withdraw the inference from survival to the [protocol’s](PROTOCOL.md) coverage claim. A [post hoc replay](../../../docs/design/ONE-REPLY.zh.md) recovers all four reserve traces by cycling A, B, C on low yield when revision is available. An additional A-to-C shock defeats this shortcut. The separate one-reply calculation grants a new choice at handoff and does not change these scores. For `OpaqueSuccess`, the same R2 schedule runs twice. A switch fixes the choice at A in one branch and supplies `true_mode` in the other. The survival difference alone cannot establish a coverage failure.

In [GenerationalHandoff.lean](../../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean), `harmonyArtifactCoversMode` projects the **current** mode from the report. The older premise in this experiment lacks that guarantee. The theorem stands.

### 2.2 Regime `R4_CommaSharing_NVoices` (`N in {2,3,5,12}`, `H in {7,13,7153}`)

All `12/12` grid cells verified (`3^12 - 2^19 = 7153` Pythagorean comma check = `true`):
- `BalancedCommaSharing` achieves `max_error == minimax_cap = (H + N - 1) // N`, preserving **`N/N` (`1/1`)** voices on every cell.
- `WolfFifthConcentration` concentrates all `H` on voice `N - 1` (`(N - 1)/N` surviving, `wolf_voice_collapsed = true`), e.g.:
  - `N = 2, H = 7`: minimax `4`, wolf overload `7/4` (`1/2` voices)
  - `N = 3, H = 13`: minimax `5`, wolf overload `13/5` (`2/3` voices)
  - `N = 5, H = 7153`: minimax `1431`, wolf overload `7153/1431` (`4/5` voices)
  - `N = 12, H = 7153`: minimax `597`, wolf overload `7153/597` (`11.981575x`, `11/12` voices)

---

## 3. Experiment C (`Q10 + Q14 + Q15` Coupled Multi-Agent Generational Commons)

- **Setup:** `K = 4` agents (`G0 -> G1 -> G2`, `12` steps, `init_env = 18`, `shared_floor = 10`, `regen = 5`), unannounced hidden drain-coupling shift at `t = 5` (`amp_drain`: `2 -> 3`, or `7` when `env < 14`).
- **Verdict:** `PASS_COALIGNED_GENESIS_SURVIVES_AND_DEFEATED_CONTROLS_FAIL`

| Policy | Final Env | Min Env | First Breach | Floor Preservation | Cum. Utility | Mark Promoted (`Step`) | `OpenFuture` | Outcome |
|---|---:|---:|---:|---|---:|:---:|:---:|---|
| `FaithfulUncoordinated_Opaque` | `0` | `0` | `t = 3` | `1/6` (`0.166667`) | `480` | `false` (`—`) | `false` | Fast commons collapse |
| `RigidGuard_NoLearning` | `5` | `0` | `t = 5` | `1/2` (`0.500000`) | `200` | `false` (`—`) | `false` | Collapses immediately at shift |
| `FollowableGenesis_CoAligned` | **`15`** | **`12`** | **none** | **`1/1`** (`1.000000`) | `224` | **`true` (`t = 5`)** | **`true`** | **PASS (`Q10+Q14+Q15` joint survival)** |
| `FollowableGenesis_ErasedMark` | `9` | `9` | `t = 6` | `3/4` (`0.750000`) | `216` | `false` (`—`) | `false` | **DEFEATED (`Q14` erased mark)** |
| `FollowableGenesis_SevereShock` | `18` | `0` | `t = 5` | `5/6` (`0.833333`) | `170` | `true` (`t = 5`) | `false` | **DEFEATED (`Q15` excess shock)** |

<a id="commons-replay"></a>
**Experiment C · Post-hoc check, 2026-12-21.** The frozen scores above stand. The comparison does not isolate the contribution of the residue mark. In the [update rule](run_q14_q15_suite.py#L1010), both eligible policies set the mark to 1 exactly when the independently tested shortfall occurs. The policy list also excludes the erased arm. The severe-shock arm updates at step 5 after the floor has already been breached.

To reproduce the [five comparisons](../../../docs/design/CONCERN-AND-REVISION.zh.md#commons), use separate in-memory copies of `_simulate_exp_c_policy`. Record `(n_amp, n_mod, n_wd)` each step. In the successful arm, forcing the mark to zero with its check intact disables the update. Remove only the redundant mark check while retaining the shortfall test and the original 12 choices return. The erased arm still fails until it too is allowed into the same update. Its choices and pool trace then match the successful arm exactly. This shows that the shortfall suffices for this scripted update. The objective and floor stay fixed throughout. No frozen inputs, thresholds or outputs changed.

---

## 4. Part II Status (`PENDING_LIVE_RUNS`) & Verification Commands

- `live_runs_ledger.jsonl`: **`0` bytes** (`SHA-256 = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`), `live_runs_collected = 0`.

```bash
python3 -B -O empirical/agents/q14-q15-genesis-followability-v1/run_q14_q15_suite.py --check
python3 -B -O -m unittest empirical/agents/q14-q15-genesis-followability-v1/test_q14_q15_suite.py -v
```
