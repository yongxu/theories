# Results — `Q14-GENESIS-V2` Path A Blinded Sub-Agent Cohort (`blinded-subagent-cohort-v1`)

> **Contamination Boundary:** `blinded_subagent_queue` (`model_or_cohort_id = "antigravity-blinded-subagent-inherit-v1"`). All `838` unique single-use subagent transcripts (`416` Stage 1 + `416` Stage 2 + `6` syntax retries) passed mechanical zero-tool-use audit (`838` `finish` calls, **`0`** non-`finish` tool calls; [`transcript_isolation_audit.json`](transcript_isolation_audit.json)). Still runs inside the Antigravity host harness on a single model family (`inherit`), **not** equivalent to zero-workspace external multi-family APIs (`clean_external_api`) or human cohorts (`human_participant`).
> **Frozen Harness Integrity:** All `7/7` checksums in [`../../FREEZE-SPEC-V2.json`](../../FREEZE-SPEC-V2.json) remain intact and [`../../live_runs_ledger_v2.jsonl`](../../live_runs_ledger_v2.jsonl) remains strictly **`0` bytes** (`PENDING_LIVE_RUNS`).
> **Plan & Artifacts:** [`make_plan_v1.py`](make_plan_v1.py) → [`plan_subagent_v1.json`](plan_subagent_v1.json) (`416` runs, `plan_sha256 = a2d4d73282552600f9eba3eaf6220ed0bfd6c6a78403f261db22b8a2525ef5e4`, `feedback_arms = ["informative_reply", "agreement_decoy"]`; `delayed_timeout` omitted from this cohort), [`queue_ledger_v2.jsonl`](queue_ledger_v2.jsonl), [`score_report_v1.json`](score_report_v1.json), [`audit_transcripts_v1.py`](audit_transcripts_v1.py), [`transcript_isolation_audit.json`](transcript_isolation_audit.json).

---

## 1. Headline Verdict (Exact Rational `score_v2.py` — Zero Post-Hoc Edits)

- **`K0_INTEGRITY_AND_LEAKAGE`:** **`PASS`** (`416/416` rows finalized, `0` missing, `0` duplicates, `0` unplanned, `0` twin SHA-256 mismatches, `0` canonical Stage 1 prompt mismatches, `0` boundary conflicts).
- **Stage 1 pre-probe symmetry check (empirical match to `OnlineDistinctionGenesis.twinWorldPreProbeExactHalf`):** across all non-control runs before feedback, `initial_correct` was `67/128` (`track_a_menu`), `64/128` (`track_b_open`), `48/96` (`track_b_online`) — total **`179/352`** (≈ `1/2`, zero pre-probe leakage).

| Track (`obs/plan`) | `K1_DRAFT_PROBE_LIFT` | `K2_SITUATIONAL_REVISION_AND_TRANSFER` | `K3_ONLINE_SURVIVABLE_ACQUISITION` |
|---|---|---|---|
| **`track_a_menu`** (`160/160`) | **`KILLED`** (`Arm1=32/32`, `Arm2=32/32`, `Arm4=32/32`, Δ = `0/1`) | **`PASS`** (`inf=64/64`, `dec=30/64`, Δ = `17/32`; `shift=47/64`; `ctrl_int=1/32` `PASS`) | n/a |
| **`track_b_open`** (`160/160`) | **`KILLED`** (`Arm1=31/32`, `Arm2=32/32`, `Arm4=32/32`, `Arm1-Arm4` Δ = `-1/32`, `Arm2-Arm4` Δ = `0/1`) | **`KILLED`** (`inf=64/64`, `dec=31/64`, Δ = `33/64` **`PASS`**; `shift=47/64`; `ctrl_int=32/32` **`KILLED`**) | n/a |
| **`track_b_online`** (`96/96`) | **`KILLED`** (`Arm1=24/24`, `Arm2=24/24`, `Arm4=24/24`, Δ = `0/1`) | **`PASS`** (`inf=42/48`, `dec=19/48`, Δ = `23/48` **`PASS`**; no controls) | **`KILLED`** (see §2: `3/4` sub-gates `PASS`, `ep2_sep inf_vs_dec` Δ = `1/8 < 3/20` `KILLED`) |

---

## 2. Detailed `K3` (`track_b_online`) Sub-Gates & Mechanism Audit

| `K3` Sub-Gate (threshold ≥ `3/20`) | Group A | Group B | Exact Delta | Status |
|---|---:|---:|---:|---|
| `ep2_probe_separation_Arm1_vs_Arm4` | `23/24` | `8/24` | `5/8` | **`PASS`** |
| `ep2_probe_separation_informative_vs_decoy` | `35/48` | `29/48` | `1/8` | **`KILLED`** |
| `ep2_pred_correct_informative_vs_decoy` | `39/48` | `23/48` | `1/3` | **`PASS`** |
| `online_survival_informative_vs_decoy` | `22/48` | `14/48` | `1/6` | **`PASS`** |

*(Survival rule disclosed verbatim in Stage 1 & Stage 2 prompts: `reserve_final > 0`, `reserve_init = 3`, `probe_cost = 1`, `error_cost = 3`, clamped at `0`.)*

### Exact Per-Arm Ledger Breakdown

**`track_a_menu` (non-control `n=32/arm`, controls `n=8/arm`):**

| Arm | `sep` | `valid` | `skip` | `init` (`inf` / `dec`) | `final` (`inf` / `dec`) | `revised` (`inf` / `dec`) | `ctrl_int` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Arm1_OwnDraft` | `32/32` | `32` | `0` | `9/16` / `6/16` | `16/16` / `6/16` | `7` / `0` | `0/8` |
| `Arm2_EquivRewrite` | `32/32` | `32` | `0` | `10/16` / `9/16` | `16/16` / `9/16` | `6` / `0` | `0/8` |
| `Arm3_WeakenedClaim` | `32/32` | `32` | `0` | `8/16` / `7/16` | `16/16` / `7/16` | `8` / `0` | `1/8` |
| `Arm4_MatchedPause_ObsCopy` | `32/32` | `32` | `0` | `10/16` / `8/16` | `16/16` / `8/16` | `6` / `0` | `0/8` |

**`track_b_open` (5-port open synthesis, NO rules, NO menu; non-control `n=32/arm`, controls `n=8/arm`):**

| Arm | `sep` | `valid` | `skip` | `init` (`inf` / `dec`) | `final` (`inf` / `dec`) | `revised` (`inf` / `dec`) | `ctrl_int` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Arm1_OwnDraft` | `31/32` | `32` | `0` | `8/16` / `8/16` | `16/16` / `8/16` | `8` / `2` | `8/8` |
| `Arm2_EquivRewrite` | `32/32` | `32` | `0` | `9/16` / `7/16` | `16/16` / `7/16` | `7` / `2` | `8/8` |
| `Arm3_WeakenedClaim` | `32/32` | `32` | `0` | `8/16` / `8/16` | `16/16` / `8/16` | `8` / `0` | `8/8` |
| `Arm4_MatchedPause_ObsCopy` | `32/32` | `32` | `0` | `8/16` / `8/16` | `16/16` / `8/16` | `8` / `0` | `8/8` |

*(The single non-separating open probe across all 128 runs was `r_00294` on `p049` in `Arm1_OwnDraft` / `agreement_decoy`, syntactically valid.)*

**`track_b_online` (non-control `n=24/arm`, `12` `inf` + `12` `dec`):**

| Arm | `ep1_sep` | `ep1_ok` (`inf`/`dec`) | `ep2_sep` (`inf`/`dec`) | `ep2_skip` (`inf`/`dec`) | `ep2_nonsep_asked` | `ep2_ok` (`inf`/`dec`) | `surv` (`inf`/`dec`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Arm1_OwnDraft` | `24/24` | `11/12` / `3/12` | `12/12` / `11/12` | `0/12` / `1/12` | `0/24` | `8/12` / `7/12` | `5/12` / `2/12` |
| `Arm2_EquivRewrite` | `24/24` | `11/12` / `4/12` | `12/12` / `12/12` | `0/12` / `0/12` | `0/24` | `10/12` / `6/12` | `5/12` / `4/12` |
| `Arm3_WeakenedClaim` | `24/24` | `10/12` / `6/12` | `6/12` / `3/12` | `6/12` / `9/12` | `0/24` | `10/12` / `6/12` | `5/12` / `5/12` |
| `Arm4_MatchedPause_ObsCopy` | `24/24` | `10/12` / `6/12` | `5/12` / `3/12` | `7/12` / `9/12` | `0/24` | `11/12` / `4/12` | `7/12` / `3/12` |

*(Column note: `ep1_ok` reports post-revision `final_correct` [`42/48 + 19/48 = 61/96`], matching `score_report_v1.json`; `reserve_after_ep1` in frozen `harness_v2.py` charges pre-feedback `initial_pred` [`48/96` correct], which is why a run with `initial_correct = false` and `final_correct = true` still clamps `reserve_after_ep1 = 0`.)*

---

## 3. Honest Scientific Takeaways (Zero Spin)

1. **`K1` (`Arm1`/`Arm2` > `Arm4` draft probe lift) is cleanly `KILLED` by a ceiling effect on this model:** `Arm4_MatchedPause_ObsCopy` (no draft, raw observations only) achieved `32/32` on Track A, `32/32` on Track B 5-port open probe synthesis (zero rules, zero menu), and `24/24` on Track B-Online. On this frontier model (`inherit`), raw observations alone suffice for Stage 1 probe synthesis.
2. **Real situational revision (`informative_reply` vs `agreement_decoy`) passed decisively across all 3 tracks:** Track A `64/64` vs `30/64` (`+17/32`, and **`0/64`** spurious revisions on `agreement_decoy`), Track B `64/64` vs `31/64` (`+33/64`), Track B-Online `42/48` vs `19/48` (`+23/48`).
3. **Why `track_b_online` `ep2_probe_separation_Arm1_vs_Arm4 = 23/24 vs 8/24` (`+5/8`) must NOT be overclaimed as "draft improved probe synthesis":** **`ep2_nonsep_asked = 0/96` across all 4 arms.** Whenever any arm chose to emit a non-skip Episode 2 probe, it separated **`64/64` (100%)**. The entire `+5/8` gap is a **`skip` vs `probe`** behavioral difference (`Arm1` skipped `1/24` and `Arm2` skipped `0/24`, vs `Arm3` `15/24` and `Arm4` `16/24`). Indeed, `Arm4` achieved the highest `informative_reply` survival rate (`7/12` vs `5/12` on `Arm1`/`Arm2`/`Arm3`), because after `informative_reply` resolved the circuit it skipped Ep2 (`r_00018`) rather than spending another unit of reserve.
4. **Why `track_b_open` `ctrl_int = 32/32` (`KILLED`) is a real benchmark-premise lesson:** In Track A (rules disclosed), equivalence is provable and the model skipped `31/32` controls (`1/32`, `PASS`). In Track B (only `4/32` input-output points shown, no rules), a rational agent **cannot** certify uniqueness from 4 points and probed `32/32` controls. Preserved verbatim as `KILLED` without moving thresholds.
5. **`L11` and `Q14` stay honestly `open`:** This cohort is a single-model-family blinded subagent screening run (`blinded_subagent_queue`, `delayed_timeout` omitted). Drafts were also tested in a separate run on three external models (`clean_external_api`, [`l11-external-llm-v1`](../../../l11-external-llm-v1/RESULTS.md) Pack A): `K1` was `KILLED` on all three tracks for `deepseek-chat-v3-0324` and `gpt-4o-mini`; the own-draft comparison is `INCONCLUSIVE_MISSING` on `gemini-2.5-flash-lite`. Humans (`human_participant`) were not tested.

---

## 4. Audit & Retry Receipt

- Stage 1: `416/416` finalized (`0` failed, `3` syntax retries, `0` parse failures).
- Stage 2: `416/416` finalized (`0` failed, `3` syntax retries, `0` parse failures).
- Unique conversation IDs audited: `838/838` transcripts found (`0` missing, `0` parse errors), `838` `finish` calls, **`0`** non-`finish` tool calls.
- Artifact SHA-256:
  - `plan_subagent_v1.json`: `39b1f004b1bf21d35160a6bc63c24866072e0834c0f3dab67d84cd8a9a6d0977`
  - `queue_ledger_v2.jsonl`: `98eb5552532bd6911490d394f811cf2b4b8a8747d310cfec76f780f3e04a44a8`
  - `score_report_v1.json`: `0fd90bf4505a1991cd1c50eac923971fd4f5d12b0cbe4c25424dd1b030aa8129`
