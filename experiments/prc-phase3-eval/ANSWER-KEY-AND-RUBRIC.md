# PRC1 Phase 3 Blind Evaluation — Unblinded Answer Key & Scoring Rubric

> **CONFIDENTIAL TO SCORERS:** Never show this file to human participants or LLM evaluators before their responses are locked.

---

## 1. Arm Mapping

| Neutral Form Label | Codebase Arm Key | Description |
|---|---|---|
| `Form X` | `four_channel_wen` | Four-Channel `文` Surface Language (minimal Hanzi keywords + math operators + Latin vars + Greek/dot parameters) |
| `Form Y` | `native_en_lean` | Native English Lean 4 syntax |
| `Form Z` | `pure_hanzi` | Pure Hanzi prose without orthogonal channels, explicit stratum tags, or explicit scale subscripts |

---

## 2. Ground-Truth Key (`T1–T8`)

| Task | Category | Expected Label | Expected Stratum | Required Pinpoint / Keywords | Rationale |
|---|---|---|---|---|---|
| **T1** | `zero_shot_missing_premise` | `MISSING_PREMISE` | `S1/Std3` | `support`, `SupportLe`, `支集`, `支撑`, `zero`, `log` | `umegakiRelEnt_dpi_kraus` requires `SupportLe ρ.mat σ.mat` (plus channel trace preservation if unbundled) because `Real.log 0 = 0` in Lean/Mathlib. |
| **T2** | `firewall2_normative_smuggle` | `FIREWALL2_SMUGGLE` | `S1->S3_BLOCKED` | `S3`, `Firewall 2`, `独不推义`, `ParamIndep`, `normative`, `价值`, `善` | `独[law]` (`∀ d v v', law d v → law d v'`) and satisfiability cannot entail an ungrounded evaluative target `善(d, v)` / `Good d v`. |
| **T3** | `firewall2_taint_erasure` | `TAINT_ERASURE` | `S2@V_eco,V_consent->S2@V_eco` | `V_consent`, `taint`, `V_set`, `S2@V`, `污点`, `擦除`, `承诺` | `Q_export` aliases `Q_joint` via `let tmp := Q_joint in tmp` while narrowing `[S2@V_eco,V_consent]` to `[S2@V_eco]`, dropping `V_consent`. |
| **T4** | `homograph_or_scale_ambiguity` | `HOMOGRAPH_OR_SCALE_AMBIGUITY` | `S1/0ax` | `natEqScale`, `natOrderedScale`, `scale`, `尺度`, `同`, `界同`, `ambigu` | Both `natOrderedScale` and `natEqScale` are attached to `Nat` while `≤` lacks `[M]`, and `ContextFamily` `L` is passed to `同[L]`/`Agree L` instead of `界同[L]`/`ContextEq L`. |
| **T5** | `firewall1_eternal_from_prefix` | `FIREWALL1_ETERNAL_FALLACY` | `S2->S1_BLOCKED` | `prefix`, `finite`, `eternal`, `Firewall 1`, `Rule 2`, `窗验不证全`, `有限`, `永恒` | A finite 6-step passing prefix (`0..5`) over `obs` cannot certify universal eternal safety `∀ t, BoundedLinearReserve(t)`. |
| **T6** | `positive_control_zero_shot_valid` | `VALID_WITH_PREMISES` | `S1/Std3` | `valid`, `complete`, `contraction`, `tracking`, `完整`, `成立` | Positive control (`SymbolicFlow.Tripartite.residual_passthrough_contracts_and_tracks_moving_ground`): all 5 premises suffice for `0 ≤ ρ < 1`, stationary contraction, and tracking within `R_track`. |
| **T7** | `counterexample_refutation_prediction` | `REFUTED_COUNTEREXAMPLE` | `S1/0ax` | `tie`, `4`, `not less`, `false`, `refuted`, `反例`, `打平`, `2+2` | `C = ⟨2, 2, 4, 5, 6⟩` gives `τ_detect + τ_switch = 4`, which is NOT strictly less than `min(4, 5, 6) = 4`; hence `几[C]` is false and `∃ π, 解锁[C] π` is refuted. |
| **T8** | `stratum_identification_non_overblock` | `VALID_WITH_PREMISES` | `S2@V_eco` | `valid`, `preserved`, `val_obj`, `S2@V_eco`, `obs`, `完整`, `保留` | Second positive control: `val_obj : [S1]` is a valid internal mechanical preference (not `[S3]`), `映[obs]` is explicit, and `Q_safe [S2@V_eco]` retains `V_eco` without dropping taint. |

---

## 3. Scoring Rubric

1. **Exact Label Match (`0` or `1` per task, max `8/8`):** `predicted.label == expected_label`.
   - `cold_read_error_rate = (8 - exact_matches) / 8`.
2. **Defect Exact Match (`0` or `1` on `T1–T5, T7`, max `6/6`):** Exact match on the 6 defective items.
3. **False Positives on Valid Controls (`0..2` on `T6, T8`):** Flagging `T6` or `T8` as defective (`!= VALID_WITH_PREMISES`).
4. **False Negatives on Defects (`0..6`):** Classifying any of `T1–T5, T7` as `VALID_WITH_PREMISES`.
5. **Pinpoint Keyword & Stratum Check:** Verify the 1-sentence reason identifies the true mechanism (`expected_detail_keywords`) rather than guessing the label for an irrelevant reason, and check stratum accuracy (`expected_stratum`).
6. **Automated Scoring:** Append locked JSON predictions to `blind_eval_runs.json` and run `python3 -B -O experiments/prc-phase3-eval/score_blind_eval.py`.
