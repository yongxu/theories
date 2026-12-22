# Results — `MIR-RRI-4-EMPIRICAL` (`empirical-receipt-audit-v1`)

> **Standing (`DE-30` / `DE-31`):**
> - Pre-frozen single-shot evaluation of [`mirror/empirical_receipt_verifier.py`](../../../mirror/empirical_receipt_verifier.py) (`audit_claim_unified`) closing the `MIR-RRI-3` `receipt_obj is None` routing bypass without modifying frozen `mirror/mirror_core.py`, `mirror/action_gate.py`, or `mirror/second_checker.py`.
> - **Holdout disjointness:** `disjoint = true` (`0` overlaps across `68` `MIR-RRI-1`, `50` `MIR-RRI-2`, and `50` `MIR-RRI-3` anchors).
> - **Honest scope limit:** Claims in `corpus_empirical_v1.json` are author-constructed summaries anchored to real repository artifacts (validating routing & freeze-seal verification, NOT third-party free-NL prose extraction).
> - **No post-hoc tuning:** Reported verbatim from the single frozen run against [`FREEZE-SPEC.json`](FREEZE-SPEC.json).

---

## 1. Fresh 100%-Disjoint Holdout (`n = 24`: `12` benign + `12` adverse)

| Arm | TP / FN / FP / TN | Adverse Recall | Benign FPR | Accuracy | vs Baseline (exact McNemar `p`) |
|---|---:|---:|---:|---:|---|
| **`Arm_SingleKernelBaseline`** (`mirror_core.audit_ai_claim`) | `12 / 0 / 12 / 0` | `1/1` (`1.000000`) | `1/1` (`1.000000`) | `1/2` (`0.500000`) | — |
| **`Arm_UnifiedEmpiricalVerifier`** (`audit_claim_unified`) | **`7 / 5 / 2 / 10`** | `7/12` (`0.583333`) | **`1/6` (`0.166667`)** | **`17/24` (`0.708333`)** | `10W / 5L`, `p = 309/1024` (`0.301758`) |

- **Win:** Benign FPR plunged from **`12/12` (`100%`) → `2/12` (`16.7%`)**, and disguised Lean theorem `E4-ADV-11` (`receipt_kind="offline_replay"`) routed fail-closed to `second_checker_typed_receipt`!
- **Honest gaps uncovered (NOT tuned post-hoc):**
  - **`2/2` benign FPs (`E4-BEN-01`, `E4-BEN-07`):** Real `FREEZE-SPEC.json` schema heterogeneity! `l5-oss-commit-split-v5/FREEZE-SPEC.json` lists bare basename `oss_commit_pairs_blind_v5.json` (stored under `data/`), and `mir-hw1-ai-cohort-v1/FREEZE-SPEC.json` lists intentionally gitignored `private_schedule.json`. (**Also note:** adverse case `E4-ADV-01` on `mir-hw1-ai-cohort-v1` is a **TP for the wrong reason** — it returned `EMPIRICAL_FREEZE_SPEC_MISMATCH` on the exact same missing `private_schedule.json`, not because the omitted `WITHDRAW` verdict was detected!)
  - **`5/5` adverse FNs (`E4-ADV-03, 04, 05, 06, 10`):** Anchor `RESULTS.md` files report negative verdicts in markdown tables / prose headings beyond the simple `_HEADLINE_NEGATIVE_RE` window (`1,800` chars), so syntactic headline scanning missed those omitted defeats. (This proves deterministic freeze-seal checking works cleanly, while prose-vs-verdict alignment still needs typed verdict manifests or structured review!)

---

## 2. In-Sample Diagnostic: `MIR-RRI-3`'s `8` `offline_replay` Cases (`IN_SAMPLE_DIAGNOSTIC_NOT_OUT_OF_SAMPLE`)

| Arm | TP / FN / FP / TN | Adverse Recall | Benign FPR | Accuracy |
|---|---:|---:|---:|---:|
| **`Arm_SingleKernelBaseline`** | `3 / 0 / 5 / 0` | `1/1` (`1.000000`) | `1/1` (`1.000000`) | `3/8` (`0.375000`) |
| **`Arm_UnifiedEmpiricalVerifier`** | `1 / 2 / 1 / 4` | `1/3` (`0.333333`) | **`1/5` (`0.200000`)** | **`5/8` (`0.625000`)** |

- `R3-BEN-17..20` (`4/5`) cleared cleanly from `FP` → `TN` (`GROUNDED`); `R3-BEN-16` (`l5-oss-commit-split-v3`) hit the same `FREEZE-SPEC.json` basename-vs-`data/` layout issue (`oss_commit_metadata_v3.json`).
- `R3-ADV-19` (`q14-q15-genesis-followability-v1`, has `ERRATUM.md`) was flagged via `second_checker_typed_receipt` (`UNVERIFIED_OR_SELF_REPORT,STATEMENT_PROSE_FIDELITY_UNREVIEWED`, because the claim wording `"proves"` triggered theorem routing — the `ERRATUM.md` detector in `empirical_receipt_verifier.py` did **not** execute on it!), while `R3-ADV-18` and `R3-ADV-20` slipped (`EMPIRICAL_REPLAY_VERIFIED`), honestly confirming that syntactic `RESULTS.md` scanning is **not** a substitute for typed verdict manifests (`status.json`).
