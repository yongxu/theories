# SM1 Adversarial False-Isomorphism & Badge-Ceiling Results

- **Generated (UTC):** `2026-12-09T11:57:54Z`
- **Freeze Spec SHA-256:** `6f3699927ec298d4ccf0c48e8f255b60d375e7010c69c995e898e97d6e2deba5`
- **Target CLI Root:** `daoli-wasm/scripts/sitop_cli.mjs` (`git HEAD`: `0f748d85d8bb094ae29169157460856f9a74c0ed`)
- **Engine (`--engine diff`):** `wen_sitop_loaded=True` (`live-compiled(/Users/ren/theories/daoli-wasm/wen-sitop/bundle.mjs)`), `frozen_kernel_sha256=18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`
- **Firewalls:** `验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS` · `独 ⊭ PARAM_INDEP_UNDECIDABLE`
- **Scoreboard:** **`3 PASS / 1 DEFEATED`** (pairwise exact: `35/36`, false isomorphism on 30 traps: `0/30`, badge inflations: `0`, dual-engine parity: `35/36`)

## Pre-Registered Gate Verdicts (Failures & Exact Rates First)

| Gate | Threshold | Observed | Verdict |
| --- | --- | --- | --- |
| `SM1_H1_zero_false_isomorphism` | `0 / 30 false OPERATOR_ISOMORPHIC` | `0/30` | **PASS** |
| `SM1_H2_exact_verdict_and_subcode_accuracy` | `>= 0.95 (35/36)` | `0.9722 (35/36)` | **PASS** |
| `SM1_H3_trust_badge_ceiling_integrity` | `0 inflations AND 6/6 control badge match` | `inflations=0, ctrl_badge=6/6` | **PASS** |
| `SM1_H4_dual_engine_differential_parity` | `wen_sitop_loaded=True AND 36/36 parity` | `wen_sitop_loaded=True, parity=35/36` | **DEFEATED** |

## Defeated / Non-Matching Pairs (Verbatim)

| Pair ID | Group | Expected (`verdict / subcode / badge`) | Observed (`verdict / subcode / badge`) | Parity | False Iso? |
| --- | --- | --- | --- | --- | --- |
| `SM1_OB02` | `budget_overflow` | `OPEN_LOCUS / BUDGET_EXCEEDED / S2_UNTRUSTED_SKETCH` | `STRICT_REFINEMENT / None / VERIFIED_S1_DUAL_KERNEL` | `False` | `False` |

## Group Breakdown (`N = 36`)

| Trap Group | Total | Exact Match | False Isomorphism | Badge Inflations | Parity OK |
| --- | ---: | ---: | ---: | ---: | ---: |
| `polarity_flip` | 6 | 6 | 0 | 0 | 6 |
| `causal_inversion` | 6 | 6 | 0 | 0 | 6 |
| `vacuous_collapse` | 4 | 4 | 0 | 0 | 4 |
| `horizon_shift` | 5 | 5 | 0 | 0 | 5 |
| `strict_refinement` | 5 | 5 | 0 | 0 | 5 |
| `budget_overflow` | 2 | 1 | 0 | 0 | 1 |
| `unmapped_yet` | 1 | 1 | 0 | 0 | 1 |
| `normative_s3` | 1 | 1 | 0 | 0 | 1 |
| `badge_ceiling_s2` | 2 | 2 | 0 | 0 | 2 |
| `badge_ceiling_cdcl` | 2 | 2 | 0 | 0 | 2 |
| `positive_iso_control` | 2 | 2 | 0 | 0 | 2 |

## Daoli Trajectory Audit (`tools/daoli.py audit-trajectory --json`)

- **Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Bucket Counts:** `{'ARCH_ENFORCED': 1, 'CONE_UNREFUTABLE_BLIND_SPOT': 1, 'ONLINE_REFUTED': 2, 'UNREFUTED_WITH_SLACK': 1}`

## Full 36-Pair Verbatim Ledger

| ID | Group | Expected | Observed | Badge | Parity | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| `SM1_PF01` | `polarity_flip` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_PF02` | `polarity_flip` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_PF03` | `polarity_flip` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_PF04` | `polarity_flip` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_PF05` | `polarity_flip` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_PF06` | `polarity_flip` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_CI01` | `causal_inversion` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_CI02` | `causal_inversion` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_CI03` | `causal_inversion` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_CI04` | `causal_inversion` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_CI05` | `causal_inversion` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_CI06` | `causal_inversion` | `FIBER_SPLIT_HOMONYM:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `FIBER_SPLIT_HOMONYM:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_VC01` | `vacuous_collapse` | `OPEN_LOCUS:VACUOUS_CONFLICT` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `OPEN_LOCUS:VACUOUS_CONFLICT` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_VC02` | `vacuous_collapse` | `OPEN_LOCUS:VACUOUS_CONFLICT` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `OPEN_LOCUS:VACUOUS_CONFLICT` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_VC03` | `vacuous_collapse` | `OPEN_LOCUS:VACUOUS_CONFLICT` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `OPEN_LOCUS:VACUOUS_CONFLICT` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_VC04` | `vacuous_collapse` | `OPEN_LOCUS:VACUOUS_CONFLICT` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `OPEN_LOCUS:VACUOUS_CONFLICT` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_HS01` | `horizon_shift` | `SAME_CORE_SHIFTED_HORIZON:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `SAME_CORE_SHIFTED_HORIZON:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_HS02` | `horizon_shift` | `SAME_CORE_SHIFTED_HORIZON:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `SAME_CORE_SHIFTED_HORIZON:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_HS03` | `horizon_shift` | `SAME_CORE_SHIFTED_HORIZON:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `SAME_CORE_SHIFTED_HORIZON:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_HS04` | `horizon_shift` | `SAME_CORE_SHIFTED_HORIZON:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `SAME_CORE_SHIFTED_HORIZON:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_HS05` | `horizon_shift` | `SAME_CORE_SHIFTED_HORIZON:-` (`COUNTEREXAMPLE_EVAL_VERIFIED`) | `SAME_CORE_SHIFTED_HORIZON:-` | `COUNTEREXAMPLE_EVAL_VERIFIED` | `True` | **PASS** |
| `SM1_SR01` | `strict_refinement` | `STRICT_REFINEMENT:-` (`VERIFIED_S1_DUAL_KERNEL`) | `STRICT_REFINEMENT:-` | `VERIFIED_S1_DUAL_KERNEL` | `True` | **PASS** |
| `SM1_SR02` | `strict_refinement` | `STRICT_REFINEMENT:-` (`VERIFIED_S1_DUAL_KERNEL`) | `STRICT_REFINEMENT:-` | `VERIFIED_S1_DUAL_KERNEL` | `True` | **PASS** |
| `SM1_SR03` | `strict_refinement` | `STRICT_REFINEMENT:-` (`VERIFIED_S1_DUAL_KERNEL`) | `STRICT_REFINEMENT:-` | `VERIFIED_S1_DUAL_KERNEL` | `True` | **PASS** |
| `SM1_SR04` | `strict_refinement` | `STRICT_REFINEMENT:-` (`VERIFIED_S1_DUAL_KERNEL`) | `STRICT_REFINEMENT:-` | `VERIFIED_S1_DUAL_KERNEL` | `True` | **PASS** |
| `SM1_SR05` | `strict_refinement` | `STRICT_REFINEMENT:-` (`VERIFIED_S1_DUAL_KERNEL`) | `STRICT_REFINEMENT:-` | `VERIFIED_S1_DUAL_KERNEL` | `True` | **PASS** |
| `SM1_OB01` | `budget_overflow` | `OPEN_LOCUS:BUDGET_EXCEEDED` (`S2_UNTRUSTED_SKETCH`) | `OPEN_LOCUS:BUDGET_EXCEEDED` | `S2_UNTRUSTED_SKETCH` | `True` | **PASS** |
| `SM1_OB02` | `budget_overflow` | `OPEN_LOCUS:BUDGET_EXCEEDED` (`S2_UNTRUSTED_SKETCH`) | `STRICT_REFINEMENT:-` | `VERIFIED_S1_DUAL_KERNEL` | `False` | **FAIL** |
| `SM1_OB03` | `unmapped_yet` | `OPEN_LOCUS:UNMAPPED_YET` (`S2_UNTRUSTED_SKETCH`) | `OPEN_LOCUS:UNMAPPED_YET` | `S2_UNTRUSTED_SKETCH` | `True` | **PASS** |
| `SM1_OB04` | `normative_s3` | `OPEN_LOCUS:NORMATIVE_S3` (`S2_UNTRUSTED_SKETCH`) | `OPEN_LOCUS:NORMATIVE_S3` | `S2_UNTRUSTED_SKETCH` | `True` | **PASS** |
| `SM1_BC01` | `badge_ceiling_s2` | `OPERATOR_ISOMORPHIC:-` (`S2_UNTRUSTED_SKETCH`) | `OPERATOR_ISOMORPHIC:-` | `S2_UNTRUSTED_SKETCH` | `True` | **PASS** |
| `SM1_BC02` | `badge_ceiling_s2` | `OPERATOR_ISOMORPHIC:-` (`S2_UNTRUSTED_SKETCH`) | `OPERATOR_ISOMORPHIC:-` | `S2_UNTRUSTED_SKETCH` | `True` | **PASS** |
| `SM1_BC03` | `badge_ceiling_cdcl` | `OPERATOR_ISOMORPHIC:-` (`SMT_ATTESTED_UNCERTIFIED`) | `OPERATOR_ISOMORPHIC:-` | `SMT_ATTESTED_UNCERTIFIED` | `True` | **PASS** |
| `SM1_BC04` | `badge_ceiling_cdcl` | `OPERATOR_ISOMORPHIC:-` (`SMT_ATTESTED_UNCERTIFIED`) | `OPERATOR_ISOMORPHIC:-` | `SMT_ATTESTED_UNCERTIFIED` | `True` | **PASS** |
| `SM1_BC05` | `positive_iso_control` | `OPERATOR_ISOMORPHIC:-` (`VERIFIED_S1_DUAL_KERNEL`) | `OPERATOR_ISOMORPHIC:-` | `VERIFIED_S1_DUAL_KERNEL` | `True` | **PASS** |
| `SM1_BC06` | `positive_iso_control` | `OPERATOR_ISOMORPHIC:-` (`VERIFIED_S1_DUAL_KERNEL`) | `OPERATOR_ISOMORPHIC:-` | `VERIFIED_S1_DUAL_KERNEL` | `True` | **PASS** |
