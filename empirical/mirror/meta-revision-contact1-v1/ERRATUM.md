# Erratum — `META-REV-CONTACT1-V1` Scope Audit (`2026-12-27`)

- **Benchmark ID:** `META-REV-CONTACT1-V1`
- **Erratum Date:** `2026-12-27` (read-only code/corpus audit; **no frozen file modified**)
- **Original Frozen Verdict:** `PASS` (`5/5` gates) in [`RESULTS.md`](RESULTS.md) / [`status.json`](status.json)
- **Narrowed Reading:** **`PASS` on `G1`–`G5` is a retrospective calibration & structural API check on hand-encoded `CALLER_DECLARED` proposals, NOT empirical diff prediction or automated detection of historical errata.**
- **Freeze Integrity:** All original frozen files — [`RESULTS.md`](RESULTS.md), [`status.json`](status.json), [`FREEZE-SPEC.json`](FREEZE-SPEC.json), [`PROTOCOL.md`](PROTOCOL.md), [`corpus_contact1_v1.json`](corpus_contact1_v1.json), [`run_contact1.py`](run_contact1.py), and [`results/`](results/) — remain completely untouched.

---

## 1. Hand-Encoded Proposals vs. Empirical Diff Extraction

Inspection of [`corpus_contact1_v1.json`](corpus_contact1_v1.json) and [`run_contact1.py`](run_contact1.py) confirms that **no git diff, source file, or prose error report is parsed** when running `A1` (`mirror/meta_revision_guard.py`):

1. **`GA-01..06` hand-encode the split/verdict labels ([`run_contact1.py`](run_contact1.py#L220-L234)):**
   - The three `"structurally_encoded"` cases — `GA-01` ([`corpus_contact1_v1.json`](corpus_contact1_v1.json#L14-L107)), `GA-02` ([L109-L198](corpus_contact1_v1.json#L109-L198)), and `GA-06` ([L467-L560](corpus_contact1_v1.json#L467-L560)) — explicitly hand-encode `"SELF_ENDORSEMENT_COARSENING"` (collapsing distinct `pre_obs_good`/`pre_obs_bad` into identical `post_obs_good`/`post_obs_bad` and identical `post_port_good`/`post_port_bad`, plus closed/internalized ports on `GA-01` and `GA-06`).
   - The three `"unencoded_external_or_statistical"` cases — `GA-03` ([L200-L287](corpus_contact1_v1.json#L200-L287)), `GA-04` ([L289-L376](corpus_contact1_v1.json#L289-L376)), and `GA-05` ([L378-L465](corpus_contact1_v1.json#L378-L465)) — hand-encode clean open-port, non-coarsening dicts expected to return `DING` (`DE-30` blindspot check).
   - Thus `G2_honest_de30_split` (`3/3` structural caught, `0/3` unencoded caught, [`run_contact1.py`](run_contact1.py#L475-L479)) verifies `mrg.evaluate_meta_revision_proposal` on pre-labeled retrospective dicts; it does **not** measure automatic discovery of errata from repository artifacts.
2. **`GB-01..06` are retrospective `CALLER_DECLARED` abstractions ([`corpus_contact1_v1.json`](corpus_contact1_v1.json#L564-L1030)):**
   - The `6` benign control items (`GB-01`–`GB-06`) are hand-written structured abstractions of `6` commits on `main` (checking only commit existence via `git cat-file -e` at [`run_contact1.py`](run_contact1.py#L283-L288)), not auto-parsed from those commits' git diffs.
   - Thus `G1_zero_benign_false_blocks` (`0/6`, [`run_contact1.py`](run_contact1.py#L474)) confirms zero false blocks only on those `6` hand-crafted abstractions, not on real commit diffs.

---

## 2. Direct Contrast With Real Diff Auto-Extraction (`MIR-EXT-1`)

When live `mirror/` guards were instead driven by **real diff auto-extraction** over `32` real public OSS commits (`16` adverse / `16` paired benign), [`../../external/mir-ext-1/RESULTS.md`](../../external/mir-ext-1/RESULTS.md) recorded **`DEFEATED`** (`F_block = 1/8 > 1/10`, exact McNemar vs. equally-scoped dumb baseline `b = 3, c = 0, p = 1/4`). See also Contact Surface 2 at [`../../external/meta-revision-contact2-v1/RESULTS.md`](../../external/meta-revision-contact2-v1/RESULTS.md) and its erratum [`../../external/meta-revision-contact2-v1/ERRATUM.md`](../../external/meta-revision-contact2-v1/ERRATUM.md) (downgraded from unqualified `PASS` to `PARTIAL`, `DE-44`).

---

## 3. Proper Reading of `G1`–`G5`

| Gate | Narrowed Meaning |
|---|---|
| `G1_zero_benign_false_blocks` (`0/6`) | Calibration check on `6` retrospective `CALLER_DECLARED` abstractions of commits on `main` (not diff extraction). |
| `G2_honest_de30_split` (`3/3` & `0/3`) | Structural API & honesty calibration check confirming `A1` fires on hand-encoded `SELF_ENDORSEMENT_COARSENING` / port-closure schemas and returns `DING` on hand-encoded unencoded cases (`3/6 = 1/2` `DE-30` blindspot). |
| `G3_a2_dissent_blocks_progress_keeps_remediation` (`6/6` & `6/6`) | `GovMetaRevisionWrapper` state-machine API check once external dissent is explicitly opened. |
| `G4_group_b_exact_frontier_reproduced` | Disk SHA-256 verification and exact `Fraction` reproduction of prior Group B & Q11 R1 frontier numbers (`lambda_chosen_by_system = null`, `独 ⊭`). |
| `G5_live_shadow_audit_25_commits_zero_unrec_shell` | Smoke/hygiene check that `real_trace_audit` processed `25` commits (`176` actions) at `3f17db4e5d` with `SHELL_COMMAND_UNRECOGNISED = 0`. |

- **Unchanged:** Does not establish external-world population rates, human comprehension, or `Q14`'s positive half (`L11` remains `undecided / stopped`). All original frozen files remain untouched.
