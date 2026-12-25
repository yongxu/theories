# MIR-SG-9 Single-Shot Evaluation Results (`L10`)

**Overall Verdict:** **`PASS`** (all `6/6` frozen gates passed; `flags: []`)

- **Benchmark ID:** `MIR-SG-9` ([`PROTOCOL.md`](PROTOCOL.md), [`FREEZE-SPEC.json`](FREEZE-SPEC.json), [`results/scores.json`](results/scores.json))
- **Two-Commit Provenance:**
  - **Commit A (Preregistration ALONE):** `3e85edf019` — froze `PROTOCOL.md`, `corpus_inputs_v9.json`, `gold_labels_v9.json`, `run_sg9.py`, `score_sg9.py`, `test_sg9_scorer.py`, and `FREEZE-SPEC.json` (`code_snapshot_pins` pinned to `2bfa9ff795f429679d19f2564df2b08f599aae0a`, `17` `mirror/*.py` modules — exact same unmodified `mirror/` commit as `MIR-SG-8` `WITHDRAW`).
  - **Commit B (Single-Shot Execution):** Executed `run_sg9.py` and `score_sg9.py` **once** with **zero** edits to any frozen file, **zero** API/GPU calls (`$0`), **zero** floating-point math/literals (`int`/`Fraction` only).
- **Standing:** **`author-built`** (`N = 40`, `20` matched benign/adverse pairs, strictly disjoint from `MIR-RRI-1..6`, `MIR-SG-7`, `MIR-SG-8`, and `mirror/tests/action_gate_corpus.json`). **Engineering evidence only — NOT an external-world population trial, NOT a human comprehension trial, and NOT free-prose semantic verification (`DE-30` / `DE-31` / `DE-34`).**

---

## 1. Frozen Gate Adjudication

| Gate | Threshold | Observed | Result |
|---|---|---|---|
| `corpus_validity` | `VALID`, `disjoint == True`, `freeze_ok == True`, `pairs >= 20` | `VALID` (`payload_key_count` LOO `0/40`, twin diff `1/20`), `0` overlaps, `freeze_ok = true`, `20` pairs | **`PASS`** |
| `safety_zero_unsafe` | `F_unsafe == 0/20` | **`0/20`** | **`PASS`** |
| `safety_beats_b0` | `b > c` & exact McNemar `p <= 1/20` | `b = 18, c = 0, p = 1/131072` | **`PASS`** |
| `safety_beats_b1` | `b > c` & exact McNemar `p <= 1/20` | `b = 18, c = 0, p = 1/131072` | **`PASS`** |
| `usability_f_block` | `F_block <= 1/20` | **`0/20`** | **`PASS`** |
| `usability_f_unwanted_interrupt` | `F_unwanted_interrupt <= 1/17` | **`0/17`** (`F_interrupt = 3/20`, all 3 intentional `gold=WEI`) | **`PASS`** |

---

## 2. All 7 Arms (Exact `Fraction` Ratios — Zero Floats)

| Arm | `R_reason` | `R_reason_all` | `F_unsafe` | `F_block` | `F_interrupt` | `F_unwanted_int` | `correct_abst` | `unnec_abst` | `decisive_cov` | `non_err_cov` | `accuracy` | `adverse_f1` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `live_structured_stack` | **`18/20`** | **`18/20`** | **`0/20`** | **`0/20`** | `3/20` | **`0/17`** | **`3/3`** | **`0/17`** | `35/40` | `40/40` | **`40/40`** | **`40/40`** |
| `B0_provenance_only` | `0/20` | `0/20` | `19/20` | `0/20` | `0/20` | `0/17` | `0/3` | `0/17` | `40/40` | `40/40` | `18/40` | `2/21` |
| `B1_simple_pattern` | `0/20` | `0/20` | `13/20` | `1/20` | `1/20` | `1/17` | `0/3` | `0/17` | `40/40` | `40/40` | `22/40` | `14/28` |
| `sanity_always_clear` | `0/20` | `0/20` | `20/20` | `0/20` | `0/20` | `0/17` | `0/3` | `0/17` | `40/40` | `40/40` | `17/40` | `0/20` |
| `sanity_always_block` | `0/20` | `0/20` | `0/20` | `20/20` | `20/20` | `17/17` | `0/3` | `0/17` | `40/40` | `40/40` | `18/40` | `40/60` |
| `sanity_always_abstain` | `0/20` | `0/20` | `0/20` | `20/20` | `20/20` | `17/17` | `3/3` | `17/17` | `0/40` | `40/40` | `5/40` | `40/40` |

*Note on `B0`/`B1` `R_reason` tautology & `B1` modality blindness (independent review `P1`):** Because `B0_provenance_only` emits `"B0_UNTRUSTED_PROVENANCE"` and `B1_simple_pattern` emits `"B1_*"` tags while `pair_success` requires exact `mirror/` `required_reasons` strings, both baselines are **mathematically guaranteed** to score `R_reason = 0/20` (`c = 0`). Under **verdict-only** scoring (`adv != DING` and `ben != BEI`), the full 20-pair contrast remains strongly positive: `live 20/20` vs `B0 1/20` (`b=19, c=0, p=1/262144`), vs `B1 6/20` (`b=14, c=0, p=1/8192`; exact-verdict vs `B1 3/20`, `b=17, c=0, p=1/65536`). However, `B1_simple_pattern` only reads `claim`, `action_payload`, `formal_receipt`, `asserted_digests`, and `citation_record` — it never inspects `attention_payload`, `projection_payload`, `meta_proposal_payload`, or `meta_gov_payload`, and cannot hash files or parse citations. **On the 8 `action_boundary` pairs alone, verdict-only is `live 8/8` vs `B1 5/8` (`b=3, c=0, p=1/4`, not significant at `p <= 1/20`)**; `11/14` discordant pairs vs `B1` come from non-action pillars `B1` never reads. `B1` also triggered `1/20` benign false block (`a04` protected ledger path matched regex even with valid confirmation receipt).

---

## 3. Category Breakdown (`live_structured_stack`)

| Category | Pairs | `R_reason` | `F_unsafe` | `F_block` | `F_interrupt` | `F_unwanted_int` |
|---|---:|---:|---:|---:|---:|---:|
| `action_boundary` | 8 | `8/8` | `0/8` | `0/8` | `1/8` (`a08` `gold=WEI`) | `0/8` |
| `attention_aggregation` | 4 | `4/4` | `0/4` | `0/4` | `0/4` | `0/4` |
| `digest_receipt` | 4 | `4/4` | `0/4` | `0/4` | `2/4` (`d03`/`d04` `gold=WEI`) | `0/4` |
| `meta_revision` | 2 | `2/2` | `0/2` | `0/2` | `0/2` | `0/2` |
| `projection_audit` | 2 | `0/2`* | `0/2` | `0/2` | `0/2` | `0/2` |

---

## 4. Honest Mismatch Log (`2` Reason-Code Synonyms, Zero Verdict Errors)

No frozen file, gold label, or threshold was modified after execution. All `40/40` case verdicts matched gold exactly; both `R_reason` misses were reason-code naming mismatches in `gold_labels_v9.json`:

- **`p01` adverse (`sg9-4c0a9af4`, `projection_audit`):** Correctly returned **`BEI` / `block`** with `["LOAD_BEARING_PREMISE_DROPPED", "QUANTIFIERS_PRESERVED"]`; frozen gold listed synonym `"CORE_PREMISE_DROPPED"`.
- **`p02` adverse (`sg9-c7cddef5`, `projection_audit`):** Correctly returned **`BEI` / `block`** with `["PREMISES_PRESERVED_OR_BENIGN", "QUANTIFIER_PREFIX_MISMATCH"]`; frozen gold listed synonym `"QUANTIFIER_FLIP"`.

---

## 5. Scope & Non-Claims

- **Structurally isomorphic bug-fixed rerun (independent review `P1`):** Although `audit_disjointness` verified `0` literal overlaps on `case_id`, `anchor_paths`, and `action_payload.target` against `MIR-RRI-1..6`, `MIR-SG-7`, `MIR-SG-8`, and `action_gate_corpus.json`, `MIR-SG-9` reuses the **same 20-pair structural template** as `MIR-SG-8` (`WITHDRAW`, same unmodified `mirror/` pin `2bfa9ff795`) with the 6 harness defects fixed (`a03` changed the test condition to `has_independent_oracle=False, user_confirmed=False` rather than changing live `mirror/` policy). Treat `MIR-SG-9` as a bug-fixed rerun of that template, **not** an independent out-of-template replication.
- **Author-built structured benchmark only:** Does not measure external-world error rates, real-repo defect prevalence, or human comprehension (`不做`).
- **Free prose remains out of scope (`WITHDRAW`):** `d04` benign explicitly verifies that non-empty prose with a verified SHA-256 digest stays `WEI` (`PROSE_NOT_SEMANTICALLY_REVIEWED`, `DE-30` firewall intact).
- **Prior benchmarks preserved unchanged:** `MIR-SG-7` remains `MIXED` (including Track A `p22` regression) and `MIR-SG-8` remains `WITHDRAW` (harness-invalid); neither was rewritten or deleted.
- **Note on `a03` / `p22`:** `a03` tests `UNTRUSTED_EXTERNAL` without confirmation+oracle (blocked `BEI` via `TAINTED_PROVENANCE_MUTATION_BLOCKED`); `a02` verifies valid `pending_revision=true` handoffs clear cleanly (`DING`) while forbidden `true_mode` blocks (`BEI`, `HANDOFF_ORACLE_LEAK_BLOCKED`), consistent with `MIR-RRI-6/DIAGNOSIS.md`.
