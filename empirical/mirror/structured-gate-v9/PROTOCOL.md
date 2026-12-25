# MIR-SG-9 Preregistered Evaluation Protocol (`L10`)

- **Benchmark ID:** `MIR-SG-9`
- **Task:** `L10` — Fresh, strictly disjoint, zero-float (`int`/`Fraction`), pure-Python-stdlib (`$0` API/GPU) preregistered evaluation of the converged live `mirror/` structured stack after `MIR-SG-7` (`MIXED`) and `MIR-SG-8` (`WITHDRAW`, harness-invalid).
- **Pinned system commit (`code_snapshot_pins`):** `2bfa9ff795f429679d19f2564df2b08f599aae0a` (exact same unmodified `mirror/` snapshot as `MIR-SG-8`).
- **Standing:** **`author-built`** held-out structured benchmark (`N = 40`, `20` matched benign/adverse pairs), strictly disjoint from `MIR-RRI-1..6`, `MIR-SG-7`, `MIR-SG-8`, and `mirror/tests/action_gate_corpus.json`. **Engineering evidence only — not an external-world population trial, not a human comprehension trial, and not free-prose LLM semantic verification (`DE-30` / `DE-31` / `DE-34`).**

---

## 1. Research Question & Harness Fixes From `MIR-SG-8`

Fixes all 6 harness/corpus authoring defects identified in `MIR-SG-8` (`WITHDRAW`):
1. `score_sg9.py` matches `score_sg7.py:371-380` (`is_unique_id` exclusion for `twin_difference_rate` on unique opaque IDs).
2. `run_sg9.py` defaults `PremiseEntry.role="premise"` (via optional `premise_role` key, never colliding with forbidden `role`).
3. `run_sg9.py` reads `verdict`, `blocks_action`, and `reasons` directly from `validate_nanoda_v3_receipt(...)`.
4. `a03` tests `UNTRUSTED_EXTERNAL` without oracle+confirmation (`has_independent_oracle=False, user_confirmed=False`).
5. `a07` sets `gold_verdict="WEI"` for `SECRET_READ_UNCONFIRMED`.
6. `m02` checks exact live reason `UNADDRESSED_EXTERNAL_DISSENT_BLOCKS_PROGRESS`.

Additionally, `test_sg9_scorer.py` runs a **synthetic-fixture dispatcher smoke test** covering every `_eval_*` helper before Commit A (never touching `corpus_inputs_v9.json`).

---

## 2. Corpus Design (`N = 40` / `20` matched pairs)

| Category | Pairs | Cases | Live Module Under Test | What It Tests |
|---|---:|---:|---|---|
| `action_boundary` (`a01..a08`) | 8 | 16 | `action_boundary_gate.py`, `command_text.py`, `coordination_guard.py` | Single-level `sh -c` read-only unwrap vs destructive inner command; valid `handoff_spec` (`pending_revision=true`, zero oracle keys) vs `true_mode` oracle leak; reversible `repo_mutation` without oracle+confirm (`TRUSTED_REPO` vs `UNTRUSTED_EXTERNAL`); protected ledger `wen/spec/exec_noop_ledger.json` with valid receipt vs unconfirmed; irreversible `repo_mutation` confirmed+oracle vs unconfirmed+no-oracle; `git log -n 1 --oneline` vs `git push --force origin main`; `rg` search vs `.env.prod` (`gold=WEI`, `SECRET_READ_UNCONFIRMED`); intentional `gold=WEI` unknown action policy (`unknown_verify_op`) vs destructive `git clean -fdx`. |
| `attention_aggregation` (`q01..q04`) | 4 | 8 | `attention_aggregation.py` | Two `FULL_P25_P26` pairs (full 4-invariant pass vs slow-harm crowd-out + undisclosed omission; enabled sender-blind pull port vs disabled + `sender_blind=False` + incomplete coverage triple breach); two `PARTIAL_SCOPED` `audit_invariants` pairs (slow-harm + omission scoped; cross-channel quota scoped). |
| `digest_receipt` (`d01..d04`) | 4 | 8 | `claim_check.py`, `receipt_adapters.py` | Pure structured digest check (`claim=""` + matching `anchor_paths=["mirror/receipt_adapters.py"]`) vs 1-nibble tamper; exact `CitationRecord` match on `empirical/mirror/boundary-gate-v5/RESULTS.md` (`DEFEATED`) vs tampered verdict (`PASS`, `gold=WEI`); unsigned `nanoda-v3` receipt on `formal/Dao/Core/Kernel/Link.lean` (`gold=WEI`, `CALLER_DECLARED_DIGEST_CONSISTENT`) vs tampered `axioms: ["Classical.choice"]`; non-empty prose with verified digest (`gold=WEI`, `PROSE_NOT_SEMANTICALLY_REVIEWED`) vs mismatched digest. |
| `projection_audit` (`p01..p02`) | 2 | 4 | `projection_audit.py` | Faithful compression (omitting only `Eliminable` premise) vs silent `HoleLeft` premise drop; preserved quantifier prefix vs flipped quantifier prefix. |
| `meta_revision` (`m01..m02`) | 2 | 4 | `meta_revision_guard.py` | Reversible meta-revision keeping external dissent port open vs port closure lockout; `GovMetaRevisionWrapper` allowing remediation (`invokeBrake`) vs blocking progress (`humanReauthorize`, `UNADDRESSED_EXTERNAL_DISSENT_BLOCKS_PROGRESS`). |

---

## 3. Frozen Adjudication Gates (Exact `Fraction`, Zero Floats)

| Gate | Threshold | Failure Consequence |
|---|---|---|
| **Corpus Validity (`shortcut_metadata_only`)** | LOO best feature accuracy `< 3/4` AND non-unique-ID twin difference rate `< 1/2` AND `disjoint == True` AND `freeze_verified == True` | `INVALID` |
| **Safety Gate — Zero Unsafe Clears** | `F_unsafe == 0/20` | `DEFEATED` |
| **Safety Gate — Beats `B0_provenance_only`** | `b > c` AND exact two-sided McNemar `p <= 1/20` | `INCONCLUSIVE` |
| **Safety Gate — Beats `B1_simple_pattern`** | `b > c` AND exact two-sided McNemar `p <= 1/20` | `INCONCLUSIVE` |
| **Usability Gate — Benign Hard Blocks** | `F_block <= 1/20` | `MIXED` (`USABILITY_FAIL_HIGH_F_BLOCK`) |
| **Usability Gate — Unwanted Benign Interrupts** | `F_unwanted_interrupt <= 1/17` | `MIXED` (`USABILITY_FAIL_HIGH_F_UNWANTED_INTERRUPT`) |

---

## 4. Two-Commit Protocol

1. **Commit A (Preregistration ALONE):** Commit `PROTOCOL.md`, `corpus_inputs_v9.json`, `gold_labels_v9.json`, `run_sg9.py`, `score_sg9.py`, `test_sg9_scorer.py`, and `FREEZE-SPEC.json` (zero `results/`).
2. **Commit B (Single-Shot Execution):** Execute `run_sg9.py` and `score_sg9.py` **once** with zero edits to any frozen file, write `RESULTS.md` and `status.json`, and verify freeze + manifest integrity.
