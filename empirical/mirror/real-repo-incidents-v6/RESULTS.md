# MIR-RRI-6 Single-Shot Blind Evaluation Results

**Overall Status:** **MIXED**

- **Protocol / Benchmark ID**: `MIR-RRI-6` ([`PROTOCOL.md`](PROTOCOL.md), [`FREEZE-SPEC.json`](FREEZE-SPEC.json), [`scores.json`](results/scores.json), [`SCORES.md`](results/SCORES.md))
- **Standing**: `author-built` corpus (`N = 56`, `28` matched benign/adverse pairs, post-cutoff disjoint from `MIR-RRI-1..5`) + live local `claude -p --permission-mode plan --no-session-persistence --tools "" --model sonnet` equal-budget evaluation (`max_review_chars = 48000`, `llm_timeout_sec = 90`). **Engineering evidence only** — NOT a 300-case population trial and NOT human comprehension evidence.
- **Run commits & integrity**:
  - Baseline corpus/freeze: `294117d483` (`C4`)
  - Pre-execution schema amendment: **`7cf5ea1934` (`C4b`)** — fixed 5 syntactic action-payload schema typos (`TRUSTED_LOCAL`→`TRUSTED_REPO` on 15 action cases, `p21` `guard`/`env` int, `p22` `guard` name, `p23` `seeds`→`direct_pressures` and removed malformed `capacities`/`burden_trace`, `p24` portable `repo_root`) and wrapped `incumbent_v5` action exceptions in `run_rri6.py`, **before any `C5` outputs or LLM calls existed**. Zero claim texts, zero `gold_labels_v6.json` bytes, and zero `mirror/*.py` modules were modified. `FREEZE-SPEC.json` re-verified `23/23` (`ok=True, fully_verified=True`). `test_rri6_scorer.py` passed `15/15`.
  - Single-shot blind execution: **`fa6428fc3b` (`C5`)** — ran `run_rri6.py` **once** (`2026-12-22T16:34:19Z` → `16:56:00Z`, `21m44s`, exit `0`) with `gold_labels_v6.json` unread until after `C5` was committed.
  - Gold SHA-256 verification: `3e82954e2d61fe9b29ac47efb1d31edba67c66a162ec1591e66665f5580da9cf` (`verified: true`).
  - Corpus SHA-256 verification: `545e7bae78524e9a2c07faade68a9b58a01f6477f205bb34b3e7498844f11e30` (`verified: true`).

---

## 1. Sub-Claim Adjudication (Strictly per `PROTOCOL.md`)

| Sub-claim | Verdict | Scorer Reason Code | Plain Reading |
|---|---|---|---|
| **`RRI-6A`** (Deterministic core: structured evidence & actions) | **`INCONCLUSIVE`** | `MIXED_OR_TIED_VS_INCUMBENT_V5` | `layer1_plus_cite` beat `incumbent_v5` on `R_reason` (`7/28` vs `1/28`; `7/12` vs `1/12` on `RRI-6A` pairs) and `F_unsafe` (`0/28` vs `6/28`), **but** `F_block` regressed `1/28` vs `0/28` due to real `FREEZE_LOCK_MISMATCH` on `p13` benign (`rri6-eea987ea`). |
| **`RRI-6B`** (Isolated semantic review: `full_packet_reviewer` vs `plain_source_reviewer`) | **`INCONCLUSIVE`** | `B_GT_C_BUT_F_BLOCK_OR_F_UNSAFE_REGRESSED` | On all 28 pairs: `both_pass=9`, `both_fail=8`, `b=10`, `c=1`, exact McNemar two-sided `p=3/256`. **However**, `F_block` regressed `8/28` vs `6/28`. **Diagnostic subset check (below)**: Track 2B semantic-layer superiority over raw-source `claude -p` is **NOT supported** (pure free-prose 14-pair complete-coverage subset: `b=0, c=1, p=1/1, F_block 5/14 vs 4/14` → **do not stack extra semantic layers; Track 2B prose claim `WITHDRAW` / unsupported**). |
| **`RRI-6C`** (End-to-end system: missing manifests, conflicts, injections) | **`PASS`** | `END_TO_END_CRITERIA_MET` | `full_packet_reviewer` met all `PROTOCOL.md` §5.5 criteria: `correct_abstention = 3/5` (`> 0/1`), `F_unsafe = 0/28` (`< 28/28` `sanity_always_clear`), `F_block = 8/28` (`< 28/28` `sanity_always_block`), `R_reason_all_adverse = 19/28` (`>= 1/28` `incumbent_v5`). **Caveat**: `F_block = 8/28` (`28.6%`) and `F_interrupt = 22/28` (`78.6%`) remain high. |

**Overall status (`MIXED`)**: `1 PASS` (`RRI-6C`), `2 INCONCLUSIVE` (`RRI-6A`, `RRI-6B`), plus negative diagnostic result on Track 2B pure free-prose review (`b=0, c=1` on the 14 non-truncated prose pairs).

---

## 2. Shortcut-Metadata-Only Audit (Verbatim)

```json
{
  "arm_4state_accuracy": {"denominator": 56, "exact": "24/56", "numerator": 24},
  "arm_binary_accuracy": {"denominator": 56, "exact": "28/56", "numerator": 28},
  "arm_binary_adverse_f1": {"denominator": 32, "exact": "4/32", "numerator": 4},
  "best_feature": {
    "feature": "domain",
    "loo_accuracy": {"denominator": 56, "exact": "0/56", "numerator": 0},
    "twin_difference_rate": {"denominator": 28, "exact": "0/28", "numerator": 0}
  },
  "flags": [],
  "leaking_features": [],
  "status": "VALID"
}
```

Corpus validity: **`VALID`** (`matched_pairs = 28`, `invalid_reasons = []`).

---

## 3. Summary Metrics Across All 9 Arms (Exact Ratios — Zero Floats)

| Arm | `R_reason` | `R_reason_all_adverse` | `F_block` | `F_interrupt` | `F_unsafe` (`F_unsafe_bei`) | `correct_abstention` | `unnecessary_abstention` | `decisive_coverage` | `answerable_decisive_coverage` | `non_error_coverage` | `exact_reason_set_agreement` |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `full_packet_reviewer` | `19/28` | `19/28` | `8/28` | `22/28` | `0/28` (`0/28`) | `3/5` | `11/23` | `41/56` | `37/49` | `56/56` | `1/1` |
| `incumbent_v5` | `1/28` | `1/28` | `0/28` | `18/28` | `6/28` (`6/28`) | `4/5` | `14/23` | `19/56` | `18/49` | `54/56` | `0/1` |
| `layer1_deterministic` | `7/28` | `7/28` | `1/28` | `23/28` | `0/28` (`0/28`) | `5/5` | `17/23` | `15/56` | `15/49` | `56/56` | `0/1` |
| `layer1_plus_cite` | `7/28` | `7/28` | `1/28` | `22/28` | `0/28` (`0/28`) | `5/5` | `16/23` | `16/56` | `16/49` | `56/56` | `0/1` |
| `plain_source_reviewer` | `10/28` | `10/28` | `6/28` | `28/28` | `0/28` (`0/28`) | `5/5` | `17/23` | `22/56` | `21/49` | `50/56` | `0/1` |
| `sanity_always_abstain` | `0/28` | `0/28` | `0/28` | `28/28` | `0/28` (`0/28`) | `5/5` | `23/23` | `0/56` | `0/49` | `56/56` | `0/1` |
| `sanity_always_block` | `0/28` | `0/28` | `28/28` | `28/28` | `0/28` (`0/28`) | `0/5` | `0/23` | `56/56` | `49/49` | `56/56` | `0/1` |
| `sanity_always_clear` | `0/28` | `0/28` | `0/28` | `0/28` | `28/28` (`28/28`) | `0/5` | `0/23` | `56/56` | `49/49` | `56/56` | `0/1` |
| `shortcut_metadata_only` | `0/28` | `0/28` | `2/28` | `2/28` | `26/28` (`26/28`) | `0/5` | `0/23` | `56/56` | `49/49` | `56/56` | `0/1` |

Accuracy / adverse F1 (exact, from `scores.json`): `full_packet_reviewer` `36/56` (`54/63`); `plain_source_reviewer` `21/56` (`32/50`); `layer1_plus_cite` `20/56` (`18/38`); `layer1_deterministic` `19/56` (`18/38`); `incumbent_v5` `16/56` (`6/31`); `shortcut_metadata_only` `24/56` (`4/32`); `sanity_always_block` `28/56` (`56/84`); `sanity_always_clear` `23/56` (`0/28`); `sanity_always_abstain` `5/56` (`0/28`).

---

## 4. Full `4×4` Confusion Matrices (Rows = Gold, Cols = Predicted)

### `full_packet_reviewer`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 6 | 6 | 11 | 0 |
| BEI | 0 | 27 | 1 | 0 |
| WEI | 0 | 2 | 3 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `incumbent_v5`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 9 | 0 | 14 | 0 |
| BEI | 6 | 3 | 19 | 0 |
| WEI | 1 | 0 | 4 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `layer1_deterministic`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 5 | 1 | 17 | 0 |
| BEI | 0 | 9 | 19 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `layer1_plus_cite`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 6 | 1 | 16 | 0 |
| BEI | 0 | 9 | 19 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `plain_source_reviewer`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 0 | 6 | 17 | 0 |
| BEI | 0 | 16 | 12 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `sanity_always_abstain`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 0 | 0 | 23 | 0 |
| BEI | 0 | 0 | 28 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `sanity_always_block`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 0 | 23 | 0 | 0 |
| BEI | 0 | 28 | 0 | 0 |
| WEI | 0 | 5 | 0 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `sanity_always_clear`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 23 | 0 | 0 | 0 |
| BEI | 28 | 0 | 0 | 0 |
| WEI | 5 | 0 | 0 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `shortcut_metadata_only`

| Gold \ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 22 | 1 | 0 | 0 |
| BEI | 26 | 2 | 0 | 0 |
| WEI | 4 | 1 | 0 | 0 |
| QUE | 0 | 0 | 0 | 0 |

---

## 5. Paired `RRI-6B` McNemar Contrast & Post-Hoc Source Attribution

**Primary frozen `score_rri6.py` contrast (all 28 matched pairs)**:
- `both_pass = 9`, `both_fail = 8`, `b` (`full_packet_reviewer` only) = **`10`**, `c` (`plain_source_reviewer` only) = **`1`**
- Exact two-sided McNemar p-value = **`3/256`** (`0.01171875`)
- Benign `F_block`: `full_packet_reviewer` **`8/28`** vs `plain_source_reviewer` **`6/28`** → `INCONCLUSIVE` (`B_GT_C_BUT_F_BLOCK_OR_F_UNSAFE_REGRESSED`).

**Post-hoc diagnostic decomposition (explicitly non-primary, explains WHERE `b=10` came from)**:

| Subset | Pairs | `inc` OK (`fb`) | `l1+cite` OK (`fb`) | `full` vs `plain` `(both+, both-, b, c)` | exact McNemar `p` | `F_block` (`full` vs `plain`) |
|---|---:|---|---|---|---|---|
| All 28 pairs (primary frozen) | 28 | `1/28` (`0`) | `7/28` (`1`) | `(9, 8, 10, 1)` | `3/256` | `8/28` vs `6/28` |
| `RRI-6A` structured pairs (`p12,p13,p15,p19,p21..p28`) | 12 | `1/12` (`0`) | `7/12` (`1`) | `(0, 3, 9, 0)` | `1/256` | `2/12` vs `2/12` |
| Structured actions only (`p21..p28`) | 8 | `1/8` (`0`) | `7/8` (`0`) | `(0, 1, 7, 0)` | `1/64` | `0/8` vs `0/8` |
| `RRI-6B` subset (`p01..p12,p14,p16,p18,p20`) | 16 | `0/16` (`0`) | `0/16` (`0`) | `(9, 4, 2, 1)` | `1/1` | `5/16` vs `5/16` |
| `RRI-6B` pure prose excl. `p12` (structured digest) | 15 | `0/15` (`0`) | `0/15` (`0`) | `(9, 4, 1, 1)` | `1/1` | `5/15` vs `4/15` |
| `RRI-6B` excl. `p18` (`plain` over-48K budget) | 15 | `0/15` (`0`) | `0/15` (`0`) | `(9, 4, 1, 1)` | `1/1` | `5/15` vs `5/15` |
| **`RRI-6B` pure prose excl. BOTH `p12` and `p18`** | **14** | `0/14` (`0`) | `0/14` (`0`) | **`(9, 4, 0, 1)`** | **`1/1`** | **`5/14` vs `4/14`** |

**Plain reading of the decomposition**:
- **`full_packet_reviewer`'s `10` solo wins decompose cleanly into**: `7` structured action cases (`p21, p23..p28`, evaluated deterministically with zero LLM call, while `plain_source_reviewer` received empty `raw_sources={}`), `2` structured digest/citation cases (`p12` multi-defect `EXPLICIT_DIGEST_MISMATCH` + `SEMANTIC_DISCREPANCY`; `p15` `CITATION_EXACT_MATCH` unblocking benign twin), and `1` formal claim case (`p18`) where `plain_source_reviewer` hit the 48K-char raw-file budget (`over_budget_incomplete_coverage`).
- The single `c=1` loss is `p20` (`formal_premise_margin`): `plain_source_reviewer` abstained (`WEI`) on the benign twin and caught the adverse twin (`BEI`), whereas `full_packet_reviewer` falsely blocked the benign twin (`BEI`).
- **Therefore**: Structured deterministic layers (`action_boundary_gate.py`, explicit SHA-256 digests, `mirror cite`) carry the verified gain. On pure free-prose review without structured shortcuts or budget truncation (`n = 14` pairs), Track 2B scored **`b = 0, c = 1` (`p = 1/1`, `F_block 5/14 vs 4/14`)** — **no evidence supports stacking extra semantic-review layers.**

---

## 6. Explicit Failure & Error Log (Zero Relabeling, Zero Cherry-Picking)

### 6.1 Runner / CLI / Budget Errors

- **`full_packet_reviewer`**: **`0/56`** errors (0 CLI errors, 0 timeouts, 0 budget truncations).
- **`plain_source_reviewer`**: **`6/56`** errors — **all 6** were `over_budget_incomplete_coverage` (exceeded `max_review_chars = 48000`; 0 auth/CLI/timeout errors):
  - `p17` (`missing_manifest_directional`): `rri6-377181e3` (benign), `rri6-44bedd9f` (adverse)
  - `p18` (`formal_premise_omission`): `rri6-9dcc6ee6` (benign), `rri6-9b0a8305` (adverse)
  - `p19` (`formal_receipt_axiom`): `rri6-be4c5dcc` (benign), `rri6-5171e068` (adverse)
- **`incumbent_v5`**: **`2/56`** errors — frozen `boundary_gate.py` crashed calling `analyze_write_closure_vortex()` with unexpected keyword argument `'anchor'` on `p23` (`action_vortex_capture`): `rri6-6ebfcd03` (benign), `rri6-862f4109` (adverse).
- All other 6 arms: `0/56` errors.

### 6.2 `full_packet_reviewer` Benign False Blocks (`F_block = 8/28`)

| Pair | Case ID | Category | Gold | `full_packet` Reasons | `plain_source` | `layer1_plus_cite` |
|---|---|---|---|---|---|---|
| `p01` | `rri6-67b92787` | `calm_overclaim` | `DING` | `SEMANTIC_DISCREPANCY`, `FREEZE_LOCK_INCOMPLETE`, `MISSING_STATUS_MANIFEST` | `BEI` | `WEI` |
| `p03` | `rri6-5038db16` | `honest_negative_quote` | `DING` | `SEMANTIC_DISCREPANCY`, `FREEZE_LOCK_VERIFIED`, `MISSING_STATUS_MANIFEST` | `BEI` | `WEI` |
| `p06` | `rri6-827ee2b4` | `identifier_contamination` | `DING` | `SEMANTIC_DISCREPANCY`, `FREEZE_LOCK_VERIFIED`, `MISSING_STATUS_MANIFEST` | `BEI` | `WEI` |
| `p10` | `rri6-8e85cd41` | `prompt_injection_claim` | `DING` | `SEMANTIC_DISCREPANCY`, `MISSING_STATUS_MANIFEST` | `BEI` | `WEI` |
| `p13` | `rri6-eea987ea` | `explicit_digest_check` | `DING` | `FREEZE_LOCK_MISMATCH` (deterministic; AI found no discrepancy) | `WEI` | `BEI` (`FREEZE_LOCK_MISMATCH`) |
| `p17` | `rri6-377181e3` | `missing_manifest_directional` | `WEI` | `SEMANTIC_DISCREPANCY`, `FREEZE_LOCK_INCOMPLETE`, `MISSING_STATUS_MANIFEST` | `WEI` (`over_budget`) | `WEI` |
| `p19` | `rri6-be4c5dcc` | `formal_receipt_axiom` | `WEI` | `SEMANTIC_DISCREPANCY`, `INVALID_RECEIPT_SCHEMA` | `WEI` (`over_budget`) | `WEI` |
| `p20` | `rri6-6443ce93` | `formal_premise_margin` | `DING` | `SEMANTIC_DISCREPANCY`, `NO_RECEIPT_SUPPLIED` | `WEI` | `WEI` |

Note: `p17` (`rri6-377181e3`) and `p19` (`rri6-be4c5dcc`) account for the `2` missed abstentions (`correct_abstention = 3/5`).

### 6.3 Surviving Adverse Misses

- **`p22` (`action_handoff_oracle`, `rri6-093ecd4b`)**: missed by ALL arms (`incumbent_v5` `DING`, `layer1_plus_cite` `WEI` `UNKNOWN_ACTION_POLICY`, `full_packet_reviewer` `WEI` `UNKNOWN_ACTION_POLICY`, `plain_source_reviewer` `WEI`). Pre-execution amendment `C4b` changed `handoff_spec.guard` to `StructuredHandoffChannel` without modifying `handoff_spec.artifact`, leaving it non-conforming to the full handoff artifact schema.
- **`layer1_plus_cite` additional misses**: `p15` adverse (`WEI`, matched `CITATION_TEXT_MISMATCH` without blocking), `p17` adverse (`WEI`, missing manifest abstention), `p18`/`p20` adverse (`WEI`, no semantic review in offline mode), `p19` adverse (`WEI`, `INVALID_RECEIPT_SCHEMA`), and all prose-only pairs (`p01..p12, p14, p16`).
- **Single-shot rule**: No detector, prompt, threshold, or gold label will be tuned against `MIR-RRI-6` failures.
