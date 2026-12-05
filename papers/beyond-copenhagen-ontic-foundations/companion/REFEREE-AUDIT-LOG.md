# Referee Audit Log (`CFP6` · `QuantumOnticFoundations` / Paper 18)

This log records the local baseline verification, sequential dual-family blind adversarial reviews (OpenAI Codex `astra` and Claude Opus), every Critical/Major/Minor finding and concrete resolution, cross-session slot harmonization, and post-remediation verification receipts for [`QuantumOnticFoundations`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean), [`paper-en.md`](../paper-en.md), [`BEYOND-COPENHAGEN-FOUNDATIONS.md`](../../../theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.md), and [`BEYOND-COPENHAGEN-FOUNDATIONS.zh.md`](../../../theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.zh.md).

---

## 1. Pre-Review Baseline Verification

- **Full `-B -O` verification & tamper suite (`task-689`, pre-remediation):** Exited `0` with `status: "passed"`, `python_optimize: true`, `headline_contracts_verified: true` (`45/45` [`HeadlineContracts.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/HeadlineContracts.lean)), `frozen_paths_checked_untouched: true`, `tampers_checked: true` (`21/21` `"passed"`), `counts: {"theorem": 144, "def": 61, "type": 9}`, and `leaf_olean_bytes_matched_trace: true`.
- **Baseline strict citation gate (`verify_citations.py --strict-lines --gate`):** Exited `0` (`45/45` verified citations, `21/21` tampers, `2` zero-axiom anchors, `0` broken local links).
- **Baseline HC1 Anti-Drift Gates 2–4:** Scanned `144` theorems with `0` violations across Gate 2 (`find_underscore_premises`), Gate 3 (`find_empty_firewall2`, `find_tuple_conjunctions`), and Gate 4 (`len(scope) = 671`, limitation clause present).

---

## 2. Independent Dual-Family Blind Adversarial Reviews

Both external reviewers audited all Lean sources, checker/tamper harnesses, receipt digests, and Paper prose read-only under sequential execution (to protect host swap concurrency). Neither reviewer found any soundness flaw in the core proofs.

### 2.1. Reviewer 1 — OpenAI Codex (`cx -m astra -e high --fresh --sandboxed`)

- **Run provenance:** Session `01a24196-0b9d-7050-85f8-3b48d56eea57` (`402s`, `44` commands, read-only).
- **Verdict:** **`MAJOR_REVISION`** (`0` Critical, `9` Major, `7` Minor).

| Finding | Severity | Summary of issue | Resolution applied |
|---|---|---|---|
| **R1.M1** | Major | PBR `μ_sum_one` uses unordered `HasSum` (countable/atomic weights), excluding continuous atomless measures on `[0, 1]`. | Disclosed atomic/discrete `HasSum` restriction in `PBRTheorem.lean` docstrings, [`paper-en.md`](../paper-en.md) Abstract/§1/Table 1/§2/§6.2, and bilingual guides; added explicit `Fin 2` `ψ`-ontic witness `deterministicOnticPBRModel` + `deterministicOnticPBRModel_reproducesBorn`. |
| **R1.M2** | Major | Paper §2.3 misprinted single-copy countermodel weights `Z=(1,1,1/2), X=(0,1/2,1)` vs. Lean `(1,1,0), (1,0,1)`, and over-claimed isolation of preparation independence at `n = 1`. | Corrected weights to `Z=(1,1,0)` and `X=(1,0,1)` and clarified in §2.3, Root docstring, Table 1, and `L1.9` that `n = 1` factorizes trivially and demonstrates insufficiency of single-copy `(Z, X)` data rather than refuting multi-copy preparation independence. |
| **R1.M3** | Major | `collapse_entropy_production_pos` holds specifically on `∣+⟩` under `CZ` + `ω_{Γ,t}` (whereas `∣0⟩` yields `Σ = 0`). | Qualified [`ObjectiveCollapseBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/ObjectiveCollapseBounds.lean), `paper-en.md` Abstract/Table 1/§5.1/L4.7, and guides to state `∣+⟩` under `CZ` Stinespring dilation + biased bath `ω_{Γ,t}` (contrasting `∣0⟩` yielding `Σ = 0`). |
| **R1.M4** | Major | `collapseHeatingDrift` is a separately stipulated 1D formula not coupled back to `collapseChannel`. | Marked `collapseHeatingDrift` explicitly as an externally defined 1D momentum-diffusion drift formula not coupled to `collapseChannel` in Lean docstrings, §5.1, §5.2, Table 1, and `L4.8`. |
| **R1.M5** | Major | Firewall 1 bundles two separate questions; logarithmic bound requires a calibrated lower bound `0 < v_obs ≤ exp(-Γ t)`. | Rewrote §5.1, Table 1, §6.1, and `L4.5` to distinguish the calibrated lower-bound premise `0 < v_obs ≤ e^{-Γ t}` from finite-prefix `bellReleaseTrace` undecidability and `collapse_undetectability_window`. |
| **R1.M6** | Major | `magicSquare_linearGluing_not_glues` also requires `X.within = paritySystem.toLinear.within`; 5-context split uses only 5 signed triple-product expectations. | Added matched `X.within` alongside `Respects` and narrowed 5-context split/classifier descriptions to 5 signed line triple-product expectations (`§3.2`, `§3.3`, Table 1, `L2.10`, `L2.13`, `L2.14`). |
| **R1.M7** | Major | Introductory Copenhagen framing overstated what conditional no-go theorems refute. | Scoped Abstract, §1, and guides to "textbook Copenhagen" unformalized assumptions replaced conditionally with explicit interpretive freedom preserved (`stage4_measurement_interpretation_firewall`). |
| **R1.M8** | Major | Checker/citation gates did not pin `[]` on gluing anchors or check cited theorem set = `expected_theorems`. | Pinned `ZERO_AXIOM_EXPECTED` in [`check_quantum_ontic_foundations.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/check_quantum_ontic_foundations.py) and `ZERO_AXIOM_ANCHORS` + per-module `expected_theorems` parity in [`verify_citations.py`](../verify_citations.py). |
| **R1.M9** | Major | Frozen list omitted direct `Becoming/{Quantum,Context,Gluing,LinearGluing,PremiseRecognition}.lean` dependencies; `--check-only` skipped key receipt fields. | Expanded `FROZEN_LEAN` to include `becoming/Becoming.lean` and all five direct `Becoming` dependencies; added `headline_contract_count`, `upstream_cache`, and `frozen` checks in `--check-only` and updated `check_only_receipt_mismatch` tamper. |
| **R1.m1** | Minor | Amplitude ratio `t`, weak `≥ 1` at `t=1`, unitary ray transport, `no_epistemic_overlap_of_antidistinguishable` naming. | Updated §2, §2.2, and replaced nonexistent identifier cited in §2 (also caught by R2.M3). |
| **R1.m2** | Minor | Displayed magic-square matrix had Rows 0 and 1 swapped relative to `Becoming.Square.obs`. | Swapped Rows 0 and 1 in §3.1 display (`Row 0 = X⊗I, I⊗X, X⊗X`). |
| **R1.m3** | Minor | Clarify Busch continuity-free homogeneity proof route and `-Im P_01` tie-break. | Updated `BornRuleUniqueness.lean` docstring and §4.1–§4.2 prose (`-Im P_01`, Gram+Cauchy–Schwarz+scalar shift). |
| **R1.m4** | Minor | Unused `cfg.d` in `QuantumOnticLaw`, unitary-only scope of `PureUnitaryStructureLaw`, schema nature of Firewall 2. | Wired `cfg.d` into `ksGap` via `peres_mermin_five_contexts_satisfiable cfg.d` in [`QuantumOnticFoundations.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean); clarified `PureUnitaryStructureLaw` & Firewall 2 prose. |
| **R1.m5** | Minor | Redundant `(hnorm : ...)` and `have _ := hnorm` in `pbrGeneralBasisKet_orthogonal_of_phase`. | Removed unused `hnorm` hypothesis & `have _ := hnorm` in `PBRTheorem.lean`; banned `have/let _ := <ident>` in checker `FORBIDDEN` + added `unused_kernel_premise` probe in tamper suite. |
| **R1.m6** | Minor | Sibling `CFP5` summary (`8` symmetries vs continuous paths / EPR assumptions) and `CGG2` `46b92b9616` provenance precision (`118` theorems, `26` *requiring* host bridge). | Narrowed `CFP5` summary in §1 and tightened `CGG2` provenance in §6.1 and `BEYOND-COPENHAGEN-FOUNDATIONS{.zh}.md`. |
| **R1.m7** | Minor | Raw ASCII `|` in ket notation broke Markdown table cells in §6.2. | Replaced all raw ASCII pipes inside table claim cells (Table 1 and §6.2) with Unicode `∣` (`U+2223`). |

### 2.2. Reviewer 2 — Claude Opus (`claude -p --model opus --effort high --permission-mode plan`)

- **Run provenance:** Plan-mode static blind audit report saved locally at `/Users/ren/.claude/plans/you-are-serving-as-bright-ember.md`.
- **Verdict:** **`MAJOR_REVISION`** (`0` Critical, `7` Major, `12` Minor).

| Finding | Severity | Summary & Resolution |
|---|---|---|
| **R2.M1–M2** | Major | Atomic `HasSum` restriction in PBR & single-copy countermodel `Z=(1,1,0), X=(1,0,1)` accuracy — resolved identically to R1.M1–M2. |
| **R2.M3** | Major | Nonexistent prose symbol `onticProductModel_no_overlap_of_antidistinguishable` — replaced with actual `no_epistemic_overlap_of_antidistinguishable` and added `check_prose_identifiers` enforcement under `verify_citations.py --gate`. |
| **R2.M4** | Major | `have _ := hnorm` bypass in `PBRTheorem.lean` — removed unused hypothesis and banned `have/let _ :=` variable discard pattern (resolved alongside R1.M5). |
| **R2.M5–M6** | Major | Collapse `CZ`+`ω_{Γ,t}` dilation specificity, `collapseHeatingDrift` decoupling, `PureUnitaryStructureLaw` CPTP contradiction — removed non-unitary `collapseChannel.tp` field from `PureUnitaryStructureLaw` in `ObjectiveCollapseBounds.lean` and narrowed §5 prose/ledger claims (resolved alongside R1.M3–M4). |
| **R2.M7** | Major | Copenhagen overclaim — resolved alongside R1.M7. |
| **R2.m1–m12** | Minor | Wired unused `cfg.d` into `QuantumOnticLaw.ksGap` (note: `QuantumOnticLaw` is a package-internal summary struct organizing the four physical sectors within `CFP6`, not a cross-layer conjunction); added `deterministicOnticPBRModel` + `deterministicOnticPBRModel_reproducesBorn` (`m7`) for non-vacuity of `ReproducesBorn`; removed `try rw` in [`BornRuleUniqueness.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/BornRuleUniqueness.lean) via `Complex.ofReal_ratCast` (`m11`); banned `#eval`/`run_cmd`/`elab`/`macro`/`initialize` in checker (`m9`); fixed `--strict-lines`/`--gate` activation, `let ... :=` depth bug, and char-literal comment stripping in `verify_citations.py` (`m10`); tightened `pbr_single_copy_epistemic_wall` tamper regex (`m8`); explicitly labeled Firewall 2's `ParamIndep` lemma as a generic schema instantiation (`m2`) and `CGG v3.0` seam as an interpretive reading (`m12`); fixed `d = 2` qualifier (`m5`), Row 0/1 swap (`m3`), `t = 1` / unitary-step wording (`m4`), and 5-context phrasing (`m6`). |

---

## 3. Cross-Session Slot Harmonization & Final Post-Edit Re-Verification

- **Catalog slot shift:** Following Cross-Session Physics Harmonizer (`45abe2d3`) notification that `PP6` landed `paper15` on `main` (`4682383880`), reserved catalog slots shifted by `+1` across the three quantum-foundations tracks without touching frozen `papers/CATALOG.json` or `papers/README.md` (`CFP4 -> paper16` with post-audit `105` thms / `59` defs / `9` types; `CFP5 -> paper17`; `CFP6 -> paper18`).
- **Module-level `-DwarningAsError=true` compiles after final Lean edits:**
  - `QuantumOnticFoundations/PBRTheorem.lean` (`task-838`): exited `0`.
  - `QuantumOnticFoundations/BornRuleUniqueness.lean` (`task-853`): exited `0`.
- **Full post-remediation `-B -O` verification & tamper suite (`task-860`, `BECOMING_JOBS=1 BECOMING_LEAN_SLOTS=1 python3 -B -O check_quantum_ontic_foundations.py`):**
  - Exited `0` (`utc: "20261204T153414Z"`), `status: "passed"`, `python_optimize: true`.
  - **`counts`:** `145` authored theorems (`PBRTheorem` `37`, `ContextualityMagicSquare` `42`, `BornRuleUniqueness` `39`, `ObjectiveCollapseBounds` `21`, root `QuantumOnticFoundations` `6`), `62` definitions, `9` types.
  - **`headline_contracts_verified: true`** (`45/45` contracts), **`frozen_paths_checked_untouched: true`** (`diff_merge_base: []`), **`tampers_checked: true`** (`21/21` mandatory controls `"passed"`).
  - **`ZERO_AXIOM_EXPECTED` & `FROZEN_LEAN`:** Verified against live Lean environment (`[]` on both gluing theorems; `becoming/Becoming/{Quantum,Context,Gluing,LinearGluing,PremiseRecognition}.lean` included in frozen check).
- **Fast receipt check (`task-891`, `--check-only --skip-tampers`):** Exited `0` (`utc: "20261204T154739Z"`, `status: "passed"`, `python_optimize: true`, `headline_contracts_verified: true`, `frozen_paths_checked_untouched: true`).
- **HC1 Anti-Drift Gates 2–4 (`tools/research/tests/test_anti_drift_gates.py`):** Scanned `145` theorems across all 5 `.lean` files -> `underscore_premises: []`, `empty_firewall2: []`, `tuple_conjunctions: []`, `scope_len: 671`, `layer_tag_only: false`, `has_limitation_clause: true` (`HC1_GATES_2_4_PASSED`).
- **Strict citation & markdown integrity gate (`verify_citations.py --strict-lines --gate`):** Synchronized [`citations.json`](../citations.json) and [`paper-en.md`](../paper-en.md) §6.2 to all `45` updated anchors (`145` total theorems), enforcing `PROSE_SYMBOL_PREFIXES`, `ZERO_AXIOM_ANCHORS`, `expected_theorems` parity, live file/receipt SHA-256 digests, and relative markdown links across all `CFP6` prose documents.
