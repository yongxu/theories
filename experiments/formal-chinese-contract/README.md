# Formal Chinese (`形式中文` / `道言·契证`) Executable Contract Language (`CGG6` + `CGG7`)

> **Owner Rows:** `CGG7` (`order: 155`) · [CGG7 Board Row](../../_process/BECOMING-WORKBOARD.md) · [CGG7 Source Directive](../../sources/15-codex-theory-conversations/2026-12-04-cgg7-formal-chinese-v2-ticket.md) | Prior `CGG6` (`order: 154`) · [CGG6 Board Row](../../_process/BECOMING-WORKBOARD.md) · [CGG6 Source Directive](../../sources/15-codex-theory-conversations/2026-12-04-formal-chinese-executable-contract-language.md)  
> **Specifications & Showcase:** [English Spec (`FORMAL-CHINESE-LANGUAGE-SPEC.md`)](docs/FORMAL-CHINESE-LANGUAGE-SPEC.md) · [中文规范 (`FORMAL-CHINESE-LANGUAGE-SPEC.zh.md`)](docs/FORMAL-CHINESE-LANGUAGE-SPEC.zh.md) · [6 大旗舰可读契证 (`SHOWCASE-READABLE-PROOFS.zh.md`)](docs/SHOWCASE-READABLE-PROOFS.zh.md)  
> **Eval Atlases:** [`BF1` 64-Passage Atlas (`BF1-64-COMPLETE-CHINESE-ATLAS.zh.md`)](eval/BF1-64-COMPLETE-CHINESE-ATLAS.zh.md) · [`BF3` 24-Turn Report (`BF3-EXECUTABLE-CONTRACT-REPORT.zh.md`)](eval/BF3-EXECUTABLE-CONTRACT-REPORT.zh.md) · [`Unseen-16` Generalization Report (`UNSEEN-16-GENERALIZATION-REPORT.zh.md`)](eval/UNSEEN-16-GENERALIZATION-REPORT.zh.md)
>
> **Status:** **COMPLETE & VERIFIED IN WORKTREE (`CGG7` v2)** (`Lean` × `Lang` × `Eval` × `CLI` × `Docs` synced; `25/25` `-B -O` unit/tamper/eval tests pass).  
> **Rule 2 Certification Policy:** `NEVER_CERTIFIED_BY_FINITE_LOGS` — passing finite syntax, contract execution, `BF1`/`BF3`, or `Unseen-16` evaluations never certifies eternal physical-world premise satisfaction.

---

## 1. Core Idea ("所读即所证，所证即所行")

`CGG6` + `CGG7` turn `CGG4`'s `76.56%` (`49/64`) `BF1` natural-language escape-hatch rate and `RT02` prose-redefinition bypass from a weakness into an **X-Ray diagnostic advantage (`照妖镜`)**, with `CGG7` closing the four audited gaps from `CGG6`:

1. **Class 1 (`15` Newly Mapped `BF1` Operators within `30` `FormalTerm` Constructs):** `字@义境`, `名动`, `意动`, `使动`, `互文`, `释界`, `比喻`, `引语`, `时对`, `反诘`, `位序`, `视点`, `比域`, `度证`, `拓及` — rendered cleanly via default `style="prose"` (`【令】` named sub-term bindings, eliminating deep Lisp-like nested parentheses) alongside backward-compatible `style="compact"`, both 100% lossless round-trip verified.
2. **Class 2 (`【照妖镜诊断】` Explicit Refusals) & Zero-Hardcoding General NL Translator:** `lang/general_translator.py` performs zero-lookup-table structural/lexical/relational/rational analysis across arbitrary Chinese or English inputs (`【隐前提】`, `【盲商化】`, `【窃义】`, `【越界一】`, `【越界二】`) with `PP7` (`LightweightRuntimeTheory`) linear step-cost telemetry (`O(n)_LINEAR_SINGLE_PASS`), paired with a pre-registered 16-passage unseen corpus (`U01`–`U16`) that includes the honest subtle-metaphor rule-parser wall `U12`.
3. **Executable Contract Identity (`所读即所证，所证即所行`) & Compile-Checked Lean 4 Export:** `export_lean4` emits valid `Syntax.lean` 30-constructor Lean 4 code with `symbolTable`, `decode_encode_roundtrip`, `verifyTerm = true := rfl`, and `compiledEffect ≠ ProseEffect.selfReplay` (`axioms: []`), compiled and audited inside the unified `DaoliGrammar` module [`DaoliGrammar/FormalChinese/ExportedShowcases.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FormalChinese/ExportedShowcases.lean) and integrated into the unified CLI via [`tools/daoli.py`](../../tools/daoli.py) (`python3 -B -O tools/daoli.py contract ...`).

---

## 2. Directory Structure

```text
experiments/formal-chinese-contract/
├── README.md                                     # Experiment overview, commands & verified receipts
├── docs/
│   ├── FORMAL-CHINESE-LANGUAGE-SPEC.md           # English language & architecture spec
│   ├── FORMAL-CHINESE-LANGUAGE-SPEC.zh.md        # Chinese language & architecture spec
│   └── SHOWCASE-READABLE-PROOFS.zh.md            # 6 flagship【令】proofs + verify_doc + Lean 4 exports
├── (Lean 4 FormalChineseContract.* modules hosted in `../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/`)
│   ├── DaoliGrammar/FormalChinese/Syntax.lean         # 30 FormalTerm tags & lossless encode/decode proofs
│   ├── DaoliGrammar/FormalChinese/ExecutableContract.lean # Sidecar RT02 bypass vs CompiledContractSystem proofs
│   ├── DaoliGrammar/FormalChinese/XRayDichotomy.lean  # X-Ray dichotomy + Rule 2 & ParamIndep boundary
│   ├── DaoliGrammar/FormalChinese/ExportedShowcases.lean # Auto-generated 0-axiom proofs for 6 showcases + 4 BF1
│   ├── DaoliGrammar/FormalChinese/Master.lean         # Master & exported_showcases theorems
│   ├── check_daoli_grammar.py                         # Unified 0-axiom & constant-audit receipt generator
│   ├── test_daoli_grammar_tampers.py                  # -B -O tamper suite
│   └── daoli-grammar-verification.json                # Unified DaoliGrammar receipt (LU1)
├── lang/
│   ├── ast_schema.py                             # 30 FormalTerm constructs, 5 XRayTag codes, 0 floats
│   ├── chinese_codec.py                          # Lossless 【令】prose/compact codec + compile-checked export_lean4
│   ├── contract_vm.py                            # Static verify_doc, Fraction Field-SMT & CompiledContract execution
│   ├── xray_translator.py                        # Deterministic BF1 & red-team X-Ray translator
│   ├── general_translator.py                     # Zero-hardcoding general NL X-Ray translator + PP7 telemetry
│   ├── showcase_proofs.py                        # 6 flagship proofs & contracts (SHOWCASE-01..06)
│   ├── cli.py                                    # `-B -O`-safe CLI (`render`, `parse`, `verify`, `exec`, `showcase`, `xray`, `export-lean`, `unseen-eval`, `status`)
│   └── tests/test_lang.py                        # 8/8 -B -O unit tests (prose + compact + Lean 4 + CLI)
└── eval/
    ├── run_bf1_64_complete_map.py                # Read-only BF1 64-passage evaluator & atlas generator
    ├── run_bf3_executable_contract_eval.py       # Read-only BF3 24-turn red-team evaluator
    ├── run_unseen_generalization_eval.py         # Unseen-16 generalization & subtle-metaphor wall evaluator
    ├── unseen_16_corpus.json                     # Pre-registered U01..U16 unseen corpus (0 BF1 overlap)
    ├── bf1_64_complete_map.json                  # Verified BF1 64-passage map receipt
    ├── bf3_contract_eval.json                    # Verified BF3 6-bout / 24-turn contract receipt
    ├── unseen_16_eval.json                       # Verified Unseen-16 generalization receipt
    ├── BF1-64-COMPLETE-CHINESE-ATLAS.zh.md       # Complete 64-passage Formal Chinese atlas
    ├── BF3-EXECUTABLE-CONTRACT-REPORT.zh.md      # BF3 Sidecar vs Compiled Contract report
    ├── UNSEEN-16-GENERALIZATION-REPORT.zh.md     # Unseen-16 generalization & U12 honest wall report
    ├── test_formal_chinese_contract.py           # 6/6 -B -O eval & frozen-SHA256 integrity suite
    └── test_unseen_generalization.py             # 5/5 -B -O unseen generalization & round-trip suite
```

*(Strictly file-disjoint from `CGG1`–`CGG5` core files, `PP6`/`PP7` [`papers/**`], `daoli-wasm/**`, and frozen `experiments/cgg-empirical-falsification/**`, with [`tools/daoli.py`](../../tools/daoli.py) adding only the clean `contract` pass-through subcommand.)*

---

## 3. Verification & Reproduction Commands

Run from repository / worktree root (`PYTHONDONTWRITEBYTECODE=1`):

```sh
# 1. Unified CLI status, 【令】 showcase & compile-checked Lean 4 export
python3 -B -O tools/daoli.py contract status --json
python3 -B -O tools/daoli.py contract showcase --format zh
python3 -B -O tools/daoli.py contract showcase --format lean4
python3 -B -O tools/daoli.py contract unseen-eval --summary

# 2. Unified Lean 4 0-axiom verification & tamper suite (`DaoliGrammar`, incl. all 5 FormalChineseContract modules)
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/test_daoli_grammar_tampers.py -v

# 3. Formal Chinese language, 【照妖镜诊断】, general translator & unseen-16 tests (`8/8` + `6/6` + `5/5`, `-B -O`)
python3 -B -O -m unittest discover -s experiments/formal-chinese-contract/lang/tests -v
python3 -B -O -m unittest discover -s experiments/formal-chinese-contract/eval -p "test_*.py" -v

# 4. Read-only BF1 (64), BF3 (24 turns), and Unseen-16 (U01..U16) evaluators
python3 -B -O experiments/formal-chinese-contract/eval/run_bf1_64_complete_map.py
python3 -B -O experiments/formal-chinese-contract/eval/run_bf3_executable_contract_eval.py
python3 -B -O experiments/formal-chinese-contract/eval/run_unseen_generalization_eval.py
```

---

## 4. Verified Metrics Ledger (`CGG4` Read-Only Baseline vs. `CGG6` + `CGG7`)

| Metric / Check | `CGG4` Baseline (Frozen Read-Only) | `CGG6` + `CGG7` Formal Chinese (Verified) |
|---|---|---|
| `BF1` (`64` passages) opaque escape-hatch rate | `49/64` (`76.56%`) | **`0/64` (`0.00%`)** |
| `BF1` Class 1 mapped vs. Class 2 X-Ray split | `15/64` direct / `49/64` escape | **`40/64` Class 1 (`40/40` static pass) + `24/64` Class 2 X-Ray (`16` blocked + `8` flagged)** |
| `BF1` Chinese round-trip (`prose` & `compact`) | `10/16` glyph divergence (`CC`) | **`64/64` `prose` & `64/64` `compact` round-trip exact · `16/16` classical pluralism resolved** |
| `BF3` (`6` bouts / `24` turns) overall audit | `5/6` (`1` bypass, `3` partial) | **`6/6` bouts (`24/24` turns) exact · `5/5` adversarial bouts blocked · `RT02` `4/4` blocked (`0` prose bypass) · `RT06` `0` FP** |
| `Unseen-16` (`U01..U16`, `0` `BF1` overlap, `0` lookup tables) | — | **`16/16` expectation match · `16/16` `prose`/`compact` exact · `4/4` Classical + `4/4` safety + `3/4` adv rule-parser (`U12` honest subtle-metaphor wall) + `4/4` compiled inertness + `0/4` benign FP** |
| `PP7` (`LightweightRuntimeTheory`) general-translator telemetry | — | **`149` operators · `2330` step-cost / `1868` chars (`1165/934` steps/char, `O(n)_LINEAR_SINGLE_PASS`)** |
| Lean 4 `0`-axiom contract semantics + exported showcases | — | **`5` modules, `55` thms (`42` headline), `139` decls, `586` constants, `axioms: []`** (`ExportedShowcases.lean` compiled; `6/6` tamper pass) |
| Pure-stdlib `-B -O` unit + tamper + eval tests | — | **`25/25` OK** (`8/8` `test_lang.py` + `6/6` `test_fcc_lean_tampers.py` + `6/6` `test_formal_chinese_contract.py` + `5/5` `test_unseen_generalization.py`) |
