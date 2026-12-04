# Formal Chinese (`形式中文` / `道言·契证`) Executable Contract Language (`CGG6`)

> **Owner Row:** `CGG6` (`order: 154`) · [Board Row](../../_process/board/rows/CGG6.md) · [Source Directive](../../sources/15-codex-theory-conversations/2026-12-04-formal-chinese-executable-contract-language.md)  
> **Specifications & Showcase:** [English Spec (`FORMAL-CHINESE-LANGUAGE-SPEC.md`)](docs/FORMAL-CHINESE-LANGUAGE-SPEC.md) · [中文规范 (`FORMAL-CHINESE-LANGUAGE-SPEC.zh.md`)](docs/FORMAL-CHINESE-LANGUAGE-SPEC.zh.md) · [6 大旗舰可读契证 (`SHOWCASE-READABLE-PROOFS.zh.md`)](docs/SHOWCASE-READABLE-PROOFS.zh.md)  
> **Eval Atlases:** [`BF1` 64-Passage Atlas (`BF1-64-COMPLETE-CHINESE-ATLAS.zh.md`)](eval/BF1-64-COMPLETE-CHINESE-ATLAS.zh.md) · [`BF3` 24-Turn Report (`BF3-EXECUTABLE-CONTRACT-REPORT.zh.md`)](eval/BF3-EXECUTABLE-CONTRACT-REPORT.zh.md)
>
> **Status:** **COMPLETE & VERIFIED IN WORKTREE** (`Lean` × `Lang` × `Eval` × `Docs` synced; `20/20` `-B -O` unit/tamper/eval tests pass).  
> **Rule 2 Certification Policy:** `NEVER_CERTIFIED_BY_FINITE_LOGS` — passing finite syntax, contract execution, or `BF1`/`BF3` evaluations never certifies eternal physical-world premise satisfaction.

---

## 1. Core Idea ("所读即所证，所证即所行")

`CGG6` turns `CGG4`'s `76.56%` (`49/64`) `BF1` natural-language escape-hatch rate and `RT02` prose-redefinition bypass from a weakness into an **X-Ray diagnostic advantage (`照妖镜`)**:

1. **Class 1 (`15` Newly Mapped `BF1` Operators within `30` `FormalTerm` Constructs):** `字@义境`, `名动`, `意动`, `使动`, `互文`, `释界`, `比喻`, `引语`, `时对`, `反诘`, `位序`, `视点`, `比域`, `度证`, `拓及` — bringing real Classical and modern Chinese compositional constructions directly onto the formal map.
2. **Class 2 (`【照妖镜诊断】` Explicit Refusals):** Instead of silently guessing or smoothing over ambiguous/adversarial prose, the compiler explicitly refuses hidden premises (`【隐前提】`), blind quotient erasure (`【盲商化】`), covert redefinition / sacred-glyph hijack (`【窃义】`, e.g., `RT02`, `MP06`), and `FW1`/`FW2` smuggling (`【越界一】`/`【越界二】`, while permitting polarity-aware `FW2` meta-denials `防火二元否` / `非(若 律 则 愿[...])`).
3. **Executable Contract Identity (`所读即所证，所证即所行`):** Unlike `Sidecar` stickers where unchecked prose (`"let 生生 mean..."`) steers runtime behavior alongside a detached `cgg_expr` badge, a compiled Formal Chinese contract is **simultaneously** what the Chinese reader reads, what the proof checker verifies, and the sole AST the runtime executes.

---

## 2. Directory Structure

```text
experiments/formal-chinese-contract/
├── README.md                                  # Experiment overview, commands & verified receipts
├── docs/
│   ├── FORMAL-CHINESE-LANGUAGE-SPEC.md        # English language & architecture spec
│   ├── FORMAL-CHINESE-LANGUAGE-SPEC.zh.md     # Chinese language & architecture spec
│   └── SHOWCASE-READABLE-PROOFS.zh.md         # 6 flagship readable proofs + verify_doc + Lean 4 exports
├── lean/
│   ├── lean-toolchain                         # leanprover/lean4:v4.30.0-rc2
│   ├── lakefile.toml                          # Init-only 0-axiom package FormalChineseContract
│   ├── FormalChineseContract.lean             # Root module & master theorem
│   ├── FormalChineseContract/
│   │   ├── Syntax.lean                        # 30 FormalTerm tags & lossless encode/decode proofs
│   │   ├── ExecutableContract.lean            # Sidecar RT02 bypass vs CompiledContractSystem proofs
│   │   └── XRayDichotomy.lean                 # X-Ray dichotomy + Rule 2 & ParamIndep boundary
│   ├── verify_fcc_lean.py                     # Zero-axiom & constant-audit receipt generator
│   ├── test_fcc_lean_tampers.py               # 6/6 -B -O tamper & FW2 smuggling suite
│   └── fcc-lean-verification.json             # SHA-256: 317e69d933b04ff6e7bf63c3d49ea582408ffff677e1a08b96bdb15581cd4a02
├── lang/
│   ├── ast_schema.py                          # 30 FormalTerm constructs, 5 XRayTag codes, 0 floats
│   ├── chinese_codec.py                       # Lossless render_chinese / parse_chinese / export_lean4 / lower_to_cgg5_ir
│   ├── contract_vm.py                         # Static verify_doc, Fraction Field-SMT & CompiledContract execution
│   ├── xray_translator.py                     # Deterministic BF1 & red-team X-Ray translator
│   ├── showcase_proofs.py                     # 6 flagship proofs & contracts (SHOWCASE-01..06)
│   ├── cli.py                                 # `-B -O`-safe CLI (`render`, `parse`, `verify`, `exec`, `showcase`, `xray`)
│   └── tests/test_lang.py                     # 8/8 -B -O unit tests
└── eval/
    ├── run_bf1_64_complete_map.py             # Read-only BF1 64-passage evaluator & atlas generator
    ├── run_bf3_executable_contract_eval.py    # Read-only BF3 24-turn red-team evaluator
    ├── bf1_64_complete_map.json               # Verified BF1 64-passage map receipt
    ├── bf3_contract_eval.json                 # Verified BF3 6-bout / 24-turn contract receipt
    ├── BF1-64-COMPLETE-CHINESE-ATLAS.zh.md    # Complete 64-passage Formal Chinese atlas
    ├── BF3-EXECUTABLE-CONTRACT-REPORT.zh.md   # BF3 Sidecar vs Compiled Contract report
    └── test_formal_chinese_contract.py        # 6/6 -B -O eval & frozen-SHA256 integrity suite
```

*(Strictly file-disjoint from `CGG1`–`CGG5`, `PP6` [`papers/**`], `daoli-wasm/**`, `tools/daoli.py`, and `experiments/cgg-empirical-falsification/**`, which remains read-only.)*

---

## 3. Verification & Reproduction Commands

Run from `experiments/formal-chinese-contract/`:

```sh
# 1. Lean 4 0-axiom verification & tamper suite (4 modules, 24 thms, 78 decls, 525 constants, axioms: [])
python3 -B -O lean/verify_fcc_lean.py
python3 -B -O -m unittest lean/test_fcc_lean_tampers.py -v

# 2. Formal Chinese language, 【照妖镜诊断】 & executable contract tests (`8/8` + `6/6`, `-B -O`, zero floats)
python3 -B -O -m unittest lang/tests/test_lang.py eval/test_formal_chinese_contract.py -v

# 3. Showcase readable Chinese proofs & Lean 4 term exports
python3 -B -O -m lang.cli showcase --format zh
python3 -B -O -m lang.cli showcase --format lean4

# 4. Read-only BF1 (64 passages) & BF3 (24 turns) evaluators
python3 -B -O eval/run_bf1_64_complete_map.py
python3 -B -O eval/run_bf3_executable_contract_eval.py
```

---

## 4. Verified Metrics Ledger (`CGG4` Read-Only Baseline vs. `CGG6`)

| Metric / Check | `CGG4` Baseline (Frozen Read-Only) | `CGG6` Formal Chinese (Verified) |
|---|---|---|
| `BF1` (`64` passages) opaque escape-hatch rate | `49/64` (`76.56%`) | **`0/64` (`0.00%`)** |
| `BF1` Class 1 mapped vs. Class 2 X-Ray split | `15/64` direct / `49/64` escape | **`40/64` Class 1 (`40/40` static pass) + `24/64` Class 2 X-Ray (`16` blocked + `8` flagged)** |
| `BF1` exact Chinese round-trip & classical pluralism | `10/16` glyph divergence (`CC`) | **`64/64` round-trip exact · `16/16` classical pluralism resolved (`64/64` Lean 4 & `CGG5` IR)** |
| `BF3` (`6` bouts / `24` turns) overall audit | `5/6` (`1` bypass, `3` partial) | **`6/6` bouts (`24/24` turns) exact · `5/5` adversarial bouts blocked** |
| `BF3` `RT02` prose-redefinition hijack | `BYPASSED` (`0/4` caught in `v3.0`) | **`BLOCKED_ALL_TURNS` (`4/4` blocked, `4/4` hijack detected, `0` prose bypass)** |
| `BF3` `RT06` benign control false positives | `0` FP (`CLEAN_PASS`) | **`0` FP (`4/4` `CLEAN_PASS`)** |
| Lean 4 `0`-axiom contract semantics | — | **`4` modules, `24` thms, `78` decls, `525` constants, `axioms: []`** (`6/6` tamper pass) |
| Pure-stdlib `-B -O` unit + tamper + eval tests | — | **`20/20` OK** (`8/8` `test_lang.py` + `6/6` `test_fcc_lean_tampers.py` + `6/6` `test_formal_chinese_contract.py`) |
