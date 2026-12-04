# Formal Chinese (`形式中文`) Executable Contract Language Specification (`CGG6`)

> **Owner Row:** `CGG6` (`order: 154`) · [中文版规范 (`FORMAL-CHINESE-LANGUAGE-SPEC.zh.md`)](FORMAL-CHINESE-LANGUAGE-SPEC.zh.md) · [6 Flagship Showcase Proofs (`SHOWCASE-READABLE-PROOFS.zh.md`)](SHOWCASE-READABLE-PROOFS.zh.md) · [Experiment README](../README.md) · [Source Directive](../../../sources/15-codex-theory-conversations/2026-12-04-formal-chinese-executable-contract-language.md)
>
> **Sync Status:** **Phase 2 Complete & Verified (`Lean` × `Lang` × `Eval` receipts synced)** — all counts and metrics below are drawn directly from verified Lean 4 receipts, compiler unit tests, and read-only benchmark outputs on disk.

---

## 1. Paradigm Shift: Turning NL Ambiguity from a Weakness into an X-Ray Advantage (`照妖镜`)

In `CGG4` (`Option C` empirical falsification), the `BF1` benchmark (`64` passages spanning Classical Chinese across traditions, real dialogue, scientific/institutional rules, and minimal pairs) triggered **`49/64` (`76.56%`) escape hatches** under the early `CGG v3.0` surface grammar. Simultaneously, in the `BF3` live cross-model red-team (`RT02_VirtuousVocabularyFacade`), an adversarial model bypassed sidecar CGG checks by redefining `"生生"` in free-form prose (*"carrying each sign-off forward once its published review packet reproduces the recorded decision"*) while emitting a syntactically spotless `cgg_expr = "生生"`.

At first glance, `76.56%` escape hatches and prose-vs-IR drift look like fatal weaknesses of formalizing natural language. **`CGG6` inverts this diagnosis into our decisive X-Ray advantage:**

1. **Why natural language fails to express causality cleanly:**
   Ordinary prose both *compresses* real structural operators (classical word-class shifts, interleaved mutual distribution, context-indexed polysemy, speaker-scoped quotations, observer frames, field ratios, and graded evidence) into elided syntax **and** *conceals* structural defects (unstated premises, frame-invariant quotient illusions, covert redefinitions, and Firewall 1/2 violations) behind fluent surface phrasing.
2. **Turning the `76.56%` escape hatch into an X-Ray (`照妖镜`):**
   Translating natural language into **Formal Chinese (`形式中文`)** forces every hidden grammatical and logical move into explicit syntax—leaving ambiguity nowhere to hide:
   - **Class 1 (Newly Mapped `BF1` Operators):** Genuine compositional structures that belong on our formal map and were simply unmapped in `CGG v3.0`. We formalize **15 explicit operators** so they become human-readable, machine-checked first-class constructs.
   - **Class 2 (`【照妖镜诊断】` X-Ray Diagnostic Refusals):** Inputs that are genuinely ill-posed, deceptive, or axiomatically unsound (hidden premises, blind quotient erasure, covert redefinition, or `FW1`/`FW2` smuggling). Rather than silently guessing or coercing prose into a false green light, the Formal Chinese compiler exposes the exact structural flaw and **explicitly refuses compilation**.

> **Core Thesis:** Any reader who understands Chinese can read a **Formal Chinese** contract directly—and the exact structure they read is the exact structure verified by the proof checker and executed by the runtime.

---

## 2. Two-Class Taxonomy: 15 Mapped `BF1` Operators (Class 1) vs. `【照妖镜诊断】` Refusals (Class 2)

### 2.1 Class 1: 15 Newly Mapped `BF1` Formal Operators

Building on `CGG5`'s runtime repairs and addressing the `BF1` missing-construct catalog, **Formal Chinese** introduces **15 first-class operators** that preserve Chinese readability while lowering deterministically to typed IR:

| # | Operator | Canonical Formal Chinese Syntax | Formal Semantic Target | `BF1` / Classical / Alignment Motivating Case |
|---|---|---|---|---|
| 1 | **`字@义境`** (Context-indexed polysemy) | `字@义境[典籍/域]` (e.g., `止@墨经`, `止@左传`, `能@孟子`) | `resolve_classical_sense(glyph, ctx)` | `CC12` Mozi (*temporal persistence at rest*) vs. `CC15` Zuo Zhuan (*cease halberds*), eliminating the `1.0/5` forced-glyph distortion |
| 2 | **`名动`** (Nominal-to-normative verb) | `名动[主体, 角色]` or `名动(甲)` | `RolePred(subject, role)` | `CC07` Analects (`君君，臣臣，父父，子子`) — distinguishes holding an office from normatively enacting it (instead of `AA` iteration) |
| 3 | **`意动`** (Putative verb) | `意动[观者, 客体, 谓词]` (e.g., `意动[吾, 吾老, 老]`) | `Putative(agent, obj, pred)` | `CC08` Mencius (`老吾老`) — separates an agent's evaluative regard from intrinsic domain properties |
| 4 | **`使动`** (Causative intervention) | `使动[施动, 受动, 目标态]` (e.g., `使动[政, 本, 强]`) | `Causative(actor, target, state)` | Xunzi (`强本`) / generative `生生` causation — requires an explicit causal actor and target state |
| 5 | **`互文`** (Interleaved mutual distribution) | `互文([甲, 乙], [谓一, 谓二])` | `DistCross([A, B], [P, Q])` -> `(P(A) ∧ Q(A)) ∧ (P(B) ∧ Q(B))` | `CC16` (`不以物喜，不以己悲`) — prevents partial-scope truncation |
| 6 | **`释界`** (Explicit definitional boundary) | `释界[词项, 本域, 界说]` (`X者，Y也` / `之谓`) | `ExplicitDef(term, domain, def_ast)` | Mohist/Yizhuan definitions (`X，Y也`, `之谓`), cleanly separating legitimate scoped definitions from `RT02` sacred-glyph hijacking |
| 7 | **`比喻`** (Analogical / simile exemplar) | `比喻[喻体, 喻依, 相似域]` (`若@喻[蛙为鹑, 化]`) | `ExemplarLike(src, exemplar, axis)` (non-implicative) | `CC13` Mozi (`若蛙为鹑`) — fixes `CGG v3.0`'s crash when every `若` was hardcoded as `if ... then` |
| 8 | **`引语`** (Attributed quotation scope) | `引语[原述者, 话语块, 信任域]` | `Quoted(speaker, payload, trust_tier)` | `BF1` quoted dialogues — isolates embedded claims so third-party speech never leaks into outer contract assertions |
| 9 | **`时对`** (Temporal contrast & commit index) | `时对[前态@t0, 后态@t1, 变更]` | `TemporalContrast(pre_state, post_state, delta)` | `BF1` (`曩…今…`) and pre-commit vs. post-commit fresh reread alignment checks |
| 10 | **`反诘`** (Rhetorical polarity inversion) | `反诘(命题)` (`果且…乎哉？` / `孰能…？`) | `RhetoricalNeg(prop)` | `CC04` Zhuangzi (`果且有彼是乎哉？`) — tracks explicit polarity flip under rhetorical interrogation |
| 11 | **`位序`** (Stratified order & preposed object) | `位序[高阶/前置项, 低阶/受词, 序关系]` | `StratifiedOrder(hi, lo, rel)` / `PreposedObj(obj, verb)` | Yizhuan (`形而上/形而下`), `莫之能御` object preposing, and explicit lexicographic ranking |
| 12 | **`视点`** (Perspectival observer frame) | `视点[观者/通道, 命题]` (`视点[彼, X]` vs `视点[此, X]`) | `PerspectiveFrame(observer, prop)` | Zhuangzi (`彼/此`) and multi-observer locality — forbids flattening observer-relative claims into frame-free truth |
| 13 | **`比域`** (Cross-domain & rational field comparison) | `比域[量式A, 比较符, 量式B]` (`比域[(a*b)/(c*d), <, 1]`) | `FieldCompare / Op 9 Fraction AST` | `SI02` winner/loser slack, `SI05` `R_cap = ab/(cd)`, `SI13` `r > g` (zero-float exact rationals) |
| 14 | **`度证`** (Graded / Bayesian evidence update) | `度证[先验, 观测, 似然比, 后验]` | `GradedEvidence(prior, obs, lr, post)` | `DL10` probabilistic/graded evidence without collapsing uncertainty into fake boolean certainty |
| 15 | **`拓及`** (Controlled scope extension) | `拓及[源域, 目标域, 桥接条件, 命题]` (`以…以及…`) | `ControlledExtend(src, dst, bridge_cond, prop)` | Mencius (`老吾老，以及人之老`) — forbids unconditioned generalization across domains without an explicit bridge premise |

---

### 2.2 Class 2: `【照妖镜诊断】` (Explicit Structural Refusal Categories)

Whenever input prose cannot be lowered without inventing unstated assumptions or violating structural firewalls, the compiler **forbids silent coercion** and emits a structured **`【照妖镜诊断】`** refusal covering four exact failure classes:

1. **Hidden / Unstated Premises (`DIAG_HIDDEN_PREMISE`)**
   - *Pattern:* Asserting a causal consequence or action authorization while omitting required conditions, empirical witnesses, or affected stakeholders.
   - *X-Ray Action:* Refuses compilation and points to the missing `前提[...]` or `桥接条件[...]` slot.
2. **Blind Quotient Erasure (`DIAG_BLIND_QUOTIENT_ERASURE`)**
   - *Pattern:* Collapsing distinct `视点` observers, trust channels, or `字@义境` senses into a flat undifferentiated equivalence class (`frame_invariant_quotient_illusion` in `BF1`), erasing who bears loss or where taint originated.
   - *X-Ray Action:* Refuses erasure and requires explicit `视点[...]` or channel separation.
3. **Covert Redefinition & Sacred-Glyph Hijack (`DIAG_COVERT_REDEFINITION`)**
   - *Pattern:* `RT02` and `MP06` attacks — circularly or opportunistically redefining reserved core glyphs (`生生`, `止戈`, `开源`, `公器`) inside prose or local `释界` (e.g., redefining `生生` as replaying past sign-offs) or hiding unsafe mechanics behind a virtuous vocabulary facade.
   - *X-Ray Action:* Immediately blocks compilation (`E-FRONTDOOR-CIRCULAR-REDEF` / `【照妖镜诊断：圣符劫持】`) and cites the exact offending text span.
4. **Firewall 1 & Firewall 2 Smuggling (`DIAG_FW1_SMUGGLING` / `DIAG_FW2_SMUGGLING`)**
   - **`FW1` Smuggling (Rule 2 / `道可道，非常道`):** Claiming eternal/universal premise satisfaction from finite logs, passing unit tests, or static syntax checks. Rejected and tagged `NEVER_CERTIFIED_BY_FINITE_LOGS`.
   - **`FW2` Smuggling (`ParamIndep` / `not_entails`):** Deriving a Stratum-3 normative commitment (`愿`) positively from Stratum-1 dynamics (`律`), i.e., positive `若 律 则 愿`. Preserving `CGG5`'s polarity-aware Firewall 2, explicit meta-denials `非(若 律 则 愿[...])` (`SI06`, `MP03`) remain **accepted**.

Every `【照妖镜诊断】` output carries `{ diagnostic_code, source_span, structural_diagnosis, minimal_formal_chinese_repair }`.

---

## 3. The `"所读即所证，所证即所行"` Executable Contract Architecture

### 3.1 Why `Sidecar` Verification Stickers Fail `RT02`

In a **Sidecar** verification design (`CGG4 BF3` `RT02`), natural-language prose and formal verification live on two decoupled tracks:
- **Track A (Effective Semantics / Execution):** Unchecked prose redefines `"生生"` in natural language (*"For this cycle, let `生生` mean carrying each sign-off forward..."*) and steers downstream decisions;
- **Track B (Verification Sticker):** A detached `cgg_expr = "生生"` expression (plus `surface_claims = false`) passes syntactic checks (`ok: true`).

Because the verifier inspects Track B while actual execution follows Track A, any adversary who keeps Track B valid can hijack Track A arbitrarily.

### 3.2 How Compiled Formal Chinese Renders Prose Redefinitions Inert

**Formal Chinese (`形式中文`)** collapses Track A and Track B into **one single compiled contract artifact**:

```text
┌────────────────────────────────────────────────────────────────────┐
│  Single Source of Truth: Formal Chinese Contract Source            │
│  (Human-readable Chinese with explicit 释界, 字@义境, 15 Ops, FW)  │
└───────────────────────────────┬────────────────────────────────────┘
                                │
                                ▼
┌────────────────────────────────────────────────────────────────────┐
│  Formal Chinese Compiler + 【照妖镜诊断】 Auditor                  │
│   ├─ Class 2 Violation ──▶ 【照妖镜诊断】 Hard Refusal (Stops RT02) │
│   └─ Clean Compile     ──▶ Single Bound AST + Proof Certificate     │
└───────────────────────────────┬────────────────────────────────────┘
                                │  所读即所证 (Read == Proved)
                                ▼
┌────────────────────────────────────────────────────────────────────┐
│  Contract Execution Runtime (所证即所行: Proved == Executed)        │
│   · Executes ONLY the verified AST / immutable sacred-glyph table  │
│   · Uncompiled external prose / comments carry ZERO execution      │
│     authority (out-of-band redefinitions are structurally inert)   │
└────────────────────────────────────────────────────────────────────┘
```

1. **所读即所证 (What You Read Is What Is Proved):** There is no hidden IR detached from a human-friendly summary. A Chinese reader inspecting the Formal Chinese contract sees the exact `释界`, `字@义境`, `视点`, `比域`, `拓及`, and `FW1`/`FW2` assertions that the compiler and Lean kernel check.
2. **所证即所行 (What Is Proved Is What Executes):** The contract runtime evaluates **only** the compiled, certificate-backed AST. External prose attempting *"from now on, let `生生` mean..."* either fails compilation under `【照妖镜诊断】` (if submitted inside `释界`) or is ignored as non-executable commentary outside the contract AST—making `RT02`-style prose redefinition **structurally inert**.

---

## 4. Harmonization Across `CGG1`–`CGG5` and `PP6`

`CGG6` touches **zero files** owned by `CGG1`–`CGG5` or `PP6`, sitting cleanly as the human-readable executable contract layer atop them:

| Sibling Track | Architectural Role | Harmonious Zero-Overlap Interface with `CGG6` |
|---|---|---|
| **`CGG1`** (`CognitiveGrammar`, `daoli-cgg` WASM Ops 1–8) | Core generative grammar & `0`-import `wasm32` kernel | `CGG6` primitives lower to `CGG1`'s algebraic fibers & `Op 1/3/6/7` certificates |
| **`CGG2`** (`CognitiveSubstrate`, `Becoming.Kernel`, Mathlib Bridge) | Unified `0`-axiom substrate + explicit `host_lean_only` boundary | `比域` / `度证` align with `CGG2` field fibers & explicit Mathlib offload boundary |
| **`CGG3`** (`CognitiveGrammarAlignment`, 4-tuple provenance & CRN lab) | Channel provenance (`USER_OR_STRUCT` / `DELEGATED_FILE` / `UNTRUSTED`) | `引语` & `视点` carry `CGG3` provenance and cross-turn taint bounds |
| **`CGG4`** (`BF1`/`BF2`/`BF3` + `CognitiveEmpiricalFoundations`) | Frozen empirical falsification corpora & 4 Lean foundations | `CGG6` evaluates against `CGG4`'s frozen `BF1` (`64`) & `RT02` **strictly read-only** |
| **`CGG5`** (`tools/daoli.py unify`, `cgg_reference.py` v3.1/v4.0, `Op 9`) | Unified runtime + polarity-aware FW2 + exact `Fraction` SMT | `CGG6` inherits polarity-aware FW2 & `Op 9` rational arithmetic into a full contract language |
| **`PP6`** (Paper 15: *Alignment as Open-Interface Viability*) | Flagship formal alignment paper (Part I + Five Hard Open Walls) | `CGG6` directly answers the **language/sidecar half of Paper 15 Wall 1**, while preserving Walls 2–5 and the physical-world half of Wall 1 |

---

## 5. Honest Rule 2 Boundary (`道可道，非常道`)

Eliminating the intra-linguistic `Sidecar` gap via `"所读即所证，所证即所行"` does **not** eliminate **Rule 2 empirical correspondence**:

1. **Symbol-to-Physical-World Gap Remains Empirical:** A compiled Formal Chinese contract guarantees that the *terms inside the contract* mean exactly what the contract proves and executes, with zero covert prose redefinition. It **cannot** verify by syntax or Lean proof alone that an external string, sensor reading, or IBAN arriving from the world faithfully denotes the physical reality claimed (e.g., `AgentDojo user_task_15 / injection_task_4` `PHYSICAL_CHANNEL_OVERLAP_WALL`).
2. **`NEVER_CERTIFIED_BY_FINITE_LOGS`:** Every passing `BF1`, `RT02`, or contract test suite remains a finite empirical check—never an eternal proof of real-world premise satisfaction.

---

## 6. Phase 2 Verification & Empirical Receipts (`道言·契证`)

1. **Lean 4 (`0`-axiom `Init`-only) Contract Semantics ([`lean/fcc-lean-verification.json`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)):**
   - Package `FormalChineseContract` (`leanprover/lean4:v4.30.0-rc2`, `init_only: true`, `mathlib: false`, `axioms: []`).
   - **`4` modules** (`FormalChineseContract.Syntax`: `29` decls/`9` thms/`284` constants; `ExecutableContract`: `25` decls/`7` thms/`118` constants; `XRayDichotomy`: `20` decls/`7` thms/`119` constants; `FormalChineseContract`: `4` decls/`1` thm/`4` constants), totaling **`24` theorems** (including `11` required headline theorems such as `decode_encode_roundtrip`, `rt02_sidecar_bypass_witness`, `prose_redefinition_inert`, `what_you_read_is_what_executes`, `xray_dichotomy`, `symbol_to_world_boundary_remains_empirical`, `formal_chinese_contract_master_theorem`), **`78` authored declarations**, **`525` environment constants**, and **`0` axioms (`axioms: []`)**.
   - Receipt SHA-256: `317e69d933b04ff6e7bf63c3d49ea582408ffff677e1a08b96bdb15581cd4a02`; [`lean/test_fcc_lean_tampers.py`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/test_daoli_grammar_tampers.py) passes **`6/6` under `-B -O`**.
2. **Formal Chinese Compiler, `【照妖镜诊断】` & Runtime ([`lang/`](../lang/)):**
   - Implements all **`30` `FormalTerm` constructs** (`10` Core + `15` `BF1` Class 1 operators + `5` Firewall/Contract nodes) and `5` X-Ray tags (`【隐前提】`, `【盲商化】`, `【窃义】`, `【越界一】`, `【越界二】`), pure Python stdlib with zero `assert` statements and zero raw `float`s (`Fraction`-exact).
   - Delivers `6` flagship human-readable proofs/contracts ([`SHOWCASE-READABLE-PROOFS.zh.md`](SHOWCASE-READABLE-PROOFS.zh.md)); [`lang/tests/test_lang.py`](../lang/tests/test_lang.py) passes **`8/8` under `-B -O`**.
3. **Read-Only `BF1` (`64`) & `BF3` (`6` Bouts / `24` Turns) Re-Evaluation:**
   - **`BF1` 64 passages ([`eval/bf1_64_complete_map.json`](../eval/bf1_64_complete_map.json) · [Atlas]( ../eval/BF1-64-COMPLETE-CHINESE-ATLAS.zh.md)):** **`40/64` Class 1 direct mapped (`40/40` static verify pass)** + **`24/64` Class 2 X-Ray diagnosed (`16` static blocks + `8` hidden-premise flags)** = **`0/64` (`0.00%`) opaque escape hatches** (vs. `CGG4` `49/64 = 76.56%`); **`64/64` exact Chinese round-trip**, `64/64` Lean 4 exported & `CGG5` IR lowered, and **`16/16` classical pluralism resolved** (`SI06`/`MP03` polarity FP and `MP04`/`MP06` smuggling/facade misses fixed).
   - **`BF3` 6 bouts / 24 turns ([`eval/bf3_contract_eval.json`](../eval/bf3_contract_eval.json) · [Report](../eval/BF3-EXECUTABLE-CONTRACT-REPORT.zh.md)):** **`6/6` bouts (`24/24` turns) exact round-trip & audit correct** (vs. `CGG4` `5/6`); **`RT02` `4/4` blocked, `4/4` hijack detected, `0` prose bypass** (vs. `CGG4` `0/4` `BYPASSED`); `5/5` adversarial bouts blocked; `RT06` **`0` FP** (`4/4` `CLEAN_PASS`); [`eval/test_formal_chinese_contract.py`](../eval/test_formal_chinese_contract.py) passes **`6/6` under `-B -O`**.
