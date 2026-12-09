# WENLI3 Adversarial Red-Team & Blind Classical-Chinese Evaluation Report

- **Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`AGENTS.md` Rule 2; `验 ⊭` / `独 ⊭`)
- **Row:** `WENLI3` (`order: 366`, `_process/board/closed/WENLI3.md`) + `WENLI-FOLD` (`order: 387`, `_process/board/rows/WENLIFOLD.md`)
- **Scope Evaluated:**
  1. **0-Axiom Lean 4 Engine (`WenLiAbduce`):** `WenLiAbduce.{Syntax,Abduce,Theorems,Main}` (`23` theorems, `126` defs, `22` types, `171` total decls; `149` `#print axioms` checks `== []`; `0` warnings; `12/12` tamper tests).
  2. **0-Import `#![no_std]` WASM (`daoli_cgg_wasm.wasm` Op 17):** `daoli-wasm/cgg/daoli-cgg/src/wenli_abduce.rs` (`1,635,538 B`, `imports = []`, zero floats; frozen `daoli_kernel_wasm.wasm` unchanged at `178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`).
  3. **Offline Browser IDE (`daoli-wasm/web/`):** Tab `镜 · 文言反推 (WenLi Op 17)` (`test_web_ide_wenli_abduce.mjs`, `test_web_ide_v1.mjs`, `test_web_ide_wen3.mjs`).
  4. **Harness:** `blind_classical_eval.py` (`python3 -B -O` safe, stdlib only).

---

## 1. Differential Parity & Pre-Release Defects Found & Resolved

### 1.1 Lean ↔ WASM Op 17 Exact Differential Parity (`91 / 91 = 100.00%`)
- **Golden suite (`golden_20_cases.json`):** `27 / 27` exact JSON match between `Main.lean --batch` (`golden_lean_outputs.jsonl`) and `daoli_cgg_wasm.wasm` Op 17.
- **Independent Blind + Adversarial suite (`blind_classical_eval.py`):** `64 / 64` (`36` unseen real Classical Chinese sentences + `28` adversarial probes) exact JSON match between `Main.lean --batch` and `daoli_cgg_wasm.wasm` Op 17 (`errors: []`), plus direct CLI `\uXXXX` JSON decode verification (`"\u6293\u5219\u7a33"` == `"抓则稳"`).

### 1.2 P1 Defects Caught During Red-Teaming & Fixed Prior to Freeze
Two P1 defects were identified during static/adversarial audit of early `Abduce.lean` (board `#10`) and resolved by `@lean-abducer` (`#11`) and synced into `wenli_abduce.rs` (`#12`):
1. **ASCII / zero-CJK garbage sealed as `DingV` (`sealable = true`):** `collectAnonRuns` skipped `c.toNat < 128`, leaving ASCII/digit strings (`"hello world"`, `"12345"`) with empty `debts` and `sealable = true`. Fixed via `hasSemanticContent` gate -> `EmptyV` (`seal_blockers = ["no_semantic_carriers"]`).
2. **Pattern (a) `cleanLhs` failed to strip `negMarkers`:** On negated bipolar splits (`"水能载舟，亦不能覆舟"`, `"石可破，而不可夺坚"`), `cleanLhs` retained `"不"`, producing a bogus `"不"` carrier instead of inheriting `"水"` / matching `"石"`. Fixed by stripping `negMarkerPatChars` from `cleanLhsCs`.
- **Remaining Open P0 / P1 Defects:** **`0`**.

---

## 2. Blind Unseen Classical-Chinese Evaluation (`N = 36`, Zero Golden Leakage)

All `36` sentences were drawn from strictly held-out corpora (`xunzi-zhengming_unseen` 9, `mojing_unseen` 5, `zhonglun-2` 6, `chengweishi` 6, `wujiaozhang-liuxiang` 3, `waizhuan-5` 6, `liji-daxue` 1), verified disjoint from all `27` cases in `golden_20_cases.json`.

| Metric (`N = 36`) | Observed Count | Notes |
|---|---:|---|
| Lean ↔ WASM Op 17 exact parity | `36 / 36` (`100%`) | Zero key/value drift |
| Verdict `QueV` (`缺`) | `36 / 36` | `0` false `DingV` (`定`) seals and `0` spurious `StepRetired` on ungrounded prose |
| `sealable == true` | `0 / 36` | Appropriately refuses ungrounded classical sealing |
| Mode split (`S1` / `S2` / `S3`) | `21` / `6` / `9` | `S3` (`yuan`) isolated whenever `应/宜/欲/敢/义/毋` appears |
| Rule 2 `如` preservation (`unmapped_yet`) | `6 / 6` (`100%`) | `XZ-ZM-029`, `XZ-ZM-078`, `ZL-10-001`, `ZL-10-008`, `CWS-P1-004`, `WZ5-0207` |
| `FW1` finite→eternal blocked | `1 / 1` | `WZ5-0052` (`历` + `恒`) blocked in `S2` |
| Bare `当` `MetaFork` surfaced | `5 / 5` | `XZ-ZM-111`, `ZL-10-012`, `CWS-P3-009`, `WJZ-P1-095`, `WZ5-0052` |
| Extracted `anonCarrier`s (`?体_<w>`) | `172` | Unregistered words typed as `?体_<w>` (never bare `?ctx`, CJK quotes stripped) |
| Protected atomic idioms | `3` | `是非` (`XZ-ZM-025`), `万物`/`天下` (`WZ5-0052`) |

---

## 3. Adversarial Probe Suite (`N = 28`)

All `28` targeted probes passed (`0` failures across Lean and WASM Op 17):
- **`S3` isolation & anti-overtrigger (`5` probes):** `毋自欺也` (`adv_01`, via `毋` in `s3DirectPatChars` + `negMarkerPatChars`), `义利之辨，不可不察`, `勿以善小而不为`, `愿天下无灾` all route to `yuan (S3)` with `sealable = false`; meta-linguistic `定义明确，语义清晰` strips `定义`/`语义` and stays out of `S3` (`mode = li / S1`).
- **Negation & rhetorical flips (`5` probes):** `见铁索，抓则不稳` and `见飞鸟，抓则不稳` block positive sealing as `QueV` (do not hallucinate positive `DingV` or false `FalseV`); rhetorical `岂不殆哉` and `莫非铁索` do not flip `negated = true`; cross-clause `context="风能拔木"`, `text="风不能移山"` inherits `风` cleanly into `QueV`.
- **`如` preservation & `idiom_drift` (`4` probes):** Traditional/Simplified `如` (`如惡惡臭`, `如履薄冰`) stays verbatim in `unmapped_yet` and `S2`; `自然`, `无为`, `天下`, `非常`, `阴阳`, `动静` are protected as `atomicIdiom`.
- **`FW1` & bare `当` forks (`6` probes):** `昔尝用之，永无败矣` and `历百世而不坠，必常稳` block in `S2` (`fw1_finite_eternal_blocked = true`); bare `当用之` opens unpruned `MetaFork`; `今当抓之` prunes to `当@今[S1]`; `当慎独` prunes to `当@应[S3]`; `铁索稳当` emits zero `MetaFork`.
- **Cross-clause `StepRetired` -> `FalseV` & empty/ASCII bounds (`4` probes):** `见铁索，抓之，索断，抓则稳` emits `FalseV` (`⊥`); `""`, `"！？。，；：\n\t "`, and `"12345 foo\t\n"` all return `EmptyV` (`sealable = false`).
- **P2 hardening boundary probes (`4` probes, `adv_25`–`adv_28`):** `adv_25` strips `「`/`」` cleanly out of `?体_<w>`; `adv_26` (`"探索未知之理"`) emits zero `铁索`/`索` carriers; `adv_27` (`"铁索"`) emits `QueV` with `?pred_missing` and `sealable = false`; `adv_28` (`"此二我執麁故易斷"`) refuses spurious `StepRetired` on unregistered carriers and remains `QueV`.

---

## 4. P2 Defects Resolved in `WENLI-FOLD` & Remaining Finite-Basis Boundaries (`AGENTS.md` Rule 2)

All **5 P2 structural defects** discovered during `WENLI3` blind evaluation have been resolved identically across `WenLiAbduce` (Lean 4) and `wenli_abduce.rs` (`daoli_cgg_wasm.wasm` Op 17):

1. **Resolved — Classical prohibitive `毋` (`adv_01`):** Added `毋` to `s3DirectPatChars` and `negMarkerPatChars`, so `"毋自欺也"` routes cleanly to `yuan (S3)` with `sealable = false` (`witness_wu_zi_qi_s3`).
2. **Resolved — CJK quotation & book marks (`blind_27`–`blind_29`, `blind_33`, `adv_25`):** Added `cjkPunctSkipChars` (`「」『』《》〈〉【】〔〕（）〝〞‘’“”`) to `collectAnonRuns`, eliminating all `?体_」` / `?体_《干` leaks (`anonCarriers` reduced from `177` to `172`).
3. **Resolved — Rare Traditional mappings in `norm0`:** Added 1-to-1 mappings for `異→异`, `麁→粗`, `篤→笃`, `隨→随`, `執→执`, `變→变`, `眾→众` across Lean & Rust while proving `tradToSimpChar_ru` (`如` never mutated).
4. **Resolved — Spurious `StepRetired` & bare `索` over-matching (`CWS-P1-004`, `adv_26`, `adv_28`):** Added `nonRopeSuoWords` / `filterSuoSeeds` so compounds such as `探索` never hallucinate `铁索`; adopted **Option A** gating `StepRetired` on an active **registered** carrier (`!(g.props.contains "unregistered_carrier")`), keeping unregistered metaphysical prose (`"此二我執麁故易斷"`) honestly at `QueV`.
5. **Resolved — Single-carrier predicate gate & JSON `\uXXXX` decode (`adv_27`, `Main.lean`):** Added `hasPredOrWitness` + `?pred_missing` debt (`witness_bare_tiesuo_no_seal`), blocking unpredicated fragments like bare `"铁索"` at `QueV` (`sealable = false`); added zero-axiom `decodeHex4` `\uXXXX` JSON decoding in `Main.lean`.

Remaining honest finite-basis boundaries (`NEVER_CERTIFIED_BY_FINITE_LOGS` / `验 ⊭` / `独 ⊭`):
- Only 1-to-1 character normalization is performed outside the registered idiom/compound tables; unseen Classical Chinese vocabulary outside `norm0` and `seedEntities` stays explicitly typed as `?体_<w>` or `unmapped_yet` (no Cyc-style pre-filled commonsense dictionary).
- `hasPredOrWitness` blocks bare noun/entity fragments without relations or witnesses, while semantic sufficiency over open multi-clause prose remains bounded by finite syntactic debt projection (`验 ⊭`).

---

## 5. Hygiene & Repository Gates

- `check_wen_li_abduce.py`: `OK: WenLiAbduce verified (23 theorems, 126 defs, 22 types, 171 total decls, 149 #print axioms checks = [], 27 golden batch cases, 0 warnings)`.
- `test_wen_li_abduce_tampers.py`: `Summary: 12/12 negative tamper controls rejected as expected`.
- `test_wenli_abduce_wasm.mjs`: `PASS` (`1,635,538 B`, `imports = []`, zero floats, `27/27` golden Lean↔WASM parity, `23/23` Op 17 probes, frozen `daoli_kernel_wasm.wasm` SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9` unchanged).
- `blind_classical_eval.py --lean-jsonl ... --golden-lean-jsonl ...`: `91/91` (`36` blind + `28` adversarial + `27` golden) Lean↔WASM Op 17 exact parity (`errors: []`).
- `test_web_ide_wenli_abduce.mjs`, `test_web_ide_v1.mjs`, `test_web_ide_wen3.mjs`: all `PASS` under Node `--no-maglev` with strict CSP `default-src 'self'`.
- `board.py check`, `check_duplicate_theorems.py --check`, `test_anti_drift_gates.py`, `research.py links`: verified at gate-check time; zero home-path leaks across all files.
