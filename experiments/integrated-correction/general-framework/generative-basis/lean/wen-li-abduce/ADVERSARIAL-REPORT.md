# WENLI3 Adversarial Red-Team & Blind Classical-Chinese Evaluation Report

- **Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`AGENTS.md` Rule 2; `验 ⊭` / `独 ⊭`)
- **Row:** `WENLI3` (`order: 366`, `_process/board/rows/WENLI3.md`)
- **Scope Evaluated:**
  1. **0-Axiom Lean 4 Engine (`WenLiAbduce`):** `WenLiAbduce.{Syntax,Abduce,Theorems,Main}` (`21` theorems, `121` defs, `22` types; `142` `#print axioms` checks `== []`; `0` warnings; `12/12` tamper tests).
  2. **0-Import `#![no_std]` WASM (`daoli_cgg_wasm.wasm` Op 17):** `daoli-wasm/cgg/daoli-cgg/src/wenli_abduce.rs` (`1,621,733 B`, `imports = []`, zero floats; frozen `daoli_kernel_wasm.wasm` unchanged at `178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`).
  3. **Offline Browser IDE (`daoli-wasm/web/`):** Tab `镜 · 文言反推 (WenLi Op 17)` (`test_web_ide_wenli_abduce.mjs`, `test_web_ide_v1.mjs`, `test_web_ide_wen3.mjs`).
  4. **Harness:** `blind_classical_eval.py` (`python3 -B -O` safe, stdlib only).

---

## 1. Differential Parity & Pre-Release Defects Found & Resolved

### 1.1 Lean ↔ WASM Op 17 Exact Differential Parity (`87 / 87 = 100.00%`)
- **Golden suite (`golden_20_cases.json`):** `27 / 27` exact JSON match between `Main.lean --batch` (`golden_lean_outputs.jsonl`) and `daoli_cgg_wasm.wasm` Op 17.
- **Independent Blind + Adversarial suite (`blind_classical_eval.py`):** `60 / 60` (`36` unseen real Classical Chinese sentences + `24` adversarial probes) exact JSON match between `Main.lean --batch` and `daoli_cgg_wasm.wasm` Op 17 (`errors: []`).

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
| Verdict `QueV` (`缺`) / `StepRetired` (`退`) | `35` / `1` | `0` false `DingV` (`定`) seals on ungrounded prose |
| `sealable == true` | `0 / 36` | Appropriately refuses ungrounded classical sealing |
| Mode split (`S1` / `S2` / `S3`) | `21` / `6` / `9` | `S3` (`yuan`) isolated whenever `应/宜/欲/敢/义` appears |
| Rule 2 `如` preservation (`unmapped_yet`) | `6 / 6` (`100%`) | `XZ-ZM-029`, `XZ-ZM-078`, `ZL-10-001`, `ZL-10-008`, `CWS-P1-004`, `WZ5-0207` |
| `FW1` finite→eternal blocked | `1 / 1` | `WZ5-0052` (`历` + `恒`) blocked in `S2` |
| Bare `当` `MetaFork` surfaced | `5 / 5` | `XZ-ZM-111`, `ZL-10-012`, `CWS-P3-009`, `WJZ-P1-095`, `WZ5-0052` |
| Extracted `anonCarrier`s (`?体_<w>`) | `177` | Unregistered words typed as `?体_<w>` (never bare `?ctx`) |
| Protected atomic idioms | `3` | `是非` (`XZ-ZM-025`), `万物`/`天下` (`WZ5-0052`) |

---

## 3. Adversarial Probe Suite (`N = 24`)

All `24` targeted probes passed (`0` failures across Lean and WASM Op 17):
- **`S3` isolation & anti-overtrigger (`5` probes):** `义利之辨，不可不察`, `勿以善小而不为`, `愿天下无灾` all route to `yuan (S3)` with `sealable = false`; meta-linguistic `定义明确，语义清晰` strips `定义`/`语义` and stays out of `S3` (`mode = li / S1`).
- **Negation & rhetorical flips (`5` probes):** `见铁索，抓则不稳` and `见飞鸟，抓则不稳` block positive sealing as `QueV` (do not hallucinate positive `DingV` or false `FalseV`); rhetorical `岂不殆哉` and `莫非铁索` do not flip `negated = true`; cross-clause `context="风能拔木"`, `text="风不能移山"` inherits `风` cleanly into `QueV`.
- **`如` preservation & `idiom_drift` (`4` probes):** Traditional/Simplified `如` (`如惡惡臭`, `如履薄冰`) stays verbatim in `unmapped_yet` and `S2`; `自然`, `无为`, `天下`, `非常`, `阴阳`, `动静` are protected as `atomicIdiom`.
- **`FW1` & bare `当` forks (`6` probes):** `昔尝用之，永无败矣` and `历百世而不坠，必常稳` block in `S2` (`fw1_finite_eternal_blocked = true`); bare `当用之` opens unpruned `MetaFork`; `今当抓之` prunes to `当@今[S1]`; `当慎独` prunes to `当@应[S3]`; `铁索稳当` emits zero `MetaFork`.
- **Cross-clause `StepRetired` -> `FalseV` & empty/ASCII bounds (`4` probes):** `见铁索，抓之，索断，抓则稳` emits `FalseV` (`⊥`); `""`, `"！？。，；：\n\t "`, and `"12345 foo\t\n"` all return `EmptyV` (`sealable = false`).

---

## 4. Honest Failure Boundaries & P2 Observations (`AGENTS.md` Rule 2)

In accordance with Rule 2, the blind evaluation uncovered **5 concrete structural limitations** of the current finite-basis `WenLiAbduce` model (none are Lean↔WASM parity or soundness bugs, and none allow false `DingV` sealing, so all are documented honestly rather than hidden):

1. **Classical prohibitive `毋` missing from `s3DirectTriggers` (`adv_01_s3_wu_self_deceive`):**
   - Input `"毋自欺也"` (`liji-daxue`) is refused sealing (`QueV`) via `anonCarrier`s `?体_毋` / `?体_欺`, **not** via `S3` (`mode` stays `S1` instead of `yuan`), because `毋` is not yet in `s3DirectTriggers` or `negMarkers`.
2. **CJK quotation punctuation leaked into `anonCarrier`s (`blind_27`, `blind_28`, `blind_29`, `blind_33`):**
   - `collectAnonRuns` only skips ASCII (`c.toNat < 128`), `isTrimSpace`, and skip tables; CJK book/quote marks (`《`, `》`, `「`, `」`) are extracted as `?体_」` or `?体_《干` (`WZ5-0052`).
3. **Partial 1-to-1 `tradToSimpChar` coverage on rare Traditional characters:**
   - Characters outside the `tradToSimpChar` table (e.g., `異` in `MJ-J-099` `法異`, `麁` in `CWS-P1-004`, `篤`/`隨` in `WZ5-0052`) remain Traditional inside `normalized_text` and `?体_<w>` slots.
4. **Lexical `StepRetired` / `seedEntities` over-matching on non-physical senses:**
   - In `CWS-P1-004` (`此二我執麁故易斷...`), metaphysical `断` ("easy to sever [attachment]") triggers `retireTriggers` (`StepRetired`, `退`), while `tradToSimpChar` maps `'幹'` -> `'干'` in `WZ5-0052` (`《幹》`). Similarly, bare `索` in non-rope verbs (e.g. `探索`) matches the `索 -> 铁索` seed rule when no prior `activeCarrier` is present.
5. **Single-clause `b0Dynamic` / bare `seedEntity` fragments lack a predicate-sufficiency check:**
   - While ASCII/empty garbage is blocked by `hasSemanticContent`, a single isolated `seedEntity` or `b0Dynamic` char with no relation (e.g., bare `"铁索"`) still satisfies `sealable = true` because `carriers` is non-empty and `debts` is empty. Also, `Main.lean`'s minimal JSON CLI unescaper does not decode `\uXXXX` escapes (callers must pass UTF-8 JSON with `ensure_ascii=False`).

---

## 5. Hygiene & Repository Gates

- `check_wen_li_abduce.py --check-only`: `OK: WenLiAbduce receipt hashes match disk` (`EXACT_LEAN=0`).
- `test_wenli_abduce_wasm.mjs`: `PASS` (`1,621,733 B`, `imports = []`, zero floats, `27/27` golden Lean↔WASM parity, frozen `daoli_kernel_wasm.wasm` SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9` unchanged).
- `test_web_ide_wenli_abduce.mjs`, `test_web_ide_v1.mjs`, `test_web_ide_wen3.mjs`: all `PASS` under Node `--no-maglev` with strict CSP `default-src 'self'`.
- `board.py check`: `errors: []`, `flagged: 0`.
- `check_duplicate_theorems.py --check`: `status: passed`, `ratchet_violations: []`.
- `test_anti_drift_gates.py`: `15/15 OK`.
- `research.py links`: `0` broken links, `0` new oversized links.
- Zero home-path leaks across all `WENLI3` files.
