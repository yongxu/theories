# 非领域结构基底 P2-2 三项预注册可证伪击穿实验报告

> **总认证状态（Firewall 1 / Rule 2）：** `NEVER_CERTIFIED_BY_FINITE_LOGS`
> **DAG 基线版本：** `schema_version = 3.1.0`
> **实验二集成状态：** `PASS` (`integrated_verification`)

---

## 实验一：留出古汉语语料双盲式结构覆盖与零形位击穿测试

覆盖语料：`《墨经》六篇`（`MI1-S-{JS,JX,SS,SX,DQ,XQ}`）+ `《春秋左氏传·宣公》` + `06-CLASSICAL-TEXTS.md` 直接引文。

### 1.1 汇总覆盖对比（总字频 & 域无关结构算子 (FW) 覆盖）

| 词集层级 | 词数 | 总字频覆盖 | 域无关结构算子 (FW) 覆盖 | 独立字种覆盖 |
|---|---:|---:|---:|---:|
| 现行 DAG 基底 (`baseline_substrate`) | 162 | 43.51% | 79.42% | 8.43% |
| 现行 DAG 闭集 (`baseline_closed_vocab`) | 431 | 52.7% | 87.58% | 18.68% |
| 扩展非领域结构基底（归约前） | 279 | 51.53% | 84.06% | 13.93% |
| **扩展结构基底 + A 级古籍归约** | **279** | **53.45%** (`+9.94 pp`) | **87.14%** (`+7.72 pp`) | **14.34%** |
| 扩展全闭集 + A 级古籍归约 | 464 | 57.51% | 90.86% | 20.49% |

- **A 级共识归约触发总次数：** `423` 次（规则数：复音 `22` + 单字 `53`）
- **B 级争议归约观察哨：** `{"勿": {"count": 4, "proposed_target": "毋之", "evidence_grade": "B_disputed", "counterexample_watch": "传世文献大量存在「勿+显性宾语」反例（如「己所不欲，勿施于人」「勿用」），故 A 级表仅单向归约「毋:=勿」，不将「勿」拆作「毋+之」。"}, "弗": {"count": 32, "proposed_target": "不之", "evidence_grade": "B_disputed", "counterexample_watch": "《左传》《墨经》多见「弗+显性宾语」及「弗能+V」（如「弗之许」「弗能胜」），直接构成无例外合音说的实证反例；仅作统计倾向标记，禁止做无损自动改写。"}}`

### 1.2 分语料明细

| 语料 | 总汉字词元 | 基线基底覆盖 (`FW`) | 扩展基底+A级归约 (`FW`) | 触发归约数 |
|---|---:|---:|---:|---:|
| 《墨经》六篇（经上/经下/经说上/经说下/大取/小取） | 8384 | 54.83% (`82.43%`) | 63.28% (`89.36%`) | 201 |
| 《春秋左氏传·宣公》（留出叙事语料） | 10700 | 34.16% (`76.1%`) | 44.53% (`84.72%`) | 192 |
| `06-CLASSICAL-TEXTS.md` 直接引文 | 1403 | 47.18% (`78.3%`) | 62.94% (`86.25%`) | 30 |

### 1.3 Rule 2 `unmapped_yet_frontier`（严禁标为「死字」）与零形位探测

- **`deadwood_count`：** `0`（全部逃逸与零命中候选一律标注为 `unmapped_yet`）
- **残余 OOV 字种 / 词元：** `1253` 种 / `8732` 次
- **结构算子逃逸前沿（`structural_candidates`，前 15 项）：** `齐`(86), `命`(62), `夫`(57), `去`(46), `吾`(44), `类`(43), `卒`(40), `见`(35), `弗`(32), `举`(31), `犹`(30), `久`(28), `周`(28), `当`(27), `又`(22)

| 语料 | 使动候选 (`使动`) | 意动候选 (`意动`) | 名作状候选 (`名作状`) |
|---|---:|---:|---:|
| `mojing_6` | 13 | 28 | 1 |
| `zuozhuan_xuangong` | 10 | 1 | 2 |
| `ch06_direct_quotes` | 6 | 0 | 2 |

---

## 实验二：Lean Padoa 独立性、归约等价与多义无损编码交叉检验

- **模式：** `integrated_verification` · **状态：** `PASS`
- **收据路径：** `experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/structural-basis-verification.json` (`receipt_found = True`)
- **本地归约表校验：** A 级复音 `22` + 单字 `53` · B 级 `2` · 问题 `0`
- **已审计定理数：** `58` · **公理违规：** `0` · **Padoa 缺失：** `[]`

---

## 实验三：`treatise_40`（40 条）与 `native_kernel_bindings`（61 条）位型与 Firewall-2 全审

- **FW2 双面字监控表（17 字）：** `当则为宜应勿故上而以可必宁微诚信常`
- **v2.6.0 Schema 特性在位情况：** `{"fw2_dual_guard": true, "normative_modals_fw2": true, "three_tier_boundary_law": true, "domain_hijack_registry": true, "classical_reductions": true}`
- **基底未隔离 `当` 警报：** `False`
- **Tier B → Tier C 向上泄漏（`derived` 定义式）：** `0` 项 

| 审计对象 | 总数 | CLEAN | GUARDED_S3 | FW2_ALERT | HIJACK_ALERT |
|---|---:|---:|---:|---:|---:|
| `treatise_40` | 40 | 36 | 4 | 0 | 0 |
| `native_kernel_bindings` | 61 | 59 | 2 | 0 | 0 |
