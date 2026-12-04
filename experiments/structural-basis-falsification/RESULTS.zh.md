# 非领域结构基底 P2-2 三项预注册可证伪击穿实验报告

> **总认证状态（Firewall 1 / Rule 2）：** `NEVER_CERTIFIED_BY_FINITE_LOGS`
> **DAG 基线版本：** `schema_version = 2.5.0`
> **实验二集成状态：** `pending_integration` (`standalone_pre_integration`)

---

## 实验一：留出古汉语语料双盲式结构覆盖与零形位击穿测试

覆盖语料：`《墨经》六篇`（`MI1-S-{JS,JX,SS,SX,DQ,XQ}`）+ `《春秋左氏传·宣公》` + `06-CLASSICAL-TEXTS.md` 直接引文。

### 1.1 汇总覆盖对比（总字频 & 古汉语结构虚字 `FW` 覆盖）

| 词集层级 | 词数 | 总字频覆盖 | `FW` 结构虚字覆盖 | 独立字种覆盖 |
|---|---:|---:|---:|---:|
| 现行 DAG 基底 (`baseline_substrate`) | 54 | 28.6% | 53.77% | 3.25% |
| 现行 DAG 闭集 (`baseline_closed_vocab`) | 307 | 36.74% | 63.38% | 12.49% |
| 扩展非领域结构基底（归约前） | 193 | 44.95% | 79.01% | 10.12% |
| **扩展结构基底 + A 级古籍归约** | **193** | **46.67%** (`+18.07 pp`) | **82.05%** (`+28.28 pp`) | **10.34%** |
| 扩展全闭集 + A 级古籍归约 | 429 | 53.95% | 90.51% | 18.77% |

- **A 级共识归约触发总次数：** `380` 次（规则数：复音 `21` + 单字 `45`）
- **B 级争议归约观察哨：** `{"勿": {"count": 4, "proposed_target": "毋之", "evidence_grade": "B_disputed", "counterexample_watch": "带显性宾语或属 FW2 禁止模态边界"}, "弗": {"count": 32, "proposed_target": "不之", "evidence_grade": "B_disputed", "counterexample_watch": "带显性宾语即反例候选 (e.g. 弗+V+O)"}}`

### 1.2 分语料明细

| 语料 | 总汉字词元 | 基线基底覆盖 (`FW`) | 扩展基底+A级归约 (`FW`) | 触发归约数 |
|---|---:|---:|---:|---:|
| 《墨经》六篇（经上/经下/经说上/经说下/大取/小取） | 8384 | 36.07% (`55.74%`) | 57.45% (`84.43%`) | 176 |
| 《春秋左氏传·宣公》（留出叙事语料） | 10700 | 21.62% (`49.76%`) | 37.06% (`79.44%`) | 176 |
| `06-CLASSICAL-TEXTS.md` 直接引文 | 1403 | 37.28% (`63.39%`) | 55.76% (`81.16%`) | 28 |

### 1.3 Rule 2 `unmapped_yet_frontier`（严禁标为「死字」）与零形位探测

- **`deadwood_count`：** `0`（全部逃逸与零命中候选一律标注为 `unmapped_yet`）
- **残余 OOV 字种 / 词元：** `1281` 种 / `9463` 次
- **结构/虚字逃逸前沿（`structural_candidates`，前 15 项）：** `齐`(86), `命`(62), `夫`(57), `去`(46), `吾`(44), `类`(43), `卒`(40), `见`(35), `过`(35), `弗`(32), `举`(31), `犹`(30), `久`(28), `周`(28), `又`(22)

| 语料 | 使动候选 (`使动`) | 意动候选 (`意动`) | 名作状候选 (`名作状`) |
|---|---:|---:|---:|
| `mojing_6` | 13 | 28 | 1 |
| `zuozhuan_xuangong` | 10 | 1 | 2 |
| `ch06_direct_quotes` | 6 | 0 | 2 |

---

## 实验二：Lean Padoa 独立性、归约等价与多义无损编码交叉检验

- **模式：** `standalone_pre_integration` · **状态：** `pending_integration`
- **收据路径：** `experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/structural-basis-verification.json` (`receipt_found = False`)
- **本地归约表校验：** A 级复音 `21` + 单字 `45` · B 级 `2` · 问题 `0`

---

## 实验三：`treatise_40`（40 条）与 `native_kernel_bindings`（61 条）位型与 Firewall-2 全审

- **FW2 双面字监控表（17 字）：** `当则为宜应勿故上而以可必宁微诚信常`
- **v2.6.0 Schema 特性在位情况：** `{"fw2_dual_guard": false, "normative_modals_fw2": false, "three_tier_boundary_law": false, "domain_hijack_registry": false, "classical_reductions": false}`
- **基底未隔离 `当` 警报：** `True`
- **Tier B → Tier C 向上泄漏（`derived` 定义式）：** `6` 项 (`升→选量`, `实→失限验`, `开→补限`, `显→读`, `聚→正率`, `隐→失选`)

| 审计对象 | 总数 | CLEAN | GUARDED_S3 | FW2_ALERT | HIJACK_ALERT |
|---|---:|---:|---:|---:|---:|
| `treatise_40` | 40 | 36 | 4 | 0 | 0 |
| `native_kernel_bindings` | 61 | 57 | 2 | 0 | 2 |

### 3.1 `native_kernel_bindings` 领域劫持 / FW2 警报明细

- `对易即相通` (`K6`, `HIJACK_ALERT`): hijacks=[{'char': '易', 'alias': '对易', 'classification': 'ALIASED_SAFE'}, {'char': '易', 'alias': '对易', 'classification': 'NAKED_DOMAIN_HIJACK_YII'}] fw2=[]
- `非易实证` (`K6`, `HIJACK_ALERT`): hijacks=[{'char': '实', 'alias': '有限实', 'classification': 'PROCESS_OR_COMPOUND_USE'}, {'char': '易', 'alias': '对易', 'classification': 'PROCESS_OR_COMPOUND_USE'}, {'char': '易', 'alias': '对易', 'classification': 'NAKED_DOMAIN_HIJACK_YII'}] fw2=[]
