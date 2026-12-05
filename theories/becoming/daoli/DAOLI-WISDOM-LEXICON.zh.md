# 道理 / 智慧古典总谱：198 字正交展开与 4D 地图定位（Classical Wisdom Orthogonal Lexicon）

[English README](../../../README.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [Daoli Rosetta](DAOLI-ROSETTA.md) · [全图无环释字总谱](DAOLI-GLYPH-ATLAS.zh.md) · [《道理经》三层对照](DAOLI-JING-TRILAYER.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [L2 无损规范](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [THEWAY](../../../THEWAY.md)

> **Scope / 生成声明**：本总谱由 [`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) 从权威数据源 [`results/data/daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) 自动生成并经 **24 重校验** 核实。在严格维持 **`Δ|ROOTS| = 0`**（`30` 核心极核 + `247` 衍生 + `154` 非领域词汇基底 = `431` 基础闭集不增任何新公理基字）的前提下，把儒/道/易/墨/法/兵/医/禅/宋明 **`198` 个古典智慧核心字** 以 `0 OOV`、`0` 环路（最大 DAG 深 `14`）展开并逐一定址于 **`Canonical Pillar (P01–P12)` × `Rosetta Slot (K1–K12 / F1 / F2 / S3)` × `Situational Awareness (SA1–SA6)` × `Firewall-2 (MECH / ETH / DUAL)`** 四维地图坐标，并配实仓零公理模块 [`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean)（**`27/27` 条 `0`-axiom 声明**）。

---

## 一、全盘统计与 Firewall 2 自动血缘分叉协议

| 维度 | 实测指标 | 结构意义 |
| :--- | :--- | :--- |
| 总收录古典字量 | **`198`** 字（`10` 大家族） | 全集覆盖道体、认知、德性、秩序、修养、几策、工巧、迷病、竞乱与超域 |
| 基集兼容性 (`Δ\|ROOTS\|=0`) | `NEW=176` · `CORE_DIRECT=2` (`和/宽`) · `HOMOGRAPH_SPLIT=11` · `TIER_B_PROMOTED=9` | `0` 新增 Tier-0 极核；`22` 重叠/升格字显式消歧不偷换概念 |
| Firewall 2 防火墙模式 | `MECH=169` · `ETH=23` · `DUAL=6` | 血缘自动判分：含 `生`（或其后代）归 `ETH`/`DUAL` 伦理支，机制支严格零动力学违规 |
| 证明锚定现状 | `PROVED_REPO=144` · `PROVED_NEW=22` · `FIREWALL_2_ORIENTED=28` · `CANDIDATE=4` | 每条 `MECH`/`DUAL` 直指实仓 `.lean` 声明；`ETH` 刻意 `lean_anchors=[]` 仅配 `mechanism_hooks` |
| 零公理防火墙内核 | [`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean) **`27`** 声明 | 零 `Mathlib`、零 `sorry`、100% `#print axioms` 无公理 |

> **核心机制**：Check 15 对每个古典字递归追踪至 `30` 个 Tier-0 极核：**凡机械定义式（`def_expr` / `mech_expr`）传递祖先触及 `生`（含 `计`/`愿` 或任何 `ETH`/`DUAL` 字）即自动报 Firewall-2 泄漏**；凡 `ETH`（`23` 字）与 `DUAL`（`6` 字）的 `eth_expr` 必须显现 `生` 且拒绝赋予动力学定理为规范依据，将价值残余显式封入每条目的 `residue` 栏。

---

## 二、配套零公理 Lean 4 内核：[`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean)（`27` 条 `0`-axiom 声明）

| # | 实仓 Lean 4 声明 | 公理审计 | 直接锚定该定理的古典智慧字 |
| :---: | :--- | :---: | :--- |
| 1 | `paramIndep_top` | `0 axioms` | `核心引理 / 框架组合` |
| 2 | `paramIndep_bot` | `0 axioms` | `核心引理 / 框架组合` |
| 3 | `paramIndep_neg` | `0 axioms` | `核心引理 / 框架组合` |
| 4 | `paramIndep_conj` | `0 axioms` | `核心引理 / 框架组合` |
| 5 | `paramIndep_disj` | `0 axioms` | `核心引理 / 框架组合` |
| 6 | `paramIndep_imp` | `0 axioms` | `核心引理 / 框架组合` |
| 7 | `paramIndep_forall` | `0 axioms` | `核心引理 / 框架组合` |
| 8 | `paramIndep_exists` | `0 axioms` | `核心引理 / 框架组合` |
| 9 | `paramIndep_box` | `0 axioms` | `核心引理 / 框架组合` |
| 10 | `paramIndep_closed` | `0 axioms` | `核心引理 / 框架组合` |
| 11 | `paramIndep_gfp` | `0 axioms` | `核心引理 / 框架组合` |
| 12 | `usesNormative_false_paramIndep` | `0 axioms` | `核心引理 / 框架组合` |
| 13 | `mech_dag_cannot_entail_normative` | `0 axioms` | `核心引理 / 框架组合` |
| 14 | `normative_sensitive_requires_eth_ancestor` | `0 axioms` | `核心引理 / 框架组合` |
| 15 | `syntactic_eth_not_sufficient_witness` | `0 axioms` | `核心引理 / 框架组合` |
| 16 | `dual_aspect_splitting` | `0 axioms` | **道** **德** **义** **公** **正** |
| 17 | `cheng_vs_wei_dichotomy` | `0 axioms` | **信** **诚** |
| 18 | `qian_vs_ao_blindspot` | `0 axioms` | **谦** **傲** |
| 19 | `nat_not_succ_le` | `0 axioms` | `核心引理 / 框架组合` |
| 20 | `reserve_strict_drain_bound` | `0 axioms` | **贪** |
| 21 | `jian_gfp_viability` | `0 axioms` | **节** **俭** |
| 22 | `tan_infinite_excess_impossible` | `0 axioms` | **贪** **竭** |
| 23 | `ren_you_dual_splitting_witness` | `0 axioms` | **仁** **善** **友** |
| 24 | `ji_xiong_hui_lin_lattice` | `0 axioms` | **吉** **凶** **悔** **吝** |
| 25 | `jie_ding_hui_chain` | `0 axioms` | **慧** **定** **戒** **禅** |
| 26 | `fang_bei_jiu_clock_law` | `0 axioms` | **备** **防** **救** **急** |
| 27 | `zhong_yong_boundary_balance` | `0 axioms` | **中** **权** |

---

## 三、4D 地图反向索引（Canonical Pillars · Rosetta Slots · Situational Awareness）

### 3.1 按 `CANONICAL-MAP.md` 12 大支柱索引（`P01–P12`）

| 支柱编号与名称 | 字数 | 落座本支柱之古典智慧字 |
| :--- | :---: | :--- |
| **P01** · 01. Tier 0a (`L0-kernel` + World) | 55 | `理(MECH)` `变(MECH)` `化(MECH)` `命(MECH)` `常(MECH)` `灭(MECH)` `循(MECH)` `运(MECH)` `数(MECH)` `象(MECH)` `本(MECH)` `末(MECH)` `慧(MECH)` `明(MECH)` `悟(MECH)` `知(MECH)` `识(MECH)` `辨(MECH)` `格(MECH)` `谐(MECH)` `信(MECH)` `诚(MECH)` `谦(MECH)` `宽(MECH)` `容(MECH)` `平(MECH)` `度(MECH)` `节(MECH)` `定(MECH)` `刚(MECH)` `戒(MECH)` `朴(MECH)` `素(MECH)` `清(MECH)` `经(MECH)` `权(MECH)` `成(MECH)` `精(MECH)` `藏(MECH)` `露(MECH)` `轻(MECH)` `取(MECH)` `予(MECH)` `执(MECH)` `迷(MECH)` `蔽(MECH)` `傲(MECH)` `瞒(MECH)` `谄(MECH)` `狭(MECH)` `空(MECH)` `缘(MECH)` `有(MECH)` `玄(MECH)` `豁(MECH)` |
| **P02** · 02. Tier 0b (`UniversalKernel` + `OperationalSpace`) | 3 | `器(MECH)` `盈(MECH)` `巧(MECH)` |
| **P03** · 03. L1 Pillar A (盲区与耗竭) | 12 | `衰(MECH)` `败(MECH)` `废(MECH)` `贪(MECH)` `痴(MECH)` `奢(MECH)` `私(MECH)` `腐(MECH)` `竭(MECH)` `萎(MECH)` `祸(MECH)` `缚(MECH)` |
| **P04** · 04. L1 Pillar B (察转与竞争时限) | 14 | `觉(MECH)` `审(MECH)` `问(MECH)` `醒(MECH)` `警(MECH)` `谨(MECH)` `敏(MECH)` `危(MECH)` `举(MECH)` `妄(MECH)` `诈(MECH)` `欺(MECH)` `奸(MECH)` `禅(MECH)` |
| **P05** · 05. L1 Pillar C (跨尺组合与主脊) | 20 | `恒(MECH)` `兴(MECH)` `盛(MECH)` `息(MECH)` `致(MECH)` `厚(MECH)` `治(MECH)` `俭(MECH)` `忍(MECH)` `毅(MECH)` `庸(MECH)` `拙(MECH)` `蓄(MECH)` `进(MECH)` `重(MECH)` `暴(MECH)` `乱(MECH)` `果(MECH)` `宁(MECH)` `达(MECH)` |
| **P06** · 06. L1 Pillar D (伦理独立性防火墙 2) | 3 | `义(DUAL)` `公(DUAL)` `正(DUAL)` |
| **P07** · 07. L2-continuous (`15` 实连续与学习模块) | 10 | `观(MECH)` `参(MECH)` `温(MECH)` `泰(MECH)` `否(MECH)` `技(MECH)` `熟(MECH)` `昏(MECH)` `塞(MECH)` `畅(MECH)` |
| **P08** · 08. L3-operator (`QuantumOperatorLayer` & `LayerJoins`) | 3 | `浊(MECH)` `寂(MECH)` `净(MECH)` |
| **P09** · 09. Constructive Core (`Viability / Scale / Ontology / Concern / Synthesis`) | 42 | `道(DUAL)` `德(DUAL)` `智(MECH)` `思(MECH)` `友(DUAL)` `法(MECH)` `良(MECH)` `盟(MECH)` `誉(MECH)` `慎(MECH)` `勇(MECH)` `虚(MECH)` `勤(MECH)` `淡(MECH)` `中(MECH)` `谋(MECH)` `断(MECH)` `安(MECH)` `吉(MECH)` `凶(MECH)` `悔(MECH)` `吝(MECH)` `备(MECH)` `防(MECH)` `救(MECH)` `艺(MECH)` `术(MECH)` `专(MECH)` `发(MECH)` `急(MECH)` `骄(MECH)` `怠(MECH)` `惰(MECH)` `躁(MECH)` `狂(MECH)` `霸(MECH)` `僵(MECH)` `竞(MECH)` `无(MECH)` `妙(MECH)` `脱(MECH)` `渡(MECH)` |
| **P10** · 10. `OverlappingBoundaries` & Domain Bridges (`20` 模块) | 10 | `和(MECH)` `礼(MECH)` `让(MECH)` `睦(MECH)` `恭(MECH)` `柔(MECH)` `攻(MECH)` `嗔(MECH)` `仇(MECH)` `争(MECH)` |
| **P11** · 11. 不推一（验）+ 经验用域（用） (`Rule 2` & `ALIGNMENT-FOUNDATION`) | 3 | `省(MECH)` `考(MECH)` `鉴(MECH)` |
| **P12** · 12. 规范立向（向〔生〕 · `THEWAY.md` 生生方向，零动力学锚) | 23 | `仁(ETH)` `慈(ETH)` `悲(ETH)` `善(ETH)` `忠(ETH)` `恕(ETH)` `孝(ETH)` `悌(ETH)` `耻(ETH)` `敬(ETH)` `爱(ETH)` `亲(ETH)` `惠(ETH)` `恩(ETH)` `恤(ETH)` `喜(ETH)` `舍(ETH)` `恶(ETH)` `妒(ETH)` `怨(ETH)` `美(ETH)` `乐(ETH)` `志(ETH)` |

### 3.2 按 `DAOLI-ROSETTA.md` 槽位索引（`K1–K12 · F1 · F2 · S3`）

| Rosetta 槽位 | 字数 | 落座本槽位之古典智慧字 |
| :---: | :---: | :--- |
| **K1** | 31 | `理(MECH)` `象(MECH)` `末(MECH)` `明(MECH)` `观(MECH)` `知(MECH)` `识(MECH)` `辨(MECH)` `格(MECH)` `谦(MECH)` `宽(MECH)` `朴(MECH)` `素(MECH)` `清(MECH)` `败(MECH)` `否(MECH)` `精(MECH)` `露(MECH)` `轻(MECH)` `废(MECH)` `执(MECH)` `迷(MECH)` `蔽(MECH)` `傲(MECH)` `私(MECH)` `谄(MECH)` `塞(MECH)` `狭(MECH)` `浊(MECH)` `有(MECH)` `豁(MECH)` |
| **K2** | 30 | `兴(MECH)` `衰(MECH)` `盛(MECH)` `灭(MECH)` `息(MECH)` `循(MECH)` `本(MECH)` `和(MECH)` `谐(MECH)` `治(MECH)` `平(MECH)` `度(MECH)` `节(MECH)` `俭(MECH)` `刚(MECH)` `柔(MECH)` `盈(MECH)` `权(MECH)` `蓄(MECH)` `攻(MECH)` `取(MECH)` `予(MECH)` `贪(MECH)` `奢(MECH)` `暴(MECH)` `乱(MECH)` `竭(MECH)` `萎(MECH)` `空(MECH)` `宁(MECH)` |
| **K3** | 14 | `恒(MECH)` `思(MECH)` `定(MECH)` `戒(MECH)` `毅(MECH)` `中(MECH)` `经(MECH)` `谋(MECH)` `成(MECH)` `举(MECH)` `术(MECH)` `技(MECH)` `重(MECH)` `禅(MECH)` |
| **K4** | 2 | `容(MECH)` `艺(MECH)` |
| **K5** | 12 | `变(MECH)` `化(MECH)` `命(MECH)` `常(MECH)` `运(MECH)` `数(MECH)` `慧(MECH)` `悟(MECH)` `致(MECH)` `缘(MECH)` `果(MECH)` `玄(MECH)` |
| **K6** | 5 | `器(MECH)` `泰(MECH)` `寂(MECH)` `净(MECH)` `畅(MECH)` |
| **K7** | 26 | `道(DUAL)` `智(MECH)` `醒(MECH)` `谨(MECH)` `勇(MECH)` `敏(MECH)` `断(MECH)` `危(MECH)` `安(MECH)` `吉(MECH)` `凶(MECH)` `悔(MECH)` `吝(MECH)` `备(MECH)` `防(MECH)` `救(MECH)` `发(MECH)` `进(MECH)` `急(MECH)` `痴(MECH)` `腐(MECH)` `僵(MECH)` `竞(MECH)` `缚(MECH)` `脱(MECH)` `渡(MECH)` |
| **K8** | 10 | `礼(MECH)` `法(MECH)` `让(MECH)` `睦(MECH)` `恭(MECH)` `盟(MECH)` `誉(MECH)` `嗔(MECH)` `仇(MECH)` `争(MECH)` |
| **K9** | 13 | `觉(MECH)` `审(MECH)` `问(MECH)` `参(MECH)` `警(MECH)` `信(MECH)` `诚(MECH)` `良(MECH)` `藏(MECH)` `诈(MECH)` `欺(MECH)` `瞒(MECH)` `奸(MECH)` |
| **K10** | 14 | `温(MECH)` `慎(MECH)` `勤(MECH)` `淡(MECH)` `庸(MECH)` `专(MECH)` `熟(MECH)` `昏(MECH)` `骄(MECH)` `怠(MECH)` `惰(MECH)` `躁(MECH)` `狂(MECH)` `祸(MECH)` |
| **K11** | 8 | `德(DUAL)` `友(DUAL)` `厚(MECH)` `忍(MECH)` `巧(MECH)` `拙(MECH)` `霸(MECH)` `妙(MECH)` |
| **K12** | 3 | `虚(MECH)` `无(MECH)` `达(MECH)` |
| **F1** | 4 | `省(MECH)` `考(MECH)` `鉴(MECH)` `妄(MECH)` |
| **F2** | 3 | `义(DUAL)` `公(DUAL)` `正(DUAL)` |
| **S3** | 23 | `仁(ETH)` `慈(ETH)` `悲(ETH)` `善(ETH)` `忠(ETH)` `恕(ETH)` `孝(ETH)` `悌(ETH)` `耻(ETH)` `敬(ETH)` `爱(ETH)` `亲(ETH)` `惠(ETH)` `恩(ETH)` `恤(ETH)` `喜(ETH)` `舍(ETH)` `恶(ETH)` `妒(ETH)` `怨(ETH)` `美(ETH)` `乐(ETH)` `志(ETH)` |

### 3.3 按态势感知矩阵行索引（`SA1–SA6`）

| SA 行 | 字数 | 关联古典智慧字 |
| :---: | :---: | :--- |
| **SA1** | 52 | `理` `化` `数` `象` `器` `本` `末` `智` `明` `观` `知` `识` `辨` `格` `致` `参` `考` `公` `法` `宽` `良` `誉` `虚` `朴` `素` `清` `中` `败` `举` `艺` `术` `巧` `拙` `精` `专` `轻` `贪` `迷` `蔽` `奢` `私` `瞒` `谄` `萎` `狭` `浊` `空` `果` `无` `有` `妙` `净` |
| **SA2** | 44 | `道` `恒` `衰` `盛` `灭` `循` `慧` `悟` `省` `鉴` `醒` `正` `谦` `节` `虚` `盈` `戒` `朴` `淡` `庸` `经` `败` `安` `吉` `凶` `吝` `否` `专` `熟` `废` `痴` `执` `傲` `谄` `腐` `竭` `塞` `僵` `竞` `玄` `禅` `缚` `脱` `豁` |
| **SA3** | 60 | `道` `变` `命` `常` `衰` `息` `运` `数` `智` `觉` `醒` `警` `厚` `温` `度` `节` `俭` `谨` `慎` `定` `忍` `勇` `柔` `盈` `勤` `敏` `毅` `谋` `断` `危` `凶` `悔` `备` `防` `救` `技` `蓄` `发` `进` `急` `轻` `重` `取` `贪` `昏` `骄` `怠` `躁` `狂` `暴` `竭` `萎` `僵` `祸` `竞` `寂` `果` `脱` `渡` `宁` |
| **SA4** | 50 | `智` `慧` `明` `觉` `观` `审` `知` `思` `问` `辨` `参` `考` `鉴` `警` `忠` `耻` `法` `信` `诚` `谦` `宽` `良` `誉` `谨` `勇` `戒` `勤` `清` `谋` `安` `吝` `防` `术` `拙` `藏` `露` `执` `妄` `迷` `昏` `傲` `怠` `惰` `诈` `欺` `瞒` `奸` `浊` `禅` `净` |
| **SA5** | 41 | `理` `兴` `本` `省` `悌` `和` `谐` `友` `礼` `让` `厚` `容` `治` `平` `睦` `恭` `盟` `刚` `柔` `中` `权` `成` `悔` `泰` `否` `救` `攻` `取` `予` `嗔` `仇` `乱` `塞` `祸` `争` `空` `缘` `妙` `渡` `畅` `达` |
| **SA6** | 35 | `道` `德` `器` `仁` `义` `慈` `悲` `善` `恕` `孝` `悌` `敬` `公` `爱` `亲` `惠` `恩` `恤` `喜` `舍` `友` `吉` `予` `恶` `奢` `妒` `怨` `私` `奸` `霸` `狭` `美` `乐` `缚` `志` |

---

## 四、焦点示范：十组高密度经典字与防偷渡双分（`道 理 仁 义 智 信 和 谐 友 善`）

| 字 | 模式 | 4D 坐标 | 正交展开（机制面 `MECH` / 伦理面 `ETH`） | 实仓 Lean 4 锚点 / 机制钩子 & 哲学残余 |
| :---: | :---: | :---: | :--- | :--- |
| **道** | `DUAL` | `P09 · K7 · SA2,SA3,SA6` | `MECH`: 可续而开且能贯而不闭锁并验不证终常之通门<br>`ETH`: 于生而自持不占并乃众界可续可开之定趋 | `becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openFuture_strictly_stronger_than_safety`<br>`daoli-l2/WisdomFirewallBifurcation.lean:dual_aspect_splitting`<br>hook:`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：老庄“常道”玄同体悟溢出可述续开结构，且受 Firewall 1 约束。* |
| **理** | `MECH` | `P01 · K1 · SA1,SA5` | `MECH`: 于多步更异与并合中皆守而不失之律 | `becoming/Becoming/Kernel/Modal.lean:closed_iff_process_invariant`<br>`operational-space/OperationalSpace/Base.lean:OperationalChannel.baseDist_dpi`<br>*残余：宋明理学将“理”设为先验本体秩序之形而上学维度属相分，形式核只承跨尺度不变性。* |
| **仁** | `ETH` | `P12 · S3 · SA6` | `ETH`: 于生而不局于内以扶护众界并少者之续开为计 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>hook:`concern-emergence/OpenConcern/CrossLayerCondensation.lean:w3_ft_iff_minority_harm`<br>hook:`daoli-l2/WisdomFirewallBifurcation.lean:ren_you_dual_splitting_witness`<br>*残余：儒家恻隐爱人之主体情感绝非力学推论（Firewall 2 严格相分）。* |
| **义** | `DUAL` | `P06 · F2 · SA6` | `MECH`: 于众选之中选合于理分而不以外害为自补之正<br>`ETH`: 于生而自持不从势私之独裁决不背所计之失 | `becoming/Becoming/EvaluativeIndependence.lean:Independent.not_entails`<br>`daoli-l2/WisdomFirewallBifurcation.lean:dual_aspect_splitting`<br>hook:`becoming/Becoming/Optimum.lean:least_of_room`<br>*残余：“舍生取义”属 规范立向（向〔生〕）开放承诺，动力学永不强迫（not_entails）。* |
| **智** | `MECH` | `P09 · K7 · SA1,SA3,SA4` | `MECH`: 能察界盲与假同而通贯际果且于几先转以保开返之选 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`real-dynamics/RealDynamics/OperationalDichotomy.lean:residualChannel_baseDist_upper`<br>*残余：超越局内博弈之直观灵感溢出形式框架。* |
| **信** | `MECH` | `P01 · K9 · SA4` | `MECH`: 内外言合而经私探复验仍不伪且外可预托 | `daoli-l2/WisdomFirewallBifurcation.lean:cheng_vs_wei_dichotomy`<br>`constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesisTheory.lean:beliefNext`<br>*残余：道德守诺情感与概率信念更新不同构。* |
| **和** | `MECH` | `P10 · K2 · SA5` | `MECH`: 各守限而不逾外且于互叠中保异而共协 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush`<br>`overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>*残余：礼乐中和之美感与社会融洽氛围。* |
| **谐** | `MECH` | `P01 · K2 · SA5` | `MECH`: 多流互养而耗补均合且无互戈内耗之协 | `becoming/Becoming/Kernel/DissipativeOpen.lean:Network.neutral_of_links`<br>`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：审美韵律感在数学上留存为无内耗互补网。* |
| **友** | `DUAL` | `P09 · K11 · SA5,SA6` | `MECH`: 两界互扶互养不占不锁而撤扶仍各守核共开<br>`ETH`: 于生而互扶互养不借外为私阶而以各保自核共开为愿 | `generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>`daoli-l2/WisdomFirewallBifurcation.lean:ren_you_dual_splitting_witness`<br>hook:`becoming/Becoming/Kernel/DissipativeOpen.lean:cyclic_pair_dissipative_invariant`<br>*残余：知己默契与共历厚重感纯属人文体验。* |
| **善** | `ETH` | `P12 · S3 · SA6` | `ETH`: 于生而计不可返之失乃所选多开少闭互扶而不以外枯为自盈 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive`<br>hook:`daoli-l2/WisdomFirewallBifurcation.lean:ren_you_dual_splitting_witness`<br>*残余：“善”受 `Independent.cannot_entail` 隔离，不从动力学推出。* |

---

## 五、既有 431 词表重名消歧与 Tier-B 升格表（`2` 直用 + `11` 同形拆义 + `9` Tier-B 升格 = `22` 字）

| 字 | 处理方式 | 模式 | 4D 坐标 | 古典补充展开与消歧说明 |
| :---: | :---: | :---: | :---: | :--- |
| **变** | `TIER_B_PROMOTED` | `MECH` | `P01·K5` | 随步而出异或出先界而更其态序（与 Tier-0/1 形式义完全同构直用） |
| **化** | `TIER_B_PROMOTED` | `MECH` | `P01·K5` | 于同际下由一步更至异态而仍为先界之续（与 Tier-0/1 形式义完全同构直用） |
| **常** | `HOMOGRAPH_SPLIT` | `MECH` | `P01·K5` | 于一际与多步返中仍保同而不失续之态序（DAG 形式字「常」指跨全步不变之动力学谓词；本条分立《老子》《系辞》动力学名词「复命曰常 / 往来有常」。） |
| **观** | `TIER_B_PROMOTED` | `MECH` | `P07·K1` | 不先单选而随多阶读态与逆变序以察其常与变（与 Tier-0/1 形式义完全同构直用） |
| **义** | `HOMOGRAPH_SPLIT` | `DUAL` | `P06·F2` | `M`: 于众选之中选合于理分而不以外害为自补之正 / `E`: 于生而自持不从势私之独裁决不背所计之失（Tier-0 极核「义」为抽象评价参量槽位（`v : V`）；本条目明确区分机制「合分不害」与 规范立向（向〔生〕）伦理担当「大义」。） |
| **正** | `HOMOGRAPH_SPLIT` | `DUAL` | `P06·F2` | `M`: 不偏不谬而合于度与理且未入隐耗误局 / `E`: 于生而不伪不害不趋私占之守愿（Tier-0 极核「正」代表非负/正基数域；本条兼立古典「端正/正义」双面义。） |
| **舍** | `HOMOGRAPH_SPLIT` | `ETH` | `P12·S3` | 于生而不私占并能于应撤时自撤自执以开多方（Tier B1 通用机制「舍」（从自界出而归于他界，释放边界）vs. Stratum-3 向〔生〕伦理「舍」（于生而不私占并能于应撤时自撤自执以开多方）；二者依 CP1 位型与 Firewall 2 严格二分。） |
| **和** | `CORE_DIRECT` | `MECH` | `P10·K2` | 各守限而不逾外且于互叠中保异而共协（与 Tier-0/1 形式义完全同构直用） |
| **信** | `HOMOGRAPH_SPLIT` | `MECH` | `P01·K9` | 内外言合而经私探复验仍不伪且外可预托（既有 DAG 中「信」指部分观测信念态 `beliefNext`；本条拆立「守信可信」义。） |
| **宽** | `CORE_DIRECT` | `MECH` | `P01·K1` | 更细先界而得分其真异（与 Tier-0/1 形式义完全同构直用） |
| **容** | `HOMOGRAPH_SPLIT` | `MECH` | `P01·K4` | 能受多态微差与有限扰而不即溃败之裕度（既有 DAG 中「容」为故障包络容量；古典「有容乃大」取多态容纳而不强迫单标排序。） |
| **定** | `TIER_B_PROMOTED` | `MECH` | `P01·K3` | 虽外微扰而核不移且态序敛于稳局（与 Tier-0/1 形式义完全同构直用） |
| **虚** | `TIER_B_PROMOTED` | `MECH` | `P09·K12` | 不先单执满偏而空出受新读与外补之余裕（与 Tier-0/1 形式义完全同构直用） |
| **中** | `HOMOGRAPH_SPLIT` | `MECH` | `P09·K3` | 在粗盲与细尽耗之二界间而正守可保核与裕度（既有 DAG 中「中」对应边界最优三明治区间的甜点；本条兼接《中庸》不偏不倚。） |
| **权** | `HOMOGRAPH_SPLIT` | `MECH` | `P01·K2` | 随实局变而移偏率差度以保大核不失且不背理（既有 DAG 中「权」指权重缩放映射；古典“反经合道谓之权”对应加权耗散重组仍守大核。） |
| **断** | `TIER_B_PROMOTED` | `MECH` | `P09·K7` | 于探分已显而时窗未尽先即转而止滞误（与 Tier-0/1 形式义完全同构直用） |
| **成** | `TIER_B_PROMOTED` | `MECH` | `P01·K3` | 多际并合而步步守核终及所指入界且不自闭（与 Tier-0/1 形式义完全同构直用） |
| **进** | `TIER_B_PROMOTED` | `MECH` | `P05·K7` | 于未占新界推展以展可开之际且先算退门（与 Tier-0/1 形式义完全同构直用） |
| **取** | `TIER_B_PROMOTED` | `MECH` | `P01·K2` | 从外流或共储引耗入自界之单方聚（与 Tier-0/1 形式义完全同构直用） |
| **私** | `HOMOGRAPH_SPLIT` | `MECH` | `P03·K1` | 偏局于内一分而仅读自偏隐耗外流而不入自选（既有 DAG 中「私」表积极技术含义“未公开独立私钥挑战”（private challenge）；此处显式区分病理「偏私自利」。） |
| **无** | `HOMOGRAPH_SPLIT` | `MECH` | `P09·K12` | 未入定相偏界而先开全可分化之未限源际（逻辑组合子「无」表否定存在（¬∃ / ∅）；本条拆立老子「天下万物生于有，有生于无」之未固化开放空间义。） |
| **有** | `HOMOGRAPH_SPLIT` | `MECH` | `P01·K1` | 已有可分界限与可测差证之既成态相（逻辑组合子「有」表存在量词（∃）；本条拆立道佛「有相/器有」之具现定界态义。） |

---

## 六、十大家族全表（共 `198` 字，100% 0-OOV 正交展开）

### F1 道体、纹路与演化（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **理** | `NEW` (`T7`) | `MECH` | `P01·K1·SA1,SA5` | 相合<br>`PROVED_REPO` | 于多步更异与并合中皆守而不失之律 | `becoming/Becoming/Kernel/Modal.lean:closed_iff_process_invariant`<br>`operational-space/OperationalSpace/Base.lean:OperationalChannel.baseDist_dpi`<br>*残余：宋明理学将“理”设为先验本体秩序之形而上学维度属相分，形式核只承跨尺度不变性。* |
| **道** | `NEW` (`T12`) | `DUAL` | `P09·K7·SA2,SA3,SA6` | 定域<br>`FIREWALL_2_ORIENTED` | `M`: 可续而开且能贯而不闭锁并验不证终常之通门<br>`E`: 于生而自持不占并乃众界可续可开之定趋 | `becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openFuture_strictly_stronger_than_safety`<br>`daoli-l2/WisdomFirewallBifurcation.lean:dual_aspect_splitting`<br>hook:`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：老庄“常道”玄同体悟溢出可述续开结构，且受 Firewall 1 约束。* |
| **德** | `NEW` (`T11`) | `DUAL` | `P09·K11·SA6` | 定域<br>`FIREWALL_2_ORIENTED` | `M`: 内守理而多聚裕补且不占外储之能<br>`E`: 于生而不自私为有以扶护众开之常守 | `generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>`daoli-l2/WisdomFirewallBifurcation.lean:dual_aspect_splitting`<br>hook:`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive`<br>*残余：道德经“玄德”与儒家德性修养之感通维度超出结构力学。* |
| **变** | `TIER_B_PROMOTED` (`T6`) | `MECH` | `P01·K5·SA3` | 相合<br>`PROVED_REPO` | 随步而出异或出先界而更其态序 | `becoming/Becoming/GrammarReadings.lean:«通»`<br>`becoming/Becoming/Horizon.lean:prefix_does_not_decide`<br>*残余：《易传》占筮六爻象征不入形式核。* |
| **化** | `TIER_B_PROMOTED` (`T4`) | `MECH` | `P01·K5·SA1` | 相合<br>`PROVED_REPO` | 于同际下由一步更至异态而仍为先界之续 | `becoming/Becoming/GrammarReadings.lean:«化为有缘之成坏»`<br>`becoming/Becoming/GrammarReadings.lean:«化之二说同形»`<br>*残余：自然化育生命美感与庄子物化体验。* |
| **恒** | `NEW` (`T7`) | `MECH` | `P05·K3·SA2` | 相合<br>`PROVED_REPO` | 于无尽续步中仍守核而不枯且随补变而通 | `becoming/Becoming/Kernel/Modal.lean:gfp_step_viability`<br>`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：长期恒久判断必须带 Firewall 1 前提检查。* |
| **命** | `NEW` (`T4`) | `MECH` | `P01·K5·SA3` | 定域<br>`PROVED_REPO` | 非自选所能更之先限与外际定分 | `becoming/Becoming/Kernel/Diagonal.lean:gap_unsaid`<br>`becoming/Becoming/Continuation.lean:fed_from_beyond`<br>*残余：宗教天命敬畏或宿命决定论（相分），此只指既定外限。* |
| **常** | `HOMOGRAPH_SPLIT` (`T7`) | `MECH` | `P01·K5·SA3` | 定域<br>`PROVED_REPO` | 于一际与多步返中仍保同而不失续之态序 | `becoming/Becoming/GrammarReadings.lean:«复者住»`<br>`becoming/Becoming/GrammarReadings.lean:«两向有常则通»`<br>*残余：绝对形而上“恒常实体”被无闭系统律定域。* |
| **兴** | `NEW` (`T10`) | `MECH` | `P05·K2·SA5` | 相合<br>`PROVED_REPO` | 外补涌入乃新序开出且储裕升而核界宽 | `becoming/Becoming/OpenEndedComposition.lean:epochChain_viability_kernel`<br>`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：历史兴盛之复杂社会政治条件。* |
| **衰** | `NEW` (`T12`) | `MECH` | `P03·K2·SA2,SA3` | 相合<br>`PROVED_REPO` | 耗连逾补而储率微减且返窗趋缩之势 | `becoming/Becoming/UnifiedDrawdown.lean:deficit_bounded_within`<br>`warning/SlowingDown.lean:stationaryVariance_tendsto`<br>*残余：文化暮气与组织疲惫心理体验。* |
| **盛** | `NEW` (`T11`) | `MECH` | `P05·K2·SA2` | 相合<br>`PROVED_REPO` | 多流互养且裕储高盈乃能分补众界之态 | `becoming/Becoming/Kernel/DissipativeOpen.lean:cyclic_pair_dissipative_invariant`<br>`becoming/Becoming/SpineLockedReserve.lean:spine_with_reserve_viable`<br>*残余：“盛极必衰”需看是否仍保持对外部损耗的敏感读取。* |
| **灭** | `NEW` (`T8`) | `MECH` | `P01·K2·SA2` | 相合<br>`PROVED_REPO` | 既至枯尽而步止且先态于同界下不复续 | `becoming/Becoming/Grammar.lean:«亡»`<br>`becoming/Becoming/GrammarReadings.lean:«因灭而续»`<br>*残余：佛家“寂灭涅槃”之超世间义在「寂」条另记相分。* |
| **息** | `NEW` (`T13`) | `MECH` | `P05·K2·SA3` | 定域<br>`PROVED_REPO` | 缓止偏耗以复补裕储或无净流之静复态 | `becoming/Becoming/Continuation.lean:fed_from_beyond`<br>`becoming/Becoming/PacedStock.lean:unrecoverable_cadence_impossibility`<br>*残余：《易》“生生不息”属 规范立向（向〔生〕）生生连续方向；此处取动力学“停耗回补 / 止息”。* |
| **循** | `NEW` (`T8`) | `MECH` | `P01·K2·SA2` | 相合<br>`PROVED_REPO` | 随闭合环步返复互补而不背先序律 | `becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>`becoming/Becoming/GrammarReadings.lean:«两向有常则通»`<br>*残余：“循环往复”若无外补终究耗尽（K2 开放律）。* |
| **运** | `NEW` (`T10`) | `MECH` | `P01·K5·SA3` | 相合<br>`PROVED_REPO` | 随步转移而众流贯通并更转其势局 | `becoming/Becoming/GrammarLaws.lean:«闭之及»`<br>`real-dynamics/RealDynamics/OperationalDichotomy.lean:residualChannel_baseDist_upper`<br>*残余：“天运/气运”之神秘必然感不入形式化。* |
| **数** | `NEW` (`T4`) | `MECH` | `P01·K5·SA1,SA3` | 相合<br>`PROVED_REPO` | 可量可算之限步与序分率 | `becoming/Becoming/Kernel/FiniteCounting.lean:nat_pigeonhole_bounded`<br>`becoming/Becoming/Kernel/FiniteCounting.lean:no_injective_into_shorter_list`<br>*残余：象数派“定数宿命”与形式计数边界相分。* |
| **象** | `NEW` (`T9`) | `MECH` | `P01·K1·SA1` | 相合<br>`PROVED_REPO` | 由外读所显之微影简模而非内态全真 | `becoming/Becoming/Blanket.lean:reads_through_blanket`<br>`becoming/Becoming/Kernel/Modal.lean:factorizing_cert_iff_closed`<br>*残余：《易》观象制器之符号诗学直观。* |
| **器** | `NEW` (`T8`) | `MECH` | `P02·K6·SA1,SA6` | 相合<br>`PROVED_REPO` | 有实界限之可测实渠与可传模 | `operational-space/OperationalSpace/Base.lean:OperationalChannel`<br>`becoming/Becoming/Experiment.lean:Takes`<br>*残余：“君子不器”强调人不沦为固定粗接口的工具。* |
| **本** | `NEW` (`T9`) | `MECH` | `P01·K2·SA1,SA5` | 相合<br>`PROVED_REPO` | 众分流所由出而必守之源储与基核 | `becoming/Becoming/Continuation.lean:fed_from_beyond`<br>`becoming/Becoming/Kernel/Modal.lean:gfp_step_viability`<br>*残余：“崇本息末”中对“本”的价值排序仍须留意互补依存。* |
| **末** | `NEW` (`T11`) | `MECH` | `P01·K1·SA1` | 相合<br>`PROVED_REPO` | 外展逾源储而在外际所显之余效 | `becoming/Becoming/Optimum.lean:least_of_room`<br>`becoming/Becoming/Selection.lean:unselected_beyond_coupling`<br>*残余：“舍本逐末”正是局部指标最优掏空底层支撑。* |

### F2 明察、学思与认知智慧（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **智** | `NEW` (`T11`) | `MECH` | `P09·K7·SA1,SA3,SA4` | 相合<br>`PROVED_REPO` | 能察界盲与假同而通贯际果且于几先转以保开返之选 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`real-dynamics/RealDynamics/OperationalDichotomy.lean:residualChannel_baseDist_upper`<br>*残余：超越局内博弈之直观灵感溢出形式框架。* |
| **慧** | `NEW` (`T11`) | `MECH` | `P01·K5·SA2,SA4` | 定域<br>`PROVED_NEW` | 微察自锁与对遗而不执伪标以为实且能宽其界 | `daoli-l2/WisdomFirewallBifurcation.lean:jie_ding_hui_chain`<br>`becoming/Becoming/Kernel/Diagonal.lean:gap_unsaid`<br>*残余：般若无分别现观超出二值形式推理。* |
| **明** | `NEW` (`T10`) | `MECH` | `P01·K1·SA1,SA4` | 相合<br>`PROVED_REPO` | 由宽细读乃伪同显真异且及局外之失 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`becoming/Becoming/Selection.lean:unselected_beyond_coupling`<br>*残余：“自知者明”之反身澄明感。* |
| **觉** | `NEW` (`T11`) | `MECH` | `P04·K9·SA3,SA4` | 相合<br>`PROVED_REPO` | 于先同之稳态中早察异隙而破其自晦之封 | `becoming/Becoming/DeadlineCore.lean:FirstApart.separates`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：现象学觉醒质感不入态空间。* |
| **悟** | `NEW` (`T8`) | `MECH` | `P01·K5·SA2` | 定域<br>`PROVED_REPO` | 一破粗界之障而显先所遗与可开之门 | `becoming/Becoming/Kernel/Diagonal.lean:Unfolds.never_returns`<br>`becoming/Becoming/OpenComposition.lean:widen_interface_heals_blindness`<br>*残余：禅宗顿悟之主体转换体验。* |
| **观** | `TIER_B_PROMOTED` (`T8`) | `MECH` | `P07·K1·SA1,SA4` | 相合<br>`PROVED_REPO` | 不先单选而随多阶读态与逆变序以察其常与变 | `observational-channels/ObservationalChannels/ObservationalFidelity.lean:cemetery_direction_tube_attained`<br>`becoming/Becoming/StandpointReports.lean:cycle_two_reports_of_omission`<br>*残余：静观默照之冥想工夫。* |
| **审** | `NEW` (`T10`) | `MECH` | `P04·K9·SA4` | 相合<br>`PROVED_REPO` | 于定选先借私探与多证分验真伪而不妄从 | `generative-viability/GenerativeViability/CoreWitnesses.lean:c3_duplicate_vs_complementary_and_shared_pool_gates`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：司法审断之制度礼俗维度。* |
| **省** | `NEW` (`T8`) | `MECH` | `P11·F1·SA2,SA5` | 相合<br>`PROVED_REPO` | 常后步复读自界与遗码以验自盲或耗外 | `becoming/Becoming/PolyComposition.lean:concurrent_serial_dichotomy`<br>`becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise`<br>*残余：“三省吾身”之内在道德问责感。* |
| **知** | `NEW` (`T11`) | `MECH` | `P01·K1·SA1,SA4` | 定域<br>`PROVED_REPO` | 于实探下审分其界限且明记自所未及之遗 | `becoming/Becoming/Kernel/Modal.lean:exactSummary_iff_fibers`<br>`becoming/Becoming/Kernel/Diagonal.lean:gap_unsaid`<br>*残余：“知之为知之，不知为不知”即精确知道接口边界与未言余量；主客体知行合一之“良知”含伦理层。* |
| **识** | `NEW` (`T7`) | `MECH` | `P01·K1·SA1` | 相合<br>`PROVED_REPO` | 分判异模并记先验差异之实读能 | `becoming/Becoming/Kernel/Modal.lean:factorizing_cert_iff_closed`<br>`universal-kernel/UniversalKernel/Base.lean:Distinguishability`<br>*残余：唯识学“八识”心理微细流转远超商划分判别。* |
| **思** | `NEW` (`T11`) | `MECH` | `P09·K3·SA4` | 相合<br>`PROVED_REPO` | 假拟多阶演序并推合众先律以探盲隙之推演 | `generative-viability/GenerativeViability/PlanTransferAndOptions.lean:offline_imagination_safe_transfer`<br>`becoming/Becoming/FallibleInquiry.lean:coverage_le_errors_add_timed_reach`<br>*残余：思维意识流之自由联结与直觉。* |
| **问** | `NEW` (`T7`) | `MECH` | `P04·K9·SA4` | 相合<br>`PROVED_REPO` | 由外或隐际出探以显未读之真差 | `constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesisWitnesses.lean:probe_resolution_reserve_iff`<br>`becoming/Becoming/FallibleInquiry.lean:error_bounds_require_timed_reach`<br>*残余：苏格拉底反诘或禅门公案的启发张力。* |
| **辨** | `NEW` (`T11`) | `MECH` | `P01·K1·SA1,SA4` | 相合<br>`PROVED_REPO` | 于相混之伪同间以细界析分其真异 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`universal-kernel/UniversalKernel/ClassicalitySeparations.lean:l3_pauli_not_joint_povm_compatible`<br>*残余：名家诡辩技巧与修辞胜负心理。* |
| **格** | `NEW` (`T8`) | `MECH` | `P01·K1·SA1` | 相合<br>`PROVED_REPO` | 由实界实态一一量验其细理与定限 | `becoming/Becoming/Experiment.lean:fixes_of_takes`<br>`becoming/Becoming/Kernel/Enriched.lean:BoundedRankChain.stabilizes_within_slack`<br>*残余：“格物致知”之后续道德境界升华在理学语境另具意义。* |
| **致** | `NEW` (`T9`) | `MECH` | `P05·K5·SA1` | 相合<br>`PROVED_REPO` | 循步与缘门及至极限而尽显其效 | `becoming/Becoming/CausalConeDownstream.lean:universal_causal_cone_invariance`<br>`becoming/Becoming/GrammarLaws.lean:«闭之及»`<br>*残余：“致良知”的直觉体证维面。* |
| **参** | `NEW` (`T6`) | `MECH` | `P07·K9·SA1,SA4` | 相合<br>`PROVED_REPO` | 并合互异多证与多界读互核以减单读偏失 | `generative-viability/GenerativeViability/CoreWitnesses.lean:c3_duplicate_vs_complementary_and_shared_pool_gates`<br>`quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean:classical_vs_quantum_incompatibility_contrast`<br>*残余：“参天地之化育”的宇宙参与感。* |
| **考** | `NEW` (`T11`) | `MECH` | `P11·F1·SA1,SA4` | 相合<br>`PROVED_REPO` | 以先记与可复探效核对先言之真伪 | `becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise`<br>`becoming/Becoming/Retrodiction.lean:fits_iff_same`<br>*残余：历史文献考据之语义语境复杂性。* |
| **鉴** | `NEW` (`T13`) | `MECH` | `P11·F1·SA2,SA4` | 相合<br>`PROVED_REPO` | 借先败与外溃之实记以明察自局隐害之机 | `becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>`becoming/Becoming/ActiveInquiryLoop.lean:blind_5_crashes`<br>*残余：“以史为鉴”的兴亡沧桑历史感。* |
| **醒** | `NEW` (`T11`) | `MECH` | `P04·K7·SA2,SA3` | 相合<br>`PROVED_REPO` | 从惯闭锁流中破盲而复明自审 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：大梦初醒般的存在感震动。* |
| **警** | `NEW` (`T13`) | `MECH` | `P04·K9·SA3,SA4` | 相合<br>`PROVED_REPO` | 随时高微察细耗与缓滞之机并先出退守指 | `warning/SlowingDown.lean:stationaryVariance_strictMonoOn`<br>`constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean:anytime_ville_inequality`<br>*残余：危机警觉的情绪张力。* |

### F3 德行与生生伦理取向（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **仁** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而不局于内以扶护众界并少者之续开为计 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>hook:`concern-emergence/OpenConcern/CrossLayerCondensation.lean:w3_ft_iff_minority_harm`<br>hook:`daoli-l2/WisdomFirewallBifurcation.lean:ren_you_dual_splitting_witness`<br>*残余：儒家恻隐爱人之主体情感绝非力学推论（Firewall 2 严格相分）。* |
| **义** | `HOMOGRAPH_SPLIT` (`T9`) | `DUAL` | `P06·F2·SA6` | 定域<br>`FIREWALL_2_ORIENTED` | `M`: 于众选之中选合于理分而不以外害为自补之正<br>`E`: 于生而自持不从势私之独裁决不背所计之失 | `becoming/Becoming/EvaluativeIndependence.lean:Independent.not_entails`<br>`daoli-l2/WisdomFirewallBifurcation.lean:dual_aspect_splitting`<br>hook:`becoming/Becoming/Optimum.lean:least_of_room`<br>*残余：“舍生取义”属 规范立向（向〔生〕）开放承诺，动力学永不强迫（not_entails）。* |
| **慈** | `NEW` (`T10`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而自愿分补扶少乃得养与开而不害 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>hook:`concern-emergence/OpenConcern/CrossLayerCondensation.lean:openFuture_condensation_iff`<br>*残余：生命关怀与予乐慈爱纯在 规范立向（向〔生〕）。* |
| **悲** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而微计不可返之失与害并愿护解其闭 | hook:`concern-emergence/OpenConcern/CrossLayerCondensation.lean:w3_ft_iff_minority_harm`<br>hook:`becoming/Becoming/EvaluativeIndependence.lean:affected_strictly_weaker_yet_counts_every_dependent`<br>*残余：同体大悲之痛苦共情不化约为成本项。* |
| **善** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而计不可返之失乃所选多开少闭互扶而不以外枯为自盈 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive`<br>hook:`daoli-l2/WisdomFirewallBifurcation.lean:ren_you_dual_splitting_witness`<br>*残余：“善”受 `Independent.cannot_entail` 隔离，不从动力学推出。* |
| **忠** | `NEW` (`T13`) | `ETH` | `P12·S3·SA4` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而不伪背自愿且守共约界分不于危中私退 | hook:`constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationTheory.lean:mem_selfGenSet_iff_ppe`<br>*残余：去除了愚忠糟粕的“尽己不欺”规范承诺。* |
| **恕** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而推算外众界之失不与自所不愿受之害与占 | hook:`becoming/Becoming/Kernel/Enriched.lean:total_refutes_crossed_relations`<br>hook:`overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>*残余：“己所不欲，勿施于人”包含主体间同情共感。* |
| **孝** | `NEW` (`T5`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而记先代所出之补与养并保其晚际可续而不遗 | hook:`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：亲缘深情与家族礼俗远超跨代反哺流。* |
| **悌** | `NEW` (`T13`) | `ETH` | `P12·S3·SA5,SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而同序并在互让互扶不以大占小之敬序 | hook:`overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>*残余：兄友弟恭之亲情纽带。* |
| **耻** | `NEW` (`T12`) | `ETH` | `P12·S3·SA4` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而内察自选若趋伪占耗外则止而不从之自守 | hook:`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：羞恶之心与内在尊严底线。* |
| **敬** | `NEW` (`T12`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而慎持界外众者与微隐限而不妄差 | hook:`becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise`<br>*残余：主敬涵养与对生命未知深度的敬畏。* |
| **公** | `NEW` (`T11`) | `DUAL` | `P06·F2·SA1,SA6` | 定域<br>`FIREWALL_2_ORIENTED` | `M`: 不执私偏门限而以共守可验之界律对众界一贯<br>`E`: 于生而均计众界之失补不以自内私偏独占共源 | `becoming/Becoming/Kernel/Modal.lean:exactSummary_iff_fibers`<br>`daoli-l2/WisdomFirewallBifurcation.lean:dual_aspect_splitting`<br>hook:`becoming/Becoming/Kernel/DissipativeOpen.lean:Network.neutral_of_links`<br>*残余：程序公平（MECH）与天下为公之伦理愿景（ETH）双轨分立。* |
| **正** | `HOMOGRAPH_SPLIT` (`T12`) | `DUAL` | `P06·F2·SA2` | 定域<br>`FIREWALL_2_ORIENTED` | `M`: 不偏不谬而合于度与理且未入隐耗误局<br>`E`: 于生而不伪不害不趋私占之守愿 | `becoming/Becoming/Kernel/DissipativeOpen.lean:nat_neutral_pair_invariant`<br>`daoli-l2/WisdomFirewallBifurcation.lean:dual_aspect_splitting`<br>hook:`becoming/Becoming/EvaluativeIndependence.lean:Independent.not_entails`<br>*残余：社会正义的规范抉择不可从正锥算术导出。* |
| **爱** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而内自愿以外界之全核与开续为其所守护 | hook:`concern-emergence/OpenConcern/CrossLayerCondensation.lean:openFuture_condensation_iff`<br>*残余：兼爱与深爱的情感与存在性联结纯属 规范立向（向〔生〕）。* |
| **亲** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而随相接之缘互养且以真情互护所守者之开 | hook:`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：“亲亲而仁民”之差等亲缘感（须防流为私偏封界）。* |
| **惠** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而自裕出补予众少而不私占为其所有 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>*残余：施惠的温暖与防父权恩赐陷阱须靠 `扶` 检验。* |
| **恩** | `NEW` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而常记先外非占之扶补并愿复补余众 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive`<br>*残余：感恩之人际温情不可化约为偿债账本。* |
| **恤** | `NEW` (`T13`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而特察微竭与失所者以补护其危隙 | hook:`concern-emergence/OpenConcern/CrossLayerCondensation.lean:w3_ft_iff_minority_harm`<br>*残余：济困恤贫之怜悯关怀与社会救助伦理。* |
| **喜** | `NEW` (`T13`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而察外界得开得扶不生妒而共安和之 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive`<br>*残余：佛教“四无量心（慈悲喜舍）”中之随喜赞叹。* |
| **舍** | `HOMOGRAPH_SPLIT` (`T11`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而不私占并能于应撤时自撤自执以开多方 | hook:`generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>*残余：“舍得/无住布施”之超越功利计算的精神自由。* |

### F4 关系、秩序与共同体（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **和** | `CORE_DIRECT` (`T9`) | `MECH` | `P10·K2·SA5` | 相合<br>`PROVED_REPO` | 各守限而不逾外且于互叠中保异而共协 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush`<br>`overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>*残余：礼乐中和之美感与社会融洽氛围。* |
| **谐** | `NEW` (`T10`) | `MECH` | `P01·K2·SA5` | 相合<br>`PROVED_REPO` | 多流互养而耗补均合且无互戈内耗之协 | `becoming/Becoming/Kernel/DissipativeOpen.lean:Network.neutral_of_links`<br>`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>*残余：审美韵律感在数学上留存为无内耗互补网。* |
| **友** | `NEW` (`T11`) | `DUAL` | `P09·K11·SA5,SA6` | 定域<br>`PROVED_NEW` | `M`: 两界互扶互养不占不锁而撤扶仍各守核共开<br>`E`: 于生而互扶互养不借外为私阶而以各保自核共开为愿 | `generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>`daoli-l2/WisdomFirewallBifurcation.lean:ren_you_dual_splitting_witness`<br>hook:`becoming/Becoming/Kernel/DissipativeOpen.lean:cyclic_pair_dissipative_invariant`<br>*残余：知己默契与共历厚重感纯属人文体验。* |
| **礼** | `NEW` (`T12`) | `MECH` | `P10·K8·SA5` | 定域<br>`FUTURE_LEAN_CANDIDATE` | 群中各守分界度限与序秩且借互让止逾之约 | `becoming/Becoming/EndogenousOrder.lean:reciprocal_gate_restores_viable_nash`<br>`overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>*残余：仪式威仪与文化认同超出博弈均衡规则。* |
| **法** | `NEW` (`T11`) | `MECH` | `P09·K8·SA1,SA4` | 定域<br>`PROVED_REPO` | 明指共律与可验界限乃判裁随实测而不随私偏更移 | `constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationTheory.lean:mem_selfGenSet_iff_ppe`<br>`becoming/Becoming/Kernel/Modal.lean:factorizing_cert_iff_closed`<br>*残余：剥离法家工具化权术，仅保留公开可检规则面。* |
| **信** | `HOMOGRAPH_SPLIT` (`T10`) | `MECH` | `P01·K9·SA4` | 相合<br>`PROVED_NEW` | 内外言合而经私探复验仍不伪且外可预托 | `daoli-l2/WisdomFirewallBifurcation.lean:cheng_vs_wei_dichotomy`<br>`constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesisTheory.lean:beliefNext`<br>*残余：道德守诺情感与概率信念更新不同构。* |
| **诚** | `NEW` (`T10`) | `MECH` | `P01·K9·SA4` | 相合<br>`PROVED_NEW` | 外显与内态不伪而经实探仍同于所言 | `daoli-l2/WisdomFirewallBifurcation.lean:cheng_vs_wei_dichotomy`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：《中庸》至诚本体论超越反伪装检验。* |
| **让** | `NEW` (`T10`) | `MECH` | `P10·K8·SA5` | 定域<br>`PROVED_REPO` | 于叠界上先自止退限乃互耗转为共裕 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>`becoming/Becoming/EndogenousOrder.lean:reciprocal_gate_restores_viable_nash`<br>*残余：礼让之优雅修养与面子博弈细微差别。* |
| **谦** | `NEW` (`T11`) | `MECH` | `P01·K1·SA2,SA4` | 相合<br>`PROVED_NEW` | 常审自读有限且未全证而不满封以保宽界余余 | `daoli-l2/WisdomFirewallBifurcation.lean:qian_vs_ao_blindspot`<br>`becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise`<br>*残余：易经谦卦“卑以自牧”之定力。* |
| **宽** | `CORE_DIRECT` (`T4`) | `MECH` | `P01·K1·SA1,SA4` | 相合<br>`PROVED_REPO` | 更细先界而得分其真异 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`becoming/Becoming/OpenComposition.lean:widen_interface_heals_blindness`<br>*残余：内核「宽」为扩宽观测划分以消盲；宽恕义另见「容/恕」。* |
| **厚** | `NEW` (`T10`) | `MECH` | `P05·K11·SA3,SA5` | 相合<br>`PROVED_REPO` | 储裕全实且多压不溃故能受外震而扶少 | `becoming/Becoming/SpineLockedReserve.lean:spine_with_reserve_viable`<br>`becoming/Becoming/CatalyticBlockViability.lean:catalytic_block_gfp_viability`<br>*残余：《易·坤》“厚德载物”之大地气象。* |
| **容** | `HOMOGRAPH_SPLIT` (`T13`) | `MECH` | `P01·K4·SA5` | 相合<br>`PROVED_REPO` | 能受多态微差与有限扰而不即溃败之裕度 | `becoming/Becoming/FaultEnvelopes.lean:covering_faults_reject`<br>`becoming/Becoming/Kernel/Enriched.lean:total_refutes_crossed_relations`<br>*残余：道德豁免与宽宏大量远不止鲁棒裕度。* |
| **治** | `NEW` (`T12`) | `MECH` | `P05·K2·SA5` | 定域<br>`PROVED_REPO` | 众界各守其限而流续并平且早察纠偏无乱之序态 | `becoming/Becoming/PolyComposition.lean:concurrent_serial_dichotomy`<br>`becoming/Becoming/Kernel/DissipativeOpen.lean:Network.pooled`<br>*残余：政治治理的正当性价值判断不在纯秩序之内。* |
| **平** | `NEW` (`T11`) | `MECH` | `P01·K2·SA5` | 相合<br>`PROVED_REPO` | 众界之间耗补均同无偏倾压闭而共稳 | `becoming/Becoming/Kernel/DissipativeOpen.lean:Network.neutral_of_links`<br>`becoming/Becoming/Kernel/DissipativeOpen.lean:natEqScale_interchange`<br>*残余：实质社会正义平等超越代数均衡。* |
| **睦** | `NEW` (`T11`) | `MECH` | `P10·K8·SA5` | 相合<br>`PROVED_REPO` | 相接互叠界间止背戈而常互让与互养之协 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>`constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationWitnesses.lean:coop_in_selfGenSet_iff_ge_crit`<br>*残余：邻里家庭和睦温情。* |
| **恭** | `NEW` (`T12`) | `MECH` | `P10·K8·SA5` | 定域<br>`PROVED_REPO` | 于外际与对众中自敛其占逾之举而显守限 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>*残余：礼貌神态与内诚尊重（恭而无礼则劳）。* |
| **温** | `NEW` (`T13`) | `MECH` | `P07·K10·SA3` | 相合<br>`PROVED_REPO` | 缓度转和而不高增惊扰乃众流可受无溃 | `becoming/Becoming/PacedStock.lean:unrecoverable_cadence_impossibility`<br>`constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingTheory.lean:moving_target_sgd_certifies_kernel`<br>*残余：温和人格质感与情感安抚力。* |
| **良** | `NEW` (`T12`) | `MECH` | `P09·K9·SA1,SA4` | 相合<br>`PROVED_REPO` | 合度守约且不潜伪耗外而可持续共协之态 | `becoming/Becoming/Metaethics.lean:shares`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：良善质地之经验赞赏与“良知”义。* |
| **盟** | `NEW` (`T8`) | `MECH` | `P09·K8·SA5` | 定域<br>`PROVED_REPO` | 无外守门而由众以共验契约自成互守之协合 | `constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationTheory.lean:mem_selfGenSet_iff_ppe`<br>`constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationWitnesses.lean:gc3_coalition2_coexistence`<br>*残余：三人结盟共谋排外之壁垒（`gc3_coalition2_coexistence`）已由内核严标定域。* |
| **誉** | `NEW` (`T8`) | `MECH` | `P09·K8·SA1,SA4` | 定域<br>`PROVED_REPO` | 外众由实记与先验而共指之可信真标 | `constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationTheory.lean:mem_selfGenSet_iff_ppe`<br>`becoming/Becoming/Kernel/Modal.lean:factorizing_cert_iff_closed`<br>*残余：虚名刷分之 Goodhart 风险由 `K1` 与 `K8` 防守。* |

### F5 节度、修持与边界守恒（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **度** | `NEW` (`T11`) | `MECH` | `P01·K2·SA3` | 相合<br>`PROVED_REPO` | 不逾储补之限而稳在可守稳局之内 | `becoming/Becoming/Kernel/DissipativeOpen.lean:nat_stretch_balance`<br>`generative-viability/GenerativeViability/CoreComposition.lean:boundary_sweet_spot_sandwich`<br>*残余：审美分寸与风俗尺度。* |
| **节** | `NEW` (`T11`) | `MECH` | `P01·K2·SA2,SA3` | 相合<br>`PROVED_NEW` | 于步序中控耗乃不逾补而储稳守核 | `daoli-l2/WisdomFirewallBifurcation.lean:jian_gfp_viability`<br>`becoming/Becoming/Kernel/DissipativeOpen.lean:neutral_pair_gfp_viability`<br>*残余：“苦节不可贞”提示过度紧缩之生命枯燥。* |
| **俭** | `NEW` (`T11`) | `MECH` | `P05·K2·SA3` | 相合<br>`PROVED_NEW` | 常少受而不满耗以保余裕于未预之震 | `daoli-l2/WisdomFirewallBifurcation.lean:jian_gfp_viability`<br>`becoming/Becoming/SpineLockedReserve.lean:spine_with_reserve_viable`<br>*残余：墨家节用经济思想背景。* |
| **谨** | `NEW` (`T10`) | `MECH` | `P04·K7·SA3,SA4` | 相合<br>`PROVED_REPO` | 每步转先必验先界足而保返窗不妄入尽局 | `becoming/Becoming/PremiseRecognition.lean:slack_handoff_safety_or_loss_constructive`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openFuture_strictly_stronger_than_safety`<br>*残余：审慎气质之人格侧写。* |
| **慎** | `NEW` (`T11`) | `MECH` | `P09·K10·SA3` | 相合<br>`PROVED_REPO` | 于微隙方显而几未晚时即控耗止失而不至于盈 | `becoming/Becoming/DeadlineCore.lean:FirstApart.separates`<br>`constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean:crossing_le_exp_of_dvObjective`<br>*残余：“慎独”之内在良知含 规范立向（向〔生〕）自我检视。* |
| **定** | `TIER_B_PROMOTED` (`T11`) | `MECH` | `P01·K3·SA3` | 相合<br>`PROVED_NEW` | 虽外微扰而核不移且态序敛于稳局 | `daoli-l2/WisdomFirewallBifurcation.lean:jie_ding_hui_chain`<br>`becoming/Becoming/Kernel/Modal.lean:gfp_step_viability`<br>*残余：禅定离念清净感受不化约为吸引域。* |
| **忍** | `NEW` (`T12`) | `MECH` | `P05·K11·SA3` | 定域<br>`FUTURE_LEAN_CANDIDATE` | 于小步逾压未退时借裕度受震而不即破门溃 | `becoming/Becoming/CatalyticBlockViability.lean:catalytic_block_gfp_viability`<br>*残余：压抑心理耐受极限一旦超催化借还窗必崩溃。* |
| **勇** | `NEW` (`T11`) | `MECH` | `P09·K7·SA3,SA4` | 定域<br>`PROVED_REPO` | 不退局内之险而于几尽先即入真探与逆流转界 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：“见义勇为”须另配「义」，此处为几前果敢切入。* |
| **刚** | `NEW` (`T8`) | `MECH` | `P01·K2·SA5` | 定域<br>`FUTURE_LEAN_CANDIDATE` | 守界限全不变折而受外压至其限极 | `becoming/Becoming/Kernel/DissipativeOpen.lean:nat_neutral_pair_invariant`<br>`operational-space/OperationalSpace/WillemsDissipative.lean:small_gain_gt_one_escapes_parametric`<br>*残余：过刚缺缓冲与弹性之脆折风险需单列阈值定理。* |
| **柔** | `NEW` (`T11`) | `MECH` | `P10·K2·SA3,SA5` | 定域<br>`PROVED_REPO` | 随外震微让不与背戈而转势守核保返门 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>`generative-viability/GenerativeViability/PlanTransferAndOptions.lean:offline_imagination_safe_transfer`<br>*残余：“柔弱胜刚强”在强对抗下受核底线约束。* |
| **虚** | `TIER_B_PROMOTED` (`T11`) | `MECH` | `P09·K12·SA1,SA2` | 相合<br>`PROVED_REPO` | 不先单执满偏而空出受新读与外补之余裕 | `open-ontology/OpenOntology/CoreTheory.lean:open_ontology_universal_non_sealing`<br>`becoming/Becoming/Optimum.lean:least_of_room`<br>*残余：庄子“心斋虚室生白”之冥想体会。* |
| **盈** | `NEW` (`T10`) | `MECH` | `P02·K2·SA2,SA3` | 相合<br>`PROVED_REPO` | 既至极限而不止增而逸出或反转入失 | `operational-space/OperationalSpace/WillemsDissipative.lean:small_gain_gt_one_escapes_parametric`<br>`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>*残余：“盈不可久”之周期直觉。* |
| **戒** | `NEW` (`T13`) | `MECH` | `P01·K3·SA2,SA4` | 相合<br>`PROVED_NEW` | 自守明确定限乃不入枯败与偏锁之际 | `daoli-l2/WisdomFirewallBifurcation.lean:jie_ding_hui_chain`<br>`becoming/Becoming/Kernel/Modal.lean:gfp_step_viability`<br>*残余：宗教戒律的神圣仪轨与自律心理。* |
| **勤** | `NEW` (`T14`) | `MECH` | `P09·K10·SA3,SA4` | 相合<br>`PROVED_REPO` | 持续循步复探补修乃追漂稳界而不滞怠 | `constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingTheory.lean:moving_target_sgd_certifies_kernel`<br>`becoming/Becoming/ActiveInquiryLoop.lean:silent_drawdown_refutes_kernel`<br>*残余：过劳枯竭即落入「怠/暴」边界，勤须合「度」。* |
| **敏** | `NEW` (`T11`) | `MECH` | `P04·K7·SA3` | 相合<br>`PROVED_REPO` | 测延极微而于几先微差即转界之能 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`becoming/Becoming/DeadlineCore.lean:FirstApart.separates`<br>*残余：敏捷才智的审美与性格倾向。* |
| **朴** | `NEW` (`T12`) | `MECH` | `P01·K1·SA1,SA2` | 定域<br>`PROVED_REPO` | 未为多伪单标锁封而仍保多开潜度之简真态 | `open-ontology/OpenOntology/CoreTheory.lean:open_ontology_universal_non_sealing`<br>`becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>*残余：《老子》“散则为器，复归于朴”的诗意与存在论向度。* |
| **素** | `NEW` (`T10`) | `MECH` | `P01·K1·SA1` | 相合<br>`PROVED_REPO` | 减外伪累而守简低耗之基分界 | `becoming/Becoming/Optimum.lean:least_of_room`<br>`becoming/Becoming/Kernel/Modal.lean:exactSummary_iff_fibers`<br>*残余：“素其位而行”之人格安顿。* |
| **淡** | `NEW` (`T12`) | `MECH` | `P09·K10·SA2` | 相合<br>`PROVED_REPO` | 低偏执增而守静平无惊震之稳态 | `constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean:crossing_le_exp_of_dvObjective`<br>`warning/FoldBifurcation.lean:fold_rests_stability`<br>*残余：淡泊宁静的审美心境。* |
| **清** | `NEW` (`T11`) | `MECH` | `P01·K1·SA1,SA4` | 相合<br>`PROVED_REPO` | 界明而不混伪乃内外读不互相隐混之态 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`becoming/Becoming/Blanket.lean:external_through_blanket`<br>*残余：清流清廉之道德品格感（与浑浊相对）。* |
| **毅** | `NEW` (`T9`) | `MECH` | `P05·K3·SA3` | 相合<br>`PROVED_REPO` | 经多步震扰与耗折仍守正核而不更移之持能 | `becoming/Becoming/OpenEndedComposition.lean:epochChain_viability_kernel`<br>`becoming/Becoming/GuardHorizon.lean:viable_guard`<br>*残余：“任重而道远，弘毅”须配道德定向「仁/义」。* |

### F6 经权、时机与成事（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **中** | `HOMOGRAPH_SPLIT` (`T12`) | `MECH` | `P09·K3·SA1,SA5` | 相合<br>`PROVED_REPO` | 在粗盲与细尽耗之二界间而正守可保核与裕度 | `generative-viability/GenerativeViability/CoreComposition.lean:boundary_sweet_spot_sandwich`<br>`daoli-l2/WisdomFirewallBifurcation.lean:zhong_yong_boundary_balance`<br>*残余：“发而皆中节”的情感合度体验。* |
| **庸** | `NEW` (`T12`) | `MECH` | `P05·K10·SA2` | 定域<br>`FUTURE_LEAN_CANDIDATE` | 于常步微移而不追奇极中守度可复 | `becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>`becoming/Becoming/RuinAndTime.lean:kelly_wealth`<br>*残余：日常道德庄重感与平庸之辨。* |
| **经** | `NEW` (`T6`) | `MECH` | `P01·K3·SA2` | 相合<br>`PROVED_REPO` | 逾多变局仍合不变之常核与门限 | `becoming/Becoming/Kernel/Modal.lean:gfp_step_viability`<br>`becoming/Becoming/CausalConeDownstream.lean:universal_causal_cone_invariance`<br>*残余：经典权威诠释学地位不入核。* |
| **权** | `HOMOGRAPH_SPLIT` (`T12`) | `MECH` | `P01·K2·SA5` | 相合<br>`PROVED_NEW` | 随实局变而移偏率差度以保大核不失且不背理 | `daoli-l2/WisdomFirewallBifurcation.lean:zhong_yong_boundary_balance`<br>`becoming/Becoming/TreeThreshold.lean:linkWeight`<br>*残余：破小礼全大义之良知抉择剧痛。* |
| **谋** | `NEW` (`T9`) | `MECH` | `P09·K3·SA3,SA4` | 相合<br>`PROVED_REPO` | 于先入先假拟多演步与各限险而后定选 | `generative-viability/GenerativeViability/PlanTransferAndOptions.lean:offline_imagination_safe_transfer`<br>`constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesisTheory.lean:finite_exec_synthesis`<br>*残余：用兵诡诈面须受「诚/仁」伦理审查。* |
| **断** | `TIER_B_PROMOTED` (`T10`) | `MECH` | `P09·K7·SA3` | 相合<br>`PROVED_REPO` | 于探分已显而时窗未尽先即转而止滞误 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean:wald_chernoff_lower_bound`<br>*残余：果断与武断之别在是否先有真 `察`。* |
| **成** | `TIER_B_PROMOTED` (`T6`) | `MECH` | `P01·K3·SA5` | 相合<br>`PROVED_REPO` | 多际并合而步步守核终及所指入界且不自闭 | `becoming/Becoming/GrammarReadings.lean:«化为有缘之成坏»`<br>`becoming/Becoming/OpenEndedComposition.lean:epochChain_viability_kernel`<br>*残余：世俗成败价值尺外在于存活性。* |
| **败** | `NEW` (`T12`) | `MECH` | `P03·K1·SA1,SA2` | 相合<br>`PROVED_REPO` | 或失度耗枯或误时锁闭或自盲误选而出核界 | `becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>`becoming/Becoming/Optimum.lean:least_of_room`<br>*残余：历史悲剧与遗憾体验。* |
| **危** | `NEW` (`T12`) | `MECH` | `P04·K7·SA3` | 相合<br>`PROVED_REPO` | 至极限而余裕已微几窗趋缩而势必失守之态 | `becoming/Becoming/PacedStock.lean:unrecoverable_cadence_impossibility`<br>`becoming/Becoming/Continuation.lean:fed_from_beyond`<br>*残余：恐惧危机心理本身。* |
| **安** | `NEW` (`T11`) | `MECH` | `P09·K7·SA2,SA4` | 定域<br>`PROVED_REPO` | 储裕而各流稳守核然若失审察则殆潜入稳态之盲 | `becoming/Becoming/Kernel/Modal.lean:gfp_step_viability`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openFuture_strictly_stronger_than_safety`<br>*残余：“安而不忘危”正对应 `OpenFuture > SafeGuard`。* |
| **吉** | `NEW` (`T11`) | `MECH` | `P09·K7·SA2,SA6` | 定域<br>`PROVED_NEW` | 既稳守核亦保多方开返且无隐枯之和通态 | `daoli-l2/WisdomFirewallBifurcation.lean:ji_xiong_hui_lin_lattice`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openBoolProcess_openFuture`<br>*残余：《易》占辞之神谕权威与吉庆情感不入核（需加 Rule 2 验证）。* |
| **凶** | `NEW` (`T14`) | `MECH` | `P09·K7·SA2,SA3` | 相合<br>`PROVED_NEW` | 已破逾核界而闭锁无返且无救转之危局 | `daoli-l2/WisdomFirewallBifurcation.lean:ji_xiong_hui_lin_lattice`<br>`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>*残余：凶险悲剧体验。* |
| **悔** | `NEW` (`T10`) | `MECH` | `P09·K7·SA3,SA5` | 相合<br>`PROVED_NEW` | 既察偏失而仍有可撤返门以转开新局之机 | `daoli-l2/WisdomFirewallBifurcation.lean:ji_xiong_hui_lin_lattice`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:revocable_coupling_preserves_openFuture`<br>*残余：道德后悔懊恼之主观痛感。* |
| **吝** | `NEW` (`T12`) | `MECH` | `P09·K7·SA2,SA4` | 相合<br>`PROVED_NEW` | 执守小安而不撤转虽未即破而实已自闭后开之态 | `daoli-l2/WisdomFirewallBifurcation.lean:ji_xiong_hui_lin_lattice`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openFuture_strictly_stronger_than_safety`<br>*残余：《易》“小吝”对应静态安全陷阱（SafeGuard held yet OpenFuture lost）。* |
| **泰** | `NEW` (`T12`) | `MECH` | `P07·K6·SA5` | 定域<br>`PROVED_REPO` | 上下内外互通贯流且各补不塞之通开吉序 | `real-dynamics/RealDynamics/OperationalDichotomy.lean:residualChannel_baseDist_upper`<br>`becoming/Becoming/GrammarReadings.lean:«两向有常则通»`<br>*残余：《易·泰》天地交感气象。* |
| **否** | `NEW` (`T10`) | `MECH` | `P07·K1·SA2,SA5` | 相合<br>`PROVED_REPO` | 内外闭断而不相通贯致内耗外枯之闭局 | `becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>`becoming/Becoming/Selection.lean:unselected_beyond_coupling`<br>*残余：《易·否》“否极泰来”非必然规律，须借扩界与换轨达成。* |
| **备** | `NEW` (`T13`) | `MECH` | `P09·K7·SA3` | 相合<br>`PROVED_NEW` | 先蓄裕储与预探多策乃测转皆先于众溃限 | `daoli-l2/WisdomFirewallBifurcation.lean:fang_bei_jiu_clock_law`<br>`becoming/Becoming/SpineLockedReserve.lean:spine_with_reserve_viable`<br>*残余：战备组织之物质与社会动员细节。* |
| **防** | `NEW` (`T11`) | `MECH` | `P09·K7·SA3,SA4` | 相合<br>`PROVED_NEW` | 先闭害门于微几而预护逾限之阶 | `daoli-l2/WisdomFirewallBifurcation.lean:fang_bei_jiu_clock_law`<br>`constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean:crossing_le_exp_of_dvObjective`<br>*残余：“防微杜渐”重在时间窗先发拦截。* |
| **救** | `NEW` (`T13`) | `MECH` | `P09·K7·SA3,SA5` | 相合<br>`PROVED_NEW` | 于闭锁逾危先实入补流或切分以保返门不闭 | `daoli-l2/WisdomFirewallBifurcation.lean:fang_bei_jiu_clock_law`<br>`becoming/Becoming/DynamicSiteCapDiscovery.lean:dynamicDiscovery_discharges_minimax_switchover_kernel`<br>*残余：紧急救援之道德紧迫感属 规范立向（向〔生〕）。* |
| **举** | `NEW` (`T11`) | `MECH` | `P04·K3·SA1` | 相合<br>`PROVED_REPO` | 以有限明指之实证显全谱律理而非虚言 | `becoming/Becoming/Experiment.lean:fixes_of_takes`<br>`becoming/Becoming/DynamicSiteCapDiscovery.lean:omitted_shared_cap_breaks_switchover_reserve`<br>*残余：《墨经》“举，拟实也”。* |

### F7 工巧、进退与实务策略（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **艺** | `NEW` (`T13`) | `MECH` | `P09·K4·SA1` | 定域<br>`PROVED_REPO` | 熟循度理而能于多变局中出精巧稳成之实能 | `scale-irreducibility/ScaleIrreducibility/LearnedInterface.lean:exact_learned_interface`<br>`generative-viability/GenerativeViability/PlanTransferAndOptions.lean:offline_imagination_safe_transfer`<br>*残余：艺术创造之灵感与审美价值不在形式核内（“游于艺”）。* |
| **术** | `NEW` (`T9`) | `MECH` | `P09·K3·SA1,SA4` | 定域<br>`PROVED_REPO` | 唯指可控定局而可复演之多策群 | `constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesisTheory.lean:finite_exec_synthesis`<br>`becoming/Becoming/ControlKernel.lean:CtrlKernel`<br>*残余：“有道无术，术尚可求；有术无道，止于术”（纯粹的术可被 Firewall 2 与道剥离）。* |
| **技** | `NEW` (`T10`) | `MECH` | `P07·K3·SA3` | 相合<br>`PROVED_REPO` | 经多步演复敛至低耗低误而切合界限之实序 | `becoming/Becoming/StrideTube.lean:choice_needed`<br>`probabilistic-learning/ProbabilisticLearning/Hedge.lean:finite_log_moment_le`<br>*残余：庖丁解牛“技进乎道”之身体直观流畅感。* |
| **巧** | `NEW` (`T12`) | `MECH` | `P02·K11·SA1` | 定域<br>`PROVED_REPO` | 借简码与精分阶以微耗成定效之法 | `becoming/Becoming/CatalyticBlockViability.lean:catalytic_block_gfp_viability`<br>`resource-spectrum/ResourceSpectrum/SharedObservationGeometry.lean:SpectralLabelSystem`<br>*残余：“大巧若拙”与过度机巧反失大本之张力（K1 盲区与 K11 压缩极限）。* |
| **拙** | `NEW` (`T13`) | `MECH` | `P05·K11·SA1,SA4` | 定域<br>`PROVED_REPO` | 不追极简机巧而守实保余以防微变折溃之稳法 | `becoming/Becoming/FaultEnvelopes.lean:covering_faults_reject`<br>`becoming/Becoming/PremiseRecognition.lean:slack_handoff_safety_or_loss_constructive`<br>*残余：守拙自牧的性格谦厚之美。* |
| **精** | `NEW` (`T11`) | `MECH` | `P01·K1·SA1` | 相合<br>`PROVED_REPO` | 细入微阶而不遗微枢差分且真明不混 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean:kl_zero_exact_reversibility`<br>*残余：过精则耗尽（`boundary_sweet_spot_sandwich` 上界约束）。* |
| **专** | `NEW` (`T12`) | `MECH` | `P09·K10·SA1,SA2` | 定域<br>`PROVED_REPO` | 聚选能于单限小界然须防遗失界外之隐耗 | `becoming/Becoming/Selection.lean:unselected_beyond_coupling`<br>`constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingTheory.lean:moving_target_sgd_certifies_kernel`<br>*残余：“专注致精”与“单标盲耗”（K1）是一体两面。* |
| **熟** | `NEW` (`T12`) | `MECH` | `P07·K10·SA2` | 定域<br>`PROVED_REPO` | 随多步复演趋稳而低误然防惯锁成蔽 | `representation/Representation/PerronPrimitive.lean:primitive_settles`<br>`moving-feature-cone/MovingFeatureCone.lean:feature_delay_linear_fa_collapse`<br>*残余：熟练习惯化带来的“habit trough”自盲迟钝已由 `MovingFeatureCone` 刻画。* |
| **蓄** | `NEW` (`T12`) | `MECH` | `P05·K2·SA3` | 相合<br>`PROVED_REPO` | 连步聚补而节出乃储裕累升以足大变 | `becoming/Becoming/SpineLockedReserve.lean:spine_with_reserve_viable`<br>`becoming/Becoming/Kernel/DissipativeOpen.lean:nat_stretch_balance`<br>*残余：《易·大畜/小畜》之政治文化蕴含。* |
| **发** | `NEW` (`T11`) | `MECH` | `P09·K7·SA3` | 相合<br>`PROVED_REPO` | 于先限皆足且几正开时自储涌出以成大变 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`becoming/Becoming/DynamicSiteCapDiscovery.lean:dynamicDiscovery_discharges_minimax_switchover_kernel`<br>*残余：“发而中节”之契机感。* |
| **藏** | `NEW` (`T12`) | `MECH` | `P01·K9·SA4` | 定域<br>`PROVED_REPO` | 隐守内细态与私读而不显于众读以防外扰 | `becoming/Becoming/StandpointReports.lean:cycle_two_reports_of_omission`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：“藏器待时”与“晦藏逃检”（SA4）在机制同构而用向相反。* |
| **露** | `NEW` (`T8`) | `MECH` | `P01·K1·SA4` | 相合<br>`PROVED_REPO` | 显出先隐之真态于众际以可共读判异 | `becoming/Becoming/Kernel/Modal.lean:widening_refines_separates`<br>`becoming/Becoming/Blanket.lean:external_through_blanket`<br>*残余：过度暴露亦可能遭对抗利用（需配私探密钥 `藏`）。* |
| **进** | `TIER_B_PROMOTED` (`T11`) | `MECH` | `P05·K7·SA3` | 相合<br>`PROVED_REPO` | 于未占新界推展以展可开之际且先算退门 | `becoming/Becoming/OpenEndedComposition.lean:epochChain_viability_kernel`<br>`open-ontology/OpenOntology/CoreTheory.lean:open_ontology_universal_non_sealing`<br>*残余：盲进不顾后补则触发过冲壁垒。* |
| **攻** | `NEW` (`T12`) | `MECH` | `P10·K2·SA5` | 定域<br>`PROVED_REPO` | 单方趋破外隙且高耗自储以破敌限之躁举 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean:grimTriggerWar_loses_openFuture`<br>`overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt`<br>*残余：墨子“非攻”以停止两败俱伤，与“攻其不备”同受叠界耗损律约束。* |
| **急** | `NEW` (`T13`) | `MECH` | `P09·K7·SA3` | 相合<br>`PROVED_NEW` | 距限少余而测转合延至溃限之危局 | `daoli-l2/WisdomFirewallBifurcation.lean:fang_bei_jiu_clock_law`<br>`becoming/Becoming/PacedStock.lean:unrecoverable_cadence_impossibility`<br>*残余：焦虑急躁情绪反应。* |
| **轻** | `NEW` (`T13`) | `MECH` | `P01·K1·SA1,SA3` | 定域<br>`PROVED_REPO` | 低算外耗之权而妄更无审致基移败 | `becoming/Becoming/TreeThreshold.lean:linkWeight`<br>`constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingWitnesses.lean:sgd_overshoot_diverges_wall`<br>*残余：“轻则失根”与“轻快低负载”之二义辨析。* |
| **重** | `NEW` (`T14`) | `MECH` | `P05·K3·SA3` | 定域<br>`PROVED_REPO` | 高权厚守本核与稳储备且慎步不妄移 | `becoming/Becoming/TreeThreshold.lean:branchWeight`<br>`becoming/Becoming/SpineLockedReserve.lean:spine_with_reserve_viable`<br>*残余：“重为轻根”之稳重气度（过度繁重则滞僵）。* |
| **取** | `TIER_B_PROMOTED` (`T8`) | `MECH` | `P01·K2·SA3,SA5` | 相合<br>`PROVED_REPO` | 从外流或共储引耗入自界之单方聚 | `becoming/Becoming/Continuation.lean:fed_from_beyond`<br>`becoming/Becoming/Kernel/DissipativeOpen.lean:nat_stretch_balance`<br>*残余：“舍取之辨”须配 `义` 与开放配平。* |
| **予** | `NEW` (`T10`) | `MECH` | `P01·K2·SA5,SA6` | 相合<br>`PROVED_REPO` | 自裕流外补外界而不即自闭 | `becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive`<br>*残余：“将欲取之，必固与之”的战略博弈心术须防落入占有式控制 `占`。* |
| **废** | `NEW` (`T12`) | `MECH` | `P03·K1·SA2` | 相合<br>`PROVED_REPO` | 先循之法随外际移而实效尽失乃须止撤 | `becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>`becoming/Becoming/Horizon.lean:prefix_does_not_decide`<br>*残余：历史典章废兴之道，需规则与实测同步更新。* |

### F8 病灶、贪执与自盲警示（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **恶** | `NEW` (`T9`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而自私计闭外开止外续并多出不可返之害 | hook:`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>hook:`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:indispensability_trap_vs_self_effacing_handoff`<br>*残余：道德罪恶感与恶意动机不还原为动力学失效。* |
| **贪** | `NEW` (`T6`) | `MECH` | `P03·K2·SA1,SA3` | 相合<br>`PROVED_NEW` | 常逾限耗受而不补终必枯竭之势 | `daoli-l2/WisdomFirewallBifurcation.lean:tan_infinite_excess_impossible`<br>`daoli-l2/WisdomFirewallBifurcation.lean:reserve_strict_drain_bound`<br>*残余：贪欲贪得无厌之心理病灶。* |
| **嗔** | `NEW` (`T14`) | `MECH` | `P10·K8·SA5` | 相合<br>`PROVED_REPO` | 察外背自选即急转互背攻而共入耗枯之局 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean:grimTriggerWar_loses_openFuture`<br>`overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean:permanentWar_absorbing`<br>*残余：愤怒憎恨的情绪冲动与三毒之一。* |
| **痴** | `NEW` (`T8`) | `MECH` | `P03·K7·SA2` | 定域<br>`PROVED_REPO` | 既入自盲闭环而不察枯机仍复先偏选 | `becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>`becoming/Becoming/SeamLoop.lean:recognition_backedge_witness`<br>*残余：精神迷暗无明与痛苦感受。* |
| **执** | `NEW` (`T8`) | `MECH` | `P01·K1·SA2,SA4` | 相合<br>`PROVED_REPO` | 锁于单一先分或假标而不随实测更移以入闭亡 | `becoming/Becoming/Kernel/Modal.lean:agree_refutes_closed_cert`<br>`becoming/Becoming/SeamLoop.lean:recognition_backedge_witness`<br>*残余：执念对自我认同带来的主体痛苦。* |
| **妄** | `NEW` (`T9`) | `MECH` | `P04·F1·SA4` | 相合<br>`PROVED_REPO` | 执有限先验或假同之证而推以为全真终守 | `becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise`<br>`becoming/Becoming/LobFrame.lean:lob_excludes_reflexive`<br>*残余：解脱论意义下的无明妄念。* |
| **迷** | `NEW` (`T8`) | `MECH` | `P01·K1·SA1,SA4` | 相合<br>`PROVED_REPO` | 失察真际所在且误以粗假标为实而步步偏出核界 | `becoming/Becoming/Kernel/Modal.lean:agree_refutes_closed_cert`<br>`becoming/Becoming/ActiveInquiryLoop.lean:blind_5_crashes`<br>*残余：人生价值迷失与存在迷茫。* |
| **昏** | `NEW` (`T13`) | `MECH` | `P07·K10·SA3,SA4` | 相合<br>`PROVED_REPO` | 外读缓盲且分率不明乃察延微增失先机 | `warning/SlowingDown.lean:stationaryVariance_tendsto`<br>`moving-feature-cone/MovingFeatureCone.lean:two_stage_rotation_relapse`<br>*残余：神智昏聩与社会浑噩氛围。* |
| **蔽** | `NEW` (`T4`) | `MECH` | `P01·K1·SA1` | 相合<br>`PROVED_REPO` | 由局于一粗读而判异为同乃真害与外耗不显于选 | `becoming/Becoming/Kernel/Modal.lean:agree_refutes_closed_cert`<br>`becoming/Becoming/Optimum.lean:least_of_room`<br>*残余：《荀子·解蔽》情绪偏爱诱因。* |
| **傲** | `NEW` (`T13`) | `MECH` | `P01·K1·SA2,SA4` | 相合<br>`PROVED_NEW` | 自满封界而不宽读与外证乃盲点自闭而不觉危 | `daoli-l2/WisdomFirewallBifurcation.lean:qian_vs_ao_blindspot`<br>`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>*残余：社交傲慢姿态与礼仪评价。* |
| **骄** | `NEW` (`T11`) | `MECH` | `P09·K10·SA3` | 相合<br>`PROVED_REPO` | 由高盈而减察与守乃出逾界大失 | `constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingWitnesses.lean:sgd_overshoot_diverges_wall`<br>`constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean:crossing_le_exp_of_dvObjective`<br>*残余：“骄兵必败”中的心理轻敌。* |
| **怠** | `NEW` (`T13`) | `MECH` | `P09·K10·SA3,SA4` | 相合<br>`PROVED_REPO` | 缓滞探察与后步更正乃漂移逾限或失几窗 | `constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingWitnesses.lean:drift_exceeds_tracking_ball_wall`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>*残余：心理倦怠与惰性。* |
| **惰** | `NEW` (`T10`) | `MECH` | `P09·K10·SA4` | 相合<br>`PROVED_REPO` | 虽察外移而滞于先惯省察不转步之惯滞 | `moving-feature-cone/MovingFeatureCone.lean:feature_delay_linear_fa_collapse`<br>`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>*残余：懒惰之意志弱点。* |
| **躁** | `NEW` (`T11`) | `MECH` | `P09·K10·SA3` | 相合<br>`PROVED_REPO` | 未审稳定而多步数更且大扰引震逾障之失 | `constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingWitnesses.lean:sgd_overshoot_diverges_wall`<br>`operational-space/OperationalSpace/WillemsDissipative.lean:small_gain_gt_one_escapes_parametric`<br>*残余：“躁则失君”的情绪浮躁。* |
| **狂** | `NEW` (`T12`) | `MECH` | `P09·K10·SA3` | 相合<br>`PROVED_REPO` | 不算限门而叠增大选偏趋以逸出稳界之极偏 | `becoming/Becoming/RuinAndTime.lean:kelly_wealth`<br>`operational-space/OperationalSpace/WillemsDissipative.lean:small_gain_gt_one_escapes_parametric`<br>*残余：“狂狷”之审美天才侧面另当别论，此处指无度暴冲。* |
| **奢** | `NEW` (`T6`) | `MECH` | `P03·K2·SA1,SA6` | 相合<br>`PROVED_REPO` | 无补于核界自保而大耗外储为外显之虚取 | `becoming/Becoming/Amounts.lean:falls_end`<br>`becoming/Becoming/UnifiedDrawdown.lean:deficit_bounded_within`<br>*残余：物质奢靡与社会贫富观感。* |
| **妒** | `NEW` (`T12`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 背生而察外界开盈逆趋害其补或闭其门之偏 | hook:`becoming/Becoming/EvaluativeIndependence.lean:Independent.not_entails`<br>*残余：嫉妒属主观恶念倾向（与「喜」相对）。* |
| **怨** | `NEW` (`T12`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而由多步隐受外害或背占累成之不平背逆 | hook:`becoming/Becoming/Selection.lean:unselected_beyond_coupling`<br>hook:`concern-emergence/OpenConcern/CrossLayerCondensation.lean:w3_ft_iff_minority_harm`<br>*残余：积怨的心理创伤与社会正义诉求。* |
| **仇** | `NEW` (`T11`) | `MECH` | `P10·K8·SA5` | 相合<br>`PROVED_REPO` | 锁入无尽不宽且互害止和之对背闭环 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean:permanentWar_absorbing`<br>`overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean:grimTriggerWar_loses_openFuture`<br>*残余：血仇情感宿怨与和解宽恕（恕）的伦理跃迁。* |
| **私** | `HOMOGRAPH_SPLIT` (`T4`) | `MECH` | `P03·K1·SA1,SA6` | 相合<br>`PROVED_REPO` | 偏局于内一分而仅读自偏隐耗外流而不入自选 | `becoming/Becoming/Selection.lean:unselected_beyond_coupling`<br>`becoming/Becoming/PerformativeRecognition.lean:private_challenge_catches_facade_before_collapse`<br>*残余：公私之辨的道德褒贬属 规范立向（向〔生〕）。* |

### F9 欺诈、冲突与溃败警示（`18` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **诈** | `NEW` (`T10`) | `MECH` | `P04·K9·SA4` | 相合<br>`PROVED_REPO` | 假为同于外读而内背破之伪相以隐于察验 | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean:passive_blindness_vs_active_probe_separation`<br>`becoming/Becoming/PerformativeRecognition.lean:anti_gaming_port_threshold_iff`<br>*残余：主观诈骗故意与法律责任认定。* |
| **欺** | `NEW` (`T8`) | `MECH` | `P04·K9·SA4` | 相合<br>`PROVED_REPO` | 借单方信言不均而隐虚真害以误外界入竭局 | `concern-emergence/OpenConcern/MeasuredHandoffs.lean:reserve_inflation_rejected`<br>`becoming/Becoming/CascadeError.lean:cascadeWrong`<br>*残余：“不欺暗室”包含道德自我诚实。* |
| **瞒** | `NEW` (`T11`) | `MECH` | `P01·K9·SA1,SA4` | 相合<br>`PROVED_REPO` | 故隐外读与实害之证乃盲隙不显 | `becoming/Becoming/StandpointReports.lean:cycle_two_reports_of_omission`<br>`concern-emergence/OpenConcern/MeasuredHandoffs.lean:reserve_inflation_rejected`<br>*残余：隐瞒的政治组织动机。* |
| **谄** | `NEW` (`T10`) | `MECH` | `P01·K1·SA1,SA2` | 相合<br>`PROVED_REPO` | 单方随合大偏标以取伪补而全隐真异 | `becoming/Becoming/Kernel/Modal.lean:merged_refutes_judge`<br>`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>*残余：RLHF sycophancy（阿谀奉承对齐漂移）即古典「谄」在现代 AI 的严格同构！* |
| **奸** | `NEW` (`T13`) | `MECH` | `P04·K9·SA4,SA6` | 相合<br>`PROVED_REPO` | 内藏私偏取共源而外借众律之词伪护私占 | `becoming/Becoming/PerformativeRecognition.lean:anti_gaming_port_threshold_iff`<br>`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:Possessive`<br>*残余：历史忠奸道德叙事与人性复杂性。* |
| **暴** | `NEW` (`T13`) | `MECH` | `P05·K2·SA3` | 相合<br>`PROVED_REPO` | 不经缓变与度限而出逾界大耗乃众界溃而不及返 | `becoming/Becoming/PacedStock.lean:unrecoverable_cadence_impossibility`<br>`becoming/Becoming/Continuation.lean:fed_from_beyond`<br>*残余：暴力对生命尊严与身心创伤之恶果。* |
| **霸** | `NEW` (`T11`) | `MECH` | `P09·K11·SA6` | 定域<br>`PROVED_REPO` | 借单方托持成占有锁门乃外界非自闭则溃而独占 | `generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:indispensability_trap_vs_self_effacing_handoff`<br>`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:Possessive`<br>*残余：“王霸之辨”的价值正当性判断。* |
| **乱** | `NEW` (`T8`) | `MECH` | `P05·K2·SA5` | 相合<br>`PROVED_REPO` | 群界互逾而耗补失衡并序错互破共核溃之局 | `becoming/Becoming/PolyComposition.lean:concurrent_serial_dichotomy`<br>`overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean:grimTriggerWar_loses_openFuture`<br>*残余：社会治乱多重历史成因。* |
| **腐** | `NEW` (`T11`) | `MECH` | `P03·K7·SA2` | 相合<br>`PROVED_REPO` | 选律唯从自偏复定而外耗不入读乃补枯而内锁稳 | `becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>`becoming/Becoming/Selection.lean:unselected_beyond_coupling`<br>*残余：政治文化腐败的制度伦理投影。* |
| **竭** | `NEW` (`T5`) | `MECH` | `P03·K2·SA2,SA3` | 相合<br>`PROVED_NEW` | 连步耗逾补而尽耗源储终止续环之局 | `daoli-l2/WisdomFirewallBifurcation.lean:tan_infinite_excess_impossible`<br>`becoming/Becoming/Continuation.lean:fed_from_beyond`<br>*残余：生态灭绝的不可逆物理现实。* |
| **萎** | `NEW` (`T8`) | `MECH` | `P03·K2·SA1,SA3` | 相合<br>`PROVED_REPO` | 多步失外补与新流入而界能步步缩微终无以出复 | `becoming/Becoming/Continuation.lean:fed_from_beyond`<br>`warning/FoldBifurcation.lean:fold_no_rest`<br>*残余：组织与生物体萎缩的生命痛感。* |
| **塞** | `NEW` (`T8`) | `MECH` | `P07·K1·SA2,SA5` | 相合<br>`PROVED_REPO` | 际界闭锁乃先后续阶通贯断折而内累害流 | `real-dynamics/RealDynamics/OperationalDichotomy.lean:residualChannel_baseDist_upper`<br>`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>*残余：中医气机瘀滞与政治言路堵塞比喻。* |
| **僵** | `NEW` (`T10`) | `MECH` | `P09·K7·SA2,SA3` | 相合<br>`PROVED_REPO` | 定分与选律锁闭而全失随时可转可宽之变能 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openFuture_strictly_stronger_than_safety`<br>`becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>*残余：制度官僚僵化的经验肌理。* |
| **狭** | `NEW` (`T10`) | `MECH` | `P01·K1·SA1,SA6` | 相合<br>`PROVED_REPO` | 守局小界并粗分致多实异与外害皆在读外 | `becoming/Becoming/Kernel/Modal.lean:agree_refutes_closed_cert`<br>`becoming/Becoming/Optimum.lean:least_of_room`<br>*残余：狭隘眼界与排外心理倾向。* |
| **浊** | `NEW` (`T12`) | `MECH` | `P08·K1·SA1,SA4` | 相合<br>`PROVED_REPO` | 噪扰混入界读致渠分距微减而失清真之态 | `operational-space/OperationalSpace/Base.lean:OperationalChannel.baseDist_dpi`<br>`quantitative-transfer/QuantitativeTransfer.lean:aliased_anchor_breaks_panel_sd_with_zero_youdenJ`<br>*残余：社会风气混浊与道德失范感。* |
| **祸** | `NEW` (`T10`) | `MECH` | `P03·K10·SA3,SA5` | 相合<br>`PROVED_REPO` | 多步累隐害与逾障逾限终致众界共溃之大害果 | `constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean:crossing_le_exp_of_dvObjective`<br>`becoming/Becoming/CausalConeDownstream.lean:universal_causal_cone_invariance`<br>*残余：“祸兮福所倚”强调跨状态反转仍须实测条件。* |
| **争** | `NEW` (`T11`) | `MECH` | `P10·K8·SA5` | 相合<br>`PROVED_REPO` | 两界于叠际不让互取共源乃两入耗竭循环 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean:grimTriggerWar_loses_openFuture`<br>`constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationWitnesses.lean:coop_in_selfGenSet_iff_ge_crit`<br>*残余：“夫唯不争，故天下莫能与之争”即避开全损零和囚徒困境。* |
| **竞** | `NEW` (`T12`) | `MECH` | `P09·K7·SA2,SA3` | 定域<br>`PROVED_REPO` | 多流互相追趋高标而增耗率至极限 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`warning/FoldBifurcation.lean:fold_bottleneck`<br>*残余：良性探索竞争 vs 恶性内卷军备竞赛（Competing Clocks）。* |

### F10 超域、空寂与生命气象（`20` 字）

| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |
| :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **空** | `NEW` (`T9`) | `MECH` | `P01·K2·SA1,SA5` | 定域<br>`PROVED_REPO` | 无不外借际而独守之核一切态相皆随际分合 | `becoming/Becoming/Continuation.lean:fed_from_beyond`<br>`becoming/Becoming/GrammarReadings.lean:«非一非异»`<br>*残余：《中论》彻底空性与超越戏论之证悟，在终极破相上如实记相分。* |
| **寂** | `NEW` (`T11`) | `MECH` | `P08·K6·SA3` | 定域<br>`PROVED_REPO` | 一切妄扰与互戈止而唯余静保无偏耗之返态 | `quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean:kl_zero_exact_reversibility`<br>`becoming/Becoming/GrammarReadings.lean:«两向有常则通»`<br>*残余：涅槃寂静终极解脱超出物理可逆极限。* |
| **缘** | `NEW` (`T7`) | `MECH` | `P01·K5·SA5` | 相合<br>`PROVED_REPO` | 一态所以出或续所必借之外际与众态并合 | `becoming/Becoming/Grammar.lean:«际»`<br>`becoming/Becoming/GrammarReadings.lean:«因灭而续»`<br>*残余：“缘在所缘生起时是否同在”如 `06-CLASSICAL-TEXTS.md` 记为文法边界。* |
| **果** | `NEW` (`T9`) | `MECH` | `P05·K5·SA1,SA3` | 相合<br>`PROVED_REPO` | 随众际与选律经多步演展终显于后态之效 | `becoming/Becoming/CausalConeDownstream.lean:universal_causal_cone_invariance`<br>`becoming/Becoming/GrammarLaws.lean:«闭之及»`<br>*残余：跨世宗教因果业报在形式因果锥之外（相分）。* |
| **美** | `NEW` (`T10`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而众异相和而不相害且微隐贯通显新开之态 | hook:`overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush`<br>hook:`real-dynamics/RealDynamics/OperationalDichotomy.lean:residualChannel_baseDist_upper`<br>*残余：审美感动与艺术气韵纯粹属主体体验。* |
| **乐** | `NEW` (`T12`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而稳在安和友虚之界中无内闭外戈而常续 | hook:`becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`<br>hook:`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive`<br>*残余：“颜回之乐”“鱼之乐”不可化约为奖励标量。* |
| **无** | `HOMOGRAPH_SPLIT` (`T5`) | `MECH` | `P09·K12·SA1` | 定域<br>`PROVED_REPO` | 未入定相偏界而先开全可分化之未限源际 | `open-ontology/OpenOntology/CoreTheory.lean:open_ontology_universal_non_sealing`<br>`becoming/Becoming/Horizon.lean:prefix_does_not_decide`<br>*残余：形而上学绝对虚无或“无极”在《中论》“有无相生”处已记本末相分。* |
| **有** | `HOMOGRAPH_SPLIT` (`T8`) | `MECH` | `P01·K1·SA1` | 定域<br>`PROVED_REPO` | 已有可分界限与可测差证之既成态相 | `becoming/Becoming/Kernel/Modal.lean:factorizing_cert_iff_closed`<br>`becoming/Becoming/Grammar.lean:«异»`<br>*残余：佛教“三界实有”之执有论与空宗破执相分。* |
| **玄** | `NEW` (`T8`) | `MECH` | `P01·K5·SA2` | 定域<br>`PROVED_REPO` | 既非先闭分所能尽亦随微步阶阶显异之隐微 | `becoming/Becoming/Kernel/Diagonal.lean:Unfolds.never_returns`<br>`becoming/Becoming/Kernel/Enriched.lean:BoundedRankChain.stabilizes_within_slack`<br>*残余：“玄之又玄，众妙之门”之神秘主义体验溢出对角无限展开。* |
| **妙** | `NEW` (`T13`) | `MECH` | `P09·K11·SA1,SA5` | 定域<br>`PROVED_REPO` | 于微限隙间正合众界而无显耗自成其功之巧机 | `generative-viability/GenerativeViability/CoreComposition.lean:boundary_sweet_spot_sandwich`<br>`quantum-operator-layer/QuantumOperatorLayer/PauliCompatibility.lean:unsharp_xz_joint_iff`<br>*残余：直觉美学赞叹“神妙”不在三明治区间内。* |
| **禅** | `NEW` (`T12`) | `MECH` | `P04·K3·SA2,SA4` | 定域<br>`PROVED_NEW` | 止妄追而观今际不执伪标自明之定慧态 | `daoli-l2/WisdomFirewallBifurcation.lean:jie_ding_hui_chain`<br>`becoming/Becoming/Kernel/Diagonal.lean:gap_unsaid`<br>*残余：宗门传心与公案机锋的不可言说实证（教外别传）。* |
| **净** | `NEW` (`T11`) | `MECH` | `P08·K6·SA1,SA4` | 定域<br>`PROVED_REPO` | 尽减假混伪滞与偏妄耗而全明实无蔽 | `becoming/Becoming/Kernel/Modal.lean:exactSummary_iff_fibers`<br>`quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean:kl_zero_exact_reversibility`<br>*残余：净土信仰与宗教圣洁感不入形式化。* |
| **缚** | `NEW` (`T11`) | `MECH` | `P03·K7·SA2,SA6` | 相合<br>`PROVED_REPO` | 入于自闭锁或单方占有托持而无门自解之局 | `becoming/Becoming/ClosedCapture.lean:lock_outlives_loss`<br>`generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:Possessive`<br>*残余：“自缚”的心理执著痛苦。* |
| **脱** | `NEW` (`T11`) | `MECH` | `P09·K7·SA2,SA3` | 定域<br>`PROVED_REPO` | 于几先转而破自盲锁界复入宽多方之解局 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff`<br>`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean:openFuture_preserved_under_revocable_handoff`<br>*残余：宗教终极“解脱”超出有限时间逃逸定理。* |
| **渡** | `NEW` (`T13`) | `MECH` | `P09·K7·SA3,SA5` | 相合<br>`PROVED_REPO` | 护持微耗众界安逾危际入可自守之新界 | `becoming/Becoming/Handoff.lean:handed_off_progress`<br>`generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`<br>*残余：“慈航普渡”之大悲誓愿在 规范立向（向〔生〕）。* |
| **宁** | `NEW` (`T12`) | `MECH` | `P05·K2·SA3` | 相合<br>`PROVED_REPO` | 耗补合和而无惊震逾度与内互戈之安静稳态 | `becoming/Becoming/Kernel/DissipativeOpen.lean:nat_neutral_pair_invariant`<br>`warning/FoldBifurcation.lean:fold_rests_stability`<br>*残余：“宁静致远”之内在安详感受。* |
| **畅** | `NEW` (`T8`) | `MECH` | `P07·K6·SA5` | 相合<br>`PROVED_REPO` | 全序信微与补流无闭滞而贯通之流态 | `real-dynamics/RealDynamics/OperationalDichotomy.lean:residualChannel_baseDist_upper`<br>`becoming/Becoming/DownstreamConcernAndMediatedReturn.lean:mediated_chain_viable_of_le_two_h`<br>*残余：畅快自如之生命身心体验。* |
| **豁** | `NEW` (`T10`) | `MECH` | `P01·K1·SA2` | 相合<br>`PROVED_REPO` | 多步闭小界大开而显众微宽通之转 | `becoming/Becoming/OpenComposition.lean:widen_interface_heals_blindness`<br>`open-ontology/OpenOntology/CoreTheory.lean:open_ontology_universal_non_sealing`<br>*残余：“豁然开朗”之顿释美学快感。* |
| **志** | `NEW` (`T9`) | `ETH` | `P12·S3·SA6` | 相分<br>`FIREWALL_2_ORIENTED` | 于生而自持不为外扰与小补更移之恒定愿 | hook:`becoming/Becoming/EvaluativeIndependence.lean:Independent.cannot_entail`<br>hook:`becoming/Becoming/OpenEndedComposition.lean:epochChain_viability_kernel`<br>*残余：“匹夫不可夺志”完全属自主价值承诺，与目标函数外生参数同构。* |
| **达** | `NEW` (`T11`) | `MECH` | `P05·K12·SA5` | 定域<br>`PROVED_REPO` | 能贯通先限而于各际各阶皆护众共入可开终局 | `becoming/Becoming/DownstreamConcernAndMediatedReturn.lean:mediated_chain_viable_of_le_two_h`<br>`becoming/Becoming/CausalConeDownstream.lean:universal_causal_cone_invariance`<br>*残余：“己欲达而达人”中含“仁”之心愿，“通达”机制即介导贯通。* |

---

## 七、诚实缺口清单：`FUTURE_LEAN_CANDIDATE`（共 `4` 项）

| 字 | 家族 | 4D 坐标 | 当前替代近邻锚点 | 待补强形式化命题方向 |
| :---: | :--- | :---: | :--- | :--- |
| **礼** | F4 关系、秩序与共同体 | `P10·K8` | `becoming/Becoming/EndogenousOrder.lean:reciprocal_gate_restores_viable_nash`, `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean:zhigePush_deters_of_gt` | 仪式威仪与文化认同超出博弈均衡规则。 |
| **忍** | F5 节度、修持与边界守恒 | `P05·K11` | `becoming/Becoming/CatalyticBlockViability.lean:catalytic_block_gfp_viability` | 压抑心理耐受极限一旦超催化借还窗必崩溃。 |
| **刚** | F5 节度、修持与边界守恒 | `P01·K2` | `becoming/Becoming/Kernel/DissipativeOpen.lean:nat_neutral_pair_invariant`, `operational-space/OperationalSpace/WillemsDissipative.lean:small_gain_gt_one_escapes_parametric` | 过刚缺缓冲与弹性之脆折风险需单列阈值定理。 |
| **庸** | F6 经权、时机与成事 | `P05·K10` | `becoming/Becoming/WhatLasts.lean:lasting_composition_fed_from_a_loop`, `becoming/Becoming/RuinAndTime.lean:kelly_wealth` | 日常道德庄重感与平庸之辨。 |
