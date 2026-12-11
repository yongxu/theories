# 架构与演化设计档案 · Design & Architecture Dossiers

> **2026-12-09 至 2026-12-10 期间收束《文4》与统一本体的核心设计、推导与对抗审计档案（自 `refs/salvage/20261210-pre-v1-*` 抢救归档至 v1.0 主干）。**

---

## 收录档案 · Dossiers

| 目录 | 入口文档 | 内容 |
| :--- | :--- | :--- |
| **`wen4-master-plan/`** | [`WEN4-MASTER-PLAN.zh.md`](wen4-master-plan/WEN4-MASTER-PLAN.zh.md) | **《文4》总纲与架构设计**：算子代数、信息流捕获、无括号古典媒介、实时工作台与对抗可行性审计（8 篇） |
| **`dao-ontology-100/`** | [`04-whole-system-map-and-paradigm-purification.md`](dao-ontology-100/04-whole-system-map-and-paradigm-purification.md) · [`../ONTOLOGY-100.zh.md`](../ONTOLOGY-100.zh.md) | **道之本理（100% 收束）分卷稿与审计**：纯本体与群分解、子蕴涌现与邻切面、量化提升、初原字表与对抗核查（7 篇；正本总览见 [`../ONTOLOGY-100.zh.md`](../ONTOLOGY-100.zh.md)） |
| **`deep-comb-probe/`** | [`DEEP-COMB-SYNTHESIS.zh.md`](deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md) | **深层因果梳（Causal Comb）与光学坍缩探索**：古典极限与衡对偶、格不可约性与开放前沿（5 篇） |
| **`wen-bootstrapping-seed-design/`** | [`DESIGN.zh.md`](wen-bootstrapping-seed-design/DESIGN.zh.md) | **活文自举种机（Seed Engine）设计**：上下文状态、古典组合子自举正典、求值器与对抗设计 critiques（5 篇） |
| **`wenli-4-plus-k-study/`** | [`REPORT.zh.md`](wenli-4-plus-k-study/REPORT.zh.md) | **文理 4+k 字符集与完备性研究**：k 字符研究、系统完备性与代数、古文压力测试（4 篇） |
| **`operator-fiber-full-picture/`** | [`FULL-PICTURE.zh.md`](operator-fiber-full-picture/FULL-PICTURE.zh.md) | **算子纤维全景图**：数学科学基础、物理认知生命、和声实践、对抗反例与原初原理深化（6 篇） |
| **`wenli-ultimate-form/`** | [`ULTIMATE-FORM.zh.md`](wenli-ultimate-form/ULTIMATE-FORM.zh.md) | **文理终极形态推演**：算子纤维、活文正典与自举求值器的统一形态笔记 |
| **`radical-operator-compendium/`** | [`RADICAL-OPERATOR-SYSTEM.zh.md`](radical-operator-compendium/RADICAL-OPERATOR-SYSTEM.zh.md) | **214 部首算子全集与映射字典**：康熙部首算子体系与 [`kangxi_214_operators.json`](radical-operator-compendium/kangxi_214_operators.json)（另见 [`../../wen/spec/kangxi_214_operators.json`](../../wen/spec/kangxi_214_operators.json)） |
| **`chinese-compound-dynamics/`** | [`COMPOUND-DYNAMICS-SYSTEM.zh.md`](chinese-compound-dynamics/COMPOUND-DYNAMICS-SYSTEM.zh.md) | **现代汉语双音节复合词多尺度动力学与《文》交互架构**：`Dao.Core.CompoundDynamics`、`CCD1`（`N=210`）与只读镜 `compound_dynamics_v1.json` 的四尺度统一设计（另见 [`../../wen/spec/compound_dynamics_v1.json`](../../wen/spec/compound_dynamics_v1.json)） |
| **`wen-compression-tree/`** | [`BLUEPRINT.zh.md`](wen-compression-tree/BLUEPRINT.zh.md) | **极小种子 → 生长压缩树第一性原理重构蓝图**：`B → A` 绝对不可约 `3+1` 底核、`Tier 0 → Tier 6` 表示无关 Core Compression DAG（33 节点）、三步凝结律、Track A/B/C 协同及 [`compression_tree_v1.json`](../../wen/spec/compression_tree_v1.json) |
| **`formal-spine-review/`** | [`SPINE-REVIEW.zh.md`](formal-spine-review/SPINE-REVIEW.zh.md) | **形式化主干（`formal/Dao`）独立审阅与重构方向（审阅记录与方向稿，未实施）**：八个 Opus 读者加声明级依赖图与 Codex Astra 两路对照；讲述有反例的几处、拼接与改名、平行原语、名义链接；该留的主干；"一个算子、两种关系"与六条母律的 Lean 草稿（在 `round1/lean/`，未入库）；与移植线的先后、分阶段路径与待 Ren 决定的四件事 |
| **`wen-unification/`** | [`ONE-WEN.zh.md`](wen-unification/ONE-WEN.zh.md) · [`ROUTE.zh.md`](wen-unification/ROUTE.zh.md)（共同路线与状态，活文件） · [`KERNEL-0.zh.md`](wen-unification/KERNEL-0.zh.md)（核心的目标形态：一个小的核、三种条目、按条目的身份、同一字节上的第二个检查器） · [`KERNEL-0-PLAN.zh.md`](wen-unification/KERNEL-0-PLAN.zh.md)（从现有代码到它的计划；Ren 于 2026-12-11 采纳） | **一个《文》：证、懂、说（研究稿第二版，未实施）**：统一的对象是「境 ⊢ 路 : 结论」，证、懂、说是它的三种读法；写下的句子没有到达核的五处；现在必须立对的八件事；墙、正典、核三个问题的决定；分阶段路径与判错条件（两轮独立研究：五个 Opus、Codex Astra、两个 Fable） |

---

*历史链接说明：文中指向 cutover 前路径的引用已按 v1.0 规范标注为 `` `archive/v1-final:<path>` `` 或 `` `refs/salvage/20261210-pre-v1-...:<path>` ``，可通过 `git show <ref>:<path>` 随时调阅原文。*
