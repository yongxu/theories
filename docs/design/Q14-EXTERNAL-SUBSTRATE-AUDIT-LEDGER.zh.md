# `Q14` 外部载体供给审计去重总账（`T1-09 v1` + `T1-09 v2` + Session 2 Route B）

> **文档类别**：**(A2) 跨线汇总与去重总账（不替代冻结的实验目录，不构成现役架构规格）**  
> **汇总日期**：`2026-12-27` · **总结论**：**`SUPPLY_LIMITED`（`29` 个去重后 `Q14` 候选系统中通过全部四门 `G1–G4` 者为 `0/29`；`G4` 为 `0/29`）**  
> **状态红线**：`q14_positive_half_closed = false`；[`docs/LOOP.md`](../LOOP.md) 行 `L11` 维持 `open` / `contested`。本页仅汇总并去重已核验的只读外部供应审计，**不修改**任何冻结文件（`t1-09-open-ontology-supply-v1/`、`t1-09-open-ontology-supply-v2/`），**不执行**下载、付费 API 或外部实跑。

---

## 来源与规范门径对齐

本账本合并并去重了三条平行审计线：

1. **[`T1-09 v1`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md)**（`CAND-01..CAND-10`，`0/10`，`G4: 0/10`）—— 既有冻结供应审计。
2. **[`T1-09 v2`](../../empirical/external/t1-09-open-ontology-supply-v2/RESULTS.md) Track A**（`CAND-11..CAND-16`，`0/6`，`G4: 0/6`；Session 3 提交 `a9230981b7` / 合入 `9c17a30382`）—— 新增 ALife/生物演化外部载体（其 Track B `CAND-17..CAND-20` 属非 `Q14` 的校准与公共记号就绪度评估，见 §3，**不计入** `0/29` 分母）。
3. **Session 2 Route B**（`EXT-BA-01..08` 生物/演化/ALife/生态 + `W2-SEC-01..W2-NET-08` 安全/编译器/科学/基础设施，共 `16` 项，`0/16`，`G4: 0/16`；经 Session 2 `reviewer-ext` 只读引用核验签收，Board `#56`）。

**门径口径统一**：Session 2 任务简报曾将 `G2`/`G3` 对调并把 `qNew ⊇ QOld` 单列为 `G3`。本总账统一映射回规范的 [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean)（`AdmissibleGenesisWitness`）与 `T1-09` 四门：

| 规范门径 | 含义 | Session 2 简报对应 |
| :--- | :--- | :--- |
| **`G1`** | 无预喂概念/奖励菜单或 LLM 先知（`no_pre_fed_menu`） | `G1` |
| **`G2`** | 可核验的区分前历史/公开时间冻结档案（`verifiable_pre_distinction_history`） | `G2` 的档案/时间戳半边 |
| **`G3`** | 非作者独立生成器（`non_author_generator`） | `G2` 的非作者半边（单列注明） |
| **`G4`** | 可与固定特征/解释 B 基线严格分离（`separation_from_fixed_feature_selection`） | `G4` |
| *辅助项 `qNew ⊇ QOld`* | 冻结 `QOld` 之上的严格单调扩展可观测量（见 [`Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md) §3.4） | Session 2 简报原 `G3`（保留于独立辅助列） |

---

## 一、去重汇总与 3 项跨线重合明细

朴素相加 `10 + 6 + 16 = 32` **重复计算了 3 个系统**；去重后实际覆盖 **`29` 个唯一 `Q14` 候选系统（`0/29` 全过，`G4: 0/29`）**：

| 审计批次 | 原始条数 | 跨线重合 | 并入后唯一新增 | `G1–G4` 全过 | `G4` 通过 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `T1-09 v1` (`CAND-01..CAND-10`) | 10 | 0 | 10 | `0/10` | `0/10` |
| `T1-09 v2` Track A (`CAND-11..CAND-16`) | 6 | 3（与 S2 Route B） | 3 + 3（合并） | `0/6` | `0/6` |
| Session 2 Route B (`EXT-BA-01..08`, `W2-*`) | 16 | 3（与 `T1-09 v2`） | 13（5 Bio + 8 Sec/Sci） | `0/16` | `0/16` |
| **合计（去重后）** | *32* | **−3** | **29** | **`0/29`** | **`0/29`** |

**3 项跨线重合系统对照**：

| 合并对象 | `T1-09 v2` ID | Session 2 ID | 评分口径差异说明 |
| :--- | :--- | :--- | :--- |
| **BFF / Computational Life** (`arXiv:2406.19108`, `paradigms-of-intelligence/cubff`, `arXiv:2607.01483`) | `CAND-11` | `EXT-BA-03` | `T1-09 v2` 用三值 `PASS/FAIL/UNKNOWN`（`G1=PASS, G2=UNKNOWN, G3=PASS, G4=FAIL`）；S2 因固定 Turing 完备 VM 与合成代码无冻结轨迹归档记 `G1=PARTIAL, G2=PARTIAL, qNew=FAIL, G4=FAIL`。两种口径下均未通过 `G4`（且 2026-07 随附研究 `arXiv:2607.01483` 以分布调优随机游走笨基线击穿压缩跃迁归因）。 |
| **Particle Lenia** (`google-research/self-organising-systems`, Mordvintsev et al. 2022) | `CAND-12` | `EXT-BA-04` | `T1-09 v2` 记 `G1=PASS, G2=UNKNOWN, G3=PASS, G4=FAIL`；S2 因手工调参势函数与仅存交互式 demo 记 `G1=PARTIAL, G2=FAIL, qNew=FAIL, G4=FAIL`（另注明 Tierra, Ray 1991 为仅代码对照项，不单列）。 |
| **Barcoded *S. cerevisiae* Yeast Lineage Evolution** (`10.1038/nature14279`, `10.7554/eLife.61271`, `grantkinsler/1BigBatch`, `PRJNA641718`/`PRJNA310010`/`PRJNA388215`) | `CAND-13` | `EXT-BA-01` | `T1-09 v2` 记 `G1=PASS, G2=PASS, G3=PASS, G4=FAIL`（`3/4`）；S2 因人工选择的微扰面板与事后分离测定记 `G1=PARTIAL, G2=PASS, qNew=FAIL, G4=FAIL`。两种口径下均因缺乏预冻结 `QOld` 碰撞对与固定特征崩塌见证而未通过 `G4`。 |

---

## 二、去重后 `Q14` 候选系统总表（29 项，`0/29` `SUPPLY_LIMITED`）

### 2.1 `T1-09 v1`（`CAND-01..CAND-10`，10 项唯一）

完整卡片与元数据见冻结文件 [`empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md)。

| ID | 类别 | 系统 | `G1` | `G2` | `G3` | `G4` | 得分 |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `CAND-01` | Bio/Eco | Lenski *E. coli* LTEE (`Ara-3` `Cit+`) | `PASS` | `PASS` | `PASS` | `FAIL` | `3/4` |
| `CAND-02` | OSS Schema | Schema.org 版本演进 | `FAIL` | `PASS` | `PASS` | `FAIL` | `1/2` |
| `CAND-03` | OSS Schema | Gene Ontology (`go-ontology`) | `FAIL` | `PASS` | `PASS` | `FAIL` | `1/2` |
| `CAND-04` | OSS Schema | OpenTelemetry Semantic Conventions | `FAIL` | `PASS` | `PASS` | `FAIL` | `1/2` |
| `CAND-05` | OSS Schema | MITRE CWE 历史发布 | `FAIL` | `PASS` | `PASS` | `FAIL` | `1/2` |
| `CAND-06` | ALife | Avida 数字演化（Ofria et al. 2003） | `FAIL` | `PASS` | `PASS` | `FAIL` | `1/2` |
| `CAND-07` | ALife | Enhanced POET（Wang et al. 2020） | `FAIL` | `PASS` | `PASS` | `FAIL` | `1/2` |
| `CAND-08` | ALife | Flow-Lenia 连续元胞自动机 | `PASS` | `UNVERIFIABLE_YET` | `PASS` | `FAIL` | `1/2` |
| `CAND-09` | ALife/LLM | Voyager Minecraft LLM Agent（2023） | `FAIL` | `UNVERIFIABLE_YET` | `PASS` | `FAIL` | `1/4` |
| `CAND-10` | ALife/LLM | OMNI-EPIC（Faldor et al. 2024） | `FAIL` | `UNVERIFIABLE_YET` | `PASS` | `FAIL` | `1/4` |

### 2.2 跨线重合合并项（3 项唯一）

| 合并 ID | 系统与已核验出处 | `G1` (v2 / S2) | `G2` (v2 / S2) | `G3` | `G4` | `qNew ⊇ QOld` | 关键阻断 |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `CAND-11` / `EXT-BA-03` | BFF / Computational Life（`arXiv:2406.19108`, `paradigms-of-intelligence/cubff`, 随附反例 `arXiv:2607.01483`） | `PASS` / `PARTIAL` | `UNKNOWN` / `PARTIAL` | `PASS` | `FAIL` | `FAIL` | 无冻结公开轨迹归档与 `QOld` 碰撞测试；`arXiv:2607.01483` 证实随机突变游走笨基线发现自复制子不劣于成对计算汤。 |
| `CAND-12` / `EXT-BA-04` | Particle Lenia（Mordvintsev et al. 2022, `google-research/self-organising-systems`；对照：Tierra Ray 1991） | `PASS` / `PARTIAL` | `UNKNOWN` / `FAIL` | `PASS` | `FAIL` | `FAIL` | 无可下载纵向冻结档案，无 `QOld` 崩塌见证；手工势函数与初值敏感性。 |
| `CAND-13` / `EXT-BA-01` | Barcoded *S. cerevisiae* 酵母谱系演化（`10.1038/nature14279`, `10.7554/eLife.61271`, `grantkinsler/1BigBatch`, `PRJNA641718`） | `PASS` / `PARTIAL` | `PASS` / `PASS` | `PASS` | `FAIL` | `FAIL` | 事后分离测定与选定微扰面板；无预冻结 `QOld` 与固定特征基线崩塌见证。 |

### 2.3 `T1-09 v2` Track A 独有项（3 项唯一）

完整卡片见冻结文件 [`empirical/external/t1-09-open-ontology-supply-v2/RESULTS.md`](../../empirical/external/t1-09-open-ontology-supply-v2/RESULTS.md)。

| ID | 系统与已核验出处 | `G1` | `G2` | `G3` | `G4` | 得分 | 关键阻断 |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `CAND-14` | *E. coli* MEGA-plate（Baym et al. 2016, `10.1126/science.aag0822`, BioProject `PRJNA321544` / SRA `SRP077287`） | `PASS` | `PASS` | `PASS` | `FAIL` | `3/4` | 强药物梯度利于已知耐药位点基线；无打包的 `QOld` 崩塌见证，且原始 WGS 体量大。 |
| `CAND-15` | JaxLife（Lu et al. 2024, `arXiv:2409.00853`, `luchris429/JaxLife`，无根 `LICENSE`） | `FAIL` | `UNKNOWN` | `PASS` | `FAIL` | `1/4` | 内嵌人工编写的可编程机器人/地形原语；无冻结档案与 `QOld` 见证，无明确开源软件许可。 |
| `CAND-16` | Coralai（Barbieux & Canaan 2024, `arXiv:2406.09654`, `aidanbx/coralai`，论文 CC BY 4.0，无根仓库 `LICENSE`） | `PASS` | `UNKNOWN` | `PASS` | `FAIL` | `1/2` | 无冻结公开轨迹档案与 `QOld` 见证；需 Taichi/PyTorch GPU 重建且仓库缺软件许可。 |

### 2.4 Session 2 Route B 独有项（13 项唯一：5 Bio/Eco + 8 Sec/Comp/Sci）

全部 DOI/arXiv/GitHub 标识均按 Session 2 `reviewer-ext`（Board `#55/#56`）修正与只读 `search_web` 核验落盘（已修正 `W2-SEC-01` 为 `arXiv:2103.11518`、移除 `W2-AST-03` 误引 `arXiv:2309.03258`、更正 `W2-GEO-05` `10.1785/0120220022` 标签及 `EXT-BA-05` Burmeister 2016 期号为 `283(1839)`）。

#### (a) 生物 / 演化 / 生态（5 项）

| ID | 系统与已核验出处 | `G1` | `G2` | `G3` | `G4` | `qNew ⊇ QOld` | 关键阻断 |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `EXT-BA-02` | 季节性流感 A/H3N2 与 SARS-CoV-2 抗原漂变 vs. DMS/Nextstrain（Huddleston 2020 `10.7554/eLife.60067`; Starr 2020 `10.1016/j.cell.2020.08.012`; `PRJNA770094`） | `PARTIAL` | `PASS` | `PASS` | `FAIL` | `PARTIAL` | 固定 RBD/血清检测空间，血清组变更破坏跨谱系 `qNew ⊇ QOld` 对齐；无法与抗原漂变/上位性解释 B 分离。 |
| `EXT-BA-05` | 噬菌体 λ OmpF 受体创新（Meyer 2012 `10.1126/science.1214449`; Burmeister et al. 2016 *Proc. R. Soc. B* `283(1839):20161528`, `10.5061/dryad.2tj43`; Meyer 2016 `10.5061/dryad.4qb79`） | `PARTIAL` | `PARTIAL` | `PASS` | `FAIL` | `FAIL` | 2012 原始 Dryad 未核验（已排除不可靠字符串）；`J` 蛋白跳板系既有受体选择上的外适，无预冻结 `QOld`。 |
| `EXT-BA-06` | 体外 RNA 酶 / 核酶演化（`10.1126/science.1167856`, `10.1038/nature10083`, `10.1021/jacs.8b13298`, `10.1371/journal.pbio.3000300`） | `FAIL` | `PARTIAL` | `PASS` | `FAIL` | `FAIL` | 实验者设计骨架与生化筛选菜单；原始 SRA/Dryad ID 未核验；隐性中性变异即解释 B。 |
| `EXT-BA-07` | NTL-LTER Cascade 全湖营养级联（Carpenter 2011 `10.1126/science.1203672`; EDI `10.6073/pasta/6fc6015c620056034512fde089d50c27`, `10.6073/pasta/05074f1e58c54e2f71b0b3774e9a90bc`） | `PASS` | `PASS` | `PASS` | `FAIL` | `FAIL` | 固定监测指标模式；`n=1` 操纵-对照湖对，无法排除外源气象/营养漂变（同 `DE-35` 单通道预警限制）。 |
| `EXT-BA-08` | *P. fluorescens* SBW25 + 噬菌体 φ2 共演化（`10.1038/nature08798`, `10.1111/j.1461-0248.2011.01624.x`, EMBL `FN594518`） | `PASS` | `PARTIAL` | `PASS` | `FAIL` | `FAIL` | 2011 原始纵向档案未核验；军备竞赛/波动选择依赖既有抗性位点变异。 |

#### (b) 安全 / 编译器 / 科学 / 基础设施（8 项）

| ID | 系统与已核验出处 | `G1` | `G2` | `G3` | `G4` | `qNew ⊇ QOld` | 关键阻断 |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `W2-SEC-01` | OSS-Fuzz & syzbot（Zhen Yu Ding & Claire Le Goues, *MSR 2021*, `10.1109/MSR52588.2021.00025`, `arXiv:2103.11518`; SyzRetrospector `arXiv:2401.11642`） | `FAIL` | `PASS` | `PASS` | `FAIL` | `PARTIAL` | 人工编写的 sanitizer（ASan/MSan/UBSan, KASAN/KMSAN/KCSAN）与系统调用文法；无锁定 `QOld` 区分新漏洞类生成与旧缺陷延迟发现。 |
| `W2-SEC-02` | LLVM Alive2 & Rust Miri Tree Borrows（`10.1145/3453483.3454030`, `10.1145/3735592`） | `FAIL` | `PARTIAL` | `PASS` | `FAIL` | `FAIL` | 人工 IR/别名形式语义与手工 LangRef 补丁；更强检测器揭露既有 bug，非新区分生成。 |
| `W2-AST-03` | ZTF 警报代理 — ALeRCE / Fink / SNAD（`10.3847/1538-3881/ace0c1`; `10.1093/mnras/staa3602` / `arXiv:2009.10185`; `10.1051/0004-6361/202660215` / `arXiv:2603.29511`; `10.5281/zenodo.4318700`） | `PARTIAL` | `PASS` | `PASS` | `FAIL` | `PARTIAL` | 物理天空无菜单，但代理分类器与主动异常检测用人工分类法；无预冻结 `QOld` 碰撞对排除仪器伪影与不完整早期光变。 |
| `W2-PHY-04` | LHC Olympics 2020 & CMS Open Data | `FAIL` / `PARTIAL` | `PASS` | `FAIL` / `PASS` | `FAIL` | `PARTIAL` | LHCO 为注入 BSM 信号的模拟黑盒；CMS AD“重新发现”已知顶夸克，未排除本底建模/标定漂移。 |
| `W2-GEO-05` | USGS ShakeAlert（`EPIC` vs `PLUM`）& ANSS ComCat（`10.3133/ofr20181155`, `10.1785/0220170138`, `10.1785/0120250232`, `10.1029/2020JB021053`, `10.1785/0120210259`；注：`10.1785/0120220022` 为地面运动预测论文，非 PLUM 检测） | `FAIL` | `PASS` | `PASS` | `FAIL` | `PARTIAL` | `EPIC` 与 `PLUM` 均为人工地震学模型，`PLUM` 属替代而非严格加细 `EPIC`；大震漏报源自已知有限断层物理。 |
| `W2-SEC-06` | OpenSSF `malicious-packages` (OSV) & GuardDog（`DataDog/malicious-software-packages-dataset`, `arXiv:2404.04991`） | `FAIL` | `PASS` | `PASS` | `FAIL` | `FAIL` | 人工 Semgrep/YARA 规则且数据集主要由 GuardDog 筛出（检测器—数据集循环论证）；Semgrep→YARA 系引擎替换。 |
| `W2-MTH-07` | FunSearch & AlphaEvolve（`10.1038/s41586-023-06924-6`, `arXiv:2506.13131`） | `FAIL` | `PARTIAL` | `FAIL` | `FAIL` | `FAIL` | 双重 `G1` 违规（预训练 LLM 提议器 + 人工骨架/种子库/精确评估器）；无匹配预算非 LLM 笨基线归档。 |
| `W2-NET-08` | RouteViews & RIPE RIS（经 BGPStream，`10.1145/2987443.2987482`; `arXiv:2408.09622`; `10.23919/TMA62044.2024.10559067`; `10.1109/TNSM.2026.3671613`; `10.14722/ndss.2026.230097` / `arXiv:2606.23071`） | `PARTIAL` | `PASS` | `PASS` | `FAIL` | `PARTIAL` | 真实逃逸监测的互联网路由基底（`arXiv:2408.09622` 构成 `FiniteLog` 盲区与带外探测端口的强类比），但劫持本体仍由人工定义且标签系事后通报，无法排除合法路由抖动。 |

---

## 三、严格单列：非 `Q14` Track B 校准与公共记号基底（`CAND-17..CAND-20`）

以下 4 项出自 [`T1-09 v2`](../../empirical/external/t1-09-open-ontology-supply-v2/RESULTS.md) Track B，按 `C1–C4`（非作者真实数据、非对称漂移/导出结构、可核验反事实参考、零成本本地复现）评分，**不计入 `0/29` 的 `Q14` 分母，亦不构成 `Q14` 新区分生成证据**：

| ID | 系统 | 得分 | 状态与用途边界 |
| :--- | :--- | :---: | :--- |
| `CAND-17` | BIPM Circular T / UTC | `3/4` | 贡献实验室原始钟差受许可限制（`C4=FAIL`）。 |
| `CAND-18` | NOAA GML / WMO-GAW CO2 & CCL 尺度（`X2007` vs `X2019`） | **`4/4`** | **`$0` 公有领域就绪**：适合独立的尺度漂移/校准审计，不关 `Q14`。 |
| `CAND-19` | Debian Reproducible Builds & SLSA | `3/4` | 元数据开放，二进制重建成本高（`C4=UNKNOWN`）。 |
| `CAND-20` | OSV.dev 宽松许可子集 + NIST NVD API 2.0 | **`4/4`** | **`$0` 就绪**（须排除 `CC-BY-NC-ND 4.0` 源）：适合上游—下游富集滞后审计，不关 `Q14`。 |

---

## 四、结构性结论、停机线与待授权前瞻线索

1. **开放档案海捞在此停机**：跨越生物演化、ALife、生态、物理、地震、天文、网络安全、编译器与数学优化共 **29 个唯一系统**，`G4` 严格通过率均为 **`0/29`**。共同缺口不在“没有复杂系统”，而在缺乏**创新前时间戳冻结的 `QOld` + 碰撞轨迹对 + 非事后改造固定特征笨基线崩塌见证**。
2. **安全/编译器/数学类比生物类更难过 `G1`**：人工 sanitizer、IR 形式语义、检测器循环数据集及预训练 LLM 提议器主导了这批档案（`0/8` 干净过 `G1`）。
3. **仅在 Ren 明确授权预注册后才值得推进的少数线索（均不闭合今日 `L11`）**：
   - **`W2-AST-03`（ZTF / Fink / ALeRCE）**：真实物理实时流，适合前瞻冻结 `QOld` 新奇度探测；
   - **`W2-NET-08`（RouteViews / RIPE RIS）**：最强的 **`Q14-Alignment` 外部异议/带外探测端口**真实类比（`arXiv:2408.09622` 逃逸监测盲区）；
   - **`EXT-BA-02`（流感 / SARS-CoV-2 DMS）**：时间隔离最干净的事前生物测定（2020-09 DMS 早于 Omicron）；
   - **`CAND-13` / `EXT-BA-01`（酵母 *eLife* 2020 CC-BY 4.0 表格）**：唯一低下载体积且可对接前瞻评估器 [`q14-prospective-qold-benchmark-v2`](../../empirical/external/q14-prospective-qold-benchmark-v2/RESULTS.md)（当前 `WEI / FROZEN_AWAITING_EXTERNAL_DATA`；**警示：严禁原样复用冻结 `evaluator.py`**，见 [`ERRATUM.md`](../../empirical/external/q14-prospective-qold-benchmark-v2/ERRATUM.md)——非严格 `_check_refinement` 放行 `qnew := qold`、`pred_qold`/`pred_qnew` 未绑定到读出、`extra_observers` 可静默覆盖保留键 `OBS_MAJ`/`OBS_QOLD`/`OBS_QNEW`）的生物试点；
   - **独立非 `Q14` 校准线**：Track B 就绪项 `CAND-18`、`CAND-20`。

**配套锚点**：[`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md) · [`EXTERNAL-SUBSTRATE-AND-QOLD-BENCHMARK.zh.md`](EXTERNAL-SUBSTRATE-AND-QOLD-BENCHMARK.zh.md) · [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) · 条件重开宪章 [`Q14-REOPENING-CHARTER-2026-12-27.zh.md`](Q14-REOPENING-CHARTER-2026-12-27.zh.md)（`Option E-C` 停跑修订已合入 `main`，含提交 `cb75d45e6a` 的 `q14-open-probe-v1` 控制弃权与 LLM 分离消歧注记）。
