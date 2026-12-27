# `Q14` 外部载体供给审计 Wave 2 汇总（2026-12-27 · Route B）

- **状态结论**：**`SUPPLY_LIMITED`** — Wave 2 新审阅 **16 个候选体系**，通过全部四门者 **`0/16`**；与 [`T1-09` v1](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md)（`CAND-01..CAND-10`，`0/10`）合并为 **`0/26`**（`G4: 0/26`）。
- **与 `main` 并行轮次（`T1-09` v2）去重备注**：在 Wave Q14 启动后的主干提交 `9c17a30382` 中，已合入 [`t1-09-open-ontology-supply-v2`](../../empirical/external/t1-09-open-ontology-supply-v2/RESULTS.md)（Track A `CAND-11..CAND-16`，`0/6` `SUPPLY_LIMITED`）。本 Wave 2 与 `T1-09` v1（`CAND-01..10`）**零重叠（`0/10`）**；与 `T1-09` v2 存在 **3 项重叠**（`EXT-BA-01` ≈ `CAND-13`、`EXT-BA-03` ≈ `CAND-11`、`EXT-BA-04` ≈ `CAND-12`，三者均未过 `G4`）。按**去重**口径计，三批合计覆盖 `10 + 6 + 13 = 29` 个独立候选体系，严格通过 **`0/29`**（`G4: 0/29`）。
- **触发停机线**：依据 [`Q14-REOPENING-CHARTER-2026-12-27.zh.md`](Q14-REOPENING-CHARTER-2026-12-27.zh.md) §5，`0/16` 触发对**开放式档案馆捞针（open-ended archive trawling）**的停止条件。[`docs/LOOP.md`](../LOOP.md) 中 `L11` 维持 `open` / `contested`，本报告**不**修改 `LOOP.md`，也**不**宣称闭合原 `Q14` 正半边（`q14_positive_half_closed = false`）。
- **性质说明**：只读元数据与文献审计汇总（基于 Swarm 看板 `#50`、`#51`、`#54`、`#55` 及独立审阅核验 `#56`）。零合成玩具、零捏造指标；所有未经核实的原始仓库编号或数值均显式保留 `unverified` 标注。

---

## 1. 门编号口径对齐（Wave 2 简报 vs `OpenOntologyBoundary` / `T1-09` 规范编号）

Wave 2 子线简报与 [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean)（`AdmissibleGenesisWitness`）/ [`T1-09` v1](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md) 的规范门编号存在对调与扩展，特此显式对齐，避免引用歧义：

| 规范编号（`OpenOntologyBoundary` / `T1-09`） | 含义 | Wave 2 简报对应标签 |
|---|---|---|
| **`G1`** (`noPreFedMenu` / `G1_no_pre_fed_menu`) | 无预喂概念菜单、硬编码分裂规则、奖励表或预训练 LLM 概念先验 | Wave 2 **`G1`**（无菜单/预置切分/LLM 神谕） |
| **`G2`** (`verifiablePreHistory` / `G2_verifiable_pre_distinction_history`) | 可核验的区分前历史档案与时间戳（freeze-before-transition） | Wave 2 **`G2`** 中的档案与时间戳部分 |
| **`G3`** (`nonAuthorGenerator` / `G3_non_author_generator`) | 非作者控制的真实/外部生成载体 | Wave 2 **`G2`** 中的非作者生成部分（并在 `W2-*` 表中单列 `T1-09 G3`） |
| **`G4`** (`separatesBeyondFixedMenu` / `G4_separation_from_fixed_feature_selection`) | 能与解释 B（漂移、既存变异、固定基函数/特征选择、事后重标）严格区分 | Wave 2 **`G4`**（可排除解释 B 负对照） |
| *（[`Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md) §3.4 附加要求）* | `qNew ⊇ QOld` 单调扩充观测器且冻结转换前 `QOld` | Wave 2 **`G3`**（`qNew ⊇ QOld` 单调扩展可观测量） |

**按规范口径统计（Wave 2 共 16 项）**：
- 严格 **`G4` 通过**：**`0/16`**（与 `T1-09` v1 合并 **`0/26`**；跨 v1+v2 去重 **`0/29`**）。
- `ext-sec-sci`（`W2-*`，8 项）洁净 **`G1` 通过**：**`0/8`**。
- `ext-bio-alife`（`EXT-BA-*`，8 项）Wave 2 严格通过数：`G1: 2/8`、`G2: 3/8`、`G3 (qNew ⊇ QOld): 0/8`、`G4: 0/8`。

---

## 2. 16 项候选体系总矩阵

> 下表 `G1–G4` 列保留 Wave 2 审核维度，并在 `W2-*` 中单列规范 `T1-09 G3`（非作者载体）。

### A. 安全、编译器、物理、天文、地学、数学与网络（`ext-sec-sci`，`0/8`）

| ID | 档案 / 系统 | W2 `G1`（无菜单） | W2 `G2`（档案+时间戳） | W2 `G3`（`qNew ⊇ QOld`） | W2 `G4`（排解释 B） | `T1-09 G3`（非作者） | 体制类型 | 核心阻断点 |
|---|---|---|---|---|---|---|---|---|
| `W2-SEC-01` | OSS-Fuzz & syzbot | `FAIL` | `PASS` | `PARTIAL` | `FAIL` | `PASS` | Retrospective | 人工编写 sanitizer（ASan/MSan/UBSan、KASAN/KMSAN/KCSAN）与系统调用文法；无冻结 `QOld` 区分新缺陷类生成与旧缺陷延迟暴露 |
| `W2-SEC-02` | LLVM Alive2（+ Rust Miri Tree Borrows） | `FAIL` | `PARTIAL` | `FAIL` | `FAIL` | `PASS` | Retrospective | 人工 IR 精化语义（Z3 SMT，LangRef 修订 8 次）；有界过程内循环展开；暴露既存缺陷而非本体生成 |
| `W2-AST-03` | ZTF 警报经纪（ALeRCE / Fink / SNAD） | `PARTIAL` | `PASS` | `PARTIAL` | `FAIL` | `PASS` | Provenance-Frozen（前瞻可行） | 物理天体无菜单，但分类器/特征/AAD 含人工天文学本体；缺预注册冻结 `QOld` 与碰撞配对以排除漂移/伪影/残缺光变曲线 |
| `W2-PHY-04` | LHC Olympics 2020 & CMS Open Data | `FAIL` (LHCO) / `PARTIAL` (CMS) | `PASS` | `PARTIAL` | `FAIL` | `FAIL` (LHCO) / `PASS` (CMS) | 盲测仿真（LHCO）/ 真实回顾（CMS） | LHCO 黑盒系 Pythia8/Delphes 注入 BSM 信号；CMS 异常检测基准「重新发现」已知顶夸克；本底误建模/堆积/定标漂移未排除 |
| `W2-GEO-05` | USGS ShakeAlert（`EPIC`/`FinDer`/`GFAST` vs `PLUM`）/ ANSS ComCat | `FAIL` | `PASS` | `PARTIAL` | `FAIL` | `PASS` | Provenance-Frozen 业务回放 | 所有算法均为人工地球物理模型；`PLUM` 绕过点源估计而非严格扩充 `EPIC`；大震/离岸偏差系已知有限断层几何限制 |
| `W2-SEC-06` | OpenSSF `malicious-packages` (OSV) & GuardDog | `FAIL` | `PASS` | `FAIL` | `FAIL` | `PASS` | Retrospective | 人工 Semgrep/YARA 规则 + **检测器到数据集循环构造**（Datadog 样本主要经 GuardDog 检出）；v1/v2→v3 换引擎非 `qNew ⊇ QOld` |
| `W2-MTH-07` | FunSearch (2024) & AlphaEvolve (2025) | `FAIL` | `PARTIAL` | `FAIL` | `FAIL` | `FAIL`（LLM 作者闭环） | 作者构建封闭 LLM 闭环 | 双重 `G1` 违规（预训练 LLM 提议器 + 人工骨架/重述/种子库/精确评估器）；静态标量目标；闭源权重与缺失匹配预算非 LLM 基线包 |
| `W2-NET-08` | RouteViews & RIPE RIS（经 BGPStream） | `PARTIAL` | `PASS` | `PARTIAL` | `FAIL` | `PASS` | Provenance-Frozen（前瞻可行） | 不可变原始 MRT 档案（1997/1999+）与真实规避（community 标签），但劫持/泄漏本体人工定义且靠事后邮件列表分诊；合法收敛噪声未排除 |

### B. 生物、演化、人工生命与生态（`ext-bio-alife`，`0/8`）

| ID | 体系 | W2 `G1` | W2 `G2` | W2 `G3`（`qNew ⊇ QOld`） | W2 `G4` | 体制类型 | 与 `T1-09` v2 关系 | 核心阻断点 |
|---|---|---|---|---|---|---|---|---|
| `EXT-BA-01` | 条形码酵母谱系追踪与多效性（Levy 2015 / Kinsler 2020） | `PARTIAL` | `PASS` | `FAIL` | `FAIL` | Retrospective | ≈ `CAND-13` | 突变体在分离后测表型；无转化前冻结 `QOld` 或解释 B 对照 |
| `EXT-BA-02` | 季节性流感 A/H3N2 & SARS-CoV-2 抗原漂移（Nextstrain / Bloom DMS） | `PARTIAL` | `PASS` | `PARTIAL` | `FAIL` | Provenance-Frozen / 部分前瞻 | 新增 | 固定 RBD/表位实验空间与变化的血清面板；漂移/上位性解释 B 未分离 |
| `EXT-BA-03` | BFF 原始汤自复制体（*Computational Life*, 2024 + 2026 复评） | `PARTIAL` | `PARTIAL` | `FAIL` | `FAIL` | Retrospective（仅核验代码） | ≈ `CAND-11` | 无可下载时间戳汤轨迹存档；固定 VM + 事后 LZ 压缩；`arXiv:2607.01483` 显示笨随机游走基线同样高效发现自复制体 |
| `EXT-BA-04` | Particle Lenia（Mordvintsev 等 2022；另注 Tierra 1991 不同） | `PARTIAL` | `FAIL` | `FAIL` | `FAIL` | 仅代码/演示 | ≈ `CAND-12` | 无可下载纵向存档；手调径向势能；确定性 ODE 初值敏感 |
| `EXT-BA-05` | 噬菌体 λ OmpF 受体创新与物种形成（Meyer 2012；2016 后续） | `PARTIAL` | `PARTIAL` | `FAIL` | `FAIL` | Retrospective | 新增 | 2012 原始 Dryad 未核实（论文标 pending）；已核实 Dryad 为 2016 后续；`J` 蛋白阶梯突变属外适应而非前瞻新本体 |
| `EXT-BA-06` | 体外 RNA 酶 / 核酶演化（Lincoln & Joyce 2009; Hayden 2011; 2019） | `FAIL` | `PARTIAL` | `FAIL` | `FAIL` | Retrospective | 新增 | 实验者设计催化筛选菜单；原始 SRA/Dryad 编号 `unverified`；隐性变异即解释 B |
| `EXT-BA-07` | NTL-LTER Cascade 全湖营养级联（Carpenter 2011） | `PASS` | `PASS` | `FAIL` | `FAIL` | Retrospective（长期存档） | 新增 | 固定监测模式（无 `qNew ⊇ QOld`）；`n=1` 湖泊配对；单通道 EWS 受 `DE-35` 教训约束 |
| `EXT-BA-08` | *P. fluorescens* SBW25 + 噬菌体 φ2 协同演化（Paterson 2010; Hall 2011） | `PASS` | `PARTIAL` | `FAIL` | `FAIL` | Retrospective | 新增 | 原始 2011 纵向存档 `unverified`（检得编号属衍生研究）；军备竞赛/FSD 依赖既存变异 |

---

## 3. 结构性发现：`EXT-BA-03` 与 `arXiv:2607.01483` 的「笨基线对偶检验」

Wave 2 最尖锐的方法论收获来自 **`EXT-BA-03`（BFF / `cubff`）** 的 2026 年 7 月后续论文：
- **Knierim, Versari, Obryk, Agüera y Arcas, & Saurous (July 2026)**, *"BFF: Simple explanations for complex phenomena"*, **[`arXiv:2607.01483`](https://arxiv.org/abs/2607.01483)**。
- 当改用直接自复制体检测器（而非整汤 LZ 压缩骤降）测量时，作者本人证明：**分布匹配的最笨基线——随机突变游走（random mutation walks）——发现自复制体的效率至少不低于成对计算汤**；限制谱系深度/宽度可阻止全局接管，却不阻止自复制体出现。
- 这在真实第三方工作中直接示范了本仓「笨基线对偶检验」：将**发现**（随机游走可匹配）与**扩散**（成对交互驱动接管）拆开后，全局压缩相变**不能**作为排除解释 B、证明开放交互式本体生成的见证。

---

## 4. 精简证据卡（已按审阅 `#54`/`#55`/`#56` 修正引文）

> 已应用的审阅修正：① `W2-SEC-01` 改为 **Zhen Yu Ding** & Claire Le Goues、**`arXiv:2103.11518`**（替换误写的 `arXiv:2103.11432`）；② `W2-AST-03` 删除误引的 `arXiv:2309.03258` 与未复核的 `zenodo.org/record/6998913`；③ `W2-GEO-05` 明确标注 `10.1785/0120220022` 为数据驱动 GMM 地面运动预测框架，而非 `PLUM` 检测论文；④ `EXT-BA-05` Burmeister et al. (2016) 期刊期号修正为 **`283(1839)`**。

### `W2-SEC-01` — OSS-Fuzz & syzbot
- **来源**：Zhen Yu Ding & Claire Le Goues, *MSR 2021*, *"An Empirical Study of OSS-Fuzz Bugs"*, DOI `10.1109/MSR52588.2021.00025`, `arXiv:2103.11518`（`#50` 记为 23,907 bugs / 316 projects，随原误标 ID 上报，此处未独立重核具体计数）；`https://github.com/google/oss-fuzz-vulns`、`https://github.com/google/oss-fuzz`、`https://syzkaller.appspot.com/`、`https://github.com/google/syzkaller/blob/master/docs/syzbot.md`；Bursey, Amiri Sani & Qian, *SyzRetrospector*, `arXiv:2401.11642`, `https://github.com/trusslab/syzretrospector`（5,570+ 报告中深度分析 559 例，平均潜伏 331.17 天）。
- **相对 `T1-09` 增量**：邻近 `CAND-05`（CWE）；增加自动化执行与崩溃二分时间戳，但漏洞类别本体仍由人工 sanitizer 定义。

### `W2-SEC-02` — LLVM Alive2（+ Rust Miri Tree Borrows）
- **来源**：Lopes, Lee, Hur, Liu & Regehr, *PLDI 2021*, DOI `10.1145/3453483.3454030`, `https://github.com/AliveToolkit/alive2`（LLVM 单测发现 47 个新 bug，8 次 LangRef 修订，有界过程内 Z3 SMT）；姊妹工作 Villani, Hostert, Dreyer & Jung, *Tree Borrows*, *PACMPL* 9 (PLDI 2025), Art. 188, DOI `10.1145/3735592`。
- **相对 `T1-09` 增量**：将 `CAND-05` 散文分类升级为形式 SMT 精化验证，但语义仍为人工编写（`G1: FAIL`）。

### `W2-AST-03` — ZTF 警报经纪（ALeRCE / Fink / SNAD）
- **来源**：Pérez-Carrasco et al., *AJ* 166(4), 151 (2023), DOI `10.3847/1538-3881/ace0c1`（`alerce.online`）；Möller, Peloton, Ishida et al., *MNRAS* 501(3), 3272–3288 (2021), DOI `10.1093/mnras/staa3602`, `arXiv:2009.10185`（`https://fink-portal.org/api/v1/search`）；Pruzhinskaya, Kornilov, Dodin et al., *A&A* 715, A113 (2026), DOI `10.1051/0004-6361/202660215`, `arXiv:2603.29511`；SNAD ZTF DR3 Zenodo `10.5281/zenodo.4318700`。
- **相对 `T1-09` 增量**：邻近 `CAND-01`/`CAND-08`；提供持续、真实物理、不可变时间戳的数据流，具备未来预注册潜力。

### `W2-PHY-04` — LHC Olympics 2020 & CMS Open Data
- **来源**：Kasieczka, Nachman, Shih et al., *Rep. Prog. Phys.* 84, 124201 (2021), DOI `10.1088/1361-6633/ac36b9`, `arXiv:2101.08320`；Zenodo `10.5281/zenodo.3563076`（Pythia8/Delphes 1M QCD 双喷注 + 黑盒）与 `10.5281/zenodo.3547721`；CMS Open Data：Komiske et al., *PRD* 101, 034009 (2020), DOI `10.1103/PhysRevD.101.034009`, `arXiv:1908.08542`（`DOI:10.7483/OPENDATA.CMS.UP77.P6PQ`）；Knapp et al., `arXiv:2005.01598`（`oliverkn/alad-for-lhc`）。
- **相对 `T1-09` 增量**：邻近 `CAND-08`；增加盲盒解盲协议（LHCO）与真实对撞机粒子数据（CMS），但仍止于已知目标与 `G4`。

### `W2-GEO-05` — USGS ShakeAlert（`EPIC` / `FinDer` / `GFAST` vs `PLUM`）& ANSS ComCat
- **来源**：USGS OFR 2018-1155, DOI `10.3133/ofr20181155`；Cochran et al., *SRL* (2018), DOI `10.1785/0220170138`（TCP）；Kilb et al., *JGR Solid Earth* (2021), DOI `10.1029/2020JB021053`（PLUM 回顾）；Cochran et al., *BSSA* (2022), DOI `10.1785/0120210259`（PLUM 优化）；*BSSA* (2023), DOI `10.1785/0120220022`（**数据驱动 GMM 地面运动预测框架**：*"A Real-Time and Data-Driven Ground-Motion Prediction Framework for Earthquake Early Warning"*，非 PLUM 检测论文）；Lux et al., *BSSA* (2026), DOI `10.1785/0120250232`（2024-12-05 Mw 7.0 Cape Mendocino 评估）。
- **备注**：NOAA SWPC 曾初查，因未核实到单一冻结模型评估 DOI，故未纳入评分。
- **相对 `T1-09` 增量**：邻近 `CAND-01`；增加制度化的业务回放认证平台，但仍为人工模型替换。

### `W2-SEC-06` — OpenSSF `malicious-packages` (OSV) & Datadog `GuardDog`
- **来源**：`https://github.com/ossf/malicious-packages`（OSV `MAL-`）、`https://github.com/ossf/package-analysis`、`https://github.com/DataDog/malicious-software-packages-dataset`（29,800+ 包，主要经 GuardDog 识别）、`https://github.com/DataDog/guarddog`（v1/v2 Semgrep → v3 YARA/`yara-python`）；Zhou et al., `arXiv:2404.04991`, DOI `10.48550/arXiv.2404.04991`。
- **相对 `T1-09` 增量**：邻近 `CAND-05`；新增活跃供应链恶意载荷与 OSV 时间戳，但引入检测器-数据集直接循环性。

### `W2-MTH-07` — FunSearch (2024) & AlphaEvolve (2025)
- **来源**：Romera-Paredes et al., *Nature* 625, 468–475 (2024), DOI `10.1038/s41586-023-06924-6`, `https://github.com/google-deepmind/funsearch`；Novikov et al., `arXiv:2506.13131` (June 2025), `https://github.com/google-deepmind/alphaevolve`。
- **相对 `T1-09` 增量**：`CAND-09`（Voyager）/ `CAND-10`（OMNI-EPIC）在形式数学与代码领域的直接对应，确认 LLM 驱动发现撞上同样的双重 `G1` 墙。

### `W2-NET-08` — RouteViews & RIPE RIS（经 BGPStream）
- **来源**：Orsini et al. (CAIDA), *ACM IMC 2016*, DOI `10.1145/2987443.2987482`, `https://github.com/CAIDA/bgpstream`；`archive.routeviews.org`（1997-11-08 起 MRT 归档）、`data.ris.ripe.net`（`rrc00` 自 1999-09 起）；Birge-Lee, Apostolaki & Rexford, *"Global BGP Attacks that Evade Route Monitoring"*, `arXiv:2408.09622`（DOI `10.48550/arXiv.2408.09622`）；Jaw et al., *TMA 2024*, DOI `10.23919/TMA62044.2024.10559067` / IEEE *TNSM*, DOI `10.1109/TNSM.2026.3671613`（2014–2023 系列劫持）；Chen et al. (*SHAMAN*), *NDSS*, DOI `10.14722/ndss.2026.230097`（`arXiv:2606.23071`）。
- **相对 `T1-09` 增量**：邻近 `CAND-01`/`CAND-05`；**最强真实基础设施 `Q14-Alignment` 类比**——子前缀 + community 标签（`NO_EXPORT`）可规避 RouteViews/RIPE RIS 本身，构成 `FiniteLog` 盲区与带外外部探针必要性的现实对照。

### `EXT-BA-01` — 条形码酵母谱系追踪与多效性
- **来源**：Levy et al. (2015) *Nature* 519:181–186, DOI `10.1038/nature14279`（原始 BioProject ID: `unverified`）；Kinsler, Geiler-Samerotte & Petrov (2020) *eLife*, DOI `10.7554/eLife.61271`, `https://github.com/grantkinsler/1BigBatch`。
- **存档**：NCBI BioProjects `PRJNA310010`、`PRJNA388215`、`PRJNA641718`（Kinsler 2020 SRA）。

### `EXT-BA-02` — 季节性流感 A/H3N2 & SARS-CoV-2 抗原漂移 vs DMS / Nextstrain
- **来源**：Huddleston et al. (2020) *eLife* 9:e60067, DOI `10.7554/eLife.60067`；Starr et al. (2020) *Cell* 182(5):1295–1310.e20, DOI `10.1016/j.cell.2020.08.012`。
- **存档**：`https://github.com/blab/flu-forecasting`、`https://github.com/jbloomlab/SARS-CoV-2-RBD_DMS`、`https://github.com/jbloomlab/SARS2_RBD_Ab_escape_maps`、Omicron 后续 BioProject `PRJNA770094`。（逃逸图精确 Zenodo DOIs：`unverified`。）
- **亮点**：本轮时间分离最强的生物记录（2020-09 DMS/HI 预测早于 Omicron），但受制于固定 RBD/血清实验本体与漂移解释 B。

### `EXT-BA-03` — BFF 自复制体涌现（*Computational Life* + 2026 复评）
- **来源**：Agüera y Arcas et al. (2024), `arXiv:2406.19108`, `https://github.com/paradigms-of-intelligence/cubff`；后续 Knierim, Versari, Obryk, Agüera y Arcas & Saurous (July 2026), `arXiv:2607.01483`。
- **存档**：仅代码库已核实；可下载原始时间戳汤轨迹存档：`unverified`。

### `EXT-BA-04` — Particle Lenia（对照：Tierra 1991）
- **来源**：Mordvintsev, Niklasson & Randazzo (Dec 2022), `https://google-research.github.io/self-organising-systems/particle-lenia/`（无 arXiv 预印本）。（Tierra v6.02 移植：`https://github.com/bioerrorlog/Tierra`，同样仅代码无冻结存档。）
- **存档**：仅交互演示/Colab；冻结纵向轨迹存档：`unverified`。

### `EXT-BA-05` — 噬菌体 λ OmpF 受体创新与物种形成
- **来源**：Meyer et al. (2012) *Science* 335(6067):428–432, DOI `10.1126/science.1214449`；Burmeister, Lenski & Meyer (2016) *Proc. R. Soc. B* **283(1839)**:20161528, DOI `10.5061/dryad.2tj43`；Meyer et al. (2016) *Science* 354(6317):1301–1304, DOI `10.5061/dryad.4qb79`。
- **防幻觉标注**：2012 原文 Dryad 链接标注 pending（Scribd 出现的 `dryad.sh7rm2pt` 记为 `unverified` 并排除）。`J` 蛋白阶梯突变在原受体 `LamB` 上即受正选择（外适应，非前瞻新本体）。

### `EXT-BA-06` — 体外 RNA 酶 / 核酶演化与适应度景观
- **来源**：Lincoln & Joyce (2009) *Science* 323(5918):1229–1232, DOI `10.1126/science.1167856`（`PMC2652413`）；Hayden, Ferrada & Wagner (2011) *Nature* 474(7349):92–95, DOI `10.1038/nature10083`；Pressman et al. (2019) *JACS*, DOI `10.1021/jacs.8b13298`；Bendixsen et al. (2019) *PLoS Biol.*, DOI `10.1371/journal.pbio.3000300`。
- **存档**：Hayden 2011 / Pressman 2019 / Bendixsen 2019 公共原始 SRA/Dryad/Zenodo 编号：`unverified`。

### `EXT-BA-07` — NTL-LTER Cascade 全湖营养级联
- **来源**：Carpenter et al. (2011) *Science*, DOI `10.1126/science.1203672`（Peter/Paul/Tuesday Lake）。
- **存档（EDI）**：浮游动物 1984–2016 DOI `10.6073/pasta/6fc6015c620056034512fde089d50c27`；浮游植物 1984–2015 DOI `10.6073/pasta/05074f1e58c54e2f71b0b3774e9a90bc`（`knb-lter-ntl.353.4`，早期版本 `10.6073/pasta/364622a6632f857289f9abc6a99d3ae7`）。

### `EXT-BA-08` — *P. fluorescens* SBW25 + 噬菌体 φ2 协同演化
- **来源**：Paterson et al. (2010) *Nature* 464(7286):275–278, DOI `10.1038/nature08798`（EMBL `FN594518`）；Hall, Scanlan, Morgan & Buckling (2011) *Ecol. Lett.* 14(7):635–642, DOI `10.1111/j.1461-0248.2011.01624.x`。
- **存档**：Hall 2011 原始纵向档案：`unverified`（检得的 Dryad `10.5061/dryad.53b6n5f`、ENA `PRJEB21728`、SRA `PRJNA476209` 属后续衍生研究，未核实为 2011 原始数据集）。

---

## 5. 未来仅有的 3 条潜在预注册线索（均**不**在今日闭合 `L11`）

若且唯若 Ren 另行授权具体预注册协议，才考虑以下三条线索（开放式档案搜寻按宪章 §5 停止）：

1. **`W2-AST-03`（ZTF / Fink / ALeRCE）**：不可变实时物理天象流，适合未来冻结 `QOld`（测光 → +光谱 `qNew ⊇ QOld`）做前瞻新奇检验。
2. **`W2-NET-08`（RouteViews / RIPE RIS）**：面向 **`Q14-Alignment`** 的最强现实盲区档案（`arXiv:2408.09622` 监控规避 = `FiniteLog` 盲区，验证带外外部探针端口必要性）。
3. **`EXT-BA-02`（流感 / SARS-CoV-2 DMS & Nextstrain）**：现有转换前时间戳最强的生物读数（2020-09 DMS 早于 Omicron），但仍受固定 RBD/血清实验本体与漂移解释 B 限制。

*(关联文件：[`Q14-REOPENING-CHARTER-2026-12-27.zh.md`](Q14-REOPENING-CHARTER-2026-12-27.zh.md) · [`Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md`](Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md) · [`t1-09-open-ontology-supply-v1/RESULTS.md`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md) · [`t1-09-open-ontology-supply-v2/RESULTS.md`](../../empirical/external/t1-09-open-ontology-supply-v2/RESULTS.md) · [`docs/LOOP.md`](../LOOP.md))*
