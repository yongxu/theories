# 外部载体供给审计与前瞻 `QOld` 基准（v2）架构衔接

> **状态声明（`2026-12-27`）**：本文汇总第三轮两项**已合入、零外部实跑**的准备性成果与 `main` 上已有的第一/二轮形式支柱。[`docs/LOOP.md`](../LOOP.md) **`L11` 维持 `open`**，`q14_positive_half_closed = false`；零外部实验运行、零批量数据下载、零 OSF 公开时间戳登记、零付费 API 或 GPU 调用。

## 1. 三层边界：已证、已冻结未跑、尚未供给

| 层级 | 状态 | 入口与口径 |
|---|---|---|
| **形式定理（第一/二轮，已在 `main`）** | 已证（仅在各自显式前提内成立） | 6 个纯 `Dao.Core` / 零公理思路模块 + 2 个 `Std3` Mathlib 模块（见 §4），严守 `验 ⊭`、`独 ⊭` 与 [`B-TCB` / `B-INPUT` / `B-ORACLE`](../TCB-ASSUMPTIONS.zh.md) 边界 |
| **外部载体供给审计 v2（第三轮）** | `INCONCLUSIVE`（Track A `SUPPLY_LIMITED`；Track B 就绪 `2/4`） | [`t1-09-open-ontology-supply-v2/RESULTS.md`](../../empirical/external/t1-09-open-ontology-supply-v2/RESULTS.md)（只读元数据审计，零下载） |
| **前瞻 `QOld` 基准 v2（第三轮）** | `WEI`（`FROZEN_AWAITING_EXTERNAL_DATA`） | [`q14-prospective-qold-benchmark-v2/PROTOCOL.md`](../../empirical/external/q14-prospective-qold-benchmark-v2/PROTOCOL.md) · [`RESULTS.md`](../../empirical/external/q14-prospective-qold-benchmark-v2/RESULTS.md) · [`evaluator.py`](../../empirical/external/q14-prospective-qold-benchmark-v2/evaluator.py)（`0` 次外部运行） |

> 严禁把形式定理、合成夹具单测或 Track B 校准/公共符号数据**折算**为 `Q14` 正半边（开放本体起源）的外部实证。

---

## 2. 外部载体供给审计 v2（`T1-09-OPEN-ONTOLOGY-SUPPLY-V2`）

- **范围与零重叠**：新增 10 个真实外部系统 `CAND-11..CAND-20`（全部经 `2026-12-27` 只读 `search_web` 核验出处；与 [`t1-09-open-ontology-supply-v1`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md) 的 `CAND-01..CAND-10` ID 重叠为 `0`、规范化名称重叠为 `0`）。
- **冻结与精确性**：`FREEZE-SPEC.json` 在先导提交中锁定 `PROTOCOL.md`、`audit_matrix.json`、`run_supply_audit.py`（纯标准库 `int`/`Fraction`，零浮点、零裸 `assert`）；[`status.json`](../../empirical/external/t1-09-open-ontology-supply-v2/status.json) 为 `empirical-verdict-manifest/v1` / `external-world` / `INCONCLUSIVE`（`quarantined: false`）。

### 2.1 Track A：`Q14` 开放本体准入（`CAND-11..CAND-16`）— **`0/6` `SUPPLY_LIMITED`**

| 汇总 | 范围 | 四门全过 (`G1`–`G4`) | `G1` | `G2` | `G3` | `G4` | 最接近 |
|---|---|---:|---:|---:|---:|---:|---|
| v1 | `CAND-01..CAND-10` | `0/10` | `2/10` | `7/10` | `10/10` | `0/10` | `CAND-01`（`3/4`） |
| v2 Track A | `CAND-11..CAND-16` | **`0/6`** | `5/6` | `2/6`（`1/3`） | `6/6` | **`0/6`** | `CAND-13`、`CAND-14`（`3/4`） |
| **v1 + v2 合并** | **16 个独立系统** | **`0/16`** | `7/16` | `9/16` | `16/16` | **`0/16`** | `CAND-01`、`CAND-13`、`CAND-14` |

- 瓶颈已从「人工菜单」（`G1` 由 `1/5` 升至 `5/6`）转向**缺少封装好的分化前 `QOld` + 固定特征基线坍缩见证**（`G4` 在 16 个系统中全灭 `0/16`），且 4 个 ALife 代码仓均缺冻结的纵向轨迹归档（`G2: UNKNOWN`）。
- BFF（`CAND-11`）面临后续简约基线质疑 `arXiv:2607.01483`，再次印证不配锁死笨基线不得归因「涌现」。

### 2.2 Track B：校准与公共符号就绪度（`CAND-17..CAND-20`）— **`2/4` 就绪（非 `Q14` 证据）**

- **就绪（`4/4`）**：
  - **`CAND-18`**：NOAA GML / WMO-GAW CO2 CCL 标度（`X2007` vs `X2019`，美国公有领域，`$0`）。适合独立验证无锚/标度漂移审计，**不是** `Q14` 起源证据。
  - **`CAND-20`**：OSV.dev / `ossf/osv-schema` 宽松许可子集（排除 `CC-BY-NC-ND 4.0`）+ NIST NVD API 2.0（`$0`）。适合独立验证上游到下游公共符号转换延迟，**不是** `Q14` 起源证据。
- **未就绪**：`CAND-17`（BIPM Circular T：贡献实验室原始时钟数据受二次使用许可限制，`C4: FAIL`）；`CAND-19`（Debian Reproducible Builds & SLSA：全量重建重算力，`C4: UNKNOWN`，仅小样本 `.buildinfo` 尚待核验）。

---

## 3. 前瞻 `QOld` 基准 v2（`Q14-PROSPECTIVE-QOLD-BENCHMARK-V2`）

- **定位**：覆盖 `PROSP-ALIFE-CONT-2027` 与 `PROSP-BIO-CLONE-2027` 两条轨道的**协议与精确评测器**。[`FREEZE-SPEC.json`](../../empirical/external/q14-prospective-qold-benchmark-v2/FREEZE-SPEC.json) **仅**锁定 `PROTOCOL.md`、`evaluator.py`、`test_evaluator.py`（本地 git 冻结，未做 OSF 公开时间戳登记）；[`status.json`](../../empirical/external/q14-prospective-qold-benchmark-v2/status.json) 保持 **`overall_verdict = "WEI"`**（`FROZEN_AWAITING_EXTERNAL_DATA`，`0` 外部运行，`q14_positive_half_closed = false`）。
- **算术与路由契约**：纯 Python 3.11+ 标准库，100% 精确 `int`/`Fraction`，**零 `float`、零超越函数、零裸 `assert`**（在 `python3 -B -O` 下通过）。输出有理数统一为约简 `"p/q"` 字符串。严格优先级：
  `SCHEMA_INVALID` → `SUPPLY_LIMITED`（`S1`–`S4`）→ `REFINEMENT_VIOLATED`（`qNew ⊇ QOld`）→ `LEAKING_QOLD_OR_NC_FAILED` → `INSUFFICIENT_POWER` → `DEFEATED` / `MIXED` / `INCONCLUSIVE` / `PASS`。

### 3.1 修复的 5 项 LTEE v1 缺口与 2 项独立审阅修正

对照 [`q14-ltee-citplus-prospective-v1/RESULTS.md`](../../empirical/external/q14-ltee-citplus-prospective-v1/RESULTS.md) §5 / §5.1 与审阅记录：

1. **消除 `H1` 死分支**（原 `run_ltee_route_a.py:1044-1065`）：满足供给/细化/对照/检验力后无条件执行 `Ker(QOld)` 碰撞不一致对检验、精确 Fisher 检验、精确比率差及层内汇总。
2. **双段 `NC3_QOLD_HIDDEN_READING_B`**（原 `run_ltee_route_a.py:710`）：同时强制 (a) `OBS_QOLD` 在 `t_pre` 与哨兵集上严格盲区（拒绝类似种群 ID `1/1` 的泄漏）及 (b) 捕获 `QOld` 盲区下潜藏的解释 B 陷阱。
3. **事前精确检验力门控**（`INSUFFICIENT_POWER`）：检查 McNemar `min_p > alpha`、给定 `p_alt` 下的精确二项检验力、`1 / N_perm > alpha`、`H1` 分母可达 `min_p_fisher > h1_pair_alpha` 与精确枚举预算上限（零蒙特卡洛）。
4. **消除冻结前结果泄漏与 `REL606` 回退**：协议零预填事后计数；强制每单元显式携带 `unit_id`、`population_id`、`qold`、`qnew`。
5. **非空真 `NC1` 与全对 `qNew ⊇ QOld` 细化**：单类 `NC1`/`H3`/`NC3` 诚实标为 `VACUOUS_*` 并阻塞 `PASS` → `INCONCLUSIVE`；任意配对违背 `qNew ⊇ QOld` 直接判 `REFINEMENT_VIOLATED`。
6. **审阅修正 A（统计严谨性）**：`exact_fisher_pvalue(..., sided="one")` 改为**固定预设上尾** `P(X >= k_1)`，不再根据观测到的 `rate1` 与 `rate2` 大小事后切换尾向（消除两倍 I 类错误膨胀），并补 `rate1 < rate2` 回归测试。
7. **审阅修正 B（精确分数与控制组 `S1`）**：将 `PROTOCOL.md` / `RESULTS.md` 中的四位截断小数替换为精确约简分数（例：`alpha=1/20, p_alt=4/5, m=12` 单侧精确值为 `27262976/48828125` ≈ `0.5583`，双侧 `27263197/48828125` ≈ `0.5584`，严格标注 `≈`）；并将 `S1` 的 `missing_qold_count` 扩展至 `t_pre` / `nc1` / `nc3` 全部控制组（另在文档中明确无 `/` 的裸字符串为名义 ID 而非有理数）。

### 3.2 合成单测与残留边界

- [`test_evaluator.py`](../../empirical/external/q14-prospective-qold-benchmark-v2/test_evaluator.py)：**`15/15` 通过**（`python3 -B -O -m unittest`）——**仅验证评测器代码与路由逻辑的合成单元测试，绝不是 `Q14` 外部实证证据**。
- **自适应观测器提示**：`evaluator.py` 的分层置换检验是**固定预测条件超几何精确置换**（小空间直接枚举，大空间精确整数 DP 卷积），不在每次置换中重拟合自适应 LOO 分类器；自适应运行器须自行实现带预算上限的重拟合精确枚举。

---

## 4. 与 `main` 上第一/二轮形式支柱的衔接

下表严格区分**已在 `main` 证毕的数学定理**（及其前提）与**尚未执行的外部检验**：

| 模块（`main` 路径） | 类型 / 前提边界 | 已证核心结果 | 对应待验外部面（尚未执行） |
|---|---|---|---|
| [`AnchorFreeCalibration.lean`](../../formal/Dao/Alignment/Theory/AnchorFreeCalibration.lean) | 纯 `Dao.Core`；`P` 双重否定稳定、逐通道漂移 | `anchorFreeCalibrationIff`：无锚跨通道恢复充要条件、共移盲区墙与静态等价笨基线 | Track B `CAND-18`（NOAA/WMO `X2007` vs `X2019`） |
| [`AffineCalibrationRenewal.lean`](../../formal/Dao/Analysis/Dynamics/AffineCalibrationRenewal.lean) | `Std3` Mathlib；外部可信 `0/1` 与仿射通道 | `allSignsTransferIff`：仿射标度重标保号充要条件、非仿射别名与时域后共移失明 | Track B `CAND-18`（对照仿射 vs 非仿射标度漂移边界） |
| [`MicroToPublicSignBridge.lean`](../../formal/Dao/Alignment/Theory/MicroToPublicSignBridge.lean) | 纯 `Dao.Core`；给定 `(emit, deliver)` 与 `retract` | `microToPublicSignIff`：微观分化升格为无共享词典公共可复核符号的充要条件及三反例 | Track B `CAND-20`（OSV.dev + NVD 公共符号转换与延迟） |
| [`CausalAbstraction.lean`](../../formal/Dao/Core/Structure/CausalAbstraction.lean) | 纯 `Dao.Core`；离散动作系统与伪距 `SlackDist` | `laxCausalOpenLoopKernelTransfer` / 闭环迁移；`CausalGoodhart` 把被动近似与干预失败接回 `FiniteLog` | `Q14` v2 `H1`/`NC3`（检验宏观 `QOld` 近似与干预分离） |
| [`CatalyticBlock.lean`](../../formal/Dao/Core/Dissipation/CatalyticBlock.lean) | 纯 `Dao.Core`；`OrderedScale` 与步幅 `≥ 2` 调度 | `catalyticBlockGfpViability` 与顺序级联可达界（无减法永久存续与步幅分离） | 长期开放载体（当前无合适外部轨迹包） |
| [`CatalyticComposition.lean`](../../formal/Dao/Core/Dissipation/CatalyticComposition.lean) | 纯 `Dao.Core`；耦合开放组件与 `QuasiDist` | `coupledOpenCatalyticGfpViability` 及催化边际对角墙 `catalyticCompressionDiagonal` / `metricPackingWall` | 与 `Q14` 固定特征/有限库盲区假设呼应（无外部实测） |
| [`FallibleInquiryBounds.lean`](../../formal/Dao/Core/Communication/FallibleInquiryBounds.lean) | 纯 `Dao.Core`；有限加权场景表 | `coverageLeErrorsAddTimedReach`：定量覆盖率上界（误差 + 时限前可达权重）与 `timedReachSplitPassesBad` | `Q14` v2 `t_pre` / `H3` 时限与 `NC3` 哨兵（未运行） |
| [`MarkovBlanketCritique.lean`](../../formal/Dao/Analysis/Dynamics/MarkovBlanketCritique.lean) | `Std3` Mathlib；线性稳态与同步 EM 离散化 | `emLosesInternalExternalWithCirculation`：有环流时 `h=1/10` 同步离散化破坏内外条件独立 | 提醒 ALife 连续系统模拟器（`CAND-12` 等）须审计离散化伪影 |

---

## 5. Ren 授权菜单（执行前必须显式择项）

所有项默认**未执行**，按成本、权限与风险严格分为三档：

### (a) `$0` 公开只读数据集下载（无付费 API、轻量本地计算）
1. **Track B 校准试点 — `CAND-18`（NOAA GML / WMO CCL CO2）**：拉取 `getresults.php` / `getresultsx2007.php` 小型公有领域标度表，检验 `X2007` vs `X2019` 回顾性标度漂移审计（**非 `Q14` 证据**）。
2. **Track B 公共符号试点 — `CAND-20`（OSV.dev 宽松子集 + NVD API 2.0）**：限定 `CC0`/`MIT`/`BSD`/`Apache-2.0`/`CC-BY 4.0` 子集（排除 `CC-BY-NC-ND 4.0`）与限速 NVD 查询，审计上游与下游转换延迟（**非 `Q14` 证据**）。
3. **Track A 轻量前瞻试点 — `CAND-13`（酵母条形码谱系演化）**：仅下载 *eLife* 2020（`10.7554/eLife.61271`）小型 CC-BY 4.0 源数据表（不下原始扩增子 SRA），对接冻结后的 `q14-prospective-qold-benchmark-v2` 评测器。**注意**：冻结的 v2 `evaluator.py` 存在 [`ERRATUM.md`](../../empirical/external/q14-prospective-qold-benchmark-v2/ERRATUM.md) 记录的两处已核实缺陷（`qnew := qold` 非严格精化 / 预测未绑定读出，以及 `extra_observers` 可覆盖保留观察者键名），**严禁**直接用于外部数据；须先在 Ren 授权下于新版本化测试脚手架中修复两处缺陷后方可运行。
4. **Track B 范围核查 — `CAND-19`（Debian `.buildinfo` 极小样本）**：仅拉取固定小批 `.buildinfo` 清单（零二进制重建）以判定 `C4`。

### (b) 可选 OSF 公开预注册时间戳
- 在下载档位 (a) 任意数据**之前**，将冻结后的 `PROTOCOL.md` / `FREEZE-SPEC.json` 提交至 OSF 公开时间戳登记。**属对外公开行为（`AGENTS.md` §7），目前未执行。**

### (c) 暂停项：高算力 / 许可受限 / 付费选项（严禁自动执行）
- **`CAND-14` 大肠杆菌 MEGA-plate 原始 WGS**（`PRJNA321544` / `SRP077287`）：海量 FASTQ 下载与比对算力。
- **GPU ALife 模拟重跑**（`CAND-11` BFF、`CAND-15` JaxLife、`CAND-16` Coralai）：需专用算力，且 `CAND-15`/`CAND-16` 缺显式根目录软件 `LICENSE`。
- **`CAND-17` BIPM 原始实验室时钟数据**：虽可技术拉取，但非 UTC 二次使用须获各贡献实验室许可。
- **`CAND-19` Debian 全量二进制复现构建**：高镜像与 CPU 开销。
- **任何付费 API 或付费 GPU 云任务**：授权额度为 `$0`。
