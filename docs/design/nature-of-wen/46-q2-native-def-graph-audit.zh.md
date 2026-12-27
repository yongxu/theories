# 46 · `Q2` 真实语料定义依赖图审计：原生《文》`.wenz` 语料与 `formal/Dao/` 模块依赖

> **日期：** 2026-12-18  
> **定位：** 针对 [`ORIGINAL-QUESTIONS-AUDIT.zh.md`](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L48-L52) 中 `Q2`（「概念不可能都无循环地定义，自指是否不可避免？」「什么会迫使改口：有人证明《文》核心词汇的定义依赖图有良基，或者给出一处不可消除的循环」）的**真实全量语料实证审计**。本文件只记录实测统计与严格 [`B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md) 边界（兼防 `DE-30` 过度宣称），**未修改** `ORIGINAL-QUESTIONS-AUDIT.zh.md` 与任何 `.wenz` / `.lean` 源文件，亦未运行 `lake` 或 `cargo`。

---

## 一、实测入口与可复现工件

- **审计脚本：** [`wen/scripts/audit_native_def_graph.py`](../../../wen/scripts/audit_native_def_graph.py)（纯 Python 标准库、零浮点、零裸 `assert`、`python3 -B -O` 安全）
- **确定性审计账本：** [`wen/spec/native_def_graph_audit.json`](../../../wen/spec/native_def_graph_audit.json)（`schema: "native-def-graph-audit-v1"`，含全部 5 份 `.wenz` 与 114 份 `formal/Dao/` 文件 SHA-256 锁定）
- **单元测试与防篡改校验：** [`wen/tests/test_audit_native_def_graph.py`](../../../wen/tests/test_audit_native_def_graph.py)（含合成多节点环、非归纳自环、注释/字符串剥离、`formal/Dao/` 环检测与 SHA-256 篡改拒绝）
- **复核命令：** `python3 -B -O wen/scripts/audit_native_def_graph.py --check`

---

## 二、原生《文》全量 `.wenz` 语料实测结果

对 [`wen/wen-native/`](../../../wen/wen-native/00_c0_bootstrap.wenz) 全部 5 份文件（`00_c0_bootstrap.wenz` .. `04_c4_complete_tree.wenz`）执行完整词法注释/字符串剥离与 AST 符号引用解析：

| 指标 | 实测数值 | 说明 |
|---|---|---|
| 单元数（`子`） | `31` | 与 [`native_port_ledger.json`](../../../wen/spec/native_port_ledger.json) `31` 单元完全一致（`unit_depends_on_mismatches = []`） |
| 顶层声明总数 | `1097` | `归纳`（`体`）`66` · `定义`（`用 透`）`487` · `封藏`（`用 藏`）`1` · `立`（`用 立`）`2` · `律`（`律 藏`）`541` |
| 命名符号总数 | `1275` | `1097` 声明 + `66` 归约算子（`归`） + `112` 构造子（`构`）；零重名、零局部绑定遮蔽全局符号 |
| 未定义引用 / 前向引用 | `0` / `0` | 所有自由引用均落在语料内部声明、构造子或归约算子中；按文件顺序无前向引用 |
| 原始引用边 / 剥离归纳自环后边数 | `8058` / `7993` | 仅剥离 `65` 条归纳内部 `t -> t` 自引用边（`空` 无构造子故无自环） |
| 归纳自引用分解 | `66 = 1 + 4 + 61` | 零构造子 `1`（`空`）；构造子**字段**递归 `4`（`列表`、`数`、`标迹`、`迹`）；仅返回类型提及自身 `61` |
| **非归纳自环（`非 体` 的 `v -> v`）** | **`0`** | Tarjan SCC 未检出任何非归纳自环 |
| **多节点强连通分量（`\|SCC\| >= 2`）** | **`0`** | Tarjan SCC 未检出任何互递归或跨声明循环 |
| 语料内零依赖基元（`IsPrimitive`） | `44` | 剥离归纳自环后 `out_degree == 0`：`归纳` `28` + `定义` `16`（如 `空`、`真`、`然否`、`数`、`动`、`框`、`参无关` 等；原图零边 `17` 个） |
| 声明级 `RankedDef` 拓扑分层 | `15` 层（`0..14`） | 严格良基、`max_rank = 14`；最深节点为 `F03-S7` 的 `全脊总契`（`rank = 14`） |
| 单元级依赖图（`31` 节点） | `157` 边、`11` 层（`0..10`） | 无环；`max_rank = 10`（`F03-S7`），`C1-LOGIC` 为唯一 `rank = 0` 根单元 |

**分层分布（`per_stratum_counts`，`0..14`）：**  
`0: 44` · `1: 140` · `2: 191` · `3: 203` · `4: 153` · `5: 133` · `6: 74` · `7: 57` · `8: 47` · `9: 24` · `10: 15` · `11: 8` · `12: 3` · `13: 4` · `14: 1`（总计 `1097`）。

---

## 三、`formal/Dao/` Lean 模块导入 DAG 实测结果

对 `formal/Dao/{Core,Analysis,Learning,Alignment}`（含 4 份桶模块 `Dao.{Core,Analysis,Learning,Alignment}`，不含 `Dao.Test.*`）执行导入头解析与 Tarjan SCC：

- **模块数：** `114` 份模块（`Core: 50` · `Analysis: 22` · `Learning: 11` · `Alignment: 31`；其中叶子模块 `110` 份）。
- **内部 `Dao.*` 导入边：** `600` 条，未解析导入 `0` 条。
- **环检测：** 自环 `0`、多节点 SCC `0`，严格无环（`is_acyclic = true`）。
- **零 `Dao.*` 导入根基元（`5` 份）：**
  - **纯 `Init` 根（零 `Dao.*` / 零 `Lean` / 零 `Mathlib` 显式导入，`2` 份）：** [`Dao.Core.Arithmetic`](../../../formal/Dao/Core/Kernel/Arithmetic.lean)、[`Dao.Core.LocalDependence`](../../../formal/Dao/Core/Communication/LocalDependence.lean)；
  - **`Lean` 元编程根（`1` 份）：** [`Dao.Core.Meta`](../../../formal/Dao/Core/Meta.lean)；
  - **`Mathlib` 分析根（`2` 份）：** [`Dao.Analysis.GeometricIncrement`](../../../formal/Dao/Analysis/Dynamics/Envelopes.lean)、[`Dao.Analysis.ReadBudget`](../../../formal/Dao/Analysis/Decision/ReadBudget.lean)。
- **模块 `RankedDef` 深度：** 含桶模块 `16` 层（`0..15`，`max_rank = 15`，最深为 `Dao.Analysis`）；仅计 `110` 份叶子模块时 `15` 层（`0..14`，`max_rank = 14`，最深为 [`Dao.Analysis.CommutantDrain`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean) 与 [`Dao.Analysis.ProbAdaptiveSync`](../../../formal/Dao/Analysis/Quotients/ProbAdaptiveSync.lean)）。各类别区间：`Core [0..11]`、`Analysis [0..15]`、`Learning [3..13]`、`Alignment [5..12]`。

---

## 四、诚实边界（[`B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md) 与防过度宣称 `DE-30`）与 `Q2` 回答范围（必须拆开说的三件事）

1. **词法/AST 符号引用图 ≠ 内核类型检查依赖图：**
   - 本文脚本 [`audit_native_def_graph.py`](../../../wen/scripts/audit_native_def_graph.py) 审计的是剥离注释与字符串字面量后的 **`.wenz` 表面语法 AST 自由符号引用图**（以及 Lean `import Dao.*` 模块图），**不是** `kernel-v2`（`daoli-wen-referee`）的完整依赖类型归约/宇宙多态/正格性检查；内核类型验证锚点由 [`native_port_ledger.json`](../../../wen/spec/native_port_ledger.json) 的 `second_key` 记录。
2. **「无循环定义」在系统内部成立，但「系统自身的规则与基元」仍落在类型论与《道》语义之外：**
   - 原生《文》全部 `1097` 条声明在剥离 `65` 个归纳类型自身的 `t -> t` 构造自引用后构成严格良基有向无环图（`0` 个多节点 SCC、`0` 个非归纳自环），说明核心语料内部没有词条互相循环定义。
   - 然而，这**并未消除**种子 [L21](../../../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L21) 所问的元层自指问题：`IsPrimitive` 的 `44` 个基元（`空`、`同`、`数`、`动`、`参无关` 等）与内置形式规则（`理境`、`型`/`界`、`箭`、`全`/`函`、`析`、`构`）以及 `2` 条带壁预设（`验录样`、`愿向样`）在语料内部不再向下展开——它们的「意思」仍靠外部解释、桥接定理或读者理解接住（这正与 `Q14` 衔接）。
3. **不把工具验证包装成哲学全称结论：**
   - 本审计仅对当前冻结快照的 `5` 份 `.wenz` 文件（`1097` 声明）与 `114` 份 `formal/Dao/` 模块成立；若未来语料引入互递归定义或非归纳自引用，[`audit_native_def_graph.py`](../../../wen/scripts/audit_native_def_graph.py) 将原样报出对应 SCC，不会过滤或隐藏。

---

## 五、后续更新 `ORIGINAL-QUESTIONS-AUDIT.zh.md`（`Q2`）的最小交接备忘

待后续统一修订 [`ORIGINAL-QUESTIONS-AUDIT.zh.md`](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L48-L52) 时，建议按如下方式为 `Q2` 增补「现状补充」（保持原基线 `13dacad3d7` 总表判别不变，除非由 Ren 统一重评）：

- 引用 [`audit_native_def_graph.py`](../../../wen/scripts/audit_native_def_graph.py) 与 [`native_def_graph_audit.json`](../../../wen/spec/native_def_graph_audit.json) 及本审计报告 [`46-q2-native-def-graph-audit.zh.md`](46-q2-native-def-graph-audit.zh.md)：
  - **已实证部分：** 原生《文》全部 `5` 份 `.wenz`（`31` 单元、`1097` 声明、`1275` 命名符号）在剥离 `65` 处归纳构造自引用（含 `4` 处字段递归 + `61` 处返回类型自指，`空` 无构造子）后，**`0` 个多节点 SCC、`0` 个非归纳自环**，形成 `15` 层（`0..14`）良基 `RankedDef` 依赖图（`44` 个语料内基元）；同期 `formal/Dao/`（`114` 模块、`600` 边）同样严格无环（`5` 根模块，含 `2` 个纯 `Init` 根 `Dao.Core.Arithmetic` 与 `Dao.Core.LocalDependence`）。
  - **仍未消解的边界（[`B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md)）：** 本核对仅覆盖 AST 符号引用图与 Lean 模块导入图（内核类型验证仍以 `daoli-wen-referee` `second_key` 为准）；且语料内部的无环依赖以 `44` 个 `IsPrimitive` 基元、`2` 个带壁预设与内置类型论构造子为底——这些底层记号如何在无外部定义时「被读者明白」（`Q2` 后半句与 `Q14`），不因语料内部无环而自动解决。
