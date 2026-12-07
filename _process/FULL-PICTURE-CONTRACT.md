# 全图收敛总契约（FULL-PICTURE-CONTRACT）

> 本契约立足 [AGENTS.md](../AGENTS.md)、[DIRECTION.md](DIRECTION.md) 与 [LIVING-LENSES.zh.md](../theories/becoming/LIVING-LENSES.zh.md)，把多线独立收敛出的**唯一公共底座、四母转坐标、不可越边界与单写者分工**钉在一页内，防止各 session 重复造核或错位冲突。

## 一、已收敛的唯一底座（只引用，不重造）

1. **六条核心脊梁包**：`Becoming`（含冻结内核 [`Becoming.Kernel.*`](../theories/becoming/KERNEL.md)）、`OperationalSpace`、`ConstructiveSynthesis`、`ProbabilityCore` / `ObservationalChannels`、`QuantumOperatorLayer`、`GenerativeViability`。
2. **四母转（经纬活镜 `WL1`）**：[`tools/research/living_lenses.py`](../tools/research/living_lenses.py) 维护四柱静态真源（不另起第 5 套顶层分类）：
   - `P1 观与盲`（Observation & Closure）：`FiberSplit` / 粗粒化盲区 / `兆 ↔ 疑`；
   - `P2 存与界`（Persistence & Threshold）：`DiscreteDissipative` / `CutAt` / 四墙包络 / `忍·刚·庸`；
   - `P3 合与隔`（Gluing & Coordination）：粘合障碍 / `CoLanguage` / 多尺度协调 / `礼·主客`；
   - `P4 展而无尽`（Unbounded Emergence & Diagonal）：`Diagonal.Unfolds` / `如 × 未` / 宏态涌现。
3. **二不推与公开立场**：
   - `验 ⊭`（`FinitePrefixFirewall`）：有限历史永不签发永恒安全证书（`NEVER_CERTIFIED_BY_FINITE_LOGS`）；
   - `独 ⊭`（`ParamIndep` / `StanceCap`）：纯动力学与事实观测推不出规范“应当”；
   - `向〔生〕`：生生与未来保持敞开，作为公开立场守在 [`THEWAY.md`](../THEWAY.md)，零 Lean 锚点。
4. **内生建模与语言双席位（`WM1–WM7` + `LD3`）**：
   - `元` 双向极性：`X元`（自下凝聚，`FiberSplit` 阻障） vs `元X`（升格回落，`落 × 贯`，严格降层 `ValidStrataRef target < external`）；
   - 语言两席位严分：Pillar II 内生有限介质（`WorldModelLanguage`） vs `公 ⇄` 公共核验协议（`Lean 签名 ≻ 受控中英 ≻ 古典简铭`，`[U]` 读法隔离）；
   - 四类不可混淆层级：句法引语层 `Form@n` ≠ 外延高阶函数 `OrderTower` ≠ 闭环控制 `元选` ≠ 物理尺度粗粒化。
5. **工具理性分工（防手段 Goodhart 异化）**：
   - **Lean 4**：重型数学与极限边界主战场；
   - **Rust / Python**：系统实现与运行时；重型细化器与策略引擎 **`daoli-elab`**（及 `daoli-smt`、`daoli-cgg`）继续保留在 Rust（作为非受信任前置生产者，其产出须经极小核裁决）；
   - **冻结 Rust `daoli-kernel` v1.1**（`178,251 B` WASM，SHA-256 `18a4c3069ffa82d0...`，`"DCERT\x01"`）：永久冻结的零扩张极小证明参考裁判核（永不修改或替代）；
   - **极简无 `{}`/`；` 之「文」与极小 TCB `wen-kernel` 自举（`WEN6` `M0–M5`）**：古人可读道律建模（`严文` + `疏文`）与 AI 自由转述防盲探针；依 [文自我验证架构与路线图](../daoli-wasm/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) 授权极小 TCB **`wen-kernel`**（`wen-kernel.wasm`）以「文」自举并与冻结 Rust `daoli-kernel` v1.1 × Lean `4.30.0-rc2` 构成异构三角互验（Route B 重型 `.wen` 自举退场 `daoli-elab` 仍设明确需求闸门，暂不抢跑）。

## 二、规范原语唯一权威表（新 Lean 包禁止原地重复定义）

| 规范原语 | 唯一权威归属（直接 `import`） | 反重复棘轮 |
| :--- | :--- | :--- |
| `FiberSplit` | `Becoming.Kernel.Modal` | `DUPLICATE_BASELINE["FiberSplit"] <= 5`（新包必须 `0` 新增） |
| `CutAt` | `Becoming.DeadlineCore` | 新增包须直引 `DeadlineCore.CutAt` |
| `ParamIndep` | `Becoming.EvaluativeIndependence` | `DUPLICATE_BASELINE["ParamIndep"] <= 3`（新包必须 `0` 新增） |
| `FinitePrefixFirewall` | `Becoming.FinitePrefixFirewall` | `DUPLICATE_BASELINE["FinitePrefix"] <= 1`（新包必须 `0` 新增） |
| `FourWallEnvelope` | `Becoming` / `StructuralBasis` | 统一承接，不另造四墙结构 |
| `OpenLocus` (`依然未知`) | `daoli-glyph-dag.json` (`如`) + `Becoming.OpenLocus` + `daoli-cgg` `Op 15` | 严禁零命中删为死字，跨轨保持 `依然未知` 语义一致 |

## 三、四轨并行与单写者边界（含 `swap > 14 GiB` 纪律）

- **Track A（L0 内核收束）**：`KD1` — 独占重型 Mathlib Lean `Solo 1` 槽位。
- **Track B（全仓地图与经纬活镜）**：`WL1` — 独占顶层分类文档与 [`living_lenses.py`](../tools/research/living_lenses.py)。
- **Track C（「文」统一表层 + `DCERT` 闭环）**：
  - `FC1`（`21879ea5`）：独占 [`tools/lean_to_dcert/`](../tools/lean_to_dcert/)，向 L0 100% `DCERT\x01` 推进；
  - `WEN1` / `WEN2` / `WEN3`：独占 [`spec/`](../spec/)、[`daoli-wasm/`](../daoli-wasm/)、[`daoli/`](../daoli/)、[`tools/daoli_spec_gen.py`](../tools/daoli_spec_gen.py)、[`experiments/wen-cold-reading/`](../experiments/wen-cold-reading/) 与转述防盲护栏；**绝不修改 `daoli-kernel` 与 `tools/lean_to_dcert/`，零重型 Lean 编译**。

## 四、`WEN3` 纯文言古典「文」收口补充约定

- **古典零杂符表层**：典范「文」全面收口至无 `{}`、`;`、`|`、`:`、`型0` 的纯文言句读（`为`、`由…至…`、`曰`、`之`、顿号 `、`、句号 `。`、`域` 语境、隐式 `其` 载体与 `数/零/继/加/然否/然/否/反/兼/同/自同/悖/固/固然/并/并证/择/左择/右择/否命` 二十原生别名），同时保持对旧表层的 `100%` 向后兼容。
- **双裁判同位与 `Op 15` 边界**：`daoli-elab` 与独立裁判 `daoli-goal` 同步落地古典语法，纯古典定理与 `域` 定理须获 `goal_origin === "daoli-goal"` 并通过冻结 `daoli-kernel` `Op 1` / `Op 2` (`#print axioms`) 复核；`daoli-cgg` `Op 15` 对原生新字及 `然否`/`固然`/`自同` 保持零误判 `OPEN_LOCUS`，`如` 仍守 `依然未知`，FW1 / FW2（`[愿@1]`、`[读]`、`ought`）在纯文言表层下同样严格拒止。
- **`WEN4b` → `WEN5` 地图原生可执行层契约（句法 = 地图一阶投影）**：Rust Stage 0（`daoli-stage0`）与自举 Stage 2（`wen-stage2`）同步落地无 `{}`/`;` 古典表层（`入口 …。`、`型 … 曰 …。`、`函 … 曰 …。`、`配 … 曰 … 则 … 止`、顿号 `、`、`「…」`、全角标点），并以地图原生约束收口：
  - **单序无标展开（`一动`）与认知/证明分层**：移除 C 风格机器宽幅中文基型（`整`/`小整`/`列`/`闭函`），支持裸参数、裸 ADT 域（含保留自由之积构 `型 偶 曰 与(甲、乙)。`）、裸闭包、裸三参缓冲 ABI（无标三参入口形参默认机器标量 `i64`）与省返型展开；仅在证明/擦除边界显式标注认知与数理分层（`命`/`型`/`固`/`悖`/`然否`，Stage 0 另含 `数`/`限数`，向后兼容 `字节` 与全部 ASCII 类型），严格禁绝已擦除证明/分层（`固然`/`固`/`命`）落入无标计算形参或无标高阶被调（`E-TYPE:MISMATCH`）；
  - **单字原生原语与诚实 WASM 底层分界**：严禁违反 `K4` 之焊合复词或与 `wen_atoms.json` 撞名之假托中文硬件词（彻底移除 `不大于`/`余`/`升`/`异或`/`左移`/`右移`/`小加..小右移`/`字节建..字节变长`/`列建..列接` 等），仅保留单字地图原生算子（`加`/`减`/`乘`/`除`/`同`/`小`/`大`/`不`/`且`/`并`/`或`/`染`，其中 `且`/`并`/`或` 为真布尔 `K3.And`/`K3.Or`，`不(大(...))` 等自由组合）与 `零`/`一`/`然`/`否`/`固然`；WASM 机器底层原语（`bytes.*`/`vec.*`/`i32.*`/`and`/`or`/`xor`/`shl`/`shr`/`rem`/`le`/`promote`）诚实停留在显式机器层（其中 `promote` 属具型 WASM 底层操作，在 Stage 0 与 Stage 2 均要求被提升值及可达 ADT 域具具体类型，拒绝未标注值/域），保持旧 ASCII/花括号表层 100% 向后兼容及三阶自举位精确不动点（`wen-stage2 == wen-stage3`）。
- **Track D（边界尾项与真实接触）**：`CFP9b` / `FSD1` / `EMP1` — 排重型队尾并在冷读/授权实证中验真，尊重冻结实证日志不篡改。
- **全局热点禁忌**：任何非 `HC1` 列车不得手改 `papers/CATALOG.json`、`sources/README.md`、`_process/DIRECTIVE-INDEX.md`、`_process/BECOMING-WORKBOARD.md` 与生成索引；重型 Lean `swap > 14 GiB` 时严格遵守 `Solo 1`。
