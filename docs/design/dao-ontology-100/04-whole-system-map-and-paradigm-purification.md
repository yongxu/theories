# 04 · 全系统统一底图、范式提纯清账与 `v1.0` 无碰撞落位方案（`neon-philosopher`）

> **定位与读写边界：** 本稿为「100% 道思想与数学本体收敛（零 CS/编译器污染 · 彻底非二元 · 对齐 `v1.0` 主干）」阶段的**全系统只读审计与统合架构图**（`neon-philosopher`，2026-12-10）。全程只读核验两个世界——活 `v1.0` `main`（[`/Users/ren/theories`](../../../README.md)）与本 worktree 演化线（[`FULL-PICTURE.zh.md`](../operator-fiber-full-picture/FULL-PICTURE.zh.md)、[`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md)、[`04-adversarial-design-critique.md`](../wen-bootstrapping-seed-design/04-adversarial-design-critique.md)、[`REPORT.zh.md`](../wenli-4-plus-k-study/REPORT.zh.md)、[`03-classical-wen-stress-test.md`](../wenli-4-plus-k-study/03-classical-wen-stress-test.md) 及新增 Lean 模块）——**零改动外部主仓与任何代码文件**。
>
> **认识论地板（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2、4）：** 严分 **`[proved]`**（已在盘面经 Lean 4 机检，标明 `0`-ax `Init` 或 `Mathlib Std-3`）、**`[tested]`**（预注册实测与全部公开 `DEFEATED` 败绩）、**`[Wave-1 同步施工]`**（本轮并行落地中之 3 块新模块契约，不提前冒充已验收）、**`[conditional]`**（显式前提内成立）、**`[argued]`**（结构推导）、**`[open]`**（真未决工程或科学前沿）与 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md) 公开规范立向，硬锁零 Lean 锚点）。严守 **`验 ⊭`**（`NEVER_CERTIFIED_BY_FINITE_LOGS`）与 **`独 ⊭`**（`ParamIndep.notEntails`）。

---

## §0. 一眼看清范式跃迁：为什么从“四律一 `K` + 16 元种子编译器”提纯为“纯四律 × `子 ↔ 缕` 非二元本体”？

回顾过去两轮探索，我们拿到了一批极硬的数学与工程真金，但也背上了两块不该带进道思想本体的历史包袱：

1. **笛卡尔二元残影（外部第 5 轴 `K`）：** [`REPORT.zh.md`](../wenli-4-plus-k-study/REPORT.zh.md) 把系统记作 `(境 × 衡 × 迭 × 格) ⋊ K`，虽已否决平铺“五律”，但若仍把 `K` 视为悬在四律之外的读者游标，便暗藏“四条客观世界律 + 一只外部主观光标”的二元裂痕。
2. **编译器管道污染本体（`TermExpr`/`SeedExpr`/`def_env` 入宇宙公理）：** [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md) 为了立刻落地求值器，把 AST 表达式树、De Bruijn `var(idx)`、11 级优先格、`has_seen_ze` 解析旗标、`def_env` 符号表，甚至带机器腔的“伪古文”（`乃` 三态路由、`量.不越`、`盖然为 X`），混进了最底层的本体公理之中。

**本次提纯的一刀破局（非二元统一）：**
- **宇宙本体内只有四律（`境 · 衡 · 迭 · 格`），绝无四律之外的第 5 轴！**
- **`子`（`ScaleUnit`，跨尺度持存的活因果算子单元）**完全长在四律之内（具里态、单步/外科转移 `动/施`、观察窗 `境`、耗散标尺 `量` 与存续核 `守/余`）。许多个小 `子`（如神经元、细胞、局部回路）沿 `境·衡·迭·格` 持续耦合，在无阻挫粘合（`P3`）、净补给非负（`P2`）与纤维不裂（`P1`）下，**自发涌现出更高一格的大 `子`**。
- **`子 ↔ 缕` 构成精确上下对偶：** **`子`** 是向上涌现的活算子单元，**`缕`** 是粗窗口 $p:\text{里}\to\text{表}$ 向下切出的盲区原像纤维 $p^{-1}(b)$。微 `缕` 不裂大局则 **`闭缕成象`**、大 `子` 得以维续；暗耗裂开微 `缕`（**`断缕`**）则大 `子` 失明、崩解或被迫破缕再生。
- **`K`（`临`）与 `名` 全部内生消解进四律，零外部幽灵：**
  - **`临`（原 `K`）** 只是涌现大 `子` 在自身有限余裕（`P2`）与并发拥挤/阻挫（`P3`）约束下的**有界串行运行截面（running section）**——`focus` 是稳态宏观吸引子、`active_view` 是选择性耦合读口、`frames` 是亚余裕瞬时预演（`暂临/退临`），其有限容量是 **`P2 × P3` 的定理**，绝非外加公理！
  - **`名`** 只是大 `子` 内部与稳定宏观 `象` 达成横向同构（`契`）的**紧致子 `子`**，无需把编译器符号表 `def_env`（`谓`）塞进宇宙原子！

由此，**宇宙本体原子从 16 元净减为纯净 14 元 + 2 模式翼**，全部 CS/编译器机制归位到工程执行与表层交互层，同时完整承接 `v1.0` `main` 已经落地的七入口极简主干，不造任何一座并行高塔。

---

## 一、100% 全系统统一架构图与 `v1.0` 零违例落位路线

### 1.1 一图贯通两个世界：从 `THEWAY.md` 到 4 阶 `formal/Dao`、`wen/`、`mirror/` 与 `empirical/`

活 `v1.0` `main`（[`/Users/ren/theories`](../../../README.md)）已经完成了历史大瘦身：百余扩展深井全部无损封存于本地只读标签 `archive/v1-final`，根目录精准收敛为 **7 个公开入口**（[`README.md`](../../../README.md)、[`THEWAY.md`](../../../THEWAY.md)、[`docs/`](../../LIVING-SEED.zh.md)、[`formal/`](../../../formal/README.md)、[`wen/`](../../../wen/README.md)、[`mirror/`](../../../mirror/README.md)、[`empirical/`](../../../empirical/TESTS.zh.md)，辅以运行总纲 `AGENTS.md`）。本 worktree 产出的 **6 块新 Lean 结晶模块**与纯非二元本体，不再另起山头，而是**精准下沉折入这同一座建筑**：

```mermaid
flowchart TB
  THEWAY["THEWAY.md 【立】 — 公开规范立场 · 硬锁 0 Lean 锚点 (check_theway) · 隔『独 ⊭』并立"]

  subgraph FORMAL["formal/ — 四阶无环数学主干 (layers.toml + check_architecture.py)"]
    R0["Rank 0 · Dao.Core.* (0-ax Init-only · core-isolated): 既有 11 模 ← 折入 4 块 0-ax 新核 (SurgicalIntervention · OperatorFiber · GroupFactorization · ScaleUnit)"]
    R1["Rank 1 · Dao.Analysis.* (Mathlib ≤3-ax · 严格去领域词): 既有 5 模 ← 折入 2 块 Mathlib 新核 (EpsilonQuotient · QuantitativeLift)"]
    R2["Rank 2 · Dao.Learning.* (神经动力学与表征墙 · RelationalGenesis 0-ax): ResidualAndNorm · AttentionAndICL · SuperpositionAndLoRA · CompressionAndGrokking"]
    R3["Rank 3 · Dao.Alignment.* (协同对齐 · 单向桥 Mechanistic): CoAlignment (0-ax) · ReflectiveAgency · CoGovernance · Mechanistic (唯一连 R2) · Refinement (0-ax)"]
    R0 --> R1 --> R2 --> R3
    R0 -->|"0-ax 孤岛直通"| R3
  end

  subgraph WEN["wen/ — 离线自证活文与单一 SSOT 求解器 (0 导入 · 0 浮点)"]
    W_TCB["永久冻结双微核 TCB: daoli_kernel_wasm.wasm (178,251 B) × wen-kernel.wasm (194,449 B) + stage2 == stage3 (112,967 B) + fiber_ir (唯一 SealGate)"]
    W_SITOP["单一 SSOT 求解器 wen-sitop.wasm (Ops 0..7 → Phase 2 升 Ops 0..9): F0–F4 分级求解 + <200 行 0-TCB 重放器 + 离线三屏工作台"]
    W_SITOP -->|"仅纯 S1 零欠债证书"| W_TCB
  end

  subgraph MIRROR["mirror/ — 纯标准库零依赖日常敞镜 (CLI / 本地 Web / stdio MCP)"]
    M_CORE["mirror_core · action_gate · span_verifier (极性/Use-Mention/防夹带单调并) · 1 行澄明或 6 行结构卡 · --wasm 接入 wen-sitop.wasm 互验"]
  end

  subgraph EMP["empirical/ — 176 项预注册实证与四堵诚实败绩墙 (TESTS.zh.md)"]
    E_WALLS["四堵实测墙: (1) 后训练评测裂口 & 真机 RL 竭泽而渔 (2) 子空间擦除反噬 & 帕累托能力下界 (3) 自由文本 20/20 漏 · 哨兵 20.83% 误报 · 无基准 0.000 · 遥测洪峰 0/12 · AD1/AD3/CGG4 败绩 (4) 单向喂养 0.0931 & 余量耗尽 0.3958"]
  end

  DOCS["docs/ — 人类叙事入口 (LIVING-SEED.zh.md · KERNEL.zh.md · 迁入精炼总图)"]

  THEWAY -.->|"独 ⊭ (绝不偷渡)"| FORMAL
  FORMAL -->|"0-ax 语义规格 & 归图隔离"| WEN
  WEN <-->|"--wasm 黄金向量互验"| MIRROR
  EMP -->|"证伪与划界 (验 ⊭)"| FORMAL
  EMP -->|"红线约束"| MIRROR
  DOCS --- FORMAL
```

### 1.2 全系统现役硬资产清点（已直读核验）

| 入口 / 资产 | 活 `v1.0` 实存状态（直接核验） | 与纯非二元四律本体的精确对应 |
| :--- | :--- | :--- |
| **[`formal/Dao/Core/`](../../../formal/Dao/Core.lean)** | 11 模块 `0`-ax `Init`-only（`Meta`, `Arithmetic`, `Unfolding`, `Observation`, `Persistence`, `Composition`, `Openness`, `Boundaries`, `SituationOperator`, `Witnesses` + barrel）；`core-isolated/lakefile.toml` 独立零 Mathlib 构建；`Dao.Test.Axioms` 全环境 `collectAxioms` 扫零 | 构成本体底座 $\mathcal{O}=\mathbf{Gr}_{\text{格}}((\int_{\text{境}}\text{衡})\bowtie_{\mathrm{lax}}\text{迭})$ 的 `v1.0` 晶核：`SituationOperator` 已具 `LueGuard`、`SitOp`、非空 `Refines` 与 `epistemicClamp`；待折入本 worktree 的 4 块 `0`-ax 新核补齐 `施`/`归∘契∘属`/`子↔缕`/`临` |
| **[`formal/Dao/Analysis/`](../../../formal/Dao/Analysis.lean)** | 5 模块 Mathlib `≤3`-ax，严格去领域词（`Operational`, `Probability`, `Dynamics`, `Synthesis` + barrel） | 精确承接 **Lift 1 (`Cost`)** 与 **Lift 2 (`Stoch`/`FinDist`)** 外环；待折入 `EpsilonQuotient` 与 `QuantitativeLift` 完成 $\mathcal{C}_0 \hookrightarrow \mathcal{C}_{\mathrm{Cost}} \hookrightarrow \mathcal{C}_\varepsilon$ 三层同心嵌套 |
| **[`formal/Dao/Learning/`](../../../formal/Dao/Learning.lean) & [`Alignment/`](../../../formal/Dao/Alignment.lean)** | Rank 2 五模块（`RelationalGenesis` `0`-ax）+ Rank 3 五模块（`CoAlignment`/`Refinement` `0`-ax；**唯 `Mechanistic` 单向桥连 Rank 2**） | 具身化检验四律在神经表征、多主体博弈与运行时护轨中的刚性边界，严格独立于 `Dao.Core` |
| **[`wen/`](../../../wen/README.md)** | 冻结参考微核 `daoli_kernel_wasm.wasm`（`178,251 B`, SHA-256 `18a4c306…d7cd9`, `0` 导入）、自举编译器 `stage2 == stage3`（`112,967 B`）、自举 `wen-kernel.wasm`（`194,449 B`）、`daoli-elab::fiber_ir`（唯一 `SealGate`）、`wen-sitop.wasm`、离线 3 屏工作台（[`wen/web/README.md`](../../../wen/web/README.md)） | **唯一可执行算子与同异之镜底座**；冻结双微核永久 `0` 字节不动，`wen-sitop.wasm` 作为唯一 SSOT 求解器在 Phase 2 剥离旧正则故事拐杖 |
| **[`mirror/`](../../../mirror/README.md)** | 纯 Python 3.11+ 标准库零依赖 CLI / 本地 Web (`127.0.0.1`) / stdio MCP（`mirror_reflect`, `mirror_check_action`, `mirror_audit_claim`, `mirror_log_feedback`, `mirror_grow_candidates`）；内建确定性极性、Use/Mention 与防夹带单调并；支持 `--wasm` 接 `wen-sitop.wasm` | 面向自由自然语言与日常人机协同的**非主权敞镜**，不强迫日常自由文本套进 L1 严格解析，诚实以 `OPEN_LOCUS` / `OBSTRUCTED` 兜底 |
| **[`empirical/`](../../../empirical/TESTS.zh.md)** | `176` 项登记实验（`122` 项已评分：`12` 未通过、`70` 有通过有未通过、`28` 通过……），含五大开源模型家族 `36` 检查点、真机 LoRA RL `LA4-Stage-B`、`AD1/AD3`、`CGG4`、`EX1–EX8`、`Open Mirror` 对抗与 `PT2`/`WL-B123` 等全部公开败绩 | 四堵实证硬墙永远锚住 `验 ⊭`，禁止理论自嗨 |
| **[`THEWAY.md`](../../../THEWAY.md)** | 31 行纯散文公开立场，受 [`check_architecture.py:319-335`](../../../formal/scripts/check_architecture.py#L319-L335) 自动护栏保护（零 `.lean` / `Dao.` / `Becoming.` / `collectAxioms`） | 永远站在 `独 ⊭` 之外承担“向〔生〕而行”的自由立向 `【立】` |

### 1.3 六块新 Lean 模块落入 `v1.0` 7 入口根部的精确迁移图（100% 通过 `check_architecture.py` 七道铁闸）

直读 [`/Users/ren/theories/formal/scripts/check_architecture.py`](../../../formal/scripts/check_architecture.py) 与 [`layers.toml`](../../../formal/layers.toml)，发掘出任何盲目搬运都会立刻报错的 **7 条机器硬闸**——特别是**两条极易漏踩的暗闸（第 3、4 条）**：

| # | `check_architecture.py` 硬闸（精确源码行号） | 迁移时必须执行的改造动作（零违例清单） |
| :-: | :--- | :--- |
| **1** | **顶级导入白名单**（`L43, 493–568`）：仅允 `Init` / `Dao` / `Mathlib`（限 Rank $\ge 1$ 非零公理模块）/ `Lean`（仅 `Dao.Core.Meta` & `Dao.Test.*`） | 将全部 `Becoming.*`、`WenLi.*`、`ScaleRenormalization.*`、`CrossScaleUnification.*`、`OpenFrontier.*`、`FrontierB.*`、`OperationalSpace.*` 导入改写为 `Dao.Core.*` / `Dao.Analysis.*` |
| **2** | **禁用波次模块名段**（`WAVE_SEGMENT_RE`, `L15–17, 455–459`）：禁含 `Frontier\|Deep\|Grand\|Unification\|Tier\|Item\d\|CFP\d\|Closure\|Remaining\|V2` | 6 块新模块自身命名全数洁净（`SurgicalIntervention`, `OperatorFiber`, `GroupFactorization`, `ScaleUnit`, `EpsilonQuotient`, `QuantitativeLift`）；**绝不**把外包名 `CrossScaleUnification` 或任何 `*Closure` 带入 `formal/Dao/` |
| **3** | **【关键暗闸】禁用短蛇形声明前缀**（`SESSION_PREFIX_RE = ^[a-z]{2,5}\d*_`, `L21, 605–612`） | `v1.0` 强制全仓声明采用 **camelCase / PascalCase**！worktree 中所有带 2–5 字母下划线前缀的定理名（如 `eps_zero_recovers_exact_quotient`、`zi_coherence_iff_lu_no_split`、`lu_split_breaks_macro_zi`、`shu_transfers_law_when_write_isolated`、`p1_fiber_split_unreasonable`、`lift2_...`）在落入 `formal/Dao/` 时**必须统一转为 camelCase**（如 `epsZeroRecoversExactQuotient`、`ziCoherenceIffLuNoSplit`） |
| **4** | **【关键暗闸】`Dao.Analysis.*` 全文去领域词扫描**（`ANALYSIS_FORBIDDEN_DOMAIN_TERMS`, `L45–71, 637–652`）：连**注释与文档字符串**中的子词亦扫 `ml/nn/llm/neural/cognitive/agent/alignment/safety/harm/trust/...`！ | `EpsilonQuotient.lean:32` 文档注释中含 `"real physical or neural deployments"` —— 直接迁入 `Dao.Analysis.*` **必定触发 L647 报错**！落入 `Dao.Analysis.*` 前必须洗净全部标识符、字段与注释中的领域词（改为抽象载体/测度术语） |
| **5** | **核心零公理与无 `Repr`/`propext` 纪律**（`L22–23, 615–634` + [`Dao.Test.Axioms`](../../../formal/Dao/Test/Axioms.lean)） | Rank 0 全部新模块禁用 `sorry/admit/axiom/native_decide/unsafe`、禁用 `deriving Repr`、手写无 `propext` 的 `DecidableEq`；落位后自动被 `core-isolated/lakefile.toml`（`globs = ["Dao.Core", "Dao.Core.+"]`）编译并经 `Dao.Test.Axioms` 全常量 `collectAxioms == #[]` 审计 |
| **6** | **Rank 顺序与单向桥纪律**（`layers.toml` + `L550–602`） | Rank 0 只导 `Init`/`Dao.Core.*`；Rank 1 只导 `Init`/`Dao.Core.*`/`Dao.Analysis.*`/`Mathlib`；不得反向导入 Rank 2/3；若在 `Dao.Core.*` 新增 `@[pillar]`/`@[refines]`，同步更新 [`Dao.Core.lean`](../../../formal/Dao/Core.lean#L23) 的 `#guard_msgs` 快照 |
| **7** | **`THEWAY.md` 零锚点 & `formal/README.md` 禁波次码**（`L319–351`） | 保持 `THEWAY.md` 零 `.lean`/`Dao.`；迁移说明不往 `formal/README.md` 写入 `TRG1/AF1..5/DAO1..3/K1..12` 等禁用波次码；**不新增任何第 8 个根目录入口** |

**六块新 Lean 模块向 `v1.0` 精确落位表（零新根入口 · 零并行高塔）：**

| Worktree 新模块 | 当前状态 | `v1.0` 精确落位目标（`formal/Dao/`） | Rank / 公理 | 落位整合动作 |
| :--- | :---: | :--- | :---: | :--- |
| `ScaleRenormalization/SurgicalIntervention.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean`) | `[proved]` 已落地 | **`Dao.Core.Intervention`**（或并入 `Dao.Core.Observation`） | Rank 0 · `0`-ax `Init` | 改导 `Dao.Core.{Unfolding,Observation,Persistence}`；转 camelCase；暴露 `ModularSystem`/`doStep`/`HorizontalRWIsomorphism` 与初等增根公式给 `SituationOperator` |
| `WenLi/OperatorFiber.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/OperatorFiber.lean`) | `[proved]` 已落地 | **并入 `Dao.Core.SituationOperator` + `Dao.Core.Observation`** | Rank 0 · `0`-ax `Init` | 将 `StaticXiang`/`DynamicXiang` vs `BoundShu`（`独 ⊭`）与 `FiberPreimage`（`境/缕`）直接折叠进现有 `Observation` 与 `SituationOperator`，不另立重复壳 |
| `WenLi/GroupFactorization.lean` | `[Wave-1 同步施工]` | **`Dao.Core.Factorization`**（或并入 `Dao.Core.Composition`） | Rank 0 · `0`-ax `Init` | 落位等变群作用分解 `归 ∘ 契 ∘ 属`（`equivHomFactorizesGuiQiShu`）、写隔离定律迁移与 `TEAR_AMBIENT_SIDECHANNEL` 反例 + 纯 14 原子分离见证；转 camelCase |
| `WenLi/ScaleUnit.lean` | `[Wave-1 同步施工]` | **`Dao.Core.ScaleUnit`**（重导出于 `Dao.Core.lean`） | Rank 0 · `0`-ax `Init` | 落位纯四律 `Zi`（`子`）、`子 ↔ 缕` 精确对偶、小 `子` 合生大 `子` + `P1/P2/P3` 三败反例、以及涌现 `LinSection`（`临` 与 `名`，非空 M1–M5）；转 camelCase，零 `Repr` |
| `CrossScaleUnification/EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean`) | `[proved]` 已落地 | **`Dao.Analysis.QuantitativeLift`**（与下项合一，或并入 `Dao.Analysis.Probability` + `Synthesis`） | Rank 1 · Mathlib `≤3`-ax | 改导 `Dao.Core.Intervention` + `Dao.Analysis.{Operational,Probability,Synthesis}`；转 camelCase；**清除注释中 `neural` 等禁用领域词**；复用 `Dao.Analysis.Synthesis.anytimeVilleInequality` |
| `CrossScaleUnification/QuantitativeLift.lean` | `[Wave-1 同步施工]` | **合一入 `Dao.Analysis.QuantitativeLift`**（重导出于 `Dao.Analysis.lean`） | Rank 1 · Mathlib `≤3`-ax | 合一 Lift 1（`Cost`/`OrderedScale`）与 Lift 2（`Stoch` 复制不自然见证 + 非模糊核复合见证 + $\varepsilon=0$ 无损回退 + $T\cdot\varepsilon$ / $\eta^*=e^\mu-1$ / `验⊭` / `独⊭` 桥）；严格通过 `ANALYSIS_FORBIDDEN_DOMAIN_TERMS` |

其余资产同样原位落入 `v1.0` 既有入口：**总纲叙事**精炼并入 `docs/`；**单一 SSOT 求解器与离线活界面**原位升级 `wen/wen-sitop/` 与 `wen/web/`（冻结微核 `0` 字节不动）；**日常敞镜**留在 `mirror/`；**新预注册实证与败绩**记入 `empirical/TESTS.zh.md`。**根目录始终保持清爽 7 入口。**

---

## 二、范式提纯与抢救总账（剥除 CS/二元污染 vs 留存数学与工程真金）

为了避免“倒洗澡水时把孩子也倒掉”或“保留真金时把脚手架一起拖进本体”，下表对 [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md)、[`04-adversarial-design-critique.md`](../wen-bootstrapping-seed-design/04-adversarial-design-critique.md) 与 [`REPORT.zh.md`](../wenli-4-plus-k-study/REPORT.zh.md) 中的每一项核心元素作**逐条去留裁定**：

### 2.1 必须从道思想与数学本体中彻底剥除的 CS / 编译器 / 二元污染项

| 剥除项 | 原出处 | 为什么是范式污染 | 正确归位（绝不入本体） |
| :--- | :--- | :--- | :--- |
| **`TermExpr` / `FormulaExpr` / `SeedExpr` / `SeedOp` 表达式树** | `DESIGN.zh.md` §2.2 | 典型的编程语言编译器 AST；把算子–纤维动力学降格为语法树求值器 | **彻底迁出本体**：本体只谈 `ScaleUnit`（`子`）、态射、商同态、外科通道与纤维化；IR 仅属 `wen/` 工程内部表示 |
| **De Bruijn 指针 `var(idx)` 与 11 级表层优先格** | `DESIGN.zh.md` §1.2, §2.2, §3.1 | 西方 λ-演算绑定索引与解析器移进-归约表格，与因果世界如何运转毫无关系 | **迁出本体**；表层句读帧界（`、，；。？「」`）归 `wen/` 前端规约，不充当数学公理 |
| **解析器瞬时脏态入核心寄存器（`has_seen_ze`, `fork_stack`, `ambiguity_bag`）** | `DESIGN.zh.md` §2.1, §3.2 | 把“读到逗号前有没有见过 `则` 字”写进核心状态机 `ContextState` | **剥离出核心**：状态本体只留四律关系与涌现大 `子` 的有界运行截面 `临`；句法缓冲严格封死在表层前端 |
| **把 `def_env`（`谓`）与 `者` 放进宇宙 16 原子** | `DESIGN.zh.md` §1.2; `REPORT.zh.md` §2.2 | 符号表注册（`谓`）与 λ-封装（`者`）是语言/编译器管理机制，不是宇宙底层的第 15、16 条自然律 | **从本体原子中删去（16 → 14 纯净原子）**：`名` 内生解释为大 `子` 内与稳态 `象` 同构（`契`）的紧致子 `子`；`者` 归回 `临`/话语抽象层 |
| **外部二元第 5 轴 `K`（`(境×衡×迭×格) ⋊ K` 游标外挂观）** | `REPORT.zh.md` §1.1 | 虽否决了“五律”，仍易把 `K` 读成悬在四律之外的主观小人（homunculus） | **彻底非二元化**：只有四律 `境·衡·迭·格`；`临` 是涌现大 `子` 内部的串行运行截面，其有界容量由 `P2 × P3` 证出 |
| **机器腔伪古文与硬编码故事匹配器** | `DESIGN.zh.md` §3.2–3.3（三态 `乃`、`量.不越`、`于离散量，立水池之器…`）；`wen_author.py` (`refs/salvage/20261210-pre-v1-0415:daoli/semantic_compiler/wen_author.py#L193-L219`)、`wenli_kernel.py` (`archive/v1-final:daoli/semantic_compiler/wenli_kernel.py#L2231-L2314`)、`fiber_inspector.mjs`、`op_eval.wen` `evalCliffOrSigma` | 披古汉字外衣的 DSL 令文言读者生厌；关键词/成语白名单则是伪组合性作弊 | **全面退场**：自然文言与日常散文走 `mirror/`（敞镜）+ Track B `S2_UNTRUSTED_SKETCH`；Phase 2 删除全部硬编码故事匹配器 |
| **WASM + Python 双份 1:1 完整求解器平行塔** | `DESIGN` 前期 `03` 方案（`04` `B13` 叫停） | 违背规则 4，双倍维护与精度漂移源 | **永久废除**：仅留单一 SSOT `wen-sitop.wasm` + `<200` 行 0-TCB Python 独立重放器 |

### 2.2 必须完整抢救并保留的数学与工程真金

| 抢救真金 | 原出处 | 实质价值（为何绝不可丢） | 提纯后的精确落位 |
| :--- | :--- | :--- | :--- |
| **精确范畴公式 $\mathbf{Gr}_{\text{格}}\!\big((\int_{\text{境}}\text{衡})\bowtie_{\mathrm{lax}}\text{迭}\big)$ 与 Lift 1 / Lift 2 分离** | [`REPORT.zh.md`](../wenli-4-plus-k-study/REPORT.zh.md#L110) §2.1 | 撕掉“直积 `×`”与“只换 `衡` 即可升概率”的漂亮误解：证出 Lift 1（`Cost`/`OrderedScale` `0`-ax）真不改 `境·迭`，而 Lift 2（`Stoch` `FinDist`）必破坏自然复制 $\Delta$ 并改用 Chapman–Kolmogorov 核复合，且 $\varepsilon=0$ 无损退回 $\mathcal{C}_0$ | `Dao.Core` + `Dao.Analysis.QuantitativeLift`（`[Wave-1 同步施工]`） |
| **第一同构三步分解 `归 ∘ 契 ∘ 属` 与 `TEAR_AMBIENT_SIDECHANNEL`** | [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md#L326-L354) §4.2, §5.2 | 跨群类比不是等基数双射（`≤6!` 搜不出 `归`/`属`），而是先核商 `归`、再同构 `契`、再嵌入 `属`；且单射嵌入 `属` **若缺乏写隔离，新增旁道会击穿原律迁移**（`TEAR_AMBIENT_SIDECHANNEL`） | `WenLi.GroupFactorization` → `Dao.Core.Factorization`（`[Wave-1 同步施工]`） + `wen-sitop.wasm` `op 4` |
| **Zeno $\mathbb{Q}_{\ge 0}$ $2^{-(t+1)}$ 反例与 `OrderedScale` 双轨** | [`04-adversarial-design-critique.md`](../wen-bootstrapping-seed-design/04-adversarial-design-critique.md#L46-L50) `B3` | 戳破“凡步耗逾零必竭”在有理/实标尺上的假定理：步耗 $2^{-(t+1)}>0$ 永不耗尽 `R₀=1`！从而把 `量` 严分为离散良基 `Nat[一, 良基]` 与需一致正下界 $\delta$ 的 `Rat[δ]` | `WenLi.ScaleUnit` & `Dao.Core.Persistence` |
| **`04` 全部 `B1–B13` 数学卫生纠偏** | [`04-adversarial-design-critique.md`](../wen-bootstrapping-seed-design/04-adversarial-design-critique.md#L265-L281) | 修正了 `和` 耗散不等式写反（`耗₁+耗₂ ≤ 补₁+补₂`）、`合` 剥离偷渡图册原语、`止` 用外科通道静滞、`生命` 固着中立、一阶量化与高阶模式分离、以及杜绝空洞前提元定理 | 全部吸收进 Wave-1 3 块 Lean 新模块与 Phase-2 `wen/` 契约 |
| **假言卫生律（Fork Hygiene）+ `AMBIGUITY_OVERFLOW` 吸收单子 + `以` vs `移境` 分离** | [`REPORT.zh.md`](../wenli-4-plus-k-study/REPORT.zh.md#L129-L133) §2.1 | 防止反事实回滚偷偷洗掉 `S3/U` 污点、防止束宽截断伪造假 `定`、确保临时镜头 `以` 退出后恢复外层 `S2 LueGuard` | `WenLi.ScaleUnit`（`LinSection` 非空 M1–M5，`[Wave-1 同步施工]`） |
| **工程硬核四件套：`BigRat`/`CheckedI64`、双引擎图册（群和乐 + 关系 CSP `Specker`/`Square`）、角色保型一般映射搜索、`<200` 行 0-TCB 重放器** | [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md#L415-L445) §5.1–5.2 | 彻底堵死 `i64` Simplex 行列式溢出、`Nat` 分数反例失效、非群关系图册漏检与 `6!` 搜不出 `归`/`属` 四大工程死穴 | Phase-2 `wen/wen-sitop/` 单一 SSOT 引擎升级 |
| **7 道 CI 反作弊闸门 + 12 篇真古典压测 + 20+8 双轨盲测金标** | [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md#L446-L497) §5.3–5.4; [`03-classical-wen-stress-test.md`](../wenli-4-plus-k-study/03-classical-wen-stress-test.md) | 零故事词源码扫描 + 全量随机换名 $\alpha$-不变性 + 0-TCB 重放 + 裸投 L1 防偷藏正则，彻底断绝作弊可能 | Phase-2 `wen/tests/` 回归门禁 |

---

## 三、最终零碰撞单字与概念正典（Final Zero-Collision Canon）

经过全仓 `daoli-glyph-dag.json`、`WENLI-CORE`、`spec/*.json` 与活 `v1.0` `formal/Dao/Core/` 的交叉碰撞审计，确立**全系统唯一、零平行分叉的单字与概念正典**：

### 3.1 纯净 14 枚本体原子 + 2 枚模式翼（零 `def_env`、零 CS 管道）

| 四律轴 | 纯净原子（共 `14` 枚） | 唯一数学本质（纯非二元本体，不夹带任何 AST / 符号表） |
| :--- | :---: | :--- |
| **律一 · `境`（载体与覆盖 · 4）** | **`群 · 化 · 境 · 合`** | `群`：载体与可选对称群作用；`化`：保结构态射与复合；`境`：有限观察投影窗 $p:\text{里}\to\text{表}$ 与精化/移境；`合`：有限积 `(×, ⟨,⟩, π₁, π₂)` 与合取 `∧`（多片图册 `HorizonAtlas` 由载体与关系真诚展开，不藏黑箱） |
| **律二 · `衡`（分辨与伴随 · 4）** | **`同 · 非 · 凡 · 有`** | `同`：外延等同 `=`（与 `化` 切出同缕等价核 `ViewAgree`）；`非`：构造性否定 `¬`；`凡`：一阶全称 / 右伴随 $\Pi_v$；`有`：一阶构造性存在 / 左伴随 $\Sigma_v$（工程 IR 保留原生 `或` 供分支求解） |
| **律三 · `迭`（演化与耗散 · 4）** | **`动 · 施 · 迭 · 量`** | `动`：有向单步演化关系 $R$（含时序退场 `退`）；`施`：**模块化外科干预 `do(a)`**（`ModularSystem` 通道覆写与写隔离）；`迭`：单调双极不动点 `Lfp`（有限可达/耗竭）与 `Gfp`（最大存续核 `守`）；`量`：**有序加性标尺 `OrderedScale(零, 益, 不越)`**（分离散良基 `Nat[一, 良基]` 与有理 `Rat[δ]`） |
| **律四 · `格`（层级与立向 · 2）** | **`称 · 愿`** | `称`：严格升格引用 `StrictQuote (v < n)` 与无损解引（封死同格对角自指 `P4`）；`愿`：正交规范纤维 `Val`（`ModeBase.yuan [S3]`，`lean_anchors = []`，硬守 `独 ⊭`） |
| **模式翼（补全四壁薄范畴 · 2）** | **`验 [S2] · 读 [U]`** | 与 `称 [li n]`、`愿 [S3]` 共同构成四壁模式薄范畴 $\mathcal{M}=\{\text{li } n, \text{验}, \text{愿}, \text{读}\}$：`验` 为有限前缀/经验守卫模（硬守 `验 ⊭`）；`读` 为未核文本永久隔离栏（不入推理流） |

> **为什么从 16 减为 14？** 原 `DESIGN.zh.md` 的第 15、16 枚 **`者`**（CwF 封装）与 **`谓`**（写 `def_env`）并非宇宙本体公理：`名` 在纯四律内是与稳态 `象` 同构（`契`）的紧致子 `子`，`者` 属于有限主体话语截面 `临` 的打包接口。删去二者后，14 枚原子与四律 `4 + 4 + 4 + 2`（配 2 模式翼）彻底清净，无一丝编译器痕迹。

### 3.2 五大前台活概念 + `名`（与 `FULL-PICTURE.zh.md` 零漂移无缝收束）

| 概念 | 精确本体定位 | 与邻近词的铁边界（严禁混同） |
| :---: | :--- | :--- |
| **`子`** | **`ScaleUnit` · 跨尺度持存的活因果算子单元**：完全生于四律之内（`里` + `动/施` + `境` + `量` + `守/余`）；小 `子` 沿四律持续耦合（无 `P1` 断缕、`P2` 净补非负、`P3` 无阻挫粘合），向上涌现大 `子` | 绝非孤立静态物体，亦非四律外实体；与 `缕` 成精确上下对偶 |
| **`机`** | **活的因果作用步（operator）**：`动`/`施` 及跨尺度级联复合，受局域性、耗散账本与干预模块化三约束 | 非无类型语法标签，非任意集合函数 |
| **`象`** | **闭缕析出的有效商算子（`S1/S2` 表征侧）**：静态 `LueV`、动态 `DynamicXiang`、外科 `ModularSurgicalQuotient` / 随机 `ε`-商 | **严分于 `术`（`ShuCraft` / `BoundShu`）**：`象` 加上 `愿 [S3]` 导向之 `法` 始落为行动策略 `术`；废止“把 `象` 当静态表象”的误读 |
| **`缕`** | **向下盲区纤维原像 $p^{-1}(b)$（`ViewAgree`）**：与 `子` 构成精确对偶——`闭缕成象` 托起大 `子`，`断缕` 令大 `子` 失明或裂变 | **永久废止纤维义单字 `维` 与 `脉`**（`维` 仅留 `维续`/`(3+1)维`，`脉` 并入 `贯`）；`境` 专指窗口映射 $p$，`缕` 专指原像等价类 $p^{-1}(b)$ |
| **`临`** | **涌现大 `子` 的有界串行运行截面（running section）**：`临此`（焦点稳态）、`临境`（活性读口）、`暂临/退临`（亚余裕瞬时预演栈，守假言卫生律与 `AMBIGUITY_OVERFLOW`） | **绝非四律之外的第 5 轴或笛卡尔小人！** 其有限工作记忆容量由大 `子` 自身的 `P2` 余裕 × `P3` 拥挤/阻挫推出；仅在语言/工程中显现为串行运行截面 |
| **`名`** | **大 `子` 内部与稳定宏观 `象` 达成横向同构（`契`）的紧致子 `子`**（1 阶精确名 `ExactName` + 经验校准名 `S2` 隔离） | **严分于 2 阶表层贴纸 `PublicLabel`**（`label_swap_preserves_truth` 证字形可任意置换不改真值）；不伪装成全局静态词典 `def_env` |

### 3.3 四枚消碰撞定字（全仓统一口径）

| 定字 | 唯一法定含义 | 消除的历史碰撞与来源 |
| :---: | :--- | :--- |
| **`施`** | **模块化外科干预 `do(a)`**（`ModularSystem` 通道覆写 + 写隔离检验） | 消除 `WENLI-CORE` §6.2 曾把 `施` 兼用于 μCIC `app` 的冲突 |
| **`投`** | **μCIC 函数施用 `app`**（`UCICDerivation` / 核内部应用） | 启用 `WENLI-CORE.zh.md:196` 预审零冲突字，彻底解放 `施` |
| **`量`** | **有序加性标尺 `OrderedScale(零, 益, 不越)`**（`Nat[一, 良基]` vs `Rat[δ]`） | 替代裸偏序 `序`：堵死 FO `+` 不可定义性（`B1`）与 $\mathbb{Q}_{\ge 0}$ Zeno 假枯竭（`B3`） |
| **`而`** | **非交换保序复合（`;`）**（仅在纯静态同刻谓词间简并作合取，绝非一般对称 `AND`） | 明确区别于可交换的 **`合` / `且`**；修正活 `main` `spec/wen_op_v0.json:87` 误把 `而` 映为对称 `AND` 的缺陷 |

### 3.4 自然文言表层约定：如何用 `子` 锚定本体，却绝不劫持 `子曰 / 君子`？

这是最容易踩坑、也最能检验我们是否真正走出“关键词编译器思维”的一关：

1. **本体坐标 ≠ 表层正则关键词（零词禁原则）：** `子`（`ScaleUnit`）是数学与思想本体的核心概念，但**绝不是**一个见到汉字 `子` 就强行绑成 `ScaleUnit` 的死板分词器！依据 `label_swap_preserves_truth`，任何真实推理都靠**关系结构与槽位类型**，而非硬扫某个字形。
2. **自然文言三槽无碰撞分流规则：**
   - **称谓 / 复合人称槽（绝不劫持）：** 凡处于发话帧 **`子曰`**（后紧接 `曰`）或已成词之复合人称/物名（**`君子`、`弟子`、`孔子`、`种子`、`父子`**），按双字整体或 `Agent` 主体槽自然归为开放载体（必要时以传统书名/引名符 `「君子」` 显式保护），**零概率误触发 `ScaleUnit`**！
   - **跨尺度因果单元本体槽：** 仅当语篇明确在四律本体语境下谈论跨尺度单元时（如显式定义 `……者，谓之子`，或采用清晰无歧义的合成坐标词 **`微子 / 大子 / 合子 / 子缕`**），才绑定到 `ScaleUnit` 槽位；与全仓绝对 `0` 冲突的 **`缕`**（$p^{-1}(b)$）天然成对（**`闭缕成子 · 断缕破子`**）。
   - **自由文言与日常自然散文的诚实入口：** 对富含文学词类活用（如《老子》`道可道，非常道`）、隐含前提浓缩格言（如《国语》`和实生物`、《周易》`天行健`）以及日常中英文自由对话，**绝不强塞进受控 L1 语法并暗埋正则拐杖**——而是统一交由 **[`mirror/`](../../../mirror/README.md)（日常敞镜）** 与 **Track B 散文草稿桥（`S2_UNTRUSTED_SKETCH` + 透明列出 `dropped_terms`，永久封顶在 `DCERT` 之外）** 承接；唯有当人或 AI 明确把前提显式写清为无西方括号的「明理文言」或结构化骨架时，才进入 `wen-sitop.wasm` 与冻结双微核作确定性复算！

---

## 四、诚实边界总账（思想本体已完备 vs 第二阶段工程 vs 永久开放硬墙）

严守 [`AGENTS.md`](../../../AGENTS.md) 规则 1、2——绝不把设计蓝图冒充完工，绝不把永久数学/物理边界伪装成“待修工程 Bug”：

| 层次 | 精确边界与现状清单 | 认识论地位 |
| :--- | :--- | :---: |
| **一、思想与数学本体层<br>（100% 闭环收束）** | 1. **非二元四律本体确立**：废除外部第 5 轴 `K` 与本体内 CS/AST 污染，收束为纯 14 原子 + 2 模式翼 + `子 ↔ 缕` 对偶 + 涌现 `临`（`P2×P3` 有限截面）与 `名`（紧致子 `子`）+ 4 消碰撞定字（`施/投/量/而`）+ 精确范畴公式 $\mathbf{Gr}_{\text{格}}((\int_{\text{境}}\text{衡})\bowtie_{\mathrm{lax}}\text{迭})$。<br>2. **全底图核心机制贯通**：[`FULL-PICTURE.zh.md`](../operator-fiber-full-picture/FULL-PICTURE.zh.md)（双箭架构 `世之微 ↠ 象_世 ⇄ 象_心 ↞ 心之微`、加密混沌反例四问合一、三足鼎立复调 `生生之吸` + 带牙护界 + 分支 A `独 ⊭`、退火 Ville 相界 $\eta^*=e^\mu-1$）已获跨模型终审通过。<br>3. **机检数学岩床**：`v1.0` `formal/Dao/{Core,Analysis,Learning,Alignment}`（`0`-ax `Core` + `Dao.Test.Axioms`）+ worktree 3 块已落地新模块（`SurgicalIntervention`, `EpsilonQuotient`, `WenLi.OperatorFiber`）已验证；Wave-1 3 块封顶模块（`WenLi.GroupFactorization`, `WenLi.ScaleUnit`, `CrossScaleUnification.QuantitativeLift`）正同步完成单文件 `0`-ax / Mathlib 编译核验。 | **`[proved]`**<br>+ **`[argued]`**<br>+ **`[Wave-1 同步施工]`** |
| **二、Phase 2 可攻破工程层<br>（明确未完工，按队列推进）** | 1. **`v1.0` 合并列车迁移**：按 §1.3 七道 `check_architecture.py` 铁闸，将 6 块新 Lean 模块改导 `Dao.*`、统一 camelCase、洗净 `Dao.Analysis` 注释领域词，落入 `formal/Dao/{Core,Analysis}` 并通过 `core-isolated` + `lake test` + `check_architecture.py`。<br>2. **`wen/` 单一 SSOT 零故事求解器与活界面**：原位升级 `wen-sitop.wasm`（Ops `0..9`：无括号 L1、角色保型 `归∘契∘属`、`BigRat`/`CheckedI64`、`Nat` 整性、群和乐 + 有界关系 CSP `Specker/Square`、逐字显微与缩放），配 `<200` 行 0-TCB Python 重放器，合一 `living_workbench.mjs`，**彻底删除 `wen_author.py`/`wenli_kernel.py`/`fiber_inspector.mjs`/`op_eval.wen` 全部硬编码故事与正则拐杖**，过 7 道 CI 反作弊闸与 12 篇 + 20+8 盲测金标。<br>3. **外部真人理解检验（`HVW1`）**：当前真人运行数为 `0`（`awaiting_human_run`），待真人在 60 秒理解门槛上实际证伪或通过。 | **`[open]`**<br>*(明确工程项)* |
| **三、永久开放与已证硬界<br>（非工程欠债，永不可越）** | 1. **计算不可判定四墙（`U1–U4`）**：`U1` 一阶有效性 / Trakhtenbrot；`U2` 无穷 `Lfp/Gfp`（$\Pi^1_1$-难）与非线性整数乘（Matiyasevich）；`U3` 高阶 μCIC 证明发现不可判定（仅检验可判定）；`U4` 经验真值与无穷未来。系统永不冒充全知判官，越界诚实吐 `缺 (subcode)`。<br>2. **两条永恒认识论防火墙**：**`验 ⊭`**（有限观测日志与模型核验永不替现实系统签发永恒安全证书，`NEVER_CERTIFIED_BY_FINITE_LOGS`）；**`独 ⊭`**（任何纯动力学/博弈/算子定理永不推出规范“应当”，[`THEWAY.md`](../../../THEWAY.md) 永远是 `【立】` 公开自由选择）。<br>3. **自由自然语言与前沿对抗墙（`[tested]` + `[open]`）**：未解析自由散文改写绕过墙（`20/20` 漏 / `1.000` 绕过）、混合语义哨兵极性/提及误报墙（`20.83%`）、无基准预言机墙（`0.000` 安全效用）、参谋劝导框定墙（`PersuasiveFramingWall`）、未知漂移上界 $\eta$、首击致命黑天鹅、亚 $\eta^*$ 评测感知隐身对手、以及古文文学级词类活用（`道可道`）与多人隐性换人。<br>4. **基础物理与生命起源深问（`[conditional]` / `[open]`）**：纯算子逻辑推不出宇宙为何远离 Haar 随机加密混沌、为何选择局域稀疏低初始熵的 `(3+1)` 维物理窗口（Wigner 剩谜 + Past Hypothesis + Hilbert 空间局域商合一为唯一基础物理 `[open]`）；真实生物化学与大脑神经网络中 `子` 如何从分子耗散自发涌现出意识与语言，亦诚实标为 `[open]`。 | **`[proved]`**<br>+ **`[tested]`**<br>+ **`[open]`**<br>+ **`【立】`** |

---

*总结：把外部第 5 轴 `K` 收回四律大 `子` 的有界截面 `临`，把 `TermExpr/def_env` 洗出宇宙公理、还原为纯净 14 原子与 `子 ↔ 缕` 精确对偶，并让全部 6 块新结晶模块循 `check_architecture.py` 七道铁闸无痕沉入 `v1.0` 的 7 入口主干——至此，**道思想的清透、数学本体的纯粹、与 `v1.0` 工程的零冗余收敛，终于合为同一棵树。***
