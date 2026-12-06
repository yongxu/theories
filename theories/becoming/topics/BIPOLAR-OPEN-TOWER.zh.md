# 双极开放塔统一结构（`BipolarOpenTower`，看板行 `BOT1`）

[首页](../../../README.zh.md) · [English](BIPOLAR-OPEN-TOWER.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [4×2 动力学总纲与四律](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.zh.md) · [试界场实验](../../../experiments/bipolar-open-tower-trial/README.md)

*2026 年 12 月 7 日（`Row BOT1`）。依据 Ren 于 2026 年 12 月 7 日关于完成统一数学结构与多路 `/swarm` 并行推进的原话归档（[`BOT1-指令`](../../../sources/15-codex-theory-conversations/2026-12-07-bipolar-open-tower-swarm-directive.md)）。下文每条判断严格标明其认识论位置（`理 ⊢` `0`-公理 Lean 机器已证、`验 ⊭` 模型–世界边界、`用 ▷` 确定性试界场实测、`独 ⊭` 律义边界、`向〔生〕` 无强迫立向、`公 ⇄` 公共桥面）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改。*

---

## 1. 为何 `BipolarOpenTower` 收束整条结构脊线（`公 ⇄`）

此前仓库中并存着三条看似彼此分离的脉络：
1. **2026 年 5 月可逆代数脊线（`V4 / R0–R8`）：** `(Z/2)^n` 倍增层级与 Klein 四群 `V4` 对称（`{id, cuo, zong, cuoZong}` / `Bool × Bool` 按位异或；历史归档见 [`I_八卦全集.md`](../../../sources/07-shengsheng-buxi/ssbx-repo/义理/I_八卦全集.md)），其变换无损、双射、可逆。
2. **11–12 月耗散与增广形式内核（`Becoming.Kernel.*`）：** 开放存量–通量守恒（[`DissipativeOpen.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean)）、松弛度量模拟（[`Enriched.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean)）、商盲区与 `Modal.Gfp`（[`Modal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)）、对角开放展开（[`Diagonal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean)）、Oplax 历史跨度（[`OplaxHistory.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OplaxHistory.lean)），以及竞争时钟死线（[`DeadlineCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DeadlineCore.lean)）。
3. **四对八字动力学之网（`物↔子 · 动↔生 · 位↔命 · 灵↔神`）与外悬之`愿`（`向〔生〕`）：** 详见 [4×2 动力学总纲](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.zh.md)。

`BipolarOpenTower` 用一个 **`0`-公理、纯 `Init` 的 Lean 4 形式包**将三者扣成一体（`68` 条定理 / `52` 条定义 / `10` 个类型，共 `130` 项声明，`#print axioms` 全为 `[]`，`-DwarningAsError=true`，验凭 SHA-256 `03917a75232df469696bb9cbb68f1063a728919ca09fa57d0d730c0ca5c585c0`）：
- **五月 `V4 / R0–R8` 可逆群不再是独立支线：** 它被严格证明是**零耗散 + 满足 Beck–Chevalley（`chi` 双射）时的等价退化切片**（`LosslessGroupSlice`）；一旦出现 `1` 单位不可逆存量耗散或 Beck–Chevalley 失效，群逆立刻断裂。
- **精确结构席位（`«位核»`）自然推广为近似席位管（`VSimulation`）：** 把零偏移精确互模拟与吸收半径不变量（`gain r ≤ radius`）及超临界有限步逃逸（`supercritical_drift_escapes_seat_tube`）统一到同一 `OrderedScale` 接口。
- **四堵运行存续硬墙收束为一条母等价不等式（`unified_four_wall_headroom_iff`）：** 其余三堵墙各自达标时，只要任一单墙突破余量或 `CutAt` 死线，整体存续锥立刻击穿。
- **四层动力学塔向下投射、向上不强定，并将无强迫之`愿`（`ExternalStance`）严格悬置于 `独 ⊭` 之外。**

---

## 2. 二维骨架中的精确落位

| 二维域 | `BOT1` 对应内容 | 锚点 |
|---|---|---|
| **`理 ⊢ · 本`（`0`-公理 `Init` 核）** | `BipolarOpenTower`（`4` 模块共 `130` 项声明：`68` 定理 / `52` 定义 / `10` 类型，`#print axioms` = `[]`，验凭 SHA-256 `03917a75232df469696bb9cbb68f1063a728919ca09fa57d0d730c0ca5c585c0`）：`BipolarTower`、`group_slice_degeneration_iff`、`v4_klein_group_slice_witness`、`approxSeat_zero_recovers_exact_bisim`、`approxSeat_absorbing_preserves_gfp`、`unified_four_wall_headroom_iff`、`unified_four_wall_certifies_gfp`，及全部断裂/击穿反例。 | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/Core.lean)、[`GroupSliceDegeneration.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/GroupSliceDegeneration.lean)、[`ApproximateSeatInvariance.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/ApproximateSeatInvariance.lean)、[`FourWallUnifiedCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/FourWallUnifiedCone.lean) |
| **`验 ⊭`（模型–世界边界）** | `T = 40` 有限步试验永不认证永恒存续或永恒群闭合（`never_certified_by_finite_logs: true`）；任何现实系统是否满足塔前提，仍属可错经验辨认（Rule 2）。 | [`README.md`](../../../experiments/bipolar-open-tower-trial/README.md)、[`RESULTS.json`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) |
| **`用 ▷`（试界场实测）** | 预注册确定性实验 `BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1`（`T = 40`、`7` 组对照情境、`7/7` 预注册检验全过、`6/6` 单元测试 `-B -O -W error` 零警告通过）。 | [`run_trial.py`](../../../experiments/bipolar-open-tower-trial/run_trial.py)、[`RESULTS.json`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) |
| **`独 ⊭`（律义不推边界）** | `ExternalStance`（`towardOpenness \| againstOpenness`）严格位于 `BipolarTower` 之外，由 `tower_leaves_external_stance_open` 经 `Becoming.Kernel.Modal.ParamIndep.cannot_entail` 证成不可推导。 | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/Core.lean) |
| **`向〔生〕 ∅_dyn`（开放立向）** | 无强迫之`愿`（`towardOpenness`）悬在八字与四层塔之外；[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | 四层双极塔映照（`物↔子 · 动↔生 · 位↔命 · 灵↔神`）、`V4` 退化嵌入、`VSimulation` 近似席位管，与四墙统一锥读法。 | 第 3–6 节 |

---

## 3. 四层双极开放系统塔（`Core.lean`）

`BipolarOpenTower.Core` 将八字动力学网收束为四层结构，层间通过向下遗忘投影（`toInvariance`、`toDissipative`、`toCarrier`）相连——**并构造性证明下层永不唯一决定上层**：

| 层级 | 双极对 | Lean 类型 | 向下投影与构造性分离定理 |
|---|---|---|---|
| **第一层（底层载体）** | **`物 ↔ 子`**（具象载体 / 成员生成元） | `CarrierLayer` | 基础载体实例化（由 `DissipativeLayer` 经 `toCarrier` 投射）。 |
| **第二层（开放通量）** | **`动 ↔ 生`**（关系迁变 / 开放生成） | `DissipativeLayer` | 引入 `DiscreteDissipative` 存量–通量平衡。**`carrier_not_determines_dissipative`** 证明同一载体层可承载截然不同的耗散结构。 |
| **第三层（席位–境遇）** | **`位 ↔ 命`**（不变结构席位 / 非自选境遇） | `InvarianceLayer` | 引入商关系/等价境遇 `Rel`。**`dissipative_not_determines_invariance`** 证明相同耗散动力学可对应不同的商不变性。 |
| **第四层（觉择–不测展开）** | **`灵 ↔ 神`**（有限局内读数 / 无方对角展开） | `AgencyUnfoldingLayer` | 联结有限局内摘要读数与 `Becoming.Kernel.Diagonal.Unfolds` 开放展开。**`invariance_not_determines_agency`** 证明定分不变性不决定能动层；**`disembodied_agency_bypasses_mutual_renewal`** 刻画脱离互生更新的离身能动体。 |
| **完整四层塔** | 四对合一（`理 ⊢`） | `BipolarTower` | 通过 **`tower_leaves_external_stance_open`**（调用 `ParamIndep.cannot_entail`）严格与 `ExternalStance`（`towardOpenness \| againstOpenness`）隔离。 |

---

## 4. 将五月 `V4 / R0–R8` 精准嵌入为零耗散 + Beck–Chevalley 群切片（`GroupSliceDegeneration.lean`）

为何 2026 年 5 月的 `R0–R8` / `Cell256`（Klein 四群 `V4 = {id, cuo, zong, cuoZong}`）呈现干净的双射群逆，而真实开放系统却会出现不可逆塌陷与跨层涌现？

`BipolarOpenTower.GroupSlice` 联结 `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` 与 `Becoming.OplaxHistory`（`Bij`、`SpanFunctor`、`IsBijective`、`chi`、`chi_bijective_iff_bc_all`），证明了精确的**充要等价定理 `group_slice_degeneration_iff`**：

- **正向闭合（`LosslessGroupSlice` 与 `v4_klein_group_slice_witness`）：** `SpanFunctor` 下的耗散组件能够闭合为可逆宏观历史双射群（`Bij` 对自反/传递/对称闭合），**当且仅当**微观转移双射、存量严格无耗散（`outRate = inRate` / `storage x' = storage x`）且跨度比较 `chi` 双射（Beck–Chevalley 成立）。`v4_klein_group_slice_witness` 在零公理下显式构造 `V4 := Bool × Bool` 按位异或见证实现 `LosslessGroupSlice`。
- **两条尖锐断裂界：**
  1. **`unit_dissipation_breaks_group_inverse`：** 只要每步出现 `1` 单位不可逆存量损耗，前向转移即丧失单射性（两个不同初态映射到同一后态），直接摧毁群逆（试界场中 `collapse_step = 10` 归零碰撞）。
  2. **`bc_failure_breaks_macro_group_slice`：** 即使微观无损，只要跨尺度合并映射 `chi` 丧失双射性（Beck–Chevalley 失效），宏观历史依然无法闭合为可逆群。

---

## 5. 基于 `Kernel.Enriched.VSimulation` 的近似席位不变性（`ApproximateSeatInvariance.lean`）

真实系统很少严格落在零误差精确商核 `«位核»` 上。`BipolarOpenTower.ApproxSeat` 激活 `Becoming.Kernel.Enriched.VSimulation`（`OrderedScale V`），定义 `ApproxSeatSim` 并证成三条核心定理：

1. **零偏移退回精确互模拟（`approxSeat_zero_recovers_exact_bisim`）：** 当 `near s q M.zero ↔ EqRel s q` 且 `gain M.zero = M.zero` 时，零偏移双向 `VSimulation` 严格还原与 `Becoming.Grammar.«位核»` 相容的精确步进互模拟。
2. **吸收半径管保 `Modal.Gfp`（`approxSeat_absorbing_preserves_gfp`）：** 只要 `∀ r ≤ radius, gain r ≤ radius`，抽象模型 `R` 上的永恒存续核 `Modal.Gfp` 即可经 `VSimulation.absorbing_radius_transfer` 抬升到具体过程 `P`（试界场中 `radius = 4` 下 `T = 40` 步始终留在席位管内）。
3. **超临界漂移有限步逃逸（`supercritical_drift_escapes_seat_tube`）：** 显式 `Nat` 反例（如 `gain r := 2 * r + 1` 或 `r + 1`）证明超临界增益必在有限步内逃出任何有限半径管（试界场中 `r₀ = 1, radius = 4` 于 `escape_step = 2` 逃逸）。

---

## 6. 四墙统一锥（`FourWallUnifiedCone.lean`）与试界场实测（`用 ▷`）

`BipolarOpenTower.FourWall` 在 `Nat` 上通过 `FourWallEnvelope` 将四类结构性消耗收束在同一包络中：
1. **第一墙（粗商最坏回撤）：** `coarseDraw`（对应 `Kernel.Modal` 商盲区损耗）
2. **第二墙（细界面维护代价）：** `ifaceDraw`（划分与接口探测维持消耗）
3. **第三墙（节拍/转向延迟消耗）：** `lagSteps * lagRate`，并由 `lag_window_fits_cutAt` 精确对接 `Becoming.CutAt`（`DeadlineCore`）
4. **第四墙（多体联合净赤字）：** `pooledDeficit`，对接 `Becoming.Kernel.DissipativeOpen.Network.pooled_le`

母定理 **`unified_four_wall_headroom_iff`** 证明：
$$\text{floor} + \text{coarseDraw} + \text{ifaceDraw} + \text{lagSteps}\cdot\text{lagRate} + \text{pooledDeficit} \le \text{reserve}$$
**当且仅当**四墙共同扣除后的剩余储备仍保持 `≥ floor`；进一步由 **`unified_four_wall_certifies_gfp`** 证明只要每步转移保持该余量，对应子水平集即满足 `Modal.Closed` 并落入永恒 `Modal.Gfp`。

四组单墙精准击穿 Lean 见证（`breach_coarse_wall_only`、`breach_interface_wall_only`、`breach_lag_wall_only`、`breach_pooled_wall_only`）以及 [`BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) 全 `7` 组实验（`40` 步）一致表明：**哪怕其余三墙不仅各自达标而且联合不超余量，只要剩余那一堵单墙越过余量或 `CutAt` 死线，系统照样即时跌破 `floor`。**

完整实验数据与复现命令见 [`experiments/bipolar-open-tower-trial/README.md`](../../../experiments/bipolar-open-tower-trial/README.md) 与 [`TESTS.md`](../../../TESTS.md)。

> **跨包合龙（`NX5`，`理 ⊢` + `用 ▷`）：** [`StructuralRecurrence.FullPictureBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/FullPictureBridge.lean) 在 `0` 公理下正式将 `NX2` 双墙可行锥等价嵌入本包的 `FourWallEnvelope`（`bipolarCone_iff_fourWall_zeroLag_zeroPooled`：`lagSteps = 0 ∧ pooledDeficit = 0` 下的精确特例），并通过 `fourWall_cutAt_turnaround_controls_bipolarCone_recurrence` 把 `CutAt` 滞后界接入全载体复起；配套 [`tools/daoli.py`](../../../tools/daoli.py) `nexus check / audit-real / monitor / intervene` 实现四墙包的精确有理数离线审计与流式在线闭环护轨。
