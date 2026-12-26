# 37 · 原问深水区阶段收口：无神谕算子生成与高维 1D 聚焦对齐（理论 + 小实验）

> **定位：** 针对主线 [README.zh.md](README.zh.md#五继续追问文之本质的开放问题) 所列 §五 核心开放问题，给出 **`0` 公理 `Init`-only Lean 4 形式证明** + **纯 stdlib 可证伪对照实验** + **诚实负例与物理边界**，为从零构建原生完整版 `M0` 提供可落地的阶段性理论地基。

---

## 一、回到最初的问题：为什么「文」是这两块拼图？

最初的直觉追问两件此前仍带不确定性的本质现象：

1. **Block I · 演化回来（现实撞墙 $\to$ 无神谕算子生成）：** 既然系统里最初并不存在神谕函数 `probe : S → Bool`，一次现实碰撞（表面一致但后续分岔）究竟怎样仅靠既有的动作转移 `step : S → A → S` 与旧观测 `obs : S → O`，一步步逼出能够分离隐状态的**新区分算子**并沉淀为可复用宏（同时避免把单步冗余别名收成词表垃圾）？什么时候必须停止内推并承认「需要外部传感器」？
2. **Block II · 高维聚焦与共识（1D 串行流 $\to$ 多主体高维对齐与接地壁垒）：** 一个极窄的一维离散字符流，如何在高维异构多主体之间把私有混乱态（含无关私密维度）压向跨主体的公共任务共识？它的串行长度信息论下界是什么？为什么「只讲文与文一致（`文 → 文`）」存在不可破的置换对称墙，又靠什么破壁？

在 [`05-reflexive-evolution.zh.md`](05-reflexive-evolution.zh.md) 与 [`03-contractive-synchronization.zh.md`](03-contractive-synchronization.zh.md) 中，这两块分别停在「假定存在外部探针 `probe : S → Bool`」与「已证单轴截断与假共识不对称、尚未接通多维容量下界与置换破壁」。本次在 [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) 中用 **`0` 公理（`#[]`）、纯 `Init`** 将两条链条闭合，并在 [`exp_theory/`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md) 上完成可证伪验证。

---

## 二、`Dao.Core.OperatorGenesis` 形式化定理总表（全部 `#[]` 零公理）

全部 16 个核心声明（及 3 个辅助引理）已在 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean#L1559-L1607) 注册并通过 `#print axioms` `#[]` 检查：

| 归属板块 | 定理 / 结构 | 精准锚点 | 证明的本质边界 |
|---|---|---|---|
| **Block I · 无神谕交互生成** | `wordObs` / `wordProbe` / `obsAsk` | [`OperatorGenesis.lean#L55-L66`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L55-L66) | 仅由既有 `(step, obs)` 与有限动作词 `w : List A` 构造探针谓词，零外部神谕 `probe` |
| **Block I · 交互不可分天花板** | `sameIffAllWordObsEq` / `sameRefutesAllWordProbes` | [`OperatorGenesis.lean#L69-L90`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L69-L90) | 证明全动作词观测一致 $\iff$ `Continuation.Same`；互模拟等价状态对**严格拒绝**一切内生动作词探针，确立必须外接传感器的边界 |
| **Block I · 动作词驱出开维** | `probeOfDistinguishingWord` / `wordProbeSepRefutesSame` / `wordProbeOpensDimension` | [`OperatorGenesis.lean#L94-L161`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L94-L161) | 任意分岔见证 `(s₁, s₂, w)` 构造分离 `wordProbe` 并驳倒 `Same`；当存在与旧阶段活性条件 `O₁.live ctx` 全局吻合之前提 `hTest` 时，无神谕 `wordProbe` 直接驱动 `Openness.openByProbeOfAgreeWitness` |
| **Block I · MDL 凝聚与安全升降** | `macroStep` / `macroRepeatExactReplay` / `macroRepeatStepSavings` / `unitLengthMacroFailsLeverage` | [`OperatorGenesis.lean#L169-L247`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L169-L247) | 提升为 `MacroAlphabet A` 后保持精确重放同时将 `k` 次调用步数由 `k * w.length` 压至 `k`；且 `cInline ≤ cRef`（如 `|w| = 1` 同义词）永不满足 `EarnsCoalescence` |
| **Block I · 安全恢复与深度阶跃** | `destructiveProbeVsRecoveredProbeWitness` / `recursiveHorizonLiftWitness` | [`OperatorGenesis.lean#L285-L361`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L285-L361) | 构造性区分「陷落不可恢复探针」与「可恢复安全探针」；并以 10 态 depth-4 自动机见证 depth-2 盲区经宏提升在 2 步内完成分离 |
| **Block II · 串行容量信息论下界** | `wordsOfLenLength` / `serialTranscriptPigeonholeSplit` | [`OperatorGenesis.lean#L387-L489`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L387-L489) | 纯构造性鸽笼（借 `Arithmetic.revisitsWithin`，零 `Classical.choice`）：当 $|V|^T < |R|$（即 $T < \lceil \log_{|V|} |R| \rceil$）时，任意 `T`-token 编码器必然撞车并诱导 `FiberSplit`，击穿一切依赖字流的闭域证书 |
| **Block II · 高维异构坐标聚焦** | `CoordFocusAgent` / `anchorMentionForcesAxisAgreement` / `fullAnchorWordSynchronizesAllAxes` | [`OperatorGenesis.lean#L492-L576`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L492-L576) | 只要串行锚定词覆盖全部 $d$ 维坐标，任意两个异构载体 `(S₁, S₂)` 从各自独立私密初态出发必在全部 $d$ 轴达成同步 |
| **Block II · 局部聚焦假共识与接地破壁** | `omittedAxisPreservesOrthogonalSplit` / `ungroundedPermutationSymmetryWall` / `externalJointClashBreaksPermutationSymmetry` | [`OperatorGenesis.lean#L582-L650`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L582-L650) | (1) 略去任一轴 $j$ 仍使表面一致却在 $j$ 上保留正交 `FiberSplit`；(2) 纯内部 `文 → 文` 下布尔取反扭曲保持 100% 字符往返一致却使外部协同反转；(3) 在 `Bool` 上检验 `tok = true` 即可排除 `decB_twisted`，而无单射/先验约束下迫使 `∀ x, decB x = x` 须校验 `hJointTrue` 与 `hJointFalse` 两点 |

---

## 三、`exp_theory` 可证伪实测与负向对照汇总

严格遵循反「过家家」防线（纯 stdlib、`Fraction` 精确算术、零 `float` 字面量、零裸 `assert`、AST 强制禁止 `run_m_genesis` 访问 `env.states` / `env.unsafe_states`、E2 独立随机初态），完整输出与原始表见 [`exp_theory/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md)。

### 1. 实验 E1：无神谕算子生成对照（5 环境 × 4 模型）

- **`M_Genesis`（黑箱 rollout + 金丝雀前缀剪枝 + MDL `cDef = |w|` 门控 + 跨事件迁移 `M1`）：**
  - 可分环境 `EnvA`（depth-2 隐分岔）、`EnvB`（陷阱与可恢复探测）、`EnvE`（跨事件迁移测试：借 `prior_incidents=(("mid_ok0", "mid_bad0"),)` 学得 `M1` 从而实现 `GENESIS_LIFTED`，`B1–B3` 无跨事件宏迁移机制）：**`3/3 (100.0%)` 全部分离**，复用/原始步数 **`1/2`（`12/24`）**，伪宏膨胀 **`0`**。
  - 在 `EnvB` 探索期诚实踩中 1 次吸收观测 `"halted"` 死路（`disc_traps = 2`），即刻拉黑前缀 `"poke"`，生产复用阶段 **`prod_traps = 0`**；对照基线 `B2_BlindRandomWalk` 命中 `disc_traps = 8` 且未分离，`B3_UnfilteredTabulation` 命中 `disc_traps = 10`、`prod_traps = 30`、`spurious_macros = 46` 与复用/原始步数 `1 (126/126)`。
  - 不可分环境 `EnvC`（零杠杆等价别名陷阱）与 `EnvD`（`Continuation.Same` 互模拟等价）：`M_Genesis` 均退回 **`REQUIRES_EXOGENOUS_SENSOR`**（`0` 假分离、`0` 宏提升），`2/2` 诚实守住上限。

### 2. 实验 E2：高维 1D 聚焦容量下界与二元对合破壁（`9` 组 $d \times B$ × `20` 种子 = `180` 局/体制）

*(注：本实验中 `R1`/`R5` 在打包符号上实例化的是二元按位取反对合 $S_2$，而非任意 $B > 2$ 置换群 $S_B$。)*

| 体制 | 可见表层 / 内部往返一致 | 完整真实任务同步 | 验证的理论结论 |
|---|---:|---:|---|
| `R1_UngroundedChat`（纯 `文 → 文` 二元对合扭曲） | `180/180 (100.0%)` | `0/180 (0.0%)` | 证伪「`文 → 文` 一致即对齐」幻觉 |
| `R2_PartialSurfaceSync`（略去第 $d-1$ 轴） | `180/180 (100.0%)` | `83/180 (46.1%)` | 显式确认缺轴正交残留（随机初态恰占约半） |
| `R3_BoundedSubthreshold`（$T = T^* - 1$） | `54/180 (30.0%)` | `54/180 (30.0%)` | 全 `9` 格均满足 $B^{T_{\text{sub}}} < 2^d$（最小碰撞比 `1/2` 至 `7/8`） |
| `R4_RandomBiasControl`（无结构随机聚焦） | `5/180 (2.7%)` | `5/180 (2.7%)` | 排除纯随机碰撞伪改善可能 |
| `R5_GroundedActiveFocus`（$T = T^*$ + `1` 位外部校准破除二元对合） | `180/180 (100.0%)` | `180/180 (100.0%)` | 精确定点跨过相变门槛，完成异构高维 100% 对齐 |

单元测试 [`test_exp_theory.py`](../../../history/design-archive/nature-of-wen/exp_theory/test_exp_theory.py)：`6/6` 通过（`0.088s`），覆盖 AST 卫生审计与反偷看断言。

---

## 四、诚实局限与数学边界（明确不夸大的部分）

1. **确定性有限自动机与一般连续/随机世界之差：** [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) 的 `sameIffAllWordObsEq` 与 E1 运行于离散、确定性转移 `step : S → A → S`。若现实是非平稳或随机过程，需对 `wordObs` 引入分布/置信区间的样本复杂度上界；该方向尚未被本次 Lean 核覆盖。
2. **置换破壁的群阶边界：** 定理 `externalJointClashBreaksPermutationSymmetry`（[`#L637-L650`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean#L637-L650)）针对布尔域上特定对合反例仅需 1 次 `tok = true` 冲突即可证伪 `decB_twisted`；若不先验假定双射/对合约束而欲迫使全集等价 `∀ x : Bool, decB x = x`，定理本身明确要求 `hJointTrue` 与 `hJointFalse` 两个观测点。推向一般字母表 $B > 2$ 时，破除 $S_B$ 上的任意未知置换通常需多至 $B - 1$ 个正交联合校验点。
3. **在线不可逆代价的真实存在：** E1 的 `M_Genesis` 相比离线先知版（作弊已删除），在没有先验安全模型且仅靠可观测 `"halted"` 状态感知死路下探索陷阱仍须付出**金丝雀探索成本**（`EnvB` `disc_traps = 2`），只能保**生产复用期零重踩**与前缀剪枝，无法零代价穿透不可逆悬崖。

---

## 五、「文」的本质：阶段收口理论骨架与原生 `M0` 最小交接契约

至此，本系列 [README.zh.md](README.zh.md#五继续追问文之本质的开放问题) §五 所列三大理论问题已在形式数学、红队实证与反过家家边界三个维度阶段性闭合（上述第四节所记三类开放外部边界明确留在工程/随机拓展域，不虚夸为「无条件穷尽完备」）：

1. **形式内生核（`0` 公理 `Init`）：**
   - `Observation` / `FiberSplit` / `Box` / `Closed` / `Continuation.Same` / `Openness` / `CausalCompression` / `SerialStream`
   - 本次闭合的一环：[`Dao.Core.OperatorGenesis`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean)（无神谕动作词生成 $\leftrightarrow$ `Continuation.Same` 上限、MDL 宏凝聚、安全可恢复区分、$B^T < |R|$ 下界、$d$ 维异构聚焦与置换破壁）。
2. **结构解剖与蓝图收敛（`01..36` + `37`）：**
   - [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md) 锁定原生完整版《文》六大不可约器官；
   - [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) 与 [`35-option-b-convergence.zh.md`](35-option-b-convergence.zh.md) 收敛 Option B 运行核与 `PhiExport.lean` 真理桥。
3. **交给 `M0` 原生造物阶段的最小硬契约（直接落地，不再纸上加层）：**
   - **(C1) 零手工探针：** 不向 `M0` 核塞入硬编码语义先知谓词；一切内生新算子仅从有限可执行原语序列经 `EarnsCoalescence`（至少 `|w| >= 2` 且 `cDef >= |w|`）凝聚而成，且遇 `Continuation.Same` 诚实吐出 `REQUIRES_EXOGENOUS_SENSOR`。
   - **(C2) 前缀可观死路剪枝：** 把不可逆吸收观测（如 `halted` / 错误退出态）直接加入前缀禁止集，区分探索预算与生产复用零陷阱不变量。
   - **(C3) 1D 带宽账本与外部破壁门禁：** 当目标任务要求辨别 $|R|$ 个等价类且会话长度 $T$ 违反 $B^T \ge |R|$ 时直接拒绝声称完备证书；多主体/人机界面强制显式声明覆盖轴集并在不可逆决策前插入独立外部联合结果校验点（且随词表阶数 $B$ 或对称群规模校验对应正交基点，而非仅检表面 `文 → 文` 自洽）。

---

## 六、独立只读红队审计回执

- **审计模式：** 全新只读 `research` 子代理（零文件修改、零执行测试/构建、零 Codex/Astra 调用，遵循全局额度暂停规则）。
- **初审裁决：`CONDITIONAL-PASS`（`0 P0 / 5 P1 / 5 P2`）**
  - **`CONFIRMED_OK`：** [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) 全套 16 条主定理 + 3 条引理均 `0 sorry`、纯 `Init`、无循环/无隐藏公理、完全注册于 `Core.lean` 与 `Axioms.lean`；`exp_theory/` AST 卫生与反偷看隔离、E2 九格鸽笼比例全部手算吻合。
  - **已收口修复的 `P1`（`5/5 FIXED`）：**
    1. `P1-1`（`DE-30` 禁用「100%/全部」无分母包装）$\to$ 已在本文与 [`README.zh.md`](README.zh.md) 全文收束为「阶段闭合 §五 三问」并与 §四 三项边界对齐。
    2. `P1-2`（`externalJointClashBreaksPermutationSymmetry` 1 点 vs 2 点精准口径）$\to$ 已修正 Lean 文档注释及本文 §二/§四。
    3. `P1-3`（[`RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md) `B3` 步数汇总 `186/186` 误记）$\to$ 已手算校对并修正为精确值 `126/126`。
    4. `P1-4`（`EnvE` 跨事件 `prior_incidents` 迁移口径不对称）$\to$ 已在 [`RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md) 与本文 §三 显式标注「跨事件宏迁移对比口径」。
    5. `P1-5`（E2 `R1`/`R5` 对合 $S_2$ 与一般 $S_B$ 区别）$\to$ 已在 [`RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md) 与本文 §三 显式标注实例化群域为二元按位取反对合 $S_2$。
  - **已处理的 `P2`：** 修正 [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) `10-state` 注释与删除死引理 `liftObsOther`、更新 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) 模块计数注释（`45`）与标签、精确收紧本文全部 `#L...` 锚点及 `hTest` 触发条件表述。
