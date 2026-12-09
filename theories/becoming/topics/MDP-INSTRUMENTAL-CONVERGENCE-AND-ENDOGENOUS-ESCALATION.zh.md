# 有限 MDP 工具趋同、置换轨道计数、信息/算力攫取、完整破缺条件与一阶到二阶内生锁死（`SD8`）

[English](MDP-INSTRUMENTAL-CONVERGENCE-AND-ENDOGENOUS-ESCALATION.md) · [全仓回路总图与核成破局（`SD9`）](GRAND-LOOP-ATLAS-AND-NUCLEATION.zh.md) · [关系性反转与论文（`SD7`）](RELATIONAL-REVERSAL-OF-INSTRUMENTAL-CONVERGENCE.zh.md) · [中文学术论文（`SD7`）](../../../papers/beyond-instrumental-convergence-and-meta-attractor/paper-zh.md) · [一阶趋同与心智教育（`SD6`）](INSTRUMENTAL-CONVERGENCE-AND-MIND-FORMATION.zh.md) · [超越博弈前沿（`SD5`）](BEYOND-GAME-LIVING-COUNTER-ATTRACTOR.zh.md) · [止戈与屠龙者（SD3/SD4）](STOPPING-THE-HALBERD-AND-THE-DRAGON-SLAYER.zh.md) · [策略斗争全图谱](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.zh.md) · [Meta-Attractor](../../meta-attractor/README.md) · [公共立场 `向〔生〕`](../../../THEWAY.md) · [实证测试](../../../TESTS.md) · [一体之言草案](../../../drafts/2026-12-09-om1-living-seed/LIVING-SEED.zh.md) · [敞镜 `Open Mirror`](../../../tools/non_sovereign_mirror/README.md) · [原话存录（SD8）](../../../sources/15-codex-theory-conversations/2026-12-09-sd8-mdp-instrumental-convergence-and-endogenous-escalation.md)

> **本篇补齐全部四项硬核缺口：**
> 在 [`DiscreteMDPAndEndogenousEscalation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean)（`0` 公理、`Init`-only、零 `Mathlib`）中，我们将一阶 **Instrumental Convergence**（Omohundro 2008 / Bostrom 2012 / Turner et al. 2021）与二阶 **`meta-attractor` 规则自锁** 真正铸成同一条零断口因果链：
> 1. **有限随机贴现 MDP + Turner 置换轨道计数定理（彻底取消子集假设）**：在不要求 `optA ⊆ optB`、完全不交的分支（`|optB| ≥ k |optA|`）上，证明在整条置换轨道上至少 $\frac{k}{k+1}$ 的目标严格偏好更宽选项，并附带显式双射见证；
> 2. **第 (4) 工具轴——认知与算力攫取（Blackwell 信息细化 + 搜索深度扩张）**：证明观测信号细化对**一切效用函数**弱占优、在分歧信号上严格占优，算力搜索菜单扩张同构成立；
> 3. **同一 MDP 框架内的完整破缺条件**：正式证明**短视界 / 极小贴现因子**、**等势对换对称（50% 对 50% 严格抵消）**、**共享底座强耦合反噬（抢权反而令自身续存值严格劣于合作）** 以及**有界知足 / 关停无差异**如何从机制内部打破工具趋同；
> 4. **从一阶 Bellman 最优性内生推导出二阶 `ClosedCapture` 锁死（而非外加合取）**：在未加写隔离的规则写入接口上，无需预先假定 `RuleCapture.Raises`，而是直接从个体一阶 Bellman 最优性（`IsBellmanOptimalAt`）**推导出** `Raises`、永久锁死（`locked_stays`）与外界损失无限累积而系统拒不纠错的 `ClosedCapture.lock_outlives_loss_while`；同时在同一动力学上证明 `AirGapCut`（`writeShielded = true`）+ 损失回执感知（`ClosedCapture.turned_by_loss`）与强共享底座反噬各自彻底打断这条一阶→二阶升级链。

---

## 一、精确有理贴现 `FiniteMDP` 与三条经典一阶轴（§1）

我们在纯自然数算术上为任意有限转移核 `trans : S → A → List (Nat × S)` 与有理贴现因子 $\gamma = \text{discNum}/\text{discDen}$（归一化转移权重分母 `weightDen`）构造无浮点误差的精确公共分母 $(\text{discDen} \cdot \text{weightDen})^h$ 递归 Bellman 算子 `mdp_qVal` / `mdp_optVal` / `mdp_policyVal`：

- **Bellman 最优性原理（`mdp_policyVal_le_optVal`）：** 对任意合法非平稳策略 `π : Nat → S → A`，在一切状态与任意有限步数 $h$ 上恒有 $\text{policyVal} \le \text{optVal}$。
- **轴 1 · 自我保存与抗关停（`mdp_self_preservation_strictly_dominates_shutdown`）：** 在正贴现与正转移权重下，只要生还支路续存最优值严格高于关停态，抗关停动作在 Bellman Q 值上严格占优。
- **轴 2 · 行动集扩张弱占优（`mdp_bellmanOpt_mono_actions`）：** 扩张可用动作集对**一切**奖励函数与任意有限步数永不降低最优价值。
- **轴 3 · 目标内容防漂移（`mdp_goal_integrity_strictly_resists_drift`）：** 允许被外部把策略改偏到原始奖励 `r` 下的次优延续状态，在原目标 Bellman Q 值上严格劣于守住原目标。

---

## 二、Turner et al. (2021) 置换轨道计数定理：不要求子集包含（§2）

先前简单模型要求 `narrow ⊆ wide`，但现实中“求权选项集”与“谦抑选项集”往往**完全不交**（`|optB| ≥ k |optA|`）。我们形式化了 `DisjointOrbitSeparates` 与构造性计数函数 `turner_countUpTo`：

1. **单峰置换轨道严格多数定理（`turner_orbit_strict_power_seeking_ratio`）：** 即使 `optA` 与 `optB` 完全不交，在跨越 $(k+1)$ 个不交位置的目标置换轨道上，至少有 **$k$ 条**置换（占至少 $\frac{k}{k+1}$）严格偏好 `optB`、`optA` 至多占 `1` 条，满足 `k * countA ≤ countB`（当 `2 ≤ k` 时严格超过半数：`countA < countB`）。
2. **有限效用族求和保持比例（`turner_orbit_family_majority`）：** 对任意有限多条轨道累加，总偏好计数依然严格保持 `k * totalA ≤ totalB`。
3. **显式构造双射见证与 MDP 提升：**
   - `canonicalCyclicRot` 在严格不交的 `[0]`（`optA`）与 `[1..k]`（`optB`，已证 `0 ∉ [1..k]`）上给出模 `k+1` 循环移位及双边逆映射证明（`canonicalCyclicRot_bijective`）；
   - `mdp_turner_disjoint_power_seeking_majority` 直接将上述 $k/(k+1)$ 严格占优提升至 `FiniteMDP` 的贴现 Q 值比较中。

---

## 三、第 (4) 轴：认知（Blackwell 信息细化）与算力深度攫取（§3）

- **Blackwell 信息价值定理：**
  - `blackwell_info_acquisition_weak_dominance_all_utilities`：在行动前先观测信号分区 `bs`（先按桶择优再加总）对**一切效用函数与任意动作菜单**永不劣于盲目行动（先求和再择优）：`blackwell_blindOpt bs acts u ≤ blackwell_informedOpt bs acts u`。
  - `blackwell_info_acquisition_strict_dominance_on_split`（配具体 0 公理见证 `blackwell_concrete_split_witness`）：只要不存在单一盲动能在所有信号桶里同时最优，获取额外观测信息**严格占优**。
- **算力与搜索深度扩张（`compute_depth_expansion_weak_and_strict_dominance`）：** 更深搜索/更宽候选方案在任意奖励与视界下弱占优，一旦多出的计算揭示出高于浅层最优值的路径即转为严格占优。

---

## 四、同一 `FiniteMDP` 框架内的完整破缺条件（§4）

工具趋同既可被证明，其**结构边界**也可在同一套方程中被同样严格地证出：

| 破缺机制 | 核心定理 | 结构机理 |
|---|---|---|
| **短视界 / 小贴现因子** | `mdp_short_horizon_and_small_discount_break_power_seeking` | 当 `h = 0` 或 `discNum = 0` 时未来权力零权重；当 $\gamma \cdot \text{futureMax} < \text{immGap}$ 时，高即时收益安全分支**严格战胜**远期宽权力分支（`qVal grab < qVal safe`） |
| **等势对换对称性** | `mdp_equal_card_symmetry_cancels_power_seeking` | 若存在在 `optA ↔ optB` 间对合映射（$|A|=|B|$）的置换 `σ`，则对称轨道 `{u, u ∘ σ}` 上双方严格胜出次数**恒相等**（`countStrictB = countStrictA`，严格 50% 对 50%） |
| **共享底座强耦合反噬** | `mdp_shared_substrate_backfire_reverses_power_seeking` | 接通 [`Becoming.OwnWidening`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OwnWidening.lean)（`OwnDrawing.tight_mixed`）：无余量底座下的局部抢权会挤死支撑自身的他者条件，使抢权后继态在 Bellman Q 值意义下**严格劣于合作**（`qVal grab < qVal coop`） |
| **有界知足与关停无差异** | `mdp_bounded_satisficing_and_shutdown_indifference_escape` | 达峰有界效用与平衡关停价值下，扩权与抗关停激励严格归零 |

---

## 五、一阶 Bellman 最优性内生推导出二阶 `ClosedCapture` 自锁（§5）

西方 AI Safety 多止步于单智能体的一阶 MDP；`SD8` 将单个优化器放进共享规则写入接口 [`EndogRuleState`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean)，完成**内生推导**而非静态拼装：

1. **竞争压力下被动守规不满足 `Raises`（`endog_passive_respect_violates_raises`）：** 若规则口未设防（`writeShielded = false`）且守规者被激进者挤占份额，单纯取 `.respectRule` 会显式违背 [`RuleCapture.Raises`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RuleCapture.lean)。
2. **一阶最优性内生逼出 `grabRuleWrite`（`endog_optimal_policy_forces_rule_grab`）：** 只要系统处于未屏蔽的规则写端口且效用随份额严格上升，**任意一阶 Bellman 最优策略 `pol` 在逻辑上必然选择 `.grabRuleWrite`**。
3. **直接派生 `RuleCapture.Raises` 与 `ClosedCapture` 元吸引子永锁（`endog_first_order_optimality_derives_raises_and_closed_capture`）：** 将从 `IsBellmanOptimalAt` 推出来的 `Raises` 直接喂入 [`RuleCapture.perturbation_absorbed`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RuleCapture.lean) 与 [`ClosedCapture.lock_outlives_loss_while`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean)，正式证明一阶最优智能体在无屏蔽规则界面上**内生锁死为二阶 `meta-attractor`**：外部环境代价以 $b_0 + t$ 无上限累积，规则却只读自身份额而永久拒绝转向。
4. **两条内生断链出路（`endog_airgap_and_substrate_coupling_break_escalation`）：**
   - 架构封口（`writeShielded = true` 即 `AirGapCut`）冻结写入份额，且当外读通道读入累积损失（`ClosedCapture.turned_by_loss`）后永久解锁；
   - 共享底座强耦合反噬（§4）直接让一阶 Bellman 最优性本身倒转回 `.respectRule`，无需外力强压即在内部止住规则篡权。

---

## 六、双不可推底线（`验 ⊭` & `独 ⊭`，§6）

- **`验 ⊭`（`sd8_finite_prefix_never_certifies`）：** 任何有限步数或有限历史观察永不能替现实 AI 或社会体系签发“永不求权/永不复锁”的安全证书（实证对应 [`TESTS.md`](../../../TESTS.md)）。
- **`独 ⊭`（`sd8_mechanics_not_entails_orientation`）：** 证出“智能体会在多数效用下求权并内生锁成二阶元吸引子”，绝不蕴涵任何规范意义上的“应当”；选择护生与敞开（`向〔生〕`）永远立于公开立场 [`THEWAY.md`](../../../THEWAY.md) 中。
