# 非二耦合三难（模具 1）与 `ZP-V2` 零过家家终审收口（2026-12-28）

> **日期**：2026-12-28 · **裁决**：**`RL-03` 止损收口（不再开第三轮博弈补丁空转）**  
> **现役锚点**：[`PluralViabilityAndEliminationBoundary.lean`](../../formal/Dao/Alignment/Theory/PluralViabilityAndEliminationBoundary.lean)（纯 `Init`、**13/13 公开定理 `does not depend on any axioms`**、零警告编译、两轮独立冷读 **`APPROVE_WITH_NARROWING`**）  
> **已合入前置勘误与门禁（不重复）**：[`ASTRA-GATE0-COMPRESSION-V1/ERRATUM.md`](../../empirical/agents/astra-gate0-compression-v1/ERRATUM.md)（`622afb4de2`，同步更新 `RL-01` 与 `STAGE0:57`）· [`COUPLED-VIABILITY-SKETCH-GATE.zh.md`](COUPLED-VIABILITY-SKETCH-GATE.zh.md)（`06cac04b6a`，Option B `ANSWERED_STOP_PRIOR_ART`）· [`STAGE0-META-ATTRACTOR-ANSWERED-STOP.zh.md`](STAGE0-META-ATTRACTOR-ANSWERED-STOP.zh.md) · 现役 `SUSTAINED-REVERSIBILITY-V1`（Option A）。

---

## 一、原问与总体结论（一句话）

**原问**：如果强行禁止 `λ_phys = 0`（任何局部都物理嵌在共享整体里，并考虑 `lock-in` 与多方竞争 `N ≥ 2`、`ρ_σ > 0`、`b ≤ b_max`、延迟观测），纯动力学能否逼出普遍的「极端必崩 / 生生不息」？

**诚实答案**：**不能。**
- **模具 1（`N = 1`，`λ_phys > 0`）：** 纯物理只能杀掉「蠢极端」（短视 `R1`、刚性 `R2`、超速漂移 `R5a` `D_crit ≈ 12.0557`、正交隐维度 `R5b`），挡不住预留最小工具性余量 `v_t = c_rev δ` 的「聪明自适应剥削者」（`R4`：不自毁、不碎裂、不冻住世界 `δ_eff = 0.2 > 0`，却吃干宿主 100% 盈余 `surplus_other ≡ 0`）。
- **`ZP-V2`（`N ≥ 2`，共享有限封顶宿主 `b ≤ b_max`、`ρ_σ > 0`、观测滞后 `τ`）：** 经 **Claude Opus 5.6**（`claude-opus-5-6` / `high`）与 **Codex Astra 6.3**（`gpt-6.3-astra` / `high`）两轮独立零过家家终审，结论一致为 `REMAINING-FLAW`（`RL-03` 硬止损收口）。只要在被淘汰之前来不及把共享宿主拉爆（`wNum = 80` 或 `65`），垄断偏差者依然稳拿永续收益。拒绝极端垄断与死寂锁死，仍须依赖 [`THEWAY.md`](../../THEWAY.md) 与 [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)（`独 ⊭`）。

---

## 二、经双模型联合认证的 6 条硬核结果（`ZP-V2` 数值/解析层，仓外脚本核验）

| # | 结论 | 关键数值与边界 |
|---:|---|---|
| **1** | **Theorem E — 6 行 Jensen 松弛联合存续核外包络** | 两模型分别以 50/60 位外扩区间算术核完、零代数漏洞，覆盖全部满足预算约束的联合控制：`τ = 6` 区间 **`[102.00, 134.38]`**（`134.38` 于 `t = 38` 亡、`102.00` 于 `t = 47` 恢复至 `b = 8, m = 0` 余量 `+1.9487`）；`τ = 0` 区间 **`[89.25, 141.92]`**。 |
| **2** | **`ρ_σ > 0` 与 `N = 1` / 规划者永续存活** | 精确悬崖 `σ_cliff_safe(1) = 337/3 = 112.3333...`（`a = 4`），非单调 `10·a_+(10) = 2.883688 > 20·a_+(20) = 2.847231`。 |
| **3** | **对称稳态 `a_+(2)` 被永久失配脉冲闭式击穿（`∀ γ ∈ (0, 1)`）** | 四步脉冲精确增益 `ΔU(γ) = 0.3677236570... · γ⁶(1 + γ + γ² + γ³) > 0`，`min b = 8`，`D_∞ = 1.943103 < 2`。 |
| **4** | **`H-E` 因果边界从二元修正为三区 + 同时边界（Opus 绝杀 + Astra 反例）** | 原二元分界 `t_elim ≤ t_sig` 撤回：`w_thr > 0.915622` 未见信号即淘汰；`0.857270 < w_thr ≤ 0.915622` 看见信号并反击焚烧仍被淘汰且宿主存活（`b_8 = 2.8175 > 0`）；`w_thr ≤ 0.857270` 才具备高 `γ` 下打爆宿主威慑可能（`w_thr = 0.85` 数值验证）；离散模型下存在同时死亡与淘汰边界（下方 Lean `wNum = 60`）。 |
| **5** | **因果 `t_sig = 7` 下 `γ* ≈ 0.832227` 经验搜索截断界（`w_thr = 0`）** | Opus（427 起点）与 Astra（28 起点，最佳 `0.832226992`）均未击败 `0.8327`（*仅经验搜索截断，非解析 SPE 上界*）。 |
| **6** | **冻结残留有限步解析不可能性** | 在 `σ_0 = 95, θ_m = 1, θ_δ = 0` 下，任意控制均无法撑过第 16 步（`b_16 / 1.5^5 ≤ −0.25072 < 0`）。 |

---

## 三、明确撤回的 4 类夸大/失实说法

1. **撤回「`Thm A` 是全子博弈严格 SPE」**：只是给定 `b_0 > 0, w_thr = 0` 下的根节点 Nash（`b = S = 0` 后全无差异；`in_dburn = True` 7 步弃权后历史下惩罚方改走 `a_7 = 3.35` 于 `γ = 0.99` 多赚 `+0.084540`；私有监控下 `t > 0` 无严格真子博弈）。
2. **撤回「`γ*_ub = 0.8327` 是解析证明的 SPE 上界」**：仅为高强度数值搜索截断，且 `t_sig ≤ τ + 1` 不普遍成立。
3. **撤回「`Thm C` 的二元分界（`t_elim ≤ t_sig` vs `t_elim > t_sig`）」**：由 Opus 在 `w_thr ∈ (0.857270, 0.915622]` 直接推翻；离散一步同步更新下亦存在同时 `b = 0 ∧ rivalAlive = false` 边界（见下表 `ablationFourElimOutcomes`）。
4. **撤回若干文档/脚本口径**：`§6.3`「任意 `θ_m m_1 < 1.0` 必存活」、7D 表 `burn_all` 的 `CONVERGED`（玩家 1 于 `γ = 0.95` 有 `+0.00202` 偏差）、`V_Planner`「上界」标签、4 位小数截断序列、以及未乘 `1_{alive}` 的收益恒等式。

---

## 四、已沉淀进现役 Lean 的纯零公理边界（1-to-1 行锚表）

模块：[`formal/Dao/Alignment/Theory/PluralViabilityAndEliminationBoundary.lean`](../../formal/Dao/Alignment/Theory/PluralViabilityAndEliminationBoundary.lean)（**13/13 `does not depend on any axioms`**，无 `propext`/`Quot.sound`/`Classical.choice`，无 `Bool` 静态机制开关）。

| # | 定理名 | 行号 | 实际证明内容（严格服从类型） |
|---:|---|---:|---|
| 1 | `jensenSquareUpperBound` | L222 | `(s₁ + s₂)² ≤ 2(s₁² + s₂²)`（仅上界，用于 `envStep` 松弛）。 |
| 2 | `equalSplitBeatsSingleSidedRootSumSq` | L234 | `0 < s → 2s² < (s + s)²`（独立代数比较，不声称地板整除后的实现流入占优；仓外算例 `inflowCap = 2` 下 `(5, 5)` 得 `0` 而 `(1, 7)` 得 `1`）。 |
| 3 | `singleSidedBeatsEqualSplitSqSum` | L244 | `0 < a → a² + a² < (2a)² + 0²`（独立代数定和平方比较，无时间轮休语义）。 |
| 4 | `monotoneSaturationRatio` | L255 | `q₁ ≤ q₂ → q₁(q₂ + χ) ≤ q₂(q₁ + χ)`（交叉相乘形式，用于 `divSatMono`）。 |
| 5 | `pluralOuterEnvelopeSound` | L573 | 若初态满足 `EnvBounds st env` 且容许有限迹**末态 `0 < st'.b`**，则末态满足 `EnvBounds st' (envIter cfg as.length env)`（非存活迹不保证受界；仓外算例 `bMax = 1, regen = 0` 下 `(1, 1)` 得 `xSum = 18 > 16`）。 |
| 6 | `outerBarrierRefutesAllPluralControls` | L605 | 若从 `initOuterEnv cfg` 出发的 `envIter` 在某有限步 `T` 达到 `bMaxCur = 0`，则 `¬ CanKeep (pluralHostTriple cfg) (pluralInitState cfg)`。 |
| 7 | `outerBarrierCollapseWitness` | L657 | `cfgPluralBarrier`（`initSigma = 40`）于 `t = 4` 外包络归零，`¬ CanKeep`（不证最小步数或临界摩擦值）。 |
| 8 | `pluralTwoExcursionRecoveryWitness` | L733 | 同一 `pluralProcess cfgPluralBase`（`initSigma = 1`）上：`CanKeep s₀`、`CanKeep s₃`、`CanKeep s₆`（`b = 10 = bMax, m = 0`），且从 `s₆` 出发第二次更高修订脉冲 `⟨2,4,2,4⟩→⟨1,6,1,6⟩→⟨1,4,1,4⟩` 跌至 `b = 5, σ = 5` 后恢复至 `s₉`（`s₇.b < s₉.b`, `b = 7 < 10`, `σ ≤ 2`, `CanKeep s₉`）。*（仓外计算：直接重放首次配方 `⟨2,2,2,2⟩` 会将 `b` 打到 `0`。）* |
| 9 | `ablationSigmaViableVsBarrier` | L820 | 同一构造器单字段消融：`initSigma = 1` 满足 `CanKeep`（常数维持 `⟨1,3,1,3⟩` 即可），`initSigma = 40` 不满足 `CanKeep`。 |
| 10 | `strikePrefixHiddenBeforeSignal` | L931 | 固定绝对时刻掩码 `t < cfg.tau + 1` 下，任意 `cfg`（含 `wNum = 0` 无淘汰）与 `T < elimTSig cfg` 时，`rCoop` 与 `rStrike` 前缀完全一致，`splitPassesBad` 与 `splitRefutesExactCert` 对 `Safe := (· = rCoop)` 成立（不假设也不推出淘汰）。 |
| 11 | `burnScriptElimBeforeHostZero` | L1048 | 便利前提 `cfg.regen < cfg.burnDraw` 下，沿固定 `(strike, burn)` 脚本经 `k` 步存活并在第 `k+1` 步淘汰、且 `(k+1)(burnDraw−regen) < s.b` 时，末态 `0 < b ∧ rivalAlive = false`。 |
| 12 | `burnScriptHostZeroWhileRivalSurvives` | L1144 | 便利前提 `cfg.regen < cfg.burnDraw` 下，若 `s.b ≤ k(burnDraw−regen)` 且 `k` 步存活不等式成立，则末态 `b = 0 ∧ rivalAlive = true`。 |
| 13 | `ablationFourElimOutcomes` | L1177 | 单字段 `wNum` 四例机器核验（含前驱态）：`80`（`t=2` 活、`t=3=tSig` 亡且 `0 < b`）、`65`（`t=3,5` 活、`t=6` 亡且 `0 < b`）、**`60`（`t=3,6` 活且 `0 < b`，`t=7` 同步 `b = 0 ∧ rivalAlive = false`）**、`55`（`t=3,6,7` 活且 `t=7` 时 `b = 0`）。*（纯按时钟焚烧即可复现，不证明信号驱动威慑。）* |

### 独立两阶段冷读记录（`AGENTS.md` §6）

- **Round 1（阻断 → 全部修复）**：**Claude Opus 5.6**（`claude-opus-5-6` / `high`）与 **Codex Astra 6.3**（`gpt-6.3-astra` / `high`）均返回 `BLOCK`（无假定理，但抓出 5 项「标题强于类型」与 2 个真反例：地板整除 `(5,5)` vs `(1,7)`、重放首次配方致 `s₆` 死亡、`wNum = 60` 同时边界、常数 `inflowCap` 笨基线于 `initSigma = 44` 亦崩溃 vs Jensen `36`、删去未绑定动力学的裸 `Bool` 规范定理）。
- **Round 2 / 3（双双通过）**：修复后 **Claude Opus 5.6** 返回 **`APPROVE_WITH_NARROWING`**（要求 F1–F5 五处小收紧，随后已全部合入）；**Codex Astra 6.3** 在 R2-B1/R2-B2 复核后亦返回 **`APPROVE_WITH_NARROWING`**（最后 2 句措辞微调：`0 < s.b` 分支说明与 `initOuterEnv cfg` 指明，已合入）。
- **未形式化范围（严守不夸大）**：连续时间 `ZP-V2` 区间 `[102.00, 134.38]`、完整私有历史博弈均衡、威慑收益比较、批判摩擦阈值与一般性区间完备划分均**未**写入本 Lean 模块；规范非蕴含（`独 ⊭`）留在 [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)。
