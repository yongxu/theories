# 压缩、信号—解码器对偶与通信架构的涌现：形式边界、演化可达性与架构同构

> **状态（2026-12-23 · Stage 1 + Stage 2 完成）：** 整合分支 `feat/signal-channel-emergence-1223`（基线 `main` = `8178c35bf459e5c4290abc46737fcad1bbb22b0c`；审计后模拟器提交 `467f75d341`/`7ff444e500` ← `e77ae36b19`/`63b5fa0f3b`；预注册冻结提交 `7b2ea59e54d6b210a53fae686801c994b2159995`，`FREEZE-SPEC.json` SHA-256 = `1a9483642c573602a6732edc0dce416cb41814be733b4183d70eb1364edde95d`；单次结果提交 `50e0ffb7c7b05c23b5a1cca42059433006fd0828`；Core 实编核验落地 `3c064d1d7d` ← `edbbb04143`；Analysis 实编核验落地 `4c8fc52e62` ← `4d728284c8edce7c0bdb47c85c281d53a287b571`）。
> **标签说明：** `[Model-Proved 0-ax]` = Lean 4 严格零公理（`#[]`，全量无过滤 `Lean.collectAxioms` 核验）；`[Model-Proved Mathlib]` = 标准三公理 `[propext, Classical.choice, Quot.sound]` 且零 `sorryAx`（全量无过滤核验）；`[Author-Built Synthetic]` = 作者自建纯标准库合成模拟（**不构成**外部生物学、演化或硅片现实的实证验证）；`[FACT]` = 已确立生物物理/体系结构常识或文献摘要；`[MEMORY-UNVERIFIED]` = 依赖模型记忆、进入定稿前须回查原始论文的文献细节；`[OPEN]` = 尚未解决的经验/理论问题。
> **认识边界：** 有限日志永不认证一般真实世界（`验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS`）；给定动力学或能量预算下的最优解不蕴含应当采用哪套价值权重、谁的损失算失败或什么是「进步」（`独 ⊭` / `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）。

> [!NOTE]
> **Stage 2 Lean 实编与公理扫描核验回填（已完成 · 字节级一致落地）：**
> 两座扩展模块已以字节级一致方式落入 `feat/signal-channel-emergence-1223` 并接入桶文件（`formal/Dao/Core.lean`、`formal/Dao/Analysis.lean`）与自动同步索引（`sync_formal_docs.py --write`），未修改 `formal/layers.toml`、`formal/Dao/Core/Spine.lean`、`docs/LOOP.md` 或任何既有冻结清单：
> - **`core_formal_sha`**: `edbbb04143`（`swarm/core-formal` → 本分支 `3c064d1d7d`；`formal/Dao/Core/Communication/SignalDecoderDuality.lean`，`2204` 行，`65` 公开声明）
> - **`core_lakew_build_exit_status`**: `0`（`cd formal/core-isolated && ../lakew build Dao.Core.Communication.SignalDecoderDuality`，`Build completed successfully (15 jobs).`，`18s`，0 error）
> - **`core_axiom_sweep`**: `CHECKED_DECLS_ALL=362`, `NON_EMPTY_AXIOMS=0`（全量无过滤 `Lean.collectAxioms`，严格 `#[]`：零 `propext`/`Classical.choice`/`Quot.sound`/`funext`/`sorryAx`/`Lean.ofReduceBool`）
> - **`variational_math_sha`**: `4d728284c8edce7c0bdb47c85c281d53a287b571`（`swarm/variational-math` → 本分支 `4c8fc52e62`；`formal/Dao/Analysis/Decision/SignalStructureVariational.lean`，`2061` 行，`71` 公开类声明）
> - **`variational_lakew_build_exit_status`**: `0`（`cd formal && ./lakew build Dao.Analysis.Decision.SignalStructureVariational`，`Build completed successfully (3341 jobs).`，`110s`，0 error；根因修复：以 `abbrev SeqPath Z n := Fin n → Z` 替换递归 `instance instFintypeSeqPath` 消除类型类循环）
> - **`variational_axiom_sweep`**: `CHECKED_DECLS_ALL=180`, `PUBLIC_LIKE_DECLS=71`, `USED_AXIOMS=[Quot.sound, Classical.choice, propext]`, `DISALLOWED_COUNT=0`（零 `sorryAx`、零 `Lean.ofReduceBool`、零 `ANALYSIS_FORBIDDEN_DOMAIN_TERMS` 原始行命中）
> - **`barrel_wiring_and_check_architecture`**: 已接入 `formal/Dao/Core.lean` 与 `formal/Dao/Analysis.lean`，并运行 `sync_formal_docs.py --write` 与 `check_architecture.py`；**未在本机运行**全量 `./lakew build` / `./lakew test` / `Dao.Test.Axioms` 全仓门禁（按本机验证规模约定留待服务器发布前跑）。

---

## 一、第一性原理总论：压缩不是绝对最小值，信号—解码器对偶也不是守恒律

### 1.1 我们真正要问的问题

把「压缩」看作对结构或动力学最小表示时，不存在脱离用途与时间尺度的绝对最小值。若世界/历史为 $W$，任务或运行处境为 $\Theta$，真正起作用的目标区分为 $T = f(W, \Theta)$，在线消息为 $M$，解码器已有的构型或边信息为 $S$（或 $D$），则在可能用途族 $\mathcal F$ 下，最小精确表示是等价商集 $W / {\sim_{\mathcal F}}$，其中 $w \sim_{\mathcal F} w' \iff \forall \theta \in \mathcal F,\, f(w, \theta) = f(w', \theta)$。用途族越宽（$\mathcal F_1 \subseteq \mathcal F_2$），所需商集越细（${\sim_{\mathcal F_2}} \subseteq {\sim_{\mathcal F_1}}$），这与仓库既有的 [Continuation.lean](../../formal/Dao/Core/Kernel/Continuation.lean)、[InformationGap.lean](../../formal/Dao/Analysis/Decision/InformationGap.lean) 和 [DelayedQuestion.lean](../../formal/Dao/Analysis/Decision/DelayedQuestion.lean) 一脉相承。

因此，更准确的问题不是「如何把信号压到 1 bit」，而是：

> **哪些区分必须在线传递，哪些可以预先驻留在结构里，哪些可以通过交互事后重建，以及当处境变化时，什么条件允许重新分配它们？**

### 1.2 驳斥「无限制 1 bit + 复杂解码器 ≈ 常数」

早期直觉容易把「信号比特数 + 解码器复杂度 = 常数」误作守恒律，并把 1 bit 触发复杂行为浪漫化为「智能」。双路独立审阅（Opus 5.6 `#38` 与 Codex Astra `#46`）共同指出这一表述有根本漏洞：

1. **「解码器复杂度」混同了五种完全不同的量：**
   - $I(W; S)$：结构已掌握的关于*当前事件*的信息；
   - $I(\Theta; S)$：结构已掌握的关于*当前处境/规则*的信息；
   - $K(D \mid U)$：相对于特定参考机 $U$ 的描述长度（一块 1 TB 的随机查找表描述长度极大，却携带零处境信息）；
   - 电路规模、深度、存储与计算时间；
   - 系统生命周期内的构造、维护、切换能耗与物理代价。
   它们一般不能彼此替代；算法信息论只给出单侧不等式 $K(T \mid U) \le K(D \mid U) + K(M, S \mid D, U) + O(1)$。
2. **「1 bit」本身不蕴含认知：** 捕鼠夹也能解码 1 bit；它只需要预先固定的响应映射。若有共享时钟，1 个脉冲落在 $T$ 个时隙之一实际上携带 $\log_2 T$ bits（见 `onePulseManySlots`）。
3. **一次性密码本反例（`oneTimePadCountermodel`）：** 令 $Z$ 为均匀随机比特，$D$ 为独立随机密钥，$M = Z \oplus D$。此时 $I(Z; M) = 0$ 且 $I(Z; D) = 0$，但合起来完全确定 $Z$。因此正确的账本项是条件互信息 $I(Z; M \mid D)$，而不是边缘项 $I(W; M)$：
   $$
   \mathrm{loss} = H(Z) - I(Z; D) - I(Z; M \mid D) + \mathrm{misread}.
   $$
4. **精确查询容量定理（`queryCapacityIff`）直接证伪无限制 1-bit 假说：** 设 $W \in \{0,1\}^n$ 为 $n$ 个独立二值特征，查询目标为 $T = W_\Theta$。编码器在发信前获知取值数不超过 $B$ 的线索 $b(\Theta)$，发出 $m$-bit 在线消息；解码器拥有 $k$ 种可切换构型 $s(\Theta)$，计算能力**不受限**。精确方案存在当且仅当：
   $$
   n \le B \cdot \min(k, m).
   $$
   当 $B = 1$、$n = 64$ 时，即使解码器有 $k = 10^{12}$ 种构型，仍**至少需要 $m = 64$ bits** 在线消息；而当 $B = 64, k = 1$ 时，$m = 1$ bit 即可完成——但那只是把选择操作**提前搬运到发送端上游**，接收端甚至只需恒等解码器。
5. **阶梯不是强制演化序列：** 从二值触发到分级/时序、组合广播、空间隔离连线、再到全局调制，是**可用机制的分类**，不是单向宿命。细菌应激广播在无任何连线的情况下已经实现全局模式切换（Stage 4 不依赖 Stage 3）。

---

## 二、形式化定理地图与诚实适用边界（Stage 2 已单模块实编核验）

> **说明：** 以下两座扩展模块已按 `formal/layers.toml` 的 `extension` 规则完成 Phase 3 缺陷修复（`#64`、`#65`）并在各自隔离工作树通过单模块 `./lakew build` 与全量无过滤 `Lean.collectAxioms` 扫描（`#73`、`#84`），以字节级一致方式落入本分支并接入桶文件；未修改 `Dao.Core.Spine`、`layers.toml` 或 `Axioms.lean`。全量 `./lakew test` / `Dao.Test.Axioms` 全仓门禁留待服务器发布前运行。

### 2.1 Core 模块：[SignalDecoderDuality.lean](../../formal/Dao/Core/Communication/SignalDecoderDuality.lean)（`#[]` 零公理，`362/362`，`#73`）

| 主题 | 代表定理/构造 | 数学含义 | 诚实边界与收紧记录 |
| --- | --- | --- | --- |
| 信号—解码器基础桥与反模型 | `readerKnowsIff`、`senderKnowsIff`、`configurationCount`、`pickOneBit`、`disjointPairs`、`fiveCycleNeedsThree`、`onePulseManySlots`、`pairwiseIntersectingEmptyTriple` | 刻画发送端/接收端知情差异的 2×2 不对称性；5-环（$\omega=2, \chi=3$）证明团数不足以给出零错误色数；`pairwiseIntersectingEmptyTriple` 否定一般关系任务的两两相容充要性 | `readerKnowsIff`/`senderKnowsIff` 本质是柯里化与纤维化重述；`exactIffConflictFree` 仅限函数型目标（已删去不存在的 `hSelf` 注释引用）；`onePulseManySlots` 仅在共享时钟帧下成立 |
| 精确查询容量 | `queryCapacityIff` | 证明 $n \le B \cdot \min(k, m)$ 的充要性（无损，无 `Nat.mod` 截断作弊） | 假设解码端无侧信道且无时序编码 |
| 串行复用死线墙 | `natPowStrictMonoBase`、`parallelWiresBeatSerialDeadline`、`serialFramingTaxWall` | 要求 $2 \le k$，排除**所有**满足 $k^{pT} \le k^{T'}$ 的串行时长 $T'$ 及任何长度为 $T'$ 的 $k^{pT}$ 个可区分串行词 | 仅刻画离散帧与硬死线（`CutAt` 严格 `<`）；`serialFramingTaxWall` 明确采用尾随间隙约定 |
| 共享总线串扰 vs 空间隔离复用 | `broadcastModularSystem`、`broadcastReuseBreaksModularIsolation`；`localIsolatedSystem`、`localIsolatedMultiStepIsolated`、`wireVecOfList`、`spatialIsolationReusesTinyAlphabet` | 共享总线中两接收端均读取同一信号 `sys false s.1`，证明无法在单步输出 $(a, b)$（$a \neq b$）；空间隔离版本直接绑到 `Fin n` 载体与严格局部函数 `sys i (s i)`，证明跨所有步数 $t : \mathbb N$ 的多步写隔离，并用 2 符号 `[false, true]` 一步实现全部 $2^n$ 个联合策略 | P0-2 / P1-1 修复前曾存在「硬编码相邻位翻转」和「载体 `Idx` 与 `n` 脱钩」缺陷，现已修正（待实编核验） |
| 非单调可行前沿与失败壁 | `archLive`、`stageTransitionExpandsViableFrontier`、`crossedFrontierConcreteWitness`、`wiringUpkeepStarvesLeanNiche`、`specializedWireSeveringWall` | 以「储备存活 **且** `t0 + latency < deadline`」定义联合存活 `archLive`，给出具体非空见证（`archBroadcast = ⟨2,0,10,1,0⟩`, `archWired = ⟨2,4,1,5,0⟩`, `envLean = ⟨2,1,20⟩`, `envComplex = ⟨6,1,5⟩`）反驳任何总标量排序；`wiringUpkeepStarvesLeanNiche` 给出贫瘠生态位有限步饿死；`specializedWireSeveringWall` 直接从图断开 `¬ WriteReach G' (i,false) (i,true)` 导出 `FiberSplit` 与 `Response.conflict` | P0-1 修复前仅用储备函数导致 `cost(a)` 总序存在、交叉前提为空（触发 `DE-03/DE-06`）；P1-3 修复前常量读出未绑定到断边。现已绑定（待实编核验）；且成本关系本身仍是显式前提，非从微结构导出 |

### 2.2 Analysis 模块：[SignalStructureVariational.lean](../../formal/Dao/Analysis/Decision/SignalStructureVariational.lean)（Mathlib 三公理，`180/180`，`#84`）

| 主题 | 代表定理/构造 | 数学含义 | 诚实边界与适用范围 |
| --- | --- | --- | --- |
| 分裂阈值与自由能桥 | `splitFreeEnergy`、`splitFreeEnergySubEqSplitLoss`、`splitPaysIff`、`overheadBlocksSmallSplits` | 把对称分裂损失 `splitLoss` 直接等同于软分配自由能差 $F(+\varepsilon, -\varepsilon) - F(0)$；证明 $(\exists \varepsilon,\, \mathrm{splitLoss}(\varepsilon) < \mathrm{splitLoss}(0)) \iff 2\beta \operatorname{Var} > 1$；证明任何固定开销 $c_0 > 0$ 都会阻断所有小幅分裂（并配大幅分裂反例） | 仅刻画固定一维坐标上的对称分裂；**未解释新感官坐标本身从何而来** |
| 信息账本与固定参考错配 | `readerLossSplit`、`embeddedBound`、`independentDecoderBound`、`oneTimePadCountermodel`、`averageMisreadingConservation`、`fixedRefMismatchLaw`、`fixedRefGibbsGap`、`fixedRefPotentialGapBound`、`amortizedTaskFamilyRateSplit` | 把损失拆成 $H(Z)-I(Z;D)-I(Z;M\mid D)+\mathrm{misread}$；证明单次贝叶斯混合物下的平均误读等于 $I(\Theta; Z^n)$（`abbrev SeqPath Z n := Fin n → Z`）；用 `RateDistortion.rateSplit` 刻画固定参考错配与三项摊销 | **重要 `Real.log 0 = 0` 作用域说明：** `readerLossSplit`、`amortizedTaskFamilyRateSplit`、`xorCoupledObj` 在数学库的总化对数下作为代数恒等式成立，但解释为真实期望对数损失/KL 时必须满足显式绝对连续性（支持集）假设。`averageMisreadingConservation` 仅陈述贝叶斯预测遗憾与互信息相等，不越界宣称一般「结构 vs 惊讶」优化律 |
| 无用自洽均衡（XOR 反例） | `xorReaderAdmissible`、`xorCoupledObj`、`xorUselessEquilibrium` | 独立均匀 $W, \Theta$、$T = W \oplus \Theta$：双方输出均匀噪声 + 预测 $1/2$ 构成**逐坐标最优**均衡（$J = 1$ bit），但协同解为 $J = \lambda + \gamma$（$\lambda+\gamma<1$ 时严格更优） | 已按 P1 意见统一 `xorReaderAdmissible`（逐记录 `AbsCont`）域，消除「单边全支持 vs 协同狄拉克」的不对称比较 |
| 扩散 vs 定向传播与死线窗 | `diffTimeLtIff`、`dirTimeLtIff`、`deadlineWindowClassificationLt`、`diffVsDirTrichotomy` | 给出 $L^2/D$ 与 $L/v + \tau_0$ 的精确交叉长度与四类死线窗口分类 | 严格使用 `<` 以对齐 Core `CutAt` 与 Python 模拟器（保留闭窗口版本并显式区分） |
| 通道分裂容量上限（`#33` 精确限定） | `splitCap`、`marginalRate`、`netSplitCap`、`netSplitCapUniqueOpt`、`netSplitCapOptCeilingBounds`、`netSplitCapOptAntiCw` | 对 $d > 0$ 个**共享总功率 $P$ 的独立单位带宽并行信道**（每带噪声 $N_0$），容量 $(d/2)\log(1 + P/(dN_0))$ 严格凹增并趋于宽带上限 $P/(2N_0)$；只要存在每信道维护费 $c_w > 0$，存在唯一有限最优值 $d^* > 0$，且 $d^*$ 随 $c_w$ 严格递减 | **`#33` 单位带宽限定：** 若只是切分*固定总带宽 $W$*，$W \log_2(1 + P/(N_0 W))$ 严格守恒，**不存在**递减收益！此外 $d^* : \mathbb R$ 为连续松弛，可能 $< 1$，不能直接等同于整数 FDM 频带数 |

---

## 三、跨尺度生物涌现与非神经反例

本节综合 `bio-emergence` (`#32`)、Opus 5.6 (`#38`) 与 Codex Astra (`#46`)，严格区分 `[FACT]`、`[MEMORY-UNVERIFIED]` 与 `[OPEN]`。

1. **胞内阶段（在神经元出现之前就已有三大抗串扰原语）`[FACT]`：**
   - *膜区室化*（脂双层隔开 ER $\mathrm{Ca}^{2+}$ 库、线粒体、核区）；
   - *支架蛋白写隔离*（如酵母 MAPK 级联中的 Ste5，近似动态写隔离 `AirGapCut`，但仍有动态解离泄漏）；
   - *小分子第二信使复用*（$\mathrm{cAMP}$、$\mathrm{Ca}^{2+}$、$\mathrm{IP}_3$ 靠微域缓冲 `D_app ~ 1–5×10⁻¹¹ m²/s` 与时序振荡复用极小词表）以及 *组合转录因子增强子*。但实验也提示**替代解释**（Astra `#46`）：例如 Hannanta-anan & Chow (2016) 表明某些体系中 NFAT 对 $\mathrm{Ca}^{2+}$ 的**积分负荷**比对振荡频率本身更敏感（对比 Dolmetsch et al. 1998）。
2. **多细胞尺度危机与神经突触交叉长度 `[FACT]`：**
   - 自由小分子在水中 $D \sim 5\text{–}10 \times 10^{-10}\,\mathrm{m}^2/\mathrm{s}$；$t_{\mathrm{diff}} = L^2/D$ 在 `20 nm` 突触间隙只需 `0.4–4 μs`，在 `10 μm` 细胞内为 `0.1–1 s`，到 `1 mm` 已达 `17 min–2.8 h`，到 `1 m` 则是 `32–317 yr`（缓冲 $\mathrm{Ca}^{2+}$ 更慢）。
   - 然而纯扩散的真正对手不只是 $L/v$，还有体液对流（$L/u$）和触发波（$2\sqrt{D/\tau}$）；血液激素在很多场景足够快，缺的是**私密寻址**（Opus `#38`）。
   - 计入化学突触固有启动税 $\tau_0 \sim 0.5\text{–}2\,\mathrm{ms}$ 后，精确交叉长度 $L_{\mathrm{cross}} \approx \sqrt{D\tau_0} \sim 0.2\text{–}1.4\,\mu\mathrm{m}$（3D RMS $\sim 0.55\text{–}3.5\,\mu\mathrm{m}$）：突触在微米以下**输给自由扩散**，在多细胞尺度压倒扩散。
3. **「约 10 种神经递质 + 上亿根连线」的精确限定：**
   - 脊椎动物大脑确实在约 $10^{14}\text{–}10^{15}$ 个突触上大量复用约十种经典小分子递质，以空间位置承担寻址（`AirGapCut` 近似），同时慢扩散神经调质（DA/5-HT/NE/ACh）提供低维全局模式切换。
   - **必须修正的过简说法：** 除了经典小分子，还存在约 `100+` 种调节性神经肽、共递质、受体亚型和电突触；受体本身承担大量解码负担；而且突触并非气密隔离（谷氨酸/GABA 溢流与容积传输仍会破坏切割）。
   - **VC / Sauer–Shelah 寻址墙（Opus `#38`）：** 在三维空间中单个点源的阈值响应球最多打碎 4 个点，一次脉冲至多寻址 $\sum_{i\le 4}\binom{N}{i}$ 个子集（约 $4\log_2 N$ bits）。要对 $N=10^6$ 个细胞寻址任意子集，无私有连线时需至少 `13,309` 个「物种-时隙」；有私有连线时 1 种递质、1 个时隙即可。**注意** `[FACT]` 仓库的 `SignalDimension.lean`（$m \le \dim V + 1$）显式排除了并发路由，**不能**拿来推导出「3D 空间最多 4 条信道」或 Rent 律！
4. **必须保留的非神经自然反例（破除「神经元 = 必然终点」神话）：**

   | 类群 / 系统 | 关键机制与证据状态 | 为何挑战「运动必有神经 / 无神经即慢」 |
   | --- | --- | --- |
   | **高等植物** | 固着、模块化冗余；极性生长素运输慢，但伤后 $\mathrm{Ca}^{2+}$ 波约 2 分钟可传至远叶 `[FACT]`（出处摘要待核全文） | 多数植物缺神经并非因为「不会快传」，而是因为生长/响应慢（不卡 `t_comm`）且局部不需要高度异质的独立指令 |
   | **捕蝇草 / 含羞草** | 植物内部拥有快速动作电位与快速捕虫/闭合运动 `[MEMORY-UNVERIFIED]` | 同一植物谱系内的对比最有说服力：一旦执行器变快且死线变短，电传播便出现 |
   | **真菌** | 菌丝管网传导物质与大范围信号，亦有慢电脉冲报道 `[FACT]/[OPEN]` | 分布式固着觅食不需要突触；电脉冲承载多少通信信息仍开放 |
   | **海绵（多孔动物）** | 无神经元、无突触；玻璃海绵通过合胞体以约 `0.26 cm/s` 传动作电位令全身体停泵 `[FACT]`（摘要） | 证明存在「无寻址的全局快速停机传播」——契合「全身同一指令、无须私有连线」的预测 |
   | **扁盘动物（*Trichoplax*）** | 无神经元/肌肉，依靠约 `14` 类肽能细胞做容积信号协同 `[FACT]`（Najle et al. 2023） | 小体长（`~1 mm`）与慢滑动使肽类扩散足以满足死线 |
   | **多头绒泡菌（*Physarum*）** | 巨型多核合胞体，蠕动流与 $\mathrm{Ca}^{2+}$/电振荡耦合，管径强化记录食物位置 `[FACT]` | 无离散神经元仍能完成路径优化与分布式记忆 |
   | **栉水母（Ctenophora）** | Burkhardt et al. 2023 (*Science*) 报道其上皮下神经网呈物理连续**合胞体**，突破卡哈尔离散神经元学说 `[FACT]/[OPEN]` | **系统发育警告（Astra `#46`）：** 染色体连锁证据支持栉水母为姊妹群，而 2025 年 *Science* 某篇支持「海绵姊妹群」的论文已被**撤稿（`PMID 41232001`）** `[FACT-CAVEAT，待核撤稿公告全文]`。因此神经元究竟是「独立起源两次」还是「一次起源 + 海绵丢失」仍属 `[OPEN]`，而 $n \approx 1\text{–}2$ 的起源次数使祖先混杂难以剔除 |

> **文献诚实声明（`[MEMORY-UNVERIFIED]`）：** 上述捕蝇草与含羞草动作电位细节、细菌双组分信号数量、涡虫再生细节、盲眼洞穴鱼/海鞘幼体脑重吸收、中性谷底穿越速率 $\sim N\mu_1\sqrt{\mu_2}$ 及计噪精度标度，在 Opus `#38` 与 Bio `#32` 中明确标注为来自记忆或检索摘要，**在用作正式论文引用前必须回查一手文献原文**。

---

## 四、计算机体系结构 / NoC 同构及其精确失效点

| 计算机体系结构概念 | 生物信号对应 | 真正共有的数学结构 | 同构精确失效的地方 |
| --- | --- | --- | --- |
| 共享总线（Bus） | 扩散化学广播 | 公共介质、争用、无意接收 | **化学反应会变换消息与接收者** |
| TDM（时分复用） | 脉冲序列/节律 | 可分辨时间槽 | **细胞没有全局共享时钟槽边界** |
| FDM（频分复用） | 振荡模式分离 | 响应谱分离 | **非线性生化反应会混频** |
| CDMA（码分复用） | 组合配体签名 | 相关/响应向量分离 | **配体混合是非线性的，不构成正交码** |
| 存储映射寻址 | 受体空间局域化 | 位置提供边信息 | **形态发生素场通常没有离散地址** |
| 点对点连线 / CMOS 中继器 | 轴突 / 郎飞氏结 | $L^2/D_{\mathrm{RC}}$ 到 $L/v_{\mathrm{eff}}$ 的线性化交叉（`~4.83 ℓ*` 纯 Elmore 交点） | **生物连线靠消耗自身传递的信号动态生长与维护；闲置膜持续耗 ATP** |
| NoC / 交换网络 | 分布式中继网 | 跳数、拥塞、扇出、3D Rent 体积墙（$p > (D-1)/D$） | **突触转换状态而非转发带包头的分组** |
| 共享控制平面（SDN/DVFS） | 神经调质 / 内分泌 | 低维全局重配置 | **生物控制介质本身就是被调节生理系统的一部分** |
| 存储程序 / ISA | 神经可塑性 / 模式寄存器 | 同一物理基底实现多种映射 | **生物没有固定的指令集架构（ISA）与取指—译码—执行周期** |

两项贯穿全场的硬区分：
1. **传输指标 ≠ 功能指标（Transport vs Functional / `delivery_metrics`）：** 在 `sim_noc_routing.py` 的 Phase 3 修复（P1-12）中，我们特意把原本误称 `functional_metrics` 的字典改名为 `delivery_metrics`，与 `transport_metrics` 分离——因为「按时送达比特数」依然只是**递送指标**，不等于下游接收端做出了正确决策（正如 Stage B 修复前「静默无通信基因组」靠偏置捷径即可在任务得分上拿到 `0.993` 而命中率为 `0`！）。
2. **不存在普遍标量总分：** 没有跨处境通用的 `archCost`；哪个架构赢取决于体长、死线、需求熵、能量预算、体积上限与切换频率构成的**多维可行前沿**。

---

## 五、双 CLI 对抗审阅归属与冻结前修复的 14 项 P0 缺陷

本轮工作严格执行「独立只读对抗审阅 → 修复 → 冻结 → 单次实跑」流程，未跳过任何红牌检查：

- **方案咨询（Phase 1）：**
  - **Claude Opus 5.6（`claude-opus-5-6`，`--effort high --permission-mode plan`）**（`#38`，exit `0`，9m41s）：提出 `splitPaysIff`、`overheadBlocksSmallSplits`、VC/Sauer–Shelah 寻址墙、`Stage A` 利润 vs 可达性先行实验及 7 条框架纠偏。
  - **Codex Astra（`gpt-6.3-astra`，`high` read-only）**（`#46`，exit `0`，22m27s）：提出 `queryCapacityIff`、联合变分原理与 XOR 无用自洽均衡、5 种解码器复杂度拆解、17 项强制对照、`PMID 41232001` 撤稿警示与 `Real.log 0 = 0` 陷阱。
- **对抗审计（Phase 3，`#62`）：** 两路独立只读 CLI（**Claude Opus 5.6**，exit `0`，12m9s；**Codex Astra**，exit `0`，8m19s）一致判 **`HOLD FREEZE` on all 5 files**，共去重检出 **14 项 P0 缺陷**，全部在冻结前修复完毕：
  1. `[C]` 交叉环境排序阻塞前提为空（仅依赖储备代价，存在总序）→ 改用联合 `archLive`（储备 + 截止期）并给出具体见证。
  2. `[C]` `spatialIsolationReusesTinyAlphabet` 词表计数与载体/多步隔离脱钩 → 绑到 `Fin n` 与 `localIsolatedMultiStepIsolated`。
  3. `[V]` `SignalStructureVariational.lean` 多处未编译 API/参数序/重写阻塞（`bayesRecoverJointIdentity` 反序、`DerivHyp` 导入、`HasDerivAt.fun_sum`、`StrictAntiOn.strictConcaveOn_of_deriv`、`rw [hSlope]` 等）→ 已修复，待 Stage 2 实编核验。
  4. `[E]` Stage B 稳态任务无需通信，`cell_bias` 静默基因组得分 `0.993` 反超三线基因组 → 改为正负均衡正交激励（静默得分精确 `0.50`）。
  5. `[E]` 调质读取隐藏 `task.context` 神谕（`DE-37/DE-38`）→ 移除神谕分支，改为传感器细胞接收 `env_mod_cue` 并按真实 $d^2/D_{\mathrm{mod}}$ 扩散衰减。
  6. `[E]` 连线绕过受体亲和力且免除串扰惩罚 → 连线与广播统一适用 `_receptor_affinity` 与对称串扰记账。
  7. `[E]` Stage A 「涌现」仅看分离不看净损失，且 `p_dup > p_del` 致洗牌零对照「涌现率」达 `0.83` 反超选择组 → 要求净损失（含 `c0`）低于单信道池化损失，对齐 `p_dup == p_del`。
  8. `[E]` `dup_jitter=0` 仅在 `K=1` 中性，`K≥2` 会偏移均匀先验 → 引入显式先验质量对半分裂，对任意 `K≥1` 严格中性。
  9. `[N]` 「虫洞」mesh 实为存储转发（每跳重算序列化）→ 改为头推进 + 一次序列化，并扩大 flit 至 72 bits。
  10. `[N]` 反转套件从不反转（mesh 0/6 胜）→ 新增饱和并发局部突发场景 `mesh_wins_high_load`。
  11. `[N]` TDM 丢掉 `rr_wait` 导致单线传输重叠 → 修正 `serial_free_at = t_start + slot_dur`。
  12. `[N]` 暗硅节流按 `round(frac * N)` 放行买不起的消息 → 改为逐消息顺序能耗准入。
  13. `[N]` 中继器漏电不计费、重配置只改标签不改流量、FDM 评估期离线作弊选 `k_ch` → 统一 `_eval_wire_path`、真实置换切换（计 `0→1→0`）、保留集校准 `k_ch`。
  14. `[T]` 单元测试反神谕检查仅查字面标签且能耗检验循环自证 → 改为行为不变性检验、独立单链手算账本与严格等能检验。

---

## 六、单次冻结合成实验结果（`author-built-synthetic`，逐字如实报告）

- **总计：** **`12 / 13 PASS`，`1 DEFEAT`（`NC-H2`）**；耗时 `190.44s`；零事后调参；`freeze.py verify` 与 `13/13` 单元测试全部通过（详见 [RESULTS.md](../../empirical/synthetic/signal-channel-emergence-v1/RESULTS.md) 与 [RESULTS.json](../../empirical/synthetic/signal-channel-emergence-v1/RESULTS.json)）。
- **再次声明：** 全部数据标签为 **`author-built-synthetic`**，严守 `NEVER_CERTIFIED_BY_FINITE_LOGS` 与 `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`。

### 6.1 假设判定总表（Verbatim）

| ID | 判定 | 说明 |
| --- | --- | --- |
| `SA-H1` | **PASS** | $2\beta\operatorname{Var}=1$ 精确临界边界（$\beta_{\mathrm{crit}}=1.25$，全部 $\varepsilon>0$ 损失 $>0$）与 $c_0=0.05$ 山谷壁垒（$\varepsilon=0.02 \to +0.0491$；$\varepsilon=0.50 \to -0.1319$） |
| `SA-H2` | **PASS** | $K=1,2,3$ 不等先验权重复制均严格位于中性鞍点（误差 $\le 5.12 \times 10^{-17}$） |
| `SA-H3` | **PASS** | `(180, 0.005)` 处 `delta_emergence_vs_null = +1.00`，且全部 9 个洗牌零对照格 `emergence_rate == 0.00` |
| `SA-H4` | **PASS** | `c0=0.005` 时 `Ne=180 (1.00) > Ne=16 (0.60)`。**诚实注记：** 全部 9 格 `deterministically_profitable` 均为 `yes`（`unprofitable_count = 0`），因此第二个合取项为空真通过；但 `c0=0.080` 处 `Ne=16, 60` 为 `0.00` 而 `Ne=180` 为 `0.40`，仍清晰呈现**固定收益下的有限种群可达性分离** |
| `SB-H1` | **PASS** | 静默 `bias_only` 基因组在全部 7 个生态位得分精确为 `0.500`、`hit_rate = 0.0` |
| `SB-H2` | **PASS** | 仅交换 `hidden_label` 输出字典完全相等；缩短 `mod_deadline = 0.01` 破坏调质效应 |
| `SB-H3` | **PASS** | 内生生态分离（`large_motile_animal`: `1.00` wire, `0.667` score；`starvation_crash`: `0.00` wire；`large_sessile_plant`: `3.67` BC vs `0.00` wire；`unicellular_micro`: `0.00` wire） |
| `SB-H4` | **PASS** | 全部 **11 项强制对照**均通过证伪判据（见下表） |
| `NC-H1` | **PASS** | 全部 7 个反转场景子判据通过（含 `mesh_wins_high_load` 与 `global_broadcast`） |
| **`NC-H2`** | **`DEFEAT`** | **如实记录败绩：** `metrics_split_ok = true`、`dark_silicon_ok = true`，但 **`ledger_ok = false`**（原因见 §6.4 精确诊断） |
| `NC-H3` | **PASS** | 严格 `<` `CutAt` 三点边界 `(t_arr+ε, t_arr, t_arr-ε) → (64, 0, 0)`；TDM 双并发消息无重叠（单 `6.75 ns`，双 `10.10 ns`，差值等于 `0.5 × 6.70 ns`） |
| `NC-H4` | **PASS** | 保留集校准 FDM `k_ch = 2`（`1 < 2 < 16`，`fdm_k_source = calibrated_held_out`，hits `0.062`，bpj `7.827e+10`） |
| `NC-H5` | **PASS** | 析因 `3×3×2` 网格（`seed=73000, n=18`）：多数类 `0.667`、仅节点数 `0.000`、联合 `(熵, 死线)` `1.000` |

### 6.2 Stage A 关键数据（`base_seed=71000`, `n_replicates=5`, `s_scale=2.0`, `pooled_1ch_loss=0.4000`）

| `N_e` | `c0` | `N_e·s·c0` | 变异供给 `N_e·p_dup` | 选择组涌现率 | 洗牌零对照 | `delta` | 平均通道数 | 平均分离度 | 平均净损失 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 0.005 | 0.16 | 0.48 | 0.60 | 0.00 | +0.60 | 2.42 | 0.340 | 0.4048 |
| 16 | 0.030 | 0.96 | 0.48 | 0.20 | 0.00 | +0.20 | 1.77 | 0.199 | 0.4666 |
| 16 | 0.080 | 2.56 | 0.48 | 0.00 | 0.00 | +0.00 | 1.10 | 0.001 | 0.4444 |
| 60 | 0.005 | 0.60 | 1.80 | 0.80 | 0.00 | +0.80 | 2.61 | 0.663 | 0.3408 |
| 60 | 0.030 | 3.60 | 1.80 | 0.20 | 0.00 | +0.20 | 1.51 | 0.182 | 0.4351 |
| 60 | 0.080 | 9.60 | 1.80 | 0.00 | 0.00 | +0.00 | 1.22 | 0.013 | 0.4597 |
| 180 | 0.005 | 1.80 | 5.40 | 1.00 | 0.00 | +1.00 | 3.13 | 0.919 | 0.2839 |
| 180 | 0.030 | 10.80 | 5.40 | 0.60 | 0.00 | +0.60 | 1.83 | 0.632 | 0.3849 |
| 180 | 0.080 | 28.80 | 5.40 | 0.40 | 0.00 | +0.40 | 1.53 | 0.428 | 0.4275 |

### 6.3 Stage B 7 生态位与 11 项对照关键结果

- **7 生态位均值（3 保留种子，`base_seed=72000`）：** 见 [RESULTS.md](../../empirical/synthetic/signal-channel-emergence-v1/RESULTS.md) §Stage B。特别值得注意的**真实非理想现象**：
  - `nonstationary_motile` 虽演化出高调质发射（均值 `0.50`）和 `wired_plus_modulator` 标签（1/3），但 60 代内仍有 2/3 重复停在 `minimal_baseline`，均值任务分仅 `0.555`（**可达性瓶颈的写照**，未强行拉高代数刷分！）。
  - `control_uniform_demand` 的均匀广播探针串扰确实为 `0.000`（PASS），但其**演化运行**仍选出 `1 wire, 0 BC`——因为在 `large_motile_animal` 的短死线（`0.55`）下，扩散耗时 `10.4` 必然超时，说明**短死线本身**就足以驱使定向传播。
- **11 项对照关键数值：**
  - `control_no_comm`：`task_score_drop = 0.5000`；`control_constant_broadcast`：`task_score = 0.5000`；
  - `control_fixed_decoder`：`fitness = 0.6037 < 0.6526`（动物均值）；`control_shuffled_fitness`：`pop_fit = 0.4659 < 0.6191`；
  - `control_randomized_timing`：`task_score_drop = 0.2161`，命中率降至 `0.5677`；
  - `control_rewired_axons`：`endpoints_changed = true`，`task_score_drop = 0.3333`（`delta_e_total = -0.3215`）；
  - `control_equal_energy_broadcast`：`budget_residual = 0.0`（精确零残差！），原线得分 `1.000` vs 等能广播 `0.500`；
  - `control_slow_actuator`：`hit_rate = 0.0`，`task_score = 0.5000`；
  - `control_runaway_excitation`（8×）：`energy_spike = +7.875`，`starved = 1.0`，`fitness_drop = 0.4742`；
  - `control_modulator_capture`（spoof `1.0`）：`task_score_drop = 0.4993`。

### 6.4 NoC 路由反转结果与 `NC-H2` 败绩诊断（Verbatim）

- **7 反转场景 `pick_winner` 与核心比值：**
  - `small_n_short_wire`：赢家 **`bus`**（`1.73 ns`, `1.08e+13 bpj` vs `noc_mesh` `1.96 ns`, `2.10e+11 bpj`）；
  - `global_broadcast`：子判据 **PASS**（`bus` `8.41e+12 bpj` 优于 `noc_mesh` `1.10e+12 bpj` 达 **7.67×**，延迟 `1.76 ns` vs `7.96 ns`，命中均 `1.000`）；**诚实注记：** `pick_winner` 实际为 **`fdm`**（`1.58e+13 bpj`）；
  - `sparse_starvation`（`e_budget = 2e-10 J`）：赢家 **`tdm`**（`1.43e+12 bpj`, `hit=1.000`, `e_total=8.97e-11`；`bus` `8.45e+11`；`fdm`/`noc_mesh`/`noc_ctrl` 均 `hit=0.000`, `throttled=1.000`）；
  - `mesh_wins_high_load`：赢家 **`noc_mesh`**（`hit=1.000`, `9.74e+12 bpj` vs `bus` `hit=0.156`, `tdm` `hit=0.062`, `fdm` `hit=0.000`）；
  - `high_rent_congestion`：赢家 **`bus`**；紧 `v_max` 使 `noc_mesh` 膨胀 `2.0×`、命中率从 `0.9375` 暴跌至 `0.125`；
  - `cheating_physics_null`：赢家 **`fdm`**（全部 5 臂 `e_static = e_tap = 0`, `inflation = 1.0`）；
  - `nonstationary_reconfig`：子判据 **PASS**（`noc_ctrl` 重配置延迟 `3.14e-10 s` / 能耗 `1.20e-11 J` vs `noc_mesh` `1.35e-09 s` / `2.14e-10 J`）；**诚实注记：** 总赢家仍为 **`fdm`**（`1.12e+12 bpj`）。
- **`NC-H2` 精确败因（不篡改冻结结果）：** 在 `sparse_starvation`（`e_budget = 2.0×10⁻¹⁰ J`）下，逐消息准入**正确**拒绝了所有动态消息（`throttled = 1.0`, `on_time_bits = 0`），且六项分量之和严格等于 `e_total`；然而 `fdm`（静态漏电 `5.0×10⁻¹⁰ J`）以及 `noc_mesh`/`noc_ctrl`（静态漏电 `1.6×10⁻⁸ J`）的**固定静态功耗本身就已超过总预算 `e_budget`**。预注册检查脚本 `run_all.py` 把「`e_total <= e_budget`」一并写入了 `ledger_ok`（未区分「静态超预算停机」与「动态超发」），因此严格判为 **`DEFEAT`**。这一败绩反而暴露了暗硅分析中一个真实的物理区分：**即使零消息发送，静态漏电仍可能单独击穿能量预算**。

---

## 七、诚实总判：这些跃迁推进了「生生不息」吗？

**答案是：否（不自动推进）。**

增加通道数、连线或全局调质，首先只扩大了**可描述构型空间**。按 `独 ⊭`（律义之界，见 [Boundaries.lean](../../formal/Dao/Core/Kernel/Boundaries.lean)）与 [THEWAY.md](../../THEWAY.md)，动力学和能量账本绝不蕴含「应该保留谁、谁的代价不算数」。一次结构跃迁只有在**同一能量与时间预算下**同时满足以下检验，才可能谈得上拓展了共同的未来可能性：

1. **五类具体失败构造（不得被复杂度叙事掩盖）：**
   - *代谢饿死*（`wiringUpkeepStarvesLeanNiche` / `starvation_crash`）：站立功耗超过平均收益，简化/退化（如盲眼洞穴鱼、海鞘退化）反而更能存活；
   - *再生丧失*：终末分化或瓶颈断线（`specializedWireSeveringWall`）在受扰时失去修复路径（需区分细胞替换与轴突再生）；
   - *作弊者 / 癌症*（`believableIff`）：放弃公共信号成本的局部克隆短期增殖，拖垮整体；
   - *失控兴奋 / 癫痫*（`control_runaway_excitation`）：高增益正反馈放大耗能并饱和信息容量（`starved = 1.0`, `fitness_drop = 0.4742`）；
   - *调质俘获 / Goodhart*（`control_modulator_capture` + `writeClosureMono`）：单一全局广播枢纽成为高杠杆攻击面，一次欺骗即可劫持全部下游模式（`task_score_drop = 0.4993`）。
2. **仍敞开的核心缺口：**
   - **新坐标生成仍未解：** `splitPaysIff` 假设编码器已有可分裂的连续坐标空间；新感官维度与新概念最初从何生成仍属 `[OPEN]`（对齐 `Q14` 正半边）。
   - **外部真实数据检验仍缺位：** 本次实验全部是 `author-built-synthetic`（`external_empirical_validation = false`）。真正面向外部的检验方向包括：预注册需求测度后分析 *C. elegans* 多层连接组（单胺容积层 vs 有线突触层的目标需求共享度），以及用独立外部 NoC 模拟器（如 BookSim 2）复核硬件反转边界。
   - **Stage 2 单模块 Lean 核验已完成，全仓门禁待服务器发布前跑：** `SignalDecoderDuality.lean`（`#[]`, `362/362`）与 `SignalStructureVariational.lean`（Mathlib 3-ax, `180/180`）均已通过隔离单模块 `./lakew build`、全量无过滤 `Lean.collectAxioms` 扫描并接入桶文件；全量 `./lakew build && ./lakew test`、`Dao.Test.Axioms` 全仓门禁与 `cutover_verify.py --with-lean --with-cargo` 留待整体发布前在服务器上运行。
