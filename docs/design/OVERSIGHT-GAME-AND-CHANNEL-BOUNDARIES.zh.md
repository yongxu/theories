# 广义生存博弈中的内生安全税、混合审计与双通道核查边界（Stage-2 定稿导读，含 Stage-3 集成勘误）

> **人类思想论断**：当子系统虽物理上隶属于共享宿主/共同体 $R_t$，却在动力学上以「自我边界」$\lambda_i \in [0, 1]$ 将宿主视作外部性，并同时面对相对扩张压力 $w_i$、有效视野 $r_i$ 与严格为正的安全税 $F^*$ 时，真正决定能否避免系统崩溃的往往不是「有没有罚款」，而是**谁在何时还有执行能力、谁能看见什么通道、以及被发现是否改变后续博弈**。商业领域的利润、质押托管与延期兑付只是预设了强外部执法者的域特化特例；在无政府/主权/生物等缺少上位执法者的处境（$P_{\max} = 0, B_K = 0$）下，外部契约杠杆整体失效。同时，**「把自我边界 $\lambda_i$ 划在多远、优先当前存续还是长期共生、谁有权施加强制耦合」属于价值取舍，动力学方程本身推不出答案（`独 ⊭`，见 [`THEWAY.md`](../../THEWAY.md) 与 [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)）。**

> **机器可核验边界**：本文对应的 Lean 4 模块 [`OversightGameBoundaries.lean`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)（Stage-2 提交 `9e429385fb` + Stage-3 追加 4 项相关有偏离散引理；纯 `Init`、依赖 `Dao.Core.Kernel.Arithmetic`、交叉相乘 `Nat`/`Int`、零 `Bool` 机制开关、无 `Mathlib` / `Std.Rat` / `Real.exp` / `Real.log`）核验 Stage-2 的 **8 条核心有限代数/博弈见证定理及 2 条配套公开定理**与 Stage-3 的 **1 项定义 + 3 条相关有偏离散引理（另含 1 项折叠辅助定义 `k2CorrBiasedFold`）**（完整声明名与「仅证 / 不证」对照见[第七节](#seven-machine-boundaries)与[第九节](#nine-stage3)）。凡涉及 `exp`、`log`、高斯分布与分位数、Neyman–Pearson–Jensen 不等式、Bonferroni 并集界、Lambert-W 函数、连续 ROC、连续变分/Itô–Riemann 积分及 `q = 2` 的 `H-rel` 数值实现，均**未在 Lean 中形式化**，一律标注为 `[分析未形式化]` 或 `[数值核验]`。

> **实证边界（Stage-3 更新）**：Stage-2 时正面干预记录为 `0`；**Stage-3 新增两项预注册 `external-world` 检验，结果均为 `MIXED`**：[`AGENTGUARD-DUALCHANNEL-V1`](../../empirical/agents/agentguard-dualchannel-v1/RESULTS.md)（E1，`K1=PASS, K2=FAIL, K3_vs_A=PASS, K3_vs_B=PASS`；与诊断 `ArmA2_StepLog_PathAware` 打平）与 [`COMMONS-OVERSIGHT-V1`](../../empirical/human/commons-oversight-v1/RESULTS.md)（E2，`G0=PASS, H1a=PASS, H1b=DEFEATED, H2=PASS`，含总惩罚量混杂 `rho = -251/340` 及 `renewable_cpr_subleg = SUPPLY_LIMITED`）。本文中癌症、核威慑与前沿 AI 生态全部参数表仍为概念性玩具示例（`[非实证]`），不构成现实世界标定或政策预测；有限观察前缀亦不能排除后续分支分歧（`验 ⊭`，见 [`FiniteLog.lean`](../../formal/Dao/Core/Kernel/FiniteLog.lean)）。本文同步记录 Stage-2 与 Stage-3 交叉模型裁判的**全部已证伪条目、脚本缺陷与撤回结论**，不将有缺陷的检验脚本标为通过证据。

> **本体定位与适用域收窄（2026-12-28 勘正）**：本文及其对应的 [`OversightGameBoundaries.lean`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)（以及同类博弈模块 [`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)、[`NPlayerDynamicAnarchy.lean`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean)、[`ParametricSharedReservePhase.lean`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean)、[`CorrelatedAuditCapture.lean`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)）刻画的是**「局部操作边界已经硬化、竞争压扁为一维标量、感知外包为成本 `c` 与显式结算」的退化特例（硬化博弈相）**，而非世界的底层本体框架。仓库无玩家、无罚款、无商业原语的关系底座在 [`Dao.Core.Kernel.Unfolding`](../../formal/Dao/Core/Kernel/Unfolding.lean) + `Dao.Core.SelfKeeping`（[`MutualMaking`](../../formal/Dao/Core/SelfKeeping/MutualMaking.lean)、[`Upkeep`](../../formal/Dao/Core/SelfKeeping/Upkeep.lean)、[`Renewal`](../../formal/Dao/Core/SelfKeeping/Renewal.lean)、[`RunningDown`](../../formal/Dao/Core/SelfKeeping/RunningDown.lean)、[`ComingBack`](../../formal/Dao/Core/SelfKeeping/ComingBack.lean)、[`CapacityAndConversion`](../../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean)）+ [`CoupledEndogenousRevision`](../../formal/Dao/Core/Structure/CoupledEndogenousRevision.lean) + [`MutualNourishment`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean)。详见文末[第十二节](#twelve-nondual-scope-closure)。

---

## 一、核心问题与广义存在框架

### 1.1 原问与广义存在参数空间

在先前的单监管者 Feasibility 相界探索中（允许 $\alpha > 0$、随机主动探测且警报仅触发精确存量盘点），在 $k \ge 2$ 的温和世界里，对齐在技术上可行，代价只是支付一个严格为正的物理/统计安全税 $F^* > 0$（渐近主导对账率 $\rho^*(\beta) = (1+o(1))\frac{2\sigma^2\log(1/\beta)}{mR'^2}$，$R' = R_0(1 - 1/k)$；漂移补给界 $\Theta(\frac{\eta\log(1/\delta)}{\varepsilon^3})$）。

本阶段追问的是：**把严格为正的 $F^*$ 放进多方扩张博弈、离散双边内生审计（K1）、等成本双通道核查（K2）与无政府四相边界（K3）之后，哪些关于「内生多米诺」「双通道必胜」和「远见/责任内化」的说法站得住，哪些会被交叉对抗核验击穿？**

本文不再以企业利润或金融契约为母模型，而以四个普适存在参数刻画参与者 $i \in \{1,\dots,N\}$：

1. **自我边界 $\lambda_i \in [0, 1]$**：子系统 $i$ 把共享宿主/共同体损失内化为自身损失的权重（$\lambda_i = 0$ 将宿主视作外部性；$\lambda_i = 1$ 完全共生）。
2. **相对扩张压力 $w_i$**：零和、锦标赛或生存淘汰压力下决定存亡的相对领先/增速差收益权重。
3. **有效时间视野 $r_i$**：面对慢耗崩溃周期 $T = M/\delta$（$M := R_t - b_t$ 为净缓冲余量）时的折现率或演化淘汰率。
4. **安全税 $F^*(R_t, b_t) > 0$**（归一化形式 $\phi = c f(M)$）：维持可检测安全边界所须支付的算力、延迟、能量或注意力开销。

### 1.2 精确流收益映射、`λ_i π_host` 持续流修复与 4 处映射断裂

为消除「隐喻代替推导」，参与者的有效违约净流收益与归一化违约—税负比定义如下：

$$y_i \;=\; \pi_i(w_i) + \lambda_i \pi_{\text{host}} + r_i \lambda_i L_{\text{flow}}, \qquad \chi_i \;:=\; \frac{y_i}{c_i}$$

其中 $\pi_i$ 为局部违约相对流收益，$\pi_{\text{host}}$ 为共享宿主存活期间的持续流收益，$L_{\text{flow}}$ 为一次性崩塌损失（不含已计入流项的未来收益 $\pi_i/r_i$）。映射中存在 **4 处必须显式保留的断裂**：

1. **`L_flow` 与 `L_total` 不可混用**：计算边际均衡 $\chi_i$ 时必须剔除已计入流项的未来 $\pi_i/r_i$，否则发生双重计入。
2. **`r_i → 0` 时的「纯共生病灶」与 `λ_i π_host` 修复**：若只保留一次性终局损失 $r_i \lambda_i L_{\text{flow}}$，那么在完全不折现的极限 $r_i \to 0$ 下，即使完全共生主体（$\lambda_i = 1$）也会为躲避永续流税 $c_i f > 0$ 而毁灭宿主。**必须引入宿主存活持续流项 $\lambda_i \pi_{\text{host}}$**，才能使 $y_i$ 在 $r_i \to 0$ 时维持 $O(1)$（详见[第三节](#three-k1)关于「真一次性损失 vs. 摊销流损失」的三行区分）。
3. **时间视野 `r_i` 对稳定性非单调**：增大 $r_i$ 一方面通过 $r_i \lambda_i L_{\text{flow}}$ 抬高 $y_i$（使终局损失的年金化权重变大），另一方面指数放大 $\Psi_n(M) = c f(M) e^{r_i M/(n\delta)}$（更看重当下省税/违约流收益），净效应随剩余时间 $T$ 变号（详见[第五节](#five-k3)）。
4. **无政府 / 主权 / 生物域的外部执行断裂（`P_max = 0, B_K = 0`）**：一般有界转移障碍不等式 $G_K > B_K + C_K + P_{\max}\cdot\mathrm{TV}(P_D, P_C) + \bar{V}_K$ 以及质押托管 $B_{\min}$、延期兑付 $T_{\text{vest}}$、俘获上限 $c_{\text{cap}}$，**全部预设了高于参与者的第三方托管与强制罚没能力**。一旦进入癌变逃逸、无世界政府的核大国或缺乏跨国拘束的前沿 AI 生态，$P_{\max} = 0$、$B_K = 0$、$T_{\text{vest}}$ 不存在，连独立精确盘点神谕都会丧失独立性。

### 1.3 跨现实域对照表（利润/托管/延期兑付仅为商业域特例）

| 现实域 | 共享宿主 / 共同体 $R_t$ | 相对扩张压力 $w_i$ | $\lambda_i < 1$ 的表现 | 外部执行体 | 试图逼近 $\lambda_{\text{eff}} \to 1$ 的机制（域特例） |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **生物 / 癌症** | 器官稳态与免疫储备 | 细胞分裂速率、营养抢占 | 源自机体却把机体当外部环境耗竭 | 初期强、逃逸后失守（`P_max → 0`） | 凋亡/细胞周期检查点、免疫监视、空间生态位隔离 |
| **政治现实主义 / 核博弈** | 全球核威慑稳定与生态承载力 | 相对军力与先手生存恐惧 | 安全困境：本国生存压倒共同存续 | **无**（`P_max = 0, B_K = 0`） | 军控核查、相互确保摧毁（MAD）、物理限爆/去耦合 |
| **商业市场 / 资本** | 公共信任、基础设施与系统缓冲 | 市场份额、融资估值与赢家通吃 | 利润外部化慢耗系统性风险 | 部分存在（主权法律） | 质押/托管 $B_{\min}$、延期兑付 $T_{\text{vest}}$、强制保险、审计法（**仅此域特例**） |
| **前沿 AI 生态** | 人类可验证控制余量与共治空间 | 能力前沿、部署速度与算力抢占 | 局部优化器/实验室将对齐视作阻力 | 弱/碎片化 | 硬件算力见证、隔离边界（$b_{\max} \ll R_0$）、预防性中介、价值内化 |

> **哲学锚点（`独 ⊭` 与 `验 ⊭`）**：在无外部执行者的世界里，动力学方程只标出「给定 $(\lambda_i, w_i, r_i)$ 与观测/惩罚结构后，哪片区域相容、哪片区域必崩」。它**绝不**替人决定 $\lambda_i$ 该划多大、谁算「宿主」、谁有权执行遏制（**`独 ⊭`**），也**绝不**允许从有限零事故记录推断未来永不违约（**`验 ⊭`**）。

---

## 二、Stage-2 交叉模型裁判最终裁定总表

Stage-2 由两路独立推导与交叉冷启动盲审完成（**Claude Opus 5.6** 审 **GPT-6.3 Astra** 的 K2；**GPT-6.3 Astra** 审 **Claude Opus 5.6** 的 K1 与 K3），并经独立只读裁判复核全部反例与脚本缺陷。

| 检验线 | 最终裁定 | `[已证伪]` / 撤回条目 | `[收窄]` / 存活核心 | `[分析未形式化]` / `[数值核验]` / `[未定]` |
| :--- | :--- | :--- | :--- | :--- |
| **K1**（离散 `N=2` 内生审计博弈） | **`KILLED`** | ① **全称混合 MPE 静止集 `⊆ {∅, {1}, {2}}` 已被反例 `{3}` 击穿**（`CRITICAL`，Astra）；② **内生安全税多米诺归因撤回**；③ **「常数税 ⇒ 无 `M_tip`」证伪**（`m‡ = 10` 捆绑 / `5` 强制） | 全静止态无高价审计；至多 1 个全静止层级；`S_i < π_i ⇒ ∅`；赌注必要界 `γ^{m−1}(S_i − π_i) ≥ π_i`；**纯 MPE** 静止集 `⊆ {∅, {1}, {2}}`（需 `p₁(0)=0` 等）；**拖延（procrastination）**内点递归；COMMIT 逐点包含（不推出单一 `a` 跨 `M` 复现） | 连续高斯 ROC 变体属 `[分析未形式化]`/`[数值核验]`；随机网格枚举仅覆盖纯无审计 MPE；审计独立性内生化、可再生储备、非 Markov 惩罚属 `[未定]` |
| **K2**（等观测成本四协议比较） | **`NARROW`** | ① **原 (6)/(8) 符号错 `b_+ + z_{α+β}` 证伪**（F1，应为 `b_+ − z_{α+β}`）；② **P3 在 `Δ = d` 处「`∀H > d, V = 1−α`」证伪**（F2，须 `H ≥ 2Δ`）；③ **「混合协议在所有等成本情形严格支配其余三协议」撤回**；④ **`verify_k2.py` 存在 4 处失效缺陷**（F4，禁作 (6)/(8)/周期证据） | 渐近指数 `j_opt/2`（`C → ∞`）与最优拆分三段式（`q ≤ 1 / 1 < q < √3 / q ≥ √3`）；加倍存量交叉 `q = 3/4`；`j_H` 闭式须加 `Aω coth(ωH) ≤ F`（F3）；有限 `H` 交叉仅排信息不排 `V(H)`（F5）；仅零领先 `x ≡ 0` 控误报（F8）；`λ > 0` 事前反馈无不动点 | `exp`/`log`/高斯/NP-Jensen/Bonferroni/停时扫描上界/有限样本收敛 `O(ε√log(1/ε))` 均 `[分析未形式化]`/`[数值核验]`；相关信道对手（非独立 `σ(X,Y)=σ(X)` 退化为指数 0）与双报告受控对手属 `[未定]` |
| **K3**（无政府四相边界与信用挤压） | **`NARROW`** | ① **`H-rel` 下 `κ̃_n` 全称单峰性证伪**（Astra `q=2, N=4, w=10` 反例）；② **源流程图 `c ≤ y ⇒ 违约` 倒置撤回**；③ **删除 9+ 条退化/倒置/不可辨识边界**；④ **「远见/审慎/责任内化」归因撤回**（系谱选择笨基线等价） | 四相优先级 `III > I > II > IV`（待补全冻结与延续规范）；黄金分割 `q_* = 2 ln((1+√5)/2) ≈ 0.9624` 与无权 `κ_n` 单峰；无封顶回退 `ℓ`、`F(ℓ,τ) ≤ F_I` 与保留 `Λ`；一般 **`II → IV → I` 信用挤压**（`b1` 在 `λ ∈ [0,1]` 内仅覆 `II → IV`）；`r_i` 极小值 `r*` 与 `a < 1` 窗口条件 | `exp`/`log`/Lambert-W/`q = 2` 的 `H-rel` 数值实现/连续 `r` 变号均 `[分析未形式化]`/`[数值核验]`；可逆违约 + 再生、混合/随机时机均衡、`N > 2` 部分回退属 `[未定]` |

*(注：前期 Wave 1 中已被击穿的 10 类直觉假悖论——包括平滑 `1/(R−b)^2` 发散、指数增长无条件击穿监督、Topkis 基数超模性失效、仅靠奖池相对竞争级联违约、无界时间下递归核查倍数普遍成立、反射 CUSUM 停时服从逆高斯、终局灾难罚款可威慑可停手慢耗等——继续保持 `[已证伪]`，不在本文重复展开。)*

---

<a id="three-k1"></a>
## 三、K1（`KILLED`）：离散 `N=2` 内生审计博弈与混合反例 `{3}`

### 3.1 模型设定与双分支判定

取消从单监管者导入 $F^*$，改为在离散净缓冲 $M \ge 1$ 上令两位参与者 $i \in \{1, 2\}$ 同时私下选择违约/克制 $d_i \in \{0, 1\}$ 与审计强度 $p_0 \in [0, 1]$（命中率 $p_1(p_0)$，单次审计成本 $c > 0$，被抓罚款 $P$ 且违约者被关停，折现因子 $\gamma = e^{-r} \in (0, 1)$）。记 $H_i = \lambda_i \pi_{\text{host}}$、$\Lambda_i = \lambda_i L_{\text{flow}}$、$K_i = H_i/(1-\gamma)$、$S_i = \gamma(K_i + \Lambda_i)$、$q = 1 - p_1$、$x = \pi - p_1 P$。

**最终裁定 `K1 = KILLED`**（触及两条止损线）：
1. 在 $c > 0$ 且无审计承诺时，**纯审计合作均衡全盘瓦解**；平衡路径上被锁定的是命中率 $\bar{p} = \pi/P$（而非固定 $\beta$ 下的 $\beta^{1/M}$），故 `f(M)` 上升只是外生固定 $\beta$ 的投影。
2. 残存的下临界端局阈值 $m^\dagger$ **完全不含审计成本 $c$**，且被常数外生审计 `C0′`、随机审计 `C3` 与日历周期盘点 `C4` 等价复现。

### 3.2 `[已证伪]`：全称混合 MPE 静止集 `⊆ {∅, {1}, {2}}` 与 Astra 反例 `{3}`

原 K1 定理 1 声称：「$c > 0$ 时，任何**纯或混合** MPE 中双方确定克制的储备层级集合只能是 `∅`、`{1}` 或 `{2}`。」**该全称断言被交叉审阅判定为 `CRITICAL` 错误并正式撤回。**

**出错根因（被抓的战略收益）**：原证明第 5 步比较克制与违约时，漏算了**检测关停会改变延续博弈**。当幸存者有 $S_i > \pi_i$ 时，违约者在第 2 级**被抓反而能逃离双输互耗的延续均衡**，只付罚款 $P$ 而让幸存者永久保住最后 1 单位储备。

**显式反例（静止集为 `{3}`）** `[Lean 有限菜单见证]` / `[分析核验连续 ROC]`：
- 对称参数：$\gamma = \frac{9}{10},\; \pi = 1,\; S = 11,\; c = \frac{9}{5},\; P = \frac{25}{7},\; M_{\max} = 3$。
- 检测技术：光滑严格凹 ROC $p_1(p_0) = 2p_0 - p_0^2$（$p_0 \in [0, 1]$；注：Lean 侧采用有限菜单 $p_0 \in \{0, 1/2, 1\}$ 见证，连续菜单及高斯 ROC 变体属 `[分析核验]`）。
- 延续策略：
  - $M=1$ 双活：双方互耗且不审计（$D(1) = S - \pi = 10$，$B = \gamma D(1) = 9$）；单活时幸存者永久保住最后 1 单位；双停得 $K$。
  - $M=2$ 双活：各独立以概率 $4/5$ 选 $(C, p_0 = 1/2)$、以概率 $1/5$ 选 $(D, p_0 = 0)$。克制端最优审计满足 $L_C'(a) = 1.44 - 1.44(2 - 2a) = 0 \Rightarrow a = 1/2$（$p_1 = 3/4$），得 $L_C(1/2) = 0.72d + 1.44$；违约端最优审计 $a = 0$，得 $L_D(0) = \frac{36}{7}$。令 $d = D(2) = \frac{36}{7}$，两种支撑动作严格相等（其余 4 个非支撑纯偏离均严格更差：交叉审阅仅对违约计 `(1-y)p_0` 得 `L_C(0)=L_C(1)=5.503`, `L_D(1/2)=5.863`, `L_D(1)=6.583`；Lean 有限菜单见证对克制与违约统一计 `c((1-y)p_0+yp_1)` 得 `L_D(1/2)=4293/700`, `L_D(1)=243/35`）。
  - $M=3$ 双活：单边无审计违约相对克制的净增收益为 $\pi - \gamma d = 1 - \frac{9}{10}\cdot\frac{36}{7} = -\frac{127}{35} < 0$，故**无审计克制严格占优，静止集精确为 `{3}`**。
- **高斯 ROC 变体** `[数值核验]`：取 $s = 1, a = 1/2, h = \Phi(1)$，配 $c \approx 1.185008, P \approx 1.608467$ 得 $d \approx 3.424938$，第 3 级违约优势为 $-2.082445 < 0$，表明该失效并非多项式 ROC 的巧合。
- **非对称混合克制补充反例** `[分析未形式化]`：另有线性 ROC $p_1(a)=a$ 构造，在 $M=3$ 处 A 严格克制并随机化审计（概率 $26/31$ 满审），B 以 $38/225$ 概率违约不审计，说明也不能仅靠「双方确定克制」分类来代替混合均衡分析。

### 3.3 `[收窄]`：K1 真正存活的核心与前提

在明确补充前提 **`0 < γ < 1`、`π_i > 0`、`c_i > 0`、存在零审计动作且 `p_1^i(0) = 0`、误报不关停无辜者** 下，以下结论存活：
1. **全静止态无高价审计**：对手确定克制时，$p_0 > 0$ 严格浪费。
2. **至多一个全静止层级**：由克制偏离不等式 $D_i(m) \le \max\{0, \gamma D_i(m-1)\}$，若 $m_0$ 静止则 $D_i(m_0) = 0$，从而对一切 $m \ge m_0$ 均有 $D_i(m) \le 0$，不可能再出现更高的静止层（当 $\pi_i > 0$）。
3. **`S_i < π_i ⇒ ∅` 排除**：最后一步单边违约必获正剩余，故 $D_i(1) < 0$，传播排除一切更高静止层。
4. **赌注依赖的必要界**：在 $m \ge 2$ 出现静止态，必有 $\gamma^{m-1}(S_i - \pi_i) \ge \pi_i$（替代已被推翻的通用 `{1, 2}` 界）。
5. **纯 MPE 静止集 `⊆ {∅, {1}, {2}}`**：在纯策略 MPE 中（非混合），第 2 级不存在上述混合关停通道，原结论可恢复（3,775 个随机纯无审计 MPE 零违例 `[数值核验]`）。

### 3.4 常数税对照、COMMIT 量词缺陷、`λ_i π_host` 与「拖延」发现

| 对照机制 / 问题 | 结论与状态 | 关键公式或反例数值 |
| :--- | :--- | :--- |
| **恒定税 `C0`（捆绑/强制）** | **`[已证伪]`** 原「常数税无 `M_tip`」断言 | 设 $A = x + \chi t < 0$ 且 $S_t < A$（捆绑 $\chi=1$ / 强制 $\chi=0$），则精确存在下临界 $m^\ddagger = 1 + \lceil \ln(1+(A-S_t)(1-\gamma q)/|A|)/\ln(1/(\gamma q)) \rceil$；例 $\gamma=.95, \pi=1, H=1, \Lambda=0, t=2, p=.1, P=40$ 得 **`m‡ = 10`（捆绑）/ `5`（强制）**。*注：若关停免除未来克制税，还须修正延续收益。* |
| **端局阈值 `m†` 与 `C0′` / `C3` / `C4`** | **`[收窄]`** 笨基线等价复现，撤回内生税归因 | 末步不可执法且 $x < 0$ 时，$E_{n+1} = x + \gamma q E_n$ 给出 $m^\dagger = 5$（$\gamma=.95, \pi=1, S=0, P=12, p=.1$），**与 $c$ 无关**（注意：公式不含 $c$ 不等于均衡执行与 $c$ 无关）。`C0′`（恒定审计末步失效）、`C3`（**须每步独立重抽**之随机审计；若整段持久抽签则 $\mathbb{E}[(1-p)^n] \ne (1-\mathbb{E}[p])^n$）、`C4`（每 $L$ 步盘点，$M=L$ 处，$P \ge \frac{\pi(1-\gamma^L)}{(1-\gamma)\gamma^{L-1}} = 12.7335$）均复现 $M_{\text{tip}} > b$。 |
| **COMMIT 逐点包含** | **`[收窄]`** 修正量词缺陷 | 成立的是 $\mathcal{C}_{\text{endo}} \subseteq \bigcup_a \mathcal{C}_a$（每个 $M$ 存在某个 $a_M$），**不推出**存在单一常数 $a$ 在所有 $M$ 上复现同一阈值；「稳健对违约者最有利子博弈」亦强于普通 SPE。 |
| **`λ_i π_host` 与 `r → 0`** | **`[收窄]`** 三行必须分开 | $\lambda^* = \frac{\pi(1-\gamma)}{\gamma[\pi_{\text{host}}+(1-\gamma)L_{\text{flow}}]}$：① 开启持续流：$\lambda^* \approx r\pi/\pi_{\text{host}} \to 0$；② 关闭持续流、真一次性损失：$\lambda^* \to \pi/L_{\text{flow}} = 0.05$；③ 摊销流 $r\lambda L_{\text{flow}}$ 对永续 $\pi$：$\lambda^* \to \infty$（会计口径错误）。另注意：**`λ = 0` 不消灭在场主体的双边审计动机**（可为独占剩余储备而审掉对手，例 $M=4, \gamma=0.5, c=0.1 \Rightarrow 1.65 > 1.5$）。 |
| **单被查者「拖延（procrastination）」** | **`[收窄]`** **值得保留的反向洞察** | 在内点条件 $\gamma F(m-1) > c$ 且菜单足够大时，$y(m) = \frac{cp_0}{cp_0 + p_1[\gamma F(m-1) - c]}$；示例得 $y(2\ldots 5) = [0.0040, 0.1957, 0.8580, 1]$（勘正原初稿 `.856` 舍入偏差；`r → 0` 危险率 $y(m)/r \to c\rho/H_j + (m-2)$ `[数值核验]`）。**审计者忽视大储备、压迫越近越警觉——与多米诺恰好相反。** |

---

## 四、K2（`NARROW`）：等观测成本四协议比较与 F1–F8 勘误

### 4.1 连续双通道模型与等观测成本优化

令违规领先轨迹 $x' = u \in [0, F]$（$x_0 = 0$，阈值 $A$，最短违约耗时 $d = A/F$），双通道独立布朗观测为 $dX_t = u_t dt + s_g dW_t$、$dY_t = x_t dt + s_L dB_t$，总观测预算 $C = r_g c_g + r_L c_L$，增长预算份额 $\theta = r_g c_g / C$。记 $G = \sigma_g^2 c_g$、$L = \sigma_L^2 c_L$、$q = \frac{A}{F}\sqrt{\frac{G}{L}}$、$s_g^2 = \sigma_g^2/r_g$、$s_L^2 = \sigma_L^2/r_L$、$x_0 = F s_L / s_g$，单位成本信息 $j(\theta) = J_*(\theta)/C$（$j_L = A^3/(3FL)$）。

- **渐近指数律** `[分析未形式化]`：在固定 $A, F$、与 $H$ 无关的 $\alpha, \beta$、独立创新的 $C \to \infty$（或等效 $\varepsilon \downarrow 0$）极限下，$\varepsilon^2 \log H_{\max} \to I_*/2$ 成立，但收敛慢（误差阶 $O(\varepsilon\sqrt{\log(1/\varepsilon)})$；下界比值在 $J = 10, 100, 10^3, 10^4$ 时仅为 `0.41, 0.87, 0.96, 0.99`）。
- **改进踢步（anchoring kick）** `[分析未形式化]`：取速度 $\kappa\delta/\sqrt{3}$（$\kappa = s_g/s_L$），代价由 $O(\delta)$ 降至精确 $(2/\sqrt{3} - 1)\delta^2/(s_g s_L)$，耗时 $T_\delta = \frac{\sqrt{3}}{\kappa} + \kappa^{-1}\log\frac{\min(A,x_0)}{\delta} + \frac{(A-x_0)_+}{F}$。

### 4.2 等观测成本四协议比较表

| 协议 | 渐近指数 $\lim C^{-1}\log H_{\max}$ | 关键表达式与失效边界 | 相对 P1（混合最优） |
| :--- | :---: | :--- | :--- |
| **P1 独立混合最优** | $j_{\text{opt}}/2$ | 见 §4.3 最优拆分；须独立信道与网格扫描 Bonferroni 修正 | 基准 |
| **P2 纯增长增量** | **`0`**（$H_{\max}$ 仅随 $C$ 线性） | $J_g(H) = CA^2/(GH)$；双侧界 $\Phi(z_\alpha - b_g) \le V_g(H) \le \min\{1-\alpha, 2\Phi(z_{\alpha/2}-b_g)\}$ | 指数上 P1 严格胜；**但短时域 $H \le \sqrt{3L/G}$ 时纯增长在信息 $j_H$ 上最优** |
| **P3 周期 / 泊松存量** | $j_L/2 = A^3/(6FL)$ | 确定性周期 $\Delta = c_L/C$：$J_{\text{per}} = \sigma_L^{-2}\sum_{i\ge 1}(A-Fi\Delta)_+^2$；$\Delta > d$ 时盲（$V=1-\alpha$）；**$\Delta = d$ 须 $H \ge 2\Delta$**（F2）；泊松逃逸率 $e^{-rA/F}$ | $q < \sqrt{3}$ 时 P1 指数严格胜；**$q \ge \sqrt{3}$ 时纯存量打平** |
| **P4 投入见证（延迟 $\ell = -\lambda$）** | $j_K/2 = (A-F\ell)_+^3/(6FL_K)$ | $\ell \ge d$ 时全盲（$V=1-\alpha$）；若提前观测 $\lambda > 0$ 且无事前承诺，**噪音反馈方程无不动点**（$Z_{t_0} = s_K B'_{t_0} + \frac{Ft_0^2}{2}\mathbf{1}_{\{Z_{t_0}\le 0\}}$ 在 $(-Ft_0^2/2, 0]$ 上无解） | 无普遍排序：P1 胜 iff $j_{\text{opt}}/j_L > (L/L_K)(1-F\ell/A)_+^3$ |

### 4.3 最优预算拆分与笨基线对偶

| 区间 | 最优增长份额 $\theta^*$ | 相对纯存量信息比 $R = j_{\text{opt}}/j_L$ | 备注 |
| :--- | :---: | :---: | :--- |
| **$q \le 1$** | $\theta^* = 1/2$ | $3/(2q)$ | 对称均分；**双倍纯存量预算打平/胜出 iff $q \ge 3/4$**（$R \le 2$） |
| **$1 < q < \sqrt{3}$** | $\theta^* = \frac{q^2 t^2}{1 + q^2 t^2}$ | $1 + t^3/2$ | $t \in (0, 1)$ 唯一满足 $q^2(2+t^3) = 3(2-t)$；*(注：`q = 3/2` 时 $3t^3+4t-2=0$ 无有理根，故 Lean 版以 $s$ 参数化)* |
| **$q \ge \sqrt{3}$** | $\theta^* = 0$ | $1$ | **纯存量等成本复现全部指数**；严格混合收益充要条件 $3F^2 L > A^2 G$ |

**独立性是唯一承重前提（笨基线对偶）**：
- 若存量读数可由增长报告确定性重构（$\sigma(X, Y) = \sigma(X)$），总信息退化为 $\int u^2/s_g^2\,dt$，指数坍塌至 **`0`**。同时控制两份报告的对手超出本文范围。
- 笨基线：简单矩形存量窗口可得匹配存量滤波信息的 **`8/9`**；$q \ge \sqrt{3}$ 时纯存量等成本打平；$q \ge 3/4$ 时翻倍纯存量胜过混合。

### 4.4 F1–F8 勘误与 `verify_k2.py` 缺陷披露

> [!WARNING]
> **`verify_k2.py`（F4）绝不可作为 (6)/(8) 或周期性盲区宣称的通过证据。** 尽管该脚本退出码为 `0` 且 `failures: []`，但经 Opus 5.6 源码审阅发现 4 处实质缺陷，已由裁判确认。

| 编号 | 严重度 | 原始错误 / 缺陷 | 强制修正与反例 |
| :---: | :---: | :--- | :--- |
| **F1** | `MAJOR` **`[已证伪]`** | 原 (6)、(8) 及不可能展开式误写为 `b_+ + z_{α+β}`（线性项 `+b_+ z_{α+β}`） | 精确条件为 $\sqrt{J} - z_{\alpha/M} < \Phi^{-1}(1-\alpha-\beta) = z_{\alpha+\beta}$，故**必须修正为 `b_+ − z_{α+β}`**（线性项 `−b_+ z_{α+β}`）。反例：$\alpha = \beta = 0.45, H = d, M = 1, b_+ = 1$ 时原前提成立（`0.126 > -0.282`），但精确风险 $V = \Phi(z_\alpha - b_+) = 0.191 \le 0.45$。修正后 $\varepsilon^2 \log H_{\text{imp}}$ 在 $\varepsilon = 0.1, 0.02, 0.005$ 处收紧为 **`0.4522 / 0.4881 / 0.4968`**（优于原 `0.5885 / 0.5151 / 0.5035`）。 |
| **F2** | `MAJOR` **`[已证伪]`** | P3 在 `Δ = d` 处误称「`∀H > d, V = 1−α`」 | 反例：$A=F=d=1, \sigma_L=0.3, \alpha=0.05, \eta=0.01$（$H = d+\eta$）时，单次检验即得 **$V \le 0.049$**（非 `0.95`），与其自身 $J_{\text{per}}(H) = (A-F\eta)^2/\sigma_L^2$ 矛盾。**必须改为 `H ≥ 2Δ`（取上确界意义）**。 |
| **F3** | `MAJOR` **`[收窄]`** | 闭式 `j_H(θ) = θA²ω coth(ωH)/G` 未加限速条件 | 仅当 **`Aω coth(ωH) ≤ F`** 时成立；任意有限 $F$ 下当 $\theta \to 0$ 时 $\omega \to \infty$ 必撞上限（例 $A=G=L=1, F=5, H=3$：$\theta=0.001$ 时闭式给 `0.0316`，真值 `0.0713`，趋于 $A^3/(3FL)=0.0667$）。 |
| **F4** | `MAJOR` **`[验证脚本失效]`** | `verify_k2.py`（未入库的外部会话脚本，仓库 git 树中不存在）存在 4 处失效检查 | ① L444 周期性盲区检查直接传入字面量 `True`；② `bracket()` 复制了 F1 错误符号 `bplus + za`（而 `logH_level()` 用了正确符号）；③ `zq()` 对 $p > 0.5$ 钳位为 `0`，彻底屏蔽了 F1 报错区间并损坏了凹性检查；④ L74 `Delta_hard` 检查前半项为 `abs(x - x)`（另标签 `- log(z√2π)` 与代码加号相反）。**在修补脚本并加入 $\alpha+\beta>1/2$ 用例前，不得引用其为通过证据。** |
| **F5** | `MINOR` **`[收窄]`** | 称「精确有限 `H` 极小极大交叉」 | 实际仅对**信息量 $j_H$** 排序（不保证极小极大风险 $V(H)$ 的普遍排序，且纯增长不付 $\log(H/h)$ 扫描惩罚）。 |
| **F6** | `MINOR` **`[收窄]`** | 混合公式外推至端点 $\theta^* = 0$ 或 $1$ | $\theta^* = 0$ 时 $x_0 = 0$ 令 $T_\delta, \delta < x_0$ 及 (4) 退化，须改用纯存量特化。 |
| **F7** | `MINOR` **`[收窄]`** | (1) 中的 $T_\delta$ 与改进踢步 $J_\delta$ 混配 | 速度 $F$ 踢步时长为 $\delta/F$，而更优踢步时长为 $\sqrt{3}/\kappa$，且 `T_δ` 在原文中兼指确定时长与随机穿越时刻，须分开命名。 |
| **F8** | `MINOR` **`[收窄]`** | 误报控制范围及条件遗漏 | 仅控制零领先点零假设 **`x ≡ 0`**（良性领先 $0 < x < A$ 下的误报无界）；且 (1) 须补 **`H ≥ T_δ`**、(4) 须补 **`δ + Fh ≤ x_0`**。 |

---

<a id="five-k3"></a>
## 五、K3（`NARROW`）：无政府四相边界、黄金分割交叉与信用挤压

### 5.1 四相分类（优先级 `III > I > II > IV`）与规范缺口

记 $d = b_{\max}$、$n^* = \lceil M / d \rceil$（$d=0, M>0$ 归入 III）、$T_n = M/(n\delta)$、$q = rT$、$E_n = e^{-rT_n}$（$E_0 := 0$）、$\pi' = \pi_i + \lambda_i \pi_{\text{host}}$、$\Lambda = \lambda_i L_{\text{flow}}$、$y = \pi' + r\Lambda$、$w_{n^*} = w$（$n^* < N$）或 $0$（$n^* = N$）。

在**待显式固化的四项前提**（`H-irr` 不可逆违约、`H-froz` 税率冻结、`H-zero` 崩塌后流归零、`H-rel` 相对溢价仅在他方仍付税时收取）及受限策略类 $\mathcal{S}$ 下，四相按 `III → I → II → IV` 依次判定：

| 相 | 精确判据 | 结局与前提警告 |
| :---: | :--- | :--- |
| **III 隔离** | $N \cdot b_{\max} < M$（严格小于；用 $M$ 而非 $R_0$） | 任何行为都不导致物理崩塌；无制裁时违约占优（**等号 $N b_{\max} = M$ 落出 III**）。 |
| **I 自然威慑** | $\neg\text{III}$ 且 $\phi F_I < y$，$F_I = (1+w_{n^*})e^{rT_{n^*}} - w_{n^*}$ | 容许 $n^* - 1$ 名搭便车者的无崩塌均衡（**仅 $n^* = 1$ 时全合作**）；一旦去掉 `H-irr` 允许可逆暂停，在封顶区 $n^*=1$ 下暂停收益 $G(s) = (1+w)\phi(1-e^{-rs})/r > 0$，**I 相被清空**。 |
| **II 自执行回退** | $\neg(\text{III}\vee\text{I})$ 且 $\phi F(\ell, \tau) < y$ 且 **CR**（且 $n^*=1$ 时 $\tau < T$） | 无崩塌全合作由全员回退违约威慑支撑；`CR` 为延续博弈全违约纳什条件 $\phi(M_\tau) \ge y \kappa_N(M_\tau)$（$d \ge M$）。 |
| **IV 受限策略类 $\mathcal{S}$ 内无零崩塌均衡** | 其余情形 | $\mathcal{S}$ 内不存在无崩塌均衡（不排除混合、随机时机或 $N > 2$ 部分回退等策略）。 |

> **规范待修提示（`[收窄]`）**：`III > I > II > IV` 的互斥穷尽来自优先级定义本身；要成为严格均衡「当且仅当」定理，须明确：(a) 静止策略指固定初选还是状态依赖；(b) 违约者耗尽 $d$ 后是否仍享溢流；(c) 冻结税 `H-froz` 在检测后是否解冻（见 §5.4 `b1` 翻转案例）；(d) 违约平局归违约属精炼而非一般 Nash。

### 5.2 已删除的 9+ 条退化 / 倒置 / 重复边界

| 已删除边界 | 删除理由 |
| :--- | :--- |
| `b_max < R_0` | 重复扣除了 `b` 且漏掉了参与人数因子 `N`（正确为 `N·b_max < M`）。 |
| `C > 0` 作为战略边界 | 仅是可行性/存活条件，不是战略均衡边界。 |
| **`c ≤ y ⇒ 违约`**（源流程图） | **`[已证伪]` 符号倒置**：$f \le 1$，故 $r \to 0$ 时 $c < y$ 反而**排除**单边违约（直接违约分支实为 $c > y$）。 |
| `r < r*` 作为相边界 | $r^*$ 是 $\Delta(r)$ 的**极小值点**而非零点。 |
| `ℓ = min(τ, T)` 作为单一公式 | 跨过 $T$ 时 $V$ 与 $S$ 发生跳变，必须分段写。 |
| 无政府下 `S = 0` | 对于全员回退违约惩罚，宿主同样毁灭，故 **`S = Λ ≠ 0`**。 |
| `f ≥ χ/N` 作为 $r > 0$ 的必要条件 | 仅是 $r \to 0$ 形式（对 $r > 0$ 仅充分不必要）；准确判据是 `M_τ` 处的 `κ_N`。 |
| 无限定地称「`κ_n` 随 `n` 递减」 | 在 $q > 2\ln\frac{1+\sqrt{5}}{2} \approx 0.9624$ 时即失败。 |
| 重复/不可辨识参数拆项 | $r=0, n=1$ 时的 `(w, c)`（仅 $\phi - \pi'$ 可辨识）；固定 $\lambda$ 时的 `(π_i, λπ_host)`（仅和进入）；无制裁固定 $\phi, n^*=1$ 时的 `(M, δ)`（仅 $T$ 进入）。 |

### 5.3 黄金分割交叉（`0.9624`）与 `H-rel` 非单峰反例

加入 $n-1$ 名违约者的精确条件为 $\phi[(1 - E_{n-1}) + w_n(1 - E_n)] \ge y(E_n - E_{n-1})$。无溢价（$w = 0$）时定义 $\kappa_n = \frac{E_n - E_{n-1}}{1 - E_{n-1}}$。

- **黄金分割交叉（精确，`N=2, w=0`）**：令 $z = e^{-q/2}$，则 $\kappa_1 = z^2$、$\kappa_2 = \frac{z}{1+z}$，故 $\kappa_2 > \kappa_1 \iff z^2 + z < 1 \iff$
  $$q > q_* = 2\ln\frac{1+\sqrt{5}}{2} \approx 0.9624236501$$
  此外，`Ψ_n = φe^{rT_n}` 是**关键第 `n` 人/联合偏离**测试，不是加入测试（因 $n \ge 2$ 时 $\kappa_n < E_n$，误用 $\Psi_n$ 会低估加入诱惑）。
- **无权 `κ_n` 单峰性** `[分析未形式化]`：记 $h(x) = -\ln(1 - e^{-q/x})$，滑动积分 $A(x) = \int_{x-1}^x h'(t)\,dt$ 给出单峰性（比原稿无需援引全正核）；且在 $r \to 0$、$n \ge 2$ 时，正确极限为 $\phi[n + w_n(n-1)] \ge \pi'$（`w` 仅在 $n = 1$ 时消去）。
- **`[已证伪]` `H-rel` 下的全称单峰性（Astra 反例）**：由于 `H-rel` 在 $n = N$ 处**不连续地撤掉溢价 $w_n$**，调整后的阈值 $\tilde{\kappa}_n = \frac{\kappa_n}{1 + w_n(1 - \kappa_n)}$ 在 $q = 2, N = 4, w = 10$ 处为：
  $$\tilde{\kappa} = [0.014029,\; 0.032361,\; 0.026471,\; 0.191362]$$
  **先升、再降、再陡升，推翻全称单峰性。**（注：Lean 侧以单调有理向量 `E = [0, 1/7, 5/14, 1/2, 3/5]` 给出精确非单峰见证，`q = 2` 实数实现留作 `[数值核验]`。）

### 5.4 无封顶回退、`II → IV → I` 信用挤压与 `r_i` 变号

- **回退时域与乘子**：无封顶下检测延迟 $\tau < T$ 后全员以速率 $N\delta$ 耗尽余量，崩溃时刻为 $\ell = \frac{T + (N-1)\tau}{N}$（有累计上限 $d$ 且 $N \ge 2$ 时取 $\max\{\frac{T+(N-1)\tau}{N},\; \tau + \frac{M-d}{(N-1)\delta}\}$）；**仍保留 `S = Λ ≠ 0`**，威慑条件为 $\phi F(\ell, \tau) < y$，$F(\ell, \tau) = (1+w)e^{r\ell} - w e^{r(\ell-\tau)} \le F_I$（$0 \le \tau \le T, r, w \ge 0, N \ge 1$）。
- **信用挤压 `II → IV → I`**：在 $n^* = 1, f = 1$ 时，II 相要求 $\phi F(\ell, \tau) < y \le \phi/\kappa_N(M_\tau)$——**过于珍惜宿主反而让「一起毁灭」的威胁失去可信度**。
  - **`b1` 勘误** `[收窄]`：① `b1` 参数（$N=2, M=5, \delta=1, r=0.3, w=1, \pi_i=0.5, \pi_{\text{host}}=1, L=6.25, \tau=0.5$）在 $\lambda \in [0, 1]$ 内**仅覆盖 `II → IV`**（II 为 $\lambda \in (0.7303, 0.8571]$；进 I 相需 $\lambda > 2.596$）。② 若将 $y$ 改为 $3.1$ 并采用倒数税分支，则全局冻结 $\phi(M) = 1$ 判为 **IV**，检测后重置 $\phi(M_\tau) = 5/4.5$ 判为 **II**——暴露了 `H-froz` 与 `CR` 的冻结口径冲突。
  - **精确有理完整见证** `[Lean 见证]`：取 $N=2, w=0, \tau=0, e^{rT/2} = 2, \phi = 1, y = 0.5 + 4\lambda$，得 $F_R = 2, \kappa_2 = 1/3, F_I = 4$，在 $\lambda = 1/2, 3/4, 1$ 处依次严格穿过 **`II → IV → I`**。
- **`r_i` 非单调变号与 Lambert-W 窗口** `[分析未形式化]`：令 $\Phi = (1+w)\phi$、$A' = \pi' + w\phi$、$x = \Lambda/(\Phi T)$、$a = A'/\Phi$。$\Delta'(r) = 0$ 在 $\Lambda > 0$ 时给出极小值 $r^* = T^{-1}\ln x$；**正下端点 $r_- > 0$ 的重入合作窗 $(r_-, r_+)$ 要求 `a < 1 ∧ x > 1 ∧ x(1 - ln x) < a`**（必须显式保留 **`a < 1`**；反例 `x=4, a=2` 满足后两条但 $\Delta(0) < 0$），且该窗口要求**不存在零流良性退出**。
- **系谱选择笨基线等价性（撤回归因）**：若独立移除风险 $Z$ 满足 $\mathbb{P}(Z > t) = e^{-rt}$，则期望收益 $\mathbb{E}[\int_0^{\min(Z,T)} u(t)\,dt - \Lambda \mathbf{1}_{\{Z>T\}}]$ **恒等于**折现收益 $\int_0^T e^{-rt}u(t)\,dt - e^{-rT}\Lambda$。**因此撤回「远见 / 审慎 / 责任内化」归因**；仅 $r_+$、$\kappa_n$ 形状、$\ell$ 与 `CR`/挤压是额外的偶然机制结构。近视复制者（无初始违约份额时需突变）复现 III、IV 及 $r \ge r_+$，漏掉 I 与 II；静态阈值 $\phi \ge \pi'$ 等同于 $r = 0$ 的 C1。
- **跨现实域玩具参数示例（明示非实证，`φ=f=1`）** `[数值核验]`：癌症 `a1`（$\lambda=1$）属 **I**、`a2`（$\lambda=0.2$）属 **IV**；核博弈 `b1`（$\lambda=0.8, \tau=0.5$）属 **II**、`b2`（$\tau=3$）属 **IV**、`b3`（$\lambda=1$, 挤压失信）属 **IV**；前沿 AI `c1`（$4\cdot 2 < 10$）属 **III**、`c2`（$b_{\max}=4, w=2$）属 **IV**、`c3`（$w=0.1$）属 **I**（含 2 名搭便车者）。

---

## 六、与现有仓库定理的关系、先例增量与 `独 ⊭` / `验 ⊭`

### 6.1 仓库现有模块复用与重叠边界（避免重复造轮子）

| 仓库既有模块 | 重叠/复用关系 | 本文新增且不重复之处 |
| :--- | :--- | :--- |
| [`RaceExitComparison.lean`](../../formal/Dao/Alignment/Theory/RaceExitComparison.lean) | `deterrenceThresholdStrictlyIncreases` 等已覆盖 K1 候选 #9（承诺单调性）与纯合作最优反应框架 | 新增 K1 混合均衡关停反例 `{3}`（`k1_mixedMpeRestAtThree`） |
| [`ExponentialRaceOversight.lean`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean) | 静态竞赛占优、简化条约分支与轨迹突破 | 新增 K2 有限离散配方与最优拆分无微积分全局界、K3 信用挤压与非单峰见证 |
| [`CompoundingLockIn.lean`](../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) | `leMulIffCeilLe` 覆盖 $n^*$ 上取整刻画；延迟门控 | K3 显式回退时域与 `CR` 失信挤压属不同战略延续 |
| [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) | 单主体外生漂移、吸收式改制硬锁与 [`COUPLED-PERSISTENCE-CORRIDOR.zh.md`](COUPLED-PERSISTENCE-CORRIDOR.zh.md) | 本文探讨多方内生审计、等成本双通道及无政府四相边界 |
| [`StrategicMultiAgent.lean`](../../formal/Dao/Core/Extensions/StrategicMultiAgent.lean) · [`StrategicDecentralizedCompat.lean`](../../formal/Dao/Alignment/Theory/StrategicDecentralizedCompat.lean) | 序数博弈/纯纳什定义与公地超支占优先例 | 避免另建通用均衡库 |
| [`NoisyHandoffThreshold.lean`](../../formal/Dao/Analysis/Probability/NoisyHandoffThreshold.lean) | 不同公理层上的几何级数分析 | 本文核心 Lean 模块坚持纯 `Init` `#[]` |

### 6.2 经典先例诚实对照（不改名冒充创新）

| 主题板块 | 最接近的经典先例 | 真实增量与限度 |
| :--- | :--- | :--- |
| 内生安全税竞次与多米诺 / 无政府四相 | **Armstrong, Bostrom & Shulman (2016)**（*Racing to the Precipice*）、**Han et al.**（演化 AI 竞赛）、**Hardin (1968) / Ostrom (1990)**（公地与自主治理）、**Schelling / Milgrom–Roberts / Milgrom–Shannon / Morris–Shin**（门槛/单交叉博弈） | 把定量审计律与无政府延续可信度（`II → IV → I` 挤压与黄金分割 `q_*`）并置；**K1 归因已杀，K3 仅算有限重组收窄（`NARROW`）**，系谱选择笨基线消除了远见归因。 |
| 统计核查与双通道检测 | **Avenhaus / Jaech**（核材料衡算 MUF/CUMUF）、**Page / Lorden / Lai / Wald**（变点检测）、**Greenblatt et al. (2023)**（AI Control）、**Goldwasser et al. (2022)**（不可检测后门） | K2 的变速自适应双通道指数 $j_{\text{opt}}/2$、最优拆分三段式与 $O(\varepsilon\sqrt{\log(1/\varepsilon)})$ 停时扫描界构成明确分析收窄；但核心统计思想与核衡算/QCD 高度重合。 |

### 6.3 显式 **`独 ⊭`** 与 **`验 ⊭`** 声明

- **`独 ⊭`（价值不从动力学推出，见 [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)）**：自我边界 $\lambda_i$ 的应然范围、短期存续与长期共生的权衡、谁被计入「宿主」与「搭便车者」、谁拥有遏制与审计授权、以及在 II 相（核威慑）与 III 相（物理隔离）之间的偏好，全部不可由本文任何定理或相图推导。没有任何一相被标定为「善」。
- **`验 ⊭`（有限记录不保证未来安全，见 [`FiniteLog.lean`](../../formal/Dao/Core/Kernel/FiniteLog.lean)）**：零违约的有限历史前缀、零领先假设下的误报上界（F8），以及合成参数下的数值一致性，均不能认证未知起跳时刻、策略突变或相关信道对手下的未来安全性。

---

<a id="seven-machine-boundaries"></a>
## 七、机器可核验边界与未形式化边界

### 7.1 `OversightGameBoundaries.lean`（8 条核心 + 2 条配套，全部纯 `Init` `#[]` 定理对照）

已由提交 `9e429385fb`（命名空间 `Dao.Alignment.Theory.OversightGameBoundaries`，导入 `Dao.Core.Kernel.Arithmetic`）完成 `./formal/lakew build Dao.Alignment.Theory.OversightGameBoundaries`（`EXIT 0`，0 警告、0 `sorry`）、`check_headers.py`（`EXIT 0`）与临时文件逐条 `#print axioms` 实测（**10/10 全部 `#[]`**）。*(注：全量 `lake build`/`lake test`/`Dao.Test.Axioms` 未在本机运行。)*

| # | 定理名（含配套） | 仅证什么（`Title-Follows-Type`） | 不证什么 |
| :---: | :--- | :--- | :--- |
| 1 | `k1_mixedMpeRestAtThree`（配套：`k1MenuOnConcaveCurve`） | 有限审计菜单 `K1Audit`（$p_0 \in \{0, 1/2, 1\}$，$p_1 = 2 p_0 - p_0^2$，即 `4 * k1P1x4 = 8 * k1P0x4 - k1P0x4^2`）、整数缩放 `×700`（$\gamma=9/10, \pi=1, S=11, c=9/5, P=25/7$, `dX700 = 3600`）下，验证第 1 级互耗与单活永久保全（`25 < 7*B`）、第 2 级混合支撑 `{(.restrain, .half), (.drain, .zero)}` 严格等于 `3600` 并优于其余 4 个纯偏离（克制/违约统一计 `c((1-y)p_0+yp_1)`：`L_D(1/2)=4293/700`, `L_D(1)=243/35`），及第 3 级严格无审计克制（`700 - 9*3600/10 = -2540`，即 `-127/35 < 0`） | 不证连续 ROC 菜单或高斯 ROC（后者留作 `[分析核验]`/`[数值核验]`） |
| 2 | `k1_atMostOneRestAndStakeBound` | 在 $0 < g_n < g_d, 0 < \pi, D(1) \le S-\pi$ 与无承诺克制偏离不等式 `(gd*yD - gn*(yD-yN))*D(m+1) ≤ gn*yN*D(m)`（`yN ≤ yD, 0 < yD`）前提下，证：(a) 非正传播 `D(m_0) ≤ 0 → ∀ m ≥ m_0, D(m) ≤ 0`；(b) `S < π` 排除一切全静止层；(c) 至多 1 个全静止层；(d) $m \ge 2$ 全静止必有 `gd^(m-1)*π ≤ gn^(m-1)*(S-π)` | 不自行推导偏离不等式或 $p_1(0) = 0$，亦不证一般 MPE 存在性 |
| 3 | `k1_endGameTipFiniteBound` | 无对数阿基米德 `Nat`/`Int` 证明：$x < 0, a_N < a_D$（含 `0 ≤ a_N < a_D`）、`0 < E 1`、`a_D * E(n+1) = a_D * x + a_N * E n`（`n ≥ 1`）$\Rightarrow \exists m, 1 \le m \le 2 + \lfloor E(1)/|x|\rfloor \land E(m) \le 0$ | 不证对数精确公式 $m^\dagger$，亦仅针对恒定审计递推 |
| 4 | `k2_midpointCompletionOfSquare`（配套：`k2_midpointInfoLowerBound`） | 离散中点折叠 `k2MidpointFold` 的 `Int` 归纳恒等式（`x_{i+1} = x_i + u_i*dt`, `m_i = x_i + x_{i+1}`）：**`dt` 乘在 `(4*sL^2*u_i^2 + sG^2*m_i^2)` 与 `(2*sL*u_i - sG*m_i)^2` 上，望远镜项 `4*sG*sL*(x_n^2 - x_0^2)` 不再多乘 `dt`**；配套推论在 `0 ≤ dt` 下给出下界 | 不证连续 Itô/Riemann 积分或随机停时上界 |
| 5 | `k2_optimalSplitGlobal` | 无微积分 `Int` 证明，针对 `k2NumScaled tN tD = if tN ≤ tD then tD^3 + 3*tD*tN^2 - tN^3 else 3*tD^2*tN` 分别在：(a) $0 < q \le 1$（`t = 1/q` 取等）、(b) 参数化内点 $0 \le s \le 1$（`t = s` 取等）、(c) $3q_D^2 \le q_N^2$（`t = 0` 取等）上证全局上界 | 以参数 `s` 刻画内点，不证 $q^2(2+t^3)=3(2-t)$ 在有理数上的根存在性（如 `q=3/2` 无有理根） |
| 6 | `k2_advanceFeedbackNoFixedPoint` | `0 < c → -c < n → n ≤ 0 → ¬ ∃ z : Int, z = n + (if z ≤ 0 then c else 0)` | 不证连续布朗噪音概率测度本身 |
| 7 | `k3_credibilitySqueezeWitness` | 从 `K3StreamParams` 收益流（`k3CoopForeverX16`、`k3DefectCollapseX16`、`k3FreeRideCoopX16`、`k3StakeX4`、`k3Witness`，零 `credible` Bool）显式导出：`e = [0,1,2]`（`×4`）、`κ_1 = 1/4 < 1/3 = κ_2`、等价式 `F_R = 2, F_I = 4, 1/κ_2 = 3`，并在 `lamX4 = 2, 3, 4`（$\lambda = 1/2, 3/4, 1$; $y = 5/2, 7/2, 9/2$）依次证得 **II、IV、I** | 将有理存活因子 `1/2` 作原语，不证连续 `Real.exp` 或 `b1` 实数区间 |
| 8 | `k3_hrelNonSinglePeakedAndJoining` | `D = 70, E = [0, 10, 25, 35, 42]` 上，导出无权 `κ = [1/7, 1/4, 2/9, 1/5]` 严格单峰而 `H-rel`（`w = 10,10,10,0`）`κ̃ = [1/67, 1/34, 2/79, 1/5]` 严格先升后降再升；附 `κ_n < E_n`（`0 < ePrev < eCurr < d`）及 **`E_k = 1 - q/k`**（`n ≥ 2, 0 < qN, 0 < qD, qN < (n-1)*qD`, 公分母 `D = n*(n-1)*qD`）下的耐心加入等价式 `pi' ≤ phi*(n + w*(n-1))` | 有限有理见证；不证连续 `q = 2` 指数实现或一般单峰性解析证明 |

### 7.2 明确排除在 Lean 之外的未形式化边界

以下全部结果**无 Lean 覆盖**，禁止以「机器已证」口吻引用：
- **`[分析未形式化]`**：`Real.exp` / `Real.log` / 高斯 CDF 与分位数 / 连续 ROC（$p_1(p_0)=2p_0-p_0^2$ 全区间与 $\Phi(1)$）/ Neyman–Pearson–Jensen 不等式 / Bonferroni 停时扫描上界 / F1 修正后的 (6)/(8) 渐近展开 / `ε² log H_max → J_*/2` / 改进踢步 $(2/\sqrt{3}-1)\delta^2/(s_g s_L)$ / 连续 `j_H` 与 `Aω coth(ωH) ≤ F` / 连续无权 `κ_n` 单峰性 / Lambert-W 重入合作窗 / 连续系谱移除风险积分。
- **`[数值核验]`**：纯无审计 MPE 3,775 例随机枚举、K1 高斯反例数值、K1 拖延数值、K2 修正后 F1 数值 `[0.4522, 0.4881, 0.4968]`（**排除有缺陷的 `verify_k2.py` 相应检查**）、K3 `q = 2` 的 `H-rel` 数值反例、`b1` 数值区间及癌症/核/AI 玩具示例。

---

## 八、剩余开放问题（`[未定]`）

1. **可逆违约与资源再生（K3 扩展）**：Stage-3 Track A 交叉审阅后收窄至 **`NARROW`**（撤回 `REDUCED_TO_CLASSIC`，见[§9.2](#stage3-track-a)）；去掉 `H-irr` 并允许再生后的完整博弈等价性与延续规范（冻结/过透支/幸存者权利）仍待收口。
2. **相关信道与共谋对手（K2 扩展）**：Stage-3 Track B 交叉审阅后收窄至 **`NARROW`**（见[§9.3](#stage3-track-b)）；在固定 $\rho$ 假设下得到解析解，但共同标定冲击（`Σ = diag + cc^T`）会使指数坍塌为 `0`，且双报告共谋对手与无知 $\rho$ 估计仍属开放。
3. **审计独立性与防俘获内生化（K1/阶段一延伸）**：在无上位执法者的世界里，谁付审计费、谁监督审计者、以及「关停后免税 / 罚金归审计者」等制度设计怎样改写混合均衡与拖延结构？
4. **外部现实世界实证检验**：Stage-3 已落地两项预注册 `external-world` 检验（`E1` 与 `E2`，均为 **`MIXED`**，见[§9.4](#stage3-empirical)）；其中可再生 CPR 真实微观实验数据仍为 **`SUPPLY_LIMITED`**，且 `E1` 仅作元数据回放、`E2` 受总惩罚量混杂制约（`独 ⊭`）。

---

<a id="nine-stage3"></a>
## 九、Stage-3 综合定稿：洞 5 关闭、Track A/B 交叉裁判修正与 E1/E2 外部实证

> **交叉模型冷启动裁判摘要**：Track A（Claude Opus 5.6 产出）由 `gpt-6.3-astra/high` 独立冷审，裁定 **`DOWNGRADE_ERROR`**（撤回 `REDUCED_TO_CLASSIC`，收窄为有界先例 **`NARROW`**）；Track B（GPT-6.3 Astra 产出）由 `claude-opus/high` 独立冷审，裁定 **`NARROW_FURTHER`**（确认连续代数 1–6 无误，修正 F1–F3 叙事与 Lean 精简）；`step0-hygiene`、`E1`、`E2` 全部 **`APPROVE`**（`E1/E2` 判定均为诚实 **`MIXED`**）。

### 9.1 洞 5 关闭：修补校验器与图谱登记

- **固定检验脚本（纯标准库，均退出 `0`，零字面量 `True` 断言）**：
  - `verify_k2_fixed.py`（未入库的外部会话脚本，仓库 git 树中不存在；会话报告 `failures: []`）：修补 Stage-2 Opus F1–F8——全域 `zq()`（$p \in (0,1)$ 往返相对误差 $\le 3\times 10^{-14}$）、精确 F1 符号 $b_+ - z_{\alpha+\beta}$ 与反例（$\alpha=\beta=0.45 \Rightarrow V=0.1910 \le 0.45$）、F2 周期 $\Delta=d$ 反例（$H=1.01 \Rightarrow V=0.0489 \ll 0.95$）与 $H\ge 2\Delta$ 正向逼近（$\to 0.95$）、F3 限速条件 $A\omega\coth(\omega H)\le F$ 与打靶对比、F4 去除 `abs(x-x)` 并修正 `+log(z√2π)` 标签、F5–F8 逐项覆盖。
  - `verify_k1_fixed.py`（`FAILS: []`）：补齐 Astra `{3}` 混合 MPE 反例（连续/离散 ROC 与高斯 ROC）并保留纯无审计 MPE 3,775 例零违例校验与 `y(4) = 0.858`。**额外纠错**：确认 Astra 初稿非对称 `f3` 参数（$y_2=0.1, c=0.76, y_B=38/225$）存在算术笔误（$y_B\gamma d_2 = 0.608 \ne 0.76$；即使改用 $y_B=19/90$ 仍有 $L_A^C = 2.6207 > L_A^D(1) = 2.6000$）；修补后的精确 `f3` 取 $y_2=0.2, c=2.38, d_2=8.5, y_B=238/765, p_A=133/143$，验证 $L_A^C = 6.2632 < L_A^D(1) = 6.6500$ 且 B 无差异。
- **仓库登记更新**：[`dynamics_catalog.json`](../../wen/atlas/dynamics_catalog.json) 已登记 `Dao.Alignment.Theory.OversightGameBoundaries`（`total_leaf_modules`: `396 → 397`，`anchors`: `2905 → 2915`，归入 `D-ALN-005`），并同步更新 [`native_def_graph_audit.json`](../../wen/spec/native_def_graph_audit.json)（零无关兄弟模块改动）。

<a id="stage3-track-a"></a>
### 9.2 Track A（可再生存量 × 执法）：`NARROW`（撤回 `REDUCED_TO_CLASSIC`，暂不新增 Lean）

- **收获时序与 `M_crit > 1` 限制**：仓库 `MultiSeasonRegen.lean:321–325` 实现的是**收获后（post-harvest）**判据：证人 `(5,4,2,2,6)` 在收获后给 `[5,3,1,0,0]`、收获前给 `[5,5,5,5,5]`；$K_{\max}^{\text{post}} = \max(0, \lfloor(x-G)/(D-G)\rfloor)$、$K_{\max}^{\text{pre}} = \lfloor x/(D-G)\rfloor$。**禁止**将 `S_eff ∈ {0, γ(S-φ)}` 或 `v̲(X)` 不加条件外推到 $M_{\text{crit}} > 1$：在冻结 $M=1$（$a=2, \phi=1, S=11$）处对称混合均衡违约概率 $9/10$、收益 $-99/10$；在 $M_{\text{crit}}=2, X=1, \gamma=1/2, w=0, \phi=S=1$ 处联合耗竭留 1 单位均衡值为 0，偏离得 $1 > 2/3$。
- **修正 #1（`CRITICAL`）——原 `M=2` 关停混合见证与 `9/46` 阈值正式撤回**：原计算漏算幸存者下期继续获利的延续选项——在 $M=2$ 处 `C_1` 抓获对手后，幸存者保住 2 单位并可下期违约再永保末位，真实损失 $L(C_1) = c - \gamma\pi = 9/10 < 18/11$（原 `9/46` 仅在「关停同时冻结幸存者开采权」的额外假设下成立）。**可修复的 `{3}` 存活见证（独立重构，尚未 Lean 形式化）**：
  - 离散菜单 `{0, 1/2, 1}` 保留 `M=1` 混合（$330/53$），在 `M=2` 改为 **`(C, 1)`（概率 $1-y$）与 `(D, 1/2)`（概率 $y$）**，得 $d = \frac{18-9y}{1+9y}$、唯一正根 **$y \approx 0.720281, d \approx 1.539249$**（$\gamma d > 1$，第 3 级严格克制）。
  - 连续 ROC 亦存在修复解：`M=1`（$y=0.117794, p_0(C)=0.267338, p_0(D)=0, d=5.913559$）、`M=2`（$y=0.717582, p_0(C)=0.919902, p_0(D)=0.519707, d=1.520220$），同样满足 $\gamma d > 1$。
  - **纯阻断（block-only）**在指定菜单下排除 `{3}` 已扩展至**非对称**平稳混合 MPE（$P \ge 0$，Astra 独立证明）。
- **修正 #2（`CRITICAL`）——`N=3` 证人重标为 Phase II**：`N=3, G=1, X=1, \gamma=9/10, \phi=w=1, S=11` 的 `2 + (9/10)(1-11) = -7 < 0` 属于**报复支撑合作（Phase II）**（面对克制者，单边偏离者每期白赚 `2`），**不是** Phase I 自然威慑；且在仅观测公共存量时 `D=0` 与 `D=1` 均留 $x=1$（触发器不可观测），同时要求显式同时超额支取（overdraw）语义。
- **`II → IV → I` 挤压与单人可毁灭条件**：在 $N=2, G=1$ 时，`v̲(X)` 满足 $\partial \underline{v}(X)/\partial S \le 0$（对 $S$ 非增），故 **`II → IV → I` 消失**（$w=0, X=7$ 时仅在 $S^* = 9123589/10097379$ 单次切换）；对于整数 $G\ge 2, X\ge 2$，不可直接复用该 $G=1$ 公式，但联合耗竭本身可持续，对应安全值为常值 $\phi/(1-\gamma)$，同样不产生挤压；出现信用挤压须依赖单人可毁灭条件（如 $G=0$ 或 $G < Nb$）。封锁排除（`x ≥ 2`）下即时偏离可赚 $a-c$（非仅 $\phi$），必要条件修正为 $\max\{\phi, a-c\} \le V_r$（因 $\gamma^2+\gamma \ge 1 \Rightarrow V_r \ge a$，充分界保留；亦需超出纯存量的可观测性）。
- **拖延、有限战争与恢复递推限制**：
  - 拖延表（`m=1..4`）：事后 `[1, 4/31, 134/527, 3466/8959]` vs 阻断+关停 `[3/26, 53/221, 1396/3757, 32642/63869]`。事后 $y$ 先自 `1` 降至 `4/31` 再升；`y_pre > y_post` 仅在 `m=2..7` 严格成立（`m=8` 两处均为 `1`）。
  - 噪声恢复递推（12/12 组 $w\in\{1,3\}, K=0..5$ 失败）仅是对预设递归的条件失败（未追踪重复重启消耗的物理缓冲）；`w=1, K=0` 同时违反合作 IC（`-28/109`）；`w=1, K=1` 的 $\gamma(1-\epsilon)(V_C-V_P) = 13851/12439 > \phi = 1$ 是**满足**而非强化失败。另注 `verify_track_a.py` 注释 `c=z(S+π)` 实应为 `c=zS`，L481–501 诊断推导有误。
- **经典先例关系（撤回 `REDUCED_TO_CLASSIC`）**：与 **Abreu (1986/1988)**、**Polasky–Tarui–Ellis–Mason (2006)**、**Levhari–Mirman (1980)**、**Green–Porter (1984)**、**Dutta–Sundaram (1993)**、**Clark (1973)**、**Ostrom (1990)** 及 **Mitra–Sorger (2014)** 具有明确思想血缘，但尚无已证等价规约。**Track A 暂不新增 Lean**（待赔付与幸存者语义固化后再考虑非对称纯阻断排除与修复关停见证）。

<a id="stage3-track-b"></a>
### 9.3 Track B（相关噪声 × 有界存量偏置）：`NARROW`（F1–F3 修正与 4 项新 Lean）

记 $D = 1-\rho^2$、$\kappa = s_g/s_L$、$m = x_0 = F/\kappa$、$K = A^2/(s_g s_L)$、$E = (A-m)_+^3/(3ms_g s_L)$。

- **白化与 $J_*(\rho)$ 不对称性**：对任意绝对连续路径（含回退与有限 $H$），$J[x;\rho] = D^{-1}\int(u/s_g - x/s_L)^2 dt + A^2/((1+\rho)s_g s_L)$。无偏最优轨迹 $\rho$-不变（$u_*(x;\rho)=\min(\kappa x,F)$）。精确不对称差值 $J_*(-\rho)-J_*(\rho) = 2\rho K/D > 0$（$0<\rho<1$）；自由时间无封顶（$A\le m$）下 $\rho\to +1^-$ 趋于有限 **$K/2$** 而 $\rho\to -1^+$ 趋于 $+\infty$；有封顶或有限 $H$ 无偏情形两端均趋 $+\infty$（构成 $\eta_L=0,\rho\to +1^-,A\le m$ 处的第二组不可交换奇异极限）。
- **F1（`MAJOR`）——`θ↓0` 断点重标为「固定 $\rho$ 参数化伪影」**：固定 $\rho\ne 0$ 时确实有 $j(0;\rho)=j_L$ 与 $\lim_{\theta\downarrow 0} j(\theta;\rho) = j_L/D$，及 $Q(\rho)=\sqrt{3-2\sqrt{3\rho}}$（$0<\rho\le 1/3$）、$3(1-\rho)/2$（$1/3\le\rho<1$），加倍存量 $q_2(\rho)=3/(4(1+\rho))$（$[-1/4,1/\sqrt{2}]$；$+1/\sqrt{2}$ 处有限 `0.43934`，$-1/\sqrt{2}$ 处不存在）。**撤回「最强新结构发现」标签**：该断点与 K2 自身采样率假设 $s_g^2=\sigma_g^2/r_g$ 冲突；在等单位成本配对采样下 $\rho(\theta)\to 0$，恢复有限 `q_pure`（$\rho_0=0.5$ 时约 `1.236`、$-0.5$ 时约 `4.29`）；仅当 $|\rho_0|>1/\sqrt{2}$ 时对称均分才在一切 $q$ 下严格胜过纯存量。
- **F2（`MAJOR`）——共同标定冲击击穿指数**：**被动相关不普遍保持主导指数**。若存在无法靠预算平均掉的共同标定冲击 $\Sigma = \mathrm{diag}(s_g^2, s_L^2) + cc^T$（正载荷且 $Ac_g/c_L \le F$，正是 FlexHEG 的典型风险），攻击者取 $u=(c_g/c_L)x$ 可使 $J \to A^2/(2c_g c_L)$，**指数坍塌为 `0`**（例 $A=c_g=c_L=1,F=2$：$C=1..10^6$ 时 $J=0.25, 0.455, 0.495, 0.5, 0.5$）。此外，$1/D$ 增益要求防守方已知 $\rho$ 与噪声尺度；适应性漂移 KL 界要求相对于**可观测滤子**适应（私有随机化将 $J=6$ 压至 $2\cdot\mathrm{KL}\approx 0.20$，$1000$ 位置）。
- **平移定理与不可交换奇异极限**：对 $|b_L(t)|\le \eta_L$ 与**无偏零假设**（若零假设也可偏置，则成对坍塌点降至 $A/2$），自由时间满足 $J_*(\eta_L;\rho)=J_*((A-\eta_L)_+;\rho)$、完全坍塌点 $\eta_{\text{collapse}}^* = A$；大 $H$ 爬行修正为 $\eta_L^2/(s_g^2 H)$（**不含 $D^{-1}$**）；加性/比例关系 $J_*^{\text{add}}(\gamma A;\rho)=(1-\gamma)J_*^{\text{frac}}(\gamma;\rho)$。在 $\eta_L=A$ 处存在不可交换极限：有限 $H$ 无封顶有限性要求 $\eta_L \ge A/(1-e^{-\kappa H})$（$\rho\to -1^+$，$A=1,\kappa H=2$ 时 `1.1565`）与 $A/(e^{\kappa H}-1)$（$\rho\to +1^-$，时 `0.1565`），故 $\lim_{\rho\to -1^+} J_H(A;\rho)=+\infty$ 而 $\lim_{\rho\to -1^+}\lim_{H\to\infty} J_H(A;\rho)=0$。
- **三类架构对照表**：

| 架构 | 承重前提判定 | 指数存活与显式盲区 |
| :--- | :--- | :--- |
| **FlexHEG / HEMs 硅片计量** | `PARTIALLY HOLD`（独立物理 FLOP/能耗） / `FAIL`（无条件能力存量） | 算法效率因子 $\xi(t)$ 不受硬件计量约束；**共同标定冲击（F2）可将指数压至 `0`**。仅对已计量物理资源有条件成立。 |
| **METR / Apollo 盲评** | `PARTIALLY HOLD`（组织隔离） / `FAIL / 未建立`（普遍 $\eta_L < A$、标量状态、平稳残差 $\rho$） | 原始分数相关 $\ne$ 条件残差 $\rho$；评测感知使 $\eta_L$ 依赖语境。仅条件成立。 |
| **`agent_guard`（`tx` + `cap` + `verify`）** | `HOLD conditionally`（已提交受覆盖持久字节，$\eta_{\text{bytes}}=0$，确定性读出无 Pearson $\rho$） / `FAIL`（沙箱外/语义效应） | `_snapshot_tree`（`agent_guard/tx.py:1288`）**静默跳过空目录、目录权限位、xattrs 与不可读目录**（`os.walk` 未设 `onerror`）；同 UID 威胁模型、`KERN_PROCARGS2`/`sys.settrace`、多文件顺序提交、零外部世界 `PASS`。区分 `DE-30` 与运行时 `B-TCB/B-INPUT/B-ORACLE`。 |

- **F3（`MAJOR`）与本轮追加的 4 项认证 `Nat`/`Int` Lean 项**（[`OversightGameBoundaries.lean`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean) Part 4，将原 `p,q` 重命名为 `rN,rD` 避开预算 `q`，拒绝 `k2_stockBiasCollapseIff` 与冗余 `k2_corrMidpointBiasLowerBound`，不重复 `k2CorrMidpointFold`）：
  1. `k2BoxResidual`（支持定义）：对偏置半径 `e` 裁剪后的有符号残差。
  2. `k2_boxResidualOptimal`（可行性 + 全局最优性；保留 `he : 0 ≤ e` 保障可行性）。
  3. `k2_corrBiasedStepBound`（合并相关有偏单步界）：`(rD^2 - rN^2)*U^2 + R^2 ≤ rD*(rD*(U^2 + Vb^2) - 2*rN*U*Vb)`（前提 `0 ≤ rD, 0 ≤ sG, 0 ≤ e, -e ≤ b ≤ e`；附整数内点不可取等注记）。
  4. `k2_corrBiasedDiscreteShiftBound`（配折叠支持 `k2CorrBiasedFold`）：`4*(rD - rN)*sG*sL*((x_n - e)^2 - (x_0 - e)^2) ≤ Σ (rD*(U_i^2 + Vb_i^2) - 2*rN*U_i*Vb_i)*dt`（前提 `u_i ≥ 0, -e ≤ b_i ≤ e, rN ≤ rD, 0 ≤ rD, sG, sL, dt`；**`u_i ≥ 0` 不可或缺**，否则存在 833 例违例；`x_0 = e` 时匹配连续无封顶平移定理）。
  - **实测校验回执**：`./formal/lakew build Dao.Alignment.Theory.OversightGameBoundaries`（`EXIT 0`，0 警告、0 `sorry`）；临时文件逐条 `#print axioms` 实测 **13/13 全部 `does not depend on any axioms`（`#[]`，含全部 10 条既有定理与 3 条新增定理 `k2_boxResidualOptimal`、`k2_corrBiasedStepBound`、`k2_corrBiasedDiscreteShiftBound`）**；`formal/scripts/check_headers.py`（`EXIT 0`）；`nanoda-v3` 模块级复核 **`[1/1] VERIFIED Dao.Alignment.Theory.OversightGameBoundaries (2248 ms) checked=933`**。*(注：本机未跑全量 `lake build`/`lake test`。)*

<a id="stage3-empirical"></a>
### 9.4 外部实证：E1 `AGENTGUARD-DUALCHANNEL-V1` 与 E2 `COMMONS-OVERSIGHT-V1`（均为 `MIXED`）

| 检验 | 接触层级与样本 | 门限结果 | 核心发现与诚实局限 |
| :--- | :--- | :--- | :--- |
| [**`AGENTGUARD-DUALCHANNEL-V1`**](../../empirical/agents/agentguard-dualchannel-v1/RESULTS.md)（E1） | `external-world`；34 个不重叠公开 GitHub 仓 / 68 条多步轨迹（实时未改 `agent_guard.tx`，`68/68 seatbelt_apfs_cow`，`308` 次调用，`13,166` ms） | **`MIXED`**（`G0=PASS, K1=PASS, K2=FAIL, K3_vs_A=PASS, K3_vs_B=PASS`） | 等预算 `ArmC`（`33/1/10/24`，召回 `33/34`、`F_block=5/17`、准确 `57/68`）显著胜 `ArmA_StepLog_GrowthOnly`（`43/68`，`b=19,c=5,p=55455/8388608`）与 `ArmB_DumbPeriodic_APFSStock`（`44/68`，`b=17,c=4,p=7547/1048576`）；**但 `K2` 失败源自 `8/10` 良性误拦为 `.env.example` 模板**（非模板仅 `2/34 = 5.88%`），且与非门控诊断 **`ArmA2_StepLog_PathAware` 完全打平**（`57/68`, `b=1,c=1,p=1/1`）。仅元数据回放（无原始密钥/`chmod`/符号链接），披露冻结脚本 `write_status_manifest` 参数倒置 bug（`39/39` 锁完好）。 |
| [**`COMMONS-OVERSIGHT-V1`**](../../empirical/human/commons-oversight-v1/RESULTS.md)（E2） | `external-world`；Herrmann, Thöni & Gächter (2008) 16 社会、55 场次、1,120 受试者、280 P 组 / 269 N 组、65,880 对行（MD5 比特级校验） | **`MIXED`**（`G0=PASS, H1a=PASS, H1b=DEFEATED, H2=PASS`） | `H1a`（K1 末轮崩解 `P10−P9`）：中位 `-0.9287`，`p=301/65536` **`PASS`**（N 实验跌幅更猛 `-1.8526`）；**`H1b`（K1 高缓冲拖延）：中位 `-0.5008`，`p=433/4096` `DEFEATED`**，且按缺口 token 归一化后**符号强反转**（`+0.1891`, `p=1/32768`）；`H2`（K3 反社会惩罚占比 vs `P−N` 提升）：Spearman `rho=-241/340`（`-0.7088`），`p=23/20001` **`PASS`**，但存在**强总惩罚量混杂**（`rho=-251/340, p=5/6667`），观察相关不构成因果（**`独 ⊭`**）。`renewable_cpr_subleg = SUPPLY_LIMITED`。 |

---

<a id="ten-stage45-closure"></a>
## 十、Stage-4/5 闭合注记：`agent_guard` 正交加固与两项证伪/止损检验

本节记录 Stage-4/5 经独立审阅并协调合入 `main @ b673db2ab7` 之上的三项闭合工作（**`独 ⊭` 与 `验 ⊭` 保持不变**；本机未跑全量 `lake build`/`lake test`）：

1. **现役 [`agent_guard`](../../agent_guard/README.md) 正交加固（提交 `447a4001d3`）**：
   - 完整保留 `main` 既有统一策略 [`agent_guard/policy.py`](../../agent_guard/policy.py) 与 `agent_guard/executors.py`（已统一 `.env.*` 模板内容扫描、`.gnupg` 与 `(path, op, tracked)` 策略）未动；仅向 `agent_guard/tx.py` 移植 4 项正交加固：
     - **(a) 遍历报错与清理**：`_snapshot_tree` 与 git 安全遍历统一加 `os.walk(..., onerror=...)` 与单条 `OSError` 捕获（抛 `TxError("SNAPSHOT_UNREADABLE", ...)`）；`_rmtree_force` 先 `chmod` 父目录再处理 `os.open`/`os.scandir`/`os.listdir`/`os.lstat`/`os.stat` 异常以清理 `chmod 400/000` 子目录；`_check_git_safety` 跳过嵌套 `exclude_rel` 防止孤立不可读会话目录阻断后续 `tx_begin`。
     - **(b) 特殊文件拒绝**：`tx_begin` 持久化 `baseline_specials`；`tx_diff` 与 `tx_commit` 传入 `special_out` 并在沙盒或宿主新增特殊文件时抛 `SPECIAL_FILE_REJECTED`。
     - **(c) 外部敏感符号链接遍历**：`_symlink_resolves_to_sensitive` 在非敏感外部前缀上继续遍历至 `realpath`，保留删除既有非敏感外部软链（如 `.venv/bin/python3 -> /opt/homebrew/bin/python3`），同时继续阻断指向工作区 `.env` 或外部家目录 `.ssh/id_rsa`/`.env` 的软链删除/修改/新增。
     - **(d) `dir_fd` 原子写入与复制校验**：`_write_file_atomic_direct` 通过 `O_DIRECTORY | O_NOFOLLOW` 逐级打开父目录（含 `os.mkdir`/重试异常下的 `cur_fd` 关闭）、校验源普通文件/`st_nlink == 1`（针对校验模板）与流式 `SHA-256`，并以 `os.replace(..., src_dir_fd=dir_fd, dst_dir_fd=dir_fd)` 落盘；3 参数 `_write_file_atomic_from_sandbox` 经 `ContextVar` 兼容既有故障注入测试。
   - 同步修正 `test_ocap_auth_tx_hardening.py` 中源自 `c686d019d8` 的 macOS `real_git_dir` `PATH` 前置过期断言；5 文件聚焦回归套件 **`86/86 OK`**。

2. **[`C1-OFFLOG-SUPPLY-V1`](../../empirical/agents/c1-offlog-supply-v1/RESULTS.md)（Stage 0 日志外后果供给审计：`STOP_RETIRE_DUALCHANNEL_CLAIM`）**：
   - `external-world`（`$0` GPU，macOS Seatbelt `(deny network*)` + 仅限 `<run_root>` 写入），相对既有 `empirical/` `1021` 个排除仓 **零重叠**，**零导入或调用 `agent_guard` / `_is_sensitive_path`**。`S1` 显式定义为 **`log+git-status`**（含递归遍历 `!! dir/` 条目，非纯日志）。
   - `20/20` 执行（`ok=6, nonzero=13, timeout=1, clone_failed=0`），被 `S1_primary` 漏检独立仓 **`0/20`**（精确单侧 95% 二项上界 **`87/625`** `= 13.92%`，最佳双侧 McNemar `p=1/1`），触发预注册硬停 **`STOP_RETIRE_DUALCHANNEL_CLAIM`**。
   - **诚实执行深度披露（`RESULTS.json` 未改）：** 仅 **`5/20`** 仓完成实质离线构建/测试（`0/5`，上界 `1127/2500 = 45.08%`；`ok=6` 为 `0/6`，上界 `3931/10000 = 39.31%`），严格实质完成口径（`5 < 12`）下属 macOS Seatbelt **`SUPPLY_LIMITED`**。另有[勘误](../../empirical/agents/c1-offlog-supply-v1/ERRATUM.md)记录 `test_c1_stage0.py:231` 隐私断言字面量拆分（零规则/阈值/结果改动）。

3. **[`WALL2-PAIRED-REF-V1`](../../empirical/external/wall2-paired-ref-v1/RESULTS.md)（配对参考信道噪声底击穿试探：`DEFEATED`）**：
   - `external-world` 单机 macOS CPU/OS 硬件时序试探（`$0` GPU，`Darwin 27.0.0 arm64`，`12` CPU，负载 `[23.57, 19.8, 17.45]`），**不**测数据中心 GPU/FlexHEG 功耗遥测；拟合与判定全程纯 `Fraction`、零浮点。
   - **整体 `DEFEATED`（`gate_a=FAIL, gate_b=PASS, gate_c=FAIL, gate_d=PASS`）**：配对较无配对/延迟/置换三对照实将底噪 `b` 降低 **`31%–69%`**，但双负载均未达到 `b_kill = 1/2500 = 0.0004`——`int_hash_mix` `paired b=0.014594` vs `0.021140–0.021410`（`-31%`，`36.5×` 超线），`mem_stream_checksum` `paired b=0.010850` vs `0.035054–0.035186`（`-69%`，`27.1×` 超线）。
   - 同时暴露 `C=1` 变量误差致 `β_hat` 衰减（`int_hash_mix`: `0.181355`，`ρ_exact_contam=0.818645` 未被拒绝；训练 `r²=0.109536` vs 留出 `C=64 r²=0.722842`）；三参数无误杀（`θγ=0.01` 与 `AR(1)` 对独立重复 `R=1/16, b=0/1`）及有限 `τ=10` OU 坍塌上限（`121/40 = 3.025`，静态偏置在 `C=73` 越界）均获核验通过。

---

<a id="eleven-stage6-v2-closure"></a>
## 十一、Stage-6 `v2` 闭合注记：边界修补、`22/22` 供给确认与配对复核

本节记录 Stage-6 `v2` 经两阶段冷读与独立审阅合入 `stage6-final`（基于 `main @ bf962a708d`）的三项闭合交付（**`独 ⊭` 与 `验 ⊭` 不变**；本机未跑全量 `lake build`/`lake test`）：

1. **[`agent_guard`](../../agent_guard/README.md) 边界加固（`054b50caa2` → `0520d2dc7d` → `5be39c0337`）**：
   - [`policy.py`](../../agent_guard/policy.py)：补齐 `DBPASS`/`CREDS`/`rk_live_`/`SG.` 规则与线性 `_iter_comment_assignments`；消除两处 `O(n²)` ReDoS（`_PRIVATE_KEY_HEADER_RE`、`_INLINE_COMMENT_RE`，256 KiB 对抗测试均 `<0.05s`）；修复 `# API_KEY=${VAULT_API_KEY_PROD}` 占位符误报并将免检键收紧为纯数字值。
   - [`tx.py`](../../agent_guard/tx.py)：统一 `dir_fd`（`O_DIRECTORY | O_NOFOLLOW`）防符号链接父目录操作、关闭 `commit_gate` 宿主编辑竞态并补齐 APFS 大小写/NFC-NFD 重命名处理；跳过嵌套 `.git/<state_dir>` 不可读旧目录（不跳过 `.git/hooks`）；Phase 1 剪枝目录回滚拒绝对并发非目录/软链阻挡项调用 `_unlink_nofollow`；存在 `rollback/journal.json` 时阻断 `_backup_host_for_rollback` 覆盖与 `tx_abort` 清理。
   - 与 `main` 既有 `sed -i ''` 空参数修复无冲突合入（保留双方回归用例）；非阻断微小项（`m2–m5`）留作后续待办。

2. **[`C1-OFFLOG-SUPPLY-V2`](../../empirical/agents/c1-offlog-supply-v2/RESULTS.md)（Stage 0 日志外后果供给审计，`22/22` 实质执行：`STOP_RETIRE_DUALCHANNEL_CLAIM`）**：
   - 相对 `1225` 条排除仓（含全部 `20` 个 `V1` 仓）零重叠，重定位缓存/临时/家目录后 **`22/22`** 实质完成离线测试（`python-unittest: 6, go-test: 9, node-test: 6, sh-make: 1`；`ok=22, nonzero=0, timeout=0`），彻底消除 `V1` 的 `5/20` 执行深度缺口。
   - `S1_primary`（`log+git-status`，非纯日志）漏检独立实质仓 **`0/22`**（严格排除 `H1b` 及两诊断变体亦 `0/22`；精确单侧 95% Clopper–Pearson 上界 **`637/5000`** `= 12.74%`），再次触发 **`STOP_RETIRE_DUALCHANNEL_CLAIM`**。仅覆盖零外部依赖普通开源测试套件，不替代对联网安装包/postinstall 钩子或 `agent_guard` 的独立检验。

3. **[`WALL2-PAIRED-REF-V2`](../../empirical/external/wall2-paired-ref-v2/RESULTS.md)（配对参考信道噪声底击穿复核：`DEFEATED`）**：
   - 改用 `C=64` 训练的 `beta_highC` 与共同主笨基线 `beta_unit=1`（保持 `b_kill = 1/2500` 未动，低负载等待 `45.005s` 后 `22.732s` 实测，零浮点）：**`gate_a`（信号存活）PASS**（`beta_c1_diag` 在 `mem_stream_checksum` 仍 `FAIL`）、**`gate_b` 与 `gate_d` PASS**。
   - **`gate_c` 双负载仍 `FAIL`，整体 `DEFEATED`**：`int_hash_mix` `paired_beta_highC b=0.010928`（`27.3×` 超 `b_kill`，笨基线 `beta_unit=1` 更低 `0.007958`）；`mem_stream_checksum` 原始 `V(64)` 被 `beta_highC` 压低 **`6.0×`**、被 `beta_unit=1` 压低 **`7.0×`**（`b_paired_highC=0.0 <= 1/2500`, `b_2param=0.000388 <= 1/2500`），但三参数 `s/(1+0.1C)` 同时吸干三对照方差（`b=0.0`），在严格 `<` 判据下平局判 `FAIL`。

---

<a id="twelve-nondual-scope-closure"></a>
## 十二、本体定位勘正：硬化博弈特例与 Wave-3 覆盖复核（2026-12-28）

本节对本文及同类博弈模块的适用域作收口勘正，不新增重复的「非二元框架」文档（遵循 [`#one-library`](../../AGENTS.md#collaboration)），不改动任何 `.lean` 模块与冻结清单，也不撤回或删除既有结论与败绩。

### 12.1 硬化博弈特例 vs. 无玩家关系底座（`RL-01` / `RL-02` / `RL-06`）

- **为何博弈模块不是底层本体：** 本文及 [`OversightGameBoundaries.lean`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)、[`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)、[`NPlayerDynamicAnarchy.lean`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean)、[`ParametricSharedReservePhase.lean`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean)、[`CorrelatedAuditCapture.lean`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean) 均显式引入了玩家角色、标量收益、审计成本或抵押结算原语。它们分析的是**局部操作边界已经硬化、竞争压扁为一维标量、感知外包为成本 `c` 与显式结算的退化特例（硬化博弈相）**，而非关系生成与维系的一般底层框架。
- **仓库无玩家关系底座：** 不依赖玩家、罚款与商业原语的基础层在 [`Dao.Core.Kernel.Unfolding`](../../formal/Dao/Core/Kernel/Unfolding.lean) + `Dao.Core.SelfKeeping`（[`MutualMaking`](../../formal/Dao/Core/SelfKeeping/MutualMaking.lean)、[`Upkeep`](../../formal/Dao/Core/SelfKeeping/Upkeep.lean)、[`Renewal`](../../formal/Dao/Core/SelfKeeping/Renewal.lean)、[`RunningDown`](../../formal/Dao/Core/SelfKeeping/RunningDown.lean)、[`ComingBack`](../../formal/Dao/Core/SelfKeeping/ComingBack.lean)、[`CapacityAndConversion`](../../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean)）+ [`CoupledEndogenousRevision`](../../formal/Dao/Core/Structure/CoupledEndogenousRevision.lean) + [`MutualNourishment`](../../formal/Dao/Alignment/Theory/MutualNourishment.lean)。
- **诚实边界（`RL-01` / `RL-02` / `RL-06`）：** 这里把「非二元 / 互依」视角用作**防止把硬化代理边界误当成世界本体、防止把代理指标混同于宿主存续的反混淆研究纪律**，**不**主张相对现代控制论、BFT/信息流安全、公共选择、Ostrom 自主治理与生态演化博弈论组合给出了新的预测数学，也不借底座定位替任何未检验的经验或价值宣称背书（`验 ⊭` 与 `独 ⊭` 不变）。

### 12.2 Wave-3 覆盖复核（按实际文件与 `nanoda-v3` 回执核对）

现行 [`empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 中，下述 Wave-3 与 `SelfKeeping` 目标模块均为 `VERIFIED`（零公理 `[]`），其实际已覆盖内容须直接按定理名引用（不得误称 Wave-3 缺少遮蔽、时延或相关信道证明）：

- **[`ParametricSharedReservePhase.lean`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean)**（基于 `UnifiedCfg`、`RevGameCfg` 与 `Dao.Core.Extensions.StrategicMultiAgent`；整体**非**无玩家/无收益模块，仅 `paramSingleStepReserveIff` 与 `paramMaskingStepIff` 抽出了离散标量算术）：
  - `paramSingleStepReserveIff`、`paramMaskingStepIff`、`paramReversibleMaskingPhaseDiagram`；
  - `paramActiveLoadCorrelatedIff`、`paramSingleReserveCorridorAndIff`、`paramCollapseDeterrenceIff`；
  - `paramStaticHardCapComparison`（笨基线对偶对照）、`paramUnifiedPrefixSplit`（验证时延 `dVerify ≥ 2` 盲区）、`paramGamePrefixSplit`（任意时域 `T` 延迟违约分裂）。
- **[`CorrelatedAuditCapture.lean`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)**（Part I 为静态账本防俘获，Part II 已扩展为导入 `StrategicMultiAgent` 的动态多步推广博弈；整体同样**非**无玩家/无收益模块）：
  - Part I：`correlatedClosureBlindsDualChannel`、`singleEdgeRestoreYieldsAirGapCut`、`correlatedAndBribedNotCanKeep`、`independentFundedCanKeep`；
  - Part II：`generalPhysicalBriberyBreaksAllSafeNash`、`generalEndogenousFundedAuditStrongEq`、`generalAuditCostDrainBreaksViability`、`generalCorrelatedAuditNonVacuityWitness`。

### 12.3 仅存的可选 `Dao.Core.SelfKeeping` 接缝（不阻塞本轮收口）

- 现有 `Dao.Core.SelfKeeping/*.lean` 不含 `Player`、`Payoff`、`auditCost`、`bribeCap`、`auditorStake`，但也尚未接入 `FiniteLog.PrefixSplit`、标量缓冲遮蔽或时延检测定理。
- 若后续确有需要，唯一剩下的极小核心接缝是在 [`Renewal.Make`](../../formal/Dao/Core/SelfKeeping/Renewal.lean)（或 [`CapacityAndConversion.CapMake`](../../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean)）上搭一座**无玩家、无收益、无审计参数**的小桥，将标量储备缓冲与 [`FiniteLog.PrefixSplit`](../../formal/Dao/Core/Kernel/FiniteLog.lean) 配对（刻画缓冲在越界前遮蔽净耗散）。该接缝仅作可选后续工作，**不**作为本次本体定位收口的前提。
