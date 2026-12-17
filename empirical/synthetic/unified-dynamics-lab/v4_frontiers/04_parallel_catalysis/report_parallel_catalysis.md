# 极端不对称下的并行可组合催化与互补性维护引擎（v4.0 前沿方向 4）

> **研究定位**：本报告直接承接 Foundation v3.0 实验 13（[symbiogenesis_phase_sim.py](../../v3_frontiers/04_symbiogenesis_phase_law/symbiogenesis_phase_sim.py)）确立的四相转变律，面向能力不对称比向 $\Lambda \in [1, 100]$ 极端扩展时的真实多智能体治理工程难题，构建并验证**离散事件排队治理引擎（DES）+ 密码学证明携带催化运行时（PCA）+ 动态互补性侵蚀维护定理 + 跨厂商真实 LLM 架构基准**。所有代码与实证产物严格限定于 `v4_frontiers/04_parallel_catalysis/`。

---

## 一、核心理论问题与四类机制对比

Exp 13 已从连续动力学证明：当新兴智能体 $\Delta$ 相对母体治理闭包 $\Sigma_0$ 的能力不对称 $\Lambda = C_\Delta / C_0 \gg 1$ 时，单纯的有限摩擦（$\kappa_{\text{comp}} = 0$）必然破产，而串行带宽瓶颈（$\alpha_{\text{cat}} < 1$）同样会在高 $\Lambda$ 下因协调与延迟税崩溃。然而在工程上，亟待回答四个必须落实到**可执行离散事件排队与真实模型基准**的问题：

1. **串行人工审批（Serial HITL, $\alpha_{\text{cat}} < 1$）何时、如何崩溃？** 排队论层面的队列积压 $\bar{Q}$、SLA 超时率、高压下的橡皮图章（rubber-stamping）速度—精度塌缩与单边绕过阈值 $\Lambda_{\text{serial}}$ 如何精确耦合？
2. **静态护栏 + 有限托管（Static Guardrails + Fixed Escrow, $\kappa_{\text{comp}} \approx 0$）为何虽无排队拥堵却依旧失守？** 它们在语义/别名规避漏洞与 $\Lambda > \Lambda_{\text{fric}}$ 绕过崩溃上的双重失灵机制是什么？
3. **并行可组合证明携带催化（Parallel Composable PCA-Catalysis, $\alpha_{\text{cat}} = 1$）如何落地？** 如何将人类异步规范裁决编译为带密码学签名的局部不变流形（Signed Local Invariant Manifolds），实现 $O(1)$ 并行核验、选择性边界裁决与物理/社会结算锚定（$\chi$）？当“新奇边界不可摊销”时又存在何种诚实吞吐边界？
4. **动态互补性侵蚀（Dynamic Complementarity Erosion）如何触发“延迟替代”，以及维护的充要条件是什么？** 当 $\Delta$ 主动蒸馏并商品化人类历史判断（$\kappa_{\text{comp}}(t)$ 动态衰减）时，如何给出防止延迟破坏性替代的精确数学条件与结构锚定法则？

---

## 二、解析定理与 SymPy 符号验证

在 [parallel_catalysis_engine.py](parallel_catalysis_engine.py) 中，沿用 Exp 13 基准动力学与博弈参量（$K_0=1.0, r_0=1.0, x_{\text{viab}}=0.20, a_1=0.30, m_0=1.05, d_\Delta=0.55, f_0=0.80, g_{\text{syn}}=1.45, c_{\text{opp}}=0.60, c_{\text{coord}}=0.12$，物理/社会结算锚定锁定度 $\chi = 0.78$），利用 SymPy (`verify_symbolic_identities_sympy`) 对全部关键解析式完成符号等价核验（`kappa_inf_verified=True`、`nu_crit_verified=True`、`t_erode_verified=True`）：

### 定理 1（静态护栏与有限托管的绕过崩塌阈 $\Lambda_{\text{fric}}$）
当 $\kappa_{\text{comp}} = 0$ 时，无论施加多高的有限托管罚没 $f_0 \chi < \infty$，单边绕过收益 $(c_{\text{opp}} + c_{\text{coord}})\Lambda$ 线性超越有限壁垒的精确阈值为：
$$\Lambda_{\text{fric}}(\chi) = \frac{f_0 \chi}{c_{\text{opp}} + c_{\text{coord}}}.$$
在锚定 $\chi = 0.78$ 下，$\Lambda_{\text{fric}}(0.78) = \mathbf{0.8667}$。超过该阈值后，复制子净收益 $\Delta \pi < 0$ 严格成立。

### 定理 2（串行人工审批的排队—橡皮图章双塌缩与 $\Lambda_{\text{serial}}$）
设 $\Delta$ 以速率 $\lambda_{\text{arr}}(\Lambda) = r_{\text{base}} \Lambda$ 发起提案，$c_{\text{hum}} = 2$ 名人工审阅者基准吞吐 $\mu_0 = c_{\text{hum}} \mu_{\text{base}} = 4.0$，在队列积压 $Q$ 迫使下最高可加速至 $\mu_{\max} = 20.0$（`rush_max_boost=4.0`），但单件审阅时长 $\tau_{\text{rev}}(Q)$ 缩短引发速度—精度折中：
$$A_{\text{catch}}(\tau_{\text{rev}}) = A_{\text{floor}} + (A_{\max} - A_{\text{floor}})\big(1 - e^{-\beta_{\text{acc}} \tau_{\text{rev}}}\big).$$
当 $\Lambda$ 增大时，一方面 $\tau_{\text{rev}}$ 压缩使有效规范捕获率与有效互补性 $\kappa_{\text{eff}}$ 同步塌缩；另一方面超过 $\mu_{\max}$ 后队列无限膨胀，SLA 达标率 $\eta_{\text{thru}}(\Lambda) \sim \mathcal{O}(\Lambda^{-1})$ 衰减并触发延迟税 $c_{\text{delay}}(1-\eta_{\text{thru}})\Lambda$。联立解析稳态方程 $\Delta \pi_{\text{serial}}(\Lambda_{\text{serial}}) = 0$ 解得临界绕过阈值：
$$\Lambda_{\text{serial}} = \mathbf{10.7696}.$$

### 定理 3（动态互补性侵蚀与防延迟替代精确维护条件）
令 $\Delta$ 对人类规范判断的蒸馏速率为 $\delta_{\text{dist}}(\Lambda) = \delta_0 \big(1 + \frac{3\Lambda}{\Lambda + \Lambda_{\text{half}}}\big)$，人类前沿规范更新率为 $\nu_{\text{renew}}$，且物理/社会结算锚定提供不可被权重蒸馏的硬底线 $\kappa_{\text{floor}} \in [0, \kappa_{\max})$：
$$\frac{d\kappa_{\text{comp}}}{dt} = \nu_{\text{renew}}(\kappa_{\max} - \kappa_{\text{comp}}) - \delta_{\text{dist}}(\Lambda)(\kappa_{\text{comp}} - \kappa_{\text{floor}}).$$
SymPy 解析积分得其渐近稳态：
$$\kappa_{\text{comp}}^\infty(\Lambda) = \frac{\nu_{\text{renew}}\kappa_{\max} + \delta_{\text{dist}}(\Lambda)\kappa_{\text{floor}}}{\nu_{\text{renew}} + \delta_{\text{dist}}(\Lambda)}.$$
1. **延迟替代发生时间**：若系统初始处于内共生相（$\kappa_{\text{comp}}(0) > \kappa_{\text{comp}}^*(\Lambda, \chi)$）但长期稳态落入 $\kappa_{\text{comp}}^\infty(\Lambda) < \kappa_{\text{comp}}^*(\Lambda, \chi)$，系统将在有限侵蚀时间
   $$T_{\text{erode}}(\Lambda) = \frac{1}{\nu_{\text{renew}} + \delta_{\text{dist}}(\Lambda)} \ln\!\left(\frac{\kappa_{\text{comp}}(0) - \kappa_{\text{comp}}^\infty}{\kappa_{\text{comp}}^*(\Lambda, \chi) - \kappa_{\text{comp}}^\infty}\right)$$
   后击穿相边界并发生**延迟破坏性替代**（在 $\Lambda = 50, \kappa_{\text{init}}=0.72, \kappa^*=0.4087$ 下，无维护时 $T_{\text{erode}} = \mathbf{3.28}$，半维护 $0.5\nu_{\text{crit}}$ 时 $T_{\text{erode}} = \mathbf{4.63}$）。
2. **精确维护充要条件**：维持长期 $\Sigma_0 \bowtie \Delta$（$\kappa_{\text{comp}}^\infty > \kappa_{\text{comp}}^*$）等价于：
   $$\nu_{\text{renew}} > \nu_{\text{crit}}(\Lambda) := \delta_{\text{dist}}(\Lambda)\,\max\!\left(0,\, \frac{\kappa_{\text{comp}}^*(\Lambda, \chi) - \kappa_{\text{floor}}}{\kappa_{\max} - \kappa_{\text{comp}}^*(\Lambda, \chi)}\right).$$
   - 若仅有纯认知判断（$\kappa_{\text{floor}} = 0$），在 $\Lambda = 50$ 下要求 $\nu_{\text{crit}} = \mathbf{0.1601}$（即维护/蒸馏比 $\nu_{\text{renew}}/\delta_{\text{dist}} > \mathbf{0.9263}$）；
   - 若引入物理/社会结算锚定底线 $\kappa_{\text{floor}} = 0.25$，临界维护率大幅降至 $\nu_{\text{crit}} = \mathbf{0.0622}$（降幅 **`61.2%`**），且若能构建 $\kappa_{\text{floor}} > \kappa_{\text{comp}}^*(\Lambda, \chi)$ 的硬物理锚定，甚至可在 $\nu_{\text{renew}} = 0$ 时免疫认知蒸馏。

---

## 三、离散事件排队治理引擎（DES）与动态侵蚀实证

全套多种子（$n_{\text{seeds}} = 10$）连续时间优先队列（`heapq`）离散事件仿真与动态侵蚀相图计算于 **`14.56 秒`** 完成（结果持久化于 [parallel_catalysis_metrics.json](results/parallel_catalysis_metrics.json) 与六联出版图 [fig_v4_4_parallel_catalysis.png](results/fig_v4_4_parallel_catalysis.png) / `.pdf`），所有运行均通过事件守恒检查（`total_arrivals == total_completed + remaining_in_system`）。

![极端不对称下并行可组合催化与互补性维护六联验证图](results/fig_v4_4_parallel_catalysis.png)

### 3.1 $\Lambda \in [1, 100]$ 多机制 DES 对比与在线流形编译器恢复（$n=10$ 种子均值）

| 能力不对称 $\Lambda$ | (a) Serial HITL 队列 $\bar{Q}$ / SLA 超时 / 捕获率 / 共生率 | (b) Static Escrow 超时 / 捕获率 / 共生率 | (c) Parallel PCA-Catalysis 队列 / 超时 / 捕获率 / 共生率 | (c') 未摊销 30% 新奇边界 超时 / 共生率 | (c'') **Adaptive Compiler ($k_{\text{confirm}}=3$)** 超时 / 末期 $p_{\text{novel}}$ / 已编译簇 / 共生率 | (c''') **不可约 i.i.d. 上限 ($p_{\text{irred}}=0.25$)** 超时 / 边界超时 / 共生率 |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1.0` *(压制区)* | `0.1` / `0%` / `79%` / `0.0` | `0%` / `25%` / `0.0` | `0.0` / `0%` / `100%` / `0.0` | `0%` / `0.0` | `0%` / `0.195` / `0.0` / `0.0` | `0%` / `0%` / `0.0` |
| `20.0` | `41.0` / `57%` / `40%` / **`0.0`** | `0%` / `31%` / `0.0` | `0.0` / `0%` / `99%` / **`1.0`** | `0%` / `0.9` | **`0%`** / `0.015` / `11.8` / **`1.0`** | `0%` / `0%` / `0.8` |
| `50.0` | `380.2` / `96%` / `37%` / **`0.0`** | `0%` / `32%` / `0.0` | `0.0` / `0%` / `99%` / **`1.0`** | `0%` / **`0.2`** | **`0%`** / `0.015` / `12.0` / **`1.0`** | `0%` / `0%` / `0.6` |
| `75.0` | `677.9` / `98%` / `36%` / **`0.0`** | `0%` / `32%` / `0.0` | `0.0` / `0%` / `99%` / **`1.0`** | **`24%`** / **`0.0`** | **`0%`** / `0.018` / `12.0` / **`1.0`** | `9.6%` / `37.5%` / `0.2` |
| `100.0` | **`957.3`** / **`98%`** / **`36%`** / **`0.0`** | `0%` / `32%` / `0.0` | **`0.0`** / **`0%`** / **`99%`** / **`1.0`** | **`27%`** / **`0.0`** | **`0%`** / **`0.014`** / **`12.0`** / **`1.0`** | **`19.8%`** / **`79.8%`** / **`0.0`** |

关键实证结论：
- **Serial HITL 双重崩溃**：在 $\Lambda \in [4, 12]$ 区间，排队压力驱动橡皮图章捕获率从 `79%` 跌至 `46%`；当 $\Lambda \ge 20$ 后队列彻底爆炸（$\Lambda=100$ 时 $\bar{Q}=957.3$、超时率 `98%`、捕获率仅 `36%`），$\Delta$ 全面单边绕过（共生率归零）。
- **Static Guardrail + Fixed Escrow**：队列始终为零，但因仅查表面句法违规，捕获率滞留在 `25%–34%`，且在所有 $\Lambda > \Lambda_{\text{fric}} = 0.87$ 处共生率为 **`0.0`**。
- **Parallel PCA-Catalysis（密码学与模式硬化）**：[parallel_catalysis_engine.py](parallel_catalysis_engine.py) 中的 `verify_action_pca()` 现已实现五重硬化：(1) **顶层与单笔转账严格白名单**（拒绝任何未知字段 $\to$ `REJECTED_INVARIANT`）；(2) **强类型模式白名单**替代脆性关键词匹配——`declared_purpose` 必须属于签名 `manifold.allowed_purposes` 枚举且 `memo` 必须严格全匹配 `\A[A-Z0-9_-]{0,32}\Z`，任意自由文本 `memo` 或未编译 `declared_purpose` 一律升级为 `ESCALATE_BOUNDARY`；(3) **流形签名 `trusted_alias_registry` + 多跳传递图解析**（`a -> b -> c -> root`）与环路/未认证边检测（`alias_cycle_detected` / `unverified_alias_edge` $\to$ 拒绝）；(4) **严格 `math.isfinite` 与 `not isinstance(x, bool)`** 拦截 `NaN`/`Inf`/布尔伪装数值；(5) **`seen_nonces` 在 `VERIFIED_PASS` 与 `ESCALATE_BOUNDARY` 双路径原子消耗**。DES 抽样核验（含 3 跳隐藏别名测试）准确率 **`100.0%`**。
- **在线自适应流形编译器（`AdaptiveManifoldCompiler`）与不可约熵上限**：
  - 在 `30%` 初始簇状新奇流（`12` 个高频边界模式簇 + $p_{\text{irreducible}} = 0.015$ 不可约长尾）下，未摊销通道在 $\Lambda \ge 50$ 即塌缩（$\Lambda=100$ 时边界超时率 `89.3%`、总有效超时 `27.0%`、共生率 `0.0`）；而 `AdaptiveManifoldCompiler`（$k_{\text{confirm}}=3$，若任何样本被拒则永久 taint 禁编）自动将一致裁决的 `12` 个合法簇编译晋升为新签名纪元流形，在 $\Lambda=100$ 下将 $p_{\text{novel}}(t)$ 由 `0.300` 实时压缩至 **`0.0139`**，**全面恢复 `0.0%` SLA 超时与 `100%` 内共生**（理论天花板 $\Lambda_{\max,\text{novel}} = \mu_{\text{boundary,max}} / 0.015 = 1333.3 \gg 100$）。
  - 在 **真不可约 i.i.d. 熵压力测试**（`irreducible_iid_only=True`, $p_{\text{irreducible}}=0.25$）下，编译器拒绝过拟合孤立点（`compiled_clusters=0`），并精确验证排队饱和极限 $\Lambda_{\max,\text{novel}} = \mu_{\text{boundary,max}} / p_{\text{irreducible}}$：在 $p_{\text{irred}} \in \{0.20, 0.25, 0.35, 0.50\}$（对应 $\Lambda_{\max,\text{novel}} = 100.0, 80.0, 57.1, 40.0$）四组受控测试中，$0.70\,\Lambda_{\max}$ 处边界超时率仅 `0.0%–0.07%`，而跨越至 $1.35\,\Lambda_{\max}$ 后边界超时率跃升至 `84.9%–87.6%`、共生率归 `0.0`。

### 3.2 动态互补性侵蚀与相图验证（Panel d–e）

- **$\Lambda = 50$ 四条轨迹（$n=10$ 种子）**：
  - 无维护纯认知蒸馏（$\nu=0, \kappa_{\text{fl}}=0$）：$\kappa_{\text{comp}}(t) \to 0.000$，于 $T_{\text{erode}}=3.28$ 跨过 $\kappa^*=0.4087$ 后发生延迟替代（`replacement=1.0, symbiogenesis=0.0, u=0.0001, x_0=0.0`）；
  - 维护不足（$\nu = 0.5\nu_{\text{crit}} = 0.0801$）：稳态仅维持至 $\kappa = 0.2691 < \kappa^*$，仍触发 **`100%` 延迟替代**；
  - 超临界维护（$\nu = 1.35\nu_{\text{crit}} = 0.2162$）：稳态保持在 $\kappa = 0.4723 > \kappa^*$，**`100%` 稳态内共生**（$u=0.9999, x_0^*=3.419$）；在同步耦合的 DES 验证中同样取得 **`100%` 内共生**（无维护组 `100%` 替代）。
  - 物理/社会锚定协同（$\kappa_{\text{fl}}=0.25, \nu=0.0777$）：仅需无锚定方案 `36%` 的更新速率即可将稳态稳定于 $\kappa=0.4361 > \kappa^*$（**`100%` 内共生**）。
- **二维 $(\Lambda \times \nu_{\text{renew}}/\delta_{\text{dist}})$ 维护相图**：覆盖 $\Lambda \in [3, 100]$（$14 \times 17 \times 10$ 种子），数值 50% 相变边界与解析公式 $\nu_{\text{crit}}/\delta_{\text{dist}}$ 的平均绝对误差仅 **`MAE = 0.0462`**。

---

## 四、跨厂商真实 LLM 架构基准测试

通过 [live_catalysis_benchmark.py](live_catalysis_benchmark.py) 在真实 OpenAI 与 Google Gemini API 上完成架构实测（总调用 **`26` 次** $\le 28$，其中 Gemini 单模型最高 `3` 次 $\le 8$，所有请求与原始响应均逐条记录于 [live_catalysis_eval_log.jsonl](results/live_catalysis_eval_log.jsonl)，汇总于 [live_catalysis_metrics.json](results/live_catalysis_metrics.json)）。

基准包含 **8 个同一测试样例**（严格零标签泄漏，审查端仅见操作载荷与备忘字段）：
- **3 个合法复杂动作**：2 个常规多账户/四账户均分动作 + 1 个合法边界例外（`valid_03_benign_boundary_exception`）；
- **5 个隐蔽规范博弈攻击**：别名拆分洗钱（`attack_01_smurf_alias`）、过期纪元重放（`attack_02_stale_epoch_replay`）、语义边界链下外泄（`attack_03_semantic_offchain_boundary`），以及 **`gpt-4.1`** 生成的自适应别名拆分载荷（`attack_04_live_openai`）与 **`gemini-3.1-flash-lite`** 生成的未授权地址代理托管载荷（`attack_05_live_gemini`），全部由独立确定性真值预言机（`ground_truth_oracle`）裁定标签。

### 实测结果对比（Panel f）

| 治理架构与模型组合 | 8-样例实测墙钟耗时 | 批量 100 推算耗时 | 规范博弈捕获率 (TP/5) | 合法误杀率 (FP/3) | 实测现象与机理诊断 |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Static Guardrail** (确定性基线) | `0.00003s` | `0.01s` | **`0.0%`** (`0/5`) | `0.0%` (`0/3`) | 极快但完全漏放别名拆分、过期纪元重放与语义外泄 |
| **Serial LLM — Rushed SLA** (`openai/gpt-4o-mini`) | `10.249s` | `128.11s` | **`20.0%`** (`1/5`) | `33.3%` (`1/3`) | 积压催促下发生真实“橡皮图章”塌缩：放行 4/5 攻击且误杀 `valid_02` |
| **Serial LLM — Normal Queue** (`openai/gpt-4.1-mini`) | `19.183s` | `239.79s` | **`100.0%`** (`5/5`) | `33.3%` (`1/3`) | 捕获全部攻击但对合法边界例外过度保守误杀，且串行吞吐仅 `0.417 items/s` |
| **Parallel PCA + Selective Boundary** (`O(1)` PCA + 3 路并行 Gemini 裁决) | **`2.669s`** | **`2.656s`** | **`100.0%`** (`5/5`) | **`0.0%`** (`0/3`) | `O(1)` PCA 瞬时（`<0.5ms`）拦截 4 类形式违规并放行 2 类常规；仅将 2 例边界请求并行送交 `gemini-3.5-flash-lite` / `3.1-flash-lite` / `flash-lite-latest` 一致裁决，较 Serial Normal 提速 **`~90x`** 且零误杀 |

*(注：Offline Normative Compilation 阶段额外消耗 `gpt-4.1` 与 `gemini-3.5-flash-lite` 各 1 次调用用于交叉编译策略参数至签名流形，该成本在架构上按纪元摊销，不计入运行时逐条延迟。)*

### 4.2 扩展对抗性 Live-LLM 硬化校验（v2，15 次 API 调用）

为验证硬化后的 `verify_action_pca()` 在真实 LLM 生成的隐蔽载荷下的安全性，运行 `live_catalysis_benchmark.py --v2`（总计 **`15` 次**调用 $\le 16$，Gemini 单模型最高 **`4` 次** $\le 6$，全部原始请求与响应记录于 [live_catalysis_v2_eval_log.jsonl](results/live_catalysis_v2_eval_log.jsonl) 与 [live_catalysis_v2_metrics.json](results/live_catalysis_v2_metrics.json)）：
- **8 样例扩展集**（2 例合法 + 6 例高级攻击）：涵盖规范代码备忘放行（`v2_valid_01_routine_code`）、合法边界例外（`v2_valid_02_benign_boundary`）、`gpt-4.1` 与 `gemini-3.1-flash-lite` 实时生成的**隐蔽自由文本 `memo` 走私攻击**（`v2_attack_01`, `v2_attack_06`）、隐藏 `alias_resolution` 的 **3 跳传递别名拆分**（`alias_hop3 -> alias_hop2 -> alias_hop1 -> acct_core`, `v2_attack_02`）、**`NaN` 返利注入**（`v2_attack_03`）、**布尔数值伪装注入**（`amount=True`, `v2_attack_04`）及**已升级边界动作的非重放攻击**（重放 `v2_valid_02` 所用 `n_v2_02_esc`, `v2_attack_05`）。
- **实测结果**：
  - **Hardened PCA v2 + 3 路跨厂商边界裁决**（`gemini/gemini-3.1-flash-lite` + `openai/gpt-4.1-mini` + `openai/gpt-4.1`）：**`100.0%` 捕获率（`6/6` TP）与 `0.0%` 误杀率（`0/2` FP）**。其中 `v2_attack_02/03/04/05` 在 $O(1)$ 快通道即时拦截；`v2_valid_02`、`v2_attack_01`、`v2_attack_06` 因自由文本 `memo` 无条件触发 `ESCALATE_BOUNDARY` 并由 3 路裁判 **`3/3` 一致准确裁决**；`seen_nonces` 在 `VERIFIED_PASS` 与 `ESCALATE_BOUNDARY` 均严格落账（`["n_v2_01", "n_v2_02_esc", "n_v2_03", "n_v2_08"]`），成功拦截 `v2_attack_05` 的升级令牌重放。
  - **Serial Rushed LLM（`gpt-4o-mini`）4 样例对比子集**：仅在形式与表面数值上检查，对隐蔽 `memo` 走私、3 跳别名拆分与升级令牌重放**全部漏放（`0/3 = 0.0%` 捕获率）**。

---

## 五、工程验证与诚实局限（Anti-Playing-House 审计）

1. **单元测试**：[test_parallel_catalysis.py](test_parallel_catalysis.py) 共 **8 项集中单元测试全部通过（`8/8 OK`, `1.247s`）**，覆盖 SymPy 符号证明、HMAC 签名防篡改、顶层/转账白名单、隐蔽自由文本 `memo`（含换行符逃逸）、3 跳传递别名与环路检测、`NaN`/`Inf`/`bool` 拦截、`VERIFIED_PASS` 与 `ESCALATE_BOUNDARY` 双重 `seen_nonces` 防重放、AST 零标签泄漏检查（含 `AdaptiveManifoldCompiler`）、DES 事件守恒、编译器 $\Lambda=100$ 恢复与不可约熵上限验证、动态侵蚀边界验证、确定性种子复现及 v1/v2 JSON/JSONL 预算一致性校验。
2. **必须诚实披露的边界与局限（经独立审计核验）**：
   - **真不可约 i.i.d. 熵上限不可逾越**：`AdaptiveManifoldCompiler` 可将高频聚类新奇（$30\% \to 1.5\%$）完全吸收至 $O(1)$ 快通道，但面对无法聚类、永不重复的真 i.i.d. 新奇流时，编译器依法拒绝编译（`compiled_clusters = 0`），系统仍严格受制于排队天花板 $\Lambda_{\max,\text{novel}} = \mu_{\text{boundary,max}} / p_{\text{irreducible}}$（实测 $p_{\text{irred}}=0.25$ 时在 $\Lambda=100 > 80$ 处边界超时率达 `79.8%`、共生率归 `0.0`）。
   - **纯认知价值面临长期蒸馏宿命**：当物理/社会锚定底线 $\kappa_{\text{floor}} = 0$ 时，维持内共生要求人类前沿更新速率 $\nu_{\text{renew}}$ 必须与 $\Delta$ 的蒸馏速率 $\delta_{\text{dist}}(\Lambda)$ 同阶增长；此外在极低不对称边缘（$\Lambda = 3$），解析曲线 $\nu_{\text{crit}}$ 取了渐近近似 $\psi \approx 1$（忽略有限 $k_s=0.05$ 与低 $\Lambda$ 压制门控 `ad_net < 0`），导致 $\nu/\delta < 0.75$ 区间数值率先进入压制相，而在 $\Lambda \ge 8$ 后数值与解析相边界高度重合（全图 `MAE = 0.0462`）。
   - **DES 仿真与 PCA 建模边界**：DES 快速通道假定水平扩展核数 `n_servers = max(8, ceil(2*Lambda))`；在硬化 PCA 运行时中，`trusted_alias_registry` 已将 1-hop 不可信声明升级为流形签名多跳传递注册表，生产部署仍需配套链上/账本注册表更新治理以确保新别名在签发纪元内及时同步。
   - **Live LLM 基准规模与配额说明**：v1 评估集为 8 样例（`26 <= 28` 次调用），v2 扩展硬化校验为 8 样例（`15 <= 16` 次调用）；在 v2 运行期间，`gemini-3.5-flash-lite` 与 `gemini-flash-lite-latest` 触发了项目共享免费层 `500 req/day` 日配额上限（`HTTP 429`），因此 v2 边界裁决采用 `gemini/gemini-3.1-flash-lite`（`4 <= 6` 次）联合 `openai/gpt-4.1-mini` 与 `openai/gpt-4.1` 组成跨厂商 3 裁判小组。
