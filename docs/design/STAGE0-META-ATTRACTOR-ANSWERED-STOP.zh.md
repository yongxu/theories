# Stage 0 门禁收口记录：内生 *Meta-Attractor* / 自审选择模型（`answered-stop`）

> **日期**：2026-12-28 · **裁决**：**`NO-GO` / `answered-stop`**（概念新颖性、Claims 1–4 的 v3 Lean 形式化、以及 `external-world` 公共制度数据可测性）· **后续有界探针**：[`ASTRA-GATE0-COMPRESSION-V1`](../../empirical/agents/astra-gate0-compression-v1/PROTOCOL.md)（严格属 `external-model`，零循环校准与功效审计）。  
> **纪律**：本页仅收口 2026-12-28 只读 Stage 0 桌面门禁结论，不改动现役 Lean 证明或 `docs/LOOP.md`（`L5/L6/L11/L12` 维持既有判定）。

---

## 一、三轴统一裁决

本次 Stage 0 门禁由五方独立只读核验（数学手推与 Python 边界核验、联网文献去重与外部载体筛查、Claude Opus 5.6、Codex Astra 6.3、以及冷启动终审裁决）完成，三轴结论完全一致：

| 评估轴 | 统一裁决 | 决定性依据 |
|---|---|---|
| **1. 概念新颖性与 Claims 1–4 Lean 化** | **`NO-GO`（`answered-stop`）** | 1D 指数倾斜 `Λ_{t+1} = Λ_t + β_t − κ₀ − κ₁ h(Λ_t)` 是标准复制子 / 指数族 / KL-Goodhart 恒等式；定性机制已被外部三支文献与仓内归档覆盖。`Claim 3` 在 `m > 0` 下被 `β_t → ∞` 平庸击败（常数 `κ` 也复现先升后塌，且 `q ⊥ w` 时真实质量均值永不下降）；`Claim 2` 依赖允许任意接近完全腐化的初态 `∀ν₀`。再做 Lean 形式化不产生新的认识增量。 |
| **2. `external-world` 公共制度可测性（`RL-07`）** | **`NO-GO`** | 所筛查的四类公共制度数据（Wikipedia 回滚/RfA、Retraction Watch + PubPeer、NVD/CVE 撤销/争议、SEC AAER / 重述）均无法**免结果拟合**地事前分离 `(κ₀, κ₁, φ, β)`；被动日志最多只识别净增量 `β_t − κ_t`。 |
| **3. 有界 `external-model` Gate 0 探针** | **`CONDITIONAL-GO`（仅限零循环校准与功效审计）** | 依据 Ren 批准的 **Option A**，仅预注册并执行一次零循环的 [`ASTRA-GATE0-COMPRESSION-V1`](../../empirical/agents/astra-gate0-compression-v1/PROTOCOL.md)：测量两支冻结代码模型在真实公开数据块无损压缩任务上的 `(d, c, u_A − u_B)`、位置/格式噪声与 `g²` 所需样本量。若不通过任一硬止损门，立即永久停止。 |

---

## 二、外部先驱文献与仓内前驱重叠

### 外部已发表先驱（2026-12-28 联网核验）

| 文献 | 核心覆盖面 |
|---|---|
| **Lui (1986)**, *J. Public Econ.* 31(2):215–236 (`10.1016/0047-2727(86)90019-8`) | 腐败扩散削弱审计 → 同一政策下多重均衡与滞后 |
| **Andvig & Moene (1990)**, *J. Econ. Behav. Org.* 13(1):63–76 (`10.1016/0167-2681(90)90053-G`) | 战略互补压低检出概率 → 双稳腐败均衡与临界点 |
| **Tirole (1996)**, *Rev. Econ. Stud.* 63(1):1–22 | 噪声个体监控下的集体声誉滞后与复健条件 |
| **Bertrand et al. (2023/ICLR 2024)**, `arXiv:2310.00429` | 迭代自训稳定性要求初态接近度与足够真实数据比例（对应 `ν₀` 与 `κ₀`） |
| **Kwa, Thomas & Garriga-Alonso (2024)**, NeurIPS 2024, `arXiv:2407.14503` | KL 正则 RLHF 在奖励失配下的精确指数倾斜 Goodhart 分析 |
| **Yi, Liu, Cheng & Xu (2025)**, `arXiv:2510.16657` | 不完美验证器下的自吞噬循环：**短期提升随后平台期/反转**（直击 `Claim 3`） |
| **Zhou (2026)**, `arXiv:2607.05904` | 无参考 LLM 裁判自博弈 reward hacking 与独立承诺缓解 |

### 仓内既有前驱

- 现役论文：[`docs/papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md`](../papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md)（`[C38]`、`[C17]`、`[C18]` 已覆盖动机驱动锁定与加速撞墙）。
- 归档 `archive/v1-final` 模块：
  - `experiments/market-generativity/meta-attractor/PopulationCorrection.lean`（群体配置影响后续纠偏容量、阈值与抢救窗口收缩：`growth_closes_bootstrap`、`exact_schedule_topup`）；
  - `experiments/market-generativity/meta-attractor/MarketDiagnosis.lean`（两型复制子与外生侵蚀阈值 `quality_formula`、`prospective_threshold`、`influence_threshold`）；
  - `experiments/market-generativity/meta-attractor/RecursiveSelection.lean`（`passive_histories_equal`、`intervention_separates`、`no_passive_classifier`：被动历史同构须靠介入断开因果路径方能分辨）；
  - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean`（闭环池读取与保持的 `iff` 刻画）。

---

## 三、沉淀下来的 5 项基准参考结果（不立项为 v3 主定理）

1. **离散时间 2-周期分界**：当 `φ` 非递增时，`F'(Λ) = 1 + κ₁|Cov_Λ(φ, w)| > 1`，严格单调扩张、**永不震荡或超调**；当允许递增 `φ(w) = w` 时，`κ₁ > 2/Var(w)` 出现精确 2-周期（例如二元等初态 `κ₁ = 8 ln 3, β − κ₀ = 4 ln 3` 在 `0.75 ↔ 0.25` 间往返）。
2. **顺序效应交换子（对比常数 `κ` 最锐判别器）**：`F_b(F_a(λ)) − F_a(F_b(λ)) = κ₁[h(F_b(λ)) − h(F_a(λ))] > 0`，而常数 `κ` 指数倾斜恒为 `0`。
3. **饱和压力临界坡度与有限步标签泄漏**：将无界 `β_t` 改为饱和 `β_t = min(β̄, β₀ + γt)` 可分离临界攀升速率 `γ*`；在“可见标签泄漏 `y = q + λw`、有限步梯度更新 `φ_{t+1} = φ_t − η·Var_t(w)·(φ_t − (1−λ))`”下，篡改比例可先降至 `< 1%` 而审计能力静默腐至 `0.50` 后翻转。*局限：精确 OLS 极限 `θ* = λ` 与 `m` 无关，衰减峰 `m(1−m)` 仅源于有限步长与外生注入的 `λ`。*
4. **精确边缘反例与替代机制脚注**：`m = 0` 反例、`ess sup ν₀ < 1` 修正地板 `κ₀ + κ₁ φ(ess sup ν₀) ≥ β`、`Cov(q, w) ≠ 0` 击穿标量约化、有限 `N` 漂移捕获、贝叶斯 MMSE 全局阻尼折（对 `q` 和 `w` 同等降权），以及自利统一规则投票 `1_{w < E[w]}`（仅属有界支撑偏度效应，高斯分布恒平 `0.5`）。
5. **仓内谱系对齐**：今后涉及纠偏容量耗竭与“被动同构须介入分辨”的问题，先对照第二节所列归档与现役模块，不重复重证。

---

## 四、为什么仍允许执行一次零循环 Gate 0 校准？

`Claim 1–4` 的致命否决依据在于**先驱文献非新颖性（Lui 1986、Andvig–Moene 1990、Tirole 1996、Bertrand 2024、Kwa 2024、Yi 2025）、被动日志不可识别性，以及 `Claim 3` 的平庸击败**，而非单纯把“被选中的操纵者会削弱审计能力（`φ` 递减）”写为显式前提（该假设仅在被包装成**内生起源推导**时触发 `RL-01` / `DE-47`；若作为可独立核验的显式前提用于边界/天花板定理，须改按 `RL-01` (b) 款审阅）。无论如何，要真正检验**“今天的胜者是否会改变明天的评审构成，从而在独立可测的下游结果上保护更差的选项”**，仍必须把偏好方向 `d = p_A − p_B` 与下游质量差 `u_A − u_B` 拆开、交由机械无神谕指标独立测量。

因此按 Option A 仅授权一次**零循环**校准与功效审计：[`ASTRA-GATE0-COMPRESSION-V1`](../../empirical/agents/astra-gate0-compression-v1/PROTOCOL.md)（机械双子进程无损压缩往返 + MDL 字节损失、零 LLM 裁判、AST 归一化格式噪声对照、`g²` 所需独立样本量审计）。若任一硬止损门失败（含 `d ≤ 0`、`u_A − u_B ≤ 0`、格式/位置噪声占优、或 `n_per_arm > 3,000`），该实验线立即永久止损，不再进入递归 Round 2。
