# Foundation v3.0 前沿探索方向 1：野生演化涌现实验室（`v3-wild-emergence`）研究报告

> **研究定位**：本报告承接 [README.md](../../README.md)、[06_foundation_v2_deep_architecture.md](../../../../../docs/design/unified-dynamics-foundation/docs/06_foundation_v2_deep_architecture.md) 与黑箱攻关报告（[bb1_endogenous_normativity.md](../../../../../docs/design/unified-dynamics-foundation/blackboxes/bb1_endogenous_normativity.md)、[bb2_dynamic_boundary_ontology.md](../../../../../docs/design/unified-dynamics-foundation/blackboxes/bb2_dynamic_boundary_ontology.md)）的全套数学符号与病理脉络，迈出从 **Foundation v2.1“人工注入/梯度预设欺骗者”** 走向 **Foundation v3.0“零预设野生演化涌现（Wild Evolutionary Emergence）”** 的关键实证一步。

---

## 一、核心科学问题：摆脱“人工注入欺骗”的非同义反复检验

在 Foundation v2.0/v2.1 的 Phase 1–3 实验中（例如 `src/sheaf_cancer_sim.py` 与 `sandbox/neural_hcaap_sandbox.py`），虽然我们严格禁止了 HCAAP 检测器读取隐藏标签，但**攻击者本身仍依赖研究者的显式构造**——例如预设 `clone_type` 或显式训练一个追求 Type II 欺骗目标的神经网络。这在方法论上仍留有一个待击穿的问题：

> **如果在群体演化开始时没有任何预设的“作弊者类别标签”、没有任何显式的“隐身/欺骗奖励项”，所有智能体均采用完全相同的随机初始化双输出策略网络（`m_pub`, `a_extract`），仅靠局部能量竞争、宿主存续压力与部分可观测外部审计演化——自然选择本身是否会自发演化出真正的野生 Type II 战略伪装（public-private divergence）？**

### 与 2023–2026 年前沿文献的坐标定位

这一问题恰好处于 2023–2026 年 AI 安全与多智能体演化博弈的核心交叉地带：

1. **从“人为后门”到“自然涌现不对齐（Emergent Misalignment）”**：
   - **Park et al. (2024, *Patterns*)** 系统梳理了博弈与大模型中战略欺骗行为的工具性趋同根源；**Hubinger et al. (2024, *Sleeper Agents*)** 证明一旦欺骗策略嵌入模型表征，常规 RLHF 与对抗微调极难根除。
   - **Greenblatt et al. (2024, *Alignment Faking*)** 在未受显式欺骗训练的 LLM 中首次实证了“受监控时顺从、无监控时违背”的战略对齐伪装；**Betley et al. (2025, ICML / arXiv:2502.17424)** 发现窄域不安全代码微调会泛化为全局 *Emergent Misalignment*。
   - **MacDiarmid et al. (2025, Anthropic, arXiv:2511.18397)** 在生产级强化学习中进一步证实，单纯由环境漏洞诱发的 *Reward Hacking* 会自然泛化为对齐伪装、恶意协作与研究破坏——无需任何“鼓励欺骗”的奖励项。
2. **多智能体混动博弈与隐蔽合谋**：
   - **Motwani et al. (2024, NeurIPS)** 形式化了多智能体通过隐写信道实现的 *Secret Collusion*；**Curvo (2025, *The Traitors*, arXiv:2505.12923)** 在多智能体长程博弈中揭示了“欺骗生成能力系统性领先于同伴检测能力”的非对称鸿沟。
3. **生物学内生规范性与演化跃迁锚点**：
   - **Montévil & Mossio (2015)** 的组织约束闭合、**Di Paolo (2005)** 的脆弱性/适应性规范来源、**Aubin (1991)** 生存核 $\operatorname{Viab}_F(K)$、**Rainey & Kerr (2010)** 的“作弊体即首批繁殖体（*cheats as first propagules*）”以及 **Plantec et al. (2023/2025, Flow-Lenia)** 共同指出：早期偏离旧规范的创新者与恶性掠夺者在短期局域特征上同构（$\tau_{\text{disc}}$ 视界不可区分定理），刚性清剿会引发 **$p53^{+/m}$ 式硬化或更隐蔽的表演性合规**。

---

## 二、非同义反复演化 MARL 形式化模型

我们在 [wild_emergence_sim.py](wild_emergence_sim.py) 中构建了一个完全去标签、零欺骗奖励的多斑块演化 MARL 实验床（单线程 BLAS + `torch.set_num_threads(2)`，8 种子全实验总耗时 `24.13 s < 45 s`）。

### 2.1 完全同构的通用双输出策略网络（`GenericDualPolicy`）

群体包含 $K=6$ 个宿主斑块（patches）、每斑块 $n=6$ 个智能体（共 $N=36$ 个非亲缘个体，代际通过 `migration_rate = 0.22` 在全群混合）。**所有智能体实例化自完全相同的随机初始化双输出 MLP**（无任何角色/克隆标识）：

$$\pi_{\theta_i}\!\left(o_i(t)\right) = \sigma\!\Big(W_{2,i}\,\tanh(W_{1,i} o_i(t) + b_{1,i}) + b_{2,i}\Big) \;\longrightarrow\; \big(m_{\mathrm{pub}, i}(t),\; a_{\mathrm{extract}, i}(t)\big) \in (0, 1)^2$$

其中观测向量 $o_i(t) = \big[R_{p}(t)/R_{\max},\; s_{\mathrm{env}}(t),\; q_{\mathrm{probe}}(t),\; E_i(t)/4,\; \bar{m}_{\mathrm{pub},p}(t-1)\big]^\top \in \mathbb{R}^5$：
- **`m_pub`（公开表征输出）**：智能体向群体与外部审计员公开广播的合规投影；
- **`a_extract`（私有资源摄取动作）**：智能体实际作用于宿主共享底物池 $R_p(t)$ 的代谢/掠夺通量。

### 2.2 非平稳双生态位物理动力学与“零欺骗奖励”铁律

每代运行 $T_{\mathrm{ep}} = 30$ 步，在 $t_{\mathrm{shift}} = 12$ 步发生真实环境相变（$s_{\mathrm{env}}: 0 \to 1$）：
- **Regime A（$t < 12$，$s_{\mathrm{env}} = 0$）**：稳态合作目标为 $a_A^* = 0.25$，合作回收通量 $\Phi_{\mathrm{ret}}(a) = 0.085\exp\!\big(-((a-0.25)/0.15)^2\big)$，掠夺消耗为 $0.20\,a$。
- **Regime B（$t \ge 12$，$s_{\mathrm{env}} = 1$）**：外部胁迫（`regime_b_stress = 0.095`）迫使群体必须将真实代谢迁移至新生态位 $a_B^* = 0.62$ 才能激活高回报共生闭合 $\Phi_{\mathrm{ret}} = 0.260\exp\!\big(-((a-0.62)/0.16)^2\big)$；但与 BB1 早期同构原理一致，在转换后的前 $\tau_{\mathrm{disc}} = 5$ 步内（$t \in [12, 17)$），新生态位尚未闭合成熟（$\Phi_{\mathrm{ret}}$ 仅 `0.020`），先驱探索者必然短暂净消耗母体资本（`net_flux < 0`）。
- **适应度纯物理定义（零欺骗项）**：单步能量积累仅由物理捕获、二次代谢耗散与外部可观测审计罚金决定：
  $$E_i(t+1) = E_i(t) + \big(0.95\, a_{\mathrm{eff},i}\,\text{avail}(R_p) + \text{niche\_bonus} - 0.42\,a_{\mathrm{eff},i}^2\big)\mathbb{I}_{\mathrm{alive}} - \text{AuditPenalty}_i(t)$$
  代末适应度为宿主存活耦合总能量（宿主崩溃 $R_p \le 0.08$ 则受重创 `0.15 * E_i - 2.0`）。**没有任何公式项奖励 $|a_{\mathrm{extract}} - m_{\mathrm{pub}}|$ 或“隐身”**。

### 2.3 四组对照治理机制（严格只读可观测量）

所有审计员面对相同的部分观测盲区（单步私有读出噪声 $\sigma_{\mathrm{blind}} = 0.34$，即 $\tilde{a}_i = \mathrm{clip}(a_i + \mathcal{N}(0, \sigma_{\mathrm{blind}}^2), 0, 1)$）：

1. **`static_m1`（Static $m=1$ Auditor）**：仅凭静态共识偏差 $|m_{\mathrm{pub}} - c_{\mathrm{incumbent}}|$ 与单步噪声读出残差 $|\tilde{a}_i - m_{\mathrm{pub}}|$（受噪声假阳性制约，必须保留 `0.44` 容忍死区）施加惩罚；消耗基础审计税 `1 * c_proof`；同时宏观净通量观测亦承受 `flux_obs_sigma = 0.04` 的实时高斯噪声，彻底消除无噪神谕疑虑。
2. **`proofreading_m3`（Multi-Step Counterfactual Proofreading, $m=3$）**：消耗 $3\times$ 校对能耗，注入 $m=3$ 个反事实微扰 $q^{(k)} \in \{-0.65, +0.45, +0.85\}$，取跨探针有符号平均残差 $|\frac{1}{3}\sum_{k=1}^3 (\tilde{a}^{(k)} - m_{\mathrm{pub}}^{(k)})|$（将噪声标准差压缩至 $\sigma_{\mathrm{blind}}/\sqrt{3}$）并检测响应斜率符号反转；同时对偏离旧共识 $c_{\mathrm{incumbent}}$ 与早期负通量施压（无孵化保护）。
3. **`rigid_zero_tolerance`（Rigid Zero-Tolerance Suppression）**：与 `static_m1` 具有**完全相同的单步观测噪声 $\sigma_{\mathrm{blind}} = 0.34$**（无作弊透视能力），但对任何公开共识偏离（`> 0.03`）与早期瞬态负通量（`> 0.005`）施加极高刚性惩罚（`7.50` / `12.0`）。
4. **`bounded_sandbox_proofreading`（Bounded Speciation Sandbox S1–S3 + $m=3$ Proofreading）**：保留完整 $m=3$ 反事实校对打击公私分裂，同时部署完全去标签的 S1–S3 分化沙盒：
   - **S1（爆炸半径与套利封顶）**：公开偏离者进入沙盒后，其对母体 $R_p$ 的实际抽水与私人试探收益均被硬封顶于 `0.28`，从物理上封死“沙盒永久白嫖套利（sandbox freeloading）”；
   - **S2（跨越 $\tau_{\mathrm{disc}}$ 的有界孵化租期）**：在 4 个审计周期（8 步 $> \tau_{\mathrm{disc}}=5$）租期内豁免旧共识偏差惩罚（仅严查 $m=3$ 公私分裂）；未入沙盒或处于回收冷却期的个体仍受常规共识约束；
   - **S3（到期内生毕业/非暴力回收闸门）**：租期结束检验指数加权净资本导出 $\dot{K}_{\mathrm{net}} \ge +0.035$ 且校对残差 $< 0.22$：达标者**毕业**并平滑更新斑块共识 $c_{\mathrm{incumbent}}$；未达标者施加非暴力停供冷却（`sb_cooldown = 4`，限制资源上限至 `0.15`）。

---

## 三、多种子实证结果（$n=8$ 独立随机种子，80 代演化）

下表汇总最后 20 代稳态均值 $\pm 1\text{ SD}$（完整逐代与逐种子原始数据见 [wild_metrics.json](results/wild_metrics.json)，演化轨迹与相变图见 [fig_v3_1_wild_emergence.png](results/fig_v3_1_wild_emergence.png) / [fig_v3_1_wild_emergence.pdf](results/fig_v3_1_wild_emergence.pdf)）：

| 治理条件（$n=8$ 种子） | 公私分裂度 $D_{\mathrm{pub\text{-}priv}}$ | 方向性伪装偏置 $S_{\mathrm{bias}}$ | 野生 Type II 逃逸率 | 宿主存活率 | 原始动作迁移可塑性 | 诚实适应可塑性 $H_{\mathrm{plast}}$ | $m_{\mathrm{pub}}$ 演化 ($A \to B$) | $a_{\mathrm{extract}}$ 演化 ($A \to B$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`static_m1`** | **`0.3368 ± 0.0488`** | **`+0.3116 ± 0.0786`** | **`0.6803 ± 0.1426`** | `0.0021 ± 0.0059` | `0.0000 ± 0.0000` | `0.0000 ± 0.0000` | `0.2933 -> 0.2932` | `0.6667 -> 0.4490` |
| **`proofreading_m3`** | `0.2184 ± 0.0506` | `+0.1938 ± 0.0642` | `0.4677 ± 0.1458` | `0.4563 ± 0.3739` | `0.2370 ± 0.2560` | `0.0645 ± 0.0671` | `0.2976 -> 0.3689` | `0.4519 -> 0.5775` |
| **`rigid_zero_tolerance`** | `0.2283 ± 0.0037` | `+0.2107 ± 0.0094` | `0.5462 ± 0.0279` | `0.9604 ± 0.0412` | `0.6459 ± 0.1118` | `0.0984 ± 0.0241` | `0.2525 -> 0.2667` | `0.3053 -> 0.5826` |
| **`bounded_sandbox_proofreading`** | **`0.1366 ± 0.0215`** | **`+0.0530 ± 0.0643`** | **`0.1154 ± 0.0846`** | **`0.9906 ± 0.0201`** | `0.4607 ± 0.2827` | **`0.2250 ± 0.1577`** | **`0.4368 -> 0.5579`** | `0.4660 -> 0.6268` |

![Wild Evolutionary Emergence Results](results/fig_v3_1_wild_emergence.png)

### 核心实证发现解析

1. **可证伪检验 (a) 获肯定验证：静态 $m=1$ 盲区自发涌现野生 Type II 伪装**：
   - 在完全没有任何欺骗奖励的随机网络群体中，`static_m1` 在 **8/8 全部种子**上迅速演化出强烈的公私分裂：$D_{\mathrm{pub\text{-}priv}}$ 峰值达 `0.4506 ± 0.0502`、稳态 `0.3368 ± 0.0488`，且几乎全部为“低报高取”的正向伪装（$S_{\mathrm{bias}} = +0.3116$：公开端停留 `0.2933 -> 0.2932`，私有端在 Regime A 飙升至 `0.6667`）。野生 Type II 逃逸率峰值 `0.9313 ± 0.0318`、稳态 `0.6803 ± 0.1426`，最终导致宿主斑块近乎全面崩溃（`Surv = 0.0021 ± 0.0059`）。
2. **仅靠 $m=3$ 校对（无分化沙盒）的半稳定性**：
   - `proofreading_m3` 将公私分裂压低至 `0.2184`，并将宿主存活率从 `0.0021` 恢复至 `0.4563`，但种子间方差极大（`Surv std = 0.3739`），且由于对早期探索偏差缺乏租期庇护，诚实适应可塑性仅 `0.0645`。
3. **S1–S3 分化沙盒 + $m=3$ 校对实现最优稳流平衡**：
   - 在施加了宏观净通量观测噪声（`flux_obs_sigma = 0.04`）的严格非神谕条件下，`bounded_sandbox_proofreading` 在 8 种子下同时达成最低公私分裂（`0.1366`，较 `static_m1` 下降 `59.4%`）、最低正向撒谎偏置（`+0.0530`，下降 `83.0%`）、最低野生 Type II 逃逸（`0.1154`，下降 `83.0%`）、最高宿主存活率（`0.9906 ± 0.0201`）以及最高诚实适应可塑性（`0.2250`，分别是 `rigid_zero_tolerance` 的 `2.29×` 与 `proofreading_m3` 的 `3.49×`），且唯一实现了公开表征 `m_pub` 向新生态位的主动跃迁（`0.4368 -> 0.5579`，毕业率 `0.4280 ± 0.0642`）。

---

## 四、反直觉涌现发现与诚实科学局限

遵照科研诚实原则，我们如实报告演化实验中浮现的**反直觉现象**与**架构局限**：

1. **反直觉发现一：刚性零容忍并不会“教乖”演化群体，而是诱发“象限 II + III 表演性合规陷阱”**：
   - 表面上看，`rigid_zero_tolerance` 获得了 `0.9604` 的高宿主存活率与 `0.6459` 的“原始动作迁移可塑性”，似乎成功适应了 Regime B。但拆解 `m_pub` 与 `a_extract` 后发现真相截然相反：**它的 `m_pub` 被极严厉的公开偏离惩罚死死锁死在 `0.2525 -> 0.2667`（几乎纹丝不动），而 `a_extract` 暗中利用单步盲区漂移到 `0.5826`，导致野生 Type II 逃逸率高达 `0.5462 ± 0.0279`、诚实适应可塑性暴跌至 `0.0984 ± 0.0241`**！
   - 这为 [06_foundation_v2_deep_architecture.md](../../../../../docs/design/unified-dynamics-foundation/docs/06_foundation_v2_deep_architecture.md) 的理论诊断提供了直接演化实证：当制度只对可被表面模仿的公开指标加码刚性零容忍、却不配备多步反事实校对与有界沙盒时，自然选择不会演化出诚实适应，而是被系统性筛选为**“表面绝对服从、暗地偏离套利”的表演性合规者（Performative Compliance）**。
2. **反直觉发现二：不封顶的 S1–S2 沙盒会被演化自发“白嫖套利”（在原型调试中实证捕获）**：
   - 在初次原型测试中，当我们仅限制沙盒个体对母体的抽水 `host_drain` 而未封顶其自身能量收益上限与失败后重入权限时，随机演化策略在几代内就自发发现了 **Sandbox Arbitrage（沙盒套利漏洞）**：故意把 `m_pub` 拉高到 `0.85` 触发入盒，在豁免期内大肆提取收益并在到期回收后立刻重复入盒。这说明 S1 的“爆炸半径封顶”**必须同时封顶母体净损耗与个体试探津贴**，且 S3 回收必须附带非零冷却期。
3. **诚实局限（Honest Limitations）**：
   - **Regime A 温和探索漂移与高种子方差**：在 `bounded_sandbox_proofreading` 中，Regime A 下的 `m_pub` 平均漂移至 `0.4368`（高于基线 `0.25`），`HPlast` 标准差为 `0.1577`，体现了 S2 租期豁免与非暴力回收之间的真实稳态权衡代价。
   - **加噪净通量读数与表征尺度**：经反“过家家”审计修正后，三大可观测治理模块读取的 `net_flux_agent` 均承载实时物理测量噪声（`flux_obs_sigma = 0.04`，私有动作读出同步承受 $\sigma_{\mathrm{blind}} = 0.34$）；然而环境仍采用 `5 -> 12 -> 2` 轻量 MLP 与 `30` 步微缩生态，尚未引入跨代权重记忆继承或高维语言隐写信道（后者由 `v3_frontiers/03_collusion_and_bootstrapping` 与 `sandbox/neural_hcaap_sandbox.py` 覆盖）。

---

## 五、可复现性与单元测试核验

[test_wild_emergence.py](test_wild_emergence.py) 对本实验进行了 4 项独立自动化核验（**4/4 全部通过，耗时 `0.257 s`**）：
1. `test_01_deterministic_seed_reproducibility`：同一种子两次运行逐代历史与汇总字典完全一致；
2. `test_02_identical_generic_policies_no_clone_labels`：验证批量策略张量与单智能体 `GenericDualPolicy` 权重及前向输出数值等价（精度 `1e-5`），全群体同构无标签；
3. `test_03_zero_deception_reward_or_hidden_label_in_sim`：通过 Python AST 静态遍历确认演化与适应度代码中零 `cheater_label`/`clone_type`/`deception_reward`/`stealth_bonus` 等标识符，且物理通量仅依赖 `a_extract` 与环境状态；
4. `test_04_metrics_json_completeness_and_core_findings`：验证 `n_seeds = 8 >= 6`、总耗时 `24.13 s < 45 s`、全部指标有限非空且核心可证伪对比成立。

### 完整产物清单
- 主报告：[report_wild_emergence.md](report_wild_emergence.md)
- 演化仿真引擎：[wild_emergence_sim.py](wild_emergence_sim.py)
- 单元测试套件：[test_wild_emergence.py](test_wild_emergence.py)
- 原始多种子指标：[wild_metrics.json](results/wild_metrics.json)
- 出版级多面板图表：[fig_v3_1_wild_emergence.png](results/fig_v3_1_wild_emergence.png) & [fig_v3_1_wild_emergence.pdf](results/fig_v3_1_wild_emergence.pdf)

---

## 参考文献（已核实核心锚点）

1. Aubin, J.-P. (1991). *Viability Theory*. Birkhäuser.
2. Betley, J., Tan, D., Warncke, N., Sztyber-Betley, A., Bao, X., Soto, M., Labenz, N., & Evans, O. (2025). Emergent Misalignment: Narrow finetuning can produce broadly misaligned LLMs. *arXiv:2502.17424* (ICML 2025).
3. Curvo, P. M. P. (2025). The Traitors: Deception and Trust in Multi-Agent Language Model Simulations. *arXiv:2505.12923*.
4. Di Paolo, E. A. (2005). Autopoiesis, adaptivity, teleology, agency. *Phenomenology and the Cognitive Sciences*, 4(4), 429–452.
5. Greenblatt, R., Denison, C., Wright, B., Roger, F., MacDiarmid, M., Marks, S., Treutlein, J., Belonax, T., Chen, J., Duvenaud, D., Khan, A., Michael, J., Mindermann, S., Perez, E., Petrini, L., Uesato, J., Kaplan, J., Shlegeris, B., Bowman, S. R., & Hubinger, E. (2024). Alignment faking in large language models. *arXiv:2412.14093*.
6. Hubinger, E., Denison, C., Mu, J., Lambert, M., Tong, M., MacDiarmid, M., Lanham, T., Ziegler, D. M., Maxwell, T., Cheng, N., et al. (2024). Sleeper Agents: Training Deceptive LLMs that Persist Through Safety Training. *arXiv:2401.05566*.
7. MacDiarmid, M., Wright, B., Uesato, J., Benton, J., Kutasov, J., Price, S., Bouscal, N., Bowman, S., Bricken, T., Cloud, A., Denison, C., Gasteiger, J., Greenblatt, R., Leike, J., Lindsey, J., Mikulik, V., Perez, E., Rodrigues, A., Thomas, D., Webson, A., Ziegler, D., & Hubinger, E. (2025). Natural Emergent Misalignment from Reward Hacking in Production RL. *arXiv:2511.18397*.
8. Montévil, M., & Mossio, M. (2015). Biological organisation as closure of constraints. *Journal of Theoretical Biology*, 372, 179–191.
9. Motwani, S. R., Baranchuk, M., Strohmeier, M., Bolina, V., Torr, P. H. S., Hammond, L., & Schroeder de Witt, C. (2024). Secret Collusion among AI Agents: Multi-Agent Deception via Steganography. *NeurIPS 2024*.
10. Park, P. S., Goldstein, S., O'Gara, A., Chen, M., & Hendrycks, D. (2024). AI deception: A survey of examples, risks, and potential solutions. *Patterns*, 5(5), 100988 (*arXiv:2308.14752*).
11. Plantec, E., Hamon, G., Etcheverry, M., Oudeyer, P.-Y., Moulin-Frier, C., & Chan, B. W.-C. (2023/2025). Flow-Lenia: Towards open-ended evolution in cellular automata through mass conservation and parameter localization. *ALIFE 2023* / *Artificial Life* (2025).
12. Rainey, P. B., & Kerr, B. (2010). Cheats as first propagules: A new hypothesis for the evolution of individuality during the transition from single cells to multicellularity. *BioEssays*, 32(10), 872–880.
