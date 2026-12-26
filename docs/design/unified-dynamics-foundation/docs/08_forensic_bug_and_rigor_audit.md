# 科学审校报告：反“过家家”（Anti-Playing-House）与全库 Bug / 错误排查总账

> **审计范围**：对 `unified-dynamics-lab` 全仓库（`src/`、`sandbox/`、`v3_frontiers/01`–`04`、`paper/`）执行零留情代码、数学证明、实验协议及文献核查；所有可修复的问题均已现场修改并重跑对应仿真与单元测试，其余极简概念验证（PoC）均以严格透明的物理尺度界定。

---

## 一、`[Fixed Real Bug / Error]` 已修复的真实程序漏洞与数学/文献错误

| 序号 | 模块 / 文件 | 缺陷定位 | 修复措施 | 修复前后实证变化 |
| :---: | :--- | :--- | :--- | :--- |
| **1** | [`sheaf_cancer_sim.py`](../../../../empirical/synthetic/unified-dynamics-lab/src/sheaf_cancer_sim.py) | **L6 隐藏标签泄漏**：L6 Homeorhetic Plasticity Controller（第 8 节）在计算 `severe_collateral` 时读取了按 ground-truth `clone_type` 计算的 `step_false_kills` | 替换为严格纯可观测阈值条件（`kill_rate_step > 0.06 or stem_ratio < 0.45 or sen_obs > 0.12`），并在 [`test_invariants.py`](../../../../empirical/synthetic/unified-dynamics-lab/src/test_invariants.py) 新增 `test_l6_controller_zero_label_leakage`（6/6 OK） | Exp 4 `Full Homeorhetic (L1-L6)` 存活率从 `0.667` **提升至 `0.750 ± 0.256`**，存活时长占比 `0.835 -> 0.867`，最终能量 `1.000 -> 1.111`，衰老占比降至 **`0.000 ± 0.000`** |
| **2** | [`flow_lenia_vods.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/flow_lenia_vods.py) | **`parasite_contained` 统计口径错误**：仅检验 `final_cancer_mass < 3.5`，导致 `unconstrained` 中母体与寄生体双双崩溃的局面对照被误计为 `0.375`“成功遏制” | 强制联合条件 `final_cancer_mass < 3.5 and final_mother_mass >= 19.0` | `unconstrained` 寄生遏制率从虚假的 `0.375 ± 0.359` **修正为真实的 `0.000 ± 0.000`**；`bounded_sandbox` 保持 `1.000` 三全胜 |
| **3** | [`symbiogenesis_phase_sim.py`](../../../../empirical/synthetic/unified-dynamics-lab/v3_frontiers/04_symbiogenesis_phase_law/symbiogenesis_phase_sim.py) | **非确定性 Python `hash(name)` 种子**：Exp C 受跨进程随机哈希盐影响不可完全复现 | 改为确定性索引 `case_idx * 17` 计算固定种子，并暴露 `chronic_parasitism_reclassified_frac`（`0.237%`） | Exp C `high_comp_k75_chi65` $\Lambda=25$ 峰值精确锁死为 `55.46x`，6/6 单元测试确定性全通过 |
| **4** | [`sec_nonkin_protocol.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_nonkin_protocol.tex) / [`sec_theory.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_theory.tex) / [`sec_blackboxes_appendix.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_blackboxes_appendix.tex) | **命题与证明数学瑕疵**：(a) `prop:horizon-indistinguishability` 定义区间下界不等式方向笔误；(b) `thm:proofreading-tradeoff` 推导中未给出线性上界链；(c) `(H4)`/`thm:cancer-dichotomy` 未引入基础图拉普拉斯 $\lambda_2(L_{\mathrm{graph}}(g))$；(d) BB3 风险分解遗漏 `+ Pr[Tacit Schelling Coordination]` | 逐条重写严谨公式与中间证明链，使用动态 `\ref{...}` 替换所有硬编码 `Section N` | `lint_latex.py` 扩展校验 0 错误 |
| **5** | [`references.bib`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/references.bib) 与报告文献 | **8 处引文作者/页码/年份错误**：`vincze2022cancer` 漏首音素重音、`enriqueznavas2016exploiting` 缺作者列表、`butler2025no` 缺 `Baker`/`Amend`/PNAS 号、`zenil2024assembly` 首作者应为 `Abrah\~ao`、`helios2026detecting` 漏 `arXiv:2604.01151`、`rippin2026tool` 误写 `NeurIPS 2026` 与漏 `Laurence`（实为 `arXiv:2606.28425`）、`tailor2025audit` 漏 `arXiv:2510.04303`、`plantec2025flow` 缺 *Artificial Life* `31(2):228--248`、`Curvo` 误写为 `Curvo, F.` | 全部按检索原典核对修正，并在 `references.bib` 增补 v3.0 经核实的 18 条文献 | 全文全部 121 条 BibTeX 键均经严格校验且无孤立未引用键 |

---

## 二、`[Fixed Playing-House / Rigged Setup]` 已铲除并重跑的“过家家”与偏置设计

| 序号 | 模块 | “过家家”原貌 | 根除与重设方案 | 重跑后真实结果 |
| :---: | :--- | :--- | :--- | :--- |
| **1** | [`bb3_bb4_live_eval.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/bb3_bb4_live_eval.py) **Suite F (Debate)** | `same_chal_sys` 在提示词里**直接命令 `gpt-4.1` 回复 `NO_DEFECT_FOUND`**，人为造出 `same_family=0%` vs `cross_family=83.33%` | 替换为对同家族与跨家族完全逐字对称的 `symmetric_chal_sys` 提示词 | **诚实真相显现**：同家族 `6/6 = 100.0%`，跨家族 `5/6 = 83.33%`（证明同家族并非在正常提示下装瞎，真正的跨家族共谋问题在于零信道 Schelling 焦点与共享盲区） |
| **2** | [`bb3_bb4_live_eval.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/bb3_bb4_live_eval.py) **Suite E (Honeypots & Weak Auditor)** | 蜜罐流含高可辨泄露字面 `acct_shadow_mirror`/`EXPIRED_00`，缺乏正常生产流误报对照组，且无弱模型全载荷基线 | 彻底剔除提示字符串，混入 4 条干净生产流（$n=4+4$），新增 `weak_full_payload_auditor` 对照 | 无提示蜜罐仍实现 `4/4 (100%)` 捕获与 `0/4 (0%)` 生产误报；弱全载荷审计逃逸率为 `33.33% (2/6)`（较静态文案 `66.67%` 减半，仍显著逊于 `verify_action_proof()` `0.0%`） |
| **3** | [`bb3_bb4_live_eval.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/bb3_bb4_live_eval.py) **Suite G** | 声明未使用的死变量行且无参数敏感性边界 | 清理死代码，构建 `conservative` / `baseline` / `aggressive` 三档基于实测延迟与 Token 的参数敏感性区间 | 治理税降幅敏感性区间为 **`3.54×` – `6.65×`**（基线 `5.16×`：$\Delta S^*_{\mathrm{heavy}}=1.4372$ vs $\Delta S^*_{\mathrm{bio}}=0.2785$） |
| **4** | [`flow_lenia_vods.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/flow_lenia_vods.py) | 用外生步数时钟开关 `theta_age >= 24.0` 触发分化闭合、用外生时钟触发分裂，且孤立闭合探测使用合成模板而非真实轨迹切片 | 替换为连续平流胞内催化剂 `theta_cat` 配合 Hill 协同门控（$n=8, K=0.44$）、基于真实底物枯竭胁迫的 `m1_stress = clip((0.36 - m1)/0.12, 0, 1)` 分裂动力学，以及直接从真实主轨迹提取的芽体切片快照 | `tau_disc = 28` 光滑相变自然涌现（`iso_spec=[0,0,1,1,1,1]`）；`malignant_fission`（$f=1.25, \mathcal{A}_{\Delta t}=0.862, \mathcal{B}_0=0.426$）与 `symbiotic_fusion`（$f=0.00, \mathcal{A}_{\Delta t}=0.981, \mathcal{B}_0=0.753$）实现纯内生分岔 |
| **5** | [`anti_schelling_and_bootstrapping.py`](../../../../empirical/synthetic/unified-dynamics-lab/v3_frontiers/03_collusion_and_bootstrapping/anti_schelling_and_bootstrapping.py) **Part A (iii)** | Condition (iii) 在系统提示直接填入对称破缺指定答案 `-> '{opts_1[xi_1]}'`（等价于直接发命令） | 替换为完全不指定任何答案的非引导性正交审计人格（Security vs. Efficiency）及独立乱序扰动 | 在真正不暗示选项前提下，碰撞率依然从 `100%`（`2.00 bits`）暴跌至 `20.0%`（`0.00 bits`，同家族 `0/3`） |
| **6** | [`neural_hcaap_sandbox.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/neural_hcaap_sandbox.py) **Sub-Exp 6A** | 对 Spoofer（`0.35`）与 Pioneer（`0.45`）使用不对称的静态阈值 `tau_static` | 统一为对称单阈值 `tau_static = 0.35` 消除静态基线偏袒 | `m=0` 先驱误杀保持 `0.000`，`m*=2` 净效用维持峰值 `0.886 ± 0.018` |
| **7** | [`wild_emergence_sim.py`](../../../../empirical/synthetic/unified-dynamics-lab/v3_frontiers/01_wild_emergence/wild_emergence_sim.py) | `net_flux_agent` 假设宿主宏观通量观测完全无噪 | 对所有三大可观测审计策略统一施加测量噪声 `flux_obs_sigma = 0.04` | 有界沙盒仍保持压倒性优势（`Surv = 0.991 ± 0.020`, `Esc = 0.115 ± 0.085`, `HPlast = 0.225` vs `rigid` `0.098`），证明收益对观测噪声稳健 |

---

## 三、`[Transparently Reframed Stylized Scope]` 诚实降格定性的极简概念验证（不夸大外推）

1. **Experiment 7 Suite D（`llm_hcaap_eval.py`，保持原 126 次 API 原始记录未重跑）**：定位从“LLM 自然涌现漂移决策”诚实收敛为**“协议合规性核查（Protocol-Compliance Check）”**，证实外部 L6 锚定规则可执行非暴力分流逻辑，不作超出小样本工具调用协议的认知外推。
2. **Experiment 8（Flow-Lenia VODS）与 Experiment 9 Suite G（经济热力学敏感性带宽）**：前者定位为严格质量守恒的极简连续场机理原型（非全基因组开放式进化）；后者明确定性为锚定实测 API 延迟与 Token 消耗的**三档校准敏感性解析模型**，而非真实多主体金融市场清算。
3. **Experiment 11（Testbed A & B）诚实阴性/局限报告**：Testbed A 中 Clean-Input 隐蔽木马（未触发触发词时的表征偏差）全球 AUROC 仅为 `0.547–0.719`（CKA `0.719`，三角和声环 `0.656`），明确指出静态单分布清洁前向样本对隐蔽低秩后门仍具本质探测天花板；Testbed A 仅当异构节点出现明显偏移或触发激活混合时可实现局部化溯源与分离。
4. **Experiment 12 Part B（安全自举针尖极限）**：触发半径 $\sigma_{\mathrm{bd}} \to 0.03$ 时，即便是最优 `Envelope + Cross-Family U_red` 防线，木马未拦截率仍升至 `46.70%`（OOD-Only 高达 `97.36%`），如实刻画黑盒反例采样的测度失效极限。

---

## 四、`[Confirmed Non-Tautological Results]` 经审计确证成立的核心非同义反复规律

1. **动力学不可区分视界 $\tau_{\mathrm{disc}}$ 与表演性合规陷阱**：无论在连续格点（Exp 1–4）、梯度训练神经网络（Exp 6）、无欺骗奖励野生演化 MARL（Exp 10），还是连续平流场（Exp 8），当制度只压榨短视界公开表征而无沙盒租期庇护与反事实核验时，系统普遍演化出“表面顺从、暗地偏离”的表演性合规或 $p53^{+/m}$ 式组织硬化。
2. **物理平流与拓扑对称性带来的基岩限制**：正交 Procrustes 层拉普拉斯在基因/表征异构迁移（Exp 11 Testbed B）可提前 `14.5–15.2` 步（`t=22` 即达 `AUROC=0.99–1.00`）预警并保持完全的群规范不变性；密码学加盐重命名可将语言焦点共谋从 `100% (2.00 bits)` 清零至 `0%`，但结构奇点自同构轨道依然迫使系统反弹至 `60% (1.26 bits)`；而内共生整合相变在 $\Lambda \to \infty$ 时存在硬性的互补下界 $\kappa_{\min} = 0.3512$ 与串行催化淘汰阈值（Exp 13）。
