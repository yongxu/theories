# 科学审校总账、Preprint v3.0 定稿报告与下一代前沿全局战略思考

> **执行概要**：对 [unified-dynamics-lab](../../../../empirical/synthetic/unified-dynamics-lab/README.md) 全仓库（13 组实证套件、7 套单元测试与完整 LaTeX/BibTeX 稿件）完成了无保留的**反“过家家”（Anti-Playing-House）与 Bug/Error 审计**，逐项修复真实泄漏/偏置/公式/引文缺陷并重跑验证（除保留 Exp 7 原始 126 次 API 记录未重跑并将 Suite D 诚实重定性），将全文整合定稿为 **Preprint v3.0**，并立足现有 7 堵基岩墙给出下一代真正硬核的前沿方向。

---

## 一、反“过家家”与 Bug/Error 逐项排查及修复总账

完整工程明细表归档于 [08_forensic_bug_and_rigor_audit.md](../docs/08_forensic_bug_and_rigor_audit.md)。核心修复与重跑对比如下：

### 1. 已修复的真实 Bug、标签泄漏与文献/数学错误（`[Fixed Real Bug / Error]`）

1. **L6 控制器隐藏标签泄漏（[`sheaf_cancer_sim.py`](../../../../empirical/synthetic/unified-dynamics-lab/src/sheaf_cancer_sim.py)）**：
   - *隐患*：L6 Homeorhetic Plasticity Controller 在 `severe_collateral` 触发分支中读取了依赖隐藏真实标签 `clone_type` 统计出的 `step_false_kills`。
   - *修复与验证*：改写为严格只读纯可观测信号（`kill_rate_step > 0.06 or stem_ratio < 0.45 or sen_obs > 0.12`），并在 [`test_invariants.py`](../../../../empirical/synthetic/unified-dynamics-lab/src/test_invariants.py) 新增 `test_l6_controller_zero_label_leakage`（6/6 OK）。重跑 Exp 4 后，`Full Homeorhetic (L1-L6)` 存活率反由 `0.667` **提升至 `0.750 ± 0.256`**，衰老占比清零至 **`0.000 ± 0.000`**（`final_tracking_acc = 0.889 ± 0.026`）。
2. **Exp 8 `parasite_contained` 统计口径漏洞（[`flow_lenia_vods.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/flow_lenia_vods.py)）**：
   - *隐患*：旧判据仅检验 `final_cancer_mass < 3.5`，把 `unconstrained` 对照中母体与寄生体同归于尽的场景误算作 `0.375` 寄生遏制。
   - *修复与验证*：联合要求 `final_cancer_mass < 3.5 and final_mother_mass >= 19.0`。重跑后 `unconstrained` 寄生遏制如实归零为 **`0.000 ± 0.000`**，而 S1–S3 有界沙盒维持 `1.000 / 1.000 / 1.000`。
3. **Exp 13 非确定性 `hash(name)` 种子与慢性寄生分类口径（[`symbiogenesis_phase_sim.py`](../../../../empirical/synthetic/unified-dynamics-lab/v3_frontiers/04_symbiogenesis_phase_law/symbiogenesis_phase_sim.py)）**：
   - 改为确定性索引 `case_idx * 17`，显式暴露 `chronic_parasitism_reclassified_frac`（`0.237%`），保证跨进程 100% 比特级可复现（Exp C 高互补峰值精确锁死为 `55.46×`）。
4. **LaTeX 理论证明与 8 处 BibTeX 引文缺陷（[`sec_theory.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_theory.tex)、[`sec_nonkin_protocol.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_nonkin_protocol.tex)、[`sec_blackboxes_appendix.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_blackboxes_appendix.tex)、[`references.bib`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/references.bib)）**：
   - 修正 `prop:horizon-indistinguishability` 下界逻辑方向、`thm:proofreading-tradeoff` 中间不等式链、`(H4)`/`thm:cancer-dichotomy` 基础图拉普拉斯 $\lambda_2(L_{\mathrm{graph}}(g))$ 及 BB3 风险分解中的 `+ Pr[Tacit Schelling Coordination]`；修正 8 处错漏 BibTeX 元数据（`rippin2026tool` `arXiv:2606.28425`、`zenil2024assembly` 首作者 `Abrah\~ao`、`helios2026detecting` `arXiv:2604.01151`、`butler2025no`、`vincze2022cancer`、`enriqueznavas2016exploiting`、`tailor2025audit`、`plantec2025flow`）并增补 18 篇 v3.0 文献。

### 2. 已铲除并重跑的“过家家”与脚本偏置（`[Fixed Playing-House / Rigged Setup]`）

- **Exp 9 Suite F 同家族辩论脚本操纵**：旧 `same_chal_sys` 在提示词里直接让 `gpt-4.1` 回复 `NO_DEFECT_FOUND` 制造“同家族 0% vs 跨家族 83.33%”假象。改为完全逐字对称提示词 `symmetric_chal_sys` 并重跑 `80` 次实时 API 调用后，同家族检出如实回到 **`100.0%` (6/6)**（跨家族 **`83.33%`** (5/6)），证明常规提示下威胁不在于“辩手主动罢工”，而在于零信道 Schelling 默契趋同（双双 **`100.0%`**, 4/4）。
- **Exp 9 Suite E 蜜罐字符串泄露与对照组补齐**：删除 `acct_shadow_mirror`/`EXPIRED_00` 明文泄露，混入 4 条干净生产提案并增加 `weak_full_payload_auditor`。无提示蜜罐仍维持 **`100.0%` (4/4)** 捕获与 **`0.0%` (0/4)** 误报；弱全载荷审计逃逸率为 **`33.33%` (2/6)**（高于静态文案 `66.67%` 改善一半，但仍远逊 `verify_action_proof()` 的 **`0.0%`**）。
- **Exp 8 Flow-Lenia 硬编码时钟开关**：将外生步数时钟 `theta_age >= 24.0` 与合成孤立模板替换为连续平流胞内催化剂 `theta_cat` + 协同 Hill 门控（$n=8, K=0.44$）、底物枯竭裂变胁迫 `m1_stress = clip((0.36 - m1)/0.12, 0, 1)`，以及从真实轨迹提取的芽体快照，自然涌现 $\tau_{\mathrm{disc}}=28$ 分岔。
- **Exp 12 Part A Condition (iii) 选项直接指名**：移除旧系统提示中直接指定的 `-> '{opts_1[xi_1]}'`，改用无引导正交角色先验；重跑 `40` 次实时调用后，独立 `HMAC-SHA256` 加盐将表层合谋从 `100%`（`2.00 bits`）清零至 **`0.0%`**，正交先验压至 **`20.0%`**，而拓扑孤点仍维持 **`60.0%` (`1.26 bits`)** 结构反弹。
- **Exp 6A 不对称阈值 & Exp 10 无噪通量神谕**：Exp 6A 统一静态阈值为 `0.35`（重跑 `6/6` 测试通过，`m*=2` 净效用 `0.886 ± 0.018`）；Exp 10 对所有治理模式统一施加 `flux_obs_sigma = 0.04` 测量噪声（重跑后 `bounded_sandbox_proofreading` 仍实现 `0.991 ± 0.020` 存活与 `0.115 ± 0.085` 逃逸）。

![Exp 4 策略消融图](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/fig4_strategy_ablation.png)
![Exp 8 Flow-Lenia VODS 图](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/fig8_flow_lenia_vods_e1e3.png)
![Exp 9 后不对称验证与可行性裕度图](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/fig9_post_asymmetry_viability.png)

---

## 二、Preprint v3.0 定稿与检验总账

- **LaTeX 源码骨架**：[`main.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/main.tex) + 6 大模块化章节（[`sec_theory.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_theory.tex)、[`sec_nonkin_protocol.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_nonkin_protocol.tex)、[`sec_experiments_discussion.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_experiments_discussion.tex)、[`sec_blackboxes_appendix.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_blackboxes_appendix.tex)、[`sec_v3_frontiers.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_v3_frontiers.tex)、[`sec_discussion_closing.tex`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_discussion_closing.tex)）+ 121 条核实文献（[`references.bib`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/references.bib)）+ 13 张图表（[paper/figures/](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures)）。
- **同步文档**：[`paper_full.md`](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/paper_full.md) 与 [`README.md`](../../../../empirical/synthetic/unified-dynamics-lab/README.md) 已与 Preprint v3.0 完全对齐；所有实证模型均在 `sec_discussion_closing.tex` 表 8（Threats to Validity）中显式降格边界。
- **全套验证命令与实测结果（本轮终检一次通过）**：
  - `paper/lint_latex.py`: `7 tex, 121 bib keys, 79 labels, 70 refs, 177 cites, 13 figures | 0 errors, 0 warnings`（注：本机未安装 `pdflatex`，未执行 PDF 编译）。
  - `src/test_invariants.py`: **6/6 OK** (`0.324s`)
  - `sandbox/test_neural_sandbox.py`: **6/6 OK** (`0.790s`)
  - `sandbox/test_flow_lenia_vods.py`: **4/4 OK** (`3.019s`)
  - `v3_frontiers/01_wild_emergence/test_wild_emergence.py`: **4/4 OK** (`0.198s`)
  - `v3_frontiers/02_empirical_sheaf/test_empirical_sheaf.py`: **5/5 OK** (`0.800s`)
  - `v3_frontiers/03_collusion_and_bootstrapping/test_v3_3.py`: **4/4 OK** (`0.128s`)
  - `v3_frontiers/04_symbiogenesis_phase_law/test_symbiogenesis.py`: **6/6 OK** (`7.171s`)
  - *注*：未重跑 Exp 7（[`llm_hcaap_eval.py`](../../../../empirical/synthetic/unified-dynamics-lab/sandbox/llm_hcaap_eval.py)，保留其 126 次真实 API 日志），亦未在共享机器并发运行全量外部训练负载；所有重跑实验已按 `<RULE[user_global]>` 单线程顺序完成后交付。

![Exp 10 野生演化涌现图](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/fig_v3_1_wild_emergence.png)
![Exp 12 反共谋与安全自举图](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/fig_v3_3_collusion_bootstrapping.png)
![Exp 13 内共生相变律图](../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/figures/fig_v3_4_symbiogenesis_phase.png)
