> **QUARANTINED / 隔离警告（2026-12-27）：** 本目录已从 `docs/papers/` 隔离迁至 `history/design-archive/dynamic-sheaf-anticancer-dynamics/`。零 Lean 形式化、不在 `formal/Dao` 主干；[`paper_full.md`](paper_full.md) 摘要宣称解决 *"endogenous normativity"* 与 [`THEWAY.md`](../../../THEWAY.md) `独 ⊭` 及 [`docs/LOOP.md`](../../../docs/LOOP.md) `L11` 开放状态冲突，严禁作为主干已证结论引用。

# 动态层论稳流、Type II 伪装与开放多智能体非亲缘防癌协议（Preprint v4.0）

**Homeorhetic Sheaf Dynamics: Boundary Breakdown, Type II Spoofing, and Non-Kin Anti-Cancer Governance for Multi-Agent Systems**

> **证据地位声明 · Evidence Standing Firewall**  
> 本论文手稿（Preprint v4.0）及配套 `17` 组实验构建于**合成动力学模型（向量化晶格层仿真、连续介质 Flow-Lenia、野生演化多智能体、离散事件并行催化）、PyTorch 神经探针与公开 `GSE147405` 癌细胞 EMT 单细胞转录组、以及有界实时 LLM API 沙盒（`377` 次调用）**之上，不含 Lean 4 形式化证明（`0` 个 `.lean` 文件）。请勿将本论文的合成/公共转录组/沙盒结果与 [`formal/Dao/`](../../../formal/README.md) 的零隐藏公理 Lean 证明或 [`empirical/llm/`](../../../empirical/TESTS.md) 的开源权重 GPU 实测混为一谈。

---

## 核心文件与入口 · Manuscript Files

| 文件 | 说明 |
| :--- | :--- |
| [**`paper_full.md`**](paper_full.md) | 完整 `1-to-1` 可读版预印本（含中文执行摘要、全英文 Sections 1–11 及嵌入 `17` 张多面板图表） |
| [**`main.tex`**](main.tex) | LaTeX 主控源文件（零 CJK 字符，可直接打包上传 Overleaf 编译 PDF） |
| [`sec_theory.tex`](sec_theory.tex) | 认识论边界、$\mathbf{Poly}$ 耦合动态话语层、Theorems 1–3 与 Corollary 2.1（Type I / Type II 癌变二分） |
| [`sec_nonkin_protocol.tex`](sec_nonkin_protocol.tex) | 非亲缘（$r=0$）退出均衡、Theorems 4–5（动力学校对热力学/时延联立界）、HCAAP L1–L6 红队加固协议 |
| [`sec_experiments_discussion.tex`](sec_experiments_discussion.tex) | 核心实证章节（Experiments 1–9） |
| [`sec_blackboxes_appendix.tex`](sec_blackboxes_appendix.tex) | 四大黑箱形式化延伸（BB1–BB4）与七堵不可约简基岩墙 |
| [`sec_v3_frontiers.tex`](sec_v3_frontiers.tex) | v3.0 前沿实证（Experiments 10–13 与替代消灭 vs. 内共生升维相变律） |
| [`sec_v4_frontiers.tex`](sec_v4_frontiers.tex) | v4.0 开放世界前沿实证（Experiments 14–17：`GSE147405` $SO(d)$ EMT 层析与 Git 审计、休眠子空间探针、构造性神经认证与对称轨道破缺、并行 PCA 催化） |
| [`sec_discussion_closing.tex`](sec_discussion_closing.tex) | 比较肿瘤学、四条结构断层、有效性威胁表（Exp 1–17）与四大未解硬问题 |
| [`references.bib`](references.bib) | 去重主 BibTeX 库（`127` 条已核验文献；另含分卷库 [`refs_theory.bib`](refs_theory.bib)、[`refs_nonkin.bib`](refs_nonkin.bib)、[`refs_blackboxes.bib`](refs_blackboxes.bib)） |
| [`lint_latex.py`](lint_latex.py) | 静态 LaTeX / BibTeX / 标签 / 引用 / 图表路径完整性校验器 |
| `figures/` | `17` 张多面板出版级配图（`fig1`–`fig9`、`fig_v3_1`–`fig_v3_4`、`fig_v4_1`–`fig_v4_4`，各含 `.png` 与矢量 `.pdf` 共 `34` 个文件） |

---

## 关联档案与可复现实验室 · Companion Dossier & Lab

- **理论架构、四大黑箱攻关与科学审校档案：** [`docs/design/unified-dynamics-foundation/`](../../../docs/design/unified-dynamics-foundation/README.md)（含 `01`–`08` 技术档案、`bb1`–`bb4` 黑箱专著与 `7` 份阶段总报告）
- **可复现计算实验实验室（Exp 1–17）：** [`empirical/synthetic/unified-dynamics-lab/`](../../../empirical/synthetic/unified-dynamics-lab/README.md)（含 `src/`、`sandbox/`、`v3_frontiers/`、`v4_frontiers/` 与 `11` 套单元测试）

---

## 本地静态校验与编译 · Verification & Build

```bash
# 从仓库根目录运行静态 LaTeX/BibTeX 完整校验（期望：0 errors, 0 warnings）
python3 -B history/design-archive/dynamic-sheaf-anticancer-dynamics/lint_latex.py
```

若本机未安装 `pdflatex`，可将 `history/design-archive/dynamic-sheaf-anticancer-dynamics/` 整个目录（含 `*.tex`、`*.bib` 与 `figures/`）打包上传 Overleaf 编译 PDF。
