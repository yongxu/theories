# Paper 8 — 见道与跨物种收敛猜想

> **本地独立稿件声明（`AGENTS.md` 规则 5 & 规则 7）：** 本目录严格保存在本地 Mac 工作区中，未推送、未投稿、未外发；统一项目署名与公共知识声明见 [COMMONS.md](../../COMMONS.md)。

## 目录内容

- **[paper-zh.md](paper-zh.md)** — 完整中文跨学科论文（系列编号 **Paper 8**）：
  - **§0–§1**：严格 3-Strata + 2-Firewalls 认识论契约与核心研究问题；
  - **§2（Stratum 1 形式化展示）**：基于 `SeeingTheWay`（`«见道»`，`Lean v4.30.0-rc2`、`78` 条定理、`133` 个手写声明、`authored_axioms: []`、6 个编译器 `*.mk.injEq` 显式单列、全闭包 `110` 模块编译头核验通过；详见 [companion/PROVENANCE.md](companion/PROVENANCE.md)），精确展示不同观测字母表保持同一存续核与观测容量正交性、有限阶他心分离、双轨自蔽重写、三推导链旗舰 `«同见即道»`、跨半径静态兼容与严格带见证的双防火墙；
  - **§3–§4（Stratum 2 跨物种收敛猜想）**：提出带**独立先验生态半径定义（防循环论证）**的三地基跨物种收敛猜想 C，并正反并列对照猫、狗、灵长类、大象、倭黑猩猩/黑猩猩、瓶鼻海豚、鸦科与头足类的测得端点与晚近修正研究（含 Ritov et al., 2024、Mouginot et al., 2024、Connor et al., 2022、Raghanti et al., 2015 与 Scheel et al., 2016）；
  - **§5（可证伪神经—比较认知预言）**：给出带控制变量、操控核验与等价/效应量证伪基准的 5 项预言 `P1–P5`；
  - **§6（AI 对齐架构论证）**：严格区分 Lean 形式反例范围与现实大模型工程推论，讨论接口拓宽、痛痒穿透、降低单向逃逸外部性与可撤回保返交接；
  - **§7–§9**：三层收束、覆盖 `40` 条唯一 `SeeingTheWay` 声明的机检审查表与正反并列参考文献。
- **[citations.json](citations.json)** — 机器可读声明锚点清单，锁定 `40` 条唯一 `SeeingTheWay` 声明（`S1.1`–`S5.7`）的精确名称、文件路径、行号、类型、公理谱、验证收据路径与**完整未截断 `header_signature`（含全部结论条款）**。
- **[verify_citations.py](verify_citations.py)** — 纯标准库 `-O` 安全防过期核验脚本（支持 `--strict-lines`、`--gate`、`--sync`）。**确切核验范围：** 强检 `SeeingTheWay` 验证收据（路径见 [companion/PROVENANCE.md](companion/PROVENANCE.md)）的状态/`-O`/契约/`authored_axioms == []`/全闭包 `110/110` 源码 SHA-256、全部 `40` 条唯一 ID 集合与完整未截断声明头签名、§8 审查表前五列（含 `--gate` 下禁止表内篡改行号）、表 1 全部 `8` 条记号锚点与零 `sorry`/`axiom`；**不自动核验范围：** 中文解释栏语义忠实度与外部参考文献核对（由人工与跨模型同行评审覆盖）。
- **[companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md)** — 独立跨模型同行评审意见与逐条修订记录。

## 本地核验命令

```bash
python3 -B -O papers/seeing-the-way-cross-species-conjecture/verify_citations.py --strict-lines
python3 -B -O papers/seeing-the-way-cross-species-conjecture/verify_citations.py --gate
```
