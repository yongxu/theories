# Row `FP1` · 从无前提的变化与结构到四根不可约支柱（演化纪实与结构必然性论文）

**How Four Irreducible Pillars Emerged From Nothing But Change and Structure**

- **中文主稿：** [paper-zh.md](paper-zh.md)
- **English Companion:** [paper-en.md](paper-en.md)
- **机检声明清单：** [citations.json](citations.json)（`40` 条 Lean 4 锚点 `C01`–`C40`，绑定 `Becoming`、`OperationalSpace`、`UnificationFrontiers` 与 `ConstructiveSynthesis` 四份 SHA-256 验证收据，外加 `20` 份历史一手文献溯源；`C11–C12` 已迁移至规则状态单调的 `StatefulReadsShare`，当前 `main` 上的 [`Dao.Core.Observation.ReadsShare`](../../../formal/Dao/Core/Kernel/Observation.lean#L644-L678) 亦已同步升级）
- **独立核查脚本：** [verify_citations.py](verify_citations.py)

## 核心问题

本论文回答一个贯通整个仓库的根源问题：
> 我们一开始从“变化、结构、以及结构怎样变化”这样几乎没有底座的地方往外推，为什么最后没有停在一句一元格言，而是长出了**四根彼此不可约的支柱（观与盲 `P1` · 存与耗 `P2` · 合与阻 `P3` · 展与开 `P4`）**？在这条路上究竟撞上了什么、放弃了什么、又为什么这四个结构在数学上躲不开？

## 八个关键转折速览

1. **2022-04-07 原点**：2022-04-07_World-of-Possibilities.txt (`archive/v1-final:sources/00-early-2021-2022/recovered-text/2022-04-07_World-of-Possibilities.txt`) 的 23 行开篇与“否则必陷入自指”的四年伏笔；
2. **2024-07 – 2026-05**：单价值竞争、元吸引子、`The Fork` 放弃与 `间/系/开`、`Lean 4` 一致性校验入场；
3. **2026-10-09 – 10-23**：零公理 `Init` 纯核（排斥 `propext`）、`registers -> couples into` 去二元，以及测出 `Becoming.Grammar` 的“一根之界”；
4. **2026-10-20**：对抗审阅判定“没有研究级新数学”，转向可证伪经验命题 `Theses T1–T8`；
5. **2026-10-26 & 11-06**：`LA2` 与 `UE31b`（`0.83` vs `0.004`）实证败绩钉死“模世之界 `验 ⊭`”（`NEVER_CERTIFIED_BY_FINITE_LOGS`）；
6. **2026-10-11 – 11-10**：四步剥离规范偷渡（`G0` 降格、`ReadsNoOrder.not_entails`、`ParamIndep.cannot_entail`），立起“律义之界 `独 ⊭`”与 [THEWAY.md](../../../THEWAY.md)；
7. **2026-11-10 – 12-07**：从 148 个包 / 7 套重叠分类危机，经 `kernel_table.py` 编译证明项审计大坍缩为“一动四柱 × 构策面”；
8. **2026-12-07 – 12-08**：`UF1`（`AbstractDynamics` 逆表示必然 + 五组极小性见证）与 `UF2`（单一 `dc_MovingCut` 投射四柱）合拢圆环。

## 核查命令

> 说明：`verify_citations.py` 依赖 cutover 前的 `papers.paperkit` 与 `experiments/integrated-correction/...` 路径，需在 `archive/v1-final` 或 `refs/salvage/20261210-pre-v1-0415` 检出环境下运行（文内历史路径已同步标注为对应快照锚点）。

```bash
python3 -B -O papers/how-four-pillars-emerged-from-change/verify_citations.py --strict-lines
python3 -B -O papers/how-four-pillars-emerged-from-change/verify_citations.py --gate
```
