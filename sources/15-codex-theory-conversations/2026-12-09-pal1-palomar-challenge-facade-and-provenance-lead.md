# `PAL1` 立项归档：Palomar 极薄挑战门面与核心溯源矩阵（Lead Session 设立）

- **日期：** 2026-12-09（本地）
- **工作项：** `PAL1`（`order: 332`）
- **来源上下文：** 继对 `openai/math` Result Family 381（四维光滑庞加莱猜想证伪）与 `PalomarRegistry`、`anthropics/formal-math`、`scottnarmstrong/yang-mills-informalization` 的调研评估后，Ren 于本轮对话确认由本独立 session 担任 `PAL1` 专题 Lead。

---

## Ren 原话（2026-12-09，原样留存）

> 现在我们有任何的 session 在做这个吗？我们现在的阶段应该去有一个 session 去 lead 这项工作吗？
> *(引用内容)*：
> 工程与外部公信力升级：借走 PalomarRegistry + yang-mills-informalization 两套架构
> - 借 Palomar 的“薄挑战门面 + nanoda 双核”：把本仓最核心的母定理（四柱 + 双不可推 验 ⊭/独 ⊭ + TGS1）单独封装成一份 100 行内的 Challenge.lean + comparator.json，让任何外部学者 3 分钟就能用行业统一标准验明我们的逻辑真金，不再被 136 个扩展域吓退。
> - 借 yang-mills-informalization 的“五层可读化 + provenance.md 溯源矩阵”：它把百万行代码拆成“1 页精确声明 → 总览 → 架构 → 单元映射 Lean 行号 → 逐句审校”，并且专门写清“哪些是古典既有思想、哪些是真正原创”——这与我们 AGENTS.md 的诚实地板与减法目标高度契合。

> 好的，现在我给了你一个新的 session，你现在就作为这个 lead，来让我们的整个项目和谐地运行下去。现在如果有任何需要改动改进的东西，你就改动和改进。如果有任何 situation 你需要去进一步地去做你的工作，你就 watch 那些 situation。

---

## 职责边界与不变量（Rule 4 / Rule 7）

1. **只补真缺口，不重造导航层：** 在仓库既有四门面（`ONE-PAGE`、`KERNEL`、`ALIGNMENT-FOUNDATION`、`LIVING-LENSES`）之外，新增：
   - 极薄 Palomar 风格验收门面 `palomar/`（`Challenge.lean`、`Solution.lean`、`comparator.json`、`formalization.yaml`、`verify_palomar.py`、`test_palomar.py`、`palomar-verification.json`，严格不新建第二个 `lakefile.toml`）；
   - 硬核原创性与古典溯源矩阵 [`PROVENANCE.md`](../../theories/becoming/topics/PROVENANCE.md)（[`中文`](../../theories/becoming/topics/PROVENANCE.zh.md)），并作为 Step 0 接入 [`HUMAN-AUDIT-GUIDE.md`](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.md)。
2. **严格守 `test_lean_manifest_sync` 与热点纪律：** 零新建 `*lakefile*`、零触碰 `KERNEL.md`/`LIVING-LENSES.md`/`README.md`/`BECOMING-WORKBOARD.md`/`sources/README.md`/`_process/DIRECTIVE-INDEX.md`/`papers/CATALOG.json`；全通过 `merge_train.py enqueue` 入队由 `HC1` 统一合并。
3. **持续 Watch 队列：** `TGS1`（交胶裂，待落地后追加进 `palomar/Challenge.lean` 与 `PROVENANCE.md`）、`WEN7` / `WFB1` / `ISO1` / `PCGT1` 收口与外部冷读 `A3_independent_human_cold_read`。
4. **默认本地（Rule 7）：** 本阶段全部内容保持本地完备，不 push、不向外部 registry 提交、不消耗付费算力。
