> [!NOTE] ARCHIVED
> **历史归档提示（[`ARCHIVED.md`](ARCHIVED.md)）：** 本目录（`daoli-wasm/wen-core/`，`WEN7`）已正式冻结归档，四柱母核已通过 `文理收四柱` 向下折叠入现行主干 [`daoli-wasm/wen-li/`](../wen-li/WENLI-SELF-VERIFICATION-REPORT.md)；现有文件仅保留作只读向后回归基线。

# 「文 3.0」四柱九域生成元压缩与核验实测报告（`WEN7`）

> **状态与核验基准：** 本报告所有计数、内存水位与压缩比均直接取自 [`verify_wen_core.py`](verify_wen_core.py)（`daoli_elab_wasm.wasm` × 冻结 `daoli_kernel_wasm.wasm` `178,251 B` SHA-256 `18a4c3069ffa82d0...` × 自举 `wen-kernel.wasm` `194,449 B` `0` 导入）及 [`folding_map.json`](folding_map.json) 的实测输出；受 [`AGENTS.md`](../../AGENTS.md) 规则 1、2 与 `验 ⊭` / `独 ⊭` 边界约束。

---

## 一、核心生成元压缩总账

1. **生成元压缩比（`45` 不可约母律 → `373` 条 `L0` 定理，`8.29x`）：**
   - 四根不可约母柱（`一观盲` `13`、`二存耗` `19`、`三合阻` `6` + `三合阻下` `1` = `7`、`四展开` `6`）共凝练 **`45` 条不可约母定律**（见 [`folding_map.json`](folding_map.json)）。
   - 依 [`folding_map.json`](folding_map.json) 精确划分，全量 `9` 个 `Init`-only `L0` Lean 模块共 **`373`** 条定理，由 **`45`** 条母律 + **`212`** 条直接折叠定理 + **`116`** 条增量领域构造/反例构成（**`8.29x`** 定理/生成元比）。
   - 本期 [`WenCoreEquiv/`](../wen-equivalence/WenCoreEquiv/) 以 `Init`-only（`0` 公理、`0` `sorry`、`0` `propext`/`funext`/`simp`/`Mathlib`）实证桥接 **`220` 条核心定理**（Stage 2A `82` 条 + Stage 2B `138` 条），并由 [`素核总纲.wen`](素核总纲.wen) → [`CoreSpineExport.lean`](../wen-equivalence/WenCoreExport/CoreSpineExport.lean) 将四柱代表性母律（`Closed.cannot_entail`、`gfp_step_viability`、`total_refutes_crossed_relations`、`gap_unsaid`）合束为单根出口。
2. **零重复共享率（`13 → 0` 重复前导）：**
   - 在单体移植阶段（[`daoli-wasm/wen-becoming/`](../wen-becoming/) `13` 文件，`5,812` 总行 / `5,172` 代码行，`921` 律），`Exists`/`Prod`/`List`/`Mem`/`Dec`/`Perm`/`Le`/`Process`/`Trace` 与 `eq_*`/`da_*`/`le_*`/`total`/`listMap`/`mem_*` 在各文件间重复复制 `13` 遍。
   - 在 `daoli-wasm/wen-core/` 中，上述共享原语仅在 [`素序.wen`](素序.wen)（`92` 总行 / `83` 代码行）声明 **1 次**；`Box`/`Closed` 等 Pillar 1 原语仅在 [`一观盲.wen`](一观盲.wen) 声明 **1 次**。机械审计（`verify_wen_core.py`）确认全 **`15/15`** 模块重复前导为 **`0`**。
3. **可达锥剪枝（Cone Pruning）与四柱总纲压缩：**
   - [`素核总纲.wen`](素核总纲.wen) 导入 `素序` + `一观盲` + `二存耗` + `三合阻` + `四展开` 共 **`361`** 条全局声明，经 `daoli-elab` / `daoli-goal` 可达锥剪枝后仅保留 **`28` 条**（**`12.89x` 声明剪枝比**，`dcert = 36,131 B`，`goal_dcert = 10,279 B`），冻结 `daoli_kernel_wasm.wasm` 校验仅耗 **`1.11 MiB`（`1,162,616 B`）**（远低于 `12 MiB` 目标与 `16 MiB` 冻结上限）。
4. **防跨模块篡改锚点（`#100` 加固，`210/210` 拒绝）：**
   - 全部 `15` 个模块的 `*总束` / `素核总纲` 根定理均在定理类型中显式绑定各自模块的核心母律/导出律，`goal_dcert` 彼此唯一；负向交叉篡改矩阵实测 **`210/210`（`15 × 14`）** 跨模块 `goal_dcert` 互换在冻结 `daoli_kernel_wasm.wasm` 与自举 `wen-kernel.wasm` 上均被 **`100%` 拒绝**。

---

## 二、全 15 模块实测指标与锥剪枝明细

所有模块均通过 `compile_module_graph`（`goal_origin === "daoli-goal"`、`stratum === "S1"`），并在冻结 `daoli_kernel_wasm.wasm` 与自举 `wen-kernel.wasm` 上取得字节级一致的 `op 1` 与 `op 2` Lean 4 导出：

| 模块 | 角色 | 总声明 → 锥声明（剪枝比） | `dcert` / `goal` (B) | `k1_alloc` (`daoli-kernel`) | `w1_alloc` (`wen-kernel`) | 源码行数（代码行） | `Equiv` 桥数 | 对比 `wen-becoming/` & Lean 4 净增量 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| [`素序.wen`](素序.wen) | 共享基底 | `47 → 41` (`1.15x`) | `34,129` / `2,127` | `1.22 MiB` (`1,284,213 B`) | `1.10 MiB` | `92` (`83`) | — | 取代 `13` 份重复前导（vs `Prelude.lean` `1,351(904)` 行） |
| [`一观盲.wen`](一观盲.wen) | P1 母柱 | `80 → 57` (`1.40x`) | `98,972` / `4,046` | `2.78 MiB` (`2,915,507 B`) | `3.35 MiB` | `252` (`227`) | `16` | `-56` 行 vs `观盲.wen` `308(293)`；vs `Modal.lean` `871(536)` |
| [`二存耗.wen`](二存耗.wen) | P2 母柱 | `187 → 136` (`1.38x`) | `288,550` / `5,687` | `11.41 MiB` (`11,960,418 B`) | `12.96 MiB` | `612` (`517`) | `27` | 承载 `19` 条 P2 存续/迭代/耗散母律 |
| [`三合阻.wen`](三合阻.wen) | P3 母柱上 | `189 → 147` (`1.29x`) | `310,675` / `15,114` | `12.54 MiB` (`13,150,151 B`) | `14.68 MiB` | `750` (`671`) | `6` | 承载 P3 母律 `1–6`（反标量化/秩稳定/鸽巢/环/Bézout） |
| [`三合阻下.wen`](三合阻下.wen) | P3 母柱下 | `227 → 146` (`1.55x`) | `248,489` / `8,246` | `11.19 MiB` (`11,731,402 B`) | `12.27 MiB` | `311` (`274`) | `2` | 承载 P3 母律 `7`（`coprime_phase_hit` + CRT，控入 `16 MiB`） |
| [`四展开.wen`](四展开.wen) | P4 母柱 | `78 → 54` (`1.44x`) | `61,333` / `7,148` | `2.50 MiB` (`2,622,495 B`) | `2.70 MiB` | `199` (`170`) | `6` | 承载 `6` 条 Lawvere 对角/开放展开母律 |
| [`素核总纲.wen`](素核总纲.wen) | 四柱总纲 | `361 → 28` (`12.89x`) | `36,131` / `10,279` | `1.11 MiB` (`1,162,616 B`) | `1.26 MiB` | `30` (`28`) | — | 四柱合束出口 → `CoreSpineExport.lean` (`27,478 B`) |
| [`导/验界导.wen`](导/验界导.wen) | 领域折叠 | `87 → 22` (`3.95x`) | `28,422` / `2,660` | `0.58 MiB` (`610,459 B`) | `0.66 MiB` | `64` (`56`) | `6` | `+23` 行 vs `验界.wen` `41(36)`（去重改用 `引 素序; 引 一观盲;`）；`6/6` `FinitePrefixFirewall` (`105` 行 Lean) |
| [`导/对角导.wen`](导/对角导.wen) | 领域折叠 | `91 → 66` (`1.38x`) | `83,998` / `5,720` | `3.03 MiB` (`3,175,191 B`) | `3.43 MiB` | `86` (`69`) | `18` | `-56` 行 vs `对角.wen` `142(121)`；`18/18` `Kernel.Diagonal` (`182` 行 Lean) |
| [`导/独界导.wen`](导/独界导.wen) | 领域折叠 | `177 → 124` (`1.43x`) | `247,290` / `12,588` | `12.23 MiB` (`12,820,587 B`) | `17.07 MiB` | `583` (`511`) | `36` | 折叠自 `一观盲`；对比 `独界上+下` `1,177(1,048)` 行 / `EvaluativeIndependence.lean` `1,551(1,098)` 行 |
| [`导/迭核导.wen`](导/迭核导.wen) | 领域折叠 | `203 → 67` (`3.03x`) | `137,845` / `8,988` | `5.35 MiB` (`5,605,500 B`) | `6.26 MiB` | `135` (`113`) | `26` | `-58` 行 vs `迭核.wen` `193(164)`；`26/26` `PredicateIteration` (`345` 行 Lean) |
| [`导/存核导.wen`](导/存核导.wen) | 领域折叠 | `208 → 81` (`2.57x`) | `159,542` / `8,276` | `5.82 MiB` (`6,099,163 B`) | `6.92 MiB` | `144` (`118`) | `14` | `-418` 行 vs `存核.wen` `562(484)`（含 `存核下` `371` 总 `933`）；vs `Viability.lean` `695` 行 |
| [`导/耗散导.wen`](导/耗散导.wen) | 领域折叠 | `201 → 76` (`2.64x`) | `202,584` / `10,922` | `7.17 MiB` (`7,515,309 B`) | `9.98 MiB` | `160` (`141`) | `23` | `-366` 行 vs `耗散.wen` `526(447)`（含 `耗散下` `498` 总 `1,024`）；vs `DissipativeOpen.lean` `705` 行 |
| [`导/合阻导.wen`](导/合阻导.wen) | 领域折叠 | `204 → 73` (`2.79x`) | `102,394` / `5,625` | `3.93 MiB` (`4,125,043 B`) | `4.07 MiB` | `105` (`89`) | `14` | `-380` 行 vs `合阻.wen` `485(416)`；vs `Enriched.lean` `575` 行 |
| [`导/限计导.wen`](导/限计导.wen) | 领域折叠 | `226 → 179` (`1.26x`) | `405,987` / `13,624` | `15.80 MiB` (`16,563,105 B`) | `18.58 MiB` | `268` (`230`) | `26` | `-462` 行 vs `限计.wen` `730(637)`（含 `限计下` `789` 总 `1,519`）；vs `FiniteCounting.lean` `919` 行 |
| **合计** | **`1+5+1+8`** | — | — | **全 `15/15` `< 16 MiB`** | 均 `ok=true` | **`3,791` (`3,343`)** | **`220`** | 对比 `wen-becoming/` `5,812(5,172)` 行；Lean 4 `L0+Prelude` `7,299(4,945)` 行 |

---

## 三、诚实边界声明（`Rule 2` · `验 ⊭` · `独 ⊭`）

1. **覆盖范围实情：** `folding_map.json` 将全量 `373` 条 `L0` 定理映射至 `45` 条母律；本期 [`WenCoreEquiv/`](../wen-equivalence/WenCoreEquiv/) 实证桥接其中 **`220` 条**核心母律与脊柱定理（`Firewall` `6/6`、`Diagonal` `18/18`、`PredicateIteration` `26/26`、`Modal` 母核 `16/75`、`EvaluativeIndependence` `36/93`、`Viability` `14/49`、`DissipativeOpen` `23/32`、`Enriched` `14/31`、`FiniteCounting` `26/43`，以及四柱总纲独立无公理导出 `CoreSpineExport.lean`）。未桥接的 `153` 条外围/推论定理仍在 [`wen-equivalence/WenEquivalence/`](../wen-equivalence/WenEquivalence/)（`WEN6` `374/374` 实时 `↔` 桥）保持全量覆盖。
2. **冻结 `16 MiB` 内存边界：** Pillar 3 第 `7` 条母律（`coprime_phase_hit` + CRT）独立拆分至 [`三合阻下.wen`](三合阻下.wen)（`k1_alloc = 11.19 MiB`），以免与环/鸽巢合并于 `导/限计导.wen` 后突破冻结 `daoli_kernel_wasm.wasm` 的 `16 MiB` 竞技场硬上限（当前 `导/限计导.wen` `k1_alloc = 15.80 MiB` 贴近 `16 MiB` 上限；`wen-kernel.wasm` 为单调线性 bump arena，在 `导/独界导` `17.07 MiB` 与 `导/限计导` `18.58 MiB` 上均返回 `ok = true`）。`daoli_elab_wasm.wasm` 的内部 WASM 暂存堆上限设为 `256 MiB`（冻结内核 `daoli_kernel_wasm.wasm` 保持 `178,251 B` / `128 MiB` / `16 MiB` 零改动）。
3. **非永恒安全证书（`验 ⊭` / `独 ⊭`）：** 全套件通过仅证明已检验的 `15` 份证书、`210` 组跨模块篡改控件与 `220` 条形式桥梁未见违例，不构成对未检输入或物理现实的永恒安全证书，亦不从动力学推导规范判断。
