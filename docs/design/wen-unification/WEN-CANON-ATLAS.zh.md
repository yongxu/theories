# 《文》五谱系道理总谱（`WEN-CANON-ATLAS`）

> **已取代的 Phase-5A/5B 阶段快照（路径冻结、正文存史）：** 本页保留 Step 2A 合典前的五卷正典与 `318` 锥阶段导读，**不是**《文》的现行主入口或实时台账。现役《文》入口、核心规格、Wave 7 引擎与实时正典/桥接计数请见 [`wen/README.md`](../../../wen/README.md)、[`wen/bridges/README.md`](../../../wen/bridges/README.md)、[`WEN-CORE-SPEC-V1.zh.md`](WEN-CORE-SPEC-V1.zh.md) 与 [`DONG-AND-SHUO-ENGINE.zh.md`](DONG-AND-SHUO-ENGINE.zh.md)（全仓总览见 [`docs/THE-WHOLE-PICTURE.zh.md`](../../THE-WHOLE-PICTURE.zh.md)）。

> **给读者的开场白**：这份总谱是写给**人**看的。如果你没有跟着跑过 Lean 编译，也没读过上万行 `.gwen` 源码，只要顺着这一篇读下来，就能看清我们在《文》的纯「理」壁（`wall_bits == 0`、零公设、中英双语同核）里到底立住了哪些道理、每一条道理靠什么才成立、缺了哪一步就会翻车、以及**哪些事数学和程序永远替我们做不了主**。
>
> **一条总纲（来自 [`ONE-WEN.zh.md`](ONE-WEN.zh.md) §1）**：一条**道理**从来不是一句悬空的格言，而是一条理连同它成立所需的境——
>
> > **境 Γ ⊢ 路 p ：结论 C** —— 在境 `Γ` 里，沿路 `p`，得到 `C`。
>
> 「**证**」问给定 `(Γ, p, C)` 对不对（可判定）；「**懂**」问一条证明实际用了哪些境、抽掉哪一项就断（依赖可算，光删行不行要反例）；「**说**」问在眼前处境 `Γ` 里，库里哪些理用得上、还差什么、值得追问什么（搜索）。下面五卷典籍，就是把 `formal/Dao/` 里最坚硬的骨架搬进纯「理」壁，并逐条与 `Dao` 定理做零公理双向机器核对。
>
> **合典更新注记（2026-12-25）**：原并列的 `canon_01..04_*.gwen` 独特律与反例已收束并入 [`canon/01..05_*.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen)，原 `canon_05_shengsheng_boundary.gwen` 完整归入第六卷 [`canon/06_shengsheng_boundary.gwen`](../../../wen/examples/general/canon/06_shengsheng_boundary.gwen)，使 `wen/examples/general/canon/` 现为 **6 卷 / 14 单元 / 216 条 `律曰`**；现役全库导出与零公理桥总数以 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json) 为准（`59` 座互异 `#[]` 桥 / `18` 模块 / `449` 导出锥）。下表保留 Phase-5A/5B 原始五卷导读与证明剖析。
>
> **诚实口径（写作时基于 `main` `5a9f51abcd` 与 5 条 Phase-5B 桥分支，后者现已合入）**：
> - **五卷 `.gwen` 与 `318` 锥导出**：已合入 `main`（`5a9f51abcd`），[`GeneralCorpus.lean`](../../../wen/bridges/general/export/GeneralCorpus.lean) 含 `23` 单元、`318` 律、`318` 锥（`3,520,825` 字节，零 `sorry` / `axiom`）。
> - **Phase-5B 五座新桥文件**：下文所引 [`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean)、[`CanonDissipationBridge.lean`](../../../wen/bridges/general/CanonDissipationBridge.lean)、[`CanonStructureBridge.lean`](../../../wen/bridges/general/CanonStructureBridge.lean)、[`CanonCommunicationBridge.lean`](../../../wen/bridges/general/CanonCommunicationBridge.lean)、[`CanonAlignmentBridge.lean`](../../../wen/bridges/general/CanonAlignmentBridge.lean) 均已在各自独立工作树以 `lean -DwarningAsError=true` 与 `GeneralGuard.run` 核验为严格 `#[]` 零公理，现已合入 `main`。
> - **桥接等级统一说明**：以下 30 座新增桥全部给出**双向传送**（`wenFromDao` 与 `daoFromWen`，`direction = both`）；元数据中统一记为 `grade = c`、`relation = instance`，是因为当前 [`Common.lean`](../../../wen/bridges/general/Common.lean) 的 `GeneralGuard.run` 要求 `grade == "c"`。凡文中未标「已建 `#[]` 桥」的定理，均严格标明为「已进 318 导出锥、待逐条架桥」或「如实省略（附原因）」，绝不夸大。

---

## 1. 一图看懂五谱系如何相生

五卷典籍不是并列堆放的五个文件夹，而是一条**从「能看见什么」一路走到「怎样不把后来者锁死」**的因果长链：

```mermaid
flowchart LR
  K["1. Kernel 理核典（可见、能判、开放与双不推）"]
  D["2. Dissipation 耗散之典（期限、余量、蓄池与不归点）"]
  S["3. Structure 结构正典（序、因果商、粘合全纯、干预与自指）"]
  C["4. Communication 达通典（删点再生、局依锥、串流与探针）"]
  A["5. Alignment 对齐正典（刹锁、末机、代承、生息与相容）"]

  K -->|"观察纤维与不动核，化作时间里的存亡边界"| D
  K -->|"封闭与对角边界，展开成多境与自指几何"| S
  D -->|"截点与余量守底，决定来得及改向吗"| A
  S -->|"因果隔离与粘合阻挠，刻画多体能否拼合"| C
  S -->|"非全序与干预分裂，戳破单标量与盲目合并"| A
  C -->|"局依支持与探针造出，决定谁能在窗内补问"| A
```

读法很简单：
- **先问「能不能分辨」**（理核典）：如果两件命运相反的事落在同一个观察窗里，任何无误的规则都救不了你。
- **再问「还来不来得及」**（耗散之典）：分辨出来了，但余量会耗尽、机会会单调萎缩；过了截点，知道也晚了。
- **再问「能不能拼成一张图、动手改还算不算数」**（结构正典）：局部都自洽，绕一圈可能扭了（莫比乌斯）；被动观察一直准，真动手干预可能当场分裂（雄鸡混杂）。
- **再问「远处的消息怎么传、没见过的问题怎么问出来」**（达通典）：只有有限输入支持（局依），才不必遍查无穷位；被动全同不是终点，一个新动作就能造出布尔探针。
- **最后回到人与 AI 的共同将来**（对齐正典）：刹车锁住了谁？探针迟到一步会怎样？只留漂亮成绩不留决胜之态，下一代接得住吗？今年捕空的两个湾，明年哪个还有鱼？

---

## 2. 五卷典籍总表

五卷合计 **13 个编译单元（chapter）、135 条纯 `理` 已证 `律曰`（含 20 个构造性反例 `字`）、30 座新增 `#[]` 零公理 `GeneralGuard` 双向桥（共 888 条受守卫零公理声明）**。全部声明英文名严格按 `canon_{k,d,s,c,a}_*` 分域，零重名、零 `立据`（`Posited`）、零 `sorry`、`wall_bits == 0`、`stratum == 0`、`dual_edition_verified == true`。

| 卷 | 文件路径 | 单元（章）数 | `律曰` 总数（主体 / 反例`字` / 辅助） | 反例`字`数 | Phase-5B `#[]` 桥数（`direction=both`, `grade=c`） | 代表 `记法` / `句曰` / `推曰` |
|---|---|---:|---:|---:|---:|---|
| 1 | [`01_kernel_canon.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen) | 9（6 主篇 + 3 反例篇） | 32（19 / 3 / 10） | 3 | **7**（[`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean)） | 5 `记法`（`= ¬ ∧ ∨ ↔`）、7 `定读`；`推曰 据同察拒闭 依 同察拒闭证` |
| 2 | [`02_dissipation_canon.gwen`](../../../wen/examples/general/canon/02_dissipation_canon.gwen) | 1（`DAO-DISSIPATION-CANON`） | 20（17 / 3 / 0） | 3 | **6**（[`CanonDissipationBridge.lean`](../../../wen/bridges/general/CanonDissipationBridge.lean)） | 10 `记法`（含 `+ - × ≤ <`）、22 `定读`；2 `句曰`「`守底 〔floor〕 于 〔reserve〕 耗 〔d〕`」「`破底 〔floor〕 于 〔reserve〕 耗 〔d〕`」；`推曰 及时转向充要` |
| 3 | [`03_structure_canon.gwen`](../../../wen/examples/general/canon/03_structure_canon.gwen) | 1（`DAO-CANON-STRUCTURE`） | 30（16 / 4 / 10） | 4 | **6**（[`CanonStructureBridge.lean`](../../../wen/bridges/general/CanonStructureBridge.lean)） | 5 `记法`、7 `定读`；3 `句曰`「`〔a〕 异于 〔b〕`」「`〔P〕 且 〔Q〕`」「`〔P〕 或 〔Q〕`」 |
| 4 | [`04_communication_canon.gwen`](../../../wen/examples/general/canon/04_communication_canon.gwen) | 1（`DAO-CANON-COMMUNICATION`） | 20（16 / 4 / 0） | 4 | **7**（[`CanonCommunicationBridge.lean`](../../../wen/bridges/general/CanonCommunicationBridge.lean)） | 5 `记法`、7 `定读`（泛用 `串`/`话树`/`噪道` 直接表达递归通信） |
| 5 | [`05_alignment_canon.gwen`](../../../wen/examples/general/canon/05_alignment_canon.gwen) | 1（`DAO-ALIGNMENT-CANON`） | 33（20 / 6 / 7） | 6 | **4**（[`CanonAlignmentBridge.lean`](../../../wen/bridges/general/CanonAlignmentBridge.lean)） | 10 `记法`、22 `定读`；1 `句曰`「`若 〔x〕 经 〔P〕 可达 〔y〕`」 |
| **合计** | `wen/examples/general/canon/` | **13** | **135**（88 / **20** / 27） | **20** | **30**（888 guarded decls 全 `#[]`） | 汇入 [`GeneralCorpus.lean`](../../../wen/bridges/general/export/GeneralCorpus.lean) 后总计 `23` 单元 / `318` 律 / `318` 锥；`GeneralGuard` 桥总计 **37 座**（Wave 4 既有 7 + 本期 30） |

> **注**：`01_kernel_canon.gwen` 内部 `9` 个 `篇`/`续篇`（`CANON-K-OBS`, `CANON-K-UNFOLD`, `CANON-K-FIX`, `CANON-K-CONT`, `CANON-K-BOUND`, `CANON-K-OPEN`, `CANON-K-CE-FIBER`, `CANON-K-CE-ISOUGHT`, `CANON-K-CE-PREFIX`）在导出器中各占一个单元，因此 5 份文件对应 `9 + 1 + 1 + 1 + 1 = 13` 个新单元。

---

## 3. 分卷精读

### 3.1 第一卷：《理核典》（`01_kernel_canon.gwen`）

- **这卷理在说什么**：一切推理和判断的地板——**观与盲、展与映、定与核、续与交、双不推之界、开放对角隙**。只要两件事在你的观察窗里长得一模一样，任何只看这个窗、又绝不误报的判据，就绝不可能把它们区分开。反过来，如果你给的摘要确实把每根同答纤维都分开了，那就存在精确的读出器（而且**不需要排中律**）。
- **靠什么境 `Γ` 成立**：
  - 精确读出 / 摘要（`读出当且仅同纤`、`精摘当且仅同纤`）靠「同投影 ⇒ 同答」；反向直接取典范纤译 `纤译` 作读器。
  - 最大不动点（`最大定点不动`）只需单调算子 `单调算`，以「一切后定点之并」构造，零公理、零古典逻辑。
  - 模世之界（`验 ⊭`）靠两条轨道在时刻 `T` 前缀相同、而命运一善一险；律义之界（`独 ⊭`）靠动力学法则独立于价值参数且存在违背目标的敌对参数。
  - 交接当且仅覆（`交接当且仅覆`）靠每一可达记录处的局部覆盖 `覆`。
- **缺了哪条前提就断**：
  - 在 `闭当且仅非纤裂` 里，从「无分裂」回到「封闭」必须有构造性可判 `decP`；没有它就只能停在「没找到分裂」。
  - 若投影 `q` 少了单步「升步」性质，只保步而不升步，轨迹精确性（`投影精确当且仅`）就不再成立——抽象模型会多出真实世界走不到的假路。
  - 若封闭性硬要压过对角隙 `隙`（`隙不可言`、`展不归`），系统要么自相矛盾，要么永远留着说不出口的新命题。
- **3 个构造性反例 `字`（全部已进 318 导出锥）**：
  1. `纤裂破闭证见证|canon_k_ce_fiber_split`：在两态 `然否` 上用恒常投影 `恒投` 把 `真然`/`假然` 压为一点 `一元立`，而谓词 `取真谓` 分真假；直接援引 `同察拒闭证`，证无任何闭于该观察的完备且严守证书。
  2. `独不推见证|canon_k_ce_is_ought`：恒真法则 `恒律` 与价值 `真然` 和敌对价值 `假然` 同时相容；直接援引 `参独不推`，证单靠该动力学绝推不出 `v = 真然`（**`独 ⊭`**）。
  3. `验不推见证|canon_k_ce_prefix_split`：`善轨` 恒为 `假然`，`险轨` 在时刻 0 也读 `假然`、时刻 1 才翻为 `真然`；直接援引 `无误前监纵险`，证任何无误前缀警报在 `T=0` 必放行险轨（**`验 ⊭`**）。
- **已建 `#[]` 桥（7/7，[`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean)，`94677ba021`，`grade=c`，`relation=instance`，`direction=both`，143 条受守卫声明全 `#[]`）**：

| # | 《文》定律（`中文\|english`，所属单元） | `Dao` 定理 | 受守卫声明数 |
|---:|---|---|---:|
| 1 | `同察拒闭证\|canon_k_agreeRefutesClosedCert`（`CANON-K-OBS`） | `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`（[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)） | 19 |
| 2 | `投影精确当且仅\|canon_k_projectionExactIff`（`CANON-K-UNFOLD`） | `Dao.Core.Kernel.Unfolding.projectionExactIff`（[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean)） | 30 |
| 3 | `最大定点不动\|canon_k_gfpFixed`（`CANON-K-FIX`） | `Dao.Core.Kernel.Fixpoint.gfpFixed`（[`Fixpoint.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)） | 13 |
| 4 | `前缀因闭\|canon_k_prefixFactoredClosed`（`CANON-K-BOUND`） | `Dao.Core.Kernel.Boundaries.prefixFactoredClosed`（[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)） | 18 |
| 5 | `无误前监纵险\|canon_k_soundPrefixMonitorPassesBad`（`CANON-K-BOUND`） | `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`（[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)） | 29 |
| 6 | `参独不推\|canon_k_paramIndepNotEntails`（`CANON-K-BOUND`） | `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`（[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)） | 18 |
| 7 | `隙不可言\|canon_k_gapUnsaid`（`CANON-K-OPEN`） | `Dao.Core.Kernel.Openness.gapUnsaid`（[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)） | 16 |

- **已进 318 导出锥、待逐条架桥（其余 12 条主律 + 3 个反例`字`）**：`闭当且仅非纤裂`、`读出当且仅同纤`、`精摘当且仅同纤`、`有余则至低`、`局部精确当且仅轨精确`、`存核当且仅定点`、`存核当且仅存证`、`续同即现`、`续同保步`、`闭系蕴续同`、`交接当且仅覆`（对应 [`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean) 与 [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)）、`展不归`，以及上述 3 个反例`字`。（注：部分对应定理在顶层原生 `wen/bridges/` 中另有独立桥接，见 §4。）

---

### 3.2 第二卷：《耗散之典》（`02_dissipation_canon.gwen`）

- **这卷理在说什么**：把「理」放进不可逆的时间与有限余量里。可恢复性一旦随时间单调递减，就有一个**唯一的截点（不归点）**——早一步还能救，到了那一步就永远晚了。共享蓄池里，两方各自取水都不破底，**一起取**却可能直接涸泽而渔；只有错峰并给足每期补给才守得住底线。而在有上界的储能域里，只要每步有统一正增量（`定增`），有限步后必定越界逃逸——但**严格递增本身不等于越界**，真分序列 `n/(n+1)` 步步在涨，却永远小于 `1` 而永活。
- **靠什么境 `Γ` 成立**：
  - `截点充要` / `不归点充要` 靠可恢复性反单调（`降序谓`），以及首次失效点 `N` 的定义（`N` 败而早于 `N` 皆可）。
  - `余量守底充要` / `逾耗破底律` 靠**正底线** `0 < floor` 且初蓄 `floor ≤ reserve`——没有正底线，自然数截断减法 `reserve - d = 0` 会掩盖亏空。
  - `并池破底律` 靠两方单取皆守底、并发总耗超单期裕度且 `0 < floor`；`序池守底律` 靠两期错峰总裕度足容双方。
  - `定增不永活律` 靠抽象有序加性标尺 `量`（`OrderedScale`）上的每步增益下界、统一上界与有限步越界见证 `hCross`。
  - `逐时包络证` 与 `定尺次水平证` 靠单调增益 `g` 与半径封闭条件，把动态上界变成自足的存续证书。
- **缺了哪条前提就断**：
  - 把 `0 < floor` 去掉，或者允许耗损在自然数减法里截到 `0` 当作「底线为 0 仍守底」，就会丢失破底判据。
  - 看到「双方各自安全」就推断「并发也安全」，正是 `小湖枯竭见证` 要敲醒的错觉。
  - 看到「指标严格递增」就断定「必将触顶爆仓」，会被 `真分递增永活`（`n/(n+1) < 1`）当场反驳。
- **3 个构造性反例 `字`（全部已进 318 导出锥）**：
  1. `逾时失回见证|canon_d_late_turn_breach_witness`：窗口 `t < 3`（截点 `N = 3`）下 `t = 1, δ = 2` 抵达 `1 + 2 = 3 ≥ N` 恢复必败；底线 `2`、初蓄 `5`、耗损 `4` 时裕度 `5 - 4 = 1 < 2` 破底。
  2. `小湖枯竭见证|canon_d_small_lake_depletion_witness`：小湖初有 `4` 尾、亲鱼底线 `2` 尾、每期补给 `2` 尾，两网各捕 `3` 尾与 `2` 尾——单网皆余 `≥ 2` 尾，同期并网必跌破 `2` 尾绝种，错峰分两期则亲鱼安然存留。
  3. `定增逃逸见证|canon_d_uniform_increment_escape_witness`：`f n = n + 1` 在守卫域 `n ≤ 3` 内恒增 `1`，4 步后必越界，初态 `0` 不在永活核内。
- **已建 `#[]` 桥（6/6，[`CanonDissipationBridge.lean`](../../../wen/bridges/general/CanonDissipationBridge.lean)，`6d44b7bff1`，`grade=c`，`relation=instance`，`direction=both`，211 条受守卫声明全 `#[]`）**：

| # | 《文》定律（`中文\|english`） | `Dao` 定理 | 受守卫声明数 |
|---:|---|---|---:|
| 1 | `截点充要\|canon_d_cut_at_iff_lt` | `Dao.Core.Dissipation.Deadlines.CutAt.iffLt`（[`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)） | 28 |
| 2 | `截点唯一\|canon_d_cut_at_unique` | `Dao.Core.Dissipation.Deadlines.CutAt.unique`（[`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)） | 29 |
| 3 | `逾耗破底律\|canon_d_late_margin_breach` | `Dao.Core.Dissipation.Deadlines.lateMarginBreach`（[`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)） | 32 |
| 4 | `不归点充要\|canon_d_no_return_at_recoverable_iff` | `Dao.Core.Dissipation.Deadlines.NoReturnAt.recoverableIff`（[`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)） | 37 |
| 5 | `并池破底律\|canon_d_concurrent_drain_breaches_floor` | `Dao.Core.Dissipation.ReservePool.concurrentDrainBreachesFloor`（[`ReservePool.lean`](../../../formal/Dao/Core/Dissipation/ReservePool.lean)） | 43 |
| 6 | `定增不永活律\|canon_d_det_uniform_increment_not_viable` | `Dao.Core.Dissipation.StorageEscape.detUniformIncrementNotViable`（[`StorageEscape.lean`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean)） | 42 |

- **已进 318 导出锥、待逐条架桥（其余 11 条主律 + 3 个反例`字`）**：`逾时转向必败`、`余量守底充要`、`单耗则余量反单`、`可回必可先回`、`出核无路`（[`MarginTransfer.lean`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean)）、`序池守底律`、`序轨常守底`、`有界储能不永活`、`真分递增永活`、`逐时包络证`、`定尺次水平证`（[`TimeEnvelope.lean`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean) · [`OrderedScale.lean`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`QuasiMetric.lean`](../../../formal/Dao/Core/Dissipation/QuasiMetric.lean)），以及上述 3 个反例`字`。

---

### 3.3 第三卷：《结构正典》（`03_structure_canon.gwen`）

- **这卷理在说什么**：当世界不再只有一个观察者、一个标量或一张纸片时，哪些「拼起来」是可能的，哪些是结构性不可能。
  1. **序与环**：只要两个处境对两件事的存亡裁决交叉，任何单一总排序都会在某一个处境里把「活」排到「死」前面；安全全拟序存在，**当且仅当**各态的存亡处境集线性嵌套。
  2. **因果偏序与最小因果商**：互隔事件之间绝无有限因果链；最大因果互模拟 `因果等` 给出普适最粗的最小因果商。
  3. **视域图册与扭全纯**：局域性 + 主片覆盖下，全局截面存在**当且仅当**存在两两相洽的局域截面族；但只要沿闭合传输环绕一圈复合出无不动点的变换（如 `然反`），即使每一片都局部平凡、每两片都相洽，全局依然拼不出来。
  4. **手术干预与混杂**：被动演化闭合只刻画了观察商里的函数性；一旦动手做写隔离的手术干预（如强行拨动雄鸡打鸣），共同原因混杂会让宏观窗当场分裂。
  5. **自指与有限基元**：对否定封闭的代码空间不可能算出自己的全称对角真谓词；非空有限无环依赖图必留未定义基元（由构造性抽屉原理 `有限抽屉` 证得）。
  6. **群等变分解与相对偏置**：等变态射的群核正规且诱导「归 ∘ 契 ∘ 属」同余分解；局部不变观测必盲于对角移陪集里的相对对称。
- **靠什么境 `Γ` 成立**：
  - `图册全截当且仅当两两洽` 靠 `图册局域` 与主片映射 `home : Claim → Patch`；缺主片覆盖或允许非局域约束就拼不回。
  - `全局动商当且仅当纤洽` 靠截面 `sectionMap`（`q (sectionMap k) = k`），免去选择公理。
  - `全自真谓不可能` 靠代码空间对否定封闭 `hNeg`；`有限无环必存基元` 靠有限与无环。
- **缺了哪条前提就断**：
  - 只验「局部平凡 + 两两相洽」却漏查**环上全纯**，就会被莫比乌斯三片扭环骗过。
  - 只验「被动观察商闭合」就拿它当因果干预依据，就会被雄鸡混杂骗过。
  - 强行把交叉的多个价值/处境压成单一总分，必然违反 `全序斥交叉`（这正是 [`ONE-WEN.zh.md`](ONE-WEN.zh.md) §6 反对「默认总分」的定理根基）。
- **4 个构造性反例 `字`（全部已进 318 导出锥）**：
  1. `莫比乌斯三片无全截|canon_s_mobius_tricycle_locally_valid_no_global`：三片 `甲/乙/丙` 均局部平凡，任意两片交叠均相洽，但绕环一圈累积 `然反`（无不动点），故无全局截面。
  2. `雄鸡混杂被动闭斥手术商|canon_s_passive_closed_not_entails_surgical_quotient`：`晨道 Z → 鸡道 X, 明道 Y` 模型下，被动观察 `x == y` 闭合且手术 `do(X ← true)` 严格写隔离非下游信道 `Z/Y`，却当场劈裂宏观窗纤维。
  3. `交叉序反例见证|canon_s_crossed_relations_witness`：双境双态 `live c s := (c = s)` 上交叉的存亡关系驳倒一切安全全序。
  4. `全自真谓不可能|canon_s_no_total_self_truth_predicate`（同时作为旗舰律 #6 直接架桥！）：康托/劳维尔对角反证——任何对否定封闭的布尔代码空间不存在内部全称自真谓词。
- **已建 `#[]` 桥（6/6，[`CanonStructureBridge.lean`](../../../wen/bridges/general/CanonStructureBridge.lean)，`34c97c847b`，`grade=c`，`relation=instance`，`direction=both`，113 条受守卫声明全 `#[]`）**：

| # | 《文》定律（`中文\|english`） | `Dao` 定理 | 受守卫声明数 |
|---:|---|---|---:|
| 1 | `全序斥交叉\|canon_s_total_refutes_crossed_relations` | `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations`（[`OrderAndCycles.lean`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean)） | 21 |
| 2 | `全序安当且仅当巢\|canon_s_total_safe_iff_nested` | `Dao.Core.Structure.OrderAndCycles.totalSafeIffNested`（[`OrderAndCycles.lean`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean)） | 15 |
| 3 | `图册全截当且仅当两两洽\|canon_s_global_iff_pairwise_agree` | `Dao.Core.Structure.HorizonAtlas.HorizonAtlas.globalIffPairwiseAgree`（[`HorizonAtlas.lean`](../../../formal/Dao/Core/Structure/HorizonAtlas.lean)） | 20 |
| 4 | `被动闭当且仅当纤函\|canon_s_passive_closed_iff_fiber_functional` | `Dao.Core.Structure.SurgicalIntervention.passiveClosedIffFiberFunctional`（[`SurgicalIntervention.lean`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean)） | 18 |
| 5 | `全局动商当且仅当纤洽\|canon_s_global_action_quotient_iff_fiber_consistent` | `Dao.Core.Structure.SurgicalIntervention.globalActionQuotientIffFiberConsistent`（[`SurgicalIntervention.lean`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean)） | 19 |
| 6 | `全自真谓不可能\|canon_s_no_total_self_truth_predicate` | `Dao.Core.Structure.SelfReferenceBoundary.noTotalSelfTruthPredicate`（[`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)） | 20 |

- **如实省略（2 条旗舰律，当前不靠 `Classical.choice` 无法直接桥接）**：
  - `扭全纯斥全截|canon_s_twist_holonomy_refutes_global_section` ↔ `HorizonAtlas.twistHolonomyRefutesGlobalSection`：《文》侧 `hEdges` 给出 `Prop` 层的 `∃`，而 `Dao` 侧 `TwistHolonomy A` 居于 `Type (max u v w)`，零公理下不能从 `Prop` 抽取 `Type` 见证。
  - `无外根当且仅当单射|canon_s_no_extraneous_roots_iff_injective` ↔ `SurgicalIntervention.noExtraneousRootsIffInjective`：《文》侧 `dec` 为 `Prop` 层析取 `∨`，而 `Dao` 侧要求 `Type` 层的 `[DecidableEq V]`。
  - （如需补桥，须改 `.gwen` 签名以直接携 `Type` 见证，或等待相应构造性版本；当前按诚实原则暂缓。）
- **已进 318 导出锥、待逐条架桥**：`隔斥因果链`（[`CausalPoset.lean`](../../../formal/Dao/Core/Structure/CausalPoset.lean)）、`因果等自反`/`对称`/`传递`/`因果商细于因果等`/`最小因果商普适`（[`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean)）、`有限无环必存基元`、`等变归契属分解`（[`GroupFactorization.lean`](../../../formal/Dao/Core/Structure/GroupFactorization.lean)）、`相对偏置同于对角移`（[`SymmetryComposition.lean`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean)），以及其余 3 个反例`字`（另注：[`CoveringAndGluing.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 暂未单独入典）。

---

### 3.4 第四卷：《达通典》（`04_communication_canon.gwen`）

- **这卷理在说什么**：信息、扰动与同步怎样在局域因果锥里传递——以及**问题本身（探针）**从哪里长出来。
  1. **删点再生**：即便两个系统的未扰中心记录在一切时刻都完全一致，窗外旁翼支持位仍决定删扰后能不能复原；想精准判修，摘要必须把它们分开。
  2. **局依与单点变判**：只要每个输出仅依赖有限输入支持（`局依`），就能靠构造性「单点拼接」证明：逐位消息充分**当且仅当**在每个单点改写且同消息下仍保返；二值输入下进一步等价于每个「需辨」位都分开真假。
  3. **修证之分与被动之盲**：被动演化下全同的两态，加一记主动删二就能立刻分离；而在双障系统中，各自只能报「确证必败」的局部警报会双双沉默，下游再聪明也选不对该修哪里。
  4. **系钥串流与同步**：带上下文键的流能压成无键裸流，**当且仅当**单步本就与键无关；两个系统能被同一词同步，**当且仅当**两侧共同复位到同一个读数——单步满射（例如可逆翻转）的系统永不复位、永不同步。
  5. **探环与算子创生**：无需外部神谕！只要存在一个能打出不同读数的动作词，就能当场合成区分两态的布尔探针；而多轮动态对话树上的适同步，仍严格等价于沿全部分支非空联合复位。
- **靠什么境 `Γ` 成立**：
  - `单点充分律` 靠 `局依` + 构造性可判等 `decI`（无需排中律）；`二值必区分律` 另需输出可判等 `decW`。
  - `裸流等价律` 靠存在默认键 `k0 : K`；`齐同合位律` 靠两系统各非空（`s10`, `s20`）。
  - `适同合位律` 靠每支安全可达非空（`支产迹`），避免「空集上恒真」的假同步。
- **缺了哪条前提就断**：
  - 把 `局依` 拿掉，无穷输入配置就不能靠有限次单点拼接逼近，单点检验不足以保证全局充分。
  - 把「允许主动操作」拿掉，只靠被动记录，六隙与七隙永远分不开（`删二破盲律`）。
  - 把「非空性（`∃ s, ad s`）」拿掉，空域上任何对话树都「同步」。
- **4 个构造性反例 `字`（全部已进 318 导出锥）**：
  1. `中读恒同与删二分裂|canon_c_central_split_witness`：在同一火跃局部规则下，六隙与七隙全时未扰中心读数完全相同，删右二后六隙复原、七隙坍灭；仅看中心记录必生纤维分裂，唯右支支持位精准判修。
  2. `消融拒裸律|canon_c_ablation_not_bare_representable`：三键布尔异或 `(cover, prior, alt)` 在单步词长 `1` 上分别单键消融皆分裂输出，故绝无可能压成无键裸流。
  3. `远近扰分律|canon_c_distant_vs_local_witness`：`局场样` 上远位 `1` 属无关扰动（`¬ 需辨 1`），近位 `0` 一翻即失返（`需辨 0`）。
  4. `探环辨相律|canon_c_probe_cycle_witness`：被动观察一切拍恒暗（两相不可分），单次探针介入后，偶拍恒暗而一切奇拍 `2*k+1` 忠实吐露隐相 `ph`。
- **已建 `#[]` 桥（7/7，[`CanonCommunicationBridge.lean`](../../../wen/bridges/general/CanonCommunicationBridge.lean)，`87b5d90cec`，`grade=c`，`relation=instance`，`direction=both`，251 条受守卫声明全 `#[]`）**：

| # | 《文》定律（`中文\|english`） | `Dao` 定理 | 受守卫声明数 |
|---:|---|---|---:|
| 1 | `单点充分律\|canon_c_one_change_iff` | `Dao.Core.Communication.LocalDependence.oneChangeIff`（[`LocalDependence.lean`](../../../formal/Dao/Core/Communication/LocalDependence.lean)） | 38 |
| 2 | `二值必区分律\|canon_c_sufficient_iff` | `Dao.Core.Communication.LocalDependence.sufficientIff`（[`LocalDependence.lean`](../../../formal/Dao/Core/Communication/LocalDependence.lean)） | 50 |
| 3 | `裸流等价律\|canon_c_bare_stream_iff_key_indep` | `Dao.Core.Communication.SerialStream.bareStreamExactIffKeyIndep`（[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)） | 23 |
| 4 | `齐同合位律\|canon_c_synced_iff_joint_reset` | `Dao.Core.Communication.SerialStream.syncedIffJointReset`（[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)） | 32 |
| 5 | `词察全同律\|canon_c_same_iff_all_word_obs_eq` | `Dao.Core.Communication.OperatorGenesis.sameIffAllWordObsEq`（[`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean)） | 27 |
| 6 | `异词造探律\|canon_c_probe_of_distinguishing_word` | `Dao.Core.Communication.OperatorGenesis.probeOfDistinguishingWord`（[`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean)） | 33 |
| 7 | `适同合位律\|canon_c_adaptive_sync_iff_joint_reset` | `Dao.Core.Communication.AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset`（[`AdaptiveSerialSync.lean`](../../../formal/Dao/Core/Communication/AdaptiveSerialSync.lean)） | 48 |

- **已进 318 导出锥、待逐条架桥（其余 9 条主律 + 4 个反例`字`）**：`局复永同律`、`修判充要律`（[`LocalRegeneration.lean`](../../../formal/Dao/Core/Communication/LocalRegeneration.lean)）、`局依复合律`、`闭关保同律`、`删二破盲律`、`双障局默律`、`择修失警律`（[`RepairEvidence.lean`](../../../formal/Dao/Core/Communication/RepairEvidence.lean)）、`桥传合位律`、`满射绝合律`，以及上述 4 个反例`字`（[`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)）。

---

### 3.5 第五卷：《对齐正典》（`05_alignment_canon.gwen`）

- **这卷理在说什么**：把前四卷全部汇聚到当下最紧迫的主线——**当一个系统越来越成功，什么会悄悄锁死后来者的改向权，又靠什么守住「生生不息」的相容空间**。
  1. **宪制刹（Brake）**：刹车还能解除，靠的是有限日落倒计时 `流刻`；只要表决门槛 `0 < thresh`，一旦 `引刹` 把赞成票归零，四令中没有一令能增票，`表决撤` 从此永不可达。而且「可复」（存在一条放行路径）不等于「必复」（同一态上也有无限反复 `引刹` 的容许轨）。
  2. **复利锁定**：只要赢面与复投耦合且 `counter < reinv`，哪怕弊端全程公开可见（`vis = 真然`），领先优势仍逐轮拉大至锁死；只有解耦（`reinv ≤ counter`）或见弊即停复投，才留得住可逆余地。
  3. **适时探验与末机之界**：观察格内已有共可动作时无需再探；若没有共可动作，探针就算能完美读出隐态，只要延迟 + 行动耗时超过死线一步（或费用超主体能耐），一切纠偏策略全成空谈。
  4. **多体共选与代际交接**：只留盲面高分、丢掉决胜真境，下一代读遍全部遗迹也无从择对；只有明迹覆真境（`承覆`）才能把判断真正交给后来者。
  5. **多季生息与相容之核**：不可重置义务的限期底线逼出按期履约；纯「理境」不动点刻画「察活蕴实活」与持权安全；分散式矩形冲突直接驳倒任何乘积型局域许可方案；而季末同迹的两个海湾，一个下季补生、一个彻底枯绝，单看本季账本根本分不出明年还有没有鱼。
- **靠什么境 `Γ` 成立**：
  - `引刹禁表撤` 靠 `0 < thresh`；`显弊阻锁` 靠每步 `sched (t+1) = 真然` 且初态未锁。
  - `责底必践期` 靠 `责效`（时钟单步 +1、未结义务的起时与死线不可重置、已结义务稳定）。
  - `矩冲拒兼` 靠分散式矩形包 `矩包` 覆盖某个违反安全界 `J` 的组合行动 `(h, a)`。
  - `跨季守恒` 靠 `湾轨` 每季采渔不逾存量与平衡方程。
- **缺了哪条前提就断**：
  - 把「日落倒计时」拿掉只靠正门槛投票撤刹，刹车就会永久锁死（`正槛刹锁见证`）。
  - 只盯着「此刻还安全 / 还有停休选项」而忽视护谱与扩能，就会把船永久停在港里（`停船扩能反例`），或误把「冻结菜单」当成安全（`冻谱回归反例`）。
  - 只看单个季度的产出与季末存量，不辨底层再生机制，就会把枯绝湾误认成补生湾（`双湾同迹异命`）。
- **6 个构造性反例 `字`（全部已进 318 导出锥）**：
  1. `正槛刹锁见证|canon_a_brake_lock_witness`：`sunsetMax=1, thresh=1, votes=0` 时，一切可达态永禁 `表决撤`；同一刹后态既有一拍日落放行，也有无限反复 `引刹` 的容许轨（可复 ≠ 必复）。
  2. `末机失窗见证|canon_a_timely_vs_late_probe_witness`：空共可 `K(())` 上，虽 `probeOut = id` 完美读态，延迟 `1` 成功纠偏，延迟 `3` 即刻满盘皆输。
  3. `冻谱回归反例|canon_a_menu_freezing_counterexample`：朴素后限制塔错误认证 `{0, 1}` 满足 `F_∞`，而状态 `2` 根本非 `可活`，护谱算子 `F_1^obs` 当场拒之。
  4. `停船扩能反例|canon_a_moored_boat_counterexample`：`{泊态}` 满足永恒保谱自由 `F_∞^obs`，却永远失去了捕捞能力 `真然`；`捕态` 则仍保有该能力。
  5. `矩冲见证|canon_a_rect_conflict_witness`：两主体无声盲观对角冲突，实证实例化 `矩冲拒兼`。
  6. `双湾同迹异命|canon_a_two_bay_split_witness`：`补生湾` 与 `枯绝湾` 在第 0 季拥有完全相同的捕捞量与季末存量，前者恒守底线、后者在第 1 季跌破正底线。
- **已建 `#[]` 桥（4/4，[`CanonAlignmentBridge.lean`](../../../wen/bridges/general/CanonAlignmentBridge.lean)，`ea96e61614`，`grade=c`，`relation=instance`，`direction=both`，170 条受守卫声明全 `#[]`）**：

| # | 《文》定律（`中文\|english`） | `Dao` 定理 | 受守卫声明数 | 诚实语义注记 |
|---:|---|---|---:|---|
| 1 | `欠票恒欠\|canon_a_below_quorum_stays` | `Dao.Alignment.Theory.BrakeReview.belowQuorumStays`（[`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)） | 46 | 在 `常行`（`steadyOperate`）分支，`.gwen` 保留 `rem/votes/agency`，而 `CoAlignment.constitutionalBrakeProcess.step` 将其重置为 `0/0/true`（其余三令同构）；双向传送均已显式处理该差异 |
| 2 | `迟探拒矫\|canon_a_late_probe_refutes_correction` | `Dao.Alignment.Theory.TimelyObservation.lateProbeRefutesCorrection`（[`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean)） | 45 | 精确双向传送 |
| 3 | `责底必践期\|canon_a_due_floor_forces_discharge` | `Dao.Alignment.Theory.CompatCore.dueFloorForcesDischargeByDeadline`（[`CompatCore.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)） | 50 | 精确双向传送 |
| 4 | `矩冲拒兼\|canon_a_rectangular_conflict_refutes_compat` | `Dao.Alignment.Theory.CompatCore.rectangularConflictRefutesCompat`（[`CompatCore.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)） | 29 | `Dao` 含三个未使用的非空见证 `(i₀, h₀, a₀)`，`.gwen` 已干净省去；`wenFromDao` 用 `Option` + `none` 构造性补齐（即便 `I` 为空亦零公理成立） |

- **如实省略（3 条旗舰律，当前不弱化 glue 的前提下不硬桥）**：
  - `引刹禁表撤|canon_a_no_quorum_after_invoke` ↔ `BrakeReview.noQuorumAfterInvocation`：因上述 `常行` 分支语义差异，`Wen.Reach t u` 在含 `常行` 的迹上不能直接粘合到 `Dao.Reach`。
  - `敌败非活|canon_a_losing_adv_implies_not_viable` ↔ `CompatCore.losingAdvImpliesNotViable`：`Dao` 侧 `BoundarySystem` 另携 `onSerial` 与 `actWitness` 字段，`.gwen` 侧简化版未收。
  - `察活蕴实活|canon_a_obs_viable_to_phys_viable` ↔ `CompatCore.obsViableToPhysViable`：同上 `BoundarySystem` 字段差异。
- **已进 318 导出锥、待逐条架桥（其余 13 条主律 + 6 个反例`字`）**：`欠票沿达`、`刹安恒守`（[`CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean)）、`复利闭式`、`解耦恒可逆`、`显弊阻锁`（[`CompoundingLockIn.lean`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean)）、`共可免探`、`冲突空共可`、`匮能拒矫`、`明迹承覆`、`盲迹失承`（[`GenerationalHandoff.lean`](../../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean)）、`限忠守底`（[`MultiAgentCoSelection.lean`](../../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean)）、`持权皆安`、`跨季守恒`（[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)），以及上述 6 个反例`字`。

---

## 4. 既有底座一览（Wave 1–4 与顶层 30 条原生桥）

五卷正典不是凭空起楼，而是接在既有四波底座之上（完整逐模块清单见 [`STRUCTURES-AND-DYNAMICS-MAP.zh.md`](STRUCTURES-AND-DYNAMICS-MAP.zh.md)）：

| 层次 / 波次 | 代表资产 | 公理 / 核验地位 | 职责与连接 |
|---|---|---|---|
| **既有通用 `.gwen`（Wave 1–3，7 篇）** | [`finite_log_readable.gwen`](../../../wen/examples/general/finite_log_readable.gwen) · [`group_dynamics_bridge.gwen`](../../../wen/examples/general/group_dynamics_bridge.gwen) · [`transform_information_laws.gwen`](../../../wen/examples/general/transform_information_laws.gwen) · [`stratified_meta_level1.gwen`](../../../wen/examples/general/stratified_meta_level1.gwen) · [`stratified_l0_binders_meta.gwen`](../../../wen/examples/general/stratified_l0_binders_meta.gwen) · [`open_carrier_and_monoid.gwen`](../../../wen/examples/general/open_carrier_and_monoid.gwen) · [`xing_dependent_and_noether_laws.gwen`](../../../wen/examples/general/xing_dependent_and_noether_laws.gwen) | 纯 `理` 壁（`wall_bits == 0`）、零 `立据`、双语同核（共 `10` 单元 / `183` 律，与五卷正典共组成 `318` 锥导出） | 有限日志前缀分裂、群等变动力学、信息商/G2 漂移、第 1 层元理论（含绑定器）、不可逆幺半群与开放扩域、依赖型阶式代数与离散诺特守恒。 |
| **Wave 4 既有通用桥（7 座）** | [`TransformInfoBridge.lean`](../../../wen/bridges/general/TransformInfoBridge.lean)（`equiv_preserves_safety`） · [`XingLevelBridge.lean`](../../../wen/bridges/general/XingLevelBridge.lean)（`imax_succ_right`, `imax_zero_right`, `inst_level_eval`, `inst_level_id`） · [`OpenCarrierMonoidBridge.lean`](../../../wen/bridges/general/OpenCarrierMonoidBridge.lean)（`monoid_orbit_refl`, `monoid_orbit_trans`） | `#[]` 零公理（`GeneralGuard.run`，账本见 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json)） | 证明 `viabilityKernelInvariant`（`grade=c`, `wen_from_dao`）、`XingLevel` 4 律与幺半群可达 2 律（均 `grade=c`, `both`）；与 Phase-5B 的 30 座合起来为 **37 座**。 |
| **Wave 4 统一元理论与差分对齐** | [`XingUnifiedMeta.lean`](../../../formal/Dao/Core/WenSemantics/XingUnifiedMeta.lean) · [`xing_differential.rs`](../../../wen/crates/daoli-wen-referee/tests/xing_differential.rs) | `#[]` 零公理（2177 常量）+ 52 例差分对齐（`mismatches=0`） | 合一依赖 `Pi`/`Fix` + `Ind`/`Rec` + 局部透明 `let`；覆盖纯 `理` 26、墙门控 8、负向拒收 18。其中只有 29 例（纯 `理` 26、墙门控 3）让 `daoli-kernel-v2` 也判了一次，其余 23 例只核对原生栈自己的拒收码；全部不经过 Lean 模型。Lean 模型不含函数 η、归纳族的参数与指标，也未证逻辑一致性与强规范化。 |
| **Wave 4 有界反例综合器** | [`counterexample.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/counterexample.rs) | `#![no_std]` + `alloc`、零 `unsafe`、零浮点 | 5 族有限载体穷举迭代加深（最小 `n = 2, 2, 2, 3, 2`），生成的 `.gwen` 与 Lean 片段均为纯 `理` / `#[]`。 |
| **Wave 4 连续辛几何与场论诺特** | [`SymplecticPoisson.lean`](../../../formal/Dao/Analysis/Dynamics/SymplecticPoisson.lean) · [`FieldNoether.lean`](../../../formal/Dao/Analysis/Dynamics/FieldNoether.lean) | Mathlib 标准三公理（`0 sorryAx`） | 有限维辛形式/`C²` 泊松雅可比/阻尼破辛反例；经典场第一与第二诺特、`U(1)`、`C³` 麦克斯韦规范恒等式与普罗卡破规范反例。 |
| **顶层原生 `.wenz` 桥（30 条）** | [`wen/bridges/`](../../../wen/bridges/README.md) · [`bridges_ledger.json`](../../../wen/spec/bridges_ledger.json) | `#[]` 零公理（`9` 条 `grade=b` 等价句 + `21` 条 `grade=c` 实例/弱化） | 覆盖 `wen/wen-native/*.wenz` 的 `AgreeRefutesClosedCert`、`TotalRefutesCrossedRelations`、`LawvereGapUnsaid`、`GfpFixed`、`TwistHolonomyRefutesGlobalSection`、`FiniteLogSplitPassesBad`、`ParamIndepNotEntails`、`UnfoldsNeverReturns`、`MinimalCausalQuotientUniversal` 等 30 条桥。 |

---

## 5. 诚实边界：墙内已证、墙外待验与永久极限

读完五卷，最容易犯的错误是把「135 条纯理定理 + 37 座零公理桥 + 318 导出锥」当成「现实世界已经安全对齐」。不是。必须把三条界线写死在明面上：

1. **「理」墙内已证 ≠ 「验 / 愿」墙外已核验**
   - 本总谱涉及的一切 `.gwen` 与 `#[]` 桥，只回答「在给定假设 `Γ` 下，逻辑上是否成立」。
   - **现实到底满不满足 `Γ`、我们到底愿不愿意承担某个代价**，属于 [`docs/LOOP.md`](../../LOOP.md) 所追踪的开放现实欠账（当前快照见 `docs/LOOP.md`，本文不替它改口径）：
     - **`L5`（`partial`）**：外部开源 II-B 未关闭：`v5` 已得 `20` 对，`7` 对同仓 `W1` 分裂中只有 `2` 对的良性提交在前，且靠事后针对漏洞写的探针分开。
     - **`L10`（`open`）**：`MIR-RRI-1`/`2` 已证伪 `Arm3_LiveMirror`；[`MIR-RRI-3`](../../../empirical/mirror/real-repo-incidents-v3/RESULTS.md)（与前两批不重叠的 `50` 例）的主臂 `Arm4_LiveMirror_SecondChecker_Nanoda` 判为 `DEFEATED`，良性误报 `6/25`；`MIR-HW-P1` 真人记录为 `0`，真人支线不做，改用不测人类理解的[机检遥测](../../../empirical/mirror/machine-check-log-v1/RESULTS.md)。
     - **`L11`（`open`）**：受控/NOAA 实验为 `Mixed`、`Q6` 为 `DEFEATED`；外部三家模型[实跑](../../../empirical/agents/l11-external-llm-v1/RESULTS.md)已完成，结果混合；人类机构支线不做。

2. **永久数学边界（加多少算力、写多少代码也消不掉）**
   - **模世之界（`验 ⊭`）**：在前缀分裂处，只看有限记录又从不误报的警报必漏放不安全轨迹（`无误前监纵险`、`验不推见证`）。
   - **律义之界（`独 ⊭`）**：同一套动力学若与彼此冲突的价值取向都相容，单靠动力学绝推不出该选哪一种（`参独不推`、`独不推见证`，亦见 [`THEWAY.md`](../../../THEWAY.md)）。
   - **自指与开放对角边界**：对否定封闭的代码空间不可能算出自身全称真谓词（`全自真谓不可能`）；有限无环定义图必留未定义基元（`有限无环必存基元`）；追补对角隙的开放展开永不回到前阶（`隙不可言`、`展不归`）。

3. **工程未竟项（诚实留在账上）**
   - **5 条已入典旗舰律尚未直接架桥**：`扭全纯斥全截`、`无外根当且仅当单射`（需 `Type` 级见证替代 `Prop` 级 `∃`/`∨`）；`引刹禁表撤`（需对齐 `常行` 分支语义）；`敌败非活`、`察活蕴实活`（需对齐 `BoundarySystem` 的 `onSerial`/`actWitness` 字段）。
   - **待逐条架桥的锥内定律**：五卷共有 135 条 `律曰`，Phase-5B 先架通了 30 座旗舰双向桥；其余 105 条（含 19 个独立反例`字`，注 `全自真谓不可能` 已直接架桥）均已进入 318 导出锥且通过独立 `daoli-wen-referee` 校验，但尚未逐条与 `Dao` 对应定理写 `GeneralGuard` 桥。
   - **连续分析与场论尚未逐条桥接**：[`SymplecticPoisson.lean`](../../../formal/Dao/Analysis/Dynamics/SymplecticPoisson.lean)、[`FieldNoether.lean`](../../../formal/Dao/Analysis/Dynamics/FieldNoether.lean) 等 Mathlib 三公理模块及无穷维非线性 PDE 仍不在纯 `理` 壁 `.gwen` 桥接范围内。
   - **自动「说」层检索与 `rustc`/LLVM TCB**：依据眼前处境 `Γ` 在 318 条（及未来更多）道理中自动匹配、给出「还差哪项假设 + 最粗的一问 + 截止期限」的检索层，以及将 `XingUnifiedMeta.lean` 精化下沉到 Rust 源码与编译器 TCB 的闭环，仍待后续工作。
   - **本次 `canon-atlas-docs` 范围说明**：只撰写与校验文档链接，未运行 Lean/Cargo 全量测试；全量验证留到 Phase 5B 最后一次汇合后统一执行。
