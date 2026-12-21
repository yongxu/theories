# 03 · 两种量化提升与和谐边界：`C₀ ↪ C_scale ↪ C_ε`

> **作者与地位：** harmony-music-opus（AI）起草于 2026-12-10，本 wave 的 #18 任务。不是 Ren 的话，尚未经过跨模型审阅。
> **交付物：** `QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean`)（387 行：12 个 theorem、9 个 def、1 个 structure），已接入 `CrossScaleUnification.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification.lean`)、`check_cross_scale_unification.py` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/check_cross_scale_unification.py`) 和 `test_cross_scale_unification_tampers.py` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/test_cross_scale_unification_tampers.py`)，收据为 `cross-scale-unification-verification.json` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json`)。
> **标签：** `[proved]` = Lean 机检，只在所写前提内成立；`[argued]` = 结构论证；`[conditional]`；`[open]`；`【立】` = 规范立场（`THEWAY.md`）。

## 0. 一句话

**有两种把“讲理”量化的方法，不能混为一谈。** Lift 1 把真值 `Bool` 换成一把有序标度：窗口（`境`）和步进（`迭`）**原样不动**，度量只是顺着窗口拉回去。Lift 2 把对象换成有限分布、把步换成随机核：**窗口层和步进层都必须改写**。改写窗口，是因为复制对随机核不自然，两扇含噪窗口的联合读数必须写明耦合；改写步进，是因为步的复合是 Chapman–Kolmogorov 加法，不是模糊格的 `max`。两层又是**同心**的：TV 让每个 Lift 2 对象自动成为 Lift 1 对象。在 `ε = 0` 的 Dirac 核上，Lift 2 无损退回精确商。

## 1. 三阶同心嵌入：四律各自变了什么

| 四律 | `C₀`（精确，`0`-ax） | **Lift 1 `C_scale`**（有序标度丰富化） | **Lift 2 `C_ε`**（有限分布单子 / 马尔可夫核） |
|---|---|---|---|
| **`境`**（窗口） | 普通映射 `q : S → Q` | **不变**：度量沿窗口拉回，`pullDist` 严格函子化；一个映射进入拉回度量是非扩张的，当且仅当它与窗口的复合是非扩张的（`lift1_pullback_natural` L121，`[proved]`，**`[]` 公理**） | **必须改写**：复制核 `Δ` 对公平硬币核 `f` 不自然，`Δ∘f` 在 `(true,false)` 上权重为 `0`，而 `(f⊗f)∘Δ` 为 `1/4`（`stoch_copy_not_natural_witness` L182）；对**任意确定性核**它是自然的（`det_copy_natural` L208）。结论：联合两扇含噪窗口需要显式耦合，不能由边缘分布决定 |
| **`迭`**（步） | 关系 / 映射 `Process` | **不变**：仍是原来的步；DPI 迭代由已有的 `Enriched.dpi_scale_iter` 承担，本模块没有另造 | **必须改写**：两条各占 `1/2` 的互斥路径，CK 复合得 `1/2 + 1/2 = 1`，max-product（模糊格）复合得 `1/2`，后者连归一化都失败了（`prob_composition_not_fuzzy_max_witness` L228） |
| **`衡`**（度量 / 守恒） | `Bool` | `boolScale`（L60）上的 `discreteDist`（L77）：每个普通映射都非扩张，距离的零集恰好是对角线，因此是**保守嵌入**（`lift1_conservative_embedding` L92，**`[]` 公理**） | TV 作为 `realScale`（L131）上的 `QuasiDist`（`tvQuasiDist` L142）；所有前推和所有核都是非扩张的 Lift 1 映射（`lift2_tv_is_lift1_enrichment` L150）。**这就是“同心”的机检含义** |
| **`格`**（尺度 / 公理层） | `Init` | Lift 1 的五个声明全是 **`[]` 公理**（审计收据实测） | Mathlib 标准三公理 `propext / Classical.choice / Quot.sound`（实数、`exp`、`log`） |
| **接榫** | — | `C₀ ↪ C_scale`：`boolScale` 保守嵌入 | `C_scale ↪ C_ε`：TV 丰富化；`C₀ ↪ C_ε` 在 `ε = 0` 上无损（见 §1.1） |

### 1.1 `ε = 0` 无损退回 `[proved]`

- `lift2_dirac_eps_zero_iff_commuting`（L247）：在 Dirac 核上，`IsEpsApproxQuotient … 0` **当且仅当**确定性方块交换，即 `q (next s a) = nextBar (q s) a`。已有的 `eps_zero_recovers_exact_quotient` 只给出 `⇒` 方向；这里补上 `⇐`，合成一个双条件。
- `lift2_dirac_surgical_isolation_pointwise`（L286）：Lift 2 的外科写隔离原本是**边缘分布相等**，在 Dirac 核上精确坍缩为**逐点通道相等**（对任意 `ε` 都成立，因为隔离条款本身不带 `ε`）。辅助引理 `dirac_channel_marginal`（L273）。
- `lift2_zero_eps_recovers_exact_quotient`（L306）把三件事合成一条：交换方块的双条件、逐点外科隔离、以及 `ε = 0` 时外科宏核被精确恢复。

### 1.2 Lift 2 保住了什么 `[proved]`

`lift2_preserves_boundaries_and_ville_radius`（L351）一次给出五条：
1. 任意 `ε`-商的 `T` 步漂移不超过 `T·ε`；
2. 交换的 Dirac 方块漂移恰好为 `0`，所以宏观 rollout 对**每个** `T` 都逐分布相等；
3. 退火 Ville 击穿半径在 `μ = log 2` 时为 `η* = e^μ − 1 = 1`；
4. `验 ⊭`：没有任何前缀闭合证书能对“残差永远 `≤ ε`”同时 sound 且 complete；
5. `独 ⊭`：描述性的 `Lift2Law`（L335，由 `lift2Law_inhabited` L340 实例化）推不出任何存在反参数的评价目标。

> [!NOTE]
> **两处偏离 brief 的命名（由检查器强制）：**（1）brief 中的 `lift2_preserves_firewalls_and_ville_radius` 改名为 `lift2_preserves_boundaries_and_ville_radius`，因为 `check_cross_scale_unification.py` 禁止声明名里出现 `firewall`（`firewall_decl_name` 篡改项，以及 anti-drift `gate3c`）。（2）Lean 源码里 Lift 1 称作 “ordered-scale”，不写 `Cost`，因为同一检查器的 `MARKET_WORDS` 在源码全文（含注释）中禁用 `cost / budget / pay …`。本备忘录里 `Cost ≡ scale`。

## 2. 声明清单（行号与审计实测公理）

| 行 | 声明 | 种类 | 公理（收据实测） |
|---|---|---|---|
| 60 | `boolScale` | def | **`[]`** |
| 77 | `discreteDist` | def | **`[]`** |
| 92 | `lift1_conservative_embedding` | theorem | **`[]`** |
| 112 | `pullDist` | def | **`[]`** |
| 121 | `lift1_pullback_natural` | theorem | **`[]`** |
| 131 | `realScale` | def | std-3 |
| 142 | `tvQuasiDist` | def | std-3 |
| 150 | `lift2_tv_is_lift1_enrichment` | theorem | std-3 |
| 162 / 167 / 171 / 175 | `copyKernel` / `fairCoinKernel` / `unitCollapseKernel` / `maxProductBool` | def | std-3 |
| 182 | `stoch_copy_not_natural_witness` | theorem | std-3 |
| 208 | `det_copy_natural` | theorem | std-3 |
| 228 | `prob_composition_not_fuzzy_max_witness` | theorem | std-3 |
| 247 | `lift2_dirac_eps_zero_iff_commuting` | theorem | std-3 |
| 273 | `dirac_channel_marginal` | theorem | std-3 |
| 286 | `lift2_dirac_surgical_isolation_pointwise` | theorem | std-3 |
| 306 | `lift2_zero_eps_recovers_exact_quotient` | theorem | std-3 |
| 335 / 340 | `Lift2Law` / `lift2Law_inhabited` | structure / theorem | std-3 |
| 351 | `lift2_preserves_boundaries_and_ville_radius` | theorem | std-3 |

std-3 指 `propext, Classical.choice, Quot.sound`，都在包允许集之内。没有 `sorry / admit / axiom / native_decide / unsafe`，也没有 `private / instance`。

## 3. 检查器输出

- **单文件增量编译**（复用检查器的 `lean_context`，`-j1`，`LEAN_NUM_THREADS=1`）：首轮出现 1 个错误（`dsimp` made no progress），删掉一行后干净通过。冷启动重建全部前置约 223 s，峰值 RSS 约 3.6 GB；之后单文件约 15 s。
- **`--scan-only --with-tampers`**：`scan_passed`；anti-drift `gate2 / 3a / 3b / 3c / 4` 全空；7/7 静态篡改通过。
- **完整运行 `python3 -B -O check_cross_scale_unification.py`**：`EXIT=0`，`status: passed`。全包 `theorem 139 / def 69 / type 5`；**26/26 篡改项通过**，其中新增两道语义墙：`stoch_copy_naturality_bypass`（声称 `Δ∘f = (f⊗f)∘Δ`）和 `fuzzy_max_composition_bypass`（声称 CK 复合等于 max-product），两者都被拒（`type mismatch`），反证均编译通过。冻结路径未动（`frozen_paths_checked_untouched: true`）。收据已重写。
- **独立运行 `test_cross_scale_unification_tampers.py`（`-B -O`，全新重建）**：26/26 `passed`，包括两道新增语义墙。

## 4. 与 `v1.0` `Dao.Analysis.*` 的对照与减法（只读核对 `/Users/ren/theories/formal/Dao/`）

| 本模块 | `v1.0` 已有 | 关系 |
|---|---|---|
| `realScale` | `Dao.Analysis.Operational.realOrderedScale`（Operational.lean L60） | **同一对象**；迁移时直接用 v1.0 的，不另立 |
| `tvQuasiDist`、`lift2_tv_is_lift1_enrichment` 的核半边 | `Dao.Analysis.Probability.tvQuasiDist`（L441）、`tvDistIsScaleDpi`（L451）、`tvDistDpi`（L339） | **重复**：v1.0 已证核前推对 TV 的 DPI。本模块新增的只有确定性前推半边，以及“同心”这一读法。迁移时并入 v1.0，不新增定理 |
| `OrderedScale / QuasiDist / IsScaleDPI` | `Dao.Core.Persistence.OrderedScale`（L327）、`Dao.Core.Composition.{QuasiDist (L40), IsScaleDPI (L46), dpiScaleComp (L76)}` | 同构，命名空间不同 |
| `FiniteProb.{FinDist, FinKernel, pushKernel, compKernel, tensorKernel}` | `Dao.Analysis.Probability` 同名对象（L120–L172），字段名为 `sumEqOne` | 同构 |
| Ville / Wald–Chernoff（经由 `EpsilonQuotient`） | `Dao.Analysis.Synthesis.{anytimeVilleInequalityLive (L301), waldChernoffLowerBound (L1267), passiveVsActiveSeparation (L1389)}` | 同源 |
| `stoch_copy_not_natural_witness`、`det_copy_natural`、`prob_composition_not_fuzzy_max_witness`、`lift2_dirac_eps_zero_iff_commuting`、`lift2_dirac_surgical_isolation_pointwise`、`IsEpsApproxQuotient` 一族 | 在 v1.0 `formal/Dao/` 中 grep `EpsApprox / copyKernel` **无命中** | **真正新增**的内容 |

**迁移须知 `[argued]`：** v1.0 的 `check_architecture.py` 要求：（1）`SESSION_PREFIX_RE = ^[a-z]{2,5}\d*_` 意味着 `lift1_* / lift2_* / det_* / stoch_* / prob_*` 都要改成 camelCase；（2）`ANALYSIS_FORBIDDEN_DOMAIN_TERMS` 连 docstring 也扫描。本模块 docstring 中原有一个 `neural`，已在最终版改为 `living`（见 §8）。（3）模块落点应为 `Dao.Analysis.QuantitativeLift`（Rank 1，Mathlib），不新增根入口。

## 5. 可判定界：`F0–F4` 对 `U1–U4`，按两种提升分开

`[argued]`，判据沿用 [`02-system-completeness-and-algebra.md`](../wenli-4-plus-k-study/02-system-completeness-and-algebra.md) §3.2。

| 问题 | Lift 1（有理 / 整数标度） | Lift 2（有限载体、有理权重） | Lift 2（含 `exp / log`） |
|---|---|---|---|
| 非扩张性 / DPI 核对 | **F2a `QF_LRA`**（线性不等式；离散 `Nat` 标度走 F2b Presburger），可判定 | TV 中的 `|·|` 拆成有限个线性分情形，仍在 **F2a**，可判定 | — |
| `ε = 0` 商核对 | 不适用 | **在 Dirac 核上等价于方块交换**（L247）→ 落到 **F0 / F4a**（等式 / 同余），多项式可判定 | — |
| `ε > 0` 商核对（给定 `ε`） | 不适用 | 有限个 `QF_LRA` 约束，可判定 | — |
| 复制 / 联合是否由边缘决定 | 确定性：恒成立（L208） | **一般不成立**（L182）：必须显式给出耦合，否则只能输出 `缺` | — |
| Ville 击穿半径 `η* = e^μ − 1` | — | — | **越出 `QF_LRA`**（超越函数）：只能核验给定的证明项（F4b），或输出 `缺` |
| “残差永远 `≤ ε`” | — | **U4 `验 ⊭`**（L351 第 4 条），永不可由有限日志判定 | 同左 |
| 从描述律推规范 | — | **`独 ⊭`**（L351 第 5 条），结构上不可推 | 同左 |

## 6. 三足和谐引擎与本模块的接口（诚实限度）

三足引擎指 `理` × 互惠制动 × `生生之吸`，见 FULL-PICTURE 与 `05`。本模块只给**数学事实**；下面的“读法”属于 `[argued]`，不是定理。

1. **复制不自然 → 多耳之和不能由边缘拼出。** 两位听者各自带独立噪声去听同一声源，联合读数不等于“同一种听见”（L182）。所以敞镜中的“多中心异质校验”必须**写明独立性 / 耦合假设**；不写明，就只能输出 `缺`，不能假装一致。这是对 `Open Mirror` 的一条可核验约束。
2. **CK 加法 vs max-product → “只听最响的声部”会丢掉世界。** 模糊格 `max` 复合只保留最强的那条路径。见证里它直接丢掉了一半质量（`1/2 ≠ 1`，L228）。在和谐语言里，max-product 就是**量化形态的`同`**：许多弱声部的证据本应相加，结果被最响的一个声部吞掉。这一读法是 `[argued]`；Lean 只证明了那条算术。
3. **同心而非并列 → 不另立第二座塔。** Lift 2 对象在 TV 下就是 Lift 1 对象（L150），所以 `衡` 只需要一套度量语言，符合 Rule 4 减法。
4. **`(3+1)`D 纪律：** 本模块对时空维数**没有任何**推论。`(3+1)`D 窄窗仍是 `[conditional]`（局域场 / 无质量场 / 弱曲率前提），其底层成因仍是 `[open]`。量化提升不提供这方面的杠杆，这里明确不越界。
5. **`独 ⊭` 照旧：** 选择让弱声部被计入（选 CK 而非 `max`），作为**建模**是数学；把它当作**应当**，是 `【立】`（`THEWAY.md`：“看清谁在承担不可逆的代价”），律学与概率论都推不出来。

## 7. 未证 / 开放

- `[open]` 本模块只给有限见证：**没有**证明“一个核可复制当且仅当它是确定性的”这一 Markov 范畴一般刻画；只证了 `⇐` 方向（L208），外加一个反例（L182）。一般的 `⇒` 方向是自然的下一步。
- `[open]` 未知漂移包络 `η`、首击黑天鹅、对抗性噪声模仿：都不在本模块范围内（沿用 `EpsilonQuotient` 的 Rule 2）。
- `[open]` 任何物理、生命或社会系统是否满足这些前提，是一项独立的辨认义务。
- `[argued]` §5 的可判定性分级是对已有片段定理的套用，没有机器证明。

## 8. 收尾记录

- 第一轮完整检查和独立篡改运行全部通过之后，把 docstring 里的 `neural` 改成了 `living`，为 v1.0 的 `ANALYSIS_FORBIDDEN_DOMAIN_TERMS` 做预备；对该词表的全文 grep 已为零命中。随后用最终源码（`QuantitativeLift.lean` sha256 `3cbdd541c2e9…`）**重新跑了一遍完整检查器**：`EXIT=0`，`status: passed`，`theorem 139 / def 69 / type 5`，26/26 篡改项通过，冻结路径未动。收据已按最终源码重写。审计确认的 `[]` 公理声明：`boolScale`、`discreteDist`、`pullDist`、`lift1_conservative_embedding`、`lift1_pullback_natural`。
- 没有跑 git commit，也没有 push；没有改动 `/Users/ren/theories` 下任何文件（只读过 `formal/Dao/Analysis/*` 和 `formal/scripts/check_architecture.py`）。
