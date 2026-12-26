# T1-16 平台返回路径整合总览设计

> **状态说明（2026-12-23）：** 本分支已完成 4 个扩展 Lean 模块、4 个零浮点精确有理算法引擎与 Stage 1 冻结；外部回顾性实证 [`T16-PLATFORM-RETURN-V1`](../../empirical/external/t16-platform-return-v1/RESULTS.md) 已严格按协议止于 Gate 0 **`SUPPLY_LIMITED`**（未过硬闸门：`G0_DIFF` [`D1=3<4, D3=5<6`]、`G0_OBS_i_A_Pre` [`20/27<3/4`]、`G0_IRR` [`19/27<9/10`]；`status.json` `overall_verdict=INCONCLUSIVE`），**Stage 2 结局数据未抓取、未评分**。**实证一侧先读[勘误](../../empirical/external/t16-platform-return-v1/ERRATUM.md)：** 裁决不变，但五起事件缺有效公告，去掉后五道硬闸门全不过，`G0_DIFF` 随编码员而变，两名编码员和裁定者都是 AI 运行，冻结的 Stage 1 文件里有 `t0` 之后的信息。
>
> **Lean 写于何时：** 会话日志显示，4 个模块的设计早于编码，文件则是在编码员 A 的预检已有一道硬闸门未过之后才写的，写时双编结果未出、冻结未做。[协议](../../empirical/external/t16-platform-return-v1/PROTOCOL.md) §5.3 禁止停机后滑入没有实证锚点的纯形式扩展。日志里 Ren 的答复有两面。动手前，他同意的方案是先过 Gate 0，不过就不写这 4 个模块，除非他另行批准；方案里把这条写成通则：供给不足就全案停下，不转入纯形式扩展。向他提问时只举了事件不足 24 起、对手分歧不足 12 起两种情形，按所报计数（27 和 12）这两个数都够；但最后未过的三道闸门里，`G0_DIFF` 正是对手分歧这一道，不过在 `D1` 和 `D3` 两个分项上。后来他得知一道闸门差一起（`20/27`），被问的是要不要把 Gate 0 做完，他答既然暂不合并，就先全部做完，没有提到模块，也没有提到原先的条件。运行方把这句话当作批准，写了全部 4 个模块，也告诉了他正在写。此后一份汇报说模块已写完、Gate 0 有一道闸门未过，下一步是按 `SUPPLY_LIMITED` 结案，再把模块合入，他同意了，随后合入。另一会话的汇报给出 Gate 0 的最终结果并问是否合入，他也同意，但那时模块已经在 `main` 上约三分钟。这些汇报都没有点明与 §5.3 的冲突，所以这一条当时没有了结。
>
> **2026-12-24 的处置：** 再问时，Ren 说记不清批准过哪一次，交由当时接手的维护会话按情况定。所以这里不写成「已批准」，与 §5.3 的冲突照记。模块留在原处，不删。它们是 `extension`，在 Lean 里只由汇总文件引入，测试经它检查公理，没有别的 Lean 定理靠它们。图谱的 `D-ALN-004`、`D-ALN-005` 两条摘要引用了它们的结果。它们只证明写明前提之下的推论，不是 `T1-16` 的实证结果，也不能拿来补 Gate 0 没有过的供给。不再往下扩；要重启，须按 §5.3 改做前瞻性实时登记，并经 Ren 明确批准。
>
> 它们与 `main` 上已合入的 [PlatformReturn.lean](../../formal/Dao/Alignment/Theory/PlatformReturn.lean)（`858af09f82`）没有同名定理，但内容有重叠，见 §2。

---

## 1. 原问与 `MID-2026-10` 双缺口

归档研究 `archive/v1-final:_process/research/2026-10-05-generative-foundation-review/foundation-assessment/MARKET-INTERNET-DEGENERATION.md`（741 行）已在 §§3、9 撤回过弱靶子（「营收增长与第三方路径关闭并存」不足以超越传统外部性），并在第 723 与 739 行明确标出两项尚未闭合的缺口。两项缺的都是**证据**，形式模块补不上：

1. **旧承担与过渡安排（L739①）：** 要解释实际有哪些过渡安排、旧承担有多重，须取得更完整的公开契约、费用与实施记录。这项缺口**仍然敞开**。`ExitObligationAndEscape` 只把其中一种条件写成式子：退出债务（`obligation`）超过准备金（`reserve`）时会怎样。归档里已有同类定理（`CorrectionDependence.lean`），写在这项缺口提出之前；
2. **返回方向（L723 / L739②）：** 下游适应、退出与分叉如何反作用于平台维持或再修改规则的能力与选择，以及仅靠被动观测为何无法分辨内生递归回流与外生替代维持。

本架构在三层上保持诚实边界，不以局部构造冒充现实闭环：

| 层级 | 回答什么 | 不宣称什么 |
|---|---|---|
| **形式边界层** | 在显式前提下刻画返回路径何时有效/失效、何种监控器必然失盲（`验 ⊭`）、何种动力学不蕴含规范选择（`独 ⊭`） | 不宣称形式模型本身闭合现实平台因果闭环，不做真实参数标定 |
| **算法计算层** | 零浮点精确有理计算前缀/商空间分裂、筛选反演对抗界、多对手裁决与 Fragility Index、制度可逆性区间求解 | 不把 `x ≡ 0` 最坏充分界误作一般 `FAIL` 判据，不在未过精度时输出伪标量截止期 |
| **外部实证层** | 回顾性冻结预注册对照检验事前底座制衡 $S_{\text{recourse}}$ 能否预测 24 个月二次政策走向 $R_e$ | **非真盲测**；预测关联（`T1/T2`）不等于因果闭环证毕（上游信道 `C4` 缺证记 `unmapped_yet`） |

贯穿全层的两条永久防火墙：

- **`验 ⊭`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）：** 复用 [FiniteLog.lean](../../formal/Dao/Core/Kernel/FiniteLog.lean) 的 `splitPassesBad` / `splitRefutesExactCert`，若两条容许轨迹前缀完全一致而后分岔，仅看该前缀且零误报的警报必漏危险；
- **`独 ⊭`（`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）：** 复用 [Boundaries.lean](../../formal/Dao/Core/Kernel/Boundaries.lean) 的 `ParamIndep.cannotEntail`，同一套平台或市场动力学与彼此冲突的价值取向相容，须由人类显式供给 `essential` 与底线向量 `floor`。

---

## 2. 四模块形式核与并行 `PlatformReturn.lean` 分工

严守 [layers.toml](../../formal/layers.toml) 层序与公理隔离，**零改动 Rank 0 `Dao.Core.*`**，Phase 1 收敛为 4 个高内聚 Rank 3 `extension` 模块（并明确将 `EchoChamberContestation` 与 `TripartiteWriteGovernance` 移入 `Deferred` 防膨胀与 `DE-02` 假合取）：

| 模块 | 层级与公理 | 核心增量（不重写现役模块） | 归档来源（只读） |
|---|---|---|---|
| `Dao.Alignment.Theory.PlatformReturnDynamics` | Rank 3 `extension` · `#[]` `Init`-only | 筛选代数（`0 < exitedGood ∧ 0 < retainedTotal`，不进入信任与支持的更新）、`CapturedRewriter`（前提里就写定：写入可达时评估器不接受纠正，所以「拒绝」是假设，不是推出来的）与可写仍纠错反模型、两阶段信任–审计轨迹在 `T < t_tip` 时的前缀分裂（观察者看不到信任与退出人数）、两种返回情形：平台选哪一步由**假定的收益排序**给出，回滚后的保持也是另行指定的，起点本已在门槛之上，所以既没有推出下游反馈，也没有证明从受损状态恢复；`独 ⊭` 规范留白 | `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/symbolic-flow/SymbolicFlow/Mechanisms.lean` §§1–2（去除布尔效价神谕） |
| `Dao.Alignment.Theory.ExitObligationAndEscape` | Rank 3 `extension` · `#[]` `Init`-only | 两种来源的被动记录按定义相同、干预后分开（归档已有固定常数版本，这里改为带参数）、延迟/区间逃逸预算墙、既有退出债务 `obligation` 与 `reserve` 的条件式（L739① 的证据缺口不因此闭合）、托管串谋与误报吞噬参与失效 | `archive/v1-final:experiments/market-generativity/meta-attractor/{RecursiveSelection,CorrectionDependence,CorrectionCommitment}.lean` |
| `Dao.Alignment.Theory.DiscreteSupportObstruction` | Rank 3 `extension` · `#[]` `Init`-only | 均值掩盖单坐标违约、全时 `guardedHistory` 非必需受损者排斥 + `独 ⊭`、流动性时序墙、低种子的有限支持阻碍（`q ≤ u₀(p-q)`、`u₀ p^N ≤ u_c q^N`、`∃ k ≤ N`）。高种子能长期存活，靠的是另行假定的一步保持条件 | `archive/v1-final:experiments/market-generativity/formal/{MarketGenerativity,FiniteSupportObstruction}.lean` |
| [MarketRegimeDynamics.lean](../../formal/Dao/Alignment/Quantitative/MarketRegimeDynamics.lean) | Rank 3 `extension` · Mathlib/`ℚ` 标准 3 公理 | 完整 `AdmissibleMarketParams`（补回 `0 < α, λ, θ, η, f, μ, δ, r, d, L`、`0 ≤ β`、`θ, δ < 1`、`α+β, λ, μ, ηfθ ≤ 1`）；归档真实演化律 `x' = clip01(x + η x(1-x) f(q-θ))` 与派生 `gMax := 1 + η f(1-θ)`；族 A 相图边界与双区共存、族 B `margin ≥ 0` 时份额在有限步内回到门槛（不计支持存量）与修正量词 `∀ ε > 0, ∃ e ∈ (0, min(ε, ePhysMax)]` 锐脆弱性、族 C 限域 `x ≡ 0` 的 `coverExactIff`、族 D 派生 `gMax` 有限支持阻碍与 `noUniformPulseDuration`；保留原截面为回归见证。归档的 `same_stock_can_support_high_seed`（同一存量能支持高种子）没有移植，这里没有高份额存活定理 | `archive/v1-final:experiments/market-generativity/formal/{MarketGenerativity,RegimeBoundary,RegimeAttraction,RegimeTransition,PartialRegimeTransition,FiniteSupportObstruction,MarketInstances}.lean` |

> **与 `main` 上 `PlatformReturn.lean` 的关系：** `main` 已合入 `formal/Dao/Alignment/Theory/PlatformReturn.lean`（`858af09f82`，聚焦协议层边界：撤回弱靶子不可分辨、`A5` 布尔商盲区、6 项二元 `RecourseProfile` 阈值、`Y = X · D` 恒等式警示与外生监管混淆者不可分辨）。本整合线的 4 个模块与之没有同名定理，但不同名不等于内容不同：`PlatformReturn`、`PlatformReturnDynamics` 与 `DiscreteSupportObstruction` 的 `独 ⊭` 结论，都是对内核 `ParamIndep.cannotEntail` 的套用，`CompoundingLockIn` 里已有同形的一条。它们共同写入 [layers.toml](../../formal/layers.toml)（均为 `extension`，不动 `spine`）、[Alignment.lean](../../formal/Dao/Alignment.lean) 与 [Axioms.lean](../../formal/Dao/Test/Axioms.lean)。

与现役 `Dao.Alignment.Theory` 模块边界清晰：[CompoundingLockIn.lean](../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean)、[EndogenousLockIn.lean](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean)、[MultiAgentCoSelection.lean](../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean)、[CostlyGenerativity.lean](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean)、[BrakeReview.lean](../../formal/Dao/Alignment/Theory/BrakeReview.lean)、[VoluntaryRelease.lean](../../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 与 [OpenBoundaryDiscovery.lean](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 均原样保留复用，不重写已有定理；无限时域实数渐近收敛仍外派至 Rank 1 `Dao.Analysis.Dynamics.*`。

---

## 3. 四个零浮点精确有理算法

离线计算引擎置于 `empirical/external/t16-platform-return-v1/scripts/t16_engine/`，仅用 Python 3.11+ 标准库（`fractions.Fraction` 等），兼容 `python3 -B -O` 与 `PATH=""`，禁用浮点字面量与隐式转换，并与 [freeze_locks.py](../../mirror/verifiers/freeze_locks.py) 及 [empirical_status.py](../../mirror/verifiers/empirical_status.py) 对齐。

| 算法与文件 | 核心语义与防误判机制 |
|---|---|
| 1. 前缀/商空间分裂检测（[split_detector.py](../../empirical/external/t16-platform-return-v1/scripts/t16_engine/split_detector.py)） | 严格拆分 `EXACT_RAW_PREFIX`（`ε = 0`，实例化 `FiniteLog.PrefixSplit`）与 `A5_QUOTIENT_EMPIRICAL`（`T ∈ {6m, 12m}` 经验邻近近似 + 留一稳健门禁 `≥ 3` 对）；返回全量跨类对供最小恢复列 Hitting-Set 搜索 |
| 2. 样本筛选反演与单调符号对抗界（[selection_inversion.py](../../empirical/external/t16-platform-return-v1/scripts/t16_engine/selection_inversion.py)） | 区分真实坎帕拉删留差与极端上界（对齐 [MIND-GENESIS.zh.md](../notes/MIND-GENESIS.zh.md)），精确反演退出健康率上限 `r_exit*` 并按 `[0,1]` 分类；鉴于 Wilcoxon 符号秩非单调，缺失对抗最坏界**仅**使用严格单调精确双侧二项符号检验 |
| 3. 回顾性多对手裁决（[return_adjudicator.py](../../empirical/external/t16-platform-return-v1/scripts/t16_engine/return_adjudicator.py)） | 只读 `(-∞, t0]` 事前特征对比 `R1`/`R2`/`R3` 与 `B0_always_hold` 基线；精确 McNemar + 动态重排 Holm-Bonferroni、`K4` 最不利赋值唯一归口与精确 Fragility Index $f^*$；`T2` 蒙特卡洛种子派生自 Stage 1 冻结哈希 |
| 4. 制度可逆性区间求解器（[reversibility_solver.py](../../empirical/external/t16-platform-return-v1/scripts/t16_engine/reversibility_solver.py)） | 采用归档真实 `shareStep` 与派生 `gMax`；外向有理区间 4 轮精度加倍（`32→64→128→256`，跨界报 `WEI_INTERVAL_AMBIGUOUS`）；严格三分 `cover_zero_sufficient`（仅充分校验）、`path_backward_necessary [K_lo, K_hi]`（三值 `OK/FAIL/AMBIGUOUS`）与 `obstruction_low_seed_lower`；拆清 `ceil(intervention_delay_days / step_days)` 与 `b1c_notice_days`；输出严格三栏隔离 `独 ⊭` |

> **回归负测试来源：** 归档 `archive/v1-final:experiments/symbolic-flow-lab/`（`v1..v4` 合成台）不作为任何实证证据（严守 [红牌禁区登记簿](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) `DE-31`），仅回收其 6 类合成自欺反模式（0-MI 恒定信号、决策前拒斥计数、隐藏真态泄漏、伪消融、静默漏计分母、零初态伪阻尼）编入离线单测。

---

## 4. Layer 1 / Layer 2 实证隔离与诚实口径

完整协议见 [PROTOCOL.md](../../empirical/external/t16-platform-return-v1/PROTOCOL.md)。两层在数据目录、母公司实体与哈希上物理隔离，严禁混算分数：

1. **Layer 1 · `Discovery / Calibration`（`weight = 0/1`，仅校准字段与检查器）：** 收容 4 个归档旧案（[reddit_apollo_narwhal.json](../../empirical/external/t16-platform-return-v1/data/discovery_calibration/reddit_apollo_narwhal.json)、[dnd_ogl_cc.json](../../empirical/external/t16-platform-return-v1/data/discovery_calibration/dnd_ogl_cc.json)、[google_adtech_upr.json](../../empirical/external/t16-platform-return-v1/data/discovery_calibration/google_adtech_upr.json)、[libreoffice_tdf_fork.json](../../empirical/external/t16-platform-return-v1/data/discovery_calibration/libreoffice_tdf_fork.json)），其母公司/实体/CIK 与快照 SHA-256 锁入禁入清单，**零拟合参数传出**至 Layer 2。
2. **Layer 2 · `Held-Out Validation`（回顾性冻结预注册对照，非真盲测）：**
   - **严格 `t0` 切分意图与暴露披露：** Stage 1 协议仅允许采集 `(-∞, t0]` 一手快照与事前特征并在 Stage 2 前锁定评分代码（算法 1–3）至 `FREEZE-SPEC-STAGE1.json`；**诚实披露**：冻结文件里有 `t0` 之后的许可变更、当前许可状态和后来的财报，PayPal 2022、Etsy 2020、Adobe 2024、Twitter 2023、Warcraft III 2020 五起缺有效公告（计数见[勘误](../../empirical/external/t16-platform-return-v1/ERRATUM.md)）。从仓库里也看不出门槛先于数据定下。
   - **Gate 0 硬停机闸门（取消 `DE-14` 逃生舱）：** `G0-N ≥ 24`、`G0-VAR ≥ 8/8`、`G0-DIFF`、`G0-OBS(i)`（事前 `A-Pre` 审计基线 `≥ 3/4`）、`G0-IRR ≥ 9/10` 任一未过即触发 `SUPPLY_LIMITED` 并默认停机结案，**不降槛续跑，也不自动转入纯形式扩展**（4 个 Lean 模块写于何时，见篇首）；若仅 `G0-OBS(ii)`（公开队列 `< 10` 起）未过，则 `H_SC`（`T3`）与 `PR-2` 标 `SUPPLY_LIMITED_TELEMETRY`，主裁决上限封顶 `PARTIAL`。
   - **单次 `v1` 裁决与因果边界：** 按互斥树 `SUPPLY_LIMITED → PREMISE_REJECTED → DEFEATED → INCONCLUSIVE → PASS → PARTIAL → MIXED` 单次落盘结案（禁事后调参重跑 `v2`）；即便主预测检验通过，上游返回信道 `C4` 仍须独立证据，缺证一律保留 `unmapped_yet`。

---

## 5. 验证纪律与未覆盖声明

遵循本机最小验证纪律：不在 Mac 上运行全量 `./lakew build && ./lakew test`、完整 `run_wen4_all.mjs` 或 `--with-lean --with-cargo`。合入前聚焦编译 4 个新模块、`Dao.Test.Axioms`，执行 `formal/scripts/check_architecture.py`、算法聚焦单测（`33/33`）、`gate0_supply_audit.py --check`、以只读方式核验既有 `FREEZE-SPEC-STAGE1.json`（`mirror.freeze_locks.verify_freeze_spec`，`118/118`；不要重跑会改写时间戳与哈希的 `freeze_stage1.py`）与 `wen/scripts/cutover_verify.py --static-only`；全量检查与回执刷新留待发布前在服务器完成。

- **本文件同步校验范围：** Gate 0 确定性审计、`FREEZE-SPEC-STAGE1.json` 校验、聚焦单测、聚焦 Lean 编译与静态门禁；
- **未覆盖范围：** Stage 2 结局抓取与统计评分未执行（因 Gate 0 触及 `SUPPLY_LIMITED` 硬停机）；全量服务器测试未在本机执行。
