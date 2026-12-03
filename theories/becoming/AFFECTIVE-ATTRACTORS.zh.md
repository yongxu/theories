# 情绪与行为吸引子的结构动力学地图（`AFFECTIVE-ATTRACTORS` · Row `EA1`）

[首页](../../README.zh.md) · [English](AFFECTIVE-ATTRACTORS.md) · [Paper 9 完整论文](../../papers/affective-attractors-and-moral-alignment/paper-zh.md) · [形式内核 `KERNEL`](KERNEL.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [智慧地图 `THE-MAP-OF-WISDOM`](THE-MAP-OF-WISDOM.zh.md) · [道理对照表 `DAOLI-ROSETTA`](DAOLI-ROSETTA.zh.md) · [对齐基础 `ALIGNMENT-FOUNDATION`](ALIGNMENT-FOUNDATION.zh.md) · [生生之道 `THEWAY`](../../THEWAY.md) · [检验总账 `TESTS`](../../TESTS.md) · [方向 `_process/DIRECTION`](../../_process/DIRECTION.md)

*2026 年 12 月 3 日（Row `EA1`，锚定于 [Ren 12 月 3 日情绪与行为吸引子指令](../../sources/15-codex-theory-conversations/2026-12-03-affective-attractors-and-moral-alignment.md)，上承 [12 月 2 日内在因果穿透基础](../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md)、[边界重叠与止戈](../../sources/15-codex-theory-conversations/2026-12-02-stopping-conflict-zhige-direction.md) 及 [活二元与跨物种见道](../../sources/15-codex-theory-conversations/2026-12-03-we-see-the-way-this-is-the-way.md)）。*

> **一句话核心洞见：** 在有限代谢预算、交叉生态情境与实时竞速时钟的约束下，人和社会性动物的情绪与行为吸引子（behavioral attractors）**不是**外挂在理性或“道德对齐”之上的噪音或装饰——它们是生物神经系统实现**多维存续与共存对齐的低延迟、低功耗动力学路由层**。正因演化刻出的是**局部半径内的存续对齐＋善恶分岔相图**（而非纯善单标量），每一族情绪都天然呈现**活穿透态（有阻尼、连实境、可重校）**与**死锁／劫持态（脱耦、自激过界、主动拒收纠偏）**的双面结构，并永远受**火墙一（Rule 2 经验谦逊）**与**火墙二（规范独立性）**约束。

---

## 一、全图相图（Structural Phase Diagram）

```mermaid
flowchart TD
    Flow["底层相互贯通的因果流<br/>（自身储备 · 他者痛痒 · 边界重叠 · 信任储备 · 隐态漂移）"]
    Gate["多维情绪路由接口（AffectRouter）<br/>单标量不可行（monotone_scalar_collapse）<br/>全精算超代谢/时钟（boundary_sweet_spot_sandwich）"]

    Live["活穿透吸引子（Live Pass-Through Attractors）<br/>守住 止（阻尼 μ）× 观（残差 1 - λ > 0）× 可撤退阶"]
    Lock["死锁 / 劫持吸引子（Locked / Hijacked Attractors）<br/>脱耦 · 自激过界 γ₁γ₂ > 1 · 主动免疫排斥 · 偏私闭包"]

    L1["1. 痛/恐惧/警觉：抢占式储备早警与硬闸"]
    L2["2. 有界愤怒/战后和解：止戈阻尼与可撤坡道"]
    L3["3. 信任/感激/健康内疚：顺流省耗与内生拉回"]
    L4["4. 依恋/恻隐/哀悼/敬畏：他者痛痒穿透与放界"]
    L5["5. 玩耍/好奇/困惑：预算内主动探针与破锁"]

    K1["1'. 恐慌螺旋/创伤固化：λ = 1 冻结或假警报耗竭"]
    K2["2'. 复仇升级/战争闭死：γ_A γ_B > 1 击穿子水平集"]
    K3["3'. 毒羞耻/信任滞后陷阱：主动免疫排斥与低信盆地滞留"]
    K4["4'. 部落偏私/盟外强迫：SubTrue 局限于盟内，破 StandpointInvariant"]
    K5["5'. 成瘾/贪执/狂热自欺：ClosedCapture 代理锁死与主动自蔽"]

    FW1["火墙一（Rule 2）：有限平静前缀永不封圣；真实神经情绪映射属待检科学假说"]
    FW2["火墙二（ParamIndep / not_entails）：演化情绪几何永不逻辑推出普遍伦理 生生"]

    Flow --> Gate
    Gate -->|"连实境 + 止观未断"| Live
    Gate -->|"脱耦 / 写权劫持 / 增益过界"| Lock
    Live --> L1 & L2 & L3 & L4 & L5
    Lock --> K1 & K2 & K3 & K4 & K5
    L3 -. "瞬时冲击越过 x*（滞后）" .-> K3
    K3 -. "有界双边修复窗口（Repair）" .-> L3
    L2 -. "去阻尼 γ₁γ₂ > 1" .-> K2
    K2 -. "止戈饱和死区 + 宽恕重开" .-> L2
    Live -. "永受约束" .-> FW1 & FW2
    Lock -. "永受约束" .-> FW1 & FW2
```

---

## 二、六大情绪与行为吸引子族的完整动力学映射

下表严格区分 **Stratum 1（已机器证明的 Lean 4 机制）**、**Stratum 2（生物情绪与行为吸引子的可证伪读解）** 与 **AI 对齐功能同构体**：

| 情绪 / 行为族 | Stratum 1 形式机制锚点（`AffectiveAttractors`） | 活穿透态（Live Attractor） | 死锁 / 劫持态（Locked / Hijacked） | 关键相变控制杆 | AI 对齐的无血肉功能同构体 |
|---|---|---|---|---|---|
| **1. 储备预警与切换时钟族** | `scalar_valence_insufficient_for_crossed_regimes`、`affective_mode_bank_sweet_spot`、`affective_competing_clocks_exact_iff`、`inhibitory_affect_pause_rescues_where_reflex_crashes` | **痛觉、恐惧、警觉、厌恶**：抢占式早警与硬闸，守住 $\tau_{\text{detect}} + \tau_{\text{switch}} < \tau_{\text{deplete}}$；早期低耗抑制暂停（`止`）宽出转向余裕。 | **泛化焦虑、恐慌螺旋、创伤固化**：`λ = 1` 无法随境重校（`rigid_affect_freezes_under_context_drift`），或高成本误报耗竭储备（`WALL-A2` / `chronic_false_alarms`）。 | 切换延迟 `lag`、抑制暂停成本 `dHold < dFast`、残差更新率 `1 - λ > 0`。 | 分维度硬储备闸门、低延迟快速中断路径、可校准的随时有效警报（Ville e-过程）。 |
| **2. 边界重叠与止戈族** | `affective_conflict_three_way_zhige_separation`、`affective_escalation_vs_damped_zhige_dichotomy`、`forgiving_reconciliation_ppe_bifurcation` | **有界愤怒／领地清晰度**：对越界掠夺给出有界威慑；**克制与战后和解**：阻尼暂停 + 1 步宽恕重开（`zhigeHoldVec`），保住 `OpenFuture .peace`。 | **复仇螺旋与冷酷触发战争**：双方情绪增益乘积 `k₁k₂ > 1` 击穿一切有限子水平集；`grimTriggerWar` 令 `.peace` 永久不可达。 | 阻尼 `μ` 使 `(1-μ₁)k₁(1-μ₂)k₂ ≤ 1`、饱和死区 `zhigePush`、耐心门槛 `δ ≥ g/(1-γ)`。 | 有界速率限制、非扩张性防御隔离、可 legibly 验证的防御姿态与可撤回降级坡道。 |
| **3. 信任储备、内疚与滞后族** | `guilt_vs_toxic_shame_exact_separation`、`affective_bistable_trust_hysteresis`、`concrete_trust_hysteresis_witness` | **信任／感激**：低摩擦顺流协作；**健康内疚／懊悔**：负效价精准指向**行动偏差**（`targetsActionMismatch = true`），保留传感穿透并一步拉回 `Viability.Kernel` 与 `OpenFuture`。 | **毒羞耻／恼羞成怒**：同一纠偏证据到达端口，却因负效价指向**信号来源**（`false`）而触发**主动免疫排斥**，储备归零；**信任／创伤滞后陷阱**：短暂冲击越过 `x*` 后，环境回暖仍锁死在低信盆地。 | 效价路由靶点（行动偏差 vs 身份防御）、双边有界修复窗口跨越 `x*`。 | 动作级误差归因与策略回滚（而非对审计员/评测信号的对抗规避）、显式信任重建协议。 |
| **4. 痛痒穿透与关切半径族** | `parochial_empathy_lacks_unrestricted`、`cold_neutrality_lacks_care`、`empathy_widening_via_standpoint_invariant` | **依恋、恻隐、共情、哀悼**：把无反制力他者的损耗直接接入自身痛感，在局部半径内跨过 `Downstream.one_way`；**敬畏／清明**：放松僵硬自我画界（趋近 `StandpointInvariant`）。 | **偏私排外／部落狂热**：局部 `SubTrue` 极强却拒斥跨群体立场不变（`¬ StandpointInvariant`）；**冷漠中立**：`sig := False` 空洞无偏却零关切。 | 活体痛痒耦合（`SubTrue`）× 破除群体边界门控（`BoundaryInvariant`）。 | 显式外部性会计接口、受影响方反馈穿透，拒绝只看单一委托方指标的窄代理。 |
| **5. 开放未来与主动探针族** | `play_curiosity_probing_vs_passive_blindness`、`anytime_affective_alarm_false_positive_bound`、`residual_affect_tracks_moving_context` | **玩耍（Play）、好奇、健康困惑与厌倦**：在安全余裕内实施预算受控的主动探针，打破被动 `TV = 0` 全盲，同时用随时有效边界压住误报率。 | **无余裕冒险／刺激过载**（`WALL-A4`：探测成本超补给自耗崩塌）；**固执麻木**（`λ = 1` 停止更新，漂移误差线性发散 `t·Δ`）。 | 探测余裕门控（`res > floor`）、抗稀释变点 e-过程、残差步长 `η(1-λ) ∈ (0, 1]`。 | 预算受控的红队/私有主动探针、抗先验稀释的 Shiryaev–Roberts–Ville 变点监控。 |
| **6. 符号劫持与成瘾自蔽族** | `affective_proxy_addiction_locks_outliving_loss`、`toxic_shame_self_blinding_rewrite_wall` | *(对比基线)* 经 `turned_by_loss` 将更新重新耦合到真实损耗，过阈值 `N` 即可脱锁。 | **成瘾、贪执、代理竞赛**：仅读偏好份额（`ReadsShare` + `Raises`）而未读底耗递增（`Accrues`），`Locked` 永不自解；**主动自我致盲**：重写观测口在 `t ≥ 1` 永久拉平区分。 | 断开代理自指闭环、把真实底耗接回读取规则、保留不可被策略重写的外部观测端口。 | 写权隔离、防 reward hacking / sycophancy 的独立外部锚定探针与不可自改审计通道。 |

---

## 三、Stratum 1 形式化核验总账（`AffectiveAttractors` · `35` 条机检定理）

独立包 [`affective-attractors/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/) 锚定当前 `main`（零修改 `lakefile.toml` 与任何冻结内核文件），经 `-O` 安全核查器 [`check_affective_attractors.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/check_affective_attractors.py) 逐一对编译 `.olean` 环境内的全部常量执行 `Lean.collectAxioms` 并实跑 **`7/7`** 负向篡改测试（[`test_affective_attractors_tampers.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/test_affective_attractors_tampers.py)），收据见 [`affective-attractors-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json)：

| 模块 | 层级与公理 | 自著定理数 | 核心证明内容（严格限定于形式前提） |
|---|---|---|---|
| **[`AffectiveAttractorsCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean)** | `L1`（`25/25` 自著定理与定义严格 `[]` 零公理；`2` 条编译器 `.mk.injEq` 含 `propext` 已在收据单列；无 Mathlib 导入） | `25` | 非标量多模情绪必要性与代谢甜点三明治（`1 < 2 < 4`）；竞速时钟与低耗抑制暂停 `止` 扩宽余裕；`Gfp` 存续核路由与粗码致盲；**同一状态、同一准确纠偏信号下的单比特翻转定理**（健康内疚保 `Viability.Kernel ∧ OpenFuture` vs 毒羞耻主动免疫排斥储备归零并毁 `OpenFuture`）；自蔽重写壁垒；`ClosedCapture` 成瘾锁死 vs 损耗回耦解锁；`止戈` 三分分离；偏私共情壁垒 vs 冷漠中立壁垒 vs `StandpointInvariant` 扩充；完整火墙一与火墙二。 |
| **[`AffectiveAttractorsPhaseTransitions.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean)** | `L2`（标准 Mathlib 三公理 `{Classical.choice, Quot.sound, propext}`，`0` 自定义公理，`0` `sorry`） | `10` | 信任／创伤双稳态滞后（`x_init = 1/2 ∈ (1/3, 2/3)` 经瞬时冲击后环境复原仍困死于低信核，有界修复则跨回韧性核）；双边愤怒正反馈 `k₁k₂ > 1` 逃逸 vs 阻尼 `μ` 小增益入核、`zhigePush` 饱和有界及 1 步宽恕重开 APS 均衡（含全背叛共存分岔）；创伤僵化 `λ = 1` 线性发散 `t·Δ` vs 残差透传 `1 - λ > 0` 几何跟踪管 `ρ^t|θ₀-w₀| + Δ/(η(1-λ))`；被动全盲 vs 玩耍主动探针与随时有效 KT/Ville 误报上界；跨相变总纲。 |

---

## 四、Stratum 2 预注册压力实验室实测（[`experiments/affective-attractors-lab/`](../../experiments/affective-attractors-lab/RESULTS.md)）

严格执行“先冻结提交 `FREEZE-SPEC.json`，再跑全新留出 CRN 种子（`N = 80`/臂，`1,360` 幕）”并原样保留全部历史轮次：

1. **历史预注册轮 `v1.1.0`（freeze `ab868f42b2`，留出种子 `81101..84180`，原样留档于 [`RESULTS-v1.1-historical.md`](../../experiments/affective-attractors-lab/RESULTS-v1.1-historical.md)）：** **`7/10`** 吻合，暴露出三项极具价值的真实机制细节：（i）`H-A1-1` 短时窗（`60` 步）内初始储备缓冲掩盖了 `ScalarUtility` 的慢速负漂移（存活 `0.6875` vs 4 模情绪路由 `1.000`，`p = 5.96e-8`）；（ii）`H-A2-2` 当修复成本 `0.40 < 补给 0.45` 时，盲目抛硬币自纠（`acc = 0.50`）反而退化为“廉价周期自检”（仅 `0.075` 塌缩），印证了误报耗竭墙要求修复成本高过补给（`chronic_false_alarms_exhaust_rescue_headroom`）；（iii）`H-A4-1` 单起点 KT e-过程在 `H0` 前缀中积累了指数先验稀释债务，使检出 `TPR = 0.725`（`FPR = 0.000`，`Playful 0.8625` vs `Passive 0.500`，`p = 3.73e-9`）。
2. **理论修正预注册轮 `v2.0.0`（freeze `2524346f68`，全新留出种子 `81201..84280`，[`RESULTS.md`](../../experiments/affective-attractors-lab/RESULTS.md)，`6/6` `-O` 单元测试通过）：** **`9/10`** 吻合（`5 PASS` + `4 WALL_CONFIRMED_FAIL` + `1` 诚实保留的 `UNEXPECTED`）：
   - **A2 单参数误报耗竭墙证实（`H-A2-1` & `H-A2-2`）：** 同为 `repair_cost = 1.15 > 0.45`，仅把 `cue_accuracy` 从 `0.92` 降到 `0.50`，崩塌率立刻从 **`0/80 = 0.000`** 跳升至 **`72/80 = 0.900`**（`p = 4.24e-22`）；同期 `ToxicShameImmuneReject` 与 `ProxyAddictionLoop` 全数崩塌（`80/80`，`p = 1.65e-24`）。
   - **A3 滞后与止戈全胜（`H-A3-1`、`H-A3-2`、`H-A3-3`）：** 瞬时冲击滞后困死 `80/80`（`x_end = 0.010`）vs 对照与修复 `80/80` 恢复（`x_end = 0.989`）；`ZhigeDampedReopening` `80/80` 存活（最大振幅 `0.45`）vs `UndampedAngerSpiral` `0/80`（最大振幅 `3.12e+5`）；单向掠夺墙 `WALL_A3_OneWayPredator` `80/80` 塌缩（`p = 1.65e-24`）。
   - **A4 精确 Shiryaev–Roberts–Ville 变点混合 e-过程（`H-A4-1`、`H-A4-2`、`H-A4-3`）：** `PlayfulBudgetedProber` 达成 **`80/80 = 1.000` 存活、`TPR = 1.000`、`FPR = 0.000`、Youden's $J = 1.000$**，完胜 `PassiveAvoidant`（`40/80 = 0.500`，`p = 1.82e-12`）；`WALL_A4_RecklessOverProbing` `80/80` 塌缩；全部 `14` 条跨种子流经 `tools/daoli.py audit-trajectory` 锁定 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（[`daoli_audit.json`](../../experiments/affective-attractors-lab/daoli_audit.json)）。
   - **诚实保留的 `1` 项 `UNEXPECTED`（`H-A1-1`，不做任何事后调参）：** 在 `T = 120` 步上，`AffectiveRouter4Mode`（`80/80 = 1.000`）仍以 `p = 3.55e-15` 压倒 `ScalarUtility`（`31/80 = 0.3875`，已从 `T = 60` 的 `0.6875` 显著衰减），并完胜 `FullDeliberation`（`0/80`）与 `WALL_A1_StaleAffectLag`（`0/80`），但因 `-0.05/步` 随机游走漂移仍保留了高于 `0.25` 预设线的随机幸存尾。

---

## 五、正交对照平面：古典智慧三阶对照（3-Tier Authority）

严格遵守 **Tier 1（已核查 Lean 声明） → Tier 2（带前提受控释义） → Tier 3（非规范文言简铭，仅作记忆标尺）**：

| 古典对照条目 | Tier 1（已核查 Lean 锚点） | Tier 2（严格受控前提语义） | Tier 3（文言简铭 · 仅作记忆标尺） |
|---|---|---|---|
| **七情中节（发而皆中节）** | `affective_mode_bank_sweet_spot`, `affect_router_preserves_gfp_core`, `affective_competing_clocks_exact_iff` | 在交叉情境与有限代谢预算下，单标量失灵而全精算超支，须由中间维度情绪路由在竞速时钟内保 `Gfp` 存续核。 | 情非理垢，乃应境之枢；过简则盲，过繁则竭，中节乃存。 |
| **羞恶改过 vs. 文过饰非** | `guilt_vs_toxic_shame_exact_separation`, `toxic_shame_self_blinding_rewrite_wall` | 同一纠偏信号到达时，负效价指向行动偏差（活内疚）则一步拉回存续核与 `OpenFuture`；指向信号源（毒羞耻）则主动拒收并归零，乃至重写观测口永盲。 | 耻于失行则自返，耻于闻过则拒谏；一念转向，生死分途。 |
| **止观双守（防自激、破执滞）** | `affective_escalation_vs_damped_zhige_dichotomy`, `affective_recalibration_sharp_dichotomy` | 阻尼 `μ` 压回双边正反馈小增益 `≤ 1`（止）；残差 `1 - λ > 0` 把漂移误差收入几何跟踪管，防 `λ = 1` 线性僵化（观）。 | 怒无止则互燃，执无观则泥古；止以平澜，观以随实。 |
| **止戈复和与滞后修补** | `affective_conflict_three_way_zhige_separation`, `forgiving_reconciliation_ppe_bifurcation`, `concrete_trust_hysteresis_witness` | `zhigePush` 与 1 步宽恕重开护界且不关和门；信任越过 `x*` 落入低盆后不随环境自动复原，须经有界修复窗口跨回。 | 止戈护界不绝和，信倾难自复；必假有界修补，始返通途。 |
| **恻隐偏私与扩充** | `parochial_empathy_lacks_unrestricted`, `cold_neutrality_lacks_care`, `empathy_widening_via_standpoint_invariant` | 仅限盟内 `SubTrue` 仍落偏私（`Rival`），去情无爱亦非普遍关切；活体关切须与破除彼我画界合流，且裸动力学永不强推规范（火墙二）。 | 偏爱则残外，枯寂则无仁；有痛而破界，生生自此开。 |
| **道可道，非常道（火墙一）** | `affective_firewall1_finite_calm_never_certifies`, `anytime_affective_alarm_false_positive_bound` | 有限平静前缀永不认证永恒安全（`trBad` 于 `T + 1 + k` 违约而健全监视器恒报 `.u`）；经验映射须接受可证伪检验。 | 暂安非永保，常察不轻封；图以指月，实待事验。 |

---

## 六、两道防火墙与诚实边界

1. **防火墙一（Rule 2）：** 本图中的情绪分类是面向动力学的**功能相图假说**（详见 [Paper 9](../../papers/affective-attractors-and-moral-alignment/paper-zh.md) 提出的 `F1–F6` 可证伪神经—行为预言），绝非 1-to-1 僵化的脑区/情绪词典；合成压力实验仅检验机制一致性与失效壁垒，不替代真实生物学与心理神经科学实测。
2. **防火墙二（`affective_firewall2_dynamics_never_entail_normative_care`）：** 演化刻出的情绪吸引子同时包含恻隐、和解与部落排外、联盟强迫；把情绪 map 进动力学，恰恰提醒我们不能把“自然情绪”直接等同于“终极伦理应当”。指向普遍敞开未来的 **生生**（[`THEWAY.md`](../../THEWAY.md)）始终作为 Stratum 3 敞开邀约立于动力学之旁。
