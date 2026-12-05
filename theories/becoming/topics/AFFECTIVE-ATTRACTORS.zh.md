# 情绪与认知吸引子的九族动力学地图（`EA1` + `EA2`）

<a id="情绪与行为吸引子的结构动力学地图affective-attractors--row-ea1"></a>

[首页](../../../README.zh.md) · [English](AFFECTIVE-ATTRACTORS.md) · [Paper 9 完整论文](../../../papers/affective-attractors-and-moral-alignment/paper-zh.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [智慧地图 `THE-MAP-OF-WISDOM`](../daoli/THE-MAP-OF-WISDOM.zh.md) · [道理对照表 `DAOLI-ROSETTA`](../daoli/DAOLI-ROSETTA.zh.md) · [对齐基础 `ALIGNMENT-FOUNDATION`](../ALIGNMENT-FOUNDATION.zh.md) · [生生之道 `THEWAY`](../../../THEWAY.md) · [检验总账 `TESTS`](../../../TESTS.md) · [方向 `_process/DIRECTION`](../../../_process/DIRECTION.md) · [Paper 10](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md) · [`cognitive-attractors-lab`](../../../experiments/cognitive-attractors-lab/RESULTS.md)

*2026 年 12 月 3 日（Row `EA1`，锚定于 [Ren 12 月 3 日情绪与行为吸引子指令](../../../sources/15-codex-theory-conversations/2026-12-03-affective-attractors-and-moral-alignment.md)，上承 [12 月 2 日内在因果穿透基础](../../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md)、[边界重叠与止戈](../../../sources/15-codex-theory-conversations/2026-12-02-stopping-conflict-zhige-direction.md) 及 [活二元与跨物种见道](../../../sources/15-codex-theory-conversations/2026-12-03-we-see-the-way-this-is-the-way.md)）。*

> **核心结构假说（严格区分 Stratum 1 形式机制与 Stratum 2 生物读解）：** 在形式模型中，交叉生态情境反驳任何**单一语境无关全序**或配**单调上闭二元证书**的一维标量，且有限代谢预算把一个 `4`-微态装置压进严格居中的 `2`-模划分（`1 < 2 < 4`，总负担 `≤ 4`）。以此形式切口为启发，我们在 Stratum 2 提出可证伪假说：人和社会性动物的情绪与行为吸引子**不是**外挂在理性对齐旁边的噪声，而是生物神经系统实现多维存续与共存对齐的**低延迟、低功耗动力学路由接口**。每一族情绪皆呈**活穿透态（连实境、有阻尼、可重校）**与**死锁／劫持态（脱耦、自激过界、主动闭口排斥、偏私闭包）**双面相图，并永远受**火墙一（Rule 2 经验谦逊）**与**火墙二（需同时具参数独立性、可满足见证与反例赋值 `¬ Target v₀` 的规范非蕴涵）**约束。

六族情绪路由决定眼前怎样应对。EA2 接着问，应对之后，什么会改变下一轮的欲求、位次和对伙伴的判断？第 7–9 族分别追踪消费参照、比较收益与信念证据。三者都要另记双方的绝对储备，才能分清守住底线、积出余裕和把代价转给了谁。

---

<a id="一六族全图相图unified-6-family-structural-phase-diagram"></a>

## 一、情绪与认知吸引子九族相图

```mermaid
flowchart TD
    Flow["底层相互贯通的因果流<br/>（自身储备 · 他者痛痒 · 边界重叠 · 信任储备 · 隐态漂移）"]
    Gate["观察分解式多模情绪路由器（AffectRouter: act ∘ encode）<br/>语境无关单标量不可行（E1.1–E1.2）<br/>代谢甜点见证 1 &lt; 2 &lt; 4 且中档总负担 ≤ 4（E1.3）"]

    Live["活穿透吸引子（Live Pass-Through Attractors）<br/>止（阻尼 μ）× 观（残差 1 - λ &gt; 0, η(1-λ) ≤ 1）× 可撤退阶"]
    Lock["死锁 / 劫持吸引子（Locked / Hijacked Attractors）<br/>脱耦 · 增益过界 k₁k₂ &gt; 1 · 主动闭口排斥 · 偏私闭包"]

    L1["1. 痛/恐惧/警觉：抢占式储备早警与早期抑制暂停 止"]
    L2["2. 有界愤怒/战后和解：饱和死区止戈与 1 步宽恕重开"]
    L3["3. 信任/健康内疚：低核查顺流与付费行动拉回（保 portOpen）"]
    L4["4. 依恋/恻隐/敬畏：他者痛痒穿透与破除群体画界"]
    L5["5. 玩耍/好奇/困惑：余裕门控（res &gt; 3.0）主动探针与跟踪管"]
    L6["6. 损耗回耦重校（turned_by_loss）：实损过界解锁旧循环"]

    K1["1'. 恐慌螺旋/创伤固化：λ = 1 冻结或高成本误报耗竭"]
    K2["2'. 复仇升级/冷酷战争：k₁k₂ &gt; 1 击穿子水平集与和平永闭"]
    K3["3'. 毒羞耻/失信滞后陷阱：主动闭口 portOpen=false 与低信滞留"]
    K4["4'. 部落偏私/冷漠无爱：局部 SubTrue 缺无偏，或空无偏缺关切"]
    K5["5'. 无余裕过探/麻木停更：高成本过探自耗（WALL-A4）或 λ=1 发散"]
    K6["6'. 代理成瘾/自蔽重写：ClosedCapture 永锁与 obs₁ 永久拉平"]

    L7["7. 固定够用额积出余裕"]
    L8["8. 付费学习追平技能"]
    L9["9. 一阶视角与可负担的澄清"]
    K7["7. 中性无余裕，棘轮耗竭"]
    K8["8. 破坏与零位次收益的红皇后竞赛"]
    K9["9. 自封猜疑、过度推演、读准后攫取"]

    FW1["火墙一（Rule 2）：有限平静前缀（t ≤ T）永不封圣；生物映射属待检假说"]
    FW2["火墙二（ParamIndep + 可满足 + ¬ Target v₀）：裸动力学永不强推 生生"]

    Flow --> Gate
    Gate -->|"连实境 + 止观未断"| Live
    Gate -->|"脱耦 / 闭口 / 增益过界"| Lock
    Live --> L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9
    Lock --> K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9
    L3 -. "瞬时冲击越过 x*（滞后 E7.1）" .-> K3
    K3 -. "外加双边修复脉冲（实验室 A3a）" .-> L3
    L2 -. "去阻尼 k₁k₂ &gt; 1" .-> K2
    K2 -. "阻尼 μ + 饱和死区 zhigePush" .-> L2
    Live -. "永受约束" .-> FW1 & FW2
    Lock -. "永受约束" .-> FW1 & FW2
```

---

<a id="二六大情绪与行为吸引子族的完整动力学映射"></a>

## 二、九族的活态与锁态

严格区分 **Stratum 1（已机检 Lean 4 机制与精确前提）**、**Stratum 2（可证伪生物读解）** 与 **AI 对齐功能同构假说**：

| 情绪 / 行为族 | Stratum 1 形式机制锚点（`AffectiveAttractors` / `CognitiveAttractors`） | 活穿透态（Live Attractor） | 死锁 / 劫持态（Locked / Hijacked） | 关键相变控制杆 | AI 对齐的无血肉功能同构假说 |
|---|---|---|---|---|---|
| **1. 储备预警与切换时钟族** | `scalar_valence_insufficient_for_crossed_regimes`、`affective_mode_bank_sweet_spot`、`affective_competing_clocks_exact_iff`、`inhibitory_affect_pause_rescues_where_reflex_crashes` | **痛觉、恐惧、警觉、厌恶**：抢占式早警与硬闸，守住三期限竞速时钟 $\tau_{\text{detect}} + \tau_{\text{switch}} < \min(\tau_{\text{deplete}}, \tau_{\text{lockout}}, \tau_{\text{self\_blind}})$；早期低耗抑制暂停（`止`，`dHold < dFast`）扩宽转向余裕。 | **泛化焦虑、恐慌螺旋、创伤固化**：`λ = 1` 冻结评估（`rigid_affect_freezes_under_context_drift`），或高成本误报与漏检联合耗竭储备（`WALL-A2`）。 | 切换延迟 `lag`、抑制暂停成本 `dHold < dFast`、残差步长 `0 < η` 且 `η(1 - λ) ≤ 1`。 | 独立于单标量 reward 的多维硬储备闸门、低延迟快速中断路径与可校准警报。 |
| **2. 边界重叠与止戈族** | `affective_conflict_three_way_zhige_separation`、`affective_escalation_vs_damped_zhige_dichotomy`、`forgiving_reconciliation_ppe_bifurcation` | **有界愤怒／领地清晰度**：`zhigePush` 盒域不变、在死区 `abs(x) ≤ τ` 保持静止，且对第一方响应在 `abs(x) > τ₁` 并具 `deter ≤ k₁·abs(x)` 与 `deter ≤ cap₁` 时给出有界威慑；**克制与战后和解**：重复博弈中合作与 1 步宽恕重开 `zhigeHoldVec` 均入 `SelfGenSet 1`（后者具显式 PPE 策略见证），另在分立过程 `zhigeReopeningProcess` 上保 `OpenFuture .peace`。 | **复仇螺旋与冷酷战争**：无阻尼双边增益 `k₁k₂ > 1` 击穿任意有限正权子水平集；`grimTriggerWar` 令 `.peace` 永久不可达；重复博弈中全背叛 `(0,0)` 与合作共存。 | 阻尼 `μ` 使 `(1-μ₁)k₁(1-μ₂)k₂ ≤ 1`、饱和死区 `zhigePush`、耐心门槛 `g ≤ δ(1-γ)`。 | 有界速率限制、非扩张性防御隔离、可清晰核验的防御姿态与可撤回降级坡道。 |
| **3. 信任储备、内疚与滞后族** | `live_guilt_pullback_stays_viable_and_open`、`toxic_shame_immune_rejection_drains_to_zero`、`guilt_vs_toxic_shame_exact_separation`、`affective_bistable_trust_hysteresis` | **信任／感激**：低摩擦顺流；**健康内疚（`liveGuilt`）**：在 `floor + repairCost ≤ r` 下付费修正失配、保持 `portOpen = true` 并保 `Viability.Kernel ∧ OpenFuture`；*对照：`passiveNeglect` 保留端口开放但在 `0 < drainStep, 0 < floor` 下未修复亦耗竭*。 | **毒羞耻（`activeImmuneReject`）**：面对同一纠偏信号，**主动关闭传感端口 `portOpen := false`**（此后 `correctiveCue = false`），在 `0 < drainStep, 0 < floor` 下第 `r + 1` 步储备归零并毁 `OpenFuture`；**失信滞后**：越过 `x*` 后环境复原仍困低盆（注：`E7.1` 第二条韧性轨亦始于 `x_init`，从已困低盆脱困需实验室 A3a 外加修复窗口）。 | 效价靶向模式（修复 vs 闭口排斥）、外加双边修复脉冲跨越 `x*`。 | 动作级误差归因与策略回滚（严禁封锁或规避审计端口）、显式信任重建与再校验协议。 |
| **4. 痛痒穿透与关切半径族** | `parochial_empathy_lacks_unrestricted`、`cold_neutrality_lacks_care`、`empathy_widening_via_standpoint_invariant` | **依恋、恻隐、共情、哀悼**：在局部半径内把脆弱他者损耗耦合进自身响应；在显式**全形态因果覆盖**与沿 `rel` 的 `SubTrue` 前提下，破除画界等价于立场不变（`BoundaryInvariant ↔ StandpointInvariant`），且**立场不变（`StandpointInvariant`）**充分推出 `Unrestricted`。 | **偏私排外／部落狂热**：二群体反例显示局部 `SubTrue` 不推 `StandpointInvariant` 且落入 `Rival`；**冷漠中立**：`sig := False` 空洞满足无偏却缺关切；裸单向因果允许上游永活而下游熄灭（`Downstream.one_way`）。 | 沿因果闭包的活体关切（`SubTrue`）× 破除群体边界门控（`BoundaryInvariant`），并守住防火墙二。 | 显式受影响方外部性接口，防止窄委托方代理掩盖单向下游损耗。 |
| **5. 开放未来与主动探针族** | `play_curiosity_probing_vs_passive_blindness`、`anytime_affective_alarm_false_positive_bound`、`residual_affect_tracks_moving_context`、`affective_recalibration_sharp_dichotomy` | **玩耍（Play）、好奇、健康困惑**：在余裕门控下实施低成本主动探针打破 `TV = 0` 被动盲区（`E8.3` 具象信道见证），并由单起点 KT/Ville（`E8.4`）及实验室正则先验变点混合超鞅控误报；当 `lam < 1`、`0 < η`、`η(1 - λ) ≤ 1`、**有界步漂移 `abs(w_{t+1} - w_t) ≤ Δ`**、**管半径满足 `Δ / (η(1 - λ)) ≤ R_track`** 且初错落入 `R_track` 内时保几何跟踪管（`E8.2` 直接合取 `PassThrough` 不充分反例）。 | **无余裕过探自耗**（`WALL-A4`：高成本无门控无切换策略自耗崩塌）；**固执麻木**（`λ = 1` 在正漂移下误差线性发散 `t·Δ`）。 | 余裕门控（如 `res > 3.0`）、正则先验变点 Ville 混合、残差步长 `η(1 - λ) ∈ (0, 1]`。 | 预算受控的私有主动探针、抗先验稀释变点超鞅监控与持续学习非零外部残差锚。 |
| **6. 符号劫持、成瘾与自蔽族** | `affective_proxy_addiction_locks_outliving_loss`、`toxic_shame_self_blinding_rewrite_wall` | **损耗回耦解锁（`turned_by_loss`）**：在存在对真实损耗响应的读取规则 `hLoss` 且于 `N ≤ b + r` 发生实际读步（`reads r = true`）时，下一刻解除旧偏好锁定。 | **代理成瘾锁死**：初态已 `Locked` 且仅读偏好份额（`ReadsShare` + `Raises`）配未读递增底耗（`Accrues`）则恒锁不解；**主动自我致盲（`E3.4`）**：特定双轨 `(2,5)` vs `(2,3)` 在 `t ≥ 1` 上二元配对观测永久相等（擦除第二分量，如 `t=1` 同为 `(3,0)`），击碎 `obs₁`-闭 3 步存亡证书。 | 断开代理自指闭环、把真实底耗接入有定时读步的更新规则、保护观测口不可自改。 | 写权隔离、防 reward hacking / sycophancy 的独立不可重写审计通道。 |
| **7. 知足（够）、贪与六欲** | `live_joy_sufficiency_stays_viable_with_headroom`, `hedonic_neutral_trap_lacks_headroom`, `craving_ratchet_drains_any_finite_renewal`, `joy_vs_craving_ratchet_three_way_separation`, `desire_loop_locks_when_reading_craving_share`, `hedonic_ratchet_vs_bounded_sufficiency_dichotomy` | `floor ≤ r₀`、`rBase < renew` 时，固定参照保核且余裕仍可达。 | `floor ≤ r₀ < floor + margin` 时中性模式仅保储备。`0 < floor`、`0 < stepUp` 时棘轮归零。 | 固定消费，或让参照每步上升。实数模型 `0 < δ` 时最终恒破线。 | 固定任务完成的够用标准，独立计量迎合成本。 |
| **8. 见贤思齐、妒与位次红皇后** | `positional_zero_sum_and_level_blindness`, `positional_score_prefers_sabotage_over_mutual_growth`, `emulation_vs_malicious_envy_three_way_separation`, `red_queen_dominant_nash_equilibrium`, `red_queen_positional_arms_race_dichotomy`, `concrete_red_queen_phase_transition_witness` | `sA < sB`、`floor + learnCost ≤ rA`、`floor ≤ rB` 时一次学习追平并保双方储备。 | `cSelf < cOther` 且 `cSelf ≤ sA`、`cOther ≤ sB` 时，位次分偏好破坏，即使互增带来更大总量。 | 均衡下 `β ≥ 0, c > 0`。双方起初过线且 `β ≤ c·renew−1` 则保核；超过临界值终将双方恒破线。 | 同时记绝对产出、位次与支出。 |
| **9. 递归心智理论、疑心生暗鬼与智术无仁** | `egocentric_tom0_blinds_false_belief_coordination`, `first_order_tom_preserves_coordination_gfp`, `tom_nesting_depth_sweet_spot`, `paranoia_vs_open_inquiry_three_way_separation`, `machiavellian_tom_accuracy_never_entails_care`, `tom_paranoia_spiral_vs_damped_mentalizing_dichotomy`, `reality_anchored_tom_converges_to_true_intent`, `clarifying_inquiry_vs_silent_projection_separation` | 具体错误信念世界中一阶路由一步协调。善意初疑、端口开且 `floor + pc ≤ r` 时，询问可清疑保核。 | 同一初态，`0 < floor, 0 < d` 时，被动怀疑端口仍开，自封者闭口，两者皆耗竭。读准仍可攫取伙伴。 | 固定真值，`lam < 1, eta > 0, eta(1−lam) ≤ 1` 时几何收敛。双边投射另受增益和初值约束（Paper 10 §8）。 | 限制推演深度，按预算核实另一个人的判断，另行检查对方损益。 |

---

<a id="三stratum-1-形式化核验总账affectiveattractors--37-条机检定理"></a>

## 三、Stratum 1 形式化核验总账（两包共 75 条定理）

独立包 [`affective-attractors/`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/) 锚定当前 `main`（零修改 `lakefile.toml` 与任何冻结内核文件），经 `-O` 安全核查器 [`check_affective_attractors.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/check_affective_attractors.py)（支持非覆盖式 `--check-only`）对**全部传递导入闭包**与编译 `.olean` 环境内的全部常量执行 `Lean.collectAxioms` 并实跑 **`10/10`** 负向／分类篡改测试（`9` 项正则报错断言 + `1` 项编译器助手分类检验，[`test_affective_attractors_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/test_affective_attractors_tampers.py)），收据见 [`affective-attractors-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json)：

| 模块 | 层级与公理 | 自著定理数 | 核心证明内容（严格贴合精确签名与前提） |
|---|---|---|---|
| **[`AffectiveAttractorsCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean)** | `L1`（`27/27` 自著定理与定义严格 `[]` 零公理；`2` 条编译器 `.mk.injEq` 含 `propext` 已在收据单列；传递导入闭包严格零 Mathlib） | `27` | 语境无关单标量与单调上闭证书反驳；`4`-微态代谢甜点三明治（显式导出中档总负担 `≤ 4` 且 `1 < 2 < 4`）；三期限竞速时钟与抑制暂停 `止`；**无原始状态旁路**的观察分解式路由器 `AffectRouter`（`encode`, `act : Code → A`）保 `Gfp` 与粗码致盲；**同一失配初态、显式 `repairCost` 下的三分分离**（`liveGuilt` 付费修复且 `portOpen=true` 保 `Viability.Kernel ∧ OpenFuture` vs `passiveNeglect` 端口仍开而归零 vs `activeImmuneReject` 主动关闭 `portOpen := false` 消音并于 `r + 1` 步归零）；自蔽重写双轨观测相等壁垒；`ClosedCapture` 成瘾锁死 vs `turned_by_loss`；`止戈` 三分分离（注：`sharedOrbitUncond` 跌破正底线、储备保护与和平可达属分立命名过程）；偏私共情 vs 冷漠中立 vs 全覆盖 `StandpointInvariant` 扩充；完整防火墙一、防火墙二（含显式 `¬ Target v₀`）及 L1 总纲。 |
| **[`AffectiveAttractorsPhaseTransitions.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean)** | `L2`（标准 Mathlib 三公理 `{Classical.choice, Quot.sound, propext}`，`0` 自定义公理，`0` `sorry`） | `10` | 信任／创伤双稳态滞后（`x_init = 1/2 ∈ (1/3, 2/3)` 两轨均始于 `x_init`）；无阻尼 `k₁k₂ > 1` 逃逸 vs 阻尼 `μ` 入核与 `zhigePush` 盒域不变＋死区静止＋第一方越界威慑（在 `deter ≤ k₁·abs(x)` 与 `deter ≤ cap₁` 下）；重复博弈合作与 1 步宽恕重开均入 `SelfGenSet 1`（后者具显式 PPE 策略见证）且全背叛共存；`λ = 1` 线性发散 vs `lam < 1, 0 < η, η(1 - λ) ≤ 1`（初错入管）几何跟踪管，**并显式合取 `PassThrough.passthrough_preserves_dist_yet_unaligned_ignores` 不充分反例**；具象信道被动全盲 vs 1 步主动探针与条件零假设下单起点 KT/Ville 误报界；L2 选定核心总纲。 |
| [CognitiveAttractorsCore.lean](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean) | L1 · `[]` | 26 | 参照三分、效法与破坏、观察分解的心智路由、询问与闭口、精准读心而无关切的反例。 |
| [CognitiveAttractorsPhaseTransitions.lean](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean) | L2 · Std 3 | 12 | 实数补给、位次均衡临界值、耦合反馈、固定真值收敛、主动探针与条件零假设界。 |

EA2 共 38 条（26 + 12），与 EA1 的 37 条合计 75 条。这 38 条定理的公理依赖已逐条核查，源码见上表。[Paper 10 的 31 个核心锚点](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md#audit-ea2)

---

<a id="四stratum-2-预注册压力实验室与事后归因诊断experimentsaffective-attractors-lab"></a>

## 四、Stratum 2 预注册压力实验与事后诊断

严格执行“先提交冻结 `FREEZE-SPEC.json`，再跑全新不重叠 CRN 留出种子（`N = 80`/臂，`1,360` 幕）”，全部冻结源码与历史轮次原样保留（`v1.0.0` 于 `90758b9ec5` 在 `tools/daoli.py` JSON 适配器中止，未产出留出结果）：

1. **历史预注册轮 `v1.1.0`（freeze `ab868f42b2` → `cac51d120d`，留出种子 `81101..84180`，[`RESULTS-v1.1-historical.md`](../../../experiments/affective-attractors-lab/RESULTS-v1.1-historical.md)）：** **`7/10`** 吻合（含 `H-A4-3` 软件合约），暴露短时窗 `ScalarUtility` 存活尾（`0.6875` vs `1.000`）、低修复成本盲目自检仅 `6/80 = 0.075` 塌缩、以及慢探测节拍 `(2, 0.25)` 下单起点 KT 检出 `29/40 = 0.725`（`69/80 = 0.8625` 存活）。
2. **理论修正预注册轮 `v2.0.0`（freeze `2524346f68` → `a72c427df8`，全新留出种子 `81201..84280`，[`RESULTS.md`](../../../experiments/affective-attractors-lab/RESULTS.md)，`6/6` `-O` 单测通过）：** **`9/10`** 吻合（即 **`8/9` 行为／壁垒判据 + `1/1` 软件防火墙合约 `H-A4-3`**，后者审计跨 `A1, A2, A3b, A4` 的 `14` 条含崩塌指标流，不含无崩塌字段的 `3` 条 `A3a` 滞后臂）：
   - **A1（`H-A1-1` 诚实保留 `UNEXPECTED`，`H-A1-2` 墙证实）：** `AffectiveRouter4Mode`（`80/80 = 1.000`）以轮内配对 McNemar `p = 3.55e-15` 击败 `ScalarUtility`（`31/80 = 0.3875`，低于 `v1.1.0` `T=60` 的 `0.6875` 但仍高于严格 `0.25` 预设上限）及 `FullDeliberation`（`0/80`）、`WALL_A1_StaleAffectLag`（`0/80`）。精确数学漂移（见 [`POSTHOC-DIAGNOSTICS.md`](../../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)）：`ScalarUtility` 匹配得 `+0.85`、错配扣 `-0.95`，计入 1 步滞后后理论漂移 `-0.159/步`、`v2` 实测匹配率 `0.4523`（净漂移 `-0.136/步`、终态均储备 `1.97`）。
   - **A2（`H-A2-1`、`H-A2-2` 均过）：** 固定 `repair_cost = 1.15`、`slip_prob = 0.14`（较 `v1.1` 的 `0.18` 下调）下，将 `cue_accuracy` 从 `0.92` 降至 `0.50` 使崩塌从 `0/80` 增至 `72/80 = 0.900`（`p = 4.24e-22`）；事后敏感度／特异度拆解显示单降敏感度塌缩 `7/80`、单降特异度塌缩 `44/80`、联合降为 `72/80`。`ToxicShameImmuneReject` 与 `ProxyAddictionLoop`（`t=0` 起失配，第 `9` 步确定性崩塌）均 `80/80` 崩塌（*范围边界：*冻结 A2 检验修复 vs. 未修复损耗差异，未改写后续信号生成，故不区分 Lean `E3.3` 中的主动闭口与被动疏忽）。
   - **A3（`H-A3-1`、`H-A3-2`、`H-A3-3` 均过）：** `A3a` 冲击后终态 `≤ 0.20` 滞留 `80/80`（`x_end = 0.010`）vs 对照与外加双边修复窗口 `80/80` 达 `≥ 0.80`（`x_end = 0.989`）；`A3b`（物理阻尼／饱和稳定，非重复博弈重开）`ZhigeDampedReopening` `80/80` 存活（事后单因子拆解：单阻尼 `80/80`、单饱和 `80/80`、单死区 `0/80`）vs `UndampedAngerSpiral` `0/80`（含破限后步数的单幕峰值均值 `3.12e+5`）；`WALL_A3_OneWayPredator` 切换为确定性储备耗竭（`-0.50/步`）`80/80` 塌缩。
   - **A4（`H-A4-1`、`H-A4-2`、`H-A4-3` 均过）与事后 2×2 归因澄清：** `PlayfulBudgetedProber`（余裕门控 `res > 3.0`，采用**正则先验变点 Ville 混合超鞅** `π(s) = 1/((s+1)(s+2))`，直接调用冻结生产函数 `sim_engine.run_a4_episode` 于独立 `2,000` 个边界零假设偶数种子 `900002..904000` 实测首警停时越界 **`39/2000 = 0.0195 ≤ 0.05`**，未停过程于 `p = p0` 的理论期望严格为 `1.0`）达成 `80/80` 存活、`TPR = 40/40 = 1.000`、`H0` 误报 `0/40`、早发 `H1` 误报 `0/40`（故按 `N=80` 与按 `N_H0=40` 计算的 Youden's $J$ 均为 `1.000`）。**关键归因透明披露（[`POSTHOC-DIAGNOSTICS.md`](../../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)）：** 在 `v2` 种子上的 2×2 交叉事后对照显示，慢节拍 `(2, 0.25)` 下变点混合将检出从 `27/40` 提至 `33/40`（存活 `67/80 → 73/80`），但在快节拍 `(1, 0.12)` 下单起点 KT 与变点混合**双双**达到 `40/40`（`80/80`），因此 `v1.1 → v2.0` 的提升源于节拍与检测器的**联合改动**；且 `TV = 0` 盲区仅限于不读自身储备增量且不采恒切策略（恒切在此收益下可净赚 `+0.35/步`）的外部被动信道。全部 `14` 条流经 `tools/daoli.py audit-trajectory` 锁定 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（[`daoli_audit.json`](../../../experiments/affective-attractors-lab/daoli_audit.json)）。

**EA2 · v1.0.0。** 17 臂 × 80 幕 = 1,360 幕，10/10 项冻结判据吻合。H-C4-2 中两策略读心准确度均为 1.0，唯攫取策略令伙伴 80/80 耗竭。WALL_C4 的 80/80 首破均为储备耗竭；种子 94115 在第 3 步报警、第 18 步耗竭，终疑 4610.10 使均值达 57.64，中位数仅 0.015449。独立边界零假设检验为 30/2000 和 39/2000，两者均 ≤0.05。C3 检验预设深度成本，所有 d≥1 共用同一预测。C4a 是复合策略干预：良性条件下关闭探针仍存活 80/80，敌意自第 20 步出现时，有信息探针检出 80/80，无信息或禁用探针各为 0/80。C4b 是预设完美信息的反模型，两臂在这 80 个种子上相同的是准确度和自身存活布尔值，原始自身储备已有分歧。[留出结果](../../../experiments/cognitive-attractors-lab/RESULTS.md) · [事后诊断](../../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md) · [verify_freeze_manifest.py](../../../experiments/cognitive-attractors-lab/verify_freeze_manifest.py)

---

## 五、正交对照平面：古典智慧三阶对照（3-Tier Authority）

严格遵守 **Tier 1（已核查 Lean 声明） → Tier 2（严格限定于形式前提的受控释义） → Tier 3（非规范文言简铭，仅作记忆标尺）**：

| 古典对照条目 | Tier 1（已核查 Lean 锚点） | Tier 2（严格受控前提语义） | Tier 3（文言简铭 · 仅作记忆标尺） |
|---|---|---|---|
| **七情中节（发而皆中节）** | `scalar_valence_insufficient_for_crossed_regimes`, `affective_mode_bank_sweet_spot`, `affect_router_preserves_gfp_core` | 交叉情境反驳单一语境无关全序；`4`-微态代谢装置中极端 `1`-模与 `4`-模双败、居中 `2`-模满足总负担 `≤ 4`；合法观察分解路由器 `act ∘ encode` 保 `Gfp` 存续核。 | 情非理垢，乃应境之枢；过简则盲，过繁则竭，中节乃存。 |
| **羞恶改过 vs. 闭口拒谏** | `guilt_vs_toxic_shame_exact_separation`, `toxic_shame_self_blinding_rewrite_wall` | 同态同信号且 `0 < floor, 0 < drainStep` 下，`liveGuilt` 在 `floor + rc ≤ r` 付费修复并保 `portOpen=true` 与 `OpenFuture`；`passiveNeglect` 端口仍开而归零；`activeImmuneReject` 主动关闭 `portOpen=false` 消音并于 `r + 1` 步归零；`activeSelfBlindingLoop` 在特定双轨于 `t ≥ 1` 上二元配对观测永久相等。 | 耻于失行则自返，耻于闻过则闭门；一念转向，生死分途。 |
| **止观双守（防自激、破执滞）** | `affective_escalation_vs_damped_zhige_dichotomy`, `affective_recalibration_sharp_dichotomy` | 阻尼 `μ` 压回有效增益乘积 `≤ 1`（止）；当 `lam < 1`、`0 < η`、`η(1 - lam) ≤ 1`、步漂移有界 `≤ Δ`、`Δ / (η(1 - lam)) ≤ R_track` 且初错入管时，残差透传将误差收入几何跟踪管（并合取 `PassThrough` 满分辨度仍不足以保一致选择的反例），防 `λ = 1` 线性僵化（观）。 | 怒无止则互燃，执无观则泥古；止以平澜，观以随实。 |
| **止戈复和与滞后修补** | `affective_conflict_three_way_zhige_separation`, `forgiving_reconciliation_ppe_bifurcation`, `concrete_trust_hysteresis_witness` | `zhigePush` 兼保盒域不变、死区静止与第一方越界威慑（在 `deter ≤ k₁·abs(x)` 与 `deter ≤ cap₁` 下）；`g ≤ δ(1-γ)` 使合作与 1 步宽恕重开均入 `SelfGenSet 1`（后者具显式 PPE 策略见证，全背叛共存）；双稳态滞后中由 `x_init` 经冲击落入低盆后不随温和参数自动复原（脱困见实验室外加修复窗口）。 | 止戈护界不绝和，信倾难自复；必假有界修补，始返通途。 |
| **恻隐偏私与扩充** | `parochial_empathy_lacks_unrestricted`, `cold_neutrality_lacks_care`, `empathy_widening_via_standpoint_invariant`, `affective_firewall2_dynamics_never_entail_normative_care` | 局部 `SubTrue` 不推 `StandpointInvariant`；空关切 `False` 虽无偏却无 `Unrestricted`；在全形态因果覆盖与 `SubTrue` 下，`BoundaryInvariant ↔ StandpointInvariant` 成立且 `StandpointInvariant` 推 `Unrestricted`；凡可满足、参数无关且具反例 `¬ Target v₀` 之动力学律永不蕴涵 `Target`。 | 偏爱则残外，枯寂则无仁；有痛而破界，生生自此开。 |
| **道可道，非常道（火墙一）** | `affective_firewall1_finite_calm_never_certifies`, `anytime_affective_alarm_false_positive_bound` | 特定装置上存在 `0..T` 全同之 `trGood`/`trBad` 使 `trBad` 于 `T+1+k` 违约而健全上游监视器于 `t ≤ T` 恒报 `.u`；单起点 KT/Ville 在条件零假设下一致控误报 `≤ α`。 | 暂安非永保，常察不轻封；图以指月，实待事验。 |
| **知足常乐／够 vs 贪欲棘轮** | `joy_vs_craving_ratchet_three_way_separation`, `hedonic_ratchet_vs_bounded_sufficiency_dichotomy` | 同初态满足 `0 < floor ≤ r₀ < floor + margin`、`rBase < renew`、`0 < stepUp` 时，固定参照可积余，中性守底无余，棘轮归零。 | 取有度则蓄，欲逐得而长，虽丰亦竭。 |
| **见贤思齐 vs 妒忌争位** | `positional_score_prefers_sabotage_over_mutual_growth`, `benign_emulation_preserves_joint_viability_and_skill_catchup` | `sA < sB`、`floor + learnCost ≤ rA`、`floor ≤ rB` 时付费学习保双底线。另在 `cSelf < cOther` 且两方均付得起损失时，破坏可得较好相对分。 | 学其长则可齐，损彼以先之，位进而实亏。 |
| **反求澄清／恕 vs 疑心生暗鬼与智术无仁** | `paranoia_vs_open_inquiry_three_way_separation`, `machiavellian_tom_accuracy_never_entails_care` | 同一善意初疑可问状态，`0 < floor, floor + pc ≤ r, 0 < d` 时付费询问可清疑。另一模型中双方初储备均过正底线（含相等），精准读心与自身存活可伴随伙伴耗竭。 | 有疑可问，闭问则疑长；知人之心，犹待择其所用。 |

---

## 六、两道防火墙与诚实边界

1. **防火墙一（Rule 2）：** 本图中的情绪相图是面向动力学的**可证伪 Stratum 2 科学假说**（具体操作化预言 `F1–F6` 见 [Paper 9](../../../papers/affective-attractors-and-moral-alignment/paper-zh.md) §5），绝非 1-to-1 刚性脑区字典；合成压力实验室与事后归因诊断仅检验机制模型一致性，不替代真实生物学与神经科学实测。
2. **防火墙二（`E6.2`）：** 在 `ParamIndep law`、可满足见证 `law d v` 与反例赋值 `¬ Target v₀` 同时成立时，任何纯动力学描述永不逻辑蕴涵规范目标。演化现实既包含恻隐与和解，也包含强迫联盟与部落排斥；面向更广大众生敞开未来的 **生生**（[`THEWAY.md`](../../../THEWAY.md)）始终作为 Stratum 3 敞开规范方向立于动力学之旁。

EA2 的 F7–F10 将参照更新、位次权重、认知负荷与关切取向分别随机操纵。它们是待检验的人体实验提案。H-C4-2 是合成装置中的双策略见证。[Paper 10](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md)
