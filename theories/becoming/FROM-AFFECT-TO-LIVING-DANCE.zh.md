# 从情绪路由到缘起共舞：一部关于心智、无我与生生不息的十分钟总览（`EA1 + EA2 + EA3`）

*中文总览 · [English Overview](FROM-AFFECT-TO-LIVING-DANCE.md) · [Paper 11 完整综合论文](../../papers/from-affective-attractors-to-interconnected-becoming/paper-zh.md) · [Paper 9 (`EA1`)](../../papers/affective-attractors-and-moral-alignment/paper-zh.md) · [Paper 10 (`EA2`)](../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md) · [九族地图](AFFECTIVE-ATTRACTORS.zh.md) · [缘起共舞技术页](INTERCONNECTED-BECOMING.zh.md) · [一页纸总览](ONE-PAGE.zh.md) · 署名：[COMMONS.md](../../COMMONS.md)*

> **这条完整叙事要回答什么？**
> 一个在有限资源与持续变化中生存的心智（人类或人工智能），怎样才能**既不盲目、又不锁死、也不崩塌、还不滑向精致的冷酷**？
> 把本仓库连续完成的三项机检研究——**`EA1`**（情绪吸引子，37 条 Lean 定理 + `1,360` 幕压力实验室）、**`EA2`**（认知吸引子与马基雅维利防火墙，38 条 Lean 定理 + `1,360` 幕压力实验室）与 **`EA3`**（缘起共舞与生生不息，38 条 Lean 定理）——接在一起，正好拼成一部三幕完整的发现史：**合计 113 条 Lean 4（`v4.30.0-rc2`）自著定理（`81` 条严格 `[]` 零公理 + `32` 条标准 Mathlib 三公理）与 `2,720` 幕预注册合成压力实验（`19/20` 冻结判据吻合，诚实保留全部失败墙）。**

---

## 一张图看懂三幕剧

```mermaid
flowchart LR
    ACT1["第一幕 · EA1（37 定理）<br/>情绪 = 多维存续快速路由<br/>活穿透 vs 死锁劫持"]
    ACT2["第二幕 · EA2（38 定理）<br/>参照·位次·递归读心升级<br/>撞上悬崖：读准 ≠ 关爱"]
    ACT3A["第三幕上 · EA3（支柱 1–3）<br/>拆掉解耦小我虚构<br/>无我边界 + 耦合反噬 + LivingDance"]
    ACT3B["第三幕中 · EA3（支柱 4）<br/>站回共舞重审旧认知<br/>静态知足≠喜·零成本妒亦崩·殉道拖垮伴侣"]
    ACT3C["第三幕下 · EA3（支柱 5）<br/>三类因果划分 + 视界临界墙<br/>+ 防火墙 1 谦卑 + 防火墙 2 生生不息"]

    ACT1 --> ACT2 --> ACT3A --> ACT3B --> ACT3C
```

---

## 第一幕：情绪不是理性的噪声，而是多维存续的快速接口（`EA1`）

当面对交叉的生态威胁与有限代谢预算时，把一切好坏压成“单个标量分数”在数学上行不通（[`scalar_valence_insufficient_for_crossed_regimes`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L123)），而事事全量深思又会耗干代谢预算；`4`-微态装置把系统压进严格居中的 `2`-模路由甜点（[`affective_mode_bank_sweet_spot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L206)）。

从这里看，六族情绪各自呈现**活穿透（连实境、有阻尼、端口开放）**与**死锁/劫持（脱耦、闭口、增益过界）**两面：
- 早期低耗抑制暂停（**`止`**）比盲目急冲救回崩塌轨（[`inhibitory_affect_pause_rescues_where_reflex_crashes`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L255)）；
- **健康内疚**付费纠错并守住端口开放，**毒羞耻**主动关闭纠错传感端口（`portOpen := false`）而走向枯竭（[`guilt_vs_toxic_shame_exact_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604)）；
- 代理成瘾只读偏好份额而无视底耗锁死（[`affective_proxy_addiction_locks_outliving_loss`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L671)），信任一旦遭瞬时冲击越过阈值则陷入双稳态低盆滞后（[`affective_bistable_trust_hysteresis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L104)），愤怒冲突唯有靠阻尼与饱和死区实现**`止戈`**（[`affective_escalation_vs_damped_zhige_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L157)），玩耍与好奇则以受控主动探针打破被动盲区（[`play_curiosity_probing_vs_passive_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L374)）。
- **经验底色（Rule 2）**：[`affective-attractors-lab`](../../experiments/affective-attractors-lab/RESULTS.md)（`v2.0.0`，`1,360` 幕）达成 `9/10` 判据吻合，诚实保留 `H-A1-1` 中单标量效用仍凭有限时窗尾存活 `31/80 = 0.3875`（高于严格 `0.25` 上限，尽管显著败于情绪路由器 `80/80`）。

---

## 第二幕：心智升级的三重陷阱与“局部理性的悬崖”（`EA2`）

沿着同一条因果链往深走一步，行动会改变下一轮的欲求参照、社会比较与他心模型（[Paper 10](../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md)）：
1. **知足 vs 贪求棘轮**：只要消费参照每轮上移正增量 `δ > 0`，负二次项必压垮任意固定线性补给，哪怕头几轮看似盈余（[`hedonic_ratchet_vs_bounded_sufficiency_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250)）。
2. **见贤思齐 vs 妒忌红皇后**：纯相对位次分在 `cSelf < cOther` 时宁愿损毁总量也要拉低对手（[`positional_score_prefers_sabotage_over_mutual_growth`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520)）；而在位次博弈均衡下，一旦权重 `β > c·renew - 1`，双方各自“最优努力”仍共同耗竭（[`red_queen_positional_arms_race_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390)）。
3. **递归心智理论与猜疑**：零阶自我中心盲于错误信念（[`egocentric_tom0_blinds_false_belief_coordination`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934)），但推演过深超预算（[`tom_nesting_depth_sweet_spot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104)），封闭反刍在 `γ₁γ₂ > 1` 下螺旋发散（[`tom_paranoia_spiral_vs_damped_mentalizing_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585)）。
4. **戏剧悬崖 · 马基雅维利防火墙**：即便拥有 100% 精准的局部读心并守住自身存活，在解耦小我模型里仍与“合作 vs 榨取”无关（`ParamIndep`），**永不蕴含关爱伙伴**（[`machiavellian_tom_accuracy_never_entails_care`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437)）。[`cognitive-attractors-lab`](../../experiments/cognitive-attractors-lab/RESULTS.md)（`v1.0.0`，`1,360` 幕）实现 `10/10` 冻结判据吻合。

---

## 第三幕：拿掉“孤立小我”虚构——无我共舞、旧认知重审与完整终局（`EA3`）

### 1. 三重翻转：无我边界、耦合反噬与“像跳舞一样”
- **无我与边界相对性**：自我边界是认知模型画出的闭包切分；在互联整体上整体即唯一容许边界（[`non_self_boundary_relativity_and_whole_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L201)），且供养闭合边界必包含自身（`WithinFeeding.refl`，[`cognitive_boundary_covers_feeders_and_refutes_blindspot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L222)）。
- **耦合现实反转马基雅维利**：一旦 `ego` 的代谢再生依赖 `floor ≤ partnerRes`，榨取虽在 `floor ≤ r₀B` 时于第 `1` 步先甜，但伙伴跌破底线即触发己方 `upkeep` 失血，至迟于上界步数双双归零并毁掉自身 `Viability.Kernel` 与 `OpenFuture`（[`local_tom_vs_causal_interdependence_duality`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L581)、[`coupled_extraction_vs_cooperation_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L155)）。凡以维持自身底线为目标的主体，在此无法持续榨取（珍视存续本身仍为显式目标/三阶前提）。
- **动态稳定 = 像跳舞一样（[`LivingDance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L155)）**：可行域 + 可达非僵死 + 多元相态永可重入（`AG EF`）。精准分离**榨取崩塌**、**僵化单一种群**（常稳亦非共舞、持续逆境耗尽）与**多元响应共舞**（跨任意无限环境变化存活并在 `u_div < g_hi`、`floor ≤ r₀` 下积累余裕）（[`collapse_stasis_dance_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L873)、[`monoculture_vs_diverse_dance_phase_transition`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L263)）。

### 2. 站回共舞，重审第一、二幕的四个发现
| 旧认知 / 情感 | 放回耦合共舞后的更深真相 | Lean 锚点 |
|---|---|---|
| 静态知足 | 不变化的温室平衡虽可行，却**严格失败于 `LivingDance`** | [`reexam_joy_static_sufficiency_vs_generative_dance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L935) |
| 恶意嫉妒 | **零直接成本**伤害不可替代的再生伙伴，同样触发自身失血至迟于 `rB + rA` 步双归零 | [`reexam_costless_envy_sabotage_backfires_under_interdependence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L977) |
| 封闭猜疑 | **零内在焦虑**下僵化闭通道面对交替舞伴，单靠节拍错位于 `2 * r₀` 步归零 | [`reexam_paranoia_severs_dance_synchronization`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1106) |
| 慈悲与无我 | 守恒无私转移的**无底线殉道**同样在己破线后拖垮伴侣至迟于 `T_mar` 双归零；真“无我”护住双舞者 | [`reexam_nonself_preserves_dancer_vs_martyrdom_burnout`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1254) |

### 3. 完整终局：三类因果划分 + 视界墙 + 正交两道防火墙
- **构造性三类因果划分**（[`causal_dependence_three_way_exhaustive_partition`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1391)）：任意 `(ego, other)` 无条件互斥地分属**持续供养者**、**退役供养者**或**永不供养者**（双可判定下穷尽）。
- **视界贴现相变墙**（[`horizon_discount_phase_boundary_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L299)）：在 `0 ≤ β < 1`、`0 < bonus`、`v_post < v_coop` 下，精确存在 $\beta_{\mathrm{crit}} = \mathrm{bonus}/(\mathrm{bonus} + (v_{\mathrm{coop}} - v_{\mathrm{post}})) \in (0, 1)$，使 $\mathrm{pvCoop} > \mathrm{pvExtract} \iff \beta > \beta_{\mathrm{crit}}$——**短视优化器在真实耦合世界里依然会榨取**。
- **单向下游与退役供养者的诚实天花板**（[`regime3_uncoupled_and_retired_feeder_limit`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1462)、[`continuous_downstream_firewall_not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L398)）：哪怕自身跳着完整 `LivingDance`，仍对无反制下游 `ParamIndep`，永不蕴含关爱下游。
- **正交两道防火墙闭环**：
  1. **防火墙 1 认知谦卑**（[`regime4_finite_uncoupling_never_certifies_irrelevance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1636)）：任何有限观察期 `0..T` 都无法证明谁“永不相关”（由此采取预防性保全多元属于显式的二阶–三阶设计解读）；
  2. **防火墙 2 生生不息的唯一精确落座**（[`exact_seat_of_shengsheng_boundary_invariance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1730)）：在覆盖与各立场 `SubTrue` 前提下，从护己供养闭包跃升至普遍的**生生不息**（`Unrestricted`），精确只差公开站立于三阶的唯一一步——**边界不变性 `BoundaryInvariant`（等价于 `StandpointInvariant`）**。

> **继续深读：** [Paper 11 完整综合论文（含 38 条跨三部曲核查总账与 F11–F12 预言）](../../papers/from-affective-attractors-to-interconnected-becoming/paper-zh.md) · [Paper 11 校验入口](../../papers/from-affective-attractors-to-interconnected-becoming/README.md)
