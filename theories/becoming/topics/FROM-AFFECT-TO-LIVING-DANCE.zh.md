# 从情绪路由到缘起共舞：一部关于心智、无我与生生不息的十分钟总览（`EA1 + EA2 + EA3`）

*中文总览 · [English Overview](FROM-AFFECT-TO-LIVING-DANCE.md) · [Paper 11 完整综合论文](../../../papers/from-affective-attractors-to-interconnected-becoming/paper-zh.md) · [Paper 9 (`EA1`)](../../../papers/affective-attractors-and-moral-alignment/paper-zh.md) · [Paper 10 (`EA2`)](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md) · [九族地图](AFFECTIVE-ATTRACTORS.zh.md) · [缘起共舞技术页](INTERCONNECTED-BECOMING.zh.md) · [一页纸总览](../ONE-PAGE.zh.md) · 署名：[COMMONS.md](../../../COMMONS.md)*

> **贯穿整部三部曲的核心问题：**
> **当伙伴的再生供养一旦中断，“自我”的命运究竟会发生什么变化？**
> 把本仓库连续推进的三项机检研究——**`EA1`**（37 条定理 + `1,360` 幕压力实验室）、**`EA2`**（38 条定理 + `1,360` 幕压力实验室）与 **`EA3`**（38 条定理）——接成一条叙事，恰好构成一部完整的三幕剧：**合计 113 条 Lean 4（`v4.30.0-rc2`）自著定理（`81` 条严格 `[]` 零公理 + `32` 条标准 Mathlib 三公理）与 `2,720` 幕预注册合成压力实验（`19/20` 冻结判据吻合：`8/9` 正向分离、`8/8` 预期失败墙、`1/1` 设定防火墙见证、`2/2` 日志审计锁；诚实保留 `EA1` `H-A1-1` 未达标与历史 `v1.1.0` `7/10`）。**

---

## 一张图看懂三幕剧

```mermaid
flowchart LR
    ACT1["第一幕 · EA1（37 定理）<br/>单标量障碍 + 代谢甜点<br/>假说 M：情绪作为多维快速路由"]
    ACT2["第二幕 · EA2（38 定理）<br/>参照·位次·视角编码（假说 M2）<br/>悬崖：解耦模型中一阶读准 ≠ 关爱"]
    ACT3A["第三幕上 · EA3（支柱 1–3）<br/>加入阈值耦合供养前提<br/>无我边界 + 耦合反噬 + LivingDance"]
    ACT3B["第三幕中 · EA3（支柱 4）<br/>站回耦合共舞重审旧模型<br/>定相 ≠ 共舞 · 损伴无自损亦崩 · 无界单向转移枯竭"]
    ACT3C["第三幕下 · EA3（支柱 5）<br/>三类因果划分 + 视界临界墙<br/>+ 防火墙 1 共享前缀未决 + 防火墙 2 生生不息"]

    ACT1 --> ACT2 --> ACT3A --> ACT3B --> ACT3C
```

---

## 第一幕：语境无关单标量障碍与情绪路由假说（`EA1`）

在交叉生态情境下，不存在任何**语境无关的全序**能单调保持各情境的可行模式（[`scalar_valence_insufficient_for_crossed_regimes`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L123)）；在计入安全底线 `1` 的 `4`-微态装置上对比三个具名划分，麻木的 `1`-类划分与全细的 `4`-类深思均超预算 `4`，居中的 `2`-模划分全态留在预算内（[`affective_mode_bank_sweet_spot`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L206)）。以此形式机制为启发，`EA1` 在 Stratum 2 提出**六族情绪路由假说（假说 `M`）**，对照活穿透态与死锁/劫持态：
- 在临界储备 `resCrit` 与 `0 < floor, 0 < dFast, dHold < dFast, 2 ≤ lag, dSafe ≤ renewSafe` 下，早期低耗抑制暂停（**`止`**）救回无暂停急冲轨，而旁观叙事与反射轨模式和储备一致（[`inhibitory_affect_pause_rescues_where_reflex_crashes`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L255)）；
- 失配且端口开放初态下（`0 < floor, floor + rc ≤ r, 0 < d`），**健康内疚**付费纠错并守住端口开放，**毒羞耻**主动关闭纠错传感端口（`portOpen := false`）而耗尽归零（[`guilt_vs_toxic_shame_exact_separation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604)）；
- 代理成瘾在既有锁死下持续保锁；当更新规则在越阈损耗下离开偏好集（`turns`）且于已越阈（`N ≤ b + r`）的读步 `r` 实际读入时，于 `r + 1` 步转向（[`affective_proxy_addiction_locks_outliving_loss`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L671)）；信任在两临界点间受有限冲击后陷入低盆滞后（[`affective_bistable_trust_hysteresis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L104)）；冲突实数模型分立无阻尼发散（`k₁k₂ > 1, p₀ ≠ 0`）、阻尼储能界与饱和死区 `zhigePush` 盒不变（[`affective_escalation_vs_damped_zhige_dichotomy`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L157)）；具象信道上单次主动观察以正 KL 打破被动 `KL = 0` 盲区（两错各 `1/4`）（[`play_curiosity_probing_vs_passive_blindness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L374)）。
- **经验底色（Rule 2）**：[`affective-attractors-lab`](../../../experiments/affective-attractors-lab/RESULTS.md)（`v2.0.0`，`1,360` 幕；历史 `v1.1.0` 为 `7/10`）达成 `9/10`（`4/5` 正向分离 + `4/4` 预期墙含噪声线索墙 `72/80` 塌缩 + `1/1` 日志审计锁），诚实保留 `H-A1-1` 中 `ScalarUtility` 存活 `31/80 = 0.3875` 未低于闭区间上限 `≤ 0.25`（尽管显著败于 4 模路由器 `80/80`）。

---

## 第二幕：参照、位次、视角编码与“局部理性的悬崖”（`EA2`）

行动会改写下一轮的参照、比较收益与信念模型（[Paper 10](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md)，Stratum 2 九族假说 `M2`）：
1. **知足 vs 贪求棘轮**：实数模型先按当期参照扣账再加 `δ > 0`，负二次项最终压垮任意固定线性补给（[`hedonic_ratchet_vs_bounded_sufficiency_dichotomy`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250)）。
2. **见贤思齐 vs 妒忌红皇后**：在 `cSelf < cOther` 且双方付得起时，纯位次分宁损总量也偏好破坏（[`positional_score_prefers_sabotage_over_mutual_growth`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520)）；位次博弈均衡 `e* = (1+β)/c` 零相对收益、效用较 `β = 0` 均衡净损 `β²/(2c)`，且超过 `β > c·renew - 1` 时双方储备共同破线（[`red_queen_positional_arms_race_dichotomy`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390)）。
3. **视角编码与猜疑螺旋**：零阶自我中心无法在一个一致世界与一个错误信念世界（`⟨true, true⟩` 与 `⟨true, false⟩`）上同时协调（[`egocentric_tom0_blinds_false_belief_coordination`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934)），`4`-微态三划分下居中一阶视角留在预算内（[`tom_nesting_depth_sweet_spot`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104)），无阻尼双边投射在 `γ₁γ₂ > 1` 且 `p₀ ≠ 0` 时逃逸（[`tom_paranoia_spiral_vs_damped_mentalizing_dichotomy`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585)）。
4. **戏剧悬崖 · 马基雅维利防火墙**：在解耦双人模型里，显式设定固定一阶读心准确不变式 `tomAccurate := true` 并守住自身储备，对“合作 vs 榨取”参数独立（`ParamIndep`），**永不蕴含关爱伙伴**（榨取于 `rPartner + 1` 步见证伙伴为 `0`，[`machiavellian_tom_accuracy_never_entails_care`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437)）。[`cognitive-attractors-lab`](../../../experiments/cognitive-attractors-lab/RESULTS.md)（`v1.0.0`，`1,360` 幕）达成 `10/10`（`C4b` 通过直接赋值伙伴信念构造出同准异择见证；外推至高能力 AI 属工程推论）。

---

## 第三幕：加入耦合供养前提——无我共舞、旧模型重审与完整终局（`EA3`）

### 1. 三重翻转：边界相对性、耦合反噬与“像跳舞一样”
- **无我与边界相对性**：沿任意因果关系 `rel`，自我边界只是认知切分；有向闭包连通全体时，整体是 `f` 唯一容许边界（[`non_self_boundary_relativity_and_whole_collapse`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L201)），且包含 `f` 的供养闭合边界必含 `f` 自身（`WithinFeeding.refl`，[`cognitive_boundary_covers_feeders_and_refutes_blindspot`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L222)）。
- **耦合现实反转马基雅维利**：加入“自身正代谢消耗 `0 < upkeep` 且再生依赖 `floor ≤ partnerRes`”这一显式耦合前提后，同一套榨取策略在 `floor ≤ r₀B` 下第 `1` 步先得即时收益，但伙伴跌破底线即触发己方 `upkeep` 失血：L1 封顶自然数转移至迟于上界步数 `T_p` / `T_e` 双双精确归零并毁掉自身底线目标的 `Viability.Kernel ∧ OpenFuture`（[`local_tom_vs_causal_interdependence_duality`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L581)），L2 固定正实数榨取率则在 `0 < upkeep` 下于有限 `T_p ≤ T_e` 先后跌破底线 `< floor`（[`coupled_extraction_vs_cooperation_dichotomy`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L155)）。凡以维持自身底线为目标的主体在此不能持续榨取（珍视存续本身仍为显式目标/三阶前提）。
- **动态稳定 = 像跳舞一样（[`LivingDance`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L155)）**：可行域 + 可达非僵死 + 多元相态永可重入（`AG EF`）。L1 [`collapse_stasis_dance_three_way_separation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L873) 区分榨取崩塌、僵化单一种群（常稳亦非共舞、持续逆境归零）与互补模式 `diverseLivingDance`（**对任意 `env : Nat → Bool` 保 `Viability.Kernel`，并在交替节律 `alternatingEnv` 下满足完整 `LivingDance`**）；独立的 L2 实数交替递推 [`monoculture_vs_diverse_dance_phase_transition`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L263) 与 [`diverse_dance_closed_form_and_headroom`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L230) 则以充分漂移不等式分离破线与 `u_div < g_hi`、`floor ≤ r₀` 下的守线变相及无界余裕增长。

### 2. 站回耦合共舞，重审第一、二幕的四个模型
| 旧模型 | 耦合与变相模型中的精确重审结果 | Lean 锚点 |
|---|---|---|
| 静态知足 | `constantFalseEnv` 中固定相态平衡虽保 `Viability.Kernel`，却**严格失败于 `LivingDance`**（读作“静态知足 ≠ 活喜乐”属 Stratum 2/3 诠释） | [`reexam_joy_static_sufficiency_vs_generative_dance`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L935) |
| 恶意嫉妒 | `0 < floor, upkeep, peerHit` 且双初值可行时，**零直接自损**伤害不可替代伙伴触发 `upkeep` 失血，至迟于 `rB + rA` 步双归零 | [`reexam_costless_envy_sabotage_backfires_under_interdependence`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L977) |
| 封闭探询通道 | `0 < floor, mismatchCost`、`floor ≤ r₀` 且设定闭/开通道下，**零内在焦虑**僵化闭通道于 `2 * r₀` 步归零；同步开通道保 `LivingDance` | [`reexam_closed_channel_severs_dance_synchronization`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1106) |
| 单向转移与共同储备保持 | 守恒转移 `gift = natMin resA burn` 且不设供方储备底线的**无界单向转移**在己破线后亦致伴侣失血，至迟于 `T_mar = rA + (rB + rA * burn)` 双归零；`nonselfMutualCare` 原样保持双初储 | [`reexam_nonself_preserves_dancer_vs_unbounded_transfer_collapse`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1254) |

### 3. 完整终局：三类因果划分 + 视界墙 + 正交两道防火墙
- **构造性三类因果划分**（[`causal_dependence_three_way_exhaustive_partition`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1391)）：任意 `(ego, other)` 无条件互斥地分属**持续供养者**、**退役供养者**或**永不供养者**（双可判定下穷尽）。
- **视界贴现相变墙**（[`horizon_discount_phase_boundary_iff`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L299)）：在 `0 ≤ β < 1`、`0 < bonus`、`v_post < v_coop` 下，闭式 $\beta_{\mathrm{crit}} = \mathrm{bonus}/(\mathrm{bonus} + (v_{\mathrm{coop}} - v_{\mathrm{post}})) \in (0, 1)$ 精确满足 $\mathrm{pvCoop} > \mathrm{pvExtract} \iff \beta > \beta_{\mathrm{crit}}$（套用到储量模型时须显式赋给两策略对应收益流并采用净现值最大化决策规则——短视优化器在真实耦合世界里依然会榨取）。
- **单向下游与退役供养者的诚实天花板**（[`regime3_uncoupled_and_retired_feeder_limit`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1462)、[`continuous_downstream_firewall_not_entails`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L398)）：零回流单向下游模型中自身完整 `LivingDance` 仍 `ParamIndep` 不能推出下游储备达到底线，并列导出 `Flow Bool Bool` 退役供养与 `Clearing` 保持性分离。
- **正交两道防火墙闭环**：
  1. **防火墙 1 共享前缀未决**（[`regime4_finite_uncoupling_never_certifies_irrelevance`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1636)）：对任意有限期 `T`，存在共享 `0..T` 观测前缀的两条轨迹使可靠监测器在该前缀上皆输出 `.u`（由此采取预防性保全多元属显式的二阶–三阶设计解读）；
  2. **防火墙 2 生生不息的条件落座**（[`exact_seat_of_shengsheng_boundary_invariance`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1730)）：在**全覆盖**与**每个立场均具活体关切 `SubTrue`** 的前提下（缺活体关切则会落入 `EA1` 的零关切反例 `coldNeutralSig`），从护己供养闭包跃升至普遍的**生生不息**（`Unrestricted`），精确只差公开站立于三阶的唯一一步——对各立场的**边界不变性 `(∀ p, BoundaryInvariant …)`（等价于 `StandpointInvariant`）**。

> **继续深读：** [Paper 11 完整综合论文（含 38 条跨三部曲核查总账与 F11–F12 拟议实验）](../../../papers/from-affective-attractors-to-interconnected-becoming/paper-zh.md) · [Paper 11 校验入口](../../../papers/from-affective-attractors-to-interconnected-becoming/README.md)
