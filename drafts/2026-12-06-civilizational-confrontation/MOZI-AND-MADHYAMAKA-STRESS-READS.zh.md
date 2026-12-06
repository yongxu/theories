# 文明张力试界读：墨子（Mozi）与大乘中观（Nāgārjuna Madhyamaka）对「见道」二维骨架的正面检验

> **位置与纪律：** 本文属于「见道（Seeing the Way）」第 3 阶段**公共桥面（`公 ⇄`）× 规范立向（`向〔生〕`）**工作稿，严格遵守权威序 **`Lean signatures ≻ controlled EN/ZH ≻ minimal glyphs & classical wisdom`**（[`TERMINOLOGY.md`](../../TERMINOLOGY.md)）与不立「死字」原则（[`AGENTS.md`](../../AGENTS.md) 规则 2，2026-12-05：当前有限语料中零命中或尚未入图者一概标为 **`unmapped_yet`（依然未知）**，绝不抹除或封杀）。
>
> **不立稻草人、不强行和稀泥：** 本文不是把先秦墨家与印度中观勉强“归附”到现代形式定理上，而是以「见道四刀对质台」（[`confrontation_bench.py`](../../experiments/human-coldread-confrontation/confrontation_bench.py)）的四道切分——**刀 1（`验 ⊭` 模型与世界边界）**、**刀 2（`理 ⊢` 耦合与存续锥）**、**刀 3（`独 ⊭` 律义独立）**、**刀 4（`向〔生〕` / `止戈` 敞开未来）**——去迎撞它们最锐利的主张，并照实登记 **`agreement`（相合）**、**`scope`（定域）**、**`divergence`（分歧）**、**`contrary`（反读/正面冲突）** 与 **`unmapped_yet`（依然未知）**。
>
> **可复现校验：** `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/confrontation_bench.py run all`

---

## 一、墨子（Mozi）：从「兼爱·非攻·三表」到「尚同」的正面碰撞

在先秦思想中，仓库既往只集中读过后期墨家的《墨经》（见 [`CLASSICAL-TEXTS.md`](../../theories/becoming/review/CLASSICAL-TEXTS.md) `C-01` 至 `C-09`，涉及「故」「體」「化」「同」「已/且」），而对于墨翟本人与早中期墨家核心的伦理—政治—认识论纲领（《兼爱》《非攻》《尚同》《三表法 / 非命》《天志》《明鬼》），此前尚缺正面张力阅读（[`PROCESS.md`](../../theories/becoming/results/wisdom/PROCESS.md) 亦明记此欠账）。墨家的可贵之处在于其极度清醒的物质基底视角与反战、反特权勇气；它对「见道」最具挑战性的地方，恰恰在于它用**极强的垂直统一权威（尚同）**来解决我们同样忧心的**多元失序与公地耗竭**问题。

### 1.1 兼爱（Inclusive Care）：与 `StandpointInvariant` 的结构相合，与 `独 ⊭` 的分界

- **经义要旨：** 《兼爱上/中/下》以「亏人而自利」诊断乱源，提出「兼相爱，交相利」——视人之国若视其国，视人之家若视其家，视人之身若视其身（《兼爱中》），以「兼」破「别」（偏私之爱）。
- **相合与定域（`agreement` / `scope`）：**
  - 结构上，「破别立兼」与 [`AffectiveAttractorsCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean) 的 `parochial_empathy_lacks_unrestricted`（偏私共情不能推出无限制关切）以及 [`InterconnectedBecomingCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean) 的 `exact_seat_of_shengsheng_boundary_invariance`（在因果覆盖与沿关系显式 `SubTrue` 前提下，`BoundaryInvariant ↔ StandpointInvariant` 并刻画 `Unrestricted`）高度共振：凡人为画界将他人排除出关切半径之外，本质上是局部边界特权。
  - **但定域极严：** 墨子常以功利互惠论证兼爱——「夫爱人者，人必从而爱之；利人者，人必从而利之」（《兼爱中》）。对照 `InterconnectedBecomingCore.regime3_uncoupled_and_retired_feeder_limit`（及 `Downstream.one_way`），互利逻辑只在**双向耦合且持续回馈**的相互供养类（Class 1a）成立；若强者处于单向上游（Class 2 退养者或 Class 3 无回馈下游），互利动力学**并不足以**约束强者照顾无回馈的弱者。
- **刀 3（`独 ⊭` 律义独立）检验：**
  - 把「交相利」的动力学收益直接推成「应当兼爱一切弱者」，在 `ParamIndep.cannot_entail` 与 `OperationalSpace.metaethical_firewall_universal` 下构成偷渡。墨子自己深知仅靠人世算计推不出无条件兼爱，因而上诉诸**《天志》**（「天欲义而恶不义」「天兼而爱之，兼而利之」）。在「见道」二维骨架中，这一诉求恰好暴露了：**无条件兼爱是一个需要显式承担的 `向〔生〕` 规范立向（`lean_anchors == []`），而非可由动力学自动推导的定理**。

### 1.2 非攻（Anti-Aggression）：与 `止戈`（`OB2`）的深度共振及不对称极限

- **经义要旨：** 《非攻上》从「杀一人谓之不义……攻国则弗知非」揭穿尺度双重标准；《非攻中/下》逐项核算战争对春耕、秋收、军械损耗与百姓生计的不可逆毁伤，并在《备城门》等篇发展纯防御性的守城工程技术。
- **相合（`agreement`）：**
  - 这几乎是对 `向〔生〕` 之「计」（统计不可逆损耗与承受者）与 [`AffectiveAttractorsCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean) 中 `affective_conflict_three_way_zhige_separation`（「止戈」三分分离）的古典白话对应：守方保有饱和死区与有界威慑（`zhigePush`），不落入无阻尼复仇螺旋（`k₁k₂ > 1`）或冷酷焦土战（`grimTriggerWar`），从而在过程 `zhigeReopeningProcess` 上保持 `OpenFuture .peace`。
- **定域提示（`scope`）：**
  - 墨子「攻伐者虽胜亦得不偿失」的经济核算，在对称或互损情境下成立；若掠夺方能隔绝自身基底耗竭（`decoupled_extractive_firewall_witness`），纯粹的利害账本仍不能封死掠夺诱因，仍须守住 `独 ⊭` 与显式立向。

### 1.3 三表法（Sanbiaofa）：与 `验 ⊭`（Model–World Boundary）的遇合与分岔

- **经义要旨：** 《非命上》立言三表——「有本之者，有原之者，有用之者」：**本**之于古者圣王之事，**原**察百姓耳目之实，**用**之于发为刑政而观其中国家百姓人民之利。
- **相合与分岔（`scope` / `divergence`）：**
  - **原（百姓耳目之实）** 与 **用（刑政实效）** 强有力地反对闭门造车，对应「见道」在 `用 ▷` 中把受影响者（loss-bearers）拉进观测耦合（反对 `Flow.unselected_beyond_coupling`）。
  - **两处本质分岔：**
    1. **「本之古圣王」与 `验 ⊭`：** 有限历史前缀（哪怕古圣王之治）永远不能认证永恒前提成立（`NEVER_CERTIFIED_BY_FINITE_LOGS`、`FinitePrefixFirewall`）；把古史先例当作不可证伪的规范根基，会混淆经验样本与永恒判准。
    2. **「用之实效」与粗粒度盲区：** 若只看宏观国家总量（如总粮仓、总赋税）而不看微纤分层损耗，就可能陷入 `ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`——宏观指标毫无异常，局部群体却在不可逆崩塌。

### 1.4 尚同（Shangtong）对「无主 / 自协」（`APS` + `TransitionEscape`）：正面 **`contrary`** 冲突

这是墨子对「见道」最尖锐、最值得正视的挑战，**绝不回避、绝不调和**：

- **墨子的诊断（我们必须承认其锋芒）：** 《尚同上》开篇说「一人一义，十人十义，百人百义……天下之乱，若禽兽然」，认为混乱之根在于**无政长以一同天下之义**。这在动力学上正对应我们的 `Becoming.AdaptiveLoops.coupled_race_theorem` 与 `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy`：各自局部合法、互不串行门控的多主体在共享基底上竞争时，确实会合流耗竭公地。
- **墨子的解方（正面 `contrary` 冲突）：** 墨子由此建立层层上收的单一树状仲裁体系（里长 → 乡长 → 国君 → 天子 → 天），明令：
  > **「上之所是，必皆是之；上之所非，必皆非之……上同而不下比。」**（《尚同上》）
  并要求民间「闻善而不善，皆以告其上」，将一切判断最终收束于不可挑战的单一顶端（天子/天）。
- **「见道」四刀对质台给出的正面反驳（见预设算例 `mozi_shangtong_vs_wuzhu`）：**
  1. **违背「无主 / 自协」（`ConstructiveSynthesis.APS` + `TransitionEscape`）：** 把全部裁决耦合进一个不可撤回的顶端仲裁者，一旦顶端自身与底层损耗脱耦或陷入「自盲吸锁」（`Becoming.ClosedCapture.lock_outlives_loss`），就会压制下层异议通道（类似 `AffectiveAttractorsCore` 中的 `activeImmuneReject` 关闭 `portOpen`），整个体系丧失纠错可能。
  2. **滞后与假象瓶颈（`Becoming.PacedStock`）：** 多层级层层上报会拉长识别滞后 `lag`；在算例 `mozi_shangtong_vs_wuzhu`（`N=3`, `lag=4 < 2N-1=5`, `feasibility_bound=23 > x0=20`）中，层级传报未及翻盘，基层储备已破安全边界。
  3. **窒息多样性与可逆退出（`LivingDance` + `AG EF` + `和实生物，同则不继`）：** 《尚同》明确要以「一义」消灭「异义」，落在 `InterconnectedBecomingCore.frozen_monoculture_fails_dance_and_crashes_on_shift` 的静态单一区——在环境剧变时全体同归于尽，也剥夺了 `OpenFuture`（`AG EF`）的可逆退出坡道。
- **墨子反过来对我们的逼问（诚实留账）：** 我们的替代方案——`APS` 无主自生成均衡（`selfGenSet_isGreatest_fixed`）与互惠串行门控（`reciprocal_gate_restores_viable_nash`）——仍显式依赖参与者满足**足够耐心门槛**（`g ≤ δ(1-γ)`）、最低限度的可观测性以及未被瞬间暴力摧毁的起步条件。在一个已经处于「十人十义、互噬如禽兽」的战国失序现场，无主自协如何从零启动而不被先发暴君吞并，仍是 `TransitionEscape` 与现实政治哲学的开放挑战。

### 1.5 墨家 `unmapped_yet`（依然未知，依 12 月 5 日规则 2 保留）

- **`天志`（人格化且兼有赏罚意志之「天」）：** 当前核中零匹配，作为神意规范机制保留为 `unmapped_yet`，不作「死字」删改。
- **`明鬼`（鬼神幽明监督机制）：** 一种非制度化、跨代威慑的心理—文化反馈回路，当前形式核未建模，保留开放。
- **`非乐` / `节葬`（激进反审美与极限节用）：** 与本库中 `HarmonyAesthetics`（「和实生物」、以审美观照促进认知学习）存在明显张力，尚待专篇对比。

---

## 二、大乘中观（Nāgārjuna Madhyamaka）：从「缘起性空·二谛」到「四句破」的彻底拷问

仓库的 [`BUDDHIST-THOUGHT.md`](../../theories/becoming/review/BUDDHIST-THOUGHT.md)（`B-01`–`B-18`）已经非常诚实地记录过一个深刻伤疤：《中论》第二十一品《观成坏品》与第七品《观三相品》正是在破「相续」；而早期文法里的 `«因灭而续»`，站的位置恰好接近《中论》所破的对方（有部/经部/唯识之相续）！本文在此基础上进一步追问：当研究重心升级为今天的**二维骨架（`理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn`）**、`Becoming.Kernel.*` 十原语与 `InterconnectedBecoming`（《缘起无我》）时，龙树菩萨（Nāgārjuna）与月称（Candrakīrti）的**缘起性空、二谛与四句破（Catuṣkoṭi）**还能在哪些根本处击穿我们？

### 2.1 缘起性空（Pratītyasamutpāda & Śūnyatā）：与 `无我` `Boundary` 相对性的高度相合，及潜在「微细自性」质疑

- **经义要旨：** 《中论·观因缘品》（1.1）：「诸法不自生，亦不从他生，不共不无因，是故知无生」；《观四谛品》（24.18）：「众因缘生法，我说即是无（空），亦为是假名，亦是中道义。」一切法依缘而起，故无独立自存、不变不待他者的**自性（*svabhāva*）**。
- **相合（`agreement`）：**
  - [`InterconnectedBecomingCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean) 之第一支柱（`non_self_boundary_relativity_and_whole_collapse`、`cognitive_boundary_covers_feeders_and_refutes_blindspot`）证明：在内在因果网中，「自我边界」不是刻在本体论岩石上的实体墙，而是认知模型内的闭域划界（`Boundary rel f region`）；一旦互相依养连通全体，唯有全体才是唯一闭合边界，个体节点并不持有独立自性。这与「无我」「缘起」在结构层高度呼应。
- **锐利反诘（`divergence`）：**
  - 中观应成派（Prāsaṅgika）会对 `Becoming.Kernel.*` 提出更彻底的追问：你们诚然取消了个体的孤立边界，但你们的模型里依然预设了固定载体类型 `S : Type`、二元关系 `R : S → S → Prop`、等价类 `E` 与序尺度 `OrderedScale`。**「依类而立」的那个类 `E`，或那个承载万法的集合 `S`，本身有没有自性？** 若把载体或不动点 `Gfp` 当成万法背后的终极实有基质，便落入了《中论·观行品》（13.8）的严厉警告：「大圣说空法，为离诸见故；若复见有空，诸佛所不化。」

### 2.2 二谛（Satyadvaya）：切勿把 `理 ⊢` 错认为「胜义谛」

- **经义要旨：** 《中论·观四谛品》（24.8–10）：「诸佛依二谛，为众生说法：一以世俗谛，二第一义谛……若不依俗谛，不得第一义；不得第一义，则不得涅槃。」
- **必须守死的区分（`divergence`）：**
  - 一种极其危险的误读，是把二维骨架里的 **`理 ⊢`（Lean 形式核定理）** 对应成「第一义谛（胜义谛）」，把 **`用 ▷`（经验界面）** 对应成「世俗谛」。**完全不对！**
  - 按中观二谛观，**全部**语言、符号、数学类型、Lean 证明、`Fraction` 算式与「文」语法，统统属于**世俗谛的假名安立（*prajñaptir upādāya* / *saṃvṛti*）**——它们之所以有用，正因它们像渡河之筏（*筏喻*），能在世间言说中精确排查「自相矛盾、盲区偷换、超限透支」，而非因为它们本身是超越言诠的「胜义实体」。
  - `验 ⊭`（`Finite ⊭ Eternal`）与中观有**功能上的相似**（皆警戒人莫把有限分别智/戏论构想当作永恒实有），但**方向不同**：`验 ⊭` 守的是经验科学的可证伪谦卑；中观二谛指向的则是止息一切戏论分别（*prapañcopaśama*）的解脱道，后者非任何形式验证器所能抵达。

### 2.3 四句破（Catuṣkoṭi）对 `Kernel` 原语的极限拷问：正面张力读

面对四句否定——「非有、非无、非亦有亦无、非非有非无」（《中论》18.8、22.11 等），「见道」核原语在哪些地方能顶住，在哪些地方必须让步？

1. **零公理直觉主义逻辑（`Init 0-ax`）的意外契合（`agreement` / `scope`）：**
   - `Becoming.Kernel.*` 与 `ImmanentChainCore` 严格禁用经典排中律公理（`Classical.em`），甚至在 `ImmanentChainCore` 中显式证明 `¬ Rival → Unrestricted ↔ DNE`（双重否定消去等效于经典律）；同时 `FinitePrefixFirewall` 对有限观测输出「证伪 / 存疑未决（`Undecided`）」，不强迫非真即假。这使形式核天然避开了二值强断定带来的不少本体论陷阱。
2. **「立宗」与「破而不立」（`contrary` / `divergence` 张力）：**
   - 然而，哪怕是直觉主义 Lean，依然在构造并**断言正命题**（`⊢ Gfp`、`⊢ Viability.Kernel`、`⊢ LivingDance`）。龙树在《回诤论》（*Vigrahavyāvartanī* 29）中说：「若我有少宗，则我有彼过；我无宗故，我则无过。」应成派中观只用归谬破（*prasaṅga*）剥离对方执着，而不自立具自性的终极命题（*pratijñā*）。
   - **「见道」的诚实回应：** 当且仅当我们将 `Becoming.Kernel.*` 与 `confrontation_bench.py` 严格定位为**「可检核的世俗假名工具箱（*upāya* / 渡河筏）」**——每一条定理只说「若你采纳这组可被经验推翻的前提，则必然推不出某结论或必定落入某耗竭」——它就能在世俗谛层面上经受四句破的洗礼而不自相矛盾；反之，一旦任何人将核中原语当成「宇宙终极实体的本来面目」，四句破当场将其击碎（见算例 `madhyamaka_catuskoti_vs_becoming_kernel` Cut 4：`svabhava_reified_formalism` vs `upayic_conventional_guard`）。
3. **「空 ⊭ 悲」与 `独 ⊭`（律义独立）：**
   - 在大乘佛学中，「悲智双运」（空性慧 *prajñā* 与大悲 *karuṇā*）常被视作一体两面；但从纯粹的逻辑与动力学检验看，单靠四句破与缘起无我的洞见，**本身并不自动生成**保护下游无回馈他者的可运行制度设计，也不能用动力学方程把「应当慈悲」当定理推出来。这正是 `madhyamaka_catuskoti_vs_becoming_kernel` Cut 3 所标出的关键防线：**`愿`（菩提心 / `向〔生〕`）必须被敞开地立在动力学之旁，而不能从「空」里偷渡成机械推论**。

### 2.4 中观 `unmapped_yet`（依然未知，依 12 月 5 日规则 2 保留）

- **`戏论寂灭`（*prapañcopaśama*）：** 概念与能所对立彻底止息的维度，在当前符号系统外，保留为 `unmapped_yet`。
- **`无生法忍`（*anutpattikadharmakṣānti*）：** 修证境地与心智转化，零命中不等于无义，保留开放。
- **`方便善巧`（*upāyakauśalya*）的语境随顺：** 远超固定参数微调的应机施设，目前仅有最粗略的 `OpenComposition` 结构影子，仍属 `unmapped_yet`。

---

## 三、四刀对照总表（`公 ⇄`）

| 检验维度 | 墨子（Mozi）正面碰撞结果 | 大乘中观（Madhyamaka）正面碰撞结果 | 对应算例（`confrontation_bench.py`） |
|---|---|---|---|
| **刀 1 · `验 ⊭` 模型—世界** | **相合：** 三表法「原察百姓耳目」「用之实效」<br>**分岔：** 「本之古圣王」易把有限先例当永恒判准；未映入总账者保留 `天志` / `明鬼` 为 `unmapped_yet` | **共振：** 警惕把有限分别构想当永恒自性<br>**分岔：** 形式系统全体属**世俗假名**；`戏论寂灭` / `无生法忍` 保留为 `unmapped_yet` | `NEVER_CERTIFIED_BY_FINITE_LOGS` + `UNMAPPED_YET_OPEN` |
| **刀 2 · `理 ⊢` 耦合与存续** | **相合：** 准确诊断「十人十义」导致公地竞耗（`coupled_race_theorem`）<br>**`contrary` 冲突：** 「尚同」单一不可挑战顶端制造滞后（`lag < 2N-1`）与自盲闭锁 | **相合：** `无我` `Boundary` 相对性消解孤立自我幻觉<br>**质疑：** 载体 `S` 与类 `E` 在世俗谛内可行，若实体化则违 `svabhāva` 空 | `mozi_shangtong_vs_wuzhu` (`OBSTRUCTED`) vs `madhyamaka_catuskoti_vs_becoming_kernel` (`GUARDED` on conventional scaffold) |
| **刀 3 · `独 ⊭` 律义独立** | **相合：** 破偏私共情（`兼` vs `别`）<br>**偷渡警示：** 「交相利」推不出单向弱者关切；诉诸「天志」实为外部规范立向（`lean_anchors == []`） | **警示：** 「空 / 缘起」之认识论洞察不自动代替显式发愿（`大悲` / `向〔生〕`），二者皆须敞开并置、不可偷渡 | `FIREWALL2_SMUGGLE_DETECTED` 拦截隐性推导 |
| **刀 4 · `向〔生〕` / `止戈` 敞开未来** | **相合：** 《非攻》+ 守御与 `止戈`（`zhigePush`）高度一致<br>**`contrary`：** 「上同而不下比」封死异议坡道（`AG EF` 丧失）与多样性 | **分岔：** 四句破之「无宗」与 Lean 之「立律」仅在「不执定理为自性、保持可推翻的假名方便筏」时兼容 | `aps_federated_wuzhu` & `upayic_conventional_guard` (`OPEN_FUTURE_VIABLE`) |

---

*结语：墨子逼我们承认——没有切实可用的互惠串行门控，反抗「尚同」的「无主」就可能滑向「十人十义」的互噬；中观逼我们承认——即便证明了再多零公理定理，若把概念之筏当成永恒彼岸，形式核自己就会变成新的「自盲吸锁」。唯有守住「理」的可检、「验」的谦卑、「独」的清白与「向〔生〕」的敞开，这条跨文明共同底盘才立得住。*
