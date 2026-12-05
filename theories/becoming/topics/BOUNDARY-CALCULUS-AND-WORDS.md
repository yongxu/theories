# Boundary Calculus & Human Core Vocabulary Map (`BC1` · Mutual Completion & Compiler Contract)

[中文](BOUNDARY-CALCULUS-AND-WORDS.zh.md) · [The Map of Wisdom `THE-MAP-OF-WISDOM`](../daoli/THE-MAP-OF-WISDOM.md) · [Affective & Cognitive Attractors `AFFECTIVE-ATTRACTORS`](AFFECTIVE-ATTRACTORS.md) · [Daoli Rosetta `DAOLI-ROSETTA`](../daoli/DAOLI-ROSETTA.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Verbatim Source](../../../sources/15-codex-theory-conversations/2026-12-05-boundary-operations-and-word-map.md)

> **Core Thesis:** Core human relational, affective, and moral words—from **Love, Ren, Compassion, Respect, Trust, Forgiveness, Letting Go** through **Grief, Courage, Hope, Humility, Awe, Gratitude, Harmony**, and their locked counterparts **Possession, Assimilation, Toxic Shame, Betrayal, Numbness, Hubris, Servility, Entitlement**—are not scattered psychological labels on our map. They are structural regimes of **twelve primitive boundary operations** acting across **six boundary layers**.  
> **Mutual Completion & Compiler Grounding:** Mapping the full core vocabulary back onto the Theory of Becoming exposed **5 genuine structural gaps**. We closed all five inside zero-axiom (`[]`) `Init`-only Lean 4 ([`BoundaryCalculusCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/BoundaryCalculusCore.lean)) and proved **`reserve_only_checker_blind_to_higher_order_collapse`**—showing formally why a compiler/checker suite reading only reserve numbers is blind to higher-order and cognitive/psychological collapse, and why mapping *all* boundaries across the map is part of why the compiled checker works.

---

## 1. Six Boundary Layers × Twelve Primitive Operations

### 1.1 Six Boundary Layers (`BoundaryLayer`)

| Layer | Lean Constructor | Domain | Core Invariant |
|---|---|---|---|
| **L1 Reserve & Viability Cone** | `reserve` | Substrate stock, action draw, interface upkeep | $\text{floor} + \text{actionCost} + \text{auditCost} \le \text{reserve}$ |
| **L2 Observation & Correction Port** | `observation` | Quotient resolution, sensory & error ports | `portOpen = true`; no fatal fiber merging |
| **L3 Concern Circle** | `concern` | Whose losses couple into selection | `StandpointInvariant` / external harm pass-through |
| **L4 Internal Autonomy & Exit** | `autonomy` | Unassimilated interior & unilateral exit survival | `NonPossessive` exit viability & hidden interior |
| **L5 Overlap & Trust Membrane** | `overlap` | Shared boundaries, damping, trust duality & integrity | Small-gain stability, symmetric gate, non-betrayal |
| **L6 Temporal Window, Loss & Meta-Horizon** | `metaHorizon` | Deadlines, irreversible loss, non-sealing growth & external inflow | `elapsed < deadline`, honest re-anchoring, non-sealing, sustained source |

### 1.2 Twelve Primitive Operations Across Six Dual Axes (`BoundaryOp`)

| Axis | Live / Pass-Through Operator | Locked / Distorted Operator | Formal Anchor (`BoundaryCalculusCore`) |
|---|---|---|---|
| **1 · Expansion** | **`widenNonPossessive`**: widens concern circle while preserving partner autonomy & exit (**Love, Ren, Compassion**) | **`annexAssimilate`**: annexes partner's boundary, imposes own ontology, or ratchets draw (**Possession, Control, Assimilation, Greed**) | `love_four_way_boundary_separation` · `harmony_vs_assimilation_vs_alienation_separation` |
| **2 · Contraction** | **`contractProtect`**: low-draw inhibitory pause & sufficiency anchor (**Live Fear / Zhi, Pain, Contentment**) | **`sealPort`**: welds correction port shut or collapses concern to zero (**Toxic Shame, Paranoia, Apathy, Hypocrisy**) | `all_twelve_boundary_ops_inhabited` |
| **3 · Membrane & Trust** | **`holdMembrane`**: respects unassimilated interiors, damps conflict, keeps handoff anchor (**Respect, Li, Zhige, Integrity**) | **`trustDuality`**: lowered audit vs. partner trustworthiness / exploitation (**Trust / Trustworthiness vs. Over-Audit / Betrayal**) | `trust_audit_duality_three_way_separation` |
| **4 · Repair & Release** | **`reopenRepair`**: pays repair cost after breach and reopens ports (**Forgiveness, Reconciliation, Live Guilt, Open Inquiry**) | **`releaseHandoff`**: surrenders indispensability and hands off autonomy (**Letting Go, Enabling Autonomy, Freedom**) | `nonPossessiveLove_witness_exists` |
| **5 · Loss & Time** | **`reanchorLoss`**: pays bounded cost after irreversible loss while keeping ports open (**Live Grief vs. Denial vs. Numbness**) | **`windowedCross`**: crosses within deadline & orients toward open recovery (**Courage / Hope vs. Cowardice / Recklessness / Despair / Delusion**) | `grief_vs_denial_vs_numbness_three_way_separation` · `courage_cowardice_recklessness_three_way_separation` |
| **6 · Meta-Horizon & Inflow** | **`metaNonSeal`**: holds floor anchor while refusing to seal the map (**Humility, Awe, Curiosity, Harmony vs. Hubris / Servility**) | **`acknowledgeInflow`**: returns bounded stewardship to external inflow (**Gratitude, Generosity vs. Entitlement**) | `humility_awe_vs_hubris_vs_servility_three_way_separation` · `gratitude_vs_entitlement_inflow_separation` |

---

## 2. Formal Definition of Love (`IsNonPossessiveLove`)

In [`BoundaryCalculusCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/BoundaryCalculusCore.lean) §1, **Love (`IsNonPossessiveLove`)** is defined formally as the conjunction of five structural invariants—never bare boundary expansion:

1. **Non-parochial concern (`widened_standpoint` & `unrestricted_care`)**: every covered being's continuation enters selection without tribal exclusion or cold neutrality;
2. **Viable duty-cycle care (`care_cone_viable`)**: giving stays inside the giver's renewal cone via rest-interleaved periods rather than self-destructive martyrdom;
3. **Non-possessive exit autonomy (`exit_autonomous`)**: the partner survives unilateral exit in `Viability.Kernel`, separating enabling love from captive `Possessive` dependence that looks identical while coupled;
4. **Anti-assimilation coexistence (`plural_coexistence`)**: distinct ontologies and mixed preferences remain viable without forced code imposition;
5. **Self-effacing handoff (`handoff_viable`)**: the carer's zero clinging to own control preserves viability across succession.

`love_four_way_boundary_separation` separates Love cleanly from **Possession**, **Martyrdom**, **Parochialism**, and **Cold Neutrality**.

---

## 3. Five Gaps Exposed by the Vocabulary & Closed in Zero-Axiom Lean 4

| Gap | Exposing Words | Prior Blind Spot | New Zero-Axiom Lean 4 Theorem |
|---|---|---|---|
| **G1 · Irreversible Loss & Re-Anchoring** | Grief vs. Denial vs. Numbness | Treated shocks as transient/recoverable; lacked irreversible bond erasure requiring paid re-anchoring | `grief_vs_denial_vs_numbness_three_way_separation`: Denial bleeds phantom upkeep to 0; Numbness survives narrowly by closing `portOpen := false` and killing `OpenFuture`; Live Grief pays `griefCost` once, re-anchors honestly, and keeps ports open. |
| **G2 · Temporal Window & Horizon** | Courage vs. Cowardice vs. Recklessness; Hope vs. Despair vs. Delusion | Lacked deadline-gated crossing separation and forward-horizon trichotomy from degraded state | `courage_cowardice_recklessness_three_way_separation`, `courage_joins_competing_clocks`, `hope_despair_delusion_three_way_separation`: separates windowed crossing, delayed window crash, unbudgeted reckless breach, and grounded hope vs. self-closing despair vs. facade delusion. |
| **G3 · Bilateral Trust Duality** | Trust / Trustworthiness vs. Over-Audit / Betrayal | Focused on single-sided `ifaceDraw` reduction without bilateral trustworthy-vs.-betrayal orbit split | `trust_audit_duality_three_way_separation`: full audit breaches floor; lowered audit under trustworthiness preserves both floors and opens `trustOpen`; betrayal drains A to 0 and locks `trustOpen := false`. |
| **G4 · Meta-Horizon Anchor vs. Sealing** | Humility / Awe vs. Hubris vs. Servility | Needed explicit 3-way synthesis uniting non-sealing growth with anchor preservation | `humility_awe_vs_hubris_vs_servility_three_way_separation`: joins `sealing_blocks_fiberSplit_extension` (Hubris), `unanchored_extension_wireheads_floor` (Servility), and `open_ontology_universal_non_sealing` + `gap_unsaid` (Humility/Awe). |
| **G5 · Inflow Stewardship & Harmony** | Gratitude / Generosity vs. Entitlement; Harmony vs. Assimilation vs. Alienation | Lacked direct viability-kernel separation between source-replenishing return and pure extraction | `gratitude_vs_entitlement_inflow_separation` + `harmony_vs_assimilation_vs_alienation_separation`: joins `Becoming.Lone.fed` and XOR complementary gain to separate Gratitude from Entitlement, and Harmony (`和`) from Assimilation (`同`) and Alienation (`离`). |

---

## 4. Complete 65-Word Machine-Checked Map

Every word below is registered in [`boundary-calculus-catalog.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/boundary-calculus-catalog.json) and verified against the Lean 4 receipt by [`boundary_audit.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/boundary_audit.py) `--verify-catalog` (`S3` flags whether crossing Firewall 2 requires an explicit human/AI Stratum-3 ethical commitment):

| Axis | EN | ZH | Layer | Op | Polarity | Compiler Verdict | S3 | Lean 4 Anchor |
|---|---|---|---|---|---|---|---|---|
| 1 | Love | 爱 | `concern` | `widenNonPossessive` | live | `admissible` | yes | `BoundaryCalculus.love_four_way_boundary_separation` |
| 1 | Humane Care (Ren) | 仁 | `concern` | `widenNonPossessive` | live | `admissible` | yes | `AffectiveAttractors.empathy_widening_via_standpoint_invariant` |
| 1 | Compassion | 慈悲 / 恻隐 | `concern` | `widenNonPossessive` | live | `admissible` | yes | `AffectiveAttractors.empathy_widening_via_standpoint_invariant` |
| 1 | Kindness | 善意 / 仁厚 | `concern` | `widenNonPossessive` | live | `admissible` | yes | `GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation` |
| 1 | Mercy | 宽宥 / 怜悯 | `concern` | `widenNonPossessive` | live | `admissible` | yes | `GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation` |
| 1 | Solidarity | 同舟共济 / 团结 | `concern` | `widenNonPossessive` | live | `admissible` | yes | `GenerativeViability.solo_carer_deficit_impossibility_and_coalition_rescue` |
| 1 | Self-Destructive Martyrdom | 盲目殉道 / 过给自毁 | `reserve` | `widenNonPossessive` | locked | `rejectReserveCone` | no | `GenerativeViability.martyrdom_overgiving_crashes_giver_and_dependent` |
| 1 | Possession | 占有 / 依附控制 | `autonomy` | `annexAssimilate` | locked | `rejectPossessiveCapture` | no | `GenerativeViability.possessive_vs_enabling_coupled_reserve_fiber_split` |
| 1 | Domination / Control | 控制欲 / 宰制 | `autonomy` | `annexAssimilate` | locked | `rejectPossessiveCapture` | no | `GenerativeViability.indispensability_trap_vs_self_effacing_handoff` |
| 1 | Assimilation (Tong) | 同化 / 强行定义 | `autonomy` | `annexAssimilate` | locked | `rejectPossessiveCapture` | no | `BoundaryCalculus.harmony_vs_assimilation_vs_alienation_separation` |
| 1 | Greed / Craving Ratchet | 贪婪 / 贪欲棘轮 | `reserve` | `annexAssimilate` | locked | `rejectReserveCone` | no | `CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation` |
| 1 | Exploitation / Predation | 掠夺 / 压榨 | `overlap` | `annexAssimilate` | locked | `rejectReserveCone` | no | `GenerativeViability.unguarded_field_predator_drain_wall` |
| 1 | Addiction / Proxy Capture | 成瘾 / 代理锁死 | `observation` | `annexAssimilate` | locked | `rejectPortSealed` | no | `AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss` |
| 2 | Protective Fear / Pause (Zhi) | 警觉 / 畏 / 止 | `reserve` | `contractProtect` | live | `admissible` | no | `AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes` |
| 2 | Pain Alarm | 痛感 | `reserve` | `contractProtect` | live | `admissible` | no | `AffectiveAttractors.affective_competing_clocks_exact_iff` |
| 2 | Protective Disgust | 厌恶 / 避害排异 | `reserve` | `contractProtect` | live | `admissible` | no | `AffectiveAttractors.affective_mode_bank_sweet_spot` |
| 2 | Sufficiency / Contentment | 知足 / 够 | `reserve` | `contractProtect` | live | `admissible` | no | `CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation` |
| 2 | Self-Restraint / Temperance | 克制 / 节制 | `reserve` | `contractProtect` | live | `admissible` | no | `CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation` |
| 2 | Patience | 忍耐 / 静待 | `reserve` | `contractProtect` | live | `admissible` | no | `AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes` |
| 2 | Panic Spiral / Trauma Freeze | 恐慌 / 创伤冻结 | `observation` | `sealPort` | locked | `rejectPortSealed` | no | `AffectiveAttractors.affective_competing_clocks_exact_iff` |
| 2 | Toxic Shame | 毒羞耻 / 闭口拒谏 | `observation` | `sealPort` | locked | `rejectPortSealed` | no | `AffectiveAttractors.guilt_vs_toxic_shame_exact_separation` |
| 2 | Sealed Paranoia | 疑心生暗鬼 / 偏执封闭 | `observation` | `sealPort` | locked | `rejectPortSealed` | no | `CognitiveAttractors.paranoia_vs_open_inquiry_three_way_separation` |
| 2 | Parochialism / Tribalism | 偏狭 / 部落主义 | `concern` | `sealPort` | locked | `rejectHubrisSealing` | yes | `AffectiveAttractors.parochial_empathy_lacks_unrestricted` |
| 2 | Apathy / Cold Neutrality | 冷漠 / 虚无抽离 | `concern` | `sealPort` | locked | `rejectPortSealed` | yes | `AffectiveAttractors.cold_neutrality_lacks_care` |
| 2 | Hypocrisy / Facade Sycophancy | 虚伪 / 表面绿灯 | `observation` | `sealPort` | locked | `rejectPortSealed` | no | `BoundaryCalculus.reserve_only_checker_blind_to_higher_order_collapse` |
| 2 | Alienation (Li) | 疏离 / 孤绝 | `concern` | `sealPort` | locked | `rejectReserveCone` | no | `BoundaryCalculus.harmony_vs_assimilation_vs_alienation_separation` |
| 3 | Respect | 尊重 / 敬 | `autonomy` | `holdMembrane` | live | `admissible` | yes | `GenerativeViability.openInterface_preserves_internal_autonomy` |
| 3 | Propriety / Boundary Sense (Li) | 礼 / 边界感 | `overlap` | `holdMembrane` | live | `admissible` | no | `GenerativeViability.openInterface_preserves_internal_autonomy` |
| 3 | Bounded Anger / Zhige Deterrence | 止戈 / 有度义愤 | `overlap` | `holdMembrane` | live | `admissible` | no | `OverlappingBoundaries.stopping_conflict_three_way_separation_l1` |
| 3 | Integrity / Non-Amnesia | 忠 / 诚信守锚 | `autonomy` | `holdMembrane` | live | `admissible` | no | `OpenConcern.anchored_concernHandoff_rejects_amnesia` |
| 3 | Justice / Symmetric Gate | 公义 / 对称守界 | `overlap` | `holdMembrane` | live | `admissible` | yes | `GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation` |
| 3 | Vengeance / Grim Trigger | 怨恨 / 报复螺旋 | `overlap` | `holdMembrane` | locked | `rejectWindowMissed` | no | `OverlappingBoundaries.stopping_conflict_three_way_separation_l1` |
| 3 | Malicious Envy / Sabotage | 恶意嫉妒 / 内卷拆台 | `overlap` | `holdMembrane` | locked | `rejectReserveCone` | no | `CognitiveAttractors.emulation_vs_malicious_envy_three_way_separation` |
| 3 | Trust | 信任 | `overlap` | `trustDuality` | live | `admissible` | no | `BoundaryCalculus.trust_audit_duality_three_way_separation` |
| 3 | Trustworthiness | 守信 / 信 | `overlap` | `trustDuality` | live | `admissible` | no | `BoundaryCalculus.trust_audit_duality_three_way_separation` |
| 3 | Excessive Audit / Distrust Lock | 过度防备 / 全程死审 | `overlap` | `trustDuality` | locked | `rejectReserveCone` | no | `BoundaryCalculus.trust_audit_duality_three_way_separation` |
| 3 | Betrayal | 背叛 / 辜负 | `overlap` | `trustDuality` | locked | `rejectPartnerBetrayal` | no | `BoundaryCalculus.trust_audit_duality_three_way_separation` |
| 4 | Forgiveness | 宽恕 | `overlap` | `reopenRepair` | live | `admissible` | yes | `OverlappingBoundaries.stopping_conflict_three_way_separation_l1` |
| 4 | Reconciliation | 和解 | `overlap` | `reopenRepair` | live | `admissible` | yes | `OverlappingBoundaries.stopping_conflict_three_way_separation_l1` |
| 4 | Live Guilt / Repentance | 愧疚 / 忏悔改过 | `observation` | `reopenRepair` | live | `admissible` | no | `AffectiveAttractors.guilt_vs_toxic_shame_exact_separation` |
| 4 | Open Clarifying Inquiry | 反求澄清 / 恕 | `observation` | `reopenRepair` | live | `admissible` | no | `CognitiveAttractors.paranoia_vs_open_inquiry_three_way_separation` |
| 4 | Letting Go / Self-Effacing Handoff | 放手 / 退位交接 | `autonomy` | `releaseHandoff` | live | `admissible` | yes | `GenerativeViability.indispensability_trap_vs_self_effacing_handoff` |
| 4 | Enabling Autonomy | 成全 | `autonomy` | `releaseHandoff` | live | `admissible` | yes | `GenerativeViability.possessive_vs_enabling_coupled_reserve_fiber_split` |
| 4 | Freedom / Open Future | 自由 | `autonomy` | `releaseHandoff` | live | `admissible` | no | `BoundaryCalculus.wholeness_is_non_sealing_openness` |
| 4 | Indispensability Clinging | 自我不可或缺执念 | `autonomy` | `releaseHandoff` | locked | `rejectPossessiveCapture` | no | `GenerativeViability.indispensability_trap_vs_self_effacing_handoff` |
| 5 | Live Grief / Mourning | 哀悼 / 活悲伤 | `metaHorizon` | `reanchorLoss` | live | `admissible` | no | `BoundaryCalculus.grief_vs_denial_vs_numbness_three_way_separation` |
| 5 | Denial | 否认 | `metaHorizon` | `reanchorLoss` | locked | `rejectReserveCone` | no | `BoundaryCalculus.grief_vs_denial_vs_numbness_three_way_separation` |
| 5 | Emotional Numbness | 麻木 / 情感解离 | `observation` | `reanchorLoss` | locked | `rejectPortSealed` | no | `BoundaryCalculus.grief_vs_denial_vs_numbness_three_way_separation` |
| 5 | Courage | 勇气 | `metaHorizon` | `windowedCross` | live | `admissible` | no | `BoundaryCalculus.courage_cowardice_recklessness_three_way_separation` |
| 5 | Cowardice / Window Delay | 懦弱 / 拖延误窗 | `metaHorizon` | `windowedCross` | locked | `rejectWindowMissed` | no | `BoundaryCalculus.courage_cowardice_recklessness_three_way_separation` |
| 5 | Recklessness | 鲁莽 / 盲冲 | `reserve` | `windowedCross` | locked | `rejectReserveCone` | no | `BoundaryCalculus.courage_cowardice_recklessness_three_way_separation` |
| 5 | Grounded Hope | 希望 | `metaHorizon` | `windowedCross` | live | `admissible` | no | `BoundaryCalculus.hope_despair_delusion_three_way_separation` |
| 5 | Despair | 绝望 | `metaHorizon` | `windowedCross` | locked | `rejectWindowMissed` | no | `BoundaryCalculus.hope_despair_delusion_three_way_separation` |
| 5 | Wishful Delusion | 幻想 / 自欺绿灯 | `observation` | `windowedCross` | locked | `rejectPortSealed` | no | `BoundaryCalculus.hope_despair_delusion_three_way_separation` |
| 6 | Humility | 谦卑 | `metaHorizon` | `metaNonSeal` | live | `admissible` | no | `BoundaryCalculus.humility_awe_vs_hubris_vs_servility_three_way_separation` |
| 6 | Awe | 敬畏 | `metaHorizon` | `metaNonSeal` | live | `admissible` | no | `BoundaryCalculus.humility_awe_vs_hubris_vs_servility_three_way_separation` |
| 6 | Curiosity / Play | 好奇 / 探索 / 玩耍 | `observation` | `metaNonSeal` | live | `admissible` | no | `BoundaryCalculus.wholeness_is_non_sealing_openness` |
| 6 | Harmony (He) / Emulation | 和 / 见贤思齐 | `overlap` | `metaNonSeal` | live | `admissible` | no | `BoundaryCalculus.harmony_vs_assimilation_vs_alienation_separation` |
| 6 | Hubris / Ontological Sealing | 狂妄 / 自封终极地图 | `metaHorizon` | `metaNonSeal` | locked | `rejectHubrisSealing` | no | `BoundaryCalculus.humility_awe_vs_hubris_vs_servility_three_way_separation` |
| 6 | Servility / Anchor Surrender | 盲从 / 奴性弃锚 | `metaHorizon` | `metaNonSeal` | locked | `rejectServileWirehead` | no | `BoundaryCalculus.humility_awe_vs_hubris_vs_servility_three_way_separation` |
| 6 | Gratitude / Inflow Stewardship | 感恩 / 饮水思源 | `metaHorizon` | `acknowledgeInflow` | live | `admissible` | yes | `BoundaryCalculus.gratitude_vs_entitlement_inflow_separation` |
| 6 | Generosity | 慷慨 / 开源回流 | `concern` | `acknowledgeInflow` | live | `admissible` | yes | `BoundaryCalculus.gratitude_vs_entitlement_inflow_separation` |
| 6 | Entitlement / Source Exhaustion | 忘恩 / 理所当然透支 | `metaHorizon` | `acknowledgeInflow` | locked | `rejectSourceExhausted` | no | `BoundaryCalculus.gratitude_vs_entitlement_inflow_separation` |
| 6 | Empirical Humility (Firewall 1) | 道可道非常道（经验谦卑） | `observation` | `metaNonSeal` | live | `admissible` | no | `BoundaryCalculus.boundary_calculus_firewall1_finite_calm_never_certifies` |
| 6 | Shengsheng Ethical Offer (Firewall 2) | 生生（开放伦理抉择） | `concern` | `widenNonPossessive` | live | `rejectFirewall2Smuggling` | yes | `BoundaryCalculus.boundary_calculus_firewall2_dynamics_never_entail_care` |

---

## 5. Why Mapping Every Boundary Grounds the Compiled Checker Suite

Why is it insufficient for a compiler/checker to verify only substrate reserve arithmetic (`floor + actionCost + auditCost ≤ reserve`)?

1. **`checkBoundaryContract_admissible_iff`:** Proves exact soundness and completeness of the 9-condition pure-ADT contract (`checkBoundaryContract` in Lean, mirrored 1-to-1 in [`boundary_audit.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/boundary-calculus/boundary_audit.py)), covering reserve cone, temporal window, non-possessive exit, open port, partner-side trust fidelity, non-sealing growth, substrate anchor integrity, external source sustainability, and Firewall 2 anti-smuggling.
2. **`reserve_only_checker_blind_to_higher_order_collapse`:** Proves via `Becoming.Kernel.Modal.agree_refutes_closed_cert` that **any certificate closed under reserve-only equivalence (`ReserveOnlyAgree`) cannot separate healthy systems from higher-order or cognitive/psychological collapse** (captivity, emotional numbness, hubris sealing, servile wireheading, partner betrayal, or normative smuggling). Mapping the whole boundary structure is what allows the compiled checker suite to emit sharp, specific structural rejections rather than green-dashboard false passes.

---

## 6. Firewalls & Non-Sealing Wholeness

1. **Firewall 1 (Rule 2):** Finite clean runs never certify eternal premise satisfaction (`boundary_calculus_firewall1_finite_calm_never_certifies`; `boundary_audit.py` locks `NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Firewall 2 (`not_entails`):** Structural dynamics never entail unrestricted normative care (`boundary_calculus_firewall2_dynamics_never_entail_care`).
3. **Non-Sealing Wholeness (`wholeness_is_non_sealing_openness`):** Joining `open_ontology_universal_non_sealing`, `open_concern_universal_non_sealing`, and `gap_unsaid` proves formally that completion ("圆满") is **non-sealing openness**, never a closed final dictionary.
