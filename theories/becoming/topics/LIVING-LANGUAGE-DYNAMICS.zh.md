# 活语言动力学：`如` 之松弛类比、历时漂移与无裁定共词（`支柱二` · `Row LD1`）

[首页](../../../README.zh.md) · [English](LIVING-LANGUAGE-DYNAMICS.md) · [内生建模与语言 `WM1–WM2`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [文之全图 `DAOLI-WEN`](../daoli/DAOLI-WEN-FULL-MAP.zh.md) · [`THEWAY`](../../../THEWAY.md)

*2026 年 12 月 7 日（任务行 `LD1`，锚定于 [Ren 12 月 7 日关于活语言前沿的指示](../../../sources/15-codex-theory-conversations/2026-12-07-ld1-living-language-dynamics-and-ru.md) 与 [`2026-12-05`「依然未知：`如`」底本](../../../sources/15-codex-theory-conversations/2026-12-05-no-dead-characters-still-unknown.md)）。每条论断均严格区分形式证成（`理 ⊢`）、经验对照界限（`用 ▷`）、有限日志不可判定界（`验 ⊭`）、律义隔离界（`独 ⊭`）与开放前沿（`unmapped_yet`）。*

> **为何保留 `如` 的开放性而不强行并入 `K_4`：**
> `daoli-glyph-dag.json` 长期把 `如` 保留为 `unmapped_yet`，并非遗漏。`如` 是“尚未锁定为精确 `K_4` 商同余的松弛类比态射（`LaxAnalogy`）”。若把仍处于试探与反例打磨中的前沿强行闭合进等价类，就会制造隐性 `FiberSplit`，一举摧毁语言生成新概念与自我纠偏的能力。

---

## 一、主包与旁支全景：`LivingLanguageDynamics`（`0` 公理 `Init` · `43` 条定理）

包入口见 [`LivingLanguageDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics.lean)（`4` 模块 / `43` 定理 / `47` 定义 / `15` 类型 / `105` 手写声明 / `450` 内核常量，全线 `allowed_axioms: []`，`import Init` + `Becoming.Kernel.*`）。

| 支路 | 核心对象与命题（`理 ⊢`） | 关键墙面与不可判定界（`验 ⊭` / `独 ⊭`） | 形式文件 |
|---|---|---|---|
| **主包 `OpenAnalogyRu`：`如` 的四面开放态射** | 1. **如同 (`LaxAnalogy`)**：全域三分 `verified / openFrontier / diverged`，仅在 `verified` 上承接 `VSimulation` 与 `Modal.Gfp` 存续转移（`verified_analogy_transfers_gfp`）。<br>2. **例如 (`WitnessAnchor`)**：具体实例锚定；反例触发迁出至 `diverged` 且秩严格受界并在步数内稳定（`analogy_refinement_stabilizes_within_rank`）。<br>3. **如果 / 假如 (`CounterfactualBranch`)**：`actual ∧ assume → branchLaw` 隔离假定分支，绝不改写实际分支（`counterfactual_preserves_actual_isolation`）。<br>4. **如何 (`RuPath`)**：构造性可达路径见证，静态身份/命名不能判定可达性（`entity_naming_does_not_decide_pathQuery`）。 | 1. **强制 `K_4` 闭合墙**：将 `verified` 与 `openFrontier` 失败态强行压同（`ForcedK4Agree`）必证伪任何健全完备证书（`forced_k4_closure_breaks_transfer`、`analogy_forced_k4_refutes_sound_cert`）。<br>2. **单层全覆盖对角墙**：`analogy_closure_diagonal_obstruction`（源自 `Diagonal.gap_unsaid`）。<br>3. **`验 ⊭`**：`finite_liru_never_certifies_total_analogy`。<br>4. **`独 ⊭`**：`ru_analogy_dynamics_not_entails_normative`。 | [`OpenAnalogyRu.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/OpenAnalogyRu.lean) |
| **旁支一 `DiachronicDrift`：习语压缩与可逆解冻门** | 1. **时变多义 (`DiachronicLexicon`)**：刻画 `SlotDisjointAt t ↔ LosslessAt t`（`slotDisjointAt_iff_losslessAt`）。<br>2. **习惯化压缩优势**：高频场景下组块化严格降低 `ifaceDraw`（`chunking_strictly_lowers_ifaceDraw`、`compositional_over_reserve_vs_chunked_viable`）。<br>3. **可逆解冻门 (`ReversibleChunk`)**：`revChunkStep` 在 `epoch < tShift` 维持低消耗 `1`，世界漂移触发前提失效解冻后永久守住 `floor = 2 ≤ reserve`（`reversible_chunk_survives_shift`）。 | 1. **半透明语境合并相变**（`左右` 类两义共享表层词元）：`t = 0` 因语境隔离尚满足 `t0_slotDisjoint_holds`，`t = 1` 语境并合即击穿（`t1_drift_refutes_closed_cert`）。<br>2. **不可逆断代耗竭 (`T2`)**：`irreversible_chunk_drains_after_shift` 储备归 `0`。<br>3. **解冻审计开销墙**：当检查代价 `checkDraw = 4` 超出存续裕度时，可逆组块亦击穿底线（`unfreeze_overhead_wall`）。 | [`DiachronicDrift.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/DiachronicDrift.lean) |
| **旁支二 `CoLexicalization`：无裁定两层共词演化** | 1. **反变锚定 (`AnchorStep`)**：保持既有 `ExactSummary` 纤维分化不倒退（`anchorStep_preserves_exactSummary`）。<br>2. **三态分离与对称反例分叉**：无中央仲裁者即可由冲突预测见证直接触发 `forceSplitBy`（`counterexample_split_is_arbiter_free`），消除词义碰撞同时保持锚定（`forced_splitBy_eliminates_collision_and_preserves_anchor`），使叠加词表在漂移下长期存续（`anchored_overlay_splitBy_viable`）。 | 1. **冻结失明墙 (`Wall 1`)**：`frozen_lexicon_suffocates_under_shift`。<br>2. **无锚自由漂移墙 (`Wall 2`)**：`unanchored_drift_breaks_alignment_and_drains`。<br>3. **竞争时钟截断墙**：反例传播延迟 `delay ≥ reserve` 时先耗竭归零（`delayed_counterexample_breaches_horizon`）。<br>4. **`验 ⊭` & `独 ⊭`**：`colex_finite_agreement_never_certifies_alignment`、`colex_dynamics_not_entails_normative_unity`。 | [`CoLexicalization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/CoLexicalization.lean) |

---

## 二、邻近任务行严格边界划分（零重叠）

- **`WM1` / `WM2`（已落地，[`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)）：** 负责神经网络叠加、双时间尺度可塑性及跨主体异构共词（`WorldModelLanguage.CoLanguage`）。
- **`WM3`（`LanguageEmergenceGrounding`）：** 负责 `EX8_H2` `daoli-wasm` 运行时接地、离散组合信息瓶颈与多代语料自衰再生。
- **`ISW1`（`RoleSymmetricLanguage`）与 `NCD2`（`NeuroBoundaryBridges`）：** 分别负责角色对称言行一致墙，以及生物神经边界桥接 `NS-08 / NS-09 / NS-10`。
- **`PRC11`（运行时交互式 `OverlayLexicon`）：** 负责 Python 语义编译器中的增量词表覆盖层工程实现；本任务行 `LD1` 专门补齐此前 100% 空白的 **`如` 四面开放形式语义 + 历时组块漂移与可逆解冻 + 无裁定多轮反例分叉** 三条 Lean 4 构造性定理主脉。

---

## 三、诚实限制与未映射边界（规则二）

1. **非历史语料实证证明：** 本文档与 `LivingLanguageDynamics` 刻画的是离散抽象状态空间中的必然分隔与存续充要条件，并不构成本地汉语历时语料库或人类对话日志上的统计实证检验；真实语义漂移参数标定仍属待验经验边界。
2. **保留 `如` 的开放语义：`daoli-glyph-dag.json` 中的 `"unmapped_yet": "如"` 在本包中保持原状，未被强行纳入封闭 `K_4` 商图谱**——反而在形式化定理层面证明了“为何 `如` 必须以开放四面原语（`如同 / 例如 / 如果 / 如何`）独立留白”。
3. **`验 ⊭` 与 `独 ⊭` 绝不偷渡：** 有限步通过篡改检测（`11/11` 正反对照全过）与有限回合共词一致，永不蕴涵跨无限长时的零混叠保证，也永不蕴涵伦理规范与价值立向（[`THEWAY.md`](../../../THEWAY.md)）。
