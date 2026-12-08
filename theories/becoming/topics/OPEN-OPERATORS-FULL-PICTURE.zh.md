# 开放算子全景集成：四大启发定理、视角切换与终四候选（`支柱二 × 文之全图` · `LD1 → LD2 → LD3`）

[首页](../../../README.zh.md) · [English](OPEN-OPERATORS-FULL-PICTURE.md) · [活语言动力学 `LD1`](LIVING-LANGUAGE-DYNAMICS.zh.md) · [内生建模与语言 `WM1–WM2`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) · [语言涌现与再生 `WM3`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [文之全图 `DAOLI-WEN`](../daoli/DAOLI-WEN-FULL-MAP.zh.md) · [`THEWAY`](../../../THEWAY.md)

*2026 年 12 月 7 日（任务行 `LD3`，锚定于 [Ren 12 月 7 日把四大启发与关联汉字收入 Full Picture 的指示](../../../sources/15-codex-theory-conversations/2026-12-07-ld3-open-operators-full-picture.md)）。每条论断均标明其认识论位置（`理 ⊢`、`用 ▷`、`验 ⊭`、`独 ⊭` 或 `unmapped_yet`）。*

> **从「一个未知字 `如`」长出的完整认知–物理–社会算子链：**
> [`LIVING-LANGUAGE-DYNAMICS`](LIVING-LANGUAGE-DYNAMICS.zh.md)（`LD1`，43 条 `0`-公理定理）首先守住 **`如`** 的开放四面；随后 **`LD2`**（`DiscoveryAndPhaseOperators`，48 条 `0`-公理定理，队列合流中）接通 **路线 A（`疑·试·竟·虽/却`）× 路线 B（`未·待·渐·顿·兆·迹`）**；本包 **`LD3`**（[`LivingLanguageDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics.lean)，`4` 模块 / `39` 条定理 / `24` 定义 / `8` 类型 / `0` 公理 `[]`）则把耦合后浮现的 **4 条实质启发** 升格为普适定理，补全 **视角切换簇（`我/己·汝/你·他/彼·主/客`）** 与账面最后 4 个候选字 **（`礼·忍·刚·庸`）**，正式挂接至「文之全图（`DAOLI-WEN-FULL-MAP`）」五维坐标系。

---

## 一、`LD3` 形式化核心模块（`0` 公理 `Init` · `39` 条定理）

| 模块 | 覆盖内容与核心定理（`理 ⊢`） | 不可推边界与墙面（`验 ⊭` / `独 ⊭`） | 形式文件 |
|---|---|---|---|
| **1. 四大启发普适化 (`FourInsightsGeneral`)** | 1. **启发一 (`兆 ↔ 疑`)**：`precursor_implies_coarse_doubt`、`flattening_doubt_blinds_precursor`（任意因子化抹平 `flat` 均被证伪）、`residual_channel_restores_precursor_separation`。<br>2. **启发二 (表面全同 / 历史不等价)**：`future_accuracy_blind_to_scar_bifurcation` 与 `scar_strictly_lowers_secondary_threshold`（任意 `1 ≤ scar ≤ baseResilience` 下次级耐受阈严格下降）。<br>3. **启发三 (竞争时钟双边精确充要条件)**：`competing_clocks_exact_threshold`（`ltBool (warnLoad + (waitDelay + probeTime)) (warnLoad + leadSteps) = true ↔ waitDelay + probeTime < leadSteps`）及安全/崩塌双边推论。<br>4. **启发四 (双开放柱 `如 × 未`)**：`closing_either_ru_or_wei_refutes_soundness` 与 `double_open_ru_wei_preserves_soundness`。 | `four_insights_finite_prefix_undecided`（`验 ⊭`）、`four_insights_not_entails_normative`（`独 ⊭` via `ParamIndep.cannot_entail_dep`）。 | [`FourInsightsGeneral.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/FourInsightsGeneral.lean) |
| **2. 视角切换簇 (`PerspectiveShift`: `我/己 · 汝/你 · 他/彼 · 主/客`)** | 1. **`我/己` 对 `他/彼` 之盲**：仅靠自观无法分辨他者伤痕（`self_only_readout_blind_to_thirdParty_scar`）。<br>2. **`汝/你` 独立他证**：对话他方报告打破单视角混叠（`dialogue_counterpart_exposes_self_blindspot`）。<br>3. **`主/客` 可撤回委托 vs 不可撤回捕获**：`revocable_delegation_preserves_principal_horizon` 永久守住 `2 ≤ selfReserve ∧ thirdPartyScar = 0`；`asymmetric_scar_dumping_fails_role_swap` 揭穿 `我 ↔ 他` 转嫁不对称。 | `irrevocable_capture_drains_principal_and_scars_thirdParty`、`perspective_finite_harmony_never_certifies_no_external_scar`（`验 ⊭`）、`perspective_dynamics_not_entails_normative`（`独 ⊭`）。 | [`PerspectiveShift.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/PerspectiveShift.lean) |
| **3. 终四智慧候选字 (`WisdomCandidates`: `礼 · 忍 · 刚 · 庸`)** | 1. **`礼`**：互让协议永久保通（`li_mutual_yield_preserves_corridor`），单边越界必溃（`li_unilateral_overreach_collapses_corridor`）。<br>2. **`忍` vs `刚`**：零裕度刚折在脉冲超限即留伤（`gang_zero_yield_snaps_above_rigid_cap`），而正弹性窗 `忍` 无伤吸收脉冲并长期恢复（`ren_elastic_window_absorbs_transient_overload`）。<br>3. **`庸`**：守中步履永留存续带 `[1, 3]`（`yong_moderate_step_stays_in_band_forever`）。 | 超限破忍墙（`ren_overload_beyond_slack_collapses`）、极端过冲墙（`extreme_step_overshoots_band_wall`）、`wisdom_candidates_finite_calm_never_certifies_eternal_margin`（`验 ⊭`）、`wisdom_candidates_dynamics_not_entails_normative`（`独 ⊭`）。 | [`WisdomCandidates.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/living-language-dynamics/LivingLanguageDynamics/WisdomCandidates.lean) |

---

## 二、Full Picture 全局落位图（接入 [`DAOLI-WEN-FULL-MAP`](../daoli/DAOLI-WEN-FULL-MAP.zh.md) 五维框架）

| 文之全图维区 | 新接入汉字簇 | 所属任务行与 0-公理定理核 | 在全图中的不可替代职能 |
|---|---|---|---|
| **① `形` · 构造、尺度与留白** | **`如`**（`如同 / 例如 / 如果 / 如何`）、**`忍 / 刚 / 庸`** | `LD1`（`OpenAnalogyRu`）+ `LD3`（`WisdomCandidates`） | 保留未闭合 `LaxAnalogy` 态射；刻画弹性缓冲（`忍`）vs 脆折（`刚`）与稳态区间（`庸`）。 |
| **② `动` · 演化、相变与时间箭头** | **`未 / 尚 · 待 · 渐 · 顿 · 兆 · 迹`** | `LD2`（`PhaseArrow`、`CoupledEngine`）+ `LD3`（`FourInsightsGeneral`） | 从静态步进升级为“阈下缓积 → 早期前兆 → 竞争时钟干预 → 骤翻或带伤恢复”的完整时间箭头。 |
| **③ `关` · 多视角、共词与礼序** | **`我/己 · 汝/你 · 他/彼 · 主/客 · 礼`** | `LD1`（`DiachronicDrift`、`CoLexicalization`）+ `LD3`（`PerspectiveShift`、`WisdomCandidates`） | 补齐第一人称盲区、对话他证、第三方承伤与可撤回委托，并与 `ISW1` / `WM2` 共词桥自然对接。 |
| **④ `限` · 悬疑、反例与两道壁** | **`疑 · 试 · 竟 · 虽 / 却`** + 全系 `验 ⊭ / 独 ⊭` | `LD2`（`DiscoveryLoop`）+ `LD3`（`FourInsightsGeneral`） | 确立 **`兆 ↔ 疑`** 对偶防盲原理、`如 × 未` 双开放柱，防止任何局部绿灯偷渡为永恒定论或规范伦理。 |
| **⑤ `用` · 实践桥面与诚实边界** | 经验对应待独立对照（`用 ▷`） | [diachronic ledger & topics](LIVING-LANGUAGE-DYNAMICS.zh.md) | 保持 [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) `"unmapped_yet": "如"` 原状不变；`礼/忍/刚/庸` 已全部升级同步为 `PROVED_REPO`（[`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) 与 [`DAOLI-WISDOM-LEXICON.zh.md`](../daoli/DAOLI-WISDOM-LEXICON.zh.md)）。 |

---

## 三、诚实限制与未映射边界（规则二）

1. **形式定理 ≠ 历史文献或生物实证证明：** 本包所有命题刻画抽象离散轨迹、视角投影与应力裕度机制，不宣称已完成神经突触弹性、人类历史文本考据或大模型线上日志的经验参数拟合。
2. **保留 `unmapped_yet = "如"` 与严格 `验 ⊭ / 独 ⊭`：** 不强行把 `如` 压缩进 `K_4`；有限步检验与全套篡改检测全过永不担保无限时域无崩塌，也不得由 `礼 / 忍 / 刚 / 庸` 的动力学可行性偷渡出规范道德义务（[`THEWAY.md`](../../../THEWAY.md)）。
