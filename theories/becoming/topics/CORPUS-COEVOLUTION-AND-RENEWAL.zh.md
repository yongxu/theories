# 多代「语料 ↔ 模型」共演化：非平稳临界带宽、溯源更新与 `PRC11` 活文接口（支柱二 · `Row WM4`）

[首页](../../../README.zh.md) · [English](CORPUS-COEVOLUTION-AND-RENEWAL.md) · [内生建模 `WM1`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) · [语言涌现与更新 `WM3`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.zh.md) · [见道总图](CANONICAL-MAP.zh.md) · [形式核](../KERNEL.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [术语对照](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md)

*2026 年 12 月 7 日（看板行 `WM4`，锚定[Ren 12 月 7 日原话](../../../sources/15-codex-theory-conversations/2026-12-07-wm4-corpus-coevolution-and-open-renewal.md)）。承接 [`WM1`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)（`WorldModelLanguage.LanguageToLearning.corpus_only_blind_orbit`），将单代语料盲区继承推进至多代迭代动力学，并与平行姊妹行 [`WM3`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.zh.md)（`LanguageEmergenceGrounding`）互补分工。*

---

## 一、核心问题（$C_{n+1} = \rho\, P_W(n) + (1 - \rho)\, \Phi_n(C_n)$）

当下一代模型反复以“前代模型压缩并再生成的公共语料（`X → X元`）”作为训练底座（`元X → 落 × 贯`），且真实世界本身以速率 $v_W > 0$ 演化时，问题收敛为两问：**需要多大的真实世界残差带宽 $\rho = R/D$ 才能把多代误差锁在存续半径 $\Delta$ 内？以及如何在不放大合成噪声、不触发巴别塔词表通胀的前提下，让系统持续长出新概念？**

**与 [`WM3`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.zh.md) 的正交分工：** `WM3` 的 [`MultiGenCorpusRenewal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean) 证明了离散支撑集湮灭/保持阈值（$\delta \le \gamma$）及跨代叠代档案馆惰性；`WM4`（`CorpusCoevolution`）则刻画四条互补机制：(a) 通分去分母后的有理非平稳追踪临界带宽 $R(\Delta + \varepsilon) \ge D(\varepsilon + v_W)$（含静态 `t = 0` 归档在 $v_W \ge 1$ 下僵化与 $v_W > \Delta$ 击穿纯被动混合），(b) 无标池溯源 `FiberSplit`、无校验惊奇度噪声放大与巴别塔滥造新词触顶墙，(c) 直连 `PRC11` 实时线协议 `daoli.semantic_compiler.interactive.OverlayEntry` 的只读 `OPEN_LOCUS` 隔离桥，以及 (d) 在 50 代边界实验室中诚实保留 `H2`（`1.16` 锐化+截断推高实测临界漂移）与 `H4`（仅靠尾部 `rho = 0.05` 异常路由无法抵消 `95%` 主干锐化）两项 `DEFEATED` 实证发现。

---

## 二、零公理形式内核（`CorpusCoevolution`，`import Init`，`[]` 公理，`68` 条定理）

全部定理位于 [`CorpusCoevolution`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution.lean)，`[]` 零公理、`0` `sorry`、`8/8` 篡改检验通过：

| 模块 | 核心规律（`理 ⊢`，均明示整数前提） | 关键定理 |
|---|---|---|
| [`Threshold.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution/Threshold.lean) | **非平稳临界带宽精确二分：** 通分 $D$ 后得到整数递推 $D \cdot e_{n+1} \le (D - R)e_n + (D - R)\varepsilon + D v_W$。当 $R(\Delta + \varepsilon) \ge D(\varepsilon + v_W)$ 时误差永不越出 $\Delta$；低于该界时，最坏漂移必在 $\Delta + 1$ 代内破锥。静态 `t = 0` 真源累积在 $v_W \ge 1$ 下必僵化溃败；若 $v_W > \Delta$，即使 $R = D$ 的被动混合也无法入锥。 | `tracking_cone_preserved`、`subcritical_drift_breaches_cone`、`static_archive_stagnates_under_drift`、`passive_mixing_unsolvable_wall`、`exactCrit25_stays_viable`、`subcrit20_breaches_within_bound` |
| [`RenewalAndCollapse.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution/RenewalAndCollapse.lean) | **塌缩与世界锚定概念诞生：** $R = 0$ 纯合成闭环致支撑单调收缩且多代 `FiberSplit` 不可逆持久化；把真实反例与合成幻觉混入无标池诱发溯源 `FiberSplit`；带世界回执的反例触发储备内词元诞生，而无校验惊奇度路由会放大噪声加速抽干，滥造新词则触及巴别塔破锥墙。 | `pure_synthetic_support_monotone`、`multi_gen_fiber_split_persists`、`untagged_pool_provenance_split`、`grounded_residual_births_concept`、`unverified_surprise_amplifies_noise_wall`、`babel_overcoinage_breaches_reserve` |
| [`Boundaries.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution/Boundaries.lean) | **`OPEN_LOCUS` 隔离与 `⊭` 边界：** 未验候选词严禁改写 `anchoredS1`（仅 `worldReceipt = true` 可晋升；`normOfferS3` 永保空动力学锚点）；有限代通过日志永不认证无穷代存续（`验 ⊭`）；多代保活动力学对评价参数独立，不蕴含规范立向（`独 ⊭`）。 | `unverified_candidate_stays_isolated`、`norm_offer_never_gains_anchor`、`receipt_verified_promotion_preserves_consistency`、`finite_gen_prefix_undecided`、`coevolution_dynamics_eval_indep` |

---

## 三、预注册 50 代试界场（`用 ▷`）与 `PRC11` 只读桥（`公 ⇄`）

在 [`experiments/corpus-coevolution-lab/`](../../../experiments/corpus-coevolution-lab/RESULTS.md)（`40` 个盲测种子 `70001..70040` × `50` 代，[`FREEZE-SPEC.json`](../../../experiments/corpus-coevolution-lab/FREEZE-SPEC.json) 预注册 SHA-256 冻结，强制 `NEVER_CERTIFIED_BY_FINITE_LOGS`）中，**`3` 项假说获支持（`SUPPORTED`），`2` 项被实证击穿（`DEFEATED`）且原文保留**：

1. **`H1` `SUPPORTED`：** 纯合成替代（`ArmA`，`40/40` 崩塌，平均 `14.45` 代，`TV = 0.9519`，尾部支撑仅 `0.15/8`）与漂移世界中的静态 `t = 0` 归档（`ArmB`，`40/40` 崩塌，平均 `27.475` 代，`TV = 0.3042`）双双溃败。
2. **`H2` `DEFEATED`（名义漂移 vs 实测漂移）：** 亚临界 `{0.01, 0.05, 0.10}` 均 `40/40` 崩塌，`ArmC_uniform_050` 以 `TV = 0.2126` 全部存活（`40/40`），**但 `ArmC_uniform_025` 仍 `40/40` 崩塌（`TV = 0.3821 > 0.30`）**——原因在于 `1.16` 锐化叠加 `M = 120` 有限截断使实际单代漂移大于协议预估的名义 `eps = 0.03`，真实临界点落在 `0.25` 与 `0.50` 之间（直接体现 `验 ⊭`）。
3. **`H3` `SUPPORTED`（无校验惊奇度噪声陷阱）：** 在 `10%` 合成噪声下，只按符号惊奇度放大的 `ArmD1` 比同带宽均匀刷新 `ArmC (0.05)` 显著更早崩塌（平均第 `9.0` vs `15.45` 代，终局储备 `-134.97` vs `-36.28`，滥造伪词 `50.0` vs `0.0`）。
4. **`H4` `DEFEATED`（尾部概念诞生不能替代主干刷新带宽）：** 在严格总带宽 `rho = 0.05` 下，`ArmD2` 依托溯源隔离将伪词降至 `0.0`、成功晋升 `5.0` 个真实异常概念并 `3/3` 通过只读 `PRC11` `OPEN_LOCUS` 线协议检查（`S2 UNMAPPED_YET -> S1 CARRIER` 及阻断 `S3` 偷渡 `E-FW2-SMUGGLE`），**但全局仍因 `95%` 合成主干漂移而 `40/40` 崩塌（`TV = 0.8542`）**。这揭示了一条硬结构律：**概念诞生只解决尾部盲区与噪声放大，主干分布追踪仍独立要求 $\rho_{\text{core}} \ge \rho_{\text{crit}}$。**
5. **`H5` `SUPPORTED`（自破边界墙）：** 当世界回执滞后超过截止窗（`ArmE1`, `lag = 8`, `40/40` 崩塌）或 `40%` 回执被系统性伪造（`ArmE2`, `40/40` 崩塌，`20.125` 个伪词），本地防线均失效（`CONE_UNREFUTABLE_BLIND_SPOT`）。

---

## 四、依然未知（`unmapped_yet`，规则二）

1. 真实开源权重 LLM 在多代非凸梯度微调下的非线性偏差放大机制；
2. 无外部确定性预言机时对隐蔽语义投毒的跨代识别（受限于 `ArmE1` / `ArmE2` 硬壁）；
3. 长周期自然语言真实历时语料上的 `idiom_drift` 实证检验。
