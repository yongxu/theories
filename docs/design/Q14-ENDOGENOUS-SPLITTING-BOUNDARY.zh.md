# `Q14` 边界：群体生存放大 ≠ 新区分的内生起源

2026-12-25。对应 [NOT-MERGED-2026-12-24.zh.md](wen-unification/NOT-MERGED-2026-12-24.zh.md) 第五节留下的空缺，以及 [EndogenousSplittingBoundary.lean](../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean)。

## 一、这份证明回答了什么，没回答什么

**原问（`Q14`）：** 没有人提示，也没有预先写好「答案不同就分开」的规则，一个系统会不会自己长出新的区分？

在 `q14-unprompted-splitting-v1` 里，九道门槛过了，但原问没答上：规则本身是我们写进去的，学习者还能重来，伤害也有可靠标记；而「碰一次伤害就结束」那一组里，**80 个学习者没有一个在活着时认清自己的世界**。

这篇形式化**没有关闭 `Q14` 的正面问题**（新的区分究竟怎么从原本没有它的地方生出来）。它只把两条经常混在一起的界线画死：

1. **单次生命里的致命首次伤害**（`singleLifeIrreversibleNoSplit`）：如果两个世界在第一个产生伤害的动作之前观测完全一样，且首次伤害会终结运行，那么**任何**有限自适应策略——只要没有外部重置或群体多副本——都不可能既在两个世界里都活着，又产生不同的观测记录。这给出 `0/80` 的结构性必然，与给多少步无关。
2. **群体选择放大需要什么**（`populationSelectionSeparatesIff`）：在纯乘法世代繁衍里，不写「答案不同就分开」，也不贴伤害标签，一个「能区分」的变体想要在**任意**基线初始领先下最终反超并放大，**当且仅当**它本来就在初始或可达变异支集（support）里，而且生存率严格高于未区分的基线。
3. **仅靠选择长不出新区分**（`noOriginOutsideSupport`）：任何保支集的选择步（把数量为 0 的变体保持为 0，涵盖任意随时间变化的乘法生存率、淘汰与阈值筛选），以及只在该支集内停留的变异算子（`boundedVariationPlusSelectionNoOrigin`），都**不可能**把原本在支集里全被合并的一对状态分开。支集外永远是 0；存活下来的变体照旧面对同样的 `FiberSplit`。

## 二、每条定理借了哪些前提

| 定理 | 关键前提 | 复用了什么 |
|---|---|---|
| `singleLifeIrreversibleNoSplit` | 确定性单生命转移；关系 `R` 保证观测相同；每个动作要么保持 `R`，要么至少让一边触发 `harm`；`harm s → ¬ alive s` | `DistinctionGenesis.AdaptivePolicy` / `runObsTrace` / `runFinalState`、`FiniteLog.PrefixSplit` / `SoundAlarm` / `ExactPrefixCert` |
| `populationSelectionSeparatesIff` | 纯整数乘法繁衍 `popCount init surv t v = init v * surv v ^ t`；`hSupp` 给出可达支集；`AmplifiesOver` 要求能从基线的**任意**正初始数量 `M` 反超（排除同生存率下靠起步多的假放大） | 另配 `lineagePopulationSelectionSeparatesIff` 接通 `Lineage.run` / `Lineage.runIff`，以及 `relativeRatioGrowsIff` 给出正基线生存率下的交叉相乘比值增长 |
| `noOriginOutsideSupport` | 每一轮选择满足 `SupportPreserving`（`pop v = 0 → sel pop v = 0`）；输出值类型具可判定相等；初始群体在 `Supp` 外数量为 0；`Supp` 内每个变体都合并 `(s₁, s₂)` | `Observation.Closed` / `FiberSplit` / `fiberSplitRefutesReadsOff`；另配 `propSelectionNoOrigin` 处理命题级非扩张选择 |

## 三、双侧非空见证（前提可同时满足，且收不掉）

| 见证 | 说明什么 |
|---|---|
| `fatalFirstHarmWitness` | 单生命致命首次伤害前提可满足（`.stop` 在两边都活着），但任何策略都无法既活在两边又区分它们；一旦去掉致命性（`resetStep`），一步动作就能既活在两边又得到不同记录 |
| `populationWithSplitterAmplifiesWitness` | `.splitter` 起步只有 1，`.blind` 起步有 10，但生存率 `2 > 1`，第 4 代 `16 > 10` 完成反超，不需要任何内置分裂规则 |
| `populationWithoutSplitterStaysBlindWitness` | 支集里只有 `.blind` 时，无论每一代给 `.splitter` 多高的生存率，`.splitter` 的数量永远是 0，所有存活者照旧混淆 `w0` 与 `w1` |
| `equalSurvivalNoAmplificationWitness` | `.splitter` 在支集里，但生存率等于基线（`1 = 1`）时，同样无法放大（两个必要条件缺一不可） |
| `lineageVariationThenSelectionWitness` | 经过一次变异冲击把 `.splitter` 送入 `Lineage.run` 可达支集后，再由纯粹的生存率差异完成放大 |

## 四、没有做到的事与诚实边界

- **没有关闭 `Q14` 正半边。** 本文把「选择/放大」和「新变异/新区分的起源」严格切开，说明了为什么光靠生存选择不可能凭空造出支集外的新区分，但**没有**解释支集本身为什么能长出此前不在其中的新区分。
- **不把生存率等同于「认清了世界」。** `populationSelectionSeparatesIff` 对任意谓词 `Sep` 都成立：碰巧生存率更高但不区分世界的变体一样会被放大。选择只看 `surv`，不看 `Sep`。
- **不替代现实检验。** 以上全部是有限或代数结构模型里的证明，没有涉及真实学习器或大模型的经验行为。
