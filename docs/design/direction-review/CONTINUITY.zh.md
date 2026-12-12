# 从一个分叉取回旧结果

[理、验与两道防火墙的旧证明](LI-AND-YAN-2026-12-12.zh.md#sources)　由[两次相同的学习经历怎样形成不同目的](LI-AND-YAN-2026-12-12.zh.md#goal)，追到[逐时变化的名单和一次用完的取证机会](LI-AND-YAN-2026-12-12.zh.md#list)。

[《一张图》](ONE-PICTURE-2026-12-12.zh.md)问，今天的活动怎样改变明天还可能发生的事。复用旧构造时，先找两个眼下看起来相同、往后却要分开判断的情形。若新模型把两者合并了，查明它省掉了哪个条件。

以下是旧 Lean 源码中的模型内结果，实测另标。除[先辨来源还是先改选](#cut-or-act)一节注明的两份源码，旧稿未在这里重编。从仓库根目录可按表中路径取回原文，Lean 文件名省略 `.lean`。

```sh
E=archive/v1-final:experiments
L=$E/integrated-correction/general-framework/generative-basis/lean
B=$L/becoming/Becoming
M=$E/market-generativity
git show "$B/Grammar.lean"
```

## 什么在继续

| 原问题 | 要一起取回的正反情形 | 归档出处 |
|---|---|---|
| 生生要保住什么？ | 给定因果与辨同关系，族中每个成员都能引出一个没有同类前继的新开端，新线又延续到族中。这样的「生生」排除「息」。若一概视为相同，就无生生。同一封闭接力按类满足生生，按同名追踪却不能保全旧形态并持续增添新形态。若每种形态的需求固定且限于同一有限条件集，后一种持续拓宽要求总存量在任意晚仍能超过任意界。愿为谁保留未来另见 [THEWAY](../../../THEWAY.md#zh-original)。 | `$B/Grammar` 的「生生不息」「一之下无生生」，`$B/KeepingWidening` 的 `KindRelay`、`KeepsWidening.passes_every_bound` |
| 还在运行，靠回供还是存量？ | 非空的 n 个成员对供给来源封闭，每个成员逐步消耗其指定的必要条件，收支平衡。若各项存量至多 M，运行满 n(M+1) 步就必有按时间接续的回供环。去掉上界，须保留另一种解释，即某项连续 M+1 步零补给，靠旧存量撑过。 | `$B/WhatLasts` 的 `loop_in_time_within_capacity`、`renew_or_store` |
| 趋稳就能维续吗？ | 市场例在 β = 1/2 时，高低两端各自局部吸引，中间不稳。无冲击时，从规定的高端邻域且存量至少 5 出发可一直守线，从低端邻域出发终会失守。份额归零后，原选择律也不能让它再现。 | `$M/formal/RegimeAttraction` |
| 选择怎样跨载体重建？ | 补给足时载体全换，选择仍可重复。自身活动回供和替代来源给出完全相同的被动记录。切断活动回流，前者从 3 降到 2，后者升到 4。这里阈值固定。另一个选择捕获例中，只读份额则锁定随损失累积而持续，改读损失则第二步转向，第三步份额下降。 | `$M/meta-attractor/RecursiveSelection` 的 `intervention_separates`，`$B/ClosedCapture` 的 `Beyond` |

<a id="cut-or-act"></a>
### 要先认出是什么在维持旧选择，才能改变它吗？

**先认清来源，可能就来不及改变。先改变，又可能从此失去辨认来源的机会。** 上表最后一行的两种来源在平时给出完全相同的记录。一种靠当前活动回供，另一种靠替代来源。现在只看条件值 $q$。它至少为 3 时选甲，否则选乙。假设大家已经决定要退出甲，获准在一轮更新前把 $q$ 直接减一次，额度只有 1。

从 3 开始，立即减到 2 就够了。此后不另行补入，切不切回流都只会看到 $2,1,0,0,\ldots$。若先断开甲的回流一轮，轮末看到 2 或 4 就知道是哪一种来源了。看到 4 的那一方即便再减 1，也仍会选甲。光等一轮，两边都会到 4，连来源都没认出。

**什么时候还有余地两件都做？** 已知 $3\le q\le 8$。立即改选所需的最小削减额度是 $q-2$。先断流一轮，两种来源分别给出 $q-1$ 和 $\min(8,q+1)$。要保证两边都能改选，额度恰须 $\min(8,q+1)-2$。所以起点是 8 时，先辨源也只需同样的额度 6。断流的一轮和它的代价仍要另计。这里仅比较这两种次序，阈值、权限和改选目标都是给定的。

[换线试验](encounter-reference/routing/README.zh.md#notice)里，两种反应要求相反的时机。这里两种来源却有共同可行的动作。回到[人和 AI 共同决定](ROADMAP-2026-12-12.zh.md#act-together)，哪条分歧真的会改变今天的行动？若现在共同做成了，明天谁还查得出当初出了什么问题？

<details>
<summary>用旧稿的实际更新律重放两种次序</summary>

从保有本地归档的仓库根目录运行。2026 年 10 月旧稿的 `escape_budget` 给出立即削减的界。`one_round_closes_budget` 处理等一轮的代价。这次直接用原定义检查两件事。`firstCut` 比较先断流一轮的两个读数，并调用旧的额度判据。其充分性对两个来源都取同一额度，自然数减法最低到零。`afterExit` 说明低于阈值后每一步都一样，所以任意次再切也辨不出来源。仅重编这里用到的旧模块与这两条推论，所列报告只涉及 Lean 的标准公理，逐项见输出。

```bash
(
  set -eu
  ref=archive/v1-final:experiments/market-generativity/meta-attractor
  tmp=$(mktemp -d)
  compiler=$(cd formal && elan which lean)
  git show "$ref/verification/GenerativeCore.lean" > "$tmp/GenerativeCore.lean"
  git show "$ref/RecursiveSelection.lean" > "$tmp/RecursiveSelection.lean"
  git show "$ref/verification/RecursiveSelection.lean" | cmp - "$tmp/RecursiveSelection.lean"
  cd "$tmp"
  export LEAN_PATH="$tmp"
  "$compiler" -j1 -o GenerativeCore.olean GenerativeCore.lean
  "$compiler" -j1 -o RecursiveSelection.olean RecursiveSelection.lean
  "$compiler" -j1 --stdin <<'LEAN'
import RecursiveSelection
open RecursiveSelection
#print axioms passive_histories_equal
#print axioms intervention_separates
#print axioms one_round_closes_budget
#print axioms escape_stays_out
#print axioms escape_budget
#print axioms delayed_escape_budget

theorem afterExit (s : Source) (c : Bool) (q : Nat) (h : q < 3) :
    causalUpdate s c q = q - 1 ∧ q - 1 < 3 := by
  have e : contribution q = 0 := by simp [contribution, Nat.not_le_of_lt h]
  cases s <;> cases c <;> simp [causalUpdate,sourceReturn,e] <;> omega

theorem firstCut (q B : Nat) (h : 3 ≤ q) (u : q ≤ 8) :
    causalUpdate .activity true q ≠ causalUpdate .substitute true q ∧
    ((∀ s : Source, ∃ k, k ≤ B ∧ causalUpdate s true q - k < 3) ↔ min 8 (q + 1) - 2 ≤ B) := by
  have e : contribution q = 2 := by simp [contribution, h]
  have a : causalUpdate .activity true q = q - 1 := by
    simp [causalUpdate,sourceReturn]; omega
  have b : causalUpdate .substitute true q = min 8 (q + 1) := by
    simp [causalUpdate,sourceReturn,e]; omega
  refine ⟨by omega, ?_⟩
  constructor
  · intro all
    have hs := all .substitute
    rw [b] at hs
    exact (escape_budget _ B (by omega)).mp hs
  · intro bound s
    refine ⟨B, Nat.le_refl _, ?_⟩
    cases s <;> omega

#print axioms afterExit
#print axioms firstCut
LEAN
)
```

</details>

## 谁能分辨，又能据此做什么

| 原问题 | 要一起取回的正反情形 | 归档出处 |
|---|---|---|
| 认知换代时传下什么？ | 后代继承学到的网络和更新程序，校准要重做。抹去记录，后代仍有两个，首次任务却从成功变成失败。若材料或支持不足，重建本身就会失败。复制办法已给定。 | `$L/universal-ethics/evolution-connectionism/LearnedProcedureTransmission` |
| 一串读数何时能给出数学规律？ | 已知存在至多 d 阶的齐次常系数线性递推，前 2d 项就够核验界内候选，最低阶首一多项式的倍数恰好给出全部递推。去掉阶数界，任意长的零前缀后都能出现脉冲。[两个相同的 0](SITUATION-AND-MATHEMATICS-2026-12-12.zh.md)还区分了程序自己改接与作者证明普遍有效。 | `$L/internal-model/LearnedInternalModel` |
| 时间尺度放大，还能照原样推吗？ | 已有的精确提升可传到步长的正整数倍。奇偶例中，任一正偶数步长都能从粗读数判采样点存续，任一奇数步长都不能。采样间是否受损仍要另查。连续半群模型中，若轨迹连续、守域闭，则全程守线等价于在所有非负二进有理时刻守线。这里用到了任意精细的采样。 | `$L/scale-renormalization/ScaleRenormalization/` 下的 `StrideDivisibilityBoundary`、`ContinuousTimeScaling` |
| 能听出分歧就能形成共识吗？ | 甲说法相同、乙说法不同，只听甲无法区分，兼听能区分。另给双方信任更新律，两方都达阈值就能保持合作，一方低于阈值且持续扣减，信任会归零。怎样从兼听走到互信仍待构造。 | `$L/institutional-dynamics/InstitutionalDynamics/PowerSplittingConsensus` |
| 共用语言会不会一起看漏？ | WM2 中两方照抄同一读数可全程一致，却判不了两位异或。互补读数配合指定策略、外部条件和足额初存才有守线证明。**合成试验**中，迎合组崩溃 57/60。互补组与撤去外部条件组平均一致率同为 0.500，崩溃分别为 0/60 与 60/60。 | `$L/world-model-language/WorldModelLanguage/CoLanguage`，`$E/co-language-without-coblindness-lab/RESULTS.md` |

**对齐还要问谁保有纠错能力。** [敞镜的保持定理](../../../formal/Dao/Alignment/CoAlignment.lean#L222)从安全且隔离的初态出发，指定过程保持安全与恢复的可能。人失去能力、系统取得支配权、放大越界各有反例。[WM6 实测](../../../empirical/llm/real-llm-colanguage-trial/RESULTS.md)中，两模型在同一试验组的原始输出分别通过 30/90、27/90 道核心题，加上护栏后分别通过 90/90、87/90，未解析的改写在两套系统中都全部漏过。若要主张人也学会了辨错，下一轮撤去辅助、换一种说法后，仍须看人能否在行动前认出并纠正错误。

## 这次接手时先取哪一条

| 眼前要判的区别 | 去哪里找旧结果 | 带回来时要重做什么 |
|---|---|---|
| 一项操作是刚刚学会，还是条件变了才做得到 | `$L/NewPossibilities.lean` 的 `joined_outside_entire_single_channel_repertoire` 让双输入合取超出任意单通道加工 | 在[接手例](ReturnSupport.lean)重列许可操作、时限和所留材料。两次同读只否定从这些读数作判断，不能排除别的通路 |
| 一个字够答题，能否只凭字推下一步 | [内部加工的界](../../../wen/proofs/SeedMachineSoundness.lean#L1748)已经在主线。[sameStep](../../../formal/Dao/Core/Continuation.lean#L40) 与 [dynamicXiangExistsIffYunClosed](../../../formal/Dao/Core/ScaleUnit.lean#L462)给出正向线索 | 同码等价于一切指定后续同答，且能取每码代表时，可在码上定义作用。只有单向保证时重查封闭性，不能从字形推出动力学 |
| 查清了还做不做得到，换了人还能不能改 | `$B/OpenedCorrection.lean` 的 `finer_keeps` 需保住可执行性。`$B/RuleHandoff.lean` 的 `handoff_access`、`handoff_without_participation` 区分继承、参与和改约 | 让补问真消耗一次机会，让迟到、拒绝或耗尽留下后果。分别移走报告权、行动权、修订权 |

<a id="reader-sources"></a>
## 回到当时的审阅原件

十份独立报告保存在本地恢复点 `fb0e39864b`。保留当时的原话、异议、本机位置和错误判断。正文按编号定位。旧报告的行号指该版本，部分被审来源仅在原作者机器上。以下命令在保有该引用的仓库中读取，不用切换分支。

```sh
r=refs/salvage/20261212-ready-main-before
dir=docs/design/direction-review/readers
git ls-tree --name-only "$r" -- "$dir/"
git show "${r}:$dir/04-fiber-and-zi-as-operator.fable.md" | sed -n '159p'
```

| 编号 | 审阅问题 | 原文件 |
|---|---|---|
| <a id="reader-01"></a>01 | 各次转向的时间线 | `01-history-of-turns.astra.md` |
| <a id="reader-02"></a>02 | 现存结果的依据和缺口 | `02-what-stands.astra.md` |
| <a id="reader-03"></a>03 | 原话、来源与取样限制 | `03-rens-own-words.fable.md` |
| <a id="reader-04"></a>04 | 字与算子的来源，关于内部加工的更正见上表 | `04-fiber-and-zi-as-operator.fable.md` |
| <a id="reader-05"></a>05 | 整图的反例 | `05-review-of-the-picture.astra.md` |
| <a id="reader-06"></a>06 | 四柱沿革 | `06-origin-of-the-four-pillars.fable.md` |
| <a id="reader-07"></a>07 | 因果对象的数学审读 | `07-attack-on-the-causal-object.astra.md` |
| <a id="reader-08"></a>08 | 主体与环境的边界 | `08-dualism-and-agency.fable.md` |
| <a id="reader-09"></a>09 | 重放与回授的对照 | `09-attack-on-the-path.astra.md` |
| <a id="reader-10"></a>10 | 分辨、代价与行动 | `10-attack-on-the-path.fable.md` |
