# 两份记录至少需要多深的材料、几步接续？

[一般取证界](FORMATION.zh.md#binary) · [目标能否只用一种接续](FORMATION.zh.md#language) · [直接运行](#solve)

**设 A、B、C 是三种成分。** 先有一份记录，A 入选，B 也可选。又有一份记录，C 入选、A 明确落选。现在只许一次合成，且不许重复用同一成分。

拿 A 作搭档，C 可以合成、A 不行，B 却也行。改拿 B，情况反过来。要让 C 有一条 A、B 都走不了的路，可以先造出 AB 再拿给 C。也可以不预先造 AB，给 C 两步，先后拿 A 和 B。**两种改变都能让原来解释不了的两份记录变得可解释。** 只比较任意一对能否分开，改变前后读数完全相同。

下面每条带成分数、步数的结论都以这一局部规律为前提。对任意生成律可用的结果见[首次分化](FORMATION.zh.md#onset)和[材料的转折](FORMATION.zh.md#where)。

<a id="law"></a>
## 先证明哪些东西能造出来

[局部律](DisjointAssembly.lean#L23)允许一个来源单独给出一个成分。两份产物所含成分互不重叠才能合成，结果列出两边的成分。律中没有写任何备选名次、目标或库存层级。

1. [形成一棵树](DisjointAssembly.lean#L38)恰好要求它的叶子没有重复成分。所有深度不超过 $n$ 的产物能给出的清单，[恰好是长度不超过 $2^n$ 的非空无重复清单](DisjointAssembly.lean#L153)。反向有[实际造树程序](DisjointAssembly.lean#L118)。
2. 一条接续逐次添搭档。[走得通](DisjointContext.lean#L63)恰好要求原产物和所有搭档合到一起仍无重复。搭档从哪侧加入，怎样先在内部结合，对此判断没有影响。
3. 依次允许的搭档深度为 $n_1,\ldots,n_m$，可以提前停止。一次接续最多带入 $C=\sum_i 2^{n_i}$ 个成分，称为本次**容量**。[上界](DisjointContext.lean#L83)与[逐段构造](DisjointContext.lean#L105)分别证明两个方向。每个候选接续单独受限，不能据此推论它们能同时占用同一份实物。

| 可用的搭档 | $m$ 步的容量 | 对应的原问题 |
| --- | --- | --- |
| 每步都取自深度不超过 $n$ 的库存 | [$m\,2^n$](DisjointContext.lean#L152) | [固定材料池与步数上限](ScheduleChoice.lean#L21) |
| 从深度 $b$ 起，每步多许一层 | [$2^{b+m}-2^b$](DisjointContext.lean#L174) | [首层证明里逐步生长的库存](ScheduleChoice.lean#L104) |

允许的搭档深度也可以有涨有落。只要容量不减，[每条至少在一处成功的接续都有替身](ScheduleChoice.lean#L31)。替身在全部备选项上的成败完全一致。不要求同一条路径仍在，也没有同时保留物理耗时、代价或副作用。

<a id="record"></a>
## 从取舍反推所需容量

对任意复合产物，想让一项能继续、整组替代项都不能继续，充要条件是[找出一份不超过容量的成分清单](ScheduleChoice.lean#L62)。原项能形成且与清单没有重叠，组中每项只要能形成，就都与清单有重叠。同一个成分可以挡住许多项，已经不能形成的项无需再挡。

推广到[整份记录](ScheduleChoice.lean#L89)，每对明确的落选与入选，都要能找出一组已出现的备选项。该组须含落选项、不含入选项。若包含某次入选者，就要包含当时的全部备选项。每个曾入选且留在组外的选项，都须有一份清单把这组挡住。**组可依排除而变，清单可依组外选项而变。** 证明用[旧比较的闭包](ChoiceTests.lean#L222)把从未出现过的选项消去。

若每个选项就是一个不同的单成分来源，[判据进一步化简](SeedHistory.lean#L76)。把每次入选者连向同场所有备选项。从每个明确落选的 $y$ 出发，追到所有能沿这些箭头到达的选项，计入 $y$ 自己，重复只算一次。

- **如果追到当时的某个入选者**，连任意自反、传递的固定排序也解释不了。对接的是[原记录的路径判据](../formation-of-concern/Choice.lean#L86)。
- 否则，每个 $y$ 追到的不同项数都要不大于 $C$。这也就够了。有穷记录所需的最小容量是其中的最大数，没有明确排除就取零。无限记录也适用[逐项的充要条件](SeedHistory.lean#L61)，不能把各自有限误作有共同有限上界。

<a id="layers"></a>
## 取证条数和来源总数一起限制了什么

- 哪怕有无限种来源，对任意两个产物，[只用单成分搭档仍能看出任意长路径能看出的分化](ScheduleBoundary.lean#L59)。容量为正时，[所有单次记录](ScheduleBoundary.lean#L53)同答。判据容许目标合并多种接续。
- 固定最多再接一步，来源取自然数，旧搭档深度 $n$，新搭档深度 $n+1$。[每层都有两行有限记录使新旧结论分开](ScheduleBoundary.lean#L104)。第一行给 $2^n+1$ 个备选项，第二行再引入一个新来源。这里固定步数，若允许更多步，用浅层搭档也可能追回差别。
- 若每行只能二选一、一项入选，来源足够多时，[区分容量 $c$ 与任何更大容量最少要 $c+1$ 行](BinaryWidth.lean#L104)。[一般证明](SmallCover.lean#L220)把 $k$ 行记录化成至多 $k$ 个替代项。对这条局部律，只须[每项选一个有用的成分](BinaryWidth.lean#L49)就能保留原区分。达到下界的构造只用 $c+2$ 个不同来源。
- 若总共有 $N\ge 1$ 个来源、至多 $k$ 行二选记录，原容量 $C$，每次选一项、对另一项可明确排除也可不表态，[保留所有原可解释记录的最小容量](BinaryWidth.lean#L129)恰为 $\min(N-1,k,C)$。每种活产物自身至少占一种成分，故[即使选项可以是任意复合物](BinaryWidth.lean#L159)，保证也够用。必要性只需允许单成分选项。固定某个更窄的菜单集合，实际所需可能更少。去掉行数上限得到[有限来源的饱和界](BinaryWidth.lean#L149)。

<a id="solve"></a>
## 让另一台机器自己算

在仓库根目录运行。脚本在临时目录编译同一份源码，可额外接受一个下游 Lean 文件。无需先手工生成依赖。

```sh
docs/design/direction-review/transfer-lean/check.sh --materials
```

把下面的内容保存为 `Demo.lean` 后，运行 `docs/design/direction-review/transfer-lean/check.sh --materials Demo.lean`。

```lean
import CheckCapacity
open ListedMenus CheckCapacity

def choices : List (Row Nat) :=
  [{ first := 0, excluded := [1] }, { first := 1, silent := [2,3] }]

#eval report choices
#eval (solve choices [1]).isNone
#eval (solve choices [0,1]).map (List.map sizes)
#eval (solve choices [2]).map (List.map sizes)
```

0 入选、1 明确落选。另一行 1 入选，2、3 未表态。从 1 追到的集合为 $\{1,2,3\}$。程序先报最少要 3，再确认单次深度 1 不足。深度依次为 0、1 时，给出含 1 个和 2 个成分的两个搭档。允许深度 2 时，给出一个含 3 个成分的搭档。

- [输入记录](ListedMenus.lean#L18)里 `first` 和 `further` 都算入选，`silent` 仅补充在场，`excluded` 明确排除。标签重叠时保留全部明示事实。既入选又排除会报冲突。每行至少一项入选。这里只处理每项对应一个不同来源的情况。
- [report](CheckCapacity.lean#L24) 返回 `.error (y,x)` 时，[该对确实冲突](CheckCapacity.lean#L92)。返回 `.ok n` 时，任意深度安排[够用当且仅当容量至少为 $n$](CheckCapacity.lean#L86)，而且[用 $n$ 个单成分搭档即可达到](CheckCapacity.lean#L101)。
- [solve](CheckCapacity.lean#L153) 返回 `none` 代表容量不足或本来就冲突，可用 `report` 区分。`some []` 表示空族就足够。成功时，[实际返回的每条路径均合规，全部正向比较与明确排除一起成立](CheckCapacity.lean#L165)。[每个落选项的清单和成败范围](CheckCapacity.lean#L115)也可逐项验证。底层造树和拼接函数接受有前提的输入，直接传入重复成分不会替调用者查重。

[程序判断与形式陈述的对应](CheckCapacity.lean#L158)只及提供的记录、来源身份、合成规律和安排。它说明一套共同解释是否存在。要辨认究竟什么在推动行动，须另行改变现场条件，检验[拿走原来用途后发生了什么](../formation-of-concern/OLD-USE.zh.md)。
