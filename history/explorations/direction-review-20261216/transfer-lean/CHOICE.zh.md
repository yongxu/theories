# 一项只有一个描述时，是否与旧证明逐对同答？

[回到选择与关切](ENDS.zh.md#choices) · [从多种可达结果读比较](EvidenceClosure.lean#L127) · [可导入的对应证明](ConcernTransfer.lean)

若描述来自实际组合，见[接续如何首次支持一项排除](FORMATION.zh.md#onset)。单成分作选项时，[沿原路径能追到多少个不同选项](CAPACITY.zh.md#record)可以从记录直接检验。

关切形成线的[原记录](../formation-of-concern/Choice.lean#L15)允许同一描述对应多个选项。每次观察至少确认一个入选项，另记哪些项确实可选、哪些遭到明确排除。描述上的比较只需自反和传递，入选者须至少与每个可选项一样好。

| 要核对的说法 | 对应的 Lean 证明 |
| --- | --- |
| 每项入选都有可行性依据，每次排除都有入选项可比 | [anchors](ConcernTransfer.lean#L17) |
| 原记录上的解释与按次列出可选、入选、排除三组的解释等价 | [menus](ConcernTransfer.lean#L20) |
| 每项只给出一个描述时，[原问题](../formation-of-concern/Choice.lean#L36)与固定目标族能解释的记录完全相同 | [fits](ConcernTransfer.lean#L29) |
| 无须假设记录一致，对任意两项，从后果覆盖推出的比较恰好等于[原记录上的路径](../formation-of-concern/Choice.lean#L64) | [path](ConcernTransfer.lean#L37) |

这也指出了推广时的第一处分歧。如果每项有多个可达结果，几项合起来才盖住另一项的情形就会出现，单条比较路径会漏掉它。

[同一份实走记录上的双向反例](ONLINE.zh.md#concern)给出了这条对应的适用边界。

## 复用与核验

编译同一工作树的 [Choice](../formation-of-concern/Choice.lean) 与 [SignedChoices](SignedChoices.lean) 后，编译 [ConcernTransfer](ConcernTransfer.lean)。后续模块可直接写 `import ConcernTransfer`，再引用 `ConcernTransfer.fits` 和 `ConcernTransfer.path`。原对应取自关切形成线首次合入的 `bb3735131a`，四个证明保持原样。

从仓库根运行 `docs/design/direction-review/transfer-lean/check.sh --concern`，脚本只使用当前树的源码。去掉参数也会核对这段对应。
