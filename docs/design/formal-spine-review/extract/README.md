# 稳定清单的前提抽取（`stable-laws.json`，`spine-extract/v1`）

> **这是什么。** 对 [`../SPINE-REVIEW.zh.md`](../SPINE-REVIEW.zh.md) §8.9 稳定清单里的 33 个声明，从 `main` 已编译的 Lean 环境里机械读出：前提串、每个前提在证明里的用法、结论各支用到哪些前提、证明里应用了哪些 `Dao` 定理。它只读环境，不证明任何东西，也不判断陈述强弱。
>
> **用途。** 《文》↔ Dao 桥的第一项机器对照：桥两端对同一条律"用到了哪些前提"应当一致。
>
> **重跑。** 在 `formal/` 下（oleans 已构建；只导入 `Dao.Core`，不触发构建，约十秒）：
>
> ```sh
> SPINE_EXTRACT_OUT="$PWD/../docs/design/formal-spine-review/extract/stable-laws.json" \
>   lake +leanprover/lean4:v4.30.0-rc2 env lean ../history/design-archive/formal-spine-review/tools/extract_laws.lean
> ```
>
> 抽取时 `formal/` 的内容与 `802c0538b7` 相同。清单写在 [`history/design-archive/formal-spine-review/tools/extract_laws.lean`](../../../../history/design-archive/formal-spine-review/tools/extract_laws.lean) 的 `stableLaws` 里。

## 字段的确切含义

顶层：`schema`、`toolchain`、`laws`（数组，顺序同清单）。每个条目都有 `name`、`module`、`kind`、`statement`（声明类型的打印文本，宽 100）。

**`kind` 为 `definition` / `structure` / `inductive` 的条目**只给定义本身：`value`（定义体），或 `fields` 与 `constructors`。它们没有前提用法可言。

**`kind` 为 `theorem` 的条目：**

- **`telescope`**：声明类型的**语法上的** Π 前缀，自外向内，不展开任何定义（所以 `¬ X` 不会被拆成 `X → False`，而结论若本身写成 `A → B`，`A` 也算作前提——对命题而言二者在逻辑上没有区别）。每个绑定元有：
  - `index`、`name`、`binder`（`explicit` / `implicit` / `strict_implicit` / `inst_implicit`）；
  - `sort`：类型是命题的为 `premise`，否则为 `carrier`（类型、函数、元素等数据）；
  - `type`：打印文本；
  - `status`，按规范化后的证明体计算（见下）：
    - `unused`：该变量在证明体里不出现；
    - `passed_through`：是前提，且它的**每一处**出现都是"作为裸参数交给某个被应用的 `Dao` 定理"，证明自己没有拆开或组合它；
    - `used`：其余情况；
  - `occurrences`、`occurrences_as_bare_argument_of_a_dao_theorem`：上面判断所依据的两个计数；
  - `occurs_in_other_binder_types`、`occurs_in_conclusion`：该变量是否出现在别的绑定元的类型里、是否出现在结论里。一个 `unused` 的载体若出现在这两处，只是说明它由类型推断填入，不是多余。
- **`conclusion`**：去掉前缀后的结论。
- **`conjuncts`**：沿结论的 `∧` 树、同时沿证明的 `And.intro` 树下行得到的叶子；遇到 `↔` 且证明是 `Iff.intro` 时，分成 `→`、`←` 两片叶子。`path` 用 `1`/`2`（左/右）和 `→`/`←` 拼成，整个结论不可分时为 `·`。每片叶子有 `statement` 和 `premises_used`（其证明片段里出现的前提名）。证明不是显式的 `And.intro`/`Iff.intro` 之处不再下行。
- **`premise_connected_groups`**：把共用至少一个前提的叶子连起来得到的连通分组。不用任何前提的叶子各自成组。分组多于一并不等于"拼接"：同一对象上的对照、一条不带前提的等价式的两个方向，都会分成两组。
- **`dao_theorems_applied`**：规范化后的证明体里被应用的 `Dao` 定理（直接出现的，不传递；不含声明自身）。每条有：
  - `role`：`theorem`，或 `premise_field_of_a_structure`（命题值的结构字段的投影——它表示证明取用了某个被打包的前提，不是一条母律）；
  - `applied_at_head`：整个证明体是否就是对它的一次应用；
  - `applications`：应用次数；
  - `premise_arguments`：每次应用（至多列 4 次）里，该定理的每个命题参数是如何给出的——`passed_through`（并写明是本声明的哪个前提）、`constructed`（由一个项构造出来）、或 `left_open`（未给满）。
- **`axioms`**：`Lean.collectAxioms` 的结果。

**证明体的规范化。** 把声明的值应用到前缀的变量上并做 β 归约；内联 `let`/`have`；去掉元数据；内联以本声明的名字为前缀的辅助常量；把 `And.left`/`And.right`（及 `And` 的投影）作用在显式 `And.intro` 上的地方化简。除此以外不做归约，也不展开别的定义。

## 读这份数据时要记住的

- "用到"不等于"必要"。一个前提在证明里出现，不说明没有它结论就不成立；必要性要靠反模型，不在这份数据里。
- `passed_through` 是相对于**这一个**证明项而言的；同一陈述换一个证明，用法会变。桥两端比较的应当是 `status` 为 `unused` 的集合与 `premises_used` 的集合，而不是出现次数。
- 本清单里唯一一个 `unused` 的绑定元是 `soundPrefixMonitorPassesBad` 的 `TailProp`：它是载体，出现在别的前提的类型里（`occurs_in_other_binder_types` 为真），由类型推断填入。清单里没有未使用的前提。
- 两个第一批桥靶的读数：
  - `agreeRefutesClosedCert`：四个前提 `hAgree`、`hYes`、`hNo`、`hClosed` 全部用到（`hNo` 为 `passed_through`）；三片叶子共用前提，成一组；证明两次应用 `Closed.notEntails`。
  - `readsOffIffFibers`：没有前提，载体为 `S`、`Q`、`q`、`P`；两个方向各成一组；应用了 `mergedReadsAlike` 与 `fiberDecodeExactIff`。
