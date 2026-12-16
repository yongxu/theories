# 核的字节向量（kernel_vectors）

> 状态：2026-12-11，规划 [`KERNEL-0-PLAN.zh.md`](../../../docs/design/wen-unification/KERNEL-0-PLAN.zh.md) 的步骤 2.0。本版对应规格第三版的**修订 3**（法的原像：编号 1，修订号 3，未冻结）。`law-1r3/` 已按本文件生成（[`check_vectors.py`](check_vectors.py) 核对），并由第二位读者用 [`check_vectors_b.py`](check_vectors_b.py) 独立重算，两边一致；经过与定下的读法记在 [`AMBIGUITIES.md`](AMBIGUITIES.md) 的修订 3 两节。`law-1r2/` 是修订 2 的向量，由 [`check_vectors.py`](check_vectors.py) 核对、由 [`check_vectors_b.py`](check_vectors_b.py) 独立重算过，两边一致；它原样留在历史里，不改，也不挪用到修订 3（修订 3 改了回执体、帧层面的原因码、层级参数个数的上界与法的原像）。修订 2 的读法分歧记在 [`AMBIGUITIES.md`](AMBIGUITIES.md)。修订 1 没有向量，作废。
> 字节的规定只在 [`SPEC-0.zh.md`](../../../docs/design/wen-unification/SPEC-0.zh.md) §8.3、§12.2、§12.3；本文件不重述它，只定向量的文件格式和向量集必须覆盖的情形。两处若有出入，以规格为准，并且那是一个要修的缺陷。
> 第一轮质疑（规格 §0.4 第三张表第 16 条）之后，格式按种类分开重写。第二轮质疑（第四张表）之后，本版加了：帧的摘要、操作的回答（`reply` 一种）、锥的记号、拆开的帧层面原因码、`unsupported.cone`，以及 §4.6 的十组区分向量。

## 1. 这些向量是做什么的

一个向量是一份可以逐字节核对的例子：一个结构化的描述（或原样的字节），它应当得到的字节、摘要，以及一个法的第一版的检查器在给定的库上对它应当给出的判决。

- 摘要由一个**独立的向量检查器**算出，写进文件之后冻结。第二位读者只读规格与本文件，独立地重算一遍。任何一个向量两边不一致，法的标识就保持暂定，改规格，不改实现去迁就（规格规则 8.14）。
- 两个检查器（规格规则 12.1、12.9）在被用到任何语料之前，先过全部向量。
- 向量按法的修订号分目录：`law-1r3/` 是规格第三版修订 3 定的那一版，`law-1r2/` 是修订 2 的。每个目录有一个 `LAW.json`：`{"number": 1, "revision": 3, "frozen": false, "spec_path": "docs/design/wen-unification/SPEC-0.zh.md", "spec_git_blob": "<那一份规格文本的 git blob 摘要>"}`。法的标识钉的就是这一份文本（规格规则 8.13）：这个修订号第一次写成时提交的那一份。`spec_git_blob` 写下之后不改：同一个修订号下规格后来只做编辑（不改任何字节、任何判决的改动，规则 8.13）时，钉子不动。规格有任何不是编辑的改动，修订号加一，开新目录，旧目录留着不改。`law-1r2/LAW.json` 记的 blob（`46df66c417` 的文本）就是修订 2 的钉子。

## 2. 向量文件

每个向量是一个 JSON 文件，文件名是它的 `id` 加 `.json`。所有种类共有的字段：

| 字段 | 类型 | 意思 |
|---|---|---|
| `id` | 字符串 | 唯一，ASCII，小写，用 `-` 连接 |
| `kind` | 字符串 | `law`、`item`、`frame`、`run`、`receipt`、`reply`、`lean` 之一 |
| `case` | 字符串 | 第 4 节的情形编号，例如 `C07` |
| `note` | 字符串，可无 | 给人看的一句话 |

十六进制一律小写、不带空格。凡是「由向量检查器算出」的值，未算时写 `null`；一个目录里还有 `null` 的摘要，这个目录就不能用来冻结法。

### 2.1 `law`

| 字段 | 意思 |
|---|---|
| `preimage_hex` | 法标识的原像（规格 §8.3.6） |
| `digest_hex` | 法标识 |

### 2.2 `item`：一个条目的两段字节

| 字段 | 必有 | 意思 |
|---|---|---|
| `description` | 二选一 | 结构化的描述（第 3 节）。按规格 §8.3 生成两段字节 |
| `raw` | 二选一 | `{"public_hex": …, "hidden_hex": …, "derived_from": 向量 id 或 null, "mutation": 一句话, "splices": 可无}`：原样的字节，用于畸形与碰撞之类描述写不出的输入。有 `splices` 时，两段字节是对 `derived_from` 那个条目的两段做的拼接：`{"public": [[偏移, 删去的字节数, 插入的十六进制], …], "hidden": […]}`。**偏移一律指原来的字节**，不指前面的拼接之后的字节；各处按偏移递增、互不重叠。帧与回执的 `raw.splices` 同样读，基底是由结构化字段生成的帧或回执体 |
| `public_hex`、`hidden_hex` | 是 | 两段字节。有 `raw` 时照抄 |
| `face`、`root` | 是 | `{"preimage_hex": …, "digest_hex": …}`。面与根直接哈希两段字节，畸形的条目也有（规格 §8.3.6） |
| `posit_set` | 仅当这个条目在某个 `run` 里被接受 | 存的设定集合：向量 id 的列表，次序不论（规格规则 6.4） |
| `support` | 同上 | 支持：存的集合，设定再加上自己 |

描述里引用别的条目时，写那个条目的向量 id；生成字节时，取它的 `face.digest_hex`。一个 `item` 自己没有判决：判决属于把它放进某个库、某个帧里的 `run`。

### 2.3 `frame`：一次操作的帧（规格 §8.3.8）

| 字段 | 意思 |
|---|---|
| `op` | `admit`、`infer_closed`、`conv_closed` |
| `items` | `admit`：条目的向量 id，按清单的次序 |
| `selection` | `admit`：显式的选定，`[[面所属的条目 id, 根所属的条目 id], …]`；可以为空 |
| `probe` | 探查：`{"terms": [项, …]}`，或 `{"raw_hex": …, "mutation": …}` |
| `budget` | `null` 或一个整数。`null` 时，`frame_hex` 的预算字段写 `ff ff ff ff ff ff ff ff`，检查器只把帧里这 8 个字节换成自己的预算，别的字节不动。向量里的帧的摘要、回执、回答都按 `frame_hex` 原样算（预算就是 `2⁶⁴ − 1`）；换了预算的检查器，要按换过的帧重算帧的摘要与带着它的回执和回答，判决与锥不变 |
| `raw` | 可无。`{"frame_hex": …, "mutation": …, "splices": 可无}`：原样的帧字节，用于帧本身畸形的情形。结构化的字段（`op`、`items`、`selection`）是拼接的模板，可以与畸形的字节不合；检查器拿到的只是 `frame_hex` |
| `law_override` | 可无。`{"number", "revision", "frozen"}`：帧头写这个法的标识，不写本目录的（情形 R13 的「别的法」） |
| `frame_hex` | 帧的字节（不含外层的 `u32` 长度，规格规则 8.24） |
| `wire_length` | 可无。外层写的长度 L，与 `frame_hex` 的实际长度不同时才写：L 大于实际长度，就是字节流在读满之前结束（截断的帧）；L 超出某个检查器的帧长度上限的，配 `run.checker` |
| `frame_digest` | `{"preimage_hex": …, "digest_hex": …}`：`SHA-256(D_FRAME ‖ frame_hex)`（规格 §8.3.6）。每个帧都有，畸形的、截断的也有；它是尝试日志的键的一半，也是回执里的一个字段 |
| `manifest` | `{"preimage_hex": …, "digest_hex": …}`（规格 §8.3.6），当且仅当帧通过了帧层面的读取（规格规则 8.24 的第 1 到 5 项）、操作是准入、法标识是本目录的法。第 1 项的帧长度上限按跑这个帧的那个 `run` 的 `limits`；没有钉住的，不设上限。条目按帧里的次序，照写，不去重。没有过帧层面读取的、操作不是准入的、帧报 `unsupported.law` 的，没有这一项 |

### 2.4 `run`：在一个库上跑一个帧

| 字段 | 意思 |
|---|---|
| `store` | 之前依次提交的 `frame` 的 id。它们每一个都必须在它自己的 `run` 里整次提交 |
| `head_before` | 快照的库头：`{"chain": […清单摘要所属的 frame id…], "digest_hex": …}`；空库是 `head₀` |
| `frame` | 这次的 `frame` 的 id |
| `checker` | 可无。只为某一个检查器钉住的向量写它的名字；这时 `frame` 的 `budget` 可以是具体的数，`expected` 可以是那个检查器自己的上限造成的「不支持」或「耗尽」 |
| `limits` | 有 `checker` 时必有：`{"public", "hidden", "probe", "frame"}`，那个检查器写明的长度上限（规格规则 8.20），每个不低于规则 8.20 第 5 条的下限。向量里的 `vector/0` 取 65 536、65 536、2 097 152、1 048 576 |
| `attempt_log` | 可无。规格规则 8.23 第 7 条要留下的：`snapshot_head`（回答里的那一个，帧不支持或在法标识之前就畸形的是 32 个零字节）、`frame_digest`、`frame_hex`（收到的帧的字节；整个帧超出上限的不记）、`wire_length`（整个帧超出上限的，或字节流在读满外层长度之前结束的，记外层写的长度 L）、`manifest_digest`（清单存在时） |
| `item_table` | 可无。`{"roots_before", "roots_after"}`：快照与提交后库里（面，根）的个数；再交已在库里的条目，两者相等（规格规则 8.6） |
| `expected` | 见下 |

`expected`：

- 每个 `run` 的 `expected` 都有 `"status"`：规格规则 8.24 的六种状态之一，写成 `"committed"`、`"item-stop"`、`"frame-malformed"`、`"frame-unsupported"`、`"frame-refused"`、`"probe-answered"`；状态是帧层面的三种时另写 `"reason"`（帧层面的原因码），`items` 是空表，没有任何条目的回执。
- `admit`：`{"status": …, "reason": 帧层面的原因码或 null, "items": [每张回执一项], "head_after": 摘要或 null}`。`status` 是 `"item-stop"` 或帧层面的三种时，`head_after` 是 `null`，库不变（规格规则 8.23）。`items` 按回答里回执的次序，每一项是 `{"item": id, "outcome": …, "reason": 原因码或 null, "cone": [[面所属的条目 id, 根所属的条目 id], …] 或 "unlisted", "committed": true 或 false}`。`cone` 按规格 §12.2 的规则写全，用选定函数（规则 8.23 第 5 条）；畸形、`unsupported.size`、`unsupported.cone` 写 `"unlisted"`（记号 `0xFFFFFFFF`），不写空表。`committed` 只在 `status` 是 `"committed"` 时为真；`"item-stop"` 时，要看库的一步停下的，`items` 是排在前面已暂存的各条目（结局 `accept`、`committed: false`）再加停下的那一个；只看字节的一步停下的，只有出毛病的那一个。`malformed.manifest-duplicate` 记在第一对里靠后的那一项上，带 `"ordinal"`（它在清单里的序号）。
- `infer_closed`：`{"status": "probe-answered", "outcome": …, "reason": …, "payload": {"type": 项, "record_hex": …} 或 {"unrepresentable": true} 或 null}`。`type` 是规格 §12.3 的 `ty` 的值，`record_hex` 是它规范的探查记录；检查器的回答要逐字节相同。
- `conv_closed`：`{"status": "probe-answered", "outcome": …, "reason": …, "payload": "convertible" 或 "not-convertible" 或 "types-differ" 或 null}`。

探查没有摘要，也没有库头的变化。

### 2.5 `receipt`、`reply` 与 `lean`

这三种只核对编码。

- `receipt` 与 `lean`：给出规格 §12.2 两张表的每个字段（面与根写成条目的 id，或直接写摘要；字符串照写；`receipt` 的锥是对的列表或 `"unlisted"`，另有 `frame`：帧的 id），向量给出 `body_hex`、`preimage_hex`、`digest_hex`。检查器的名字与版本在这里取固定的 `"vector"` 与 `"0"`。两个预算字段是规格说的「记下的、不核对的」，向量里的数只是编码的例子。`receipt` 另可带 `"badge_role"`：`"outer"` 或 `"inner"`，配合情形 C21，说明它在一个选定下是否算数。
- `reply`：一次操作的回答（规格规则 8.24）。字段：`run`（出自哪个 `run`）、`status`、`reason`、`frame`、`snapshot_head`（摘要；帧不支持或在法标识之前就畸形的，是 32 个零字节）、`new_head`（仅 `committed`）、`receipts`（`receipt` 向量的 id，按回答里的次序）或 `probe_answer_hex` 与 `used`（仅 `probe-answered`；`used` 是探查回答里那个 `u64` 用掉的预算，编码的例子，结局不是接受时也写）。向量给出 `body_hex`（回答体）与 `wire_hex`（`u64` 长度加回答体）。回答体不进任何哈希，所以没有摘要。

### 2.6 原因码

检查器自己的原因码可以更细，但要能映到下面的一个。每个不接受的向量只造一处毛病，所以预期的原因码只有一个；结局必须相同，原因码映过来也必须相同（规格规则 2.5）。

条目与探查记录的原因码（写在回执里、探查的回答里）：

| 结局 | 原因码 | 规格 |
|---|---|---|
| 畸形 | `malformed.truncated`、`malformed.trailing`、`malformed.tag`、`malformed.flag`、`malformed.scope`、`malformed.level-param`、`malformed.level-depth`、`malformed.bound`（层级参数个数大于 255；`Ref` 的层级实参个数大于 256；回执或证据里的锥个数大于 `2²⁰` 而不是记号；字符串长于 4 096 字节）、`malformed.noncanonical`、`malformed.posit-order`、`malformed.discriminator`、`malformed.utf8`、`malformed.manifest-duplicate`（两段字节全同）、`malformed.probe-arity` | 2.5、8.20、8.23；§8.3 |
| 被拒 | `refused.unresolved`、`refused.cycle`、`refused.collision`（摘要同而字节不同，帧内帧外都是）、`refused.level-count`、`refused.selector`、`refused.type`、`refused.posit-set`、`refused.discriminator`、`refused.wen`、`refused.universe` | 1.9、3.13、6.4、6.6、8.6、8.15、8.22、8.23 |
| 不支持 | `unsupported.size`（任一段超出长度上限，两段都不解码）、`unsupported.limit`（嵌套深度、`imax` 的参数个数、算不下的导出算术等实现的上限）、`unsupported.cone`（依赖锥多于 `2²⁰` 个面，每个读者都一样） | 8.20、8.23 |
| 耗尽 | `exhausted.fuel` | 2.3 |

帧层面的原因码（只写在操作的回答里，规格规则 8.24；没有条目的回执）：

| 状态 | 原因码 | 什么时候 |
|---|---|---|
| `frame-malformed` | `malformed.frame-truncated` | 帧短于 41 字节的头；任何长度字段或它后面的字节超出帧的末尾；字节流在读满外层长度之前结束 |
| | `malformed.frame-op` | 操作字节不是列出的值 |
| | `malformed.frame-empty` | 准入的 `N = 0` |
| | `malformed.frame-selection` | 显式的选定没有严格升序（含同一个面两次） |
| | `malformed.frame-trailing` | 操作体读完之后还有字节 |
| `frame-unsupported` | `unsupported.size` | 整个帧超出实现的帧长度上限 |
| | `unsupported.law` | 法标识不是这个实现实现的 |
| `frame-refused` | `refused.selection` | 显式选定的（面，根）不在快照里 |

修订 2 的 `malformed.frame` 拆成了上面五个，不再使用。先后：按读的次序取第一处（规格规则 8.24）。

### 2.7 向量里另有的字段

下面这些不进任何字节，只供两个计算器互相核对或给人看。

| 字段 | 在哪种 | 意思 |
|---|---|---|
| `compare` | 任何 | `[{"with_id": …, "equal": [路径, …], "different": [路径, …]}]`：两个向量的这些字段（`.` 分隔的路径，例如 `face.digest_hex`）必须相同或必须不同。第 4 节「对照」一栏就写在这里 |
| `computed_posits` | `item` | 按规格规则 6.4 算出的集合，用于记录里写的集合故意不对的条目（C10、C11、C11b） |
| `edges` | `item` | 直接引用的条目 id（两段里每个 `Ref` 的面），即规划的依赖边 |
| `name`、`constructor_names`、`spec_test` | `item` | 给人看的名字、构造子名、对应的旧测试；都在身份之外（规格规则 8.1） |
| `after_stop` | `run` | 一次停下的 `run` 的 id；这个 `run` 对着同一个快照，查原子性（R15） |
| `ordinal` | `run` 的一项 | 见 2.4 |
| `fields` | `receipt`、`lean` | 第 2.5 节的结构化字段。`receipt` 另有 `chain`（快照库头的帧链）、`manifest`（帧的 id）、`frame`（帧的 id）、`given`、`used`、`ordinal`、`committed`，以及算出来再写下的 `law_id`、`snapshot_head`、`manifest_digest`、`frame_digest`；`lean` 另有 `export_text` 与 `export_digest_hex` |
| `run` | `receipt` | 这张回执出自哪个 `run`；它的锥、结局与原因码必须与那个 `run` 的那一项相同 |
| `decode_expected` | `receipt` | 回执解码器对 `body_hex` 的判决（R16） |
| `badge_role`、`counts_for_outer_a` | `receipt` | C21：这张回执在选定（甲）的徽章里算不算 |
| `replay_equal` | `receipt`、`lean` | D10：与 `compare` 里那一张只差几个字段时，重放核对是否仍认它（规格规则 12.3、12.12） |
| `counts_in_badge` | `receipt`、`lean` | D10：这张回执或证据能不能进徽章 |

## 3. 结构化的描述

`item` 的描述：

```json
{
  "kind": "definition" | "family" | "posit",
  "universes": 0,
  "visibility": "shown" | "hidden",
  "discriminator": null | {"hex": "…64 位十六进制…"} | {"text": "C1-NAT/Nat"},
  "label": "验" | "愿" | "闻",
  "identifier": {"hex": "…"} | {"text": "…"},
  "posits_declared": ["向量 id", …],
  "signature": 项,
  "body": 项,
  "params": [项, …], "indices": [项, …], "sort": 层级,
  "constructors": [
    {"fields": [{"ordinary": 项} | {"recursive": {"binders": [项, …], "indices": [项, …]}}, …],
     "indices": [项, …]}
  ]
}
```

- 定义有 `visibility`、`discriminator`、`signature`、`body`；族有 `visibility`、`discriminator`、`params`、`indices`、`sort`、`constructors`；设定有 `label`、`identifier`、`signature`。
- `{"text": …}` 的区分号与标识，按 `SHA-256("WEN-K0/disc" 0x00 ‖ UTF-8 文本)` 取（规格规则 8.15）。
- `posits_declared` 是写进记录的存的集合；它可以故意与算出的不同（情形 C10、C11）。生成字节时按面的字节序排好。

项与层级：

| 写法 | 意思 |
|---|---|
| `{"sort": 层级}` | `Sort` |
| `{"var": 0}` | `Var` |
| `{"ref": {"to": "向量 id", "sel": "item" 或 {"ctor": 1} 或 "rec", "levels": [层级, …]}}` | `Ref` |
| `{"ref": {"face_hex": "…", "sel": …, "levels": […]}}` | 直接按面写的 `Ref`，用于引用一个不在任何向量里的面（情形 R08），或引用条目自己的面（情形 C16） |
| `{"pi": [定义域, 值域]}`、`{"lam": [定义域, 体]}`、`{"app": [函, 参]}`、`{"let": [类型, 值, 体]}` | 同名的结点 |
| `"zero"`、`{"succ": 层级}`、`{"max": [层级, 层级]}`、`{"imax": [层级, 层级]}`、`{"param": 0}` | 层级 |

描述是一棵树；同一个子项写两次，规范遍历照样只得一个结点（情形 C03）。情形 C03 的另一份写法用一个局部的表 `"shared": {名字: 项}`，在 `"shared_description"` 里用 `{"use": 名字}` 引它；两份描述必须生成相同的字节。`{"use"}` 只是向量文件的写法，不是字节。

## 4. 必须覆盖的情形

每个情形至少一组向量。「对照」一栏写成对的那一个。

### 4.1 基础

| 编号 | 情形 | 内容 | 预期 |
|---|---|---|---|
| C00 | 法 | 本修订的法标识（规格 §8.4 第一份） | 原像 20 字节，修订号字段是 `03 00 00 00` |
| C01 | 规格 §8.4 的五份 | `数`（带与不带区分号）、`一`、`观`、`同`、`观自同` | 都接受；`观自同` 的存的集合与支持都是 `{观}`；`观` 的存的集合是空的，支持是 `{观}` |
| C02 | 规范的族 | 规格规则 3.11 的十二条，写成描述：`Vec`、`Path`、`Tr`、`Q` 及其自反等式与假等式 | 照规则 3.11 的表 |
| C02b | 撞形 | `然否`（真、假）与 `DBool`（假、真），各带区分号；以及都不带区分号的一对；再加一条把 `DBool` 的构造子当作 `然否` 的值用的定义 | 带：面不同，跨族的那条定义 `refused.type`；不带：面相同（这就是规格规则 8.19 要防的） |
| C02c | `closed_cert` | 规划 M1 的八个条目：`空、非、合、合左、合右、框、闭、闭蕴破证`（放在 `wen/tests/kernel0/closed_cert/`，这里只引用） | 都接受；依赖边与规划的金样一致 |

### 4.2 身份：成对的情形

| 编号 | 情形 | 对照 | 预期 |
|---|---|---|---|
| C03 | 共享 | 同一个定义，描述里一个子项写两次；与把它写成一次、两处引用的 | 字节、面、根全同 |
| C04 | 插入兄弟 | 帧 `[数, 一]` 与 `[数, 二, 一]`（`二` 不被 `一` 引用） | `一` 的面与根不变；清单的摘要变；提交后的库头不同 |
| C05 | 换准入次序 | 两个互不引用的条目 A、B：帧 `[A, B]` 与 `[B, A]` | 各自的面与根不变；清单的摘要变 |
| C06 | 同一个面的第二份藏的证明 | `观自同` 的另一份证明（例如经一个透的恒等函数，那个函数在 `观自同` 之前或之后收下都可以，只要它不引用 `观自同`） | 面同，根不同；两份都接受；库里这个面有两个根。再交第一份：它接受，回答的状态是 `committed`；条目表不变（面与根不增），库头照常接一节（规格规则 8.6） |
| C07 | 依赖的根变了 | 一个引用 `观自同` 的条目 X；帧的选定分别取 C06 的两个根 | X 的面与根不变；两次提交后的库头**相同**（库头不认证据，规格 §8.3.6），两张回执的依赖锥与帧的摘要不同，回执的摘要变 |
| C08 | 可见性 | 同一个签名与体，透与藏（藏的签名不是命题时带区分号；另一组签名是命题，不带） | 面不同 |
| C09 | 同类型的两条设定 | `观₁`、`观₂ : 数`，标识不同；再加一份标识与 `观₁` 相同的 | 前两条面不同；第三份与 `观₁` 面同（同一条设定）。`观₁ = 观₂` 的自反证明 `refused.type`；`观₁ = 观₁′` 的接受 |
| C10 | 设定集合写多了 | `观自同` 的集合写成 `{观₁, 观₂}` | `refused.posit-set` |
| C11 | 设定集合写少了 | `观自同` 的集合写成空 | `refused.posit-set` |
| C11b | 继承来的设定 | 一条律只引用 `观自同`，不直接引用 `观` | 它的集合恰是 `{观}`；写成空 `refused.posit-set` |
| C12 | 区分号有无 | 透的族带与不带；藏的族不带；透的定义带；藏的数据不带；藏的证明带 | 透的族：两者都接受，面不同；藏的族不带、透的定义带：`malformed.discriminator`；藏的数据不带、藏的证明带：`refused.discriminator` |
| C12b | 区分号不同的透的族不可换 | 两个描述相同、区分号不同的透的族 `甲`、`乙`；一条定义把 `甲` 的构造子当作 `乙` 的值 | `refused.type`（规格规则 2.2：头只按面比） |
| C13 | 有意的认同 | 两份藏的数据定义，签名、区分号、存的集合都相同，体不同 | 面同、根不同；两份都接受；引用者无从分辨（规格规则 8.7） |

### 4.3 新规则：环、生成常量、支持、`闻`、选定

| 编号 | 情形 | 怎样造 | 预期 |
|---|---|---|---|
| C14 | 新根直接引用自己的面 | 库里已有 `观自同`；再交它的一个新根，藏体是 `Ref(观自同)` | `refused.cycle`；库不变 |
| C14b | 经一个辅助条目 | 库里已有 `观自同` 与透的定义 `H : 同 数 观 观 := 观自同`；再交 `观自同` 的新根，藏体是 `Ref(H)` | `refused.cycle` |
| C14c | 藏的族在第二份描述里否定地引用自己 | 藏的族 `坏`（带区分号，落在 `Sort 0`，没有参数与指标），第一个根一个无字段的构造子，接受；第二个根一个构造子，普通字段的类型是 `Ref(坏) → 空` | 第一个接受；第二个 `refused.cycle` |
| C14d | 同一帧里 | 帧 `[观自同 的根甲, 观自同 的根乙]`，根乙的藏体引用 `观自同` | 状态 `item-stop`；根甲的回执结局接受、`committed: false`；根乙 `refused.cycle`；库头不变，根甲也没有收下 |
| C15 | 不成环的新根 | 库里已有 `观自同`；之后收下一条不引用它的引理 `L`；再交 `观自同` 的新根，用到 `L` | 接受 |
| C16 | 第一次准入时写自己的面 | 透的族写不出自己的面：面是公开部分的摘要，要它出现在公开部分里，是 SHA-256 的一个不动点。所以分两份：一个**藏的**族在藏段里用 `face_hex` 写它自己的面（面只哈希公开部分，写得出），空库上第一次准入；一个透的族在普通字段里写一个库里没有的面 | 都是 `refused.unresolved`（规格规则 3.13：`E` 里还没有这个面） |
| C16b | 同帧里后面的条目用前面的族的构造子与递归子 | 帧 `[Vec, 一条用 Vec.rec 的定义]` | 都接受 |
| C17 | 藏的族 | 藏的 `Vec`（带区分号）；一条定义引用它的递归子 | 族接受（它的递归子类型在私有的环境里查过）；那条定义 `refused.selector` |
| C18 | 递归子的层级重编号 | 宇宙多态、允许大消去的族 `盒.{u} (A : Sort u) : Sort (max 1 u)`，一个构造子一个字段 `A`；一条定义 `盒.rec.{ℓ, u}` 的应用，动机落在 `Sort ℓ`；另一条把两个层级实参对调 | 前者接受；后者 `refused.type` |
| C19 | 支持 | 一条 `验` 设定 `e : 空`；一个 `run` 里打印它的存的集合与支持 | 存的集合空，支持 `{e}`；它不是纯的 |
| C20 | `闻` | 一条 `闻` 设定 `w`；一条签名引用 `w` 的设定；一个体引用 `w` 的定义；一条签名引用 `验` 设定 `o` 的 `闻` 设定 | 第一条与第四条接受；第二条与第三条 `refused.wen`（规格规则 6.6） |
| C21 | 选定的一致 | `观自同` 有两个根甲、乙；X 引用 `观自同`；Y 引用 X。分别在选定（甲）与（乙）下为 X、Y 写回执 | 选定（甲）下 Y 的徽章要的是：Y 的两张锥含（`观自同`，甲）的回执，X 的两张锥含（`观自同`，甲）的回执；X 在选定（乙）下的回执标 `inner` 也不算（规格规则 12.3） |
| C22 | 碰撞 | 不能造成向量（要一次 SHA-256 碰撞）。由每个检查器自己的单元测试，在测试里换一个假的摘要函数来造 | `refused.collision`；库里原有的不动 |

### 4.4 拒绝与畸形

| 编号 | 情形 | 怎样造 | 预期 |
|---|---|---|---|
| R01 | 截断的记录 | `一` 的公开部分，删去最后一个字节；另一份删在一个面的中间 | `malformed.truncated` |
| R02 | 尾随的字节 | 公开部分后面多一个 `00`；藏着部分后面多一个 `00` | `malformed.trailing` |
| R03 | 坏的选择子 | 选择子字节 `03`；`数` 的构造子 2；对定义 `一` 用构造子选择子；对一个藏的族用递归子 | 第一个 `malformed.tag`，其余 `refused.selector` |
| R04 | 写在不能写的地方的自指 | 第二版的写法：项里出现标签 `09`（自指叶子）或 `08`（归纳族结点）、`0E`（`Fix`）；字段的种类字节 `02` | 都是 `malformed.tag` |
| R05 | 作用域错误 | 闭合签名里的 `Var 0`；族的第一个参数域里的 `Var 0`；递归字段的结果指标越过内层绑定；层级 `param 1` 而层级参数只有 1 个 | 前三个 `malformed.scope`，最后一个 `malformed.level-param` |
| R06 | 另一种编码 | 两个字节相同的结点；不按后序的次序；一个走不到的结点；藏段里有一个与公开段相同的结点；设定集合没有升序；设定集合里一个面出现两次；可见性字节 `02`；公开部分的槽指向藏段 | 设定集合的两个 `malformed.posit-order`，旗标的 `malformed.flag`，其余 `malformed.noncanonical` |
| R07 | 层级 | 深 257 的层级；`max u u` 与 `u` | 前者 `malformed.level-depth`；后者两份都合法，面不同（规格规则 8.12） |
| R08 | 解析不到的引用 | 引用一个库里没有的面 | `refused.unresolved` |
| R09 | 层级实参个数 | `同` 带 0 个层级；`数归` 带 0 个层级（它要 1 个） | `refused.level-count` |
| R10 | 字段的宇宙 | 一个在 `Sort 1` 的族，字段的类型在 `Sort 2` | `refused.universe` |
| R11 | 预算耗尽 | 一个透的定义，签名与体的可换要展开很深（例如 `数乘` 算到一个大数）。按检查器钉住（`run.checker`），预算取一个不够的数 | 那个预算下 `exhausted.fuel`，回执里用掉的等于给的；库不变；同一个帧换够大的预算，接受 |
| R12 | 格式上界与导出的数 | 层级参数个数写 `00 01 00 00`（256）与 `ff ff ff ff`；层级参数个数恰为 255 的族（合法）与一条引用它的递归子、带 256 个 `zero` 的定义；一个 `Ref` 写 257 个层级实参；签名里 `Var 0xFFFFFFFF`（松界 `2³²`，不得回绕成 0） | 前两个 `malformed.bound`；255 的族接受，那条定义按判型定；257 个实参 `malformed.bound`；最后一个 `malformed.scope` |
| R13 | 帧 | 未知的操作字节；`N = 0`；选定没有严格升序；帧后面多一个字节；帧在第一个条目的公开部分中间截断（清单算不出）；帧短于 41 字节；字节流在读满外层长度之前结束（收到的字节是一个完整的帧，或完整的帧后面再多一个字节）；两个条目的两段字节全同；选定一个不在快照里的（面，根）；帧的法标识是修订 2 的 | 依次 `malformed.frame-op`、`malformed.frame-empty`、`malformed.frame-selection`、`malformed.frame-trailing`、`malformed.frame-truncated`、`malformed.frame-truncated`、`malformed.frame-truncated`（两种都是；多一个字节的也不报 `trailing`，规格规则 8.24 第 5 项；尝试日志记 L）（状态 `frame-malformed`，没有清单，只有帧的摘要）；`malformed.manifest-duplicate`（状态 `item-stop`）；`refused.selection`（状态 `frame-refused`）；`unsupported.law`（状态 `frame-unsupported`，快照的库头是 32 个零字节） |
| R14 | 长度上限先于解码 | 按检查器钉住：一个条目的长度超出它写明的上限，并且后缀是畸形的；另一个条目的公开部分在上限之内、带引用，藏着部分超出上限 | 都是 `unsupported.size`，不报畸形（规格规则 2.5）；锥都是 `"unlisted"`，不是空表 |
| R15 | 失败的原子性 | 帧 `[一个好的条目 G, 一个被拒的条目]`；之后另一帧只引用 G | 第一帧 `item-stop`，G 的回执接受而 `committed: false`，库头不变；第二帧 `refused.unresolved`（G 没有收下） |
| R16 | 回执与证据的解码 | 回执的检查器名字写不合法的 UTF-8；名字恰 4 096 与 4 097 字节；锥的个数写 `2²⁰` 而后面没有面；回执与 Lean 证据的锥个数写 `2²⁰ + 1`；Lean 证据写记号；接受的回执写记号；畸形的回执写列出的（空）锥 | 依次 `malformed.utf8`、接受与 `malformed.bound`、`malformed.truncated`、`malformed.bound`、`malformed.bound`、`malformed.bound`、`malformed.bound`（只对解码器，规格 §12.2） |

### 4.5 回执与探查

| 编号 | 情形 | 预期 |
|---|---|---|
| P01 | C01 每个条目的接受回执；R01 的畸形回执；R15 的两张回执（`已提交` 为 `00`）；以及各自所在的 `reply` | 回执体按规格 §12.2，含帧的摘要；畸形的锥字段是记号 `ff ff ff ff` |
| P02 | `infer_closed` 对 `数继 数零` | 载荷逐字节是 `ty` 的值：一个结点 `Ref(数)` 的探查记录 |
| P03 | `conv_closed` 对 `数加 一 一` 与 `数继 一` | `convertible`（要 `数加` 的定义，取自原生语料） |
| P04 | 探查记录里有 `param 0` | `malformed.level-param` |
| P05 | 空库上 `infer_closed` 对 `Sort ℓ`，`ℓ` 是 `succ` 套 255 层的 `zero`；再对 `Sort ℓ′`，`ℓ′ = imax (succ 套 254 层的 zero) zero`（深 256，等于 0） | 两个都是接受，`unrepresentable`（规格规则 8.20 第 1 条、§12.3：层级永不规整） |
| P06 | `conv_closed` 对 `数零` 与 `Sort 0` | `types-differ`：两个类型 `数` 与 `Sort 1` 分别在 `Sort 1` 与 `Sort 2`，第一步就不同（规格 §12.3） |
| P07 | `conv_closed` 的探查记录 `q = 3`；`infer_closed` 的 `q = 2` | `malformed.probe-arity` |
| P08 | `conv_closed` 对 `let x : 数 := 数零 in x` 与 `let x : 数 := 数零 in 数零` | `convertible`（带值的绑定关起来仍是 `Let`） |
| P09 | `conv_closed` 的一个操作数不良类型（`数继 Sort 0`） | `refused.type` |
| P10 | 一份 Lean 证据（`lean`）的编码 | 证据体按规格 §12.2 的第二张表 |

### 4.6 区分向量（第二轮质疑）

两个计算器只核到字节与结构能定的那一部分，不判型、不判转换、不计燃料。下面十组是第二轮质疑（规格 §0.4 第四张表第 11 条）列出的错误实现，它们能骗过上面的情形；每组的预期要由两把钥匙来判，计算器只核字节、锥与结构。做不成向量的部分写在规格规则 12.13，由检查器自己测。

| 编号 | 规则 | 怎样造 | 预期 |
|---|---|---|---|
| D01 | 3.6–3.9 | 一个层级多态、落在 `Sort 0`、两个构造子的族 `P.{u}`：`p₀` 无字段；`p₁` 一个递归字段，一个内层绑定 `(X : Sort u)`，即字段的类型是 `(X : Sort u) → P`。一条定义用 `P.rec.{u}` 做 ι，经自反证一条等式；一条定义把动机落在 `Sort 1` | 小消去：递归子恰带 1 个层级实参，ι 之后归纳假设里的层级仍是 `u`，等式接受；动机落在数据里的 `refused.type`（带 2 个层级实参的另一份 `refused.level-count`） |
| D02 | 3.2–3.4、3.8–3.9 | 两个指标，第二个的定义域依赖第一个（`i₁ : 数`，`i₂ : V i₁`）；一个构造子带两个递归字段，结果指标不同，所以两个归纳假设的类型不同 | ι 的等式（归纳假设按字段的次序、各自的指标在正确的绑定下读）接受；把两个归纳假设对调的等式、把第二个指标读成更早的那个被捕获的变量的等式，都 `refused.type` |
| D03 | 3.10、3.13、4.1–4.4 | 一个藏的族的面，两个根：一份描述零个构造子，一份一个构造子（公开部分逐字节相同）。在第一个根之后收下一个引用这个族的条目 C | 两个根都接受；对这个面用构造子 0 与递归子的引用都 `refused.selector`；C 在第二个根收下之后照样重放（它只看面）。跳过私有递归子检查的实现由规则 12.13 第 1 条测 |
| D04 | 1.5–1.8 | `K.{u,v} : Sort u → Sort v → Sort u`；一条用 `K.{v,u}` 的定义，只在两个层级**同时**代换时良类型；一个族的字段层级只在参数的某一个取值下超出 `r`；一个要累积性才良类型的作用（把 `Sort 0` 的项当 `Sort 1` 的项用） | 第一条接受；后两条分别 `refused.universe` 与 `refused.type`，两条都必须被拒 |
| D05 | 1.2、2.1–2.2 | `conv_closed` 对 `λ f : 数 → 数. f` 与 `λ f : 数 → 数. λ x : 数. f x`；`conv_closed` 对 `λ P : Sort 0. λ p : P. λ q : P. p` 与同样的 `… q` | 前者 `convertible`（Π-η）；后者 `not-convertible`（同型；没有证明无关） |
| D06 | 6.4、6.6 | 一个藏的族，一个字段的类型里有一个用不到的 `Let`，它的值是一条 `验` 设定 `o`，这是整个条目里唯一一处引用 `o`；写下的设定集合分三份：`{o}`、空、`{o}` 但 `o` 换成一条 `闻` 设定 | 第一份接受（集合在没有归约过的语法上取，`Let` 里的也算）；第二份 `refused.posit-set`；第三份 `refused.wen` |
| D07 | 8.22–8.23、12.3 | 第二轮质疑的见证：先收下互不相干的 `A₀`、`B₀`，再收下 `A₁`（用 `B`），再交 `B₁`（用 `A`）；另一组把后两次的次序倒过来。再一组：快照里 `F` 有两个根 `F₀`、`F₀′`，帧 `[F₁, X]`，`X` 引用 `F`，分别不选与显式选 `F₀′` | 第一组 `B₁` 被拒、第二组 `A₁` 被拒，都是 `refused.cycle`，回执的 `ordinal` 指着它，状态 `item-stop`，库头不变；`X` 的锥里 `F` 取 `F₀`（不选）或 `F₀′`（显式选），都不是 `F₁` |
| D08 | 2.5、8.6、8.23 | 帧 `[G, G, H]`，`H` 的公开部分在它自己的长度之内截断 | 只看字节的一步先做完全部条目的解码：报 `H` 的 `malformed.truncated`（`ordinal` 2），不报第二个 `G` 的重复。注入的碰撞由规则 12.13 第 2 条测 |
| D09 | 8.20、8.23、§12.2 | 按检查器钉住：一个公开部分带引用、藏着部分超出长度上限的条目；一个在第一个条目的公开部分中间截断的帧 | 前者 `unsupported.size`，锥 `"unlisted"`，`reply` 的字节与尝试日志里留下的（快照的库头，帧的摘要，帧的字节，清单的摘要）都核；后者状态 `frame-malformed`、`malformed.frame-truncated`，没有清单，尝试按帧的摘要来键。注入的小的锥上界由规则 12.13 第 3 条测 |
| D10 | 12.2–12.3、12.8、12.12 | 一张已提交的接受回执，与只改了两个预算字段的一张；一份 Lean 证据，与只翻了不透明位的一份；一份结果 `0x02` 的 Lean 证据（P10）；R15 里 `committed: false` 的那张接受回执 | 改了预算的那张 `replay_equal: true`（预算不核对），但摘要不同；翻了不透明位的 `replay_equal: false`；`0x02` 的证据 `counts_in_badge: false`；`committed: false` 的回执 `counts_in_badge: false`。C21 的角色标注照旧 |

## 5. 不在这里的

- 规格的字节规定本身（规格 §8.3、§12.2、§12.3）。
- `wen/tests/kernel0/closed_cert/` 的条目清单与金样（规划 2.0 的另一半）。
- 迁移时「不同的旧声明得到不同的面」那一查（规格规则 8.18），属于规划 2.2 的比对读取器。
- 规格规则 12.13 的三项检查器自带的测试：跳过私有的递归子检查、注入的摘要碰撞（原来的情形 C22）、注入的小的锥上界。
- 迁移、导出、源保真、策略核对、修订的钉法、两把钥匙的独立、搁置与徽章的规则的测试（规格 §16 第 6 条）。
- 两个检查器的实现。
