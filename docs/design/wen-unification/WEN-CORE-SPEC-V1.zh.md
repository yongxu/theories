# 《文》零阶核心规范（WEN-CORE-SPEC-V1）

> **状态**：V1 收敛基线（反映当前仓库实际实现，不虚标未实现项）。  
> **定位**：钉死 `daoli-wen-ti` / `daoli-wen-li` / `daoli-wen-skin::classical::general` 的最小零阶（Level-0）核心语义、`.gwen` 写作面与 `.wenz` 规范交换 IR 边界、双语不可伪造契约，以及 `daoli-wen-m0` / `daoli-wen-native-wasm` 接入规范，并明确 Level-0 → Level-1 元理论分层边界。  
> **相关文档**：[`ONE-WEN.zh.md`](ONE-WEN.zh.md) · [`KERNEL-0.zh.md`](KERNEL-0.zh.md) · [`WEN-SOUL-AND-GENERAL-COMPILER.zh.md`](WEN-SOUL-AND-GENERAL-COMPILER.zh.md) · [`formal/Dao/Core/Structure/SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)

---

## 0. 表层边界与原生引擎接入（`.gwen` vs `.wenz`）

1. **`.gwen` 为唯一主写作面（Authoring Surface）**：人类与代理编写的新《文》内容一律经 `daoli-wen-skin::classical::general` 编写为 `.gwen`（支持 `记法`、`句曰`、`定读`、`问读`、`推曰`、规则 A1 歧义拒收及 `Skin::Zh`/`Skin::En` 双版空库回读）。
2. **`.wenz` 为冻结基础库兼规范交换/兼容 IR（Frozen Foundation Library & Canonical Interchange / Compatibility IR）**：`wen/wen-native/*.wenz`（`31` 个已准入单元）不仅承载编译导出产物、跨工具规范序列化与既有兼容语料，而且通过 `include_str!` 内嵌于 [`library.rs`](../../../wen/crates/daoli-wen-gwen/src/library.rs)（`NATIVE_LIBRARY`），作为 `.gwen` 篇中 `引` 语句的基础库底座（详见 §3.0）；**不再新增手工 `.wenz` 语料**。两者的共同底核仍是 `daoli-wen-ti` + `daoli-wen-li`（`Xing`）。
3. **`daoli-wen-m0` 动态心核接入**：`daoli-wen-m0` CLI（如 `explain` / `ask` / `evolve` / `read-bools` / `workspace`）同时支持 `--gwen`（主写作面入口，经 `GeneralSession` 编译后入库并保留双版面摘要）与 `--wenz`（规范交换 IR 兼容入口）。
4. **`daoli-wen-native-wasm` Op 4 接入（`OP_DONG_ASK_RECHECK`）**：[`daoli-wen-native-wasm`](../../../wen/crates/daoli-wen-native-wasm/src/lib.rs) 的 Op 4（对应统一工作台 [`workbench.html`](../../../wen/web/workbench.html) 视图二「懂」）同时接受 **`gwen_source`**（主写作面输入）与兼容字段 `wenz_source`；两者均交由 `daoli-wen-dong` 执行 `telescope` / 可选 `shift::drop_entry`，并由 `WenLiLaw` 在 `Store::lin` 中对每条见证执行 `recheck` 复核（零 JS 伪造裁决）。

---

## 1. 核心设计铁律

1. **零隐藏公理（Zero Hidden Axioms）**：理壁（`Wall::LI`，`wall_bits == 0`）下一切定理必须由真实依赖类型内核 `WenLiLaw` 验明证明体；禁止任何静默 `sorry`、占位符或传递依赖 `Body::Posited` 的「伪已证律」。
2. **零静默丢槽（Zero Silent Slot Drop）**：`记法`、`句曰`、`推曰` 所声明的每个占位符/参数必须在展开式中实际使用，严禁静默忽略。
3. **规则 A1（宁拒歧义，不猜原意）**：无序中缀算符、优先序成环、重叠句式模板、词界歧义及 `省境` 多重匹配一律显式拒收（`E-GEN-AMBIGUOUS` / `E-GEN-PREC-CYCLE`）。
4. **双语同核（Dual-Edition Bit-Identity）**：`Skin::Zh` 与 `Skin::En` 仅共享同一棵规范内核图，任何已封存单元必须通过空库独立回读验证，且 `FaceId` 与 `RootId` 逐位相等。
5. **非追溯性（Non-Retroactivity）**：后文新增的 `记法`、`句曰`、`定读`、`推曰` 绝不回溯改写前篇已封存单元的 `FaceId`/`RootId`。
6. **严禁伪造完备**：本文第 8 节严格区分「已实现并有回归门禁」「仅部分支持」「尚未实现/开放问题」。

---

## 2. 内核项（`Xing`）、绑定器与宇宙阶（Universes）

### 2.1 零阶内核项词表（[`wen/crates/daoli-wen-li/src/xing.rs`](../../../wen/crates/daoli-wen-li/src/xing.rs)）

`daoli-wen-ti` 对项语言保持盲视，仅通过 `Node` trait（`visit_locals` / `visit_imports` / `visit_items` / `remap_locals` / `remap_imports` / `encode_canonical`）操作规范 DAG。`Xing` 枚举的全部构造子为：

| 类别 | `Xing` 构造子 | 语义说明 |
|---|---|---|
| 宇宙 | `Sort(Level)` | 界/理境/型：`Sort 0 = 理境 (Prop)`，`Type l = Sort (succ l)` |
| 局部绑定 | `Var(u16)` | de Bruijn 索引（`0` 为最内层绑定器），无字符串名 |
| 跨单元/本单元引用 | `Ext { import, levels }` / `ItemRef { item, levels }` | 引用已入库 `Out` 项或同单元更早项（拓扑序检查 `item < current`） |
| 依赖函数与抽象 | `Pi { dom, cod }` / `Lam { dom, body }` / `App { fun, arg }` | 完整依赖 Π 类型、λ 抽象与函数应用 |
| 共享定义 | `Let { ty, val, body }` | ζ-归约节点，值共享不复制 |
| 归纳族 | `Ind { tag, num_params, arity, ctor_tys }` / `SelfInd` | 仅作项体；`tag` 区分同形异名归纳类型；`SelfInd` 仅出现在 `ctor_tys` 中 |
| 构造子与归约子 | `ExtCtor` / `ItemCtor` / `ExtRec` / `ItemRec` | 由所属归纳项 + `ctor_idx` + 宇宙实参唯一标识 |
| 有界不动点 | `Fix { ty, body }` | 仅在 `Wall::YUN`（运壁）下许可；转换检查绝不展开 |

### 2.2 宇宙阶（`Level`）

宇宙阶代数支持：`Zero`（`0` / `零`）、`Param(u16)`（多态阶参数，表层支持中英文及多字符标识符）、`Succ(a)`（`升` / `succ`）、`Max(a, b)`（`大` / `max`）、`IMax(a, b)`（`极大` / `imax`）。

表层通过 `Sem` 支持两类宇宙阶省略（零猜测，失败即报错）：
- `省阶(e)`：推断 `type_of(e) : Sort u` 中的 `u`；
- `省型阶(T)`：推断 `T : Sort u` 中的 `u`。

### 2.3 绑定器与核心表层语法（[`parser/`](../../../wen/crates/daoli-wen-gwen/src/parser/mod.rs)）

- 全称/非依赖箭：`∀ (x : T), B` / `凡 (x : T), B` / `(x : T) → B` / `A → B`；
- 存在：`∃ (x : T), P x` / `存在 (x : T), P x`（去糖为基础库 `(@ 有 省型阶(T)) T (λ (x : T) => P x)`）；
- 抽象：`λ (x : T) => e` / `fun (x : T) => e` / `函 (x : T) => e` / `(x : T) ↦ e`；
- 局部置名：`let x : T := v in b` / `置 x : T 为 v; b`；
- 显式多态实例化：`(@ name l1 l2 ...)`；无宇宙阶参数时写 `(@ name)`。所指总是那个已定义的词，不受同名的局部绑定影响；
- 局部推断省略：`省型(e)`、`省境(T)`（上下文唯一匹配；零匹配报 `E-GEN-OMIT`，多重匹配按规则 A1 报 `E-GEN-AMBIGUOUS`）。类型经展开、计算后相同就算匹配（不计 η，展开至多 128 步，未算完的当作不同）；类型还没推出来、而可能是 `T` 的变量也算一个匹配。`省境` 只在写下它的人看得见的变量里找：写在句式、记法或推法的空格里时，不算展开式自己绑定的变量；编译器自己绑定的变量也不算。写在展开式正文里的，则可取正文自己的变量，也可取使用处的变量。写在空格里的 `_` 同样不会补成展开式自己的变量。省略的隐参、变量类型和归的动机仍按所需的类型补出，不受此限；写在变量类型、`let` 的类型或归的动机处的 `_` 也这样补出。
- 取名：写下的名字要能原样读回。语言自己的词（如 `型`、`证`、`展`）和已定的算符，在句中某些位置会被读成别的意思，所以变量、定义、律、型、构造子、递归子都不能用它们作名字；算符也不能用语言自己的词或已定义的词；宇宙阶不能名为 `零`、`省阶`、`省型阶`；`_` 只能作不再提起的变量。这些在取名时就拒收（`E-GEN-RESERVED`；在 `λ`、`∀`、`∃` 后不写类型的变量处写语言自己的词，则报 `E-GEN-SYNTAX`）。推法名和推法的参数总写在 `推` 之后或〔〕之中，不受此限。
- 只在一处有特别意思的词可以作名字：`型` 之后的阶词（`零`、`大` 等，以及本句 `设阶` 的名字），`由` 之后的 `逆`。若它在那一处又可指此处看得见的变量、已定义的词、算符或以它开头的句式，按规则 A1 报 `E-GEN-AMBIGUOUS`；要指后者，用括号隔开：`(Type) 零`、`由 (逆 h)`。本句 `设阶` 的名字近于别处定义的同名词，只与本句的变量相争。

### 2.4 知识壁格（Epistemic Wall Lattice，[`wall.rs`](../../../wen/crates/daoli-wen-ti/src/wall.rs)）

四位正交只增不减污点格（`join` 为按位或，无减法、无补运算）：

- `Wall::LI` (`0`)：理（纯粹论证，零公设）；
- `Wall::YAN` (`1 << 0`)：验（依赖实证输入）；
- `Wall::YUAN` (`1 << 1`)：愿（依赖价值取向/立场）；
- `Wall::WEN` (`1 << 2`)：闻（传闻/仅声明）；
- `Wall::YUN` (`1 << 3`)：运（一般递归/执行，`Fix` 仅限此壁）。

---

## 3. 归纳类型与归约子模型

- 归纳声明：`立型 Name|EnName 归 RecName|EnRec [设阶 ...] [壁 ...] (params...) : arity | 构 Ctor|EnCtor (fields...) : ret`。
- 消去/模式匹配（`析` Tier 1 + Wave 2 携带子句）：`析 scrutinee, ... [携 (h1, h2, ...)] [归 motive] { | pat, ... => body ... }`（英文 `match s generalizing ...`），在 `elab_bridge/`（`sugar.rs` / `bidir_sugar.rs`）中直接降级为真实 `Tm::Rec(g, rec_ls)`（按 `info.large` 决定是否前置动机宇宙阶），绝不使用 `Fix` 或 `Sort(0)` 占位符，且不引入 Axiom K。支持：
  - 缺支报错显式点名缺失构造子；
  - 递归分支可选省略尾部 `ih`（仅接受精确 `nf` 或 `nf + nr` 参数个数）；
  - 嵌套构造子模式、单条尾部 `_` 通配分支（非尾部/多重/冗余 `_`、重叠/重复行及非线性重绑均按规则 A1 拒收）；
  - 多目标匹配 `析 a, b { ... }` 与 `MetaCtx` 动机推断（经 `bidir` 路由）；
  - **携带子句 `携 (h1, h2)` / `generalizing`（Wave 2）**：`携`/`generalizing` 仅为上下文关键字（不占用全局保留词）；将所列局部前提/假设抽象进 `Tm::Rec` 动机（`lift_convoy_into_motive` + `peel_convoy_pis`）并保持纯 `Tm::Rec` 降级与零 Axiom K；仍受 `Prop` 大消去门禁约束；非法/未知/重复/待析目标自身/`_`/空列表/尾逗号一律拒收 `E-GEN-MATCH`；
  - 死旧 2-binder `拆` 路径已从 `sugar.rs` 移除，`拆 ... 得` 对外契约（`UN1`–`UN6`）不变。
- `拆 ... 得` 可读解包糖：
  - 语法：`拆 s 得 (a, b, ...); body`（或 `unpack s as (a, b, ...); body`；支持 0 字段 `拆 u 得 (); body`、1 字段、2 字段、3+ 字段及参数化非索引单构造子归纳类型）；
  - 严格限定：**仅适用于单构造子、非递归、无索引的归纳类型**（如 `真`、单字段包装、`合`、`积`、`有`、任意 N 字段记录及右嵌套二元积等）；
  - 安全性：若结论类型依赖于被解包的内部变量或需要依赖被拆解项的动机，或对象为多构造子/递归/带索引归纳类型，或字段数不匹配，一律显式拒收 `E-GEN-UNPACK` 并提示改用显式 `析 … 归`；`Prop` 到 `Type` 的非法大消去仍由内核门禁拒收；
  - 产物：直接降级为真实 `Term::Match` 与 `Tm::Rec` 并由 `WenLiLaw` 核验。
- 确定性隐式参数 `{x : T}`（规则 A1 零猜测）：
  - 语法：在 `定义`/`律曰` 参数列表、返回类型前置 `∀ {x : T}`、`立型`/`构` 参数或字段中支持 `{x : T}`，在定义/律/`∀`/`λ` 中亦支持省略类型的 `{x}`（`立型`/`构` 中无类型 `{x}` 显式拒收 `E-GEN-SYNTAX`）；
  - 补全机制：调用处由局部期望类型与后续实参类型经一阶合一（`MetaCtx`）确定性求解（含归纳类型构造子的参数与字段隐式掩码拼接、以及局部高阶隐参变量 `(f : ∀ {A}, A → A)` 的直接应用与原样传递）；显式 `@name` 关闭隐参插入；
  - 规则 A1 失败即拒收：任一隐式参数无法唯一确定（`E-GEN-UNSOLVED-META`，点名被调项与隐式参数）或出现歧义/循环/越界（`E-GEN-AMBIGUOUS` / `E-GEN-OCCURS` / `E-GEN-SCOPE`）一律显式拒收，绝不猜默认类型。
- 作用域内典例解析 Tier B2（`{{x : T}}` + `典例`/`inst_def`，有界无环链式合成 + 菱形 `def_eq_ground` 一致性）：
  - 语法：支持 `{{x : T}}` 实例绑定参数与 `典例`/`inst_def` 声明（必须给出真实构造项 `:= <实现项>`，拒绝无证公设 `Posited`；可带 `{...}` 隐式参数与 `{{...}}` 实例前提参数，仍拒绝显式 `(x : T)` 参数 `E-GEN-INST-LIMIT`）；
  - 有界无环链式搜索与规则 A1：上限 `MAX_INST_DEPTH = 8`、`MAX_INST_NODES = 64`、`MAX_INST_CANDIDATES = 32`；按声明序依次求解 `{{...}}` 子目标（支持依赖前序子目标见证的后续子目标）；以 `active_goals` 经 `def_eq_ground` 执行路径环检测（仅剪除无有限导出树的循环分支；若零有限导出则报 `E-GEN-NO-INSTANCE` 并提示环）；无匹配报 `E-GEN-NO-INSTANCE`，≥2 条有限导出路径须两两 `def_eq_ground` 严格相等（对 `Prop` 同样严格，因 `WenLiLaw` 无定义级证明无关性），否则报 `E-GEN-INST-AMBIGUOUS`（点名竞争导出路径并提示 `(@ callee ...)` 显式逃生口）；超深度/节点/候选上限或 `sem.exhausted()` 立即 fail closed 报 `E-GEN-INST-LIMIT`；子目标产生的硬错误（`E-GEN-INST-AMBIGUOUS` / `E-GEN-INST-LIMIT` / `E-GEN-UNSOLVED-META`）立即上抛，绝不被其他候选掩盖；不支持 `outParam` 猜测与优先级排序；
  - 跨篇与承接边界：`引` 仅导入/导出 `Reach::Out` 典例（含完整 `instance_mask`）；`carry`（`设`/`承设`）拒绝在携带所设的语句中隐式触发实例合成（避免所设混入实例搜索，提示改用 `(@ ...)`）；回滚同步恢复 `instances` 与 `instance_masks`。

### 3.0 `引`：取用公共库里的字

- `引 X` 依次在「通用记法」、本会话已封存的篇、[公共库](../../../wen/library/README.md)里找 `X`。库里的一个字、单元编号或单元名都可以写。取来的是声明这个字的**整个单元**，连同它所依赖的单元，其中的字从此都有所指；内核逐个重新核过。
- 公共库由两部分组成：原有的五个 `.wenz` 文件，和用 `.gwen` 写的公共篇。加一篇公共篇不改内核规则。公共篇不立新的归纳类型。
- **同字同义（已与全局序号解耦，`E-GEN-IMPORT-LATE` 已退役）**：同一个单元，不论哪篇文章、在 `立型` 之前还是之后取来，`FaceId` 都相同。`Xing::Ind::tag` 已拓宽为 `u64`，由 `inductive_tag(unit_id, zh_name, en_name, local_ind_idx)` 经 `WEN_IND_TAG_V2` SHA-256 确定性派生（不再依赖全局顺序编号），因此 `E-GEN-IMPORT-LATE` 守卫已移除；独立作者的同名同构归纳族亦天然获得不同的 `FaceId`。
- 与本文已有的字、所设的名字或算符同名，拒收 `E-GEN-IMPORT-NAME`；与前面一篇曾设过的名字同名，也拒收，除非直接写明 `引` 的就是那个字；找不到，拒收 `E-GEN-IMPORT`；库里的单元与记录不符（`face` 或 `root`），拒收 `E-GEN-LIBRARY`。一次失败的编译不留下任何取来的单元。
- `GeneralBundle.library_units` 记下取来的每个单元和它的身份；在别处重放一篇文章，先按这份记录载入（`replay_library`）。
- 代价：改了公共篇的定义或律的陈述，凡取用它的文章，身份都随之改变；只改证明，`FaceId` 不变。一个字所在的单元越大，占去的名字越多，两篇文章同放一处时越容易撞名。

### 3.1 `Sem` 驱动的等式/同余辅助算子（零领域硬编码）

针对基础库 `C1-LOGIC`（[`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz)）中的五个标准等式组合子，`elab_bridge/`（`sugar.rs` / `bidir_sugar.rs`）提供类型与宇宙阶自动推断，直接生成真实内核 `(@ ...)` 调用并交由 `WenLiLaw` 校验：

| 表层简写 | 展开内核项 | 推断来源 |
|---|---|---|
| `同反(e)` | `(@ 同反 u) T e` | `T = infer(e)`, `u = sort_of(T)` |
| `同对(h)` | `(@ 同对 u) T a b h` | `whnf(infer(h)) = (@ 同 u) T a b` |
| `同传(h1, h2, ...)` | 左折叠 `(@ 同传 u)` 链（支持 ≥2 实参） | 逐项抽取等式并合一首尾与载体；6 实参且首参为 `Sort` 时自动回退显式 `同传 A a b c h1 h2` |
| `同映(f, h1, ...)` | 单参 `(@ 同映 u v)` 或多元 `(@ 同映)` + `(@ 同传)` 链 | `h_j` 给出 `u_j, A_j, a_j, b_j`；逐个剥离非依赖函数箭（遇依赖箭拒收 `E-GEN-EQSUGAR`）；6 实参且首参为 `Sort` 时回退显式 `同映 A B f a b h` |
| `同延(P, h, pa)` | `(@ 同延 u) A P a b h pa` | `h` 给出 `u, A, a, b` |

约束与扩展重写糖：
- 仅在标识符未被局部绑定或同篇重定义遮蔽、且指向与 `同` 同一基础库单元的原始组合子时生效；
- 显式 `(@ 同映 ...)` 解析为 `GenTerm::Inst`，绝不与简写混淆；
- 保留完整中英双版打印与空库独立回读 `FaceId`/`RootId` 逐位一致；
- 与步证 `证以步：起 e0 = e1 由 pf1 ... 止`（单步亦显式加注 `: e0 = e1` 防伪右式）及等式重写/传输糖无缝协同：
  - **带显式上下文重写/传输**：`由 换 eq 于 ctx` / `由 逆换 eq 于 ctx`（要求 `ctx : A → B` 非依赖函数，编译为 `(@ 同映 u v)`，直接消除规则 A1 多红克斯歧义；非法上下文报 `E-GEN-REWRITE-TYPE`）与 `换 eq 于 P 得 pf` / `逆换 eq 于 P 得 pf`（要求 `P : A → 理境`，编译为 `(@ 同延 u)`）；
  - **序列重写/传输链**：`由 换 [r1, 逆 r2, r3 于 ctx, ...]`（编译为 `(@ 同传 u)` 链）与 `换 [r1, 逆 r2, ...] 得 pf`（编译为嵌套 `(@ 同延 u)`）；空列表与 `逆换 [...]` 报 `E-GEN-SYNTAX`，中间步出现 ≥2 处匹配或 ≥2 组实例化一律按规则 A1 报 `E-GEN-REWRITE-AMBIGUOUS`（零猜测），强制以 `于 <ctx>` 指定位置。
- **零 TCB 策略 Tier 1 / Tier 2a（[`tactics.rs`](../../../wen/crates/daoli-wen-gwen/src/tactics.rs)，`#![no_std]` + `alloc`、`#![forbid(unsafe_code)]`、零浮点）**：直接展开为受 `WenLiLaw` 核验的内核项，无全局 `@[simp]` 库、无 `整`（`ring`）、无完整 tactic monad；各策略关键字受遮蔽保护（`由证`/`by` 仅在未被遮蔽且紧跟 `{` 时触发，步骤关键字仅作上下文关键字，不占用全局保留词）：
  - **`反` / `rfl`**：闭合定义等价的等式目标；
  - **`简证 [r1, 逆 r2, ...] [展]` / `simp`**：仅按显式有序列表重写（跳过含未解 `∀` 元的引理），`展`/`unfold` 单波展开非 `Hidden`/`Posited` 定义，内置精确项 + FNV 哈希环检测（`E-GEN-TACTIC-LOOP`）与 `MAX_SIMP_STEPS = 64` 及 `sem.exhausted()` 预算守卫（`E-GEN-TACTIC-LIMIT`）；
  - **`算证 [h1, ...]` / `omega`**：Tier 1 Peano 线性算术（`数零`/`数继`/`数加` 及常数倍，拒绝 `数减` 与非线性 `数乘`），经 AC 归一化 + 消去 + 闭合器生成真实 `(@ 同 ...)` 证明，并含 Tier 2a 有界 `i128` Fourier-Motzkin / Farkas 证明扩展（`MAX_FM_ROWS = 48`、`MAX_FM_VARS = 16`）；硬上限 `MAX_PEANO_CAP = 64`（同时约束 `sum(|coeff|) <= 64`、`|constant| <= 64` 及总 Peano 组合权重 `<= 64`，超限报 `E-GEN-TACTIC-LIMIT`）；`shift1` 统一共享 `sem.steps()` 预算；
  - **`由证 { ... }` / `by { ... }` 顺序策略块（Tier 2a）**：支持步骤 `入`/`intros`、`假`/`assumption`（严格规则 A1，多匹配报 `E-GEN-TACTIC-AMBIGUOUS`，无匹配报 `E-GEN-TACTIC-UNSOLVED`）、`反`/`rfl`、`即`/`exact`、`简证`/`simp`、`算证`/`omega`、`成`/`ctor`，以及省略归纳动机的 `归 x { ... }`/`induction`（`abstract_var_for_motive` 纯降级为 `Xing`/`Tm::Rec` 并经 `WenLiLaw` 核验）。

---

## 4. 表层自扩展：`记法`、`句曰`、`定读` 与规则 A1

1. **`记法`（前缀 / 中缀 / 后缀）**：
   - `记法 前缀 sym 〔x〕 := body。` / `中缀 〔x〕 sym 〔y〕 := body。` / `后缀 〔x〕 sym := body。`
   - 强制校验：占位符数目匹配、无重名槽、无未声明槽、**无未使用槽**（`E-GEN-NOTE`）；拒绝同 fixity 重复及中缀/后缀冲突（`E-GEN-NOTE-CONFLICT`）。
   - 符号要能在句中切回它自己：单独一个词，或一串不含标点、字母、数字和语言自有记号（如 `→`、`:=`、`--`）的符号；否则拒收（`E-GEN-RESERVED`）。几个符号连写时，取已定算符中最长的一个；若新算符会使已有句式里的符号切得和写下时不同，也拒收。能接在名字后面的记号（如 `'`、`⁴`）写在名字后要空一格，否则连成一个名字。
   - 实例化采用捕获规避替换（α-重命名）。
   - `记法`、`句曰`、`推曰` 正文里自己的词，以及数字，总指已定义的词：读者的绑定与之同名时不改指，正文自己的绑定遇到同名的词则改名。用到时仍没有定义的词一律拒收，不取读者同名的绑定。宇宙阶名不在此列，仍按使用处的 `设阶` 解；正文里要写成 `Sort u` 或 `Type (升 u)`，单写的 `Type u` 把 `u` 读作词。
   - 编译器推出并写回的词与变量也各指其本来所指：变量连同绑定的层次一起写下，因此被里层同名绑定遮住的变量仍是它自己，编译器自己绑定的变量也不会与任何词相撞。
2. **`句曰`（任意元 mixfix 句式模板与绑定变量槽）**：
   - `句曰 「lit0 〔p0〕 lit1 〔p1〕 ...」 := body。`
   - **绑定变量槽（Binder Slots）**：允许在模式中声明 `〔定 x〕`（无型绑定槽）或 `〔定 x : T〕`（带型绑定槽），并在展开式的 `∀`/`∃`/`λ`/`置`/`驻` 绑定位置写 `〔x〕`、在受其绑定的表达式体位置写 `〔P〕`（以及用 `〔T〕` 填入类型）；调用处对应位置仅接受 `v` 或 `(v : ty)`（禁止裸 `v : ty` 以免与外层 `:` 冲突）。审计强制：绑定槽须在展开式绑定位置至少使用一次、禁止作用域外引用、禁止同一绑定槽嵌套重绑（允许不相交兄弟作用域）、体部洞在不同出现处的绑定槽作用域须一致、零静默丢槽（`E-GEN-NOTE`）；展开执行捕获规避 α-重命名（保留通配符 `_`），并正确隔离模板自有绑定对空格内 `省境`/`_` 的可见性。
   - 强制校验：至少含一个字面词锚定、禁止相邻双洞/绑定槽、无重名/未声明/未使用槽、禁止相同骨架重复注册；
   - 一句里（括号以外）若有句式的词，或算符后面紧接 `∀` 之类，就按下面写明的语法把整句的读法数清：恰有一种才接受；多于一种报 `E-GEN-AMBIGUOUS`，通常写出加好括号的两种；一种也没有，照普通表达式报错。括号里的一段另外照样数，它有歧义，整句也拒收。只看读不读得通，不看类型，所以有的句子虽然只有一种读法类型相合，也要加括号，如 `x = y 且 P`。有时加括号选不出其中一种，如一个词既在句式里、又另有定义，报错会说明：`(倍) x` 只指已定义的词，要用句式须换一个词。句子太长或套得太深而数不完时报 `E-GEN-DEPTH`。
   - 这套语法是：一项是一个名字、数或括号，连同紧跟其后的后缀记法；一项接着几项是应用（`倍 f x` 只读作 `倍 (f x)`，`f x !` 只读作 `f (x !)`）；`f(a, b)` 括号里有两项以上时是一列实参，只有一项时（如 `f (λ x, x)`）仍是一项；后缀记法也可以接在整个句式、整个 `f(a, b)` 或另一个后缀式之后（`倍 x !` 因此有两种读法）；前缀记法后接一项、应用、前缀式、后缀式、句式或管到末尾的一段；中缀记法两边可以是除 `→` 以外的各种，几个中缀谁先合起来依 `定读`，`定读` 没有说的，每种合法都算一种读法；`→` 最后合，向右结合；句式的每个空格可以是任何一种。`∀`、`∃`、`λ`、`置`、`驻`、`步证`、`起`、`换`、`逆换`、`拆` 或 `(x : A) →` 开头的一段管到它所在的空格或部分之末，后面不能再接算符。它若在整句或一部分的开头，就管住其余全部（`∀ (x : 数), P 且 Q` 只读作 `∀ (x : 数), (P 且 Q)`）；不在开头时，后面句式的词仍可能结束它，那就是两种读法（`P → ∀ (x : 数), Q 且 R`）。
   - 句式不能以 `凡`、`存在`、`函`、`置`、`驻`、`步证`、`起`、`换`、`逆换`、`拆` 及其英文写法开头（`E-GEN-RESERVED`），因为那样的句子总是先按语言自己的句法读。
   - 句式里可以有 `→`、`，`、`、`，它们在别处仍是原来的记号；不可以有 `：`，因为 `(甲 ： 乙)` 总读作变量声明（`E-GEN-NOTE`）。
   - 句式里的词或符号若又可结束外层的一段（如实参之间的 `，`，`let` 的 `in`，`拆` 的 `得`），这一段止于读得通、且后面正是外层句法所需的词或符号的那一处；若有两处，报 `E-GEN-AMBIGUOUS`，可加括号或改用别的写法。步证里的 `=` 除外，总止于第一个。句式若正好以这样的词或符号连接两个空格（如 「〔a〕， 〔b〕」、「〔a〕 归 〔b〕」），`成(a， b)`、`析 a 归 b {…}` 之类就总有两读，加括号也分不开，宜换一个词。
   - 句式里的字面词若未另行定义，既不能当作名字读，也不能用作变量名（`E-GEN-PATTERN-WORD`）。
   - `∀`、`∃`、`λ` 之后连着的名字都是变量，直到 `，`（`λ` 也可用 `=>`、`↦`）或不能作名字的词为止（`λ n y (n)` 的 `y` 是变量），所以宜写出这个符号。
3. **`定读`（优先序与结合性 DAG）**：
   - `定读 op1 先于 op2。`、`定读 op 左结合/右结合/不结合。`
   - 所指算符必须已作为中缀记法注册（`E-GEN-PREC`）；
   - 优先序图为有向无环图，新增边成环即拒收（`E-GEN-PREC-CYCLE`）；
   - 解析无括号算符链时严格由 DAG + 结合性唯一决断；若存在任意未决比较或 `不结合` 冲突，一律按规则 A1 报 `E-GEN-AMBIGUOUS`；
   - 配合 `问读` 可枚举所有 Catalan 加括号树并送入 `WenLiLaw` 按定义等价性（`Eq.refl`）划分等价类。
4. **词界歧义检查**：
   - 无空格多字汉字标识符若可被词表与记法符号切分为 ≥2 种且含记法切分，按规则 A1 报 `E-GEN-AMBIGUOUS`。

### 4.1 承接上文：`设`、`改`、`例曰`（[`carry/`](../../../wen/crates/daoli-wen-gwen/src/carry/mod.rs)）

篇首把地方、时候和前提说一次，后文默认说的都是它，不必每句重写。

```wen
篇 塘 「池塘」 「Pond」。
引 通用记法。
设 鱼 「原文」 : Type 0。
设 在 「添」 : 数 → 鱼 → 理境。
设 今 「原文」 : 数。
定义 有鱼|has_fish : 理境 := ∃ x, 在 今 x。
记法 前缀 明年 〔P〕 := 改 今 为 数继 今; 〔P〕。
设 今有 「原文」 : 有鱼。
设 年年相继 「没说」 : ∀ (年 : 数), 改 今 为 年; (有鱼 → 明年 有鱼)。
律曰 来岁犹有|next : 明年 有鱼 证 := 年年相继 今 今有。
例曰 合得到一起|fits : 明年 有鱼 证 := 成(数, λ (_ : 数) (_ : 数) => 真, 数零, 成(数零, 真立), λ (_ : 数) (h : ∃ (x : 数), 真) => h, 成(数零, 真立))。
```

**三个写法。**

- `设 名 「出处」 : 型。` 立下一件东西，或一条前提，到篇末为止。出处可以不写，程序原样印出，不核对。同型的几件可写 `设 甲、乙 : 型。`
- **跨篇显式承接（`续篇 ... 承设 [源篇]`）**：多篇联贯卷册中，普通 `续篇` 仍默认从空白所设起篇（保持非追溯性与既有单篇契约）；仅当篇头显式写 `续篇 <id> [标题] 承设 [源篇ID] [格 n]。`（英文 `carry`）时，才从紧邻前篇或指定已封存篇承接所设上下文、所承导出的词（过滤 `Reach::In` 私有项；若源篇 `设` 或携带记法引用了私有项则显式拒收 `E-GEN-CARRY`）、依赖记法与优先序规则（带循环检测）；`篇` 上写 `承设` 报 `E-GEN-CARRY`。全部 8 条误读拒收、事务性回滚、`--expand` 出处标注（`承自 <源篇>`）与双版 `FaceId`/`RootId` 逐位一致均完整保持；`VerifiedChapter.carried_from` 进入 `surface_conventions_sha256` 域分隔摘要（无承设篇零哈希变化）。
- `改 今 为 数继 今; P`：在 `P` 里，凡说到 `今` 的词都改说 `数继 今`。可以一次改几件：`改 甲、乙 为 v、w; P`。陈述里不能改前提，证明里可以。
- `例曰 名 : P 证 := …。` 拿出一套东西，满足到此为止所设的全部，并且 `P` 也成立。它说明这些前提不自相矛盾；`P` 是一个反面的结论时，它就是反例。

**补什么，只看名字。** 降阶之前，程序把每一句按名字写全，此后与手写的无异（测试逐字节比较过两者的 `RootId`）。定义承它说到的所设；律另外承所有立着的前提，用没用到都算；一样也没说到的定义和句式，不承什么，篇末之后照旧可用。从不按型去找，也不猜。

从第一个 `设` 起，`wen_general check 文件 --expand` 把每一句写全了印出来：承了什么、出处、证明没有用到哪些前提、有没有例子说明所承的能同时成立、依赖了哪几条没有证明的公设。`例曰` 若自带参数，或依赖没有证明的公设，不算这样的例子。

**读者可能接到别处，就拒收**（`E-GEN-AMBIGUOUS`；名字用错、改了等于没改，报 `E-GEN-CARRY`）。型只在这里比较，展开、计算后相同就算同类。报错写明有哪两种读法，各该怎样写。

1. 更近处有同类的变量：`∀ (年 : 数), 有鱼`、`∀ (年 : 数), 明年 有鱼`。写 `改 今 为 年; …` 或 `改 今 为 今; …`。句式自己带进来的变量也算。变量没有写型，由程序推出来再比；推不出，要作者写。那个变量若自己已在这句话里另有位置，读者不会弄混，不受此限：`∃ (某 : 人), 甲欠 某`（`甲欠 (父 某)` 仍拒收），`某 欠甲`，`改 甲 为 某; 有欠`（`有欠` 也说到同是人的 `乙`）。用 `置` 起了名字的一句话，也不算这样的变量。年份若和别的数量共用 `数`，说到几桶、几斤的句子也会被当成两可；请给年份另立一型，如 `立型 年|Year : Type 0 | 构 元年|first : 年 | 构 次年|next (前 : 年) : 年。`
2. 前面一段已经改指别处，后面又说到它，没有标明：`(明年 无鱼) ∧ 有获`。直说 `今` 也一样，`(明年 水位) < 水位` 也一样。用括号括进去，或写 `改 今 为 今; …`。中间已用 `今年` 说回来的，不受此限：`(明年 无鱼) ∧ (今年 有鱼) ∧ 有获`。
3. 前面改过，后面又从它算起另改一次：`(明年 有鱼) ∧ (改 今 为 数继 (数继 今); 无鱼)`，`(明年 有鱼) 则来年 无鱼`。后一句外面写上 `改 今 为 今; …`（或用 `今年`），就从原来的算；常用的句式可把这一步写进正文，如 `记法 前缀 后年 〔P〕 := 改 今 为 今; 改 今 为 数继 (数继 今); 〔P〕`。并列的两处改成同一个值，怎样读都一样，就不拒收：`(明年 无鱼) ∧ (明年 有获)`。
4. 改过的一段里再改一次：`明年 (明年 有鱼)`。外层改成的值里有一个任取的变量时，从改过的算起：`改 今 为 年; (有鱼 → 明年 有鱼)`、`改 今 为 隔 + 今; (有鱼 → 明年 有鱼)`。可是在这样的一段里写 `改 今 为 今`（如用了 `今年`），既可说原来的今年，也可说那一年，仍拒收；把外层的值照写一遍，也不改变这一点。改成的值里说到另一件，里面又把那一件改指别处，同样拒收：`改 甲 为 乙; 改 乙 为 丙; 有欠`。两件同时改，写进同一个 `改`。
5. 改过的一段里，有话不随着改，读来却像也改了：
   - 没有说到 `今` 的整句，不管是明写的，还是藏在所用的词里的，如 `明年 (大旱 ∧ 有鱼)`、`明年 (有鱼 ∧ 饥 己)`、`明年 (有鱼 ∧ 水位 = 0)`。这个词是怎样造的，读者从句子里看不出，所以都算：藏在一个定义里（`明年 旱而有鱼`，要把这个词拆开来写），填进参数才成句，前一篇立的，从公共库 `引` 来的，用 `立型` 立的，或事先用 `置` 起了名字的；
   - 事先用 `置` 定下、值里说到 `今` 的变量（`置 旧 : 数 为 今` 除外，它就是用来说原来的 `今`）；
   - 直说 `今`，或 `今` 的另一个叫法，或从 `今` 算起的同类的数。
6. 改过的一段到哪里为止，没有标明，后面又跟着没有说到 `今` 的整句：`明年 无鱼 ∧ 大旱`。把前一段用括号括起来，或把 `大旱` 写到前面。`明年 (无鱼 ∧ 有获) ∧ 大旱` 里括号已标明，`明年 无鱼 ∧ 今年 有获 ∧ 大旱` 里 `今年` 已标明，都不拒收。
7. 改了等于没改：写在句中的 `改`，每一件都要有地方说到。写在句式里的，至少一件；值里有句式外的变量的，也要有地方说到。
8. 后来又设一件同类的东西，而前面已有词承了旧的。型是一类东西或一种说法的（以 `Type`、`理境` 结尾），不受此限。

一对括号里的变量声明各算一句，不与后文牵连。句式里有的词，照它写在句中的次序与填进空格的话一起来读，不照展开后的次序；报错会说是「这个句式」。

**只提醒，不拒收。** 有些话可能正是作者的本意，展开里另起一行写「留意」：说了 `某` 却没有一处说到它（`∀ (某 : 人), 有获`）；一个词的定义里已把 `鱼` 改指 `兽`，后面的话说的仍是 `鱼`；改过的一段里或它后面说到某个变量的话，如 `明年 (∃ x, 病 x ∧ 有鱼)`，不随着改；一次改了几件，有的话只说到其中一件，如 `改 今、处 为 数继 今、彼; (有鱼 ∧ 水深)`。改过的一段里说两件东西是不是同一件，如 `明年 (有鱼 ∧ 王 = 甲)`，这也许本来就不随年份变，也许不是。前提里的留意，印在所设那一栏。

**哪些地方不承。** `立型`、`立据`、`推曰` 不承接所设，说到就拒收。`立据` 里用了 `改` 的，补了什么会在展开里印出；`立型`、`推曰` 里用了 `改` 而补进了话，就拒收。`例曰` 的参数和证明也不能靠所设。用了 `省境` 的句子若承了什么，也拒收，因为它会按型找到补进来的名字。证明不受上面八条约束：它读作什么都行，反正要证的是陈述那一句。

**管不到的。** 上面八条是一次次复查查出来的误读，不是误读的全部；拿不准时，以展开里的全文为准：把它编译回来，和原句是同一句话（测试 `the_expansion_compiles_to_what_it_expands`）。已知还放过去的有：用 `析` 写成的整句，和用 `今` 的另一个叫法写的 `改 今 为 此年`。自己说定了年份的词（`定义 起初 : 理境 := 改 今 为 0; 元年`）写在 `明年` 里不拒收，它说的总是那一年。词的名字里若含着所设的名字（把词叫作 `今有鱼`，再写 `明年 今有鱼`），程序看不出名字的意思，仍照改，只在展开里写明；宜换个名字。直接写出年份的话（`在 丰年 x`），不算改了 `今`，后文说的仍是 `今`。它在改过的一段里若没有说到 `今`，照第 5 条拒收，要写到那一段之外。两件东西之间写死的关系（`邻 此塘 彼塘`）不会随着改 `今` 而变。出处是作者自己写的，程序只印不查。例子只说明所设不自相矛盾，不说明它们合乎事实。

---

## 5. `推曰`（派生推理规则）与传递 `Posited` 拒收契约

- 语法：`推曰 rule_name 依 theorem_name [(p1, p2, ...) := template]。`
- 硬门禁：
  1. **存在性与内核核验**：`theorem_name` 必须在本篇前文或已入库 `Store` 中存在，且通过 `WenLiLaw` 核验；
  2. **传递 `Posited` 零容忍（已实现）**：不仅拒绝直接为 `Body::Posited` 的声明，还沿真实 `Xing` DAG（`visit_locals` / `visit_items` / `visit_imports`，覆盖 `sig` 与 `body`、本篇与跨篇已入库单元）**传递遍历完整依赖锥**，发现任一 `Body::Posited` 祖先即拒收（`E-GEN-RULE-UNPROVED`），并在错误信息中点名根公设；
  3. **自定义展开式审计**：禁止重复参数、未声明槽、未使用参数（`E-GEN-RULE`）；展开式必须实际引用所声称的 `theorem_name`；展开式引用的每一项同样执行传递 `Posited` 检查（`E-GEN-RULE-UNPROVED`），包括 `析` 各支的构造子和它调用的推法。因此这些在登记时都必须已有定义（`E-GEN-RULE-UNKNOWN`），不能先写推法再补 `立据`，推法也不能调用自己；
  4. **防伪前提推导（G6）**：逐个检查所依定理的每个 `Prop`（`level_is_always_zero`）型前提参数，若在证明体中未被实际引用（`has_var == false`），拒收 `E-GEN-RULE-UNUSED-HYP`。
- **G7 等价判定同步执行传递 `Posited` 审计**：`compare_definitions_with_proof`（`PropositionallyEquivalent` 分支）同样遍历所给证明定理在 `Store` 中的完整传递依赖锥，任一直接或间接 `Body::Posited` 依赖（同篇或跨篇）一律拒收（`E-GEN-CMP`），绝不将含公设证明冒充为 `DING`。

---

## 6. 意图保持交付包（`GeneralBundle`）与双版 `FaceId`/`RootId` 契约

- 每个封存单元（`VerifiedChapter`）均包含：
  - 内核身份：`face: FaceId`、`root: RootId`（由 `daoli-wen-ti` 对两带规范 DAG 计算 SHA-256）、`wall_bits`、`stratum`；
  - 双版规范文本：`canonical_zh_wenz`、`canonical_en_wenz`；
  - 独立回读证明标志：`dual_edition_verified: bool`——每次封存均从**空库**分别以 `Skin::Zh` 与 `Skin::En` 全量重解析并经 `WenLiLaw` 核验入库，逐篇比对 `id`、`FaceId`、`RootId` 全部逐位相等；
  - 完整表层上下文：`verbatim_chapter_source`、`notations_after`、`precedence_after`，以及 `GeneralBundle` 上的 `active_notations`、`active_precedence`、`active_derived_rules`、`active_instances`（`InstanceEntry.instance_mask` 保留 `{{...}}` 掩码、`signature` 规范化印出 `{{x : T}}`）与确定性哈希 `surface_conventions_sha256`（域分隔符 `"WEN_SURFACE_CONV_V1"`；仅当 `active_instances` 或章节 `instances_after` 非空时追加 `b"INSTANCES_V1"` 域分隔哈希，无典例篇保持历史哈希零变化）。
- **G2 表层漂移检测（`compare_bundles`）**：当两份交付包所有章节 `FaceId`/`RootId` 完全相同而记法/定读/推法任一不同时，显式置位 `kernel_identical_but_surface_divergent == true`。
- **G7 四态认知区分（`EquivalenceVerdict` → JSON）**：
  - `DefinitionallyEquivalent` / `PropositionallyEquivalent`（零传递 `Posited`）→ `DING`（定）
  - `WitnessedDivergence`（良型输入经 WHNF 归约为不同非 `Prop` 构造子）→ `BEI`（悖）
  - `AgreedOnSamplesOnly` / `Unresolved`（有限样例一致或零样例或未归约）→ `WEI`（未），**严禁冒充 `DING` 或 `QUE`**。
- **事务性回滚**：`GeneralSession::compile` 中任一句解析、降低、核验或双版回读失败，均完整回滚记法、定读、推法、词表与 `Store` 至调用前快照，杜绝失败草稿污染后续章节。

---

## 7. Level-0 → Level-1 分层元理论边界

依据已通过零公理 `Init`-only 核验的 [`formal/Dao/Core/Structure/SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)（`#[]` 公理）：

1. **良基分层即唯一确定（正向）**：
   - `rankedImpliesWellFounded` / `rankedImpliesAcyclic`：若依赖图存在严格递减的自然数分层函数 `rank : Term → Nat`（`uses t u → rank u < rank t`），则定义系统良基且无环；
   - `wellFoundedUniqueValuation`：在良基依赖图上，一旦基元（`IsPrimitive`）取值固定，满足同一组局部方程 `DefSpec` 的语义赋值唯一确定；
   - `wenNativeStratumGraph`（`wenNativeStratumRanked` / `wenNativeStratumWellFounded` / `wenNativeStratumAcyclic`）：将《文》的四层结构「`形/名`（基元）→ `体/面` → `理/律` → `验/证`」形式化为严格无环的分层依赖图。
2. **封闭与自指不可能性（负向）**：
   - `totalFinDefGraphHasCycle` / `acyclicFinDefGraphHasPrimitive`：任何有限非空无环定义系统**必然保留未定义基元**，否则必现定义环（`circularSystemNonUniqueValuation` 给出同方程双解见证）；
   - `cantorSelfEncodingObstruction` 与 `noTotalSelfTruthPredicate`：任何对否定封闭的布尔代码空间 `eval : Code → Code → Bool` 均**不可能**在内部计算自身的全称对角真值谓词。
3. **对 `WEN-CORE-SPEC-V1` 的工程约束**：
   - **Level-0（本文范围）**：负责对象语言项、归纳类型、等式推理、`记法`/`句曰`/`定读` 表层糖、双版封存与基础核验（`daoli-wen-ti` + `daoli-wen-li` + `daoli-wen-skin`）。
   - **Level-1（元理论层）**：对 Level-0 性质的全局断言（如「核验器自身可靠性」「特定层 `k` 的元定理证书」「跨表层约定下的语义等价或分离」）须在更高层（如 `stratum k+1` 或独立元理论如 Lean `Dao.Core.*`）中陈述与核验；Level-0 内部**不**引入全局反射真值谓词、无界自引用定义或全自动反射 `eval`。
   - **表层约定与内核面分离**：如 `TransformDynamicsBridge` 视角下，相同 `FaceId`/`RootId` 配不同表层约定（`Conv`）可致后续章节分叉（G2），这说明**仅靠内核面摘要不能充当含表层约定的精确续写证书**——故 `GeneralBundle` 必须同时携带规范内核图与完整表层约定快照。

---

## 8. 诚实边界：已实现 vs. 开放欠账

| 能力 | 当前状态 | 证据 / 备注 |
|---|---|---|
| 零公理 `WenLiLaw` 核验、`#![no_std]`、`#![forbid(unsafe_code)]` | ✅ 已实现 | `daoli-wen-ti`/`daoli-wen-li`/`daoli-wen-skin` |
| 完整依赖类型、`Ind`/`Rec`、`SelfInd`、宇宙多态 | ✅ 已实现 | `general_compiler.rs` Trial Stone 1–2 |
| **原分层 Level-1 依赖型 `Xing` PTS 元理论（原 `XingDependentMeta.lean`, `c230cb506b`, Rank-0 `#[]`）** | ♻️ 已退役（核心演算已并入 [`XingUnifiedMeta.lean`](../../../formal/Dao/Core/WenSemantics/XingUnifiedMeta.lean)，见证与引理迁入 [`XingEnvBoundary.lean`](../../../formal/Dao/Core/WenSemantics/XingEnvBoundary.lean)） | 已将 `fixNotConvSort`（限 `EnvWf` + `SigClosed` 下特定项 `fix (x : Sort 0). x`）、`polySigWfExample`、`impredicativePropPiWitness`、`wallJoinIdem`/`wallMaskToBits_*`、`LevelLe`/`maxComm`、`instUnivId`、`wallTaintMonotonicMulti` 与 `convWallPreserved` 迁入 `XingEnvBoundary.lean`；注意 `XingUnifiedMeta.uXingSubjectReduction` 携带更强的良构前提（`EnvWf` 含字段宇宙上界与大消去门控，`SigWf` 含 `SigDeclOrdered` 与 `noAxiomLi`），不直接覆盖原分拆模型的较弱前提版本，原文件与分拆专有引理完整存档于 `refs/salvage/xing-legacy-meta-pre-retire-20261225` |
| **原分层 Level-1 归纳与依赖消去元理论（原 `XingInductiveMeta.lean`, `eb829900ed`, Rank-0 `#[]`；含原 L0 `CoreKernelMeta.lean`）** | ♻️ 已退役（核心演算已并入 [`XingUnifiedMeta.lean`](../../../formal/Dao/Core/WenSemantics/XingUnifiedMeta.lean)，见证与引理迁入 [`XingEnvBoundary.lean`](../../../formal/Dao/Core/WenSemantics/XingEnvBoundary.lean)） | 已将 `naiveSubstBreaksTyping`（独立简型 L0 演算）、`nonPositiveInductiveRefutesConsistency`（独立 `NegHasType` 演算 + 语义反驳）、`propLargeElimBreaksProofIrrelevance`（直接基于 `XingUnifiedMeta`）、`unsafePropEnvNotWf`、`nonRecFieldAccepted`、`boolPolarityTagSeparated`、`strictPosSelfDirect`、`fieldSpecIsStrictPos`、`instLevelPreservesLeq`、`wallLe_iff_join_eq`、`wallJoin_never_clears_bits` 迁入 `XingEnvBoundary.lean`；`XingUnifiedMeta.uXingSubjectReduction` 前提更强（见上行），独立 L0 主体归约/弱化/代换定理与原分拆模型专有引理留存于 `refs/salvage/xing-legacy-meta-pre-retire-20261225` |
| **纯「理」壁伴随语料 [`xing_dependent_and_noether_laws.gwen`](../../../wen/examples/general/xing_dependent_and_noether_laws.gwen)** | ✅ 已核验（Wave 3 新增） | `wall_bits=0`、`stratum=0`、`pure_li=true`、`dual_edition_verified=true`（`face=6e4f5cb1c5643315`、`root=724401675af60fd4`），形式化 `XingLevel` 限阶律与阶代换保值律、交换子闭于李括及离散诺特定理与破缺反例 |
| **Gen-2 现役 `Xing` 描述性归纳元理论与集合模型相对一致性栈（Line A：[`XingDesc.lean`](../../../formal/Dao/Core/WenSemantics/XingDesc.lean) · [`XingDescTyping.lean`](../../../formal/Dao/Core/WenSemantics/XingDescTyping.lean) · [`XingDescCheck.lean`](../../../formal/Dao/Core/WenSemantics/XingDescCheck.lean) · [`AczelUniverse.lean`](../../../formal/Dao/Analysis/Logic/AczelUniverse.lean) · [`XingConsistency.lean`](../../../formal/Dao/Analysis/Logic/XingConsistency.lean) 及子模块 · [`audit_kernel0_inductive_coverage.py`](../../../wen/scripts/audit_kernel0_inductive_coverage.py)）** | ✅ 已接入 `main`（含 `Sort 0..5` 纯「理」+ 混墙零污染 + 15/15 `wenCoreDescEnv` 相对一致性） | Rank-0 `#[]` 零公理核心 3 模块覆盖柯里化依赖归纳族 `IndDesc`（参数/索引望远镜、依赖构造子字段、受检 `Hidden` 定义、语法作用域/声明阶门控 `IndDescWf`、格式级严格正性与参数一致性 `indDescAlwaysStrictlyPositive` / `indDescAlwaysParamUniform`）、含类型化函数 `η` 与索引 `ι` 的 `DHasType`/`DEqTm`、去域擦除合流 `erConvChurchRosser`、在 `DescEnvWf`/`DescEnvTypesWf`/`DescSigWf`/`DescSigDefsWf`/`DCtxWf` 前提下的型有效性、`dSubjectReductionTypedIota`、显式 `DTypeInj` 下的主体归约 `dXingSubjectReduction`，以及符号阶判定器与双向核验器 `dWhnfFuelSound`/`dConvFuelSound`/`dInferFuelSound`/`dCheckFuelSound`；Rank-1 仅用 `Init` 标准三公理（`[propext, Classical.choice, Quot.sound]`、零 `Mathlib`、零 `sorryAx`）的 `AczelUniverse` 构造 `Sort 0..5` 商化 Aczel 集合宇宙与索引归纳族构建器，`XingConsistency`（及 5 个子模块）在 `ZFCSet.{5}` 中为纯 `WallMask.li`（不含 `fix`）受限 `Sort 0..5` 片段证明声明层/受限核验器/未改版核验器一致性及混墙零污染定理（`PureLiEnvWf 5` + `PureLiSigWf 5` + `ConstInstLevelsOk`、`xingPureLiConsistent`/`xingPureLiMixedConsistent`、`xingCheckerBoundConsistent`/`xingCheckerBoundMixedConsistent`、`SmallEnvSig1`/`SmallEnvSig2` 下的 `xingCheckerConsistent`/`xingCheckerConsistent2`/`xingCheckerMixedConsistent`），并给出三组非空洞见证：5 族 `concreteEnv` 见证、`mixedCastAndYunFalseSig`（含宇宙多态 `cast.{0..3}` 与 `WallMask.yun` `False` 公理）及 `mixedSmallYunFalseSig` 混墙见证，以及覆盖全部 15/15 `wenCoreDescEnv` 旗舰归纳族的 `wenCoreCheckerConsistent2`；另在 [`DcertWasmParser.lean`](../../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/DcertWasmParser.lean)（*已于 2026-12-27 归档*，`#[]` 零公理）完成 `DCERT\x01` 二进制帧/UTF-8/AST 结构的经验证 WASM 1.0 解析器（`dcertParserWasm_refines_parseDcertSpec`，3,110 B 零导入零浮点，3 引擎 73 组差分对齐）。**诚实边界**：`XingConsistency` 仍受 `Sort 0..5`、`noRecRef`、`ConstInstLevelsOk` 与 `SmallEnvSig2`（`tmLevelsLe 2`）界线约束；超越 `Sort 5` 的无界宇宙、强规范化、与 Rust `daoli-wen-li` 的源码精化以及全量 μCIC 类型核验器的经验证 WASM 替换均未证/未做。Line B（`XingEtaMeta` + `XingParamIndMeta`）已完整存档于 `refs/salvage/xing-eta-paramind-line-b-20261225`（`051fc0b846`），其 Nederpelt 反例 `untypedAnnotatedEtaBreaksCR` 已采收至 [`XingEnvBoundary.lean`](../../../formal/Dao/Core/WenSemantics/XingEnvBoundary.lean)。 |
| **冻结 Gen-1 Level-1 `Xing` 锚点（[`XingUnifiedMeta.lean`](../../../formal/Dao/Core/WenSemantics/XingUnifiedMeta.lean), `f8dab18b55`, Rank-0 `#[]`）** | 🔒 冻结锚点（不再新增特性；继续支撑既有桥、36 共享向量与第四内核收据） | 合一 `Pi`/`Fix` + `Ind`/`Rec` + 局部 `let`-透明 `CtxEntry := bind \| defn` 与 `UParStep`（`β + ζ + ι + δ_local + δ_const`）；`uParStepDiamond`、`uConvChurchRosser`、`uWeakening`、`uSubstPreservesTyping`、`uInstUnivPreservesTyping`、`uWallTaintMonotonic`、`uLocalLetTransparencyWitness`、`uXingSubjectReduction`、`uFixInLiWallRefused`/`uFixInYunWallAccepted`/`propLargeElimGateRefused`、可计算 `uEvalStep`/`uWhnfFuel`/`uConvFuel`/`uInferFuel` 与 `uWhnfFuelSound`（`WITH_AXIOMS=0`；2177 常量是 `418f43e692` 修正之前的计数）。不含函数 `η`、归纳族参数与指标；`uConvFuel` 判「相等」时必可转换（[`uConvFuelSound`](../../../formal/Dao/Core/WenSemantics/XingConvSound.lean)，定义体不闭合时一切项皆可转换故判「是」为空洞，判「否」不证明不等）；`uInferFuel` 给出的类型必合类型规则（[`uInferFuelSound`](../../../formal/Dao/Core/WenSemantics/XingInferSound.lean)，前提是签名、归纳类型与上下文都良构，给不出不证明无类型）；[`XingEnvBoundary`](../../../formal/Dao/Core/WenSemantics/XingEnvBoundary.lean) 证明三条准入条件缺一空类型即有闭项，并新增 Nederpelt 反例 `untypedAnnotatedEtaBreaksCR`（说明域标注 `λ` 上无类型 `η` 破合流）。作为 Gen-1 冻结锚点保留给既有桥接、36 共享向量与 `nanoda_fourth_kernel_receipt.json`（4/4 当前）；新元理论演进一律在 Gen-2 `XingDesc*` 上进行。 |
| **52 用例 `Xing` 差分对齐套件（[`xing_differential.rs`](../../../wen/crates/daoli-wen-referee/tests/xing_differential.rs) · [`xing_parity_probe.rs`](../../../wen/crates/daoli-wen-referee/examples/xing_parity_probe.rs), `1928520189`）** | ✅ 已实现（Wave 4 汇合） | `pure_li_referee_agreed=26`、`wall_gated_checked=8`、`negative_rejected_as_expected=18`、`mismatches=0`（裁判只在纯 `理` 26 例与墙门控 3 例中运行；其余 23 例只核对原生栈的拒收码）；覆盖宇宙阶、透明 `let`、标准归纳族、亚单例 `Prop` 大消去、`Wall::YUN`/`FixOutsideYun`、4 位污点与 `LiError` 精确拒收码 |
| **有界有限载体反例综合器（[`counterexample.rs`](../../../wen/crates/daoli-wen-probe/src/counterexample/mod.rs) · [`counterexample_synth.rs`](../../../wen/crates/daoli-wen-probe/tests/counterexample_synth.rs), `e28c846329`）** | ✅ 已实现（Wave 4 汇合，限 5 族有界载体） | `#![no_std]` + `alloc`、`#![forbid(unsafe_code)]`、零浮点；5 族穷举迭代加深（最小 `n = 2, 2, 2, 3, 2`），在 `minimal_n - 1` 逐一验证无解，发射 5 份纯 `理` `.gwen` 与 `#[]` 零公理 Lean 4 片段 |
| **General 《文》 ↔ `Dao` 零公理跨核桥（[`wen/bridges/general/`](../../../wen/bridges/general/general_bridges_ledger.json), `399f568467` 起）** | ✅ 已实现（现有多少座桥、多少导出锥，以 `general_bridges_ledger.json` 为准） | [`GeneralCorpus.lean`](../../../wen/bridges/general/export/GeneralCorpus.lean)（`import Init`，零 `axiom`/`sorry`）与 `GeneralGuard.run`；从 Wave 4 首版的 `7` 座桥 / `183` 导出锥、Wave 6 的 `46` 座 / `417` 锥扩展而来（含 [`FiniteLogReadableBridge.lean`](../../../wen/bridges/general/FiniteLogReadableBridge.lean) 3 座双向 `FiniteLog` 桥） |
| **`.gwen` 主写作面 ↔ `.wenz` 规范交换 IR 边界、`daoli-wen-m0`（`--gwen`/`--wenz`）与 `daoli-wen-native-wasm` Op 4 `gwen_source`** | ✅ 已规范化（与 `gwen-wiring` 通道并行落地） | 见本文第 0 节；`workbench.html` 视图一「文」与视图二「懂」统一面向 `.gwen` |
| Rust `daoli-wen-li` → `rustc`/LLVM TCB 精化、一般无穷域等价/反例判定与外部实证试次 | ⏳ 未实现 / 外部待验（开放） | `XingUnifiedMeta` 是单独的 Lean 模型，与 `daoli-wen-li` 的 Rust 源码之间没有精化证明，只有有限用例对照；`rustc`/LLVM TCB 也未覆盖；任意程序等价与反例综合在一般意义下不可判定；非线性 PDE Sobolev 弱解与外部试次 `L5`/`L10`/`L11` 仍敞开 |
| `记法`（前/中/后缀）、`句曰`（mixfix + 绑定变量槽 `〔定 x〕`/`〔定 x : T〕`）、`定读`（DAG + 环拒收 + A1） | ✅ 已实现 | G1–G6 + `b2b_upgrades.rs` 回归测试 |
| 承接上文（`设`、`改`、`例曰`），支持单篇与显式跨篇 `续篇 ... 承设 [源篇]`，按名字补全，两可就拒收 | ✅ 已实现 | 见 4.1；[`stated.rs`](../../../wen/crates/daoli-wen-gwen/tests/stated.rs)（62 例）+ `b2b_upgrades.rs` |
| `问读`（Catalan 枚举 + 内核等价类划分） | ✅ 已实现 | G3 五读回归测试 |
| `回填核对`（一般参数抽象 + 偷步拒收） | ✅ 已实现 | G5 回归测试 |
| `推曰`（零无证公设 + G6 闲置前提拒收 + 展开式审计） | ✅ 已实现 | G6D–H + Trial Stone 5 |
| **传递 `Posited` 审计**（`推曰` + 展开式 + `PropositionallyEquivalent`） | ✅ 已实现 | 覆盖同篇与跨篇 `Store` DAG，见 Trial Stone 5 |
| **`Sem` 等式/同余与重写糖**（变长 `同传`、多元 `同映`、`于 <ctx>` 上下文重写/传输、`换 [...]` 序列链） | ✅ 已实现 | 保留显式 `(@ ...)`、6 参回退、规则 A1 中间步歧义拒收与双版一致，见 `b2b_upgrades.rs` |
| `引` 取用公共库（原有 `.wenz` 单元与 `.gwen` 公共篇） | ✅ 已实现 | 见 §3.0；[`library_import.rs`](../../../wen/crates/daoli-wen-gwen/tests/library_import.rs) |
| `拆 ... 得` 可读解包糖（单构 0/1/2/3+ 字段、参数化非索引非递归、右嵌套二元积） | ✅ 已实现 | 依赖动机、多构造子、递归或带索引归纳类型仍显式拒收 `E-GEN-UNPACK`（须用显式 `析 … 归`） |
| 确定性局部隐式参数 `{x : T}` / `{x}`（含构造子字段、局部高阶隐参、`@` 显式关闭与规则 A1 零猜测拒收） | ✅ 已实现 | `b2b_upgrades.rs` |
| **作用域内典例解析 Tier B2**（`{{x : T}}` + `典例`/`inst_def`，有界无环链式合成 + 菱形 `def_eq_ground` 一致性、`MAX_INST_DEPTH=8`/`MAX_INST_NODES=64`/`MAX_INST_CANDIDATES=32`、`INSTANCES_V1` 条件哈希、`carry` 拒收、`引` 仅 `Reach::Out`） | ✅ 已实现（Tier B2 有界） | [`instances.rs`](../../../wen/crates/daoli-wen-gwen/src/instances.rs) / `instances_b1.rs` / `instances_b2.rs`；无 `outParam`、无优先级排序，菱形 `Prop` 冲突报 `E-GEN-INST-AMBIGUOUS` 并显式提示 `WenLiLaw` 无定义级证明无关性 |
| **工程底座拆包、`WLZ1` 压缩、缓存、`wen-lsp` 与 P3-A `daoli_verified_xing.wasm`** | ✅ 已实现 | 拆出 `daoli-wen-gwen`（`WLZ1` 内嵌 `.wenz` 库 `270,318 B`，`daoli_wen_native_wasm.wasm` `2,420,407 B` / `-29.7%`）；线程局部 bootstrap 缓存、`wen_m0 check-gwen` SHA-256 磁盘缓存与零依赖 stdio LSP `wen-lsp`；纯 `理` 实战篇 [`workflow_lattice_spec.gwen`](../../../wen/examples/general/workflow_lattice_spec.gwen)；`Acc` 式带索引亚单例大消去与对称 `Lam/Lam` η 转换；第四核回执 `nanoda_fourth_kernel_receipt.json` 刷新为 `4/4` 当前（`20,511` 声明）；Lean 发射 P3-A [`daoli_verified_xing.wasm`](../../../history/verified-wasm-experimental-20261227/wen/spec/verified_xing_wasm_manifest.json)（*已于 2026-12-27 归档*，`5,858 B`，`20` 导出函数，零导入零浮点，3 路 `1,226` 用例 + `23` Rust 向量零失配，仅覆盖墙/阶/闭项/Sort-Pi 片段，全量 μCIC WASM 替换仍未构建） |
| 双版 `Skin::Zh`/`Skin::En` 空库回读 `FaceId`/`RootId` 校验 | ✅ 已实现 | 每个 `VerifiedChapter` 封存即验 |
| `GeneralBundle` + `surface_conventions_sha256` + G2 检测 + G7 四态 JSON | ✅ 已实现 | `bundle.rs` / `json.rs` |
| 类型类 `outParam` 推导与实例优先级排序 | ⏳ 未实现（开放） | 当前 Tier B2 仅支持有界无环链式合成（`MAX_INST_DEPTH = 8`、`MAX_INST_NODES = 64`、`MAX_INST_CANDIDATES = 32`），显式拒绝 `outParam` 猜测与优先级排序，所有隐式/子目标元须确定性求解 |
| **`析` 模式匹配 Tier 1 + Wave 2 携带子句**（缺支点名构造子、可选尾部 `ih` 省略 `nf`/`nf+nr`、嵌套构造子模式、单条尾部 `_` 通配、多目标 `析 a, b { ... }`、`携 (h1, h2)`/`generalizing`、`MetaCtx` 动机推断） | ✅ 已实现 | `b2b_upgrades.rs`；死旧 2-binder `拆` 路径已移除，`拆 ... 得` `UN1`–`UN6` 不变；纯 `Tm::Rec` 编译（无 Axiom K） |
| 任意形状归纳类型的 `拆`（含索引、多构造子、递归或依赖动机） | ⏳ 未实现（开放） | 目前显式拒收 `E-GEN-UNPACK`，须改用显式 `析 … 归` |
| 宇宙多态函数的样例试算（`compare_definitions` / `compare_definitions_at_levels`） | ✅ 已实现 | 经 `MetaCtx` 推断宇宙阶并新增显式 `compare_definitions_at_levels`；规则 A1 对歧义 `max` 与无约束/幽灵 `Sort u` 拒收 `E-GEN-CMP`（提示改用 `compare_definitions_at_levels`）；两侧在相同具体阶上经 `kernel_def_eq_probe` 独立校验，`Prop`（`Sort 0`）留 `Unresolved`/`WEI`，`AgreedOnSamplesOnly` 仍标 `WEI`（见 `general_compiler.rs`） |
| Level-0 自举元核验器（在《文》内部自证 `WenLiLaw` 可靠性） | 🚫 受分层边界限制 | 依 `SelfReferenceBoundary.noTotalSelfTruthPredicate`，须在 Level-1 进行 |
| **零 TCB 策略 Tier 1 / Tier 2a**（`反`/`rfl`、显式列表 `简证`/`simp`、Peano `≤ 64` + 有界 `i128` FM `算证`/`omega`、`由证 { ... }` 顺序块与 `归 x { ... }` 动机省略） | ✅ 已实现（Tier 2a 有界） | `tactics.rs` / `tactics_wave1.rs` / `tactics_wave2.rs`；无全局 `@[simp]`、无 `整`（`ring`）、无完整 tactic monad |
| 通用 `tactic` monad / 全局 `@[simp]` / `整`（`ring`） / 一般整数 `omega` | ⏳ 未实现（开放） | 超出当前 Tier 2a 有界零 TCB 策略范围 |
