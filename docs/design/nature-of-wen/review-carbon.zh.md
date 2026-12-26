# 独立跨模型代码现实审计与无包袱演进蓝图审阅（Gemini 4 Carbon · High）

> **审阅身份：** Gemini 4 Carbon (High) · 独立跨模型审阅（`@review-carbon`）  
> **日期：** 2026-12-17  
> **独立性声明：** 本审阅在严格隔离条件下独立完成——未读取任何其他模型的并行审阅稿，未运行重型构建或修改任何现役源码；全部结论均直接取自对当前工作树实际 Rust / Python / Lean 源码、[`cutover_verify.py`](../../../wen/scripts/cutover_verify.py)、[`verify_bridges.py`](../../../wen/bridges/verify_bridges.py) 及只读盘点脚本 [`retirement_inventory.py`](../../../wen/scripts/retirement_inventory.py)（`--counts`）的逐行核查。  
> **红线锚定：** 严守 [`AGENTS.md`](../../../AGENTS.md)、[`docs/LOOP.md`](../../LOOP.md) 及红牌禁区 [`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)（附加 [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105) 装置级停机纪律与 [`DE-32`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L153) 反盲目清仓失忆纪律）。

---

## 零、核心审阅裁决（Executive Verdict）

对照总定论蓝图 [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md) 与 [`KERNEL-0-PLAN.zh.md`](../wen-unification/KERNEL-0-PLAN.zh.md)，把设计理想放到仓库真实 `.rs` / `.py` 源码前逐行对账后，本审阅给出五项硬核事实裁决：

1. **「`daoli-wen-ti` + `daoli-wen-li` 约占 `KERNEL-0` 80% 可直接复用」存在明显高估——真实无毒可直迁比例约为 `~52%`（`~2,080 / 3,994` 行）：**
   - 真正干净、可直接复用的核心肌肉集中在 [`daoli-wen-li`](../../../wen/crates/daoli-wen-li/src/lib.rs) 的 NbE 求值器、`O(1)` 原生栈迭代释放器（`Edge<Cut>` + `reap`）、宇宙层级 `imax` 判定器、双向判型与递归子望远镜闭包，以及 [`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/src/lib.rs) 的 `no_std` `Sha256`、`Fuel` 计步器、DAG 后序去重编号器与 `Lin` 独占借用预演层。
   - 其余 **`~48%`（`~1,914` 行）深度绑死在「多条目单元 `Zi` 寻址」与旧元数据上**，且暗藏 **6 处与原生《文》直接冲突的结构性病灶**：① `FaceId` 哈希的是整包单元而非单条目，引用靠单元内位置序号 `ItemIdx(u16)`；② `Store` 以 `BTreeMap<FaceId, Zi<N>>` 单根存储并硬拒 `DuplicateFace`（无法表达「同一面挂多个独立证明根」）；③ **设定（`Body::Posited`）无任何唯一标识 `PositId`**（两条同类型同墙的独立单条目观察会算出**完全相同的 `FaceId`**，直接撞墙或坍缩为同一常量致 `甲 = 乙` 可凭 `refl` 证出）；④ `Wall(u8)` 是 5 比特粗掩码（含 `运/归`），准入只查 `inferred <= declared`（允许虚报墙）且硬禁跨单元导入任何 `闻` 条目（`ImportOfWen`）；⑤ **核内完全没有规范字节解码器（`decode`）**，仅在内存 `Rc<Sealed<N>>` 上对原像做单向哈希；⑥ `Xing` 仍有 **15 个变体**（含 `Fix`、`Ind`/`SelfInd` 混入项层及 6 种内/外引用分裂），而非 `KERNEL-0` 的 7 种项。
2. **`daoli-wen-core`（`4,447` 行）在 Crate 级别是「带毒依赖」，严禁直接 `Cargo` 依赖或整包拷贝：**
   - [`daoli-wen-core/Cargo.toml`](../../../wen/crates/daoli-wen-core/Cargo.toml#L8) 直接依赖 [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs)（现役 `9,084` 行、12 种 `DeclKindV2`、字符串 `PrecondHeader`），一旦引入即污染整个原生工作区。
   - 更致命的是，[`daoli-wen-core/src/lean_export.rs`](../../../wen/crates/daoli-wen-core/src/lean_export.rs#L282-L287) 存在**破坏抽象屏障的真实漏洞**：对 `DeclKindV2::Def { val, .. }` 忽略 `transparent: false`，把所有封闭定义一律导出为透明 Lean `def`；且对带墙条目直接整条剔除（`ExclusionReason::Tainted`，`L77-78`），而非按 `KERNEL-0 §4–5` 抽象为显式设定前提望远镜。`daoli-wen-core` 中唯一值得提取的仅有 [`coalesce.rs`](../../../wen/crates/daoli-wen-core/src/coalesce.rs#L239-L311) 约 `220` 行纯整数 `EarnsCoalescence` 杠杆算法（且须修补树遍历未去重 DAG 共享节点与硬编码 `c_drift = 0` 两处缺陷）。
3. **[`10-conclusions`](10-conclusions-and-native-wen.zh.md#L92-L102) 资产清点表漏掉了现役真正脱离 `kernel-v2` 的两块高价值原生资产，同时低估了「零代码新建区」：**
   - 漏计资产一：[`daoli-wen-skin`](../../../wen/crates/daoli-wen-skin/src/lib.rs)（`3,374` 行，`no_std`，运行时零 `kernel-v2` 依赖）已实现核外 `SkinSideTable`、`.wenz` 双向无损打印与文言签名双读者歧义拒判（`readings == 1`），约 **`75%` 可复用**——但必须先切除其**按会话全局登记次序分配归纳族 `tag` 的致命污染**（[`elab.rs:542-548`](../../../wen/crates/daoli-wen-skin/src/elab.rs#L542-L548) 使同一归纳族在不同加载次序下 `FaceId` 漂移！）及私有重复求值器 `engine.rs`。
   - 漏计资产二：[`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/lib.rs)（`5,264` 行，`no_std`，零 `kernel-v2` 依赖）已实现器官三的核心骨架（`Pool`、`usage`、`shift` 带洞弱余律、`recognize`、`situation` 设定抽象、`proofs` 同面双根、`speak` 无赢家前沿、`verdict` 四值复核），约 **`80%` 可复用**——但需删掉其因 `wen-ti` 不支持多根而被迫全文粘贴的 95 行安全门副本 [`twin_gates`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L113-L208)。
   - **零代码新建区（`0%` Rust 实现）：** 规范字节双向编解码器、净室第二检查器（Key 2）、**器官二（`SerialStream` 四元组键控 / `CoverSite` 粘合 / `ScopedCharts` 有损闭面追踪 / `Cut` 不可逆模态）**、**器官四（`Prior₀` 哈希握手与决前 `验路` 正交探针）**、**器官五（`验` 设定挂接可执行现实回执自动降级 `定 → 缺` 及真语义三票 `开维`）** 在 Rust 侧目前全部为 **`0%`**，绝不可误判为「改改旧核就能凑齐」。
4. **任何「原地直接改旧包 / 直接改 `mirror_core.py`」的做法都会立即炸毁现役门禁（已查出 5 把硬锁）：**
   - 特别是 [`mirror/shengsheng_thermometer.py`](../../../mirror/thermometer/shengsheng.py#L52-L60) 在运行时对 `mirror/mirror_core.py` 与 `mirror/action_gate.py` 做 **SHA-256 冻结校验**（锁定 `MIR-RRI-2` 诚实败绩，见 `L2349-2365`）；直接修改这两个文件会当场打红 `cutover_verify.py` 的 `mirror_unittest_suite`！同理，`NativeCorpus.lean`（`8.09 MB`）+ `.wenc` 双源锁、`daoli_kernel_wasm.wasm` 冻结哈希锁、`.lean` 落点防火墙与 `check_anchor_registry.py` 均要求采用**净室旁路新建 + 绞杀榕（Strangler-Fig）双跑切换**。
5. **最大架构自毁风险警示（防 `kernel-v3` 膨胀）：**
   - 切勿把 [`10-conclusions`](10-conclusions-and-native-wen.zh.md#L50-L57)「把 `SerialStream.lean` 长成语言一等结构」误做成**塞进受信核判型器的新原语**！一旦把 `CoverSite`、`ScopedCharts`、`Cut` 或回执脚本塞入受信核，就当场重蹈 `daoli-kernel-v2`（12 种声明 + [`StageOpenCert`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L1278-L1328) 只验 `Pi/App` 浅层语法外壳、连 `∀ x : True, True` 都放行）的覆辙。**铁律：受信核（器官一）只认 7 种项 + 3 种条目 + 精确设定集合；器官二/四/五全部作为核上受控降维器（Layer 2）与标准库归纳定义实现，产出的每一条判断与带洞余律都化归为规范字节过双核检查。**

---

## 第一部分：代码现实复用审计（Code-Reality Forensic Reuse Audit）

### 1.1 `HEAD` 实时基线盘点（`retirement_inventory.py --counts` 实测）

在当前工作树基线（`cda2dfaf77` 之后）运行只读盘点 [`wen/scripts/retirement_inventory.py`](../../../wen/scripts/retirement_inventory.py) `--counts`，现役真实账目如下：

- **条目形态数：** 原生栈 `4` 种（定义/归纳/律/设定）；`daoli-kernel-v2` 内部 `12` 种 `DeclKindV2`、输入 `9` 种 `DeclInputV2`。
- **库副本数（`4` 套分裂真源）：** `wen/wen-core`（`.wenc`）、`wen/wen-native`（由 `.wenc` 生成的 `.wenz`，`31` 单元 / `1,097` 条目 / `541` 律 / `539` 纯律）、`daoli-wen4-elab/src/prelude.rs::install_wen4_prelude_v2`、`daoli-wen4-goal/src/prelude.rs::install_goal_prelude_v2`。
- **文本读者数（`5` 套独立解析器）：** `daoli-elab`、`daoli-wen-core`、`daoli-wen-skin`（`.wenz`）、`daoli-wen-skin::classical`（文言签名）、`daoli-wen4-elab`（`.wen4`）。
- **包总数与受信路径代码量：** `wen/` 下共 **`28` 个 Rust 包**（主工作区 [`wen/Cargo.toml`](../../../wen/Cargo.toml) `26` 个 + 独立工作区 `daoli-kernel-v2-wasm`、`daoli-wen4-exec` `2` 个）；受信路径 Rust 源码高达 **`14,653` 行**（`daoli-wen-ti` `1,692` + `daoli-wen-li` `2,302` + `daoli-wen-referee` `1,575` + `daoli-kernel-v2` `9,084`）。
- **旧 `.wen4` 历史包袱：** [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) 仅 `84 / 256` 核对原句（`172` 条骨架/模板，`DE-27`）；[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 仍存 `368 / 4,038`（`9.11%`，其中 `wen4-kernel` `194 / 785 = 24.71%`）静默子句丢弃与 `482` 次回落读零（`DE-28`）。

---

### 1.2 逐模块解剖 `daoli-wen-ti` + `daoli-wen-li`：为什么「80% 复用」实为 `~52%` 净肌肉 + `~48%` 结构债

`daoli-wen-ti`（`1,692` 行）与 `daoli-wen-li`（`2,302` 行）合计 `3,994` 行，全部满足 `#![no_std]`、`#![forbid(unsafe_code)]`、零浮点数、零外部第三方 crate，工程卫生极佳。但将每一文件逐行对照 `KERNEL-0` 与 [`10-conclusions`](10-conclusions-and-native-wen.zh.md) 器官一规格，真实可复用边界如下：

#### A. 可直接迁入新核的干净模块（合计 `~2,080` 行，`~52%`）

| 现役文件与精确结构/函数 | 行数 | 审计结论与直迁价值 |
|---|---:|---|
| [`daoli-wen-ti/src/sha256.rs`](../../../wen/crates/daoli-wen-ti/src/sha256.rs) (`Sha256`) | `151` | **100% 原样复用。** 零依赖纯 `no_std` SHA-256，可直接作规范字节面/根哈希原语。 |
| [`daoli-wen-ti/src/types.rs`](../../../wen/crates/daoli-wen-ti/src/types.rs#L6-L96) (`FaceId`, `RootId`, `LawId`, `Local`, `Fuel`, `BudgetExhausted`) | `~85` | **原样复用。** `Fuel::charge` 基于 `checked_sub`，预算耗尽时不发生半截扣减，天然适配 `wasm32` 与四结局分离。 |
| [`daoli-wen-ti/src/yun.rs`](../../../wen/crates/daoli-wen-ti/src/yun.rs#L316-L436) (`check_acyclic`, `closure`, `Numbering::run`) | `~125` | **算法原样复用。** 非递归三色 DFS 环检测 + 按子节点内容序的后序 DAG 哈希驻留（hash-consing），且带 `NonInjectiveEncoding` 碰撞反查。 |
| [`daoli-wen-ti/src/store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs#L601-L677) (`Lin` 预演层思想) | `~75` | **机制复用（改键到单条目）。** `Lin<'a, ...>` 持有 `&'a mut Store` 独占可变借用，写操作落入局部 `overlay`，丢弃即零残留回滚，物理杜绝试探态污染主库。 |
| [`daoli-wen-li/src/level.rs`](../../../wen/crates/daoli-wen-li/src/level.rs#L19-L288) (`Level`, `Norm`, `level_leq`, `level_eq`, `level_is_always_zero`, `level_can_be_zero`) | `288` | **98% 原样复用。** 完整 Lean 4 `0 / succ / max / imax / param` 判定器，深度上限 `256`、`imax` 右侧参数枚举上限 `32`、全程扣减 `Fuel`。 |
| [`daoli-wen-li/src/nbe.rs`](../../../wen/crates/daoli-wen-li/src/nbe.rs#L57-L315) & [`L456-L731`](../../../wen/crates/daoli-wen-li/src/nbe.rs#L456-L731) (`Env`, `Spine`, `Val`, `Clo`, `Edge<Cut>`, `reap`, `eval`, `whnf`, `conv`, `quote`) | `~620` | **核心瑰宝（~85% 复用）。** 语法用 de Bruijn index、值域用 de Bruijn level + 环境闭包（零移位展开）；`Edge<Cut>` 工作表循环析构（`L149-311`）保证 `10^5` 深 DAG 在 `O(1)` 原生栈空间释放；`conv_` 含惰性 `δ` 短路（`L580-589`）与完整 `β ζ δ ι Π-η`。 |
| [`daoli-wen-li/src/check.rs`](../../../wen/crates/daoli-wen-li/src/check.rs#L17-L188) (`Ctx`, `sort_of`, `check`, `infer`) | `~155` | **~85% 复用。** 值域上的双向类型检查，剥除 `Fix`、`Ind`/`SelfInd` 与内/外引用分裂后极度紧凑。 |
| [`daoli-wen-li/src/inductive.rs`](../../../wen/crates/daoli-wen-li/src/inductive.rs#L25-L108) & [`L336-L512`](../../../wen/crates/daoli-wen-li/src/inductive.rs#L336-L512) (`IndInfo`, `IndInst`, `Tel`, `TelKind`, `rec_type`, `tel`, `iota`, 大消去判准 `L149`) | `~260` | **高价值复用（适配描述式归纳输入）。** 用 `Clo::Tel` 惰性望远镜合成 Lean 4 参数序（`params · motive · minors · indices · major`）递归子类型与 `ι` 归约，无需显式构建巨型语法树，且对合成出的 `rec_type` 回读重跑 `sort_of` 自检（`L162-167`）。 |
| [`daoli-wen-li/src/probe.rs`](../../../wen/crates/daoli-wen-li/src/probe.rs#L27-L75) (`Readback`, `infer_closed`, `conv_closed`) | `~75` | **接口与实现直接复用。** 只读暴露核自身求值器供核外 `懂 / 说` 查询，绝不准入任何条目，从根源消除核外重写求值器的语义漂移。 |

#### B. 若盲目照搬会直接毒化原生《文》的 6 处结构耦合与隐患（合计 `~1,914` 行，`~48%` 必须重写/切除）

1. **隐患一：单元级寻址（`Zi` + `ItemIdx`）而非条目级内容寻址（[`types.rs:21-35`](../../../wen/crates/daoli-wen-ti/src/types.rs#L21-L35)、[`yun.rs:74-307`](../../../wen/crates/daoli-wen-ti/src/yun.rs#L74-L307)、[`nbe.rs:29-40, 357-415`](../../../wen/crates/daoli-wen-li/src/nbe.rs#L29-L40)）**
   - 现役 `FaceId` 承诺的是整包 `CandidateZi`（所有 `Reach::Out` 条目按 `ItemIdx` 排列后的联合哈希），跨单元引用写为 `Import { face: FaceId, item: ItemIdx }`，同单元引用写为 `ItemRef { item: ItemIdx }`。
   - **后果：** 同一个定义放进不同分组单元，或单元内增删一个无关条目，其引用身份即全部失效；且连带迫使 `Xing` 分裂出 `Ext`/`ItemRef`、`ExtCtor`/`ItemCtor`、`ExtRec`/`ItemRec` 6 个冗余变体，并在 `daoli-wen-dong` 里留下 `Reach::In` 内部辅助项无法被余律引用的死角（[`DESIGN.md:396-397`](../../../wen/crates/daoli-wen-dong/DESIGN.md#L396-L397) `真异假`、`继非零`、`继单` 撞地板）。
2. **隐患二：单根 `Store` 硬拒 `DuplicateFace`，阻断「同面多根」（[`store.rs:324, 474, 550`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324)）**
   - `admit_ning` 第 `324` 行写死：`if view.contains(cand.face_hash()) { return Err(CommitError::DuplicateFace(...)); }`，且 `Store.units` 为 `BTreeMap<FaceId, Zi<N>>`。
   - **后果：** 违背 `KERNEL-0 §2.4` 与器官一「同一面允许挂接多个独立证出的根」的设计；更迫使核外 [`daoli-wen-dong/src/verdict.rs:113-208`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L113-L208) 把私有的 `admit_ning` 整段粘贴了 95 行造出 `twin_gates` 旁路！
3. **隐患三（健全性/身份碰撞陷阱）：`Body::Posited` 缺少唯一设定标识 `PositId`（[`node.rs:33-41`](../../../wen/crates/daoli-wen-ti/src/node.rs#L33-L41)、[`yun.rs:438-465`](../../../wen/crates/daoli-wen-ti/src/yun.rs#L438-L465)）**
   - 检查 `encode_meta`（`yun.rs:438-465`）：一个设定条目被哈希进 `FaceId` 的字段仅有 `sig`、`Body::Posited (2)`、`role`、`reach`、`wall.bits()`、`stratum`、`univ_params`——**没有任何区分不同观察实例的 `PositId`！**
   - **后果：** 若流式对话中先后进入两条同类型、同为 `验` 墙的独立观察设定（如两次传感器读数 `x : Nat` 与 `y : Nat`），各自封成单条目提交时**算出完全相同的 `FaceId`**（第二次提交直接报 `DuplicateFace` 崩溃；若复用该 `FaceId`，则两次独立观察在核内坍缩成同一个常量，`x = y` 凭 `refl` 即可伪证！这正是 `KERNEL-0 §2.4` 所警告的事故，现役 `wen-ti` 尚未修复）。
4. **隐患四：5 比特粗墙 `Wall(u8)` + 宽松不等式 `!inferred.le(m.wall)` + `ImportOfWen` 一刀切封死（[`wall.rs:14-25`](../../../wen/crates/daoli-wen-ti/src/wall.rs#L14-L25)、[`store.rs:354, 376-380, 416-431`](../../../wen/crates/daoli-wen-ti/src/store.rs#L354)）**
   - `Wall` 仍是 5 比特（`验/愿/闻/运/归`），既不能回答「这个结论究竟依赖哪几条具体经验设定」（无法支撑器官五按单条失效回执精准降级 `缺`），又在 `store.rs:416` 只检查 `inferred ⊆ declared`（允许条目虚报未用到的墙），且在 `store.rs:376` 同单元依赖传播时直接采信 `target.wall` 声明值。
   - 同时 `store.rs:354` `ImportOfWen` 禁止任何跨单元引用 `闻` 设定，导致核外辨认器连「把 `闻` 设定当作显式假设生成带洞条件余律」都无法通过 `Store::lin` 复核。
5. **隐患五：零规范字节解码器（[`yun.rs`](../../../wen/crates/daoli-wen-ti/src/yun.rs)、[`xing.rs:126-204`](../../../wen/crates/daoli-wen-li/src/xing.rs#L126-L204)）**
   - 现役 `encode_canonical` 只向 `Vec<u8>` 写入局部节点字节供 `Sha256` 与去重表使用；**整个 `wen-ti` + `wen-li` 不存在从 `&[u8]` 解码出条目的反序列化器**，内存结构全靠 Rust API `Yun::push_node` 构造并用非线程安全的 `Rc<Sealed<N>>` 持有。不补齐自足规范字节编解码器与四结局（`Malformed / Rejected / Unsupported / BudgetExhausted`），双钥匙读同一份字节无从谈起。
6. **隐患六：字面 `Π` 项严格正性扫描器与核内冗余元数据（[`inductive.rs:110-335`](../../../wen/crates/daoli-wen-li/src/inductive.rs#L110-L335)、[`xing.rs:34,43`](../../../wen/crates/daoli-wen-li/src/xing.rs#L34)、[`law.rs:98,174-189`](../../../wen/crates/daoli-wen-li/src/law.rs#L98)）**
   - `inductive.rs` 前半部（`admit_ctor` / `literal_params` / `positivity` / `self_app` / `mentions_self` 共 `~225` 行）仍在一般项语法上做字面 `SelfInd` 扫描（正是 `DE-29` 同类风险高发区），应按 `KERNEL-0 §2.3` 替换为**参数不变性由格式强制保证的 `IndDesc`**；
   - `Xing::Fix`、`Role::{Ti,Yong,Lv}`、`Reach::{Out,In}`、`stratum: u16`、`EpochState`（`Delta::Tui`）与可变计数 `MdlEntry`（`direct_face_uses`）须全部移出受信核。

---

### 1.3 逐模块解剖 `daoli-wen-core`（`4,447` 行）：Crate 级污染与 3 处隐藏腐坏

[`10-conclusions`](10-conclusions-and-native-wen.zh.md#L95) 将 `daoli-wen-core` 的 `coalesce`、`lean_export` 与双射皮列为「部件复用」。实际源码核查表明：**只能手工抽取算法思想到新净室包，绝对禁止在 Cargo 依赖图中引用 `daoli-wen-core` 或照搬其源码文件**：

1. **Crate 级 `kernel-v2` 硬耦合（[`daoli-wen-core/Cargo.toml:8`](../../../wen/crates/daoli-wen-core/Cargo.toml#L8)）：**
   - `daoli-wen-core` 全量依赖 `daoli_kernel_v2::{ConstId, DeclKindV2, DeclV2, Env, Term, PrecondExpr}`。其 `skin.rs`（[`L27-73`](../../../wen/crates/daoli-wen-core/src/skin.rs#L27-L73)）更把 `格/stratum`、`前/pre`、`细化/refines`、10 个字符串前提关键字（`域含..喻账`）、`述/quote`、`运/Eff` 全部焊死在 `KEYWORD_PAIRS` 中。双射皮的干净实现早已在 [`daoli-wen-skin`](../../../wen/crates/daoli-wen-skin/src/lib.rs) 中完成，无需也不应回退去碰 `daoli-wen-core/src/skin.rs`。
2. **`lean_export.rs` 的三处实质缺陷（[`daoli-wen-core/src/lean_export.rs`](../../../wen/crates/daoli-wen-core/src/lean_export.rs)）：**
   - **缺陷 A（击穿封闭定义抽象屏障，`L282-287`）：** `DeclKindV2::Def { val, .. } => emit_header(..., "def", ...)` **直接忽略 `transparent: bool` 字段**！在《文》核内被 `立封`（`transparent: false` / `Body::Hidden`）严密封死、禁止 `δ` 展开的非命题定义，导出到 Lean 后全部变成了可任意展开的透明 `def`，破坏了核与 Lean 导出之间的封装一致性。
   - **缺陷 B（切除全部带设定条目，`L77-78`）：** `!decl.taint.is_pure_s1()` 直接被 `ExclusionReason::Tainted` 拒之门外，无法验证任何立在 `验/愿/闻` 设定上的推演链条（原生版必须将设定依赖锥抽象为 Lean 显式全称前提参数，零 `axiom` 导出）。
   - **缺陷 C（全局可变 `ConstId` 命名与 `Quote` 注释擦除，`L263, 508-525`）：** 依赖全局字符串名与自增 `ConstId`，不支持「同一 `FaceId` 指定特定 `RootId` 导出」（`two_roots_one_face`），且把 `Term::Quote` 擦除成 Lean 注释 `/- wall4_quote -/`。
3. **`coalesce.rs` 的算法可取之处与两处移植陷阱（[`daoli-wen-core/src/coalesce.rs`](../../../wen/crates/daoli-wen-core/src/coalesce.rs)）：**
   - **可抽取净资产（`~220` 行逻辑）：** `MemberCosts`（`L235-265`）、`measure_leverage`（`L275-311`）及 `zeroLeverageAliasNotOptimal`（`inline_cost <= uses` 零杠杆别名硬拒门，`L421-427`），全程精确 `u64` 零浮点运算。
   - **移植陷阱 1（树计数 vs DAG 共享爆炸，`L122-157`）：** `count_with` 对递归 `Term` 树做无记忆遍历；迁到 `KERNEL-0` 的去重 DAG 节点表上时，必须明确区分 **DAG 唯一节点成本** 与 **展开树成本**（加 `(FaceId, Local)` 访问表），否则共享子项会导致指数级重复计费。
   - **移植陷阱 2（硬编码 `c_drift = 0`，`L13-14`）：** 对纯数学库压缩 `c_drift = 0` 合法；但若照搬到器官五（外部碰撞后的经验算子 `凝结`），把跨情境漂移代价当成 `0` 会直接放过脆弱过拟合算子（见 [`SYNTHESIS.zh.md §3.5(4)`](SYNTHESIS.zh.md#L102)）。原生版必须将 `c_drift: u64` 作为显式输入参数纳入 `EarnsCoalescence` 判定：`def_cost + uses * c_ref + c_drift < inline_cost`。

---

### 1.4 漏计高价值原生包（`skin` / `dong`）与旧栈病灶、`mirror/` 冻结锁核查

1. **[`daoli-wen-skin`](../../../wen/crates/daoli-wen-skin/src/lib.rs)（`3,374` 行，`~75%` 复用，须切除 2 处暗病）：**
   - **重大发现（会话次序污染 `FaceId`）：** [`daoli-wen-skin/src/elab.rs:542-548`](../../../wen/crates/daoli-wen-skin/src/elab.rs#L542-L548) 与 [`table.rs:78, 209-212`](../../../wen/crates/daoli-wen-skin/src/table.rs#L78) 将每个归纳族的 `Xing::Ind.tag` 赋值为 `self.table.inductive_count() + self.inductives`！这意味着**同一个独立归纳族，在空表里编译（`tag = 0`）与先加载 `Nat` 后再编译（`tag = 1`），会得到完全不同的 `FaceId`**！这直接破坏了内容寻址的次序无关性。迁入原生版时必须彻底废除全局自增 `inductives` 计数器，改用写在源里的可选区分号 `NominalTag`（[`KERNEL-0-PLAN C1`](../wen-unification/KERNEL-0-PLAN.zh.md#L79)）。
   - **重复求值器债务：** `daoli-wen-skin/src/engine.rs`（`465` 行）私自维护了一套用于 `析` 展开的迷你类型推导与归约器，应统一改调新核只读探查口 `probe::{infer_closed, conv_closed}`。
   - **文言皮边界：** `src/classical/`（含 `readings.rs` 全切分枚举、`readings == 1` 唯一读法门禁）严格契合切片 2 `STOP` 结论——保留为**显式受控签名的无括号双射视图**，绝不向开放自然古文扩权（守 `DE-23`）。
2. **[`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/lib.rs)（`5,264` 行，`~80%` 复用，须清退 3 处过渡补丁）：**
   - `pool.rs`（统一 de Bruijn 原语 `rebind`）、`telescope.rs`、`usage.rs`、`shift.rs`、`recognize.rs`、`situation.rs`、`proofs.rs`、`speak.rs`、`verdict.rs` 已把器官三「证/懂/说」打磨出坚实的 `no_std` 原型。
   - 迁入单条目新核时须：① **删除 [`verdict.rs:113-208`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L113-L208) 的 `twin_gates` 粘贴副本**（新核原生支持同面多根）；② 将 `ItemAt { face, item }` 简化为单条目 `FaceId`（同时自然消除 3 条语料律因 `Reach::In` 内部项导致的 `InteriorItem` 地板限制）；③ 将 `situation::support` 的核外依赖锥遍历改为直接读取核准入时算出的精确 `posit_cone`，并补齐 `shift.rs` 中仅剩的两处 `DongError::NotYet`（未绑定入口与非 `η`-long 体）。
3. **旧栈红牌病灶源码级确认（严禁任何一行流入新栈）：**
   - **[`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/env.rs) 的「假语义票据」：** 除 [`precond.rs:20-50`](../../../wen/crates/daoli-kernel-v2/src/precond.rs#L20-L50) 全是脱离证明项的裸 `String` 外，其 `StageOpenCert`（`开维` 三票检查，[`env.rs:1278-1328`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L1278-L1328)）只检查 `section_prop` 的 `whnf` 是任意 `Term::Pi`，以及 `gap_prop`/`gluing_prop` 的 `whnf` 是任意 `Pi` 或 `App`——**传入 `∀ x : True, True` 与 `Eq True trivial trivial` 即可骗过核内三票准入！** 这证明把复杂高层协议塞进受信核只会造出虚假安全感；原生版 `开维` 必须作为标准库里的真实依赖类型结构（直接编码 `∀ s, proj (embed s) = s` 与 `FiberSplit` 见证类型）交由通用判型器严格核验。
   - **`daoli-wen4-elab`（[`elab.rs:129, 145-150, 3663-3695, 4482`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs#L129)）：** 第 6 路轨迹模板与 `TheoremRoute::RelationalSkeleton`（`172/256` 非保真根源，`DE-27`）——彻底隔离。
   - **`daoli-wen4-exec`（[`ast.rs:348`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/ast.rs#L348)、[`parser.rs:2011, 2409`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/parser.rs#L2011)、[`wasm_emit.rs:2027`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/wasm_emit.rs#L2027)）：** `ExecStmt::NoOp(String)` 与未绑定变量静默读 `0`（`368/4,038` 丢弃，`DE-28`）——彻底隔离（已于 Phase C-2 归档至 `wen/history/wen4-archive/`）。
   - **`daoli-cgg`（[`sitop_sketch.rs:731`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/sitop_sketch.rs#L731)）：** `prose_normative_s3` 关键词短路清空 `unmapped_tokens`（[`08-slice2 §4.2`](08-slice2-admission-test.zh.md#L105)）——彻底隔离。
4. **`mirror/`（器官六）现役代码核查与冻结锁发现：**
   - [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py#L42-L101)（`CheckedReceipt` 严分 `INDEPENDENT_DUAL_KERNEL` / `EMPIRICAL_EXTERNAL` / `UNVERIFIED_PROSE`，零裸 `assert`、零浮点）与 [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py#L71-L120)（`probe_observation_split`、`K(z)` 期限检查）代码干净，可直接承接器官五/六的回执联动。
   - **关键红线锁：** [`mirror/shengsheng_thermometer.py:52-60, 2349-2365`](../../../mirror/thermometer/shengsheng.py#L52-L60) 硬编码校验 `mirror/mirror_core.py` 与 `mirror/action_gate.py` 的磁盘 SHA-256（防篡改 `MIR-RRI-2` 败绩基线）；且切片 3（[`09-slice3`](09-slice3-blind-guardrail-test.zh.md#L10-L18)）已证伪静态公理匹配探针 `Arm4`。因此器官六必须以**只增旁路模块**接入 `mirror/`，严禁触碰 `mirror_core.py` 与 `action_gate.py` 字节，严禁引入静态公理豁免规则（守 `DE-24`）。

---

### 1.5 现役资产对账总表（Clean Reuse vs. Refactor vs. Sever vs. Net-New）

| 器官 / 目标能力 | 现役代码来源 | 净复用率 | 可直接提取的干净结构 | 必须切除的耦合/腐坏 | 需全新编写的部分（`0%` 现成） |
|---|---|---:|---|---|---|
| **器官一：极小受信双核 + Lean 导出** | `daoli-wen-ti` + `daoli-wen-li`（迁入新包） | **`~52%`** (`~2,080` 行) | `Sha256`, `Fuel`, `Numbering`, `Lin`, `Level`, `nbe` (`Val`/`Clo`/`Edge<Cut>`/`reap`), `check`/`infer`, `Tel`/`iota`, `probe` | 单元级 `Zi`/`ItemIdx`、单根 `DuplicateFace`、无 `PositId`、5 比特粗墙与 `ImportOfWen`、`Fix`/`Role`/`Reach`/`stratum`/`MdlEntry`、字面 `SelfInd` 扫描 | 自足规范字节 `encode/decode`、3 条目格式（含描述式 `IndDesc`、`PositId`、精确 `posit_cone`、同面多根）、**净室第二检查器（Key 2）**、共享图 `opaque`+抽象前提 Lean 导出器 |
| **器官二：原生串行动力学层（`SerialStream`）** | 仅 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 形式规格 | **`0%`** (Rust) | Lean 侧 0 公理规格定理作语义靶 | 严禁复用 `cgg` `prose_s2` 或 `.wen4` 骨架解析器 | **100% 新建：** 四元组 `(Cover, w_t, Prior₀, Alt)` 显式绑定表层与求值器、`CoverSite` 交叠粘合/环戾显影、`ScopedCharts` 有损闭面字段守卫、`Cut` 不可逆模态类型隔离 |
| **器官三：受控活皮与「证/懂/说」** | `daoli-wen-skin` + `daoli-wen-dong`（净化迁入） | **`~78%`** (`~6,700` 行) | `.wenz` 解析/打印、`SkinSideTable`、`classical` 唯一读法签名皮、`Pool::rebind`、`usage`/`shift`/`recognize`/`situation`/`proofs`/`speak`/`verdict` | `skin` 全局自增归纳 `tag` 与私有 `engine.rs`；`dong` 95 行粘贴门 `twin_gates` 与 `ItemAt`/`Reach::In` 地板；**严禁依赖 `daoli-wen-core`** | 单条目 `FaceId` 侧表 + `UnitManifest`、受控无括号动力学句式（对接器官二）、补齐 `shift` 两处 `NotYet` |
| **器官四：跨主体同步与决前探针** | `SerialStream.lean` + `thermometer.py` 局部思想 | **`~10%`** | `probe_observation_split` 离散分裂核查思路 | 废除连续伪度量 $\prod\lambda_k$ 与未知维万能探针幻想 | **90% 新建：** `Prior₀` 集合哈希握手协议（失配即停在先验分岔）、不可逆 `Cut` 前已知敏感维极小正交区分探针生成器（`验路`） |
| **器官五：现实回执绑定与「演化回来」** | `coalesce.rs` 纯数学 + `receipt_adapters.py` | **`~15%`** | 整数 `EarnsCoalescence` + `zeroLeverageAlias`、`CheckedReceipt` SHA-256 校验 | 切断 `daoli-wen-core` / `kernel-v2`（尤其废弃假三票 `StageOpenCert`）、修复 DAG 重复计数与 `c_drift=0` 硬编码 | **85% 新建：** `验` `PositId` ↔ 可重跑外部回执锚点表、回执失败/过期自动重开 `定 → 缺`、库内真类型三票 `解字 → 开维 → 凝结(+c_drift) → 退` 闭环 |
| **器官六：非信任 `S2` 敞镜前端** | `mirror/`（冻结核心，旁路扩展） | **`~75%`** | `sketch_bridge.py` 保守弃权、`receipt_adapters.py`、`thermometer.py`、`PATH=""` 纯标准库架构 | **严禁改 `mirror_core.py` / `action_gate.py` 冻结字节**；严禁加 `Arm4` 静态公理洗白（切片 3 `STOP`） | **25% 新建：** 旁路模块 `mirror/native_wen_proposer.py`（标亮自由文流缺失的 `Cover / Prior₀ / Alt` 槽位生成受控四元组草稿，绝不自授 `GROUNDED`） |

---

## 第二部分：净室工作区/Crate 拓扑与绞杀榕（Strangler-Fig）无损演进架构

### 2.1 第一建筑原则：守住「极小核 vs 库与降维层」的防火墙

为彻底杜绝 `daoli-kernel-v2`「每加一个概念就往核里塞一种声明」的膨胀病，原生《文》在代码物理边界上实行**二元铁律**：

- **受信核（Layer 0/1：`daoli-wen-kernel` 与独立净室 `daoli-wen-check2`）只认 15 个基础构造：** 7 种项（`Sort, Var, Ref, Pi, Lam, App, Let`）、5 种宇宙层级（`Zero, Succ, Max, IMax, Param`）、3 种条目（`Def`、`Ind(IndDesc)`、`Posit`），加准入器算出的精确设定依赖集合 `posit_cone: BTreeSet<FaceId>` 与同面多根集合 `roots: BTreeMap<RootId, HiddenBody>`。**核内零字符串、零文法、零动力学栈、零外部 I/O。**
- **器官二/三/四/五全部位于核外（Layer 2/3）与标准库（`.wenz` / `.wenk` 条目）中：**
  - `CoverSite`、`CompatCocone`、`ScopedState`、`ChartOp`、`Verdict`（`定/缺/悖/未`）与真三票 `OpenDimCert`（含真正的类型等式 `∀ s, proj (embed s) = s` 与 `FiberSplit` 见证，而非 `kernel-v2` 的 `Pi/App` 外壳检查）全部是**库里的普通归纳族与定义**；
  - 受控四元组入口、`ScopedCharts` 压栈/有损封口检查、`Cut` 模态类型门、`懂/说` 搜索、`验路` 探针与现实回执失效降级，全部在核外 Rust 包中运行，且**它们产出的每一项非 `未` 结论（及每一条 `未` 带洞余律）都必须序列化为规范字节，同时通过 Key 1 与 Key 2 复核**。

---

### 2.2 净室 Crate 布局与严格单向依赖 DAG

在 [`wen/Cargo.toml`](../../../wen/Cargo.toml) 工作区内**旁路新增 5 个净室包**（共享 `wen/target` 编译缓存以避免在繁忙共享机器上重复编译工具链，但与旧包保持 **100% 零依赖隔离**），并在 `mirror/` 下新增 **1 个只读旁路 Python 模块**：

```text
wen/
├── crates/
│   ├── daoli-wen-kernel/     # [新建 · 受信钥匙 1] #![no_std], 0 依赖 (~2,600 LOC)
│   │   └── src/{lib,sha256,bytes,level,term,entry,nbe,check,inductive,store,probe}.rs
│   ├── daoli-wen-check2/     # [新建 · 受信钥匙 2（净室异族实现）] #![no_std], 0 依赖 (~1,000 LOC)
│   │   └── src/{lib,sha256,decode,level,subst,whnf,ind_rec,verify}.rs
│   ├── daoli-wen-lean/       # [新建 · 受信钥匙 3 导出器] #![no_std]+alloc, 仅依赖 kernel (~600 LOC)
│   │   └── src/{lib,dag_emit,opaque_seal,posit_telescope,namespace}.rs
│   ├── daoli-wen-stream/     # [新建 · 器官二 + 器官三受控活皮] #![no_std]+alloc, 仅依赖 kernel (~2,200 LOC)
│   │   └── src/{lib,keyed_quad,cover_site,scoped_charts,cut_modal,wenz_skin,classical_skin,side_table}.rs
│   ├── daoli-wen-inquiry/    # [新建 · 器官三懂/说 + 器官四探针 + 器官五回执演化] 仅依赖 kernel + stream (~3,800 LOC)
│   │   └── src/{lib,pool,telescope,usage,shift,recognize,situation,speak,verdict,prior_sync,precut_probe,receipt_anchor,evolve_coalesce}.rs
│   └── [现役旧包在 M0–M2 全程原封不动保持全绿：daoli-wen-{ti,li,skin,dong,referee}, daoli-wen-core, daoli-kernel-v2, daoli-wen4-*]
├── wen-k0/                   # [新建 · 原生真源库] 条目级规范源 + 单元清单 manifest.json + SerialStream 核心库条目
├── spec/kernel_vectors/      # [新建 · 合同向量] 独立预计算的十六进制规范字节正/负/变异测试向量
└── bridges/export/
    ├── NativeCorpus.lean     # [现役保持不动直至 M2 末原子切桥] (8.09 MB, 锁住 cutover_verify --static-only)
    └── Kernel0Corpus.lean    # [M0–M2 旁路共享图导出] (< 400 KB, 每个 FaceId 仅导出一次)

mirror/
├── [mirror_core.py, action_gate.py, wen4_bridge.py, thermometer.py, shengsheng_thermometer.py 原封不动]
└── native_wen_proposer.py    # [新建 · 器官六旁路] 纯 Python 3.11 stdlib, 零浮点/零裸 assert, 显影 (Cover, Prior₀, Alt) 缺口并桥接外部回执状态
```

#### 机械化「零污染依赖防火墙」（写入 `daoli-wen-kernel` 集成测试与 M0 门禁）

严禁 `daoli-wen-{kernel,check2,lean,stream,inquiry}` 的传递依赖闭包中出现任何旧包（`daoli-kernel*`, `daoli-wen-core`, `daoli-wen-ti`, `daoli-wen-li`, `daoli-wen-skin`, `daoli-wen-dong`, `daoli-wen-referee`, `daoli-wen4-*`, `daoli-elab*`, `daoli-goal`, `daoli-seed*`, `daoli-cgg*`），且 **`daoli-wen-check2` 与 `daoli-wen-kernel` 之间严禁互相依赖或共享任何内部 helper crate**（连 `sha256` 与 `level` 都各自独立实现，确保真正的算法正交：Key 1 用 NbE + 闭包望远镜，Key 2 用显式捕获避免代入 + 弱头归约）。

---

### 2.3 五把现役仓库硬锁与绞杀榕（Strangler-Fig）零中断通行协议

当前仓库有 5 个活跃 worktree 并发协作，且每次合入 `main` 必跑 `cutover_verify.py --static-only`。以下 5 把在源码中查实的硬锁决定了迁移期**每一步都不能踩线**：

| 现役硬锁（源码位置） | 踩线后果 | 绞杀榕零中断通行方案 |
|---|---|---|
| **锁 1：`MIR-RRI-2` 敞镜核心字节冻结锁**<br>[`mirror/shengsheng_thermometer.py:52-60, 2349-2365`](../../../mirror/thermometer/shengsheng.py#L52-L60) | 改动 `mirror/mirror_core.py` 或 `mirror/action_gate.py` 任一字节即触发 `MIR_RRI_2_INTEGRITY_OR_GOALPOST_DRIFT` | **只增不改：** 冻结上述两文件；器官六能力全部写在新建 [`mirror/`](../../../mirror/README.md) 旁路模块 `mirror/native_wen_proposer.py` 与 `receipt_adapters.py` 新增适配器函数中；现役 `wen4_bridge.py` Dual-WASM 锁（`L4`）原样保留。 |
| **锁 2：桥接台账静态 SHA-256 锁 + `.wenc` 双源检查锁**<br>[`cutover_verify.py:2453-2502`](../../../wen/scripts/cutover_verify.py#L2453-L2502) & [`verify_bridges.py:188-230, 287-298`](../../../wen/bridges/verify_bridges.py#L287-L298) | 提前删改 `wen/wen-core/*.wenc`、`daoli-wen-referee` 或 `NativeCorpus.lean` 会立即打红 `--static-only` 与 `wen-bridges-verify` | **M0–M2 双轨并存，M2 末单提交原子换桥：** M0–M2 期间 `daoli-wen-lean` 输出到 `wen/bridges/export/Kernel0Corpus.lean`（合法路径！）；待 27 条桥全部在共享导出图上验证通过后，在同一提交内同步更新 `verify_bridges.py`（去掉 `wen_core_file` 依赖、改读 `FaceId/RootId → Lean 声明` 映射表）、桥文件命名空间与 `bridges_ledger.json`，并演练一次一键回退。 |
| **锁 3：`.lean` 文件落点防火墙**<br>[`cutover_verify.py:167-176, 871-973`](../../../wen/scripts/cutover_verify.py#L171-L182) | 在 `formal/Dao/`、`wen/bridges/`、`wen/proofs/` 之外出现任何新 `.lean` 文件（哪怕测试夹具）直接硬失败 | `daoli-wen-lean` 的持久化导出固定放在 `wen/bridges/export/` 下；单元测试动态编译 Lean 时一律写入系统 `std::env::temp_dir()` 并在退出时清理（与 `verify_bridges.py:438` 一致），绝不向仓库树落影子 `.lean`（守 `DE-12`）。 |
| **锁 4：Rust 源码 Lean 锚点解析门**<br>[`formal/scripts/check_anchor_registry.py:41-48, 74-78`](../../../formal/scripts/check_anchor_registry.py#L41-L48) | `wen/crates/*/src/**/*.rs` 非 `#[cfg(test)]` 代码中若出现未在 `formal/Dao/` 声明的 `Dao.*` 标识符（如拼写随意的文档注释）即门禁失败 | 新包 `src/` 注释中引用的 `Dao.Core.*` / `Dao.Alignment.*` 名称必须 100% 精确对应 `formal/Dao/` 真实声明，每次提交前跑 `check_anchor_registry.py`。 |
| **锁 5：冻结初代 WASM 核与 `run_wen4_all.mjs` 25 道门**<br>[`cutover_verify.py:29-32, 609-628`](../../../wen/scripts/cutover_verify.py#L33-L36) & [`run_wen4_all.mjs:62-250`](../../../wen/tests/run_wen4_all.mjs#L62-L250) | 改动 `wen/web/dist/daoli_kernel_wasm.wasm` 或破坏现有 25 道门中任一消费者即阻断合入 | 初代包、`daoli_kernel_wasm.wasm`、`wen4-kernel/`、`wen4-compiler/` 与 Stage 2/3 自举门在梯子第 3/4 级建成前**冻结保留、不拆门**；新栈在 `run_wen4_all.mjs` 中新增独立门 `wen-k0-three-keys-gate` 与 `wen-k0-stream-evolve-gate` 并行受检。 |

---

### 2.4 遗产 Crate 明确退场触发器（Retirement Triggers & Salvage Protocol）

严格遵循 [`AGENTS.md §5–6`](../../../AGENTS.md#collaboration)、[`KERNEL-0-PLAN §0(7), §7`](../wen-unification/KERNEL-0-PLAN.zh.md#L21) 与 `DE-32`：**任何旧包绝不提前盲删，也绝不在替代门禁覆盖其原有抓错能力前退场**。每次退场均执行标准四步：`① retirement_inventory.py 确认非归档消费者清零 → ② git tag archive/wen-<slice> + refs/salvage/wen-<slice> 留存 → ③ Ren 逐项确认（R4） → ④ 干净临时检出空构建目录重放验证`。

| 退场批次 | 退场目标资产 | 精确退场触发条件（全部满足方可触发） | 暂不退场（冻结守门）的边界说明 |
|---|---|---|---|
| **第一批（M3 真源翻转点）** | `wen/wen-core/*.wenc`、`daoli-wen-core`、`daoli-wen-skin/tests/native_port/`、`wen-core-3kernel-gate` | ① `wen/wen-k0/` 从空库独立重放 100% 重建全部 `1,097+` 条目且通过 `kernel` + `check2` + `daoli-wen-lean` 三把钥匙；② 全部 27+ 条 `wen/bridges/` 在 `wen/wen-core` 不在场的干净检出中通过 `verify_bridges.py --require-fresh`；③ `daoli-wen-inquiry::evolve_coalesce` 在原生 DAG 上复现 `compression_tree_v1.json` 全部契约统计。 | `compression_tree_v1.json` 快照与历史 `.wenc` 封存至只读标签，不丢失任何考古可追溯性。 |
| **第二批（M3 紧随清理）** | 旧四层过渡包 `daoli-wen-ti`、`daoli-wen-li`、`daoli-wen-skin`、`daoli-wen-dong` 及翻译裁判 `daoli-wen-referee` | ① `daoli-wen-kernel`、`daoli-wen-stream`、`daoli-wen-inquiry` 完整通过原 `membrane_gates`、`li_gates`、`probe_gates`、`skin_gates`、`classical_gates`、`dong` 全套测试（含 `two_roots_one_face` 与空类型非均匀归纳参数永久回归测试）；② `daoli-wen-port` 跨库比对已改接新核面索引；③ `retirement_inventory.py` 显示上述 5 包外部消费者为 `0`。 | 一次性消减 **5 个过渡包** 与 `5,569` 行旧过渡受信/裁判代码（`wen-ti` + `wen-li` + `wen-referee`）。 |
| **第三批（并行表层收敛后）** | `daoli-wen4-elab/src/prelude.rs`、`daoli-wen4-goal`、第 6 路模板与 `RelationalSkeleton` 路由、字符串 `PrecondHeader`；随后 `daoli-kernel-v2` 及其 wasm 包装 | ① 旧 `.wen4` 84 条真类型定理迁入 `wen/wen-k0/` 并通过「改一前提则受检类型与 `FaceId` 必变」的语义变异测试；② 其余 172 条骨架/模板全部在平常入口如实降级为 `未（尚未形式化）` 并退出定理计数；③ 剩余工作台探针切至 `daoli-wen-kernel` WASM 后，`daoli-kernel-v2`（`9,084` 行）整体归档退场。 | **本轮明确冻结不退场项（守 `KERNEL-0-PLAN §7.3`）：** `wen4-kernel/`、`wen4-compiler/`、`daoli-wen4-exec`（Stage 2/3 自举门与 `mirror/wen4_bridge.py` Lock A 依赖）及初代 `daoli-{kernel,core,stage0,smt,elab,goal,spec,seed,cgg}`（`daoli_kernel_wasm.wasm` 冻结锁、SitOp 与 Lock B 依赖）保持冻结守门，留待梯子第 3/4 级（《文》自写检查器与 Wasm 编译器）完成后专项替换。 |

---

## 第三部分：具体模块边界、聚焦检验命令与里程碑硬门禁（M0–M3）

### 3.1 四大里程碑（M0–M3）交付物、模块边界与硬验收门禁

以下 M0–M3 与 [`10-conclusions §2.3`](10-conclusions-and-native-wen.zh.md#L106-L120) 的 Stage 0–3 严格一一对齐，同时织入绞杀榕无损切换条件与共享机器轻量验证纪律（[`AGENTS.md §6`](../../../AGENTS.md#verification)：日常只跑聚焦模块与 `--static-only`，`CARGO_BUILD_JOBS=2`、`LEAN_NUM_THREADS=1`，全量留到 M3 收官后跑一次）：

#### `M0` · 死地板：净室双核（`daoli-wen-kernel` + `daoli-wen-check2`）与共享图 Lean 导出（`daoli-wen-lean`）

- **模块边界与精确职责：**
  1. `wen/spec/kernel_vectors/`：先于代码冻结独立手算的十六进制规范字节向量（覆盖：3 种条目、描述式归纳族 `Plain/Rec` 字段、同类型双 `PositId` 区分、同面双根、精确 `posit_cone` 多报/少报拒绝、`DE-29` 非均匀参数空类型拒绝、截断/尾随畸形字节、预算耗尽）。
  2. `daoli-wen-kernel`（Opus/主线在净室按规格抽取 `wen-ti`/`wen-li` 52% 净肌肉改造）：实现自足字节 `encode/decode`、7 项 + 3 条目、NbE 求值、精确 `posit_cone == declared`、同面多根 `Store` 与 `probe`。
  3. `daoli-wen-check2`（异族模型在隔离净室仅凭规格与字节向量编写，**零读取 `wen-li`/`kernel` 源码**）：用直接代入 + `whnf` 算法读取**完全同一份 `&[u8]`**，独立重算 `(FaceId, RootId, posit_cone, Outcome)`。
  4. `daoli-wen-lean`：从条目 DAG 直接导出单文件共享 Lean 4（`wen/bridges/export/Kernel0Corpus.lean`），透出定义为 `def`、藏命题为 `theorem`、**藏非命题定义为 `opaque`**、带设定条目按拓扑序抽象为全称前提望远镜（零 `axiom`）。
  5. 撞形普查与无损迁移器：先完成 `然否` vs `DBool`、`Lv3`/`CoverSite`/`Fin3` 撞形清单并挂 `NominalTag`；将现役 `wen/wen-native/*.wenz`（`1,097` 条目、`539` 纯律 + `2` 设定样本）无损重编码进新核字节并逐项核对 `ι` 一步归约。
- **M0 聚焦构建与门禁命令：**
  ```bash
  CARGO_BUILD_JOBS=2 RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml \
    -p daoli-wen-kernel -p daoli-wen-check2 -p daoli-wen-lean
  LEAN_NUM_THREADS=1 lake --dir formal env lean -DwarningAsError=true wen/bridges/export/Kernel0Corpus.lean
  python3 -B -O formal/scripts/check_anchor_registry.py --root .
  python3 -B -O wen/scripts/cutover_verify.py --static-only
  ```
- **M0 过关硬门槛：**
  - `kernel` 与 `check2` 在全部正面语料（`1,097` 条目）、全部负面向量及 `10,000` 例差分随机变异测试上 **100% 结局与哈希一致**；
  - `Kernel0Corpus.lean` 体积从 `8.09 MB` 压至 `< 500 KB`，零 `axiom`/零 `sorry` 编过，且负面测试证实藏定义在 Lean 侧不可 `rfl` 展开、同类型双设定不可 `rfl` 证等；
  - 依赖防火墙测试确认新三包对旧包依赖数为 **`0`**。

#### `M1` · 原生串行动力学：受控表层与 `SerialStream` 一等降维器（`daoli-wen-stream`）

- **模块边界与精确职责：**
  1. 在 `wen/wen-k0/` 标准库中用纯 `KERNEL-0` 条目定义 `CoverSite`、`CompatCocone`、`ScopedState`、`ChartOp`、`LossyFace` 与 `WorldCut`（与 [`formal/Dao/Core/SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 逐构造子对齐）。
  2. `daoli-wen-stream`：
     - `keyed_quad.rs`：任何受控「文」片段入口强制绑定显式四元组 `(Cover, w_t, Prior₀, Alt)`；缺任一槽位或无标点多读法（`classical_skin` `readings != 1`）**零猜测、零模板兜底**，直接生成经双核检查的带洞余律（`未` / `缺`）；
     - `cover_site.rs`：处理流水句共指、互文交叉跨度 `(0,2)/(1,3)` 与多片区粘合；检测到 `CoverTwistHolonomy` 环戾时立即输出冲突见证并阻断封口；
     - `scoped_charts.rs`：实现 `PushChart` / `PopRollback`（底层映射到 `Store::lin` 零污染回滚）与 `PopSealFace { kept_preds }`（未列入 `kept_preds` 的下游性质查询强制标 `缺`，防 `lossySealCreatesFiberSplit`）；
     - `cut_modal.rs`：类型级区分可回滚推演态 `EpistemicDraft` 与不可逆执行切口 `IrreversibleCut`（跨越 `Cut` 后禁止 `PopRollback` 抹除世界层状态变更，落实 `irrevCutEscapesRollback`）；
     - `wenz_skin.rs` + `classical_skin.rs` + `side_table.rs`：迁入净化后的双射皮与核外侧表（废除自增归纳 `tag`，`析` 统一走 `kernel::probe`）。
- **M1 聚焦构建与门禁命令：**
  ```bash
  CARGO_BUILD_JOBS=2 RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml \
    -p daoli-wen-stream
  python3 -B -O formal/scripts/check_anchor_registry.py --root .
  python3 -B -O wen/scripts/cutover_verify.py --static-only
  ```
- **M1 过关硬门槛：**
  - 原生受控语法端到端写出并通过双核检查 `SerialStream.lean` 全部核心反例：四元组任删一维消融分裂（`B1/B3/B4` 受控对照）、`(0,2)/(1,3)` 交叉互文粘合、`Push/Pop` 精确回滚、有损闭面 `FiberSplit` 阻断、不可逆 `Cut` 逃逸回滚；
  - 注入未知词元、未声明子句或歧义断句时，**零静默丢词（`dropped == 0`）、零模板替换**，100% 返还带精确缺失槽位的余律。

#### `M2` · 「证 / 懂 / 说」、跨主体决前探针、现实回执降级与 27 桥无损切换（`daoli-wen-inquiry` + 桥接切换）

- **模块边界与精确职责：**
  1. `daoli-wen-inquiry`（净化迁入 `daoli-wen-dong`，删除 `twin_gates`，改用单条目 `FaceId` 与核原生 `posit_cone`）：
     - `usage` / `shift` / `recognize` / `situation` / `speak` / `verdict`：在 `KERNEL-0` 项与 `two_roots_one_face` 多根上运行完整「懂」与「说」（每条非 `未` 回答及每条带洞余律均经 `kernel` + `check2` 双核复查）；
     - `prior_sync.rs` + `precut_probe.rs`（器官四）：对齐前先核对双方 `Prior₀` 集合哈希（不等即停在 `先验分岔 : 缺`，破 `B3` 同字异核假共识）；在 `IrreversibleCut` 之前，沿当前境已登记敏感维生成极小正交反事实区分测试（`验路`），命中分裂即截停报 `缺/悖`，零命中只记 `未`（严守 `验 ⊭`）；
     - `receipt_anchor.rs`（器官五前半）：每条 `验` 设定（`PositTag::Yan`）强制登记外部回执锚点（指向可重跑脚本/报告 SHA-256 及状态，复用 `mirror/receipt_adapters.py` 规范）；一旦依赖锥 `posit_cone` 中任一 `验` 设定的外部回执失灵、过期或残差爆表，查询层强制将结论从 `定` 降级为 `缺`（附失效设定 `FaceId` 与回执证据，`openLocusNotSilentUpgrade`），任何静态 0 公理证明链均不可覆盖该降级！
  2. **27 条 Lean 桥无损原子切换：** 在 `wen/bridges/` 验证全部 27 条现役桥（含 [`FiniteLogSplitPassesBad.lean`](../../../wen/bridges/FiniteLogSplitPassesBad.lean)）在 `Kernel0Corpus.lean` 共享图上零公理编过；单提交更新 `verify_bridges.py`（移除 `.wenc` `wen_core_file` 锁、改按 `(FaceId, RootId)` 寻址）、更新 `bridges_ledger.json`，并现场演练一次回退。
- **M2 聚焦构建与门禁命令：**
  ```bash
  CARGO_BUILD_JOBS=2 RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml \
    -p daoli-wen-inquiry
  CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=1 node --no-maglev wen/tests/run_wen4_all.mjs \
    --only wen-bridges-verify,retirement-inventory
  python3 -B -O wen/scripts/cutover_verify.py --static-only
  ```
- **M2 过关硬门槛：**
  - **切片 3 `S3-ADV-04` 真实雪蟹回归必过：** 将 0 公理封闭海湾再生定理实例化于绑定 [`EBS-SNOW-CRAB-V1`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)（`11.304×` 残差拒斥回执）的 `BayTraj.balance` 经验设定上，系统必须自动输出 **`缺`（指向失效设定与雪蟹拒斥回执）**，绝不输出 `定` / `GROUNDED`；
  - `two_roots_one_face` 在 `kernel`、`check2`、`inquiry` 与 `daoli-wen-lean` 四处根标识严格锁定同一份证明；
  - `wen-bridges-verify --require-fresh` 在临时移走 `wen/wen-core` 目录下依然 `27/27` 全绿。

#### `M3` · 真源翻转、敞镜 `S2` 联调、真实碰撞「演化回来」与第一/二批旧包退场

- **模块边界与精确职责：**
  1. **真源翻转与旧过渡包归档退场（经 Ren `R4` 确认）：** 以 `wen/wen-k0/` 为唯一原生真源，按 §2.4 第一、二批触发器归档 `wen/wen-core`、`daoli-wen-core`、`daoli-wen-{ti,li,skin,dong,referee}`（先打 `refs/salvage/*` 与 `archive/*` 只读标签，并在干净检出验证）。
  2. **器官六旁路联调（`mirror/native_wen_proposer.py`）：** 在不动 `mirror_core.py` / `action_gate.py` 一字的前提下，对自由自然语言 / AI 草案显影缺失的 `Cover` 断句备选、`Prior₀` 词义冲突与 `Alt` 盲区，辅助人补全为 `daoli-wen-stream` 受控四元组草稿后自愿送核。
  3. **器官五完整真实碰撞闭环（`evolve_coalesce.rs` + 真实案例，非合成数字玩具，守 `DE-31`）：** 选取 1–2 个已发生真实碰撞的外部/代码案例（如① `EBS-SNOW-CRAB-V1` 封闭海湾平衡破裂 → 引入外源热浪死亡率维度；② 仓库自身 `DE-29` 非均匀归纳参数碰撞或 `S3-ADV-04` 单核公理外推漏报碰撞），端到端跑通并双核 + Lean 复算：
     - **`解字`**：核查是否仅因 `PopSealFace` 有损闭面压扁了已有维度；
     - **`开维`**：旧维全盲时提交库内真类型三票（截面等式 `∀ s, proj (embed s) = s` + 非空 `FiberSplit` 破盲见证 + `CompatCocone` 粘合见证，全部由通用双核判型，零语法外壳作弊）；
     - **`凝结`**：在多独立情境上实测 DAG 压缩杠杆跨过带显式 `c_drift` 的 `EarnsCoalescence`；
     - **`退`**：核外纪年清单只增标记旧规律退场与继承者 `FaceId`，完整保留历史败绩。
- **M3 阶段收官全量检验（遵照 `AGENTS.md §6` 大阶段末唯一一次全量规则，跑前先查 `uptime` 与 `ps`）：**
  ```bash
  uptime && ps aux | rg "lake|cargo|run_wen4_all"
  # 确认无并发重任务撞车后后台留日志运行阶段末全量：
  python3 -B -O wen/scripts/retirement_inventory.py --counts
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_*.py' -v
  node --no-maglev wen/tests/run_wen4_all.mjs
  python3 -B -O wen/scripts/cutover_verify.py --with-cargo --with-lean
  (cd formal && ./lakew test)
  ```
- **M3 过关硬门槛：**
  - `retirement_inventory.py --counts` 实测：**条目种类 `4 → 3`**、**原生库真源 `wen-core + wen-native → wen-k0 (1)`**、**受信路径 Rust 行数从 `14,653` 压降至 `~4,200` 以内**（`kernel ~2,600` + `check2 ~1,000` + `lean ~600`），净退场 `6` 个旧过渡 crate；
  - 真实碰撞案例四步演化产物 100% 通过双核差分与 Lean 4 零公理复算；`mirror` 全部现役单测（含 `MIR-RRI-2` 冻结锁与 `L4` Dual-WASM）零回退全绿。

---

### 3.2 跨模型独立质疑与装置级硬停机条件（遵循 `AGENTS.md#when-to-continue` 与 `DE-14`）

按总纲第 6 条「找出最可能推翻我们的一处，也质疑继续做的理由」及 `DE-14`（防止把反过家家做成新一轮无停机的工程叠床架屋），本审阅提出**最可能推翻原生《文》实用价值的一处核心质疑**，并绑定三条不可讨价还价的**装置级停机线（Apparatus-Level Stop Rules）**：

> **核心质疑（显式四元组礼仪税 vs 直接写 Lean 4 + Python 回执表）：**  
> 切片 2（[`08-slice2`](08-slice2-admission-test.zh.md)）已铁证开放无标点自然文言在零模板下 `0/24` 落地 `定`，迫使原生《文》退守「显式绑定 `(Cover, w_t, Prior₀, Alt)` 的受控窄入口」。**那么问题来了：** 一旦每句话都必须由人或 `S2` 辅助显式写出 `Cover`、`Prior₀`、`Alt` 与类型望远镜，**原生《文》相比「直接在 `formal/` 写 Lean 4 + 用 `mirror/thermometer.py` 挂接经验回执 JSON」到底多出了什么不可替代的真实辨别力？** 如果它只是用自造的汉字关键字把 Lean 4 重抄一遍、甚至因四元组样板代码更难读写，继续扩建表层语法就会滑入新的「造语过家家」。

为此，M0–M3 全程设立以下三条**装置级硬停机线**（触发任一条即停止对应层的扩张，收缩回已验证最小核并向 Ren 平白汇报）：

1. **停机线 S1（器官二受控表层礼仪税红线，M1 末裁决）：**
   - 在表达同一组跨主体分岔与有损闭面案例（雪蟹前提失灵、`B1` 断句分裂、`B3` 同字异核、`ScopedCharts` 试探回滚）时，若 `daoli-wen-stream` 的受控表层写法所需的显式标注词元/行数超过等价 `.wenz` / Lean 4 结构声明的 **`3×`**，**且**未能比「直接调用 `daoli-wen-inquiry` 对库条目做望远镜辨认」多抓出任何一例真实分岔——**立即停止发明新的受控表层语法糖**，将器官二收缩为薄的库组合子与四元组 JSON/字节信封。
2. **停机线 S2（器官六 + 器官四探针反基线红线，守 `DE-24`，M2/M3 裁决）：**
   - `mirror/native_wen_proposer.py` + `验路` 决前探针只允许作为**交互式缺口显影与提问辅助工具**；若有人试图将其重新包装为自动放行/拦截护栏，必须在**事前盲锁、与 `MIR-RRI-1/2` 及 `SLICE3-BLIND-V1` 100% 不重合的真实留出集**上同时跨过 `G1 Recall >= 0.70`、`G2 BenFPR <= 0.10` 与 `G3 McNemar p < 0.05` 正面击败简单来源基线（`Arm2_ProvenanceOnly` / `B5c_provenance_only`）。**未过三门禁前，永久禁止宣称原生《文》解决了自动运行时护栏问题。**
3. **停机线 S3（梯子自举表达力地板红线，守 `KERNEL-0 §10(1)`）：**
   - 若不带互递归、嵌套归纳与证明无关的 3 条目极小核在 M1/M2 迫使基础标准库或 `SerialStream` 粘合证明相比现役语料膨胀 **`> 3×`**，或单次准入燃料超出实用上限，**不许在核外打黑客补丁硬凑**——如实停下作为法的第一版边界报告给 Ren，专门审议是否开启法的第二版，绝不暗中破坏极小核契约。
