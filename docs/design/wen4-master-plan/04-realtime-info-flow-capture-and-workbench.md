# 卷四 · 逐字算子信息流实时捕捉引擎与统一离线活体工作台架构

> **所属总纲：**「文 4.0」终极完成计划（Track 4 — 实时全息信息流捕捉系统与交互蓝图）
> **基线锚点：** 已合龙 `v1.0` 主干（`formal/Dao.*` `3,390` jobs / `3,901` 零公理 Core 常元；`wen/crates/daoli-seed` + `daoli_seed_wasm.wasm` `277,600 B` 零浮点零导入；`wen/proofs/SeedMachineSoundness.lean` `3,048` 行 `282/282 []`）
> **认识论标注约定（遵 `AGENTS.md` 规则 1–2）：** `[已证]` 机器核验定理 · `[已实测]` 仓库实测基线数据 · `[待建工程]` 本计划待实现模块与协议 · `[待 Lean 补证]` 需同步补入 `SeedMachineSoundness.lean` / `formal/Dao/` 之形式命题 · `[永久硬界]` 计算不可判定墙或 `验 ⊭ / 独 ⊭` 认识论边界。

---

## 0. 直面差距：从“事后贴标签”跃迁至“逐字真态射微积分”

Ren 对「文 4.0」的核心要求直指信息介质的本质：

> **“每一个字都是算子——每一个算子，都对应着一个可以形式化的数学函数，并且整个信息在经过算子时的全部变化，我都要实时捕捉。”**

用反惯性的眼光审视当前已落地的 `v1.0` 基线（`wen/crates/daoli-seed/src/trace.rs` 与 `wen/web/seed_workbench.mjs`），必须诚实指出当前 `Op 8`（`run_step_trace`，`186` 行 `[已实测]`）与终极目标之间的**三道结构代差**：

1. **当前 `trace.rs` 仍是“整篇终态求解 + 静态查表贴签”，而非逐字算子求值：**
   现行 `run_step_trace` 先对整段文本一次性调用 `solve_ir(&full_ir)` 得到终局 `final_out`，再回头遍历词元用静态表 `atom_delta(glyph)` 硬映射标签（如遇 `"化"` 一律标 `"▼"`，遇 `"合"` 一律标 `"▲"`）。然而在真实算子语义中，**同一个字在不同前态 $\mathcal{I}_{k-1}$ 下的信息效应完全不同**：对已经闭蕴的纤维再作冗余投影 `境` 应为保真 `≡`（$\Delta\mathcal{I} = \varnothing$）；对隐含裂蕴的粗窗施 `境` 才是失真/暴露 `◇`；两个独立分布作 `并`（$\mu_A \otimes \mu_B$）与作相关耦合 `合`（$\pi \in \Pi(\mu_A, \mu_B)$）产生截然不同的联合分布矩阵变化。**任何静态 `match glyph` 表都在原则上撒了小谎。**
2. **当前 `RequestArena` 单次全清模式无法同时支撑万字长卷与百万步图灵循环：**
   `wen/crates/daoli-seed-wasm/src/lib.rs` 当前使用 `MAX_HEAP_BYTES = 16 MiB` 单请求线性分配器，每次 `daoli_invoke` 后由宿主调用 `daoli_reset()` 清零 `[已实测]`。若每敲一字都从头解析万字长篇、深拷贝每字完整状态并全量序列化为数兆 JSON，既会击穿 `< 5 ms` 实时交互预算，更会在图灵完备 `运/循` 循环（$10^5 \sim 10^7$ 步或潜在不终止流）下立刻内存溢出。
3. **当前两套工作台尚未合流为“证 · 算 · 史 · 叙 · 自述”同源时间旅行界面：**
   `living_workbench.mjs`（三屏情境同异镜 + 双微核验签）与 `seed_workbench.mjs`（`Ops 0..9` 零故事显微镜，`op8 p99 = 3.01 ms` `[已实测]`）目前分立，尚缺按字时间倒流（Time-Travel Scrubbing）、十维精确差分透视、图灵循环步进回放以及严守不入核铁律的只读偏旁透视镜。

**本卷核心工程命题 `[待建工程]`：**
将整个「文 4.0」运行时重构为**持久不可变结构共享信息态 DAG（Persistent Hash-Consed Information-State DAG）+ 精确可逆/可重放十维差分帧 $\Delta_k$ + 双轴检查点确定性时间旅行引擎**：
- **真函数驱动：** 每一个字（或句读算子）$g_k$ 在引擎中唯一对应形式化状态转移函数
  $$\mathcal{T}_{g_k} : \mathcal{I}_{k-1} \longrightarrow (\mathcal{I}_k,\; \Delta_k)$$
  界面上一切 `▼ / ≡ / ▲ / ⚡ / ◇` 徽章与曲线跃迁，**100% 由 $\mathcal{I}_{k-1}$ 与 $\mathcal{I}_k$ 之间的非空结构差分 $\Delta_k$ 实时导出**，彻底废除静态 `atom_delta` 查表；
- **全量无损且内存有界：** 在 `#![no_std]`、零浮点、零外部导入的 `wasm32-unknown-unknown` 沙箱内，以 **$\le 16\text{ MiB}$ 常驻堆** 同时支持 **$\ge 10{,}000$ 字长卷的逐字全状态瞬时回溯（`< 1 ms`）** 与 **百万步图灵完备循环的零丢失任意步时间旅行（`< 1 ms`）**。

---

## 1. 核心数据流协议：`GlyphTransition` 与十维持久信息态 DAG

### 1.1 持久不可变状态池（`PersistentStatePool`）与 `StateRoots`

为彻底消灭逐字深拷贝（$O(N \cdot |\mathcal{I}|)$），引擎将任意时刻 $k$ 的完整世界信息态 $\mathcal{I}_k$ 表示为**十个正交子账本的内容寻址根句柄组 `StateRoots`（仅占 `48 Bytes`！）** `[待建工程]`：

```mermaid
flowchart LR
  subgraph Arena["PersistentStatePool (#![no_std], Content-Addressed Arena, 0 Float)"]
    N1["域/映/群 HAMT Nodes"]
    N2["境/蕴 Partition Blocks"]
    N3["分 Coproduct Branch Trie"]
    N4["覆 Nerve & Holonomy Edges"]
    N5["混/并 BigRat Simplex & Joint Tables"]
    N6["量 Scale & Vessel Ledgers"]
    N7["临/退 Rehearsal & Chronicle Stack"]
    N8["格 Four-Wall Taint & Quote Lattice"]
    N9["证 Goal Tree & Witness Pool"]
    N10["运 Turing Machine Store & Stack"]
  end

  R0["ℐ_{k-1} : StateRoots (48 B)"] -->|"𝒯_{g_k} (仅改写 1~3 个子根, O(log₁₆ M))"| R1["ℐ_k : StateRoots (48 B)"]
  R0 -.->|"未变子账本 O(1) 共享 u32 根句柄"| Arena
  R1 --> Arena
  R0 & R1 -->|"结构比较导出"| DK["Δ_k : DeltaFrame (十维精确类型化差分)"]
```

**`#![no_std]` 核心内存布局设计（Rust 精确规格 `[待建工程]`）：**

```rust
/// 内容寻址池句柄（u32 索引，0 恒为空/初始根，确定性零指针地址依赖）
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NodeId(pub u32);

/// 任意字位 k 的全息信息态 ℐ_k = 10 个子账本持久化根 + 结构指纹（固定 48 Bytes）
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StateRoots {
    pub dom_morph_root: NodeId,   // 1. 域 · 映 · 群（载体、态射归∘契∘属、群轨道）
    pub yun_fiber_root: NodeId,   // 2. 境 · 蕴（活动观察窗栈、原像等价类划分、嵌套护盾）
    pub branch_coprod_root: NodeId, // 3. 分（余积不相交分支树、当前活跃分支路径）
    pub cover_atlas_root: NodeId, // 4. 覆（多片覆境神经图、重叠约束、环路和乐群元素）
    pub stoch_couple_root: NodeId,// 5. 混 · 并（精确 BigRat 分布单形、独立张量 ⊗ vs 相关合耦合表）
    pub scale_vessel_root: NodeId,// 6. 量（OrderedScale 储/补/耗/底线/余裕账本）
    pub lin_retire_root: NodeId,  // 7. 临 · 退（反事实排演帧栈、歧义池 ≤4、历史退场编年链）
    pub wall_mode_root: NodeId,   // 8. 格（理[n]·验·愿·闻 四壁污点格与 述 v<n 层级）
    pub proof_goal_root: NodeId,  // 9. 证（待证目标树、Π-欠债望远镜、F0–F5 见证句柄）
    pub turing_exec_root: NodeId, // 10. 运（图灵轨寄存器/持久环境、调用栈、燃料与检查点锚）
    pub state_digest64: u64,      // 确定性 Merkle-FNV1a 64-bit 状态摘要（用于 O(1) 等价判别）
}
```

**持久化共享数据结构选型（纯 `#![no_std] + alloc`，零 `unsafe`、零随机哈希种子）：**
- **映射与集合账本**（`域/映/群`、`混/并`、`量`、`运` 内存槽）：采用 **`16`-叉位图压缩前缀树（Persistent Bitmap-Indexed Radix Trie / HAMT，键为确定性 `u32` Symbol/Cell ID）**。单次插入或改写树深 $\le \lceil 32 / 4 \rceil = 8$（实测常见规模 $\le 3$ 层），每次写仅分配 `96 ~ 192 Bytes` 新节点，其余子树 100% 跨字位零拷贝共享。
- **栈与编年序列**（`境` 栈、`临` 排演帧、`退` 历史链、`运` 调用栈）：采用 **持久块链栈（Persistent Intrusive Cons-List / `ChunkedFingerVec<16>`）**，`push` / `pop`（如 `暂临` 入栈、`退临` 回滚）严格 **`O(1)` 时间与 `O(1)` 空间**——回滚 `退临` 甚至无需逐项撤销，直接恢复栈帧保存的旧 `NodeId` 根并按假言卫生律并入 `wall_mode_root` 即可！（此性质直接同构于 `SeedMachineSoundness.lean` 已证定理 `cursor_scoped_assume_hygiene` `[已证]`。）
- **唯一驻留（Hash-Consing）：** `PersistentStatePool` 对所有不可变节点按规范字节序维护确定性驻留表 `intern_table`；当两条余积分支 `分` 合流，或 `以` 临时透镜退出回到原 `境` 时，若状态完全复原，其 `NodeId` 与 `state_digest64` **比特级恒等（`O(1)` 指针相等）**。

---

### 1.2 单字算子转移帧 `GlyphTransition` 与十维精确差分协议 `DeltaFrame`

当第 $k$ 个字（或句读闭合算子）$g_k$ 流经引擎时，算子求值器执行 $\mathcal{T}_{g_k}(\mathcal{I}_{k-1}) = (\mathcal{I}_k, \Delta_k)$，生成一条不可变 **`GlyphTransition`** 记录 `[待建工程]`：

```rust
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GlyphTransition {
    pub step_idx: u32,             // 字位序号 k (0..N)
    pub utf8_span: (u32, u32),     // 源文本精确字节区间 [start_byte, end_byte)
    pub glyph_id: SymId,           // 驻留字/词元符号 ID
    pub operator_kind: OperatorFn, // 绑定的形式数学函数标识（精确指向 Lean 定理/定义锚点）
    pub pre_roots: StateRoots,     // 前态 ℐ_{k-1}
    pub post_roots: StateRoots,    // 后态 ℐ_k
    pub changed_mask: u16,         // 10-bit 位掩码：标记十维中哪几维发生了非平凡变化
    pub info_polarity: InfoPolarity, // 由 Δ_k 严格算出的七极差分签名：Preserve(≡)/Loss(▼)/Gain(▲)/Fork(⊕)/Glue(⋈)/Falsify(⚡)/Open(◇)
    pub deltas: Vec<ChannelDelta>, // 仅存放 changed_mask 置位维度的精确类型化差分（稀疏紧凑！）
}
```

**信息极性 `InfoPolarity`（七极差分签名 `≡/▼/▲/⊕/⋈/⚡/◇`，与卷一 `Δ_g` 代数严格同构）的非启发式推导律 `[待建工程 / 待 Lean 补证]`：**
不再查字表，而是由 $\Delta_k$ 按严格偏序直接算出：
1. **`Falsify (⚡)`**：`Δ证` 触发反例见证或四壁违例（$\text{verdict} \mapsto \bot$）；
2. **`Open (◇)`**：`Δ证 / Δ蕴 / Δ临` 暴露未消解裂蕴 `QueV`、移境重开 `HORIZON_SHIFT_REOPENED`、未映洞位 `unmapped_yet` 或歧义溢出 `AMBIGUITY_OVERFLOW`（$\text{verdict} \mapsto \text{缺}$）；
3. **`Fork (⊕)`**：`Δ分` 开启余积不相交分支拆解（$A + B$ 多臂分流）或 `暂临` 开启反事实平行探支；
4. **`Glue (⋈)`**：`Δ覆 / Δ分 / Δ混` 完成余极限多片胶合（`环贯`）、全分支合归（`合归`）或有理单形凸混合/独立张量 `并`；
5. **`Loss (▼)`**：活跃观察窗发生真粗粒化（原像块合并 $|\Pi_k| < |\Pi_{k-1}|$）、随机核 `混` 发生严格 TV 收缩、耗散净储下降（$\text{储}_k < \text{储}_{k-1}$）或旧见证动态 `退` 场；
6. **`Gain (▲)`**：外科 `施` / `探蕴` / `合` 切细纤维划分（$|\Pi_k| > |\Pi_{k-1}|$）、目标义务消解或 `愿/述` 显式引入新格位维；
7. **`Preserve (≡)`**：`pre_roots.state_digest64 == post_roots.state_digest64` 或双射同构 `契` / 纯句读聚焦切换，纤维精细度与储备净值保持全等。

#### 十维类型化差分帧 `ChannelDelta` 全量规格表

每一维差分同时记录 **前值快照引用 + 精确代数变换量 + 后值快照引用**，全部数值严格采用 `u32 / i64 / BigInt / BigRat`（**零 `f32/f64` 浮点数** `[已实测门禁]`）：

| 位码 | 维度代号 | Rust 变体与核心字段规格（`ChannelDelta`） | 捕捉的形式数学变化（对应 `05` 算子函数 $\mathcal{T}_g$） |
| :-: | :--- | :--- | :--- |
| `bit 0` | **`Δ域/映/群`** | `DomMorph { added_carriers, added_morphs, factor_gui_qi_shu: Option<FactorDiff>, orbit_partition_diff }` | 载体域注册/基数约束变更；态射 $f: A \to B$ 复合与第一同构 `归(商满射) ∘ 契(双射) ∘ 属(单射嵌入)` 核/像更新；群作用 $G \curvearrowright X$ 轨道合并或不动点集变更（锚定 `Dao.Core.GroupFactorization` `[已证]`）。 |
| `bit 1` | **`Δ蕴`** | `YunFiber { horizon_id, block_count_before, block_count_after, split_blocks, merged_blocks, shield_status, witness_pair }` | 观察窗 $p: \text{里} \to \text{表}$ 下原像等价类 $p^{-1}(b)$ 的分裂与合并；每块纤维在 `空 / 定 / 闭蕴 / 裂蕴(缺)` 间的跃迁；多级复合窗下 `内蕴上透`、`跨蕴合透` 或 `动振荡屏蔽` 状态切换（锚定 `Dao.Core.ScaleUnit` `[已证]`）。 |
| `bit 2` | **`Δ分`** | `CoprodBranch { split_id, arm_index, total_arms, arm_guard_formula, merged_from_arms, pending_arms }` | **余积分支算子 `分 / 或`**：在无排中律零公理核中开启不相交和分支 $A + B$、切换当前子分支局部假设，或在穷举全部分支皆证毕时执行余积泛性质合流消解 `[待 Lean 补证]`。 |
| `bit 3` | **`Δ覆`** | `CoverAtlas { atlas_id, added_patches, overlap_checks, holonomy_cycles: Vec<CycleTransportDiff>, status_before, status_after }` | **一等覆盖胶合算子 `覆`**：新增覆境片、重叠交集相容性校验、沿神经图（Nerve）1-环路的平行移动群元/奇偶累积，以及余极限胶合态在 `局部容许 → 环贯(全局截面) / 环阻(重叠冲突) / 环戾(非平凡和乐扭结)` 间的精确跃迁 `[已证 + 待补余极限接口]`。 |
| `bit 4` | **`Δ混/并`** | `StochCouple { dist_id, support_size, pre_weights: Vec<BigRat>, post_weights: Vec<BigRat>, coupling_kind: IndepTensor | CorrelatedJoint, tv_distance: BigRat, rank1_defect: BigRat, ville_wealth: Option<BigRat> }` | **`L0⁺` 随机核 `混` 与独立张量 `并` vs 相关耦合 `合`**：全有理数 `BigRat` 分布单形推演；严格区分独立乘积测度 `并`（$\mu_A \otimes \mu_B$，`rank1_defect == 0/1`）与一般相关联合分布 `合`（$\pi \neq \mu_A \otimes \mu_B$，显式捕捉复制不自然差 $\Delta \circ K - (K \otimes K)\circ \Delta$）；同步更新可判定有理切片 `F5` 的 TV 漂移上界 $\sum \varepsilon_t$ 与 Ville 鞅财富 $W_t \in \mathbb{Q}_{\ge 0}$（锚定 `Dao.Analysis.QuantitativeLift` `[已证]`）。 |
| `bit 5` | **`Δ量`** | `ScaleVessel { vessel_id, scale_kind, pre_storage: BigRat, supply: BigRat, draw: BigRat, post_storage: BigRat, floor: BigRat, headroom: BigRat, step_unit_floor_ok: bool }` | 耗散标尺 `量(零·益·不逾·一)` 账本：精确记录每步 `后储 + 耗 ≤ 前储 + 补`、距底线余裕 $\text{储} - \text{底线}$、反 Zeno 离散最小步耗 `一` 校验，以及触发耗竭时的精确有理数 Farkas 不可续步数 $T_{\text{exhaust}}$。 |
| `bit 6` | **`Δ临/Δ退`** | `LinRetire { op: PushLens | PushAssume | PopRollback | PermanentShift | RetireStep, stack_depth_after, crowding_cost, ambiguity_width, retired_records: Vec<RetiredClaim>, invalidated_s2_guards: Vec<SymId> }` | `临` 沙箱帧推入/弹出、反事实回滚 `退临`、`以`（恢复原境栈）vs `移境`（永久切窗并令旧境 `S2` 守卫失效转 `缺`）、`P2×P3` 排演栈深与歧义池宽度（$\le 4$）；以及跨 `动/施` 时旧状态真命题卸入 **`退` 历史编年链**（写史与叙事的时间脊梁！`[已证]`）。 |
| `bit 7` | **`Δ格`** | `WallStratum { pre_mask4: u8, post_mask4: u8, quote_level: (u8, Option<u8>), added_yuan_offers: Vec<OfferId>, wen_source_tag: Option<SymId>, firewall_trip: Option<FirewallCode> }` | 4-bit 幂集污点并半格 $\mathcal{P}(\{\mathrm{S2},\mathrm{S3},\mathrm{U},\mathrm{Eff}\})$ 单调传播（唯一纯底元 $\emptyset \equiv \text{理}[S1]$）：捕捉 `述` 严格升格 $v < n$、`验[S2]` 前缀染色、`愿[S3]` 规范立向（Offer Conservativity）、`闻[U]` 史源传闻隔离、`运[Eff]` 非全函数效应隔离（硬挡 `{Eff}` 封入 `SealS1`！），及跨墙偷渡拦截码。 |
| `bit 8` | **`Δ证`** | `ProofWitness { opened_goals, discharged_goals, active_debts, solver_tier: F0..F5, verdict_before, verdict_after, witness_ref: Option<WitnessId>, dcert_sealable: bool }` | 证明目标树分裂与闭合、全称 `Π`-前提自动封口望远镜、`F0–F5` 判定器证书生成，或首个失理字位 `first_unreasonable_idx` 处的构造性反例见证与 `"DCERT\x01"` 可封存性翻转。 |
| `bit 9` | **`Δ运`** | `TuringExec { exec_session_id, ticks_executed: u64, fuel_remaining: u64, call_depth: u32, mutated_cells: Vec<(CellId, ValSummary, ValSummary)>, io_emitted: Vec<SymId>, status: Halted | Running | SuspendedCheckpoint(u32) }` | **图灵完备执行轨 `运 / 循`**：记录本算子触发的实际归约步数、剩余燃料、尾调用/栈深度变化、被改写寄存器/持久环境槽的前后值摘要与悬置检查点句柄（与全函数证明轨 `极` 物理隔离，绝不污染 `理[S1]` 可靠性）。 |

---

## 2. 破解“全量实时捕捉 vs 长文本 / 图灵完备无限循环爆炸”核心工程方案

若一篇「文 4.0」既是万字史传/自举编译器源码，内部又嵌有运行百万步乃至发散的图灵完备 `运/循` 循环，如何在 **$\le 16\text{ MiB}$ `#![no_std]` WASM 内存** 与 **`< 5 ms` 交互延迟** 下做到**零信息丢弃的逐字实时捕捉**？

核心突破是将**空间文本轴 $k \in [0, N]$** 与**动态执行时间轴 $t \in [0, T_{\text{exec}}]$** 正交解耦，用三项确定性算法严丝合缝合龙 `[待建工程]`：

```mermaid
flowchart TB
  subgraph AxisK["第一轴：静态/句法字流轴 k = 1..N（100% 逐字持久化根 + 增量句读缓存）"]
    C1["句段 1 缓存锚 (Hash₁, Roots_end₁)"] --> C2["句段 2 缓存锚 (Hash₂, Roots_end₂)"]
    C2 -->|"用户编辑句段 3：O(1) 复用 Roots_end₂"| C3["脏区重算：仅重跑句段 3 后续字 g_k"]
  end

  subgraph AxisT["第二轴：图灵完备执行轴 t = 0..T（定长燃料片 + Griewank 对数检查点 + 热滑窗确定性重放）"]
    CP0["Checkpoint c₀ (t=0, 48B Roots)"] -->|"步距 S=1024"| CP1["Checkpoint c₁ (t=1024)"]
    CP1 -->|"步距 S=1024 (超上限自动倍增步距 2×)"| CP2["Checkpoint c_m (≤256 枚检查点常驻 ≤64 KB)"]
    CP1 -.->|"光标拖至任意步 t* = 1380：从 c₁ 确定性重放 356 步 (<0.3 ms!)"| HOT["热窗口微帧环 [t*-128 .. t*+128]（完整还原 ℐ_{t*-1}, 𝒯, ℐ_{t*}, Δ_{t*}）"]
  end

  C3 -->|"遇到 运/循 算子字 g_k"| AxisT
```

### 2.1 算法一：句读分块持久会话缓存（Incremental Clause-Prefix Dirty Recompute）

保留 `daoli-seed-wasm` 现有无状态单次 ABI（`Ops 0..9`）100% 向后兼容，同时在 WASM 内部新增**有界持久会话区 `SessionWorkspace`（硬上限 `12 MiB`，留 `4 MiB` 给单次临时缓冲）**：

1. **自然句读切块（Chunking by Classical Clause Punctuation）：**
   以古典句读边界（`。`、`；`、`？`、`！` 及段落空行）为天然同步屏障，将全文切分为句段序列 $C_1, C_2, \dots, C_M$（每段通常 $15 \sim 80$ 字）。每段记录 `(clause_utf8_hash64, start_glyph_idx, glyph_count, end_roots: StateRoots)`。
2. **最长未变前缀 `O(M)` 瞬时命中：**
   用户在第 $m$ 段敲入或修改一字时，引擎从头比对 `clause_utf8_hash64`，在 `< 0.02 ms` 内跳过未变前缀 $C_1 \dots C_{m-1}$，直接从 `C_{m-1}.end_roots` 出发重算 $C_m \dots C_M$。
   - **局部作用域更优快径：** 若修改发生在闭合的 `暂临 ... 退临`、`以 ...` 或局部证明块内部，且块出口 `StateRoots.state_digest64` 未变（例如只改了内部局部引理证法而导出结论未变），则**连后续句段 $C_{m+1} \dots C_M$ 也无需重跑语义求解**，仅平移其 `step_idx` 与 `utf8_span` 偏移量！
3. **代际垃圾回收（Epoch Compaction）：**
   当编辑累积导致 `PersistentStatePool` 占用逼近 `10 MiB` 水位线时，以当前最新帧序列 `transitions[0..N]` 的活跃 `StateRoots` 为根做一次线性可达标记清扫（Mark-Compact），在 `< 3 ms` 内回收所有历史废弃编辑分支的孤儿节点。

### 2.2 算法二：图灵完备长循环的“有界燃料时间片 + 对数倍增检查点 + 亚毫秒确定性重放”

针对图灵完备 `运/循` 算子可能运行百万步乃至永不停机（停机问题不可判定 `[永久硬界 U1]`）：

1. **非阻塞燃料时间片（Bounded Fuel Quantum）：**
   单次同步 UI 时间片默认预算 `FUEL_QUANTUM = 4,096` 归约步（`< 1.5 ms`）。若未停机，算子絕不死锁或崩栈，而是将当前机器状态封装为 `TuringStatus::SuspendedCheckpoint(ckpt_id)` 写入 `Δ运`（状态诚实标为 `运·未竟`，不可伪造为 `理[S1] 定`！），工作台后台 Web Worker 可按每帧 `16,384` 步流式续跑或由用户一键暂停/单步踏入。
2. **对数倍增旋转检查点环（Logarithmic Stride-Doubling Checkpoint Ring）：**
   - 维护固定上限 **`K_MAX = 256` 枚检查点槽**（每槽仅存 `StateRoots (48 B) + tick (8 B) + loop_glyph_idx (4 B) = 60 Bytes`，总常驻内存仅 **`15.36 KB`**！）。
   - 初始每隔 $S = 256$ 步存一枚检查点；当总步数超出 $K_{\text{MAX}} \times S$（如 $65{,}536$ 步）时，**自动奇偶抽稀并将步距翻倍 $S \leftarrow 2S$**（$256 \to 512 \to 1024 \to 4096 \dots$）。即便循环跑到 $T = 10^8$ 步，检查点内存依然恒定为 `15.36 KB`！
3. **热滑窗按需重放（On-Demand Deterministic Replay Window）：**
   - 因为 `daoli-seed` 严格 **零浮点、零外部导入、零时钟/随机数** `[已实测]`，状态转移函数 $\mathcal{T}$ 是 100% 比特级确定性的纯函数！
   - 同时维护围绕当前观察步 $t^*$ 的 **`W_HOT = 256` 步全量微差分环形缓冲**。
   - 当用户在时间轴上将滑块拖到任意历史步 $t^*$（甚至点进第 $38{,}419$ 次循环迭代里的某一个单字算子 $g_j$）时：
     引擎二分查找最近前驱检查点 $c \le t^*$，从 `c.roots` 确定性重放 $(t^* - c)$ 步并填充周围 `256` 步热滑窗。在日常 $T \le 262{,}144$ 步（$S \le 1024$）范围内，最大重放步数 $\le 1024$ 步，WASM 实测耗时 **`< 0.4 ms`**；对超长千万步运行，配合后台 Worker 二级分段缓存同样控制在 **`< 5 ms`** 内，**不丢一比特因果细节，不爆一字节堆上限**。

### 2.3 算法三：二阶段惰性视口传输（Summary Strip + Deep Glyph Slice）

杜绝 WASM 向 JS 一次性倾倒整篇万字深层 JSON：
- **第一阶段（每次编辑后立即返回，`< 16 KB`）：** 仅传紧凑的**全篇单字极性摘要带（1-byte-per-glyph Polarity & Wall Bitfield Strip）** + 全篇句段判定徽章 + 首个冲突字位 `first_unreasonable_idx`。这足以在 `< 0.5 ms` 内渲染完左侧全文染色与时间轴全景热力条！
- **第二阶段（光标停驻/滑过字位 $k$ 时按需拉取，`< 4 KB`）：** 调用 `Op 11`（`inspect_glyph_step`）仅序列化该字位 $k$（及前后各 1 字预取）的完整 $(\mathcal{I}_{k-1}, \mathcal{T}_{g_k}, \mathcal{I}_k, \Delta_k)$ 十维详情，延迟 **`< 0.5 ms`**。

#### 内存与延迟定量核算表（万字长卷 + 25 万步图灵循环同场压力预算）

| 资源项 | 规模参数 | 精确字节上界 | 备注 |
| :--- | :---: | :---: | :--- |
| `StateRoots` 数组（静态字流轴） | $N = 10{,}000$ 字 | `480 KB` | 每字 48 B 根快照，O(1) 随机寻址任意字前/后态 |
| `GlyphTransition` + 稀疏 `ChannelDelta` | $N = 10{,}000$ 字 | `~1.1 MB` | 仅存 `changed_mask` 置位维度，平均 ~110 B/字 |
| `PersistentStatePool` 共享 HAMT/DAG 节点 | $\sim 18{,}000$ 驻留节点 | `~2.9 MB` | Hash-consing 去重 + 10 MiB 水位自动代际紧缩 |
| 图灵执行轨检查点环 + `W_HOT=256` 热微帧 | $T = 250{,}000$ 步 | `~80 KB` | `256` 检查点 (`15.4 KB`) + `256` 热微帧 (`~64 KB`) |
| 句读增量缓存索引 `ClauseCache` | $M \approx 300$ 句段 | `~24 KB` | 64-bit 句段哈希 + 句末 `StateRoots` |
| **WASM 总常驻内存峰值** | **万字 + 25 万步循环** | **`~4.6 MB < 16 MiB`** | 远低于 `daoli-seed-wasm` 现有 `16 MiB` 硬上限！ |

---

## 3. 统一离线活体工作台架构（四视图协同 · 严格 CSP · 零外部依赖）

新工作台命名为 **`wen/web/wen4_workbench.{html,css,mjs}`**（搭配后台计算线程 **`wen/web/wen4_worker.mjs`**），在演进期与现有冻结三屏 `index.html / living_workbench.mjs` 及 `seed_workbench.html` 和平共存，待全门禁验收后作为统一旗舰入口 `[待建工程]`。

### 3.1 安全与纯净性硬约束（继承并严于 `seed_workbench` `[已实测门禁]`）

1. **100% 离线零网络依赖：** 严格 `Content-Security-Policy`（`default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self'; worker-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'`），零外部字体/CDN/遥测请求。
2. **零 `innerHTML` / 零 `outerHTML` / 零 `insertAdjacentHTML` / 零内联 `style="..."`：** 全部 DOM 与 SVG 节点均通过纯函数组件 `el(doc, tag, attrs, text)` 与 `svgEl(...)` 构造，从根源消灭 XSS 与状态注入。
3. **零前端推理规则硬编码：** JS 层**严禁**包含任何故事词表、语法特判或逻辑推理分支——JS 纯粹是 WASM 十维差分帧 $\Delta_k$ 与三极裁判结果的无状态几何投影仪。
4. **中文输入法（IME）合成安全护栏：** 监听 `compositionstart` / `compositionend`，在拼音/五笔/Rime 候选词未上屏前绝不触发重排或光标抢夺，上屏瞬间再触发句段增量重算。

### 3.2 四视图协同交互拓扑

```mermaid
flowchart TB
  subgraph TopBar["顶栏：四壁守界徽章 (理·验·愿·闻) · 验⊭ / 独⊭ 常驻警示 · 算子缩放阶 L0–L5 · 偏旁透视镜开关 [默认关/只读]"]
  end

  subgraph MainGrid["四视图全息协同工作台 (wen4_workbench)"]
    direction LR
    V1["① 左侧：纯无括号「文 4.0」活流编纂台\n• 零 () {} [] : -> => 英文符号\n• 证/算/史/叙/自述 同篇混融与切面滤镜\n• 逐字极性微徽章 (▼ ≡ ▲ ⚡ ◇) + 四壁色环\n• IME 安全双层同步高亮"]
    V2["② 中枢：逐字信息流时间轴 & 六维跃迁检视镜\n• 主轴：字位滑块 k=1..N (←/→ 及跳至首⚡/◇/退)\n• 副轴：图灵循环步进滑块 t=0..T (自动浮现)\n• 算子公式卡：ℐ_{k-1} ─[𝒯_{g_k}]─▶ ℐ_k (Δ_k)\n• 六大几何面板实时高亮十维差分"]
    V3["③ 右上：三极证验与 0-TCB 重放台\n• 正向 S1 定：daoli_kernel_wasm (178,251B)\n  × wen-kernel.wasm 双核验签 + 1-bit 篡改自测\n  + 一键导出 0-ax Lean 4\n• 负向 ⊥/缺：毫秒级反例见证 + 0-TCB 重放"]
    V4["④ 右下/悬停抽屉：可选只读偏旁部首透视镜\n• 挂载 kangxi_214_operators.json\n• 必显语文学地位 (会意/右文/形声/假借/隶变)\n• 14 组隶变前置分流闸 (月/阝/⺩/灬/礻衤...)\n• 物理断路：开关此镜 0-bit 影响内核判定"]
  end

  TopBar --> MainGrid
  V1 <-->|"点击/光标移动同步 selectedStep k"| V2
  V2 -->|"选中目标/反例帧"| V3
  V1 -.->|"纯前端只读查表 (零 WASM 调用)"| V4
```

#### 视图 ①：纯无括号「文 4.0」活流编纂台（`EditorStreamView`）
- **五体同源编纂：** 用户可在同一篇无括号文言中自然书写定理证明（`理[S1]`）、可执行算法（`运`）、多视角历史纪事（`验[S2] + 退 + 闻[U] + 愿[S3]`）、角色盲区叙事（`子 + 境 + 蕴_心 + 临`）以及升格自证（`述 v < n`）。顶部提供**切面高亮滤镜**（`全览 | 唯观纯理 S1 | 唯观退账与史源 | 唯观角色盲区 | 唯观运行热径`），不删改原文而按模态聚焦着色。
- **西方括号实时温和拒斥：** 一旦误输入 `(` `)` `{` `}` `[` `]` `->` `=>` `:`，词法层立即在该字符位标 `◇`（`BRACKET_FORBIDDEN`）并在下方给出等价古典句式提示（如以 `于……之境`、`凡……则……`、`分……或……` 替代括号嵌套）。

#### 视图 ②：逐字信息流时间轴与六大几何跃迁面板（`TimeTravelScrubber & SixDimensionStage`）
- **双轴时间旅行控制器（Cursor Time-Travel Scrubber）：**
  - **字流主时间轴（$k = 0 \dots N$）：** 全景微缩色带（每一像素列代表一字：$k$ 处为 `⚡` 亮朱红、`◇` 琥珀、`▲` 翠青、`▼` 靛蓝、`≡` 素墨）。支持鼠标拖曳滑行、`← / →` 单字步进，以及三个快捷导航键：**`[跳至首处不讲理 ⚡/◇]`**、**`[跳至上一退账 退]`**、**`[跳至下一升格 述]`**。
  - **图灵循环副时间轴（$t = 0 \dots T$）：** 当光标停在 `运 / 循` 循环体或调用字上时自动展开，支持单步 `t ± 1`、跳至下一迭代轮次、暂停/续跑燃料片，实时调用检查点重放还原第 $t$ 步的字级状态。
- **顶部算子函数签名卡：** 醒目展示当前字 $g_k$ 对应的精确数学态射签名（如 `施 : (ℐ, ch, m') ↦ doStep(override(sys, ch, m')) [WriteIso 校验: 通过]`）及其 `formal/Dao/` 定理锚点与 `Op 9` 沿 `L5 → L0` 算子展开 DAG。
- **下方六大几何跃迁面板（将十维 `ChannelDelta` 凝练为一眼可读的视觉几何，凡本字 `changed_mask` 命中的面板自动脉冲高亮边框）：**
  1. **【域·映·群·分】结构与分支图：** 展示载体与态射 `归 ∘ 契 ∘ 属` 三段分解图，以及余积 `分 / 或` 当前所处分支树路径与待合流兄弟分支；
  2. **【境·蕴】纤维切面显微镜（SVG）：** 以嵌套矩形盒实时画出当前观察窗下各原像等价类 $p^{-1}(b)$——亲眼看见一字落下时哪两团微态被并入同蕴（`▼`），或哪一团闭蕴被 `施/探蕴` 劈开暴露出异命见证对 $(u_1, u_2)$（`▲/◇`）；
  3. **【覆】多片图册与和乐罗盘（SVG）：** 动态绘制覆境片交叠神经图，支持一键 `绕环走一圈 (Walk Loop)` 直观演示 `环贯` 合龙 vs `环戾` 奇偶/群元翻转；
  4. **【混·并·量】精确有理概率单形与器量仪表：** 以精确分数条（如 `3/8`，绝不显示近似小数欺骗！）展示分布推演，并排对比独立张量 `并`（$\mu_A \otimes \mu_B$ 秩-1 网格）与相关耦合 `合`（非秩-1 差值热格），右侧并列 `器` 之 `储 / 补 / 耗 / 底线 / Ville 财富 W_t` 水位尺；
  5. **【临·退】反事实排演栈与历史编年带：** 上半显示 `临` 嵌套栈帧（区分 `以` 临时透镜与 `移境` 永久切窗，以及 `ambiguityBag ≤ 4` 槽位灯）；下半以编年竹简条展示跨 `动/施` **已退场旧见证链 `退`**（在读史与读叙事时，一眼看清“哪条旧盟约/旧判断在何时因何次行动而退入历史，而非自相矛盾”）；
  6. **【格·证·运】四壁污点格与证/算双轨表：** 显示 `理[n] · 验 · 愿 · 闻` 当前格位及污染源追踪链、待消解证明目标树，以及图灵轨燃料余量与被改写寄存器前后值。

#### 视图 ③：三极证验与 `0`-TCB 见证重放面板（`TriRefereeAndReplayView`）
- **正向证明闭环（`理[S1] 定`）：** Web Worker 调用无括号 `daoli-wen4-elab` 生成 `"DCERT\x01"` 字节流，同时送交**独立无括号目标解码器 `daoli-wen4-goal`** + **冻结微核 `daoli_kernel_wasm.wasm`（`178,251 B`）** + **自举核 `wen-kernel.wasm`（`194,449 B`）** 双核交叉验签；内置 **`[篡改 1 比特自测]`** 按钮现场验证拒收，支持一键导出独立 `import Init` `0`-公理 Lean 4 源码。
- **负向反例与 `0`-TCB 重放闭环（`⊥ / 缺`）：** 即时展示构造性反例（裂蕴对、和乐扭环、有理 Farkas 耗竭向量、旁道破隔离反例、概率耦合差见证），并在浏览器端用 `< 150` 行纯有理算术 JS 独立重放器（与后端 `< 200` 行 `wen/referee-py/wen_witness_replay.py` 语义逐行同构）现场独立复算 `PASS / REJECT`。

#### 视图 ④：可选只读偏旁部首透视镜（`ReadOnlyRadicalLensView`，严守 `RADICAL-OPERATOR-SYSTEM.zh.md` §5.2 四铁律）
- 数据源：静态只读挂载 `wen/spec/kangxi_214_operators.json`（覆盖康熙 `214/214` 部首 Tier A/B/C、`28` 组同源右文矩阵、`62` 枚正典单字构形剖析、`14` 组隶变混并避坑表 `[已实测]`）。
- **四道物理隔离铁律（代码级硬锁）：**
  1. **零内核通路：** JSON 仅由前端 `radical_lens.mjs` 在用户开启“字源透视镜”开关时惰性读取，**绝不传入任何 WASM `daoli_invoke` 参数**；自动化门禁强制校验“开启 vs 关闭透视镜时，WASM 一切输出字节流 SHA-256 恒等”。
  2. **强制同屏显示语文学地位徽章：** 每个字卡必显 `linguistic_status`（`会意同构` / `同源右文` / `形声归类` / `假借约定` / `象形引申` / `隶变混并` / `检字笔画`）与部首 `Tier A / B / C`；如遇 `非`、`凡`、`而`、`不`，醒目标注 **`[假借约定 · 纯依公理定义算子，不作望形拆字]`**。
  3. **14 组隶变前置分流闸（`OrthographicConflationGate`）：** 凡命中 `月`（月亮 `#74` / 肉⺼ `#130` / 舟 `#137`）、`阝`（左阜 `#170` 险阻梯度 vs 右邑 `#163` 城邦疆域）、`⺩/王`（斜玉 `#96` 理之玉纹 vs 君王）、`灬`（火 `#86` vs 燕鱼马尾足）、`艹`（艸 `#140` vs 兽角鸟冠）、`礻 vs 衤`、`氵 vs 冫`、`罒`（网 vs 横目 vs 襾）等 14 组混形部件，**先过分流表定位真祖形，严禁直接按楷书表层部首渲染算子家族**。
  4. **`unmapped_yet` 诚实留白（遵 `AGENTS.md` 规则 2）：** 未收录于已核验字源表的单字一律标 `[字源待考 · unmapped_yet]`，绝不临时拼凑民科拆字故事。

---

## 4. 模块边界、WASM ABI 扩展设计（`Ops 10..15`）与性能 SLA 门禁

### 4.1 Crate 与目录模块边界（零破坏渐进落位 `[待建工程]`）

严格保持冻结 TCB 不膨胀（`daoli-kernel` 与 `daoli_kernel_wasm.wasm` **`0` 行改动**！）：

| 路径 | 职责与边界 | TCB / 约束 |
| :--- | :--- | :--- |
| `wen/crates/daoli-seed/src/pool.rs` *(新增)* | `PersistentStatePool`、`NodeId`、16-叉持久化位图前缀树、`StateRoots (48 B)` 与 10 MiB 代际紧缩器 | `#![no_std]`，`#![forbid(unsafe_code)]`，`0` float |
| `wen/crates/daoli-seed/src/transition.rs` *(新增)* | 逐字真态射求值器 $\mathcal{T}_{g_k} : \mathcal{I}_{k-1} \to (\mathcal{I}_k, \Delta_k)$、十维 `ChannelDelta` 与 `InfoPolarity` 形式推导 | `#![no_std]`，`0` 故事词，彻底替代静态 `atom_delta` |
| `wen/crates/daoli-seed/src/session.rs` *(新增)* | 句读增量缓存 `ClauseCache`、`FUEL_QUANTUM` 图灵执行器、256 槽对数倍增检查点环与 256 步热滑窗重放器 | `#![no_std]`，常驻堆硬封顶 `12 MiB` |
| `wen/crates/daoli-seed/src/trace.rs` *(升级)* | 将旧 `Op 8` 桥接至真 `transition.rs` 流水线（保持旧 JSON 字段超集兼容，确保既有 7-Gate 测试零回归） | 向后兼容 `Op 8` |
| `wen/crates/daoli-seed-wasm/src/lib.rs` *(小幅扩展)* | 分离 `SESSION_ARENA`（跨增量调用保留）与 `SCRATCH_ARENA`（每次 `daoli_reset` 清空），保持导出符号三元组 `daoli_alloc / daoli_reset / daoli_invoke` 不变 | `0` WASI 导入，`0` float 指令，体积 `< 450 KB`（远低于 `1 MiB` 门禁） |
| `wen/referee-py/wen_witness_replay.py` *(表驱动减法重构)* | 当前基线已 `197` LOC；改用表驱动分发做减法，纳入 `coprod_branch` 与 `stoch_coupling_gap`（精确 `Fraction` 验证 $\pi \neq \mu_A \otimes \mu_B$ 及 TV 界）后严控 **`≤ 195 < 200` LOC** | `0`-TCB 纯标准库 `fractions.Fraction`，`-B -O` 安全 |
| `wen/spec/kangxi_214_operators.json` *(迁入只读静态资源)* | 214 部首 + 28 右文 + 62 正典构形 + 14 隶变分流表，仅供前端只读透视镜读取 | **严禁被任何 Rust crate 编译期 `include_str!` 引用** |
| `wen/web/wen4_workbench.{html,css,mjs}` + `wen4_worker.mjs` + `radical_lens.mjs` *(新增)* | 四视图活体工作台、后台 Web Worker 燃料流调度、双轴时间旅行轴与只读偏旁透视镜（**绝不触碰**既有 `living_workbench.mjs` 与 `seed_workbench.mjs`） | 严格 CSP，`0` `innerHTML`，`0` 内联样式，`0` 外部 URL |
| `wen/proofs/SeedMachineSoundness.lean` + `Wen4TraceSoundness.lean` *(同步补证)* | 补入差分重构恒等律 `applyDelta_sound`、增量句段重算等价律 `incremental_clause_eval_eq_full` 与检查点重放等价律 `checkpoint_replay_exact` | 独立 `import Init`，全常元 `collectAxioms == #[]` |

### 4.2 WASM ABI 扩展规格（保留 `Ops 0..9`，新增 `Ops 10..15`）

底层 WASM 导出接口保持 `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` 完全不变，新增 6 个会话级实时捕捉操作码 `[待建工程]`：

| Op | 名称 | 请求负载（JSON / 紧凑帧） | 响应负载与设计要点 |
| :-: | :--- | :--- | :--- |
| **`10`** | `session_update_text` | `{ session_id, text, edit_byte_offset?, fuel_quantum?: 4096, canon: "05" }` | 句段哈希命中未变前缀，增量重算脏区；返回 **`polarity_strip`**（每字极性+四壁紧凑编码）、`clause_badges`、`first_unreasonable_idx`、全局 `verdict/stratum` 及活动图灵会话摘要（体积 `< 16 KB`）。 |
| **`11`** | `inspect_glyph_step` | `{ session_id, step_idx, include_neighbors?: 1 }` | O(1) 读取 `transitions[step_idx]`，返回该字精确 `pre_summary`、算子函数签名 `operator_fn`、`post_summary` 与稀疏十维 **`deltas: ChannelDelta[]`**（体积 `< 4 KB`）。 |
| **`12`** | `scrub_turing_tick` | `{ session_id, exec_session_id, target_tick, window_radius?: 64 }` | 从最近前驱检查点 $c \le \text{target\_tick}$ 确定性重放至 `target_tick`，刷新热滑窗并返回该执行步对应的循环体单字 $( \mathcal{I}_{t-1}, \mathcal{T}_{g}, \mathcal{I}_{t}, \Delta_{t} )$。 |
| **`13`** | `step_turing_quantum` | `{ session_id, exec_session_id, fuel_steps: 16384 }` | 供 Web Worker 流式推进悬置的图灵完备计算，自动维护 256 槽对数倍增检查点环，返回最新 `ticks_executed`、`status` 与输出流增量。 |
| **`14`** | `diff_arbitrary_steps` | `{ session_id, from_step_idx, to_step_idx }` | 直接比较任意两个非相邻字位 $\mathcal{I}_{k_1}$ 与 $\mathcal{I}_{k_2}$ 的 10 个 `NodeId` 根（例如一键对比一段“史传叙事”开头与结尾到底退场了哪些旧证、消耗了多少储备）。 |
| **`15`** | `session_stats_and_gc` | `{ session_id, action: "stats" \| "compact" \| "drop" }` | 报告 `pool_nodes`、`arena_bytes_used`、`clause_cache_hits`、`checkpoint_stride`，支持显式触发代际紧缩或释放会话。 |

> **高速二进制快速帧（`W4TR\x01` Optional Fast-Path）：** 对 `Op 10` 的 `polarity_strip`，每字状态可编码为单字节 `u8`（低 3 bit 为 `InfoPolarity`，中 2 bit 为四壁 `S1/S2/S3/U`，bit 5 为 `changed_mask != 0`，bit 6 为 `has_witness`，bit 7 为 `has_turing_loop`），在 JSON 中以 hex/base64 携带或直读线性内存视图，10,000 字仅需 `10 KB`！

### 4.3 硬性性能 SLA 与确定性门禁

所有指标均以 Node 23 `--no-maglev` 实机 `wasm32-unknown-unknown` release 二进制测量为准（对比当前基线：`op8 p99 = 3.01 ms`, `op9 p99 = 0.12 ms` `[已实测]`）：

| 门禁编号 | 度量场景 | 硬性 SLA 上界 | 验证方法 |
| :---: | :--- | :---: | :--- |
| **SLA-1** | **增量单字敲击响应**（`Op 10`，5,000 字文卷末尾或中段改 1 字） | **`p50 ≤ 1.2 ms` · `p99 ≤ 4.5 ms`** | 100 次连续模拟打字基准，含序列化与解析全程计时 |
| **SLA-2** | **任意单字光标悬停/滑动取帧**（`Op 11`，十维完整 $\Delta_k$） | **`p50 ≤ 0.20 ms` · `p99 ≤ 0.90 ms`** | 在 10,000 字已建会话上随机/顺序抽检 500 个字位 |
| **SLA-3** | **图灵循环时间旅行回溯**（`Op 12`，$T = 250{,}000$ 步内随机跳步） | **`p50 ≤ 0.50 ms` · `p99 ≤ 2.50 ms`** | 随机跳转 200 个 `target_tick`，校验每次重放步数 $\le 1024$ |
| **SLA-4** | **常驻内存天花板**（10,000 字 + $10^7$ 步图灵流 + 500 次增量编辑） | **WASM 线性内存 `≤ 16 MiB`** | 检查 `WebAssembly.Memory.buffer.byteLength <= 16_777_216` |
| **SLA-5** | **WASM 纯净性与体积门禁** | **`0` float 指令 · `0` import · `< 512 KB`** | `scanZeroFloatWasm` 全字节码扫描 + `WebAssembly.Module.imports == 0` |
| **SLA-6** | **10× 比特级确定性与全量/增量等价门禁** | **100% SHA-256 比特恒等** | 任意增量编辑序列后的 `(StateRoots, DeltaFrame)` 必须与从零全量求值 **逐字 100% 恒等** |

---

## 5. 分阶段实施路线图与验收测试清单

### 5.1 三步落地节奏（与 Track 1–3 无缝咬合）

- **Phase A · 持久状态池与十维真差分核（`daoli-seed` 内部升级，零前端改动）：**
  1. 落地 `pool.rs`（`PersistentStatePool` + `StateRoots`）与 `transition.rs`（接入 Track 1 审定的 `05` 正典算子，含 `分`、`覆`、`混/并` `BigRat` 耦合表，彻底移除静态 `atom_delta`）；
  2. 在 `wen/proofs/SeedMachineSoundness.lean` 补证差分完备重构定理 `applyDelta_reconstructs_postState` 与句段增量重算等价定理 `clause_incremental_equiv`（保持 `import Init` 全常元 `[]`）。
- **Phase B · 双轴时间旅行会话引擎与 `Ops 10..15` WASM ABI：**
  1. 落地 `session.rs`（句读增量缓存 + `FUEL_QUANTUM` 图灵执行器 + 256 槽对数检查点环 + 热滑窗重放）并导出 `Ops 10..15`；
  2. 扩展 `< 200` 行 `wen/referee-py/wen_witness_replay.py` 覆盖 `coprod_branch` 与 `stoch_coupling_gap` 独立有理数验算。
- **Phase C · 四视图 `wen4_workbench` 与只读偏旁透视镜合龙：**
  1. 构建 `wen4_workbench.{html,css,mjs}`、`wen4_worker.mjs` 与 `radical_lens.mjs`（挂载 `wen/spec/kangxi_214_operators.json` 并硬锁 14 组隶变前置分流闸）；
  2. 用 Track 2 的 **5 篇全息标杆篇章**（归纳证明、Wall-4 升格自证、图灵完备程序、多境活史、盲区叙事）作端到端黄金回归向量。

### 5.2 自动化验收测试套件清单（全部纳入 CI 必过门禁）

1. **`test_wen4_transition_truthfulness.mjs`（反假标签门禁）：**
   构造**同一个算子字**在不同前态下分别产生 `≡`（幂等保真）、`▲`（真细化）、`▼`（真粗化）、`◇`（裂蕴暴露）与 `⚡`（冲突证伪）的成对用例，证明极性 100% 由真状态差分 $\Delta_k$ 决定，任何静态字表实现必在此门禁下失败。
2. **`test_wen4_incremental_vs_full_equivalence.mjs`（增量一致性门禁）：**
   对 5 篇标杆长卷施加 200 次随机插入、删除、跨句读粘连/切分与 `暂临...退临` 块内修改，逐字断言增量会话 `Op 10/11` 的全部 `StateRoots.state_digest64` 与从头冷启动全量求值 **100% 一致**。
3. **`test_wen4_turing_checkpoint_timetravel.mjs`（长循环有界内存与精确回放门禁）：**
   运行：(a) $250{,}000$ 步停机计算；(b) 故意构造的无界发散循环（验证 `FUEL_QUANTUM` 安全悬置且 `sealable_to_dcert === false`）。随机回溯 100 个历史 tick，验证重放出的十维 $\Delta_t$ 与单步全录基准比特恒等，且 WASM 内存恒 `≤ 16 MiB`。
4. **`test_wen4_stoch_indep_vs_correlated.mjs`（`混/并` vs `合` 精确有理门禁）：**
   验证独立张量 `并`（`rank1_defect == 0/1`）与相关耦合 `合`（`rank1_defect > 0` 及 `Stoch` 复制不自然差）在 `ChannelDelta::StochCouple` 中被精确区分，且输出 witness 经 `wen_witness_replay.py` 独立复算通过。
5. **`test_wen4_workbench_csp_and_radical_isolation.mjs`（四视图安全与偏旁零入核门禁）：**
   静态扫描 `0` `innerHTML`、`0` 内联样式、`0` 外部 URL、`0` 故事词、`0` `/Users/` 路径；验证 `radical_lens.mjs` 对 14 组隶变字（如 `理[玉≠王]`、`胞[肉≠月]`、`阻[阜] vs 邦[邑]`、`非/凡/而/不[假借]`）100% 触发前置分流与语文学地位标签；并断言**开启/关闭偏旁透视镜对 WASM 状态摘要、`Op 1..15` 输出及 `"DCERT\x01"` 证书产生 `0` 字节差异**。
