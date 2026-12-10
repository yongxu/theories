# 卷七 · 「差分即执行」完整捕捉引擎、无界条件纤维检查器与跨尺度 `子` 涟漪架构

> **所属总纲：** [`WEN4-MASTER-PLAN.zh.md`](./WEN4-MASTER-PLAN.zh.md) 深度补强 Track B（回应 Ren 关于“条件不断拆细绝非固定几个 bit”与“如何确保完整捕捉每个字对信息/变化/`子`的全部影响”两项核心追问）
> **配套数学卷：** [`06-open-precondition-fibers-and-complete-capture.md`](./06-open-precondition-fibers-and-complete-capture.md) · **基线约束：** `#![no_std]` + `#![forbid(unsafe_code)]` · `0` 浮点 · `0` 故事词 · `SessionSlab ≤ 12 MiB` · `SLA-1 p99 ≤ 4.5 ms`

---

## 1. 用 Rust 类型系统把“漏捕/暗改”变成编译错误（Delta-IS-Execution）

传统解释器“先原地改状态、再顺手写日志”，只要漏写一行日志就会产生幽灵状态变化。为从工程根基上**100% 锁死“凡发生之变化必在 $\Delta_g$ 中，凡不在 $\Delta_g$ 中必零变化”**，`daoli-seed` 将状态池封装进唯一受控微模块 `sealed_slab`，令算子函数在类型层面**物理丧失直接改写世界状态的能力** `[待建工程]`：

```rust
pub mod sealed_slab {
    /// 12 MiB 持久池与 10 槽根句柄的所有内部数组/字段一律私有（连 crate 内算子模块亦不可直接写！）
    pub struct SessionSlab {
        nodes: ArenaVec<DagNode>,           // private: 仅本模块 commit_delta 可追加
        transitions: ArenaVec<GlyphFrame>,  // private: 主字流与 L1→L0 折叠子带
        zi_index: ZiTopologyIndex,          // private: 跨尺度 母↔子 与横向耦合反向索引
        current: StateRoots,                // private: 当前 10 槽 NodeId(u32) + state_digest64 (48 B)
    }

    /// 零内部可变性只读视图：无 Cell / RefCell / UnsafeCell，#!(forbid(unsafe_code))
    #[derive(Clone, Copy)]
    pub struct ReadOnlyStateView<'a> { slab: &'a SessionSlab }
    impl<'a> ReadOnlyStateView<'a> {
        pub fn roots(&self) -> StateRoots { self.slab.current }
        pub fn inspect_node(&self, id: NodeId) -> &DagNode { &self.slab.nodes[id] }
        pub fn zi_topology(&self) -> &ZiTopologyIndex { &self.slab.zi_index }
    }

    /// 唯一合法状态提交门（全引擎 < 95 LOC）：校验写足迹 → 应用原子差分 → 硬件级 Frame 断言 → 触发 子 涟漪
    pub fn commit_delta(
        slab: &mut SessionSlab,
        proposal: &ProposedDelta,
    ) -> Result<CommitReceipt, FrameViolation> { /* 见下 4 步铁闸 */ }
}

/// 所有算子（L0 原语与 L1 复合字）唯一合法的求值签名：拿不到 &mut SessionSlab！
/// ScratchBuf 仅限 4 MiB 单步草稿区（每次 daoli_reset 清零），与持久态物理断路。
pub type OperatorEvalFn = fn(
    op: &GlyphOp,
    state: &sealed_slab::ReadOnlyStateView<'_>,
    scratch: &mut ScratchBuf,
) -> ProposedDelta;
```

**`commit_delta` 四步强校验流水线（单字耗时 `< 40 μs`）：**
1. **前态指纹锁：** 校验 `proposal.pre_digest64 == slab.current.state_digest64`，杜绝并发/过期脏写；
2. **显式写足迹前置核准（`WriteFootprint`）：** 每个 `ProposedDelta` 必须声明 `(root_mask10: u16, zi_writes: SmallVec<[ZiId; 4]>, chan_writes: SmallVec<[(ZiId, ChanId); 4]>)`；若任一 `MutationAtom` 指向足迹外槽位，**在改写发生前立即拒绝并返回 `Err(FrameViolation::UndeclaredTarget)`**；
3. **四账纯函数落盘与位级框定断言（Frame Assertion）：** 仅由 `MutationAtom` 构造新持久化 `NodeId` 生成 `post_roots`；逐槽断言凡 `(root_mask10 & (1 << c)) == 0` 之通道必有 `post_roots.slot(c) == pre_roots.slot(c)`，且凡不在 `CausalScope(chan_writes)` 内之邻道读数 `NodeId` 逐比特未变；
4. **内联跨尺度涟漪闭合：** 同步调用 `ZiRippleEngine::propagate` 生成 `Δ子`，打包四账（`ΔΦ · Δ信 · Δ变 · Δ子`）写入不可变 `GlyphFrame` 并推进 `slab.current`。

---

## 2. 开放条件纤维 $\Phi_g$ 的无界 DAG 编码与实时四裁决引擎

**彻底厘清“4-bit 外护栏”与“无界条件纤维 $\Phi_g$”的分工：**
- **`W4TR\x01` 中的 4-bit `WallTaint`（`{S2 验, S3 愿, U 闻, Eff 运}`）：** 仅负责认识论四壁与停机隔离，**绝不承担算子适用条件**；
- **算子适用条件纤维 $\Phi_g$（`PrecondFiberId(u32)`）：** 驻留于 `SessionSlab` 的**无界深度内容寻址约束 DAG**。当算子沿 `施 ⊃ 持 ⊃ 拿 ⊃ 轻拿满水热瓷杯` 无限拆细时，每一步细化只是向 DAG 追加新的 `NodeId` 合取节点（反单调收窄适用域 $\mathrm{Dom}(g_{\text{细}}) \subseteq \mathrm{Dom}(g_{\text{粗}})$），**零固定 bit 上限、零 Cyc 常识表硬编码** `[待建工程]`：

```rust
pub enum PrecondNode {
    Top,                                                        // ⊤：无附加限制
    DomainSub { arg: SlotId, target_dom: DomId },               // 域属：实参承载域 ⊑ 目标域（无显式映桥则正交检验）
    HorizonClosed { arg: SlotId, pred: PredId, win: HorizonId },// 境·闭蕴：在指定观察窗内满足特征闭蕴（如刚性定界）
    ScaleInEq { lhs: ScaleTermId, cmp: ScaleCmp, rhs: ScaleTermId }, // 量·不逾：精确 BigRat 标度不等式（如 物之重 ≤ 握力）
    SurgicalIso { zi: SlotId, chan: ChanId },                   // 施：目标通道具备写隔离护毯
    CoverGlued { atlas: AtlasId },                              // 覆：多片局部约束存在全局环贯截面
    YuanPermitted { norm_pred: PredId },                        // 愿[S3]：正交规范许可（独立于物理可行性！）
    All(NodeSliceId),                                           // 合(∧)：任意有限多条子条件无界叠加
    Any(NodeSliceId),                                           // 分(∨)：余积多分支适用条件
    Refines { coarse: PrecondFiberId, added: PrecondFiberId },  // 反单调细化链：遇 探蕴 裂口可运行时动态生长新叶！
}
```

### 2.1 实时四裁决器（`adjudicate_precond`）在「`拿` 细化族」上的零故事词推演

`L0` 内核不含“杯/水/山/情”一字；以下结构全由 `wen4_grammar_v1` 在 `L1` 显式声明承载域与属性（设 `有形质域` 与 `心感态域` 为互不相交顶层 `立定域曰`，`拿` 细化 `施` 并带条件 $\Phi_{\text{拿}} = \text{DomainSub}(\text{有形质域}) \land \text{HorizonClosed}(\text{刚性握界}) \land \text{ScaleInEq}(\text{客之重} \le \text{主之握力})$）：

| 输入组合（及 α-置换等价族） | $\mathrm{Im}(\text{客}) \cap \mathrm{Dom}(\Phi_{\text{拿}})$ 实时求值过程 | `ΔΦ` 四裁决与极性 | 引擎精确输出与修复/桥接机制 |
| :--- | :--- | :---: | :--- |
| **① 相容入域**<br>（如 `拿杯`） | `DomainSub` 通（`杯 ⊑ 有形质域`）∧ `刚性握界 = 定` ∧ `重(1) ≤ 握力(10)` | **`定` (`▲/≡`)** | 条件全满足，正常生成 `Δ变`（位置迁移）与 `Δ子` |
| **② 同域缺闭蕴中介**<br>（如 `拿散水`） | `DomainSub` 通（`水 ⊑ 有形质域`）∧ `重(2) ≤ 握力(10)`，唯独流体在徒手窗下 **`刚性握界 = 缺`** | **`缺` (`◇`)**<br>`MISSING_CLOSURE_MEDIATOR` | 绝不误判为逻辑矛盾！精确吐出缺口谓词 `需刚性握界`；补写 **`盛水于器 而 拿其器`** 即转为 **`定`** |
| **③ 同域越标度界**<br>（如 `拿山`） | `DomainSub` 通 ∧ `刚性握界 = 定`，但 `BigRat` 求解得 `重(10000) > 握力(10)` | **`悖 / 逾` (`⚡`)**<br>`SCALE_BOUND_EXCEEDED` | `F3` 输出精确有理亏格差 `余量 = -9990`，阻断执行 |
| **④ 异域正交空交**<br>（如 `拿情`） | `情 ⊑ 心感态域`，与 `有形质域` 交集为 $\varnothing$ 且环境无显式跨态射 `映` | **`悖` (`⚡`)**<br>`ORTHOGONAL_DOMAIN_EMPTY` | 当场判定域正交“不讲理”；唯有显式建立同构/隐喻投射 **`立映曰寄情于信物，自心感态域至有形质域`** 后写 `拿其信物`，方合法放行并在 `Δ信` 记下投影并纤 `▼` |
| **⑤ 物理通而违愿**<br>（如 `未许而拿他杯`） | 物理三条件全 `定`，正交 `YuanPermitted` 检出违背当前 `愿[S3]` 立向 | **物理 `定` ∧ 规范 `愿警` (`◇` + `S3`)** | 严守 **`独 ⊭`**：既不谎称“手物理上拿不动”，也不让物理可行抹掉 `S3` 规范违例账 |

### 2.2 纯无括号 `wen4_grammar_v1` 实景声明与 `探蕴` 动态长叶协议

以下展示 `拿` 及其反单调细化链在 `L1` 中如何以 **100% 零西方括号、强制 `曰/具/之` 显式引入** 编码，以及遇到现实新裂口时如何在不改 `L0` 一行代码的前提下动态长出新条件叶：

```text
立定域曰质物，具重、刚界、温皆属自然数。
立定域曰心境，具悲欢属自然数。
立定域曰执者，具握力、耐温皆属自然数。
立定曰持，入主属执者、客属质物，须客之重不逾主之握力：施于客之位为主之掌。
立定曰拿，细化持，入主属执者、客属质物，增须客之刚界逾零：由持以主与客。
立定曰瓷杯，属质物；立定曰散水，属质物；立定曰巨山，属质物；立定曰离情，属心境。
立映曰寄情于佩，自心境至质物，谓以玉佩载心境之悲欢。
```

- **动态细化生长（`探蕴` → `PrecondNode::Refines`）：** 若在 `验[S2]` 现场实测发现 `拿` 虽满足 `重 ≤ 握力 ∧ 刚界 > 0`，却在 `客之温 > 主之耐温`（滚烫瓷杯）时触发握持失败 `裂蕴`，引擎无需修改 `L0` 或推翻旧定义，直接在 `SessionSlab` 中以 `Refines { coarse: Φ_拿, added: ScaleInEq(客之温 ≤ 主之耐温) }` 派生细化算子 `稳拿`：旧证明在 `稳拿` 子域自动继承，越温调用精准落入 `逾/缺`！

---

## 3. 跨尺度 `子` 涟漪捕捉器（`ZiRippleEngine`）与无损可缩放双层轨迹

```mermaid
flowchart LR
  PROP["ProposedDelta\n(ΔΦ · Δ信 · Δ变)"] -->|"commit_delta 唯一入口"| SLAB["SessionSlab 更新\n+ Frame 位级断言"]
  SLAB -->|"脏子集 zi_writes"| RIP["ZiRippleEngine 增量传播 O(|Cone|)"]
  RIP --> A1["① 本子五判准健康差\n(多态·闭蕴·写隔离·余裕·无戾)"]
  RIP --> A2["② 横向因果光锥\n(受波及邻子 vs 写隔离护盾子)"]
  RIP --> A3["③ 纵向母↔子尺度链\n(动振荡屏蔽[绿] vs 内蕴上透/跨蕴合透[红])"]
  A1 & A2 & A3 --> W4["Zoomable W4TR (2 B/glyph)\n默认展 L1 聚合 Δ_W · 点击 <0.3ms 下钻 L0 原子带"]
```

### 3.1 `ZiRippleEngine` 三轴增量传播（锚定 `Dao.Core.ScaleUnit` `[已证]`）

`SessionSlab` 维护持久化 `ZiTopologyIndex`（每个 `子` 的父 `母子` 指针、子单元列表与耦合通道图）。每次 `commit_delta` 仅沿 `zi_writes` 的局部因果锥增量传播，绝不扫全图：

1. **本 `子` 五判准健康向量（`SelfZiHealthDelta`）：** 对被改写 `子` 即时重核五判准（非退化异态 $b_1 \neq b_2$、`动象` 闭蕴、通道写隔离、`储 - 底线` 余裕、内部覆境无戾），记录任一判准的退化或失守（如耗竭致 `子` 解体入 `退` 账）。
2. **横向写隔离光锥（`HorizontalConeDelta`）：** 沿耦合边扫描邻 `子`——受 `ModularWriteIsolated` 保护的非下游通道记入 `shielded_peers`（并由 Frame Assertion 确认读数零变化）；共享未隔离环境池（`属` 旁道）或下游通道记入 `rippled_peers`，一旦旁道暗抽共享储备越底线，立即标出 `TEAR_AMBIENT_SIDECHANNEL`。
3. **纵向 `微子 ↠ 母子` 护盾判别与早停（`VerticalAscentDelta`）：** 沿 `parent_of` 逐层上溯：
   - **早停快径（`DYNAMIC_OSCILLATION_SHIELDED` · 绿）：** 若微 `子` 虽发生状态步进或内部振荡，但前后态落入父 `母子` 同一闭合宏纤维 $p_{\text{母}}^{-1}(c)$ 且未穿破父底线，则严格判定**动振荡已被母窗屏蔽**，**当层 `O(1)` 终止上溯**！
   - **穿透告警（`INTRA_YUN_LEAKAGE` / `INTER_YUN_AGGREGATION_LEAKAGE` · 红）：** 若微 `子` 发生命运裂蕴（静态不可屏蔽之 `内蕴上透`）或粗化合并异命闭蕴（`跨蕴合透`），红色涟漪一路上推至顶层受损 `母子`，工作台同步高亮整条穿透链。

### 3.2 `L1 ↔ L0` 可缩放双层轨迹（Zoomable `W4TR\x01`，不破 `2 B/glyph` 与 `4.5 ms` SLA）

启用 `WEN4-MASTER-PLAN.zh.md` §4.2 预留的 `bits[12..15]` 中的两位：**`bit[12] = has_zoom_subtape`**（复合 `L1` 字可下钻）、**`bit[13] = has_zi_ripple`**（触发跨 `子` 涟漪），主轨迹流**维持严格 `2 B/glyph`（万字 `20 KB`）零膨胀**：
- **默认宏观视图（`L1` 聚合）：** 对复合字 $W$（如 `拿`，无环秩 $r \ge 1$），底层展开求值产生的 $m$ 步 `L0` 微帧写入 `SessionSlab` 连续子带 `subtape[s .. s+m)`，顶层 `GlyphFrame` 仅挂 `zoom_span = Some((s, m))` 与 Kleisli 复合总差分 $\Delta_W = \Delta_{m} \circ \cdots \circ \Delta_{1}$（`Op 10` 热路径免序列化微帧，稳守 `p99 ≤ 4.5 ms`）；
- **无损显微下钻（`L1 → L0`）：** 用户在工作台点击复合字 $W$（或调低缩放滑块 `L5 → L0`）时，`Op 11` 直接按 `zoom_span` 切片读取现成 `subtape[s .. s+m)`（`< 0.3 ms`，零重算、零黑箱跳步），且验证恒等式 `compose(subtape[s..s+m]) == Δ_W` 恒成立。

### 3.3 四账合一结构体（`ProposedDelta`）、`ZoomSpan` 与 `12 MiB` 容量核算

为与数学卷 [`06`](./06-open-precondition-fibers-and-complete-capture.md) 的「四维正交完备账」逐字段对齐，`ProposedDelta` 与已提交 `GlyphFrame` 严格统一为四块正交载荷，杜绝任何散落账外的隐式状态：

```rust
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ZoomSpan {
    pub subtape_start: u32, // SessionSlab.subtape 起始微帧索引
    pub subtape_len: u16,   // L0 微帧步数 m（原语字为 0）
    pub unfold_rank: u8,    // 复合算子无环秩 r (0..32)
}

pub struct ProposedDelta {
    pub pre_digest64: u64,              // 绑定前态指纹
    pub footprint: WriteFootprint,      // 显式声明允许改写的 root_mask10 + Zi/Chan 集合
    pub delta_phi: PrecondOutcome,      // 账一 ΔΦ：PrecondFiberId 命中路径与四裁决 (定/缺/逾/悖 + 愿警)
    pub delta_info: InfoAccountDelta,   // 账二 Δ信：境/蕴 划分粗细、分 支路、覆 和乐、混/并 单形与 格 污点
    pub delta_change: ChangeAccountDelta,// 账三 Δ变：动/施 写通道原子集、量 储耗补、临 栈帧、退 封存与 运 步进
    pub zoom_span: ZoomSpan,            // L1→L0 无损缩放锚点（由展开器自动填入）
}

pub struct ZiRippleReport {             // 账四 Δ子（由 commit_delta 内联 ZiRippleEngine 唯一生成）
    pub self_health: SmallVec<[(ZiId, FiveCriteriaMask, FiveCriteriaMask); 2]>,
    pub shielded_peers: SmallVec<[ZiId; 4]>, // 写隔离护盾确认 0 扰动邻子
    pub rippled_peers: SmallVec<[(ZiId, RippleKind); 4]>, // 下游耦合或 TEAR_AMBIENT_SIDECHANNEL
    pub vertical_chain: SmallVec<[(ZiId, ShieldOrLeakTag); 4]>, // 动振荡屏蔽(绿) vs 内蕴上透/跨蕴合透(红)
}
```

**内存与延迟预算复核（万字长卷 + 平均每复合字 6 步 `L0` 微展开 + 500 个活跃 `子`）：**
- **无界条件纤维池：** `PrecondNode` 每节点 `16 B`（Hash-Consing 去重后万字长卷典型唯一条件节点 `< 4,096` 枚 $\approx$ **`64 KB`**）；
- **`ZiTopologyIndex` + `ZiRippleReport`：** `500` 个跨尺度 `子` 反向拓扑索引 `< 32 KB`，万字稀疏涟漪报告 `< 380 KB`；
- **`ZoomSpan` 子带 `subtape`：** 设万字中 `3,000` 枚为 `L1` 复合字（均展 `6` 步紧凑微帧 $\times 64\text{ B}$）$\approx$ **`1.15 MB`**；加上主带 `4.6 MB`，总占用 **`~6.2 MB ≤ 12 MiB` `SessionSlab` 硬上限**；
- **工作台联动（`Op 11` 扩展）：** `inspect_glyph_step` 新增可选参数 `zoom_level: "macro" | "atomic"`，前端中枢面板新增 **【`子` 跨尺度涟漪树】** 卡片（绿盾标早停母子、红线标上透链路、灰盾标写隔离邻子），一键下钻复合字内部每一枚 `L0` 原语微帧。

---

## 4. 四道完整性反作弊门禁（直接并入总蓝图 `M2` 必过铁闸）

在 `WEN4-MASTER-PLAN.zh.md` §5.2 `M2` 验收套件中新增以下四道自动化反作弊探针，任一未过即阻断放行：

| 探针代号 | 攻击/压力构造 | 硬性验收判据（`EXIT=0`） |
| :---: | :--- | :--- |
| **`P-SILENT-WRITE`** | ① 静态扫描 `daoli-seed/src/ops/**` 禁用 `&mut SessionSlab`、`unsafe`、`static mut`、`Cell`、`RefCell` + `trybuild` 编译失败负例；② 随机生成 500 条算子流比对差分折叠与终态 | ① 算子越权写代码 **100% 编译失败**；<br>② `fold(I_0, Δ_1..Δ_N).state_digest64 == I_N.state_digest64` **500/500 比特恒等** |
| **`P-FRAME-LEAK`** | 注入测试伪算子：声明 `root_mask10 = 0b0001`（仅写 `EnvRoot`），却企图在 `MutationAtom` 中偷改 `ScaleRoot` 或写隔离邻道 | `commit_delta` **100% 返回 `Err(FrameViolation)`**，且回退后 `SessionSlab` 全节点哈希与调用前零字节差异 |
| **`P-ZIP-RIPPLE`** | 构造三层嵌套 `微子 → 中子 → 母子`：① 微子暗耗穿破底线；② 微子在母窗同一闭蕴纤维内周期翻转 | ① 父/祖两级 **100% 标红 `INTRA_YUN_LEAKAGE`**；<br>② 母子 **100% 标绿 `DYNAMIC_OSCILLATION_SHIELDED`** 且祖级零脏重算 |
| **`P-ORTHO-DOMAIN`** | 用 `FRESH_ALPHA_POOL` 随机符号构造零故事词同构五元组（对应 `拿杯 / 拿散水 / 拿山 / 拿情 / 显式映桥拿信物` + `违愿拿杯`），跑 20 轮随机 α-置换 | 五类结构裁决（`定 / 缺[缺中介] / 逾[量超限] / 悖[域正交] / 定[带映桥▼]` + `S3 愿警`）**20/20 轮 100% 精准分离且置换不变** |
