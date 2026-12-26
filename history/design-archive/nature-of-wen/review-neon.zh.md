# 独立架构审阅：原生《文》蓝图的端到端可实施性与 Stage 1 原生表层 / IR 设计

> **审阅者：** Gemini 4 Neon (High)（独立只读审阅，未读其他审阅稿）  
> **日期：** 2026-12-17  
> **审阅对象：** [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md)（对照 [`SYNTHESIS.zh.md`](SYNTHESIS.zh.md)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)、[`KERNEL-0-PLAN.zh.md`](../wen-unification/KERNEL-0-PLAN.zh.md)、[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 及现役 `wen/crates/daoli-wen-{ti,li,dong}` 代码实况）  
> **审阅聚焦：** 端到端架构可行性、Stage 1 原生表层语法与类型化 IR 设计、不把翻译层放进受信路径的 `KERNEL-0` 降落方案、以及 Stage 0 / Stage 1 的硬验收测试与停机线。  
> **红线遵守：** 严格遵守 [`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145) 与 [`AGENTS.md`](../../../AGENTS.md#when-to-continue)。

---

## 0. 一页核心裁决

[`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md) 的第一部分（三片定论与破除两大幻觉）站得非常稳，但第二部分（「六大原生器官」与「四阶段建造顺序」）**在真正动工实现时存在七处致命的欠规格化或自相矛盾点**。

其中**最大的一处架构裂口**是：**器官一（`KERNEL-0` 极简 μCIC 核）与器官二（四元组键控 + `CoverSite` + `ScopedCharts` + 不可逆 `Cut`）之间没有降落契约（Lowering Contract）**——既没有说明器官二的模态/仿射约束如何不污染 `KERNEL-0`（保持 3 条目 / 7 项 / 5 层级），也没有说明如果它们只活在核外，靠什么防止退化为新一轮 `DE-27`/`DE-28` 式「表层写一套、核里验空壳」。其次，蓝图把「外部 `验` 回执失灵」错误地等同于自动降级为 `缺`（混淆了 `未`、`悖` 与双边见证 `缺`，且与 `KERNEL-0` 只增不改的内容寻址库冲突），对 `Alt(w_t)` 提出了不可书写的逐词绑定要求，并缺少 Stage 0 / Stage 1 的证伪停机线。

本文随后给出一个可直接动工的最小 **Stage 1 原生表层（`wen1`）+ 类型化 IR（`WIR-1`）+ `KERNEL-0` 无翻译受信降落方案**（含完整可对照的端到端范例），以及 Stage 0 / Stage 1 的验收门禁、停机规则与过渡建议。

---

## 一、`10-conclusions-and-native-wen.zh.md` 落地时的七处关键脆弱点与未定缺口

### 1. 【最大结构裂口】器官一（`KERNEL-0`）与器官二（原生串行动力学）之间的信任边界悬空
- **矛盾所在：** [`10 §1 器官一`](10-conclusions-and-native-wen.zh.md#L44-L49) 采用 [`KERNEL-0`](../wen-unification/KERNEL-0.zh.md#L15-L22)：核内只有 **7 种项、5 种层级、5 条转换、3 种条目（定义/归纳族/设定）**，零语法、零作用域、零 `Cut`、零 `CoverSite`。但紧接着 [`10 §1 器官二`](10-conclusions-and-native-wen.zh.md#L51-L57) 要求把四元组键控、`CoverSite`、`ScopedCharts` 与不可逆 `Cut` 做成「语言一等结构」，并在 [`Stage 1`](10-conclusions-and-native-wen.zh.md#L112-L114) 要求「同时吐出可核验的规范字节」。
- **两种走不通的解读：**
  1. 若把 `CoverSite / ScopedCharts / Cut` 做进 `KERNEL-0` 判型器，会直接毁掉 `KERNEL-0` 的极简性，重演 [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs) 12 种声明的补丁怪胎；
  2. 若仅作为核外语法糖并在生成字节时擦除，则 `KERNEL-0` 根本不核验跨片区粘合（`CompatCocone`）、有损闭面分裂（`lossySealCreatesFiberSplit`）或不可逆落刀隔离（`irrevCutEscapesRollback`），重演 [`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141) / [`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142) 的「表层写得漂亮、核内验的是空壳」。
- **必要修补：** 必须明确 **「核不变、动力学入标准库 `Prelude-0` + 静态模态在 `WIR-1` 检查 + 轨迹/见证进核项」** 的三段式降落契约（详见第 二、三 节）。

### 2. `Cut` 不可逆性在非线性的 `KERNEL-0` 中无法单靠类型系统阻止「世界状态复用」
- **代码与数学事实：** [`KERNEL-0`](../wen-unification/KERNEL-0.zh.md#L55-L58) 是标准直觉主义依赖类型论（μCIC），**不是线性/仿射类型论**；变量可以自由复制和丢弃。在 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L388-L403) 的 `irrevCutEscapesRollback` 中，`World` 不被回滚是因为 `modalChartStep` 构造上只改写积类型 `World × ScopedState Epi F` 的第二分量。
- **工程漏洞：** 如果在 Stage 1 语言里把 `Cut` 仅仅实现成普通函数 `cut : World → Action → World`，用户完全可以保存落刀前的 `w0 : World`，执行 `w1 := cut w0 act` 后继续引用 `w0`，在语言层面伪造「物理回滚」。
- **必要修补：** 必须采用**三层联防**：(a) `WIR-1` 静态检查层对 `WorldToken` 实施**仿射单次消费**且硬禁止在 `ScopedCharts` 块内出现 `Cut`；(b) 降落到 `KERNEL-0` 时固化为显式只增轨迹 `Trace P w0 acts w_end`（核验证世界步进与认识栈正交）；(c) 宿主运行时硬禁止在 [`Store::lin()`](../../../wen/crates/daoli-wen-ti/src/store.rs#L568-L578) 试探覆盖层内触发任何外部 `Cut` 副作用。

### 3. `Alt(w_t)` 逐词强制绑定会导致「不可写」或「伪填充过家家」
- **问题所在：** [`10 §1 器官二`](10-conclusions-and-native-wen.zh.md#L53) 要求每段受控文进入核前显式绑定 `(Cover, w_t, Prior₀, Alt(w_t))`，缺一项就降落为带洞余律。在 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L51-L68) 的最小见证中，`Alt` 只是一个 `Bool`；但落到真实语句上，`Alt(w_t)` 若被误解为**每个字元都必须手写对比集合**，会导致书写爆炸，逼出「填个假单元素集合过关」的新型过家家。
- **必要修补：** `Alt` 的本质是**槽位级（paradigmatic slot）而非逐字级**，且必须一等区分 **`closed`（有限封闭枚举归纳族，支持穷尽消去）** 与 **`open`（开放未穷尽域，天然携带 `验` 设定标记，禁止静默宣称穷尽）**。

### 4. `CoverSite` 与 `ScopedCharts` 的交叉嵌套边界未定义，且粘合判定不可判定
- **问题所在：** [`10`](10-conclusions-and-native-wen.zh.md#L55-L56) 并列要求 `CoverSite`（非树交叉粘合）和 `ScopedCharts`（LIFO 压栈/封口），但未规定两者嵌套时的合法性：
  - 若允许 `CoverSite` 的跨度穿过一个未封口的 `PushChart` 边界把外层节点和内层反事实假设粘在一起，`outerFramesPreserved`（[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L323-L328)）会被直接击穿；
  - 蓝图要求「出现 `CoverTwistHolonomy` 环戾时立即显影冲突并阻断封口」，但在一般依赖类型论里「判定是否存在 `CompatCocone`」是**不可判定的**。
- **必要修补：** (a) **分层嵌套纪律：** `CoverSite` 只能粘合**已封口的片区面（sealed face）**，禁止跨越未关闭的 `PushChart` 帧；`ScopedCharts` 只能在单个片区内部或整体已封口状态上开启。(b) **三分结果：** 重叠区边界投影若定义等价（def-eq）则自动通过；否则必须显式给出 `glue` 见证项（`定`）或环戾反驳项 `→ 空`（`悖`），缺失见证时诚实落为带洞余律（`未`）。

### 5. 【重要概念错误】外部 `验` 回执失灵自动降为「`缺`」混淆了 `未 / 悖 / 缺` 且违背只增库不变式
- **问题所在：** [`10 §1 器官五`](10-conclusions-and-native-wen.zh.md#L75) 与 [`Stage 2`](10-conclusions-and-native-wen.zh.md#L117) 写「一旦外部观测或回执失灵（如雪蟹残差爆表 `11.304×`），系统自动将该设定所在结论的状态降为 `缺`」。这里同时踩中两个坑：
  1. **四值语义混淆：** 对照 [`ONE-WEN.zh.md §4.7`](../wen-unification/ONE-WEN.zh.md#L106-L112) 与现役 [`daoli-wen-dong/src/verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L3-L12)，`缺` 是**双边不可分见证**（已证在此境下正反皆可实现，即 `FiberSplit`），`悖` 是**反驳见证**（`claim → 空`），`未` 是**无见证 / 尚欠前提义务**。当 `EBS-SNOW-CRAB-V1` 击穿 `BayTraj.balance` 设定时：该经验设定本身被反证为 **`悖`**（若只是脚本超时/过期则为 **`未`**）；而依赖它的闭门定理 `∀ h_balance, SafeCatch` 并非变假，也未自动获得双边分裂见证，而是**撤销实例化、退回为尚欠 `h_balance` 义务的带洞余律（`未`）**——唯有额外提供一对正反模型见证时才成为 `缺`！
  2. **库可变性冲突：** `KERNEL-0` 库只增不改（[`KERNEL-0 §2.4`](../wen-unification/KERNEL-0.zh.md#L98)），已准入的 `FaceId` 不可原地改写状态。
- **必要修补：** 保持 `KERNEL-0` 内 `PositId` 与 `FaceId` 永久不可变（保证历史重放），把外部回执生命周期放在核外**活回执账本（Receipt Ledger：`PositId → Valid(receipt_hash, ts) | Stale | Refuted(counter_receipt)`）**；任何活查询在组装 `Prior₀` 时，凡命中 `Stale / Refuted` 的 `PositId` 一律禁止用于实参实例化，自动退回 `未` 余律（并把失效 `PositId` 标记为 `悖/未` 原因）。

### 6. 墙的种类与 `daoli-wen-ti` / `daoli-wen-li` 现有代码的迁移差距被低估
- **代码实况核对：** 现役 [`daoli-wen-ti/src/wall.rs`](../../../wen/crates/daoli-wen-ti/src/wall.rs#L12-L24) 仍有 **5 位墙**（`YAN / YUAN / WEN / YUN / GUI`），[`daoli-wen-ti/src/node.rs`](../../../wen/crates/daoli-wen-ti/src/node.rs#L9-L41) 仍按**单元（`Zi`）而非条目**编码并带 `Role / Reach / stratum`，[`daoli-wen-li/src/xing.rs`](../../../wen/crates/daoli-wen-li/src/xing.rs#L34-L43) 仍用旧的 `Ind { tag, ctor_tys } + SelfInd + Fix`。而 [`KERNEL-0-PLAN.zh.md C2`](../wen-unification/KERNEL-0-PLAN.zh.md#L80) 已定设定标签为 **3 种（`验 / 愿 / 闻`）**（随 `Fix` 去掉 `运`，按 `ONE-WEN §7.1` 去掉 `归`）。[`SYNTHESIS.zh.md`](SYNTHESIS.zh.md#L31) 与 [`10`](10-conclusions-and-native-wen.zh.md) 未统一这一口径，且 `10` 把 Stage 0 写成一次性替换，忽略了 `Prelude-0`（Stage 1 所需的最小 `SerialStream` / `CoverSite` / `ScopedCharts` 库条目）必须先于 Stage 1 入核。

### 7. 「双射无括号文言活皮」的时序误判与缺失停机线
- **问题所在：** [`10 §1 器官三`](10-conclusions-and-native-wen.zh.md#L61) 仍将「无括号明理文言双射皮」视为原生入口的一部分，但 [`KERNEL-0-PLAN C6 / 4.6`](../wen-unification/KERNEL-0-PLAN.zh.md#L84) 已明记现役文言皮无法从空库重建证明正文与层级推理，且 [`ONE-WEN §9`](../wen-unification/ONE-WEN.zh.md#L298) 指出无括号零回指存在天然歧义张力。同时，[`10 §3`](10-conclusions-and-native-wen.zh.md#L105-L120) 只有「过关门禁」，**没有证伪停机线**（违反 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) 与 `DE-31`）。
- **必要修补：** Stage 1 唯一可写的原生表层必须是**带清晰块界定、零歧义的受控结构语法（`wen1`）**；无括号文言退居**只读投影视图**，直到独立证明可无损往返后再讨论升级。

---

## 二、最小 Stage 1 原生表层（`wen1`）+ 类型化 IR（`WIR-1`）设计

设计原则：**极小、无歧义、人机双可读、零模板、零静默丢词、不向 `KERNEL-0` 塞入任何新原语。**

### 2.1 分层总图

```text
[自由散文 / LLM 草稿] ──(仅提议, S2)──► mirror/ (非受信显影镜)
                                             │ (人/AI 显式补全)
                                             ▼
[Stage 1 原生表层: .wen1 文本]   ──► wen1 解析器 (严格 EBNF, 零静默丢词)
                                             │
                                             ▼
[Stage 1 类型化 IR: WIR-1]       ──► 静态三纪律检查器 (均非受信):
                                     1) (Cover, Prior₀, Alt) 键控完备性 → 缺即吐 未 余律
                                     2) CoverSite/ScopedCharts 分层与有损封口检查
                                     3) WorldToken 仿射单次消费 + 禁 scope 内 Cut
                                             │
                         ┌───────────────────┴───────────────────┐
                         ▼ (仅此进入受信路径)                       ▼ (非受信, 可删可重算)
            [KERNEL-0 规范字节流]                          [Sidecar 附表]
            (仅 3 条目 / 7 项 / 5 层级 + Prelude-0)        (名字/源位置/Cover 坐标/回执锚)
                │          │          │                          │
                ▼          ▼          ▼                          │
            Key 1(NbE) Key 2(Subst) Key 3(Lean 0公理)            │
                └──────────┴──────────┘                          │
                           │ (输出 FaceId / RootId / PositSet)    │
                           └──────────────► decompile() ◄────────┘
                                         (人机审阅真正被核检的陈述)
```

### 2.2 Stage 1 原生表层（`wen1`）最小文法

采用缩进/花括号块结构（告别深层 S-表达式括号嵌套，也告别无括号歧义；支持中文/ASCII 一对一双写关键字，词法层一一映射，**不依赖语境猜测断句**）：

```ebnf
Module     := PriorBlock Decl*
PriorBlock := 'prior' '{' PriorItem* '}'
PriorItem  := Ident ':' FaceHash ('posit' WallTag ReceiptUri?)?   -- 显式绑定 Prior₀
WallTag    := '验' | '愿' | '闻'                                   -- 仅 3 标签 (KERNEL-0 C2)

Decl       := AltDecl | CoverDecl | ChartDecl | ClaimDecl

AltDecl    := 'alt' Ident '=' '{' Ident (',' Ident)* '}' ('closed' | 'open')

CoverDecl  := 'cover' Ident 'over' '[' Nat '..' Nat ']' '{'
                SpanDef+
                OverlapDef*
              '}'
SpanDef    := 'span' Ident '[' Nat '..' Nat ']' ':' TypeExpr '=>' Expr
OverlapDef := 'overlap' Ident '∩' Ident 'on' '[' Nat '..' Nat ']'
              'glue' (Expr | '?' Ident)                           -- 缺粘合见证即生成 未 洞

ChartDecl  := 'chart' Ident '(' Param* ')'
              'with' 'prior' Ident ',' 'cover' Ident ',' 'alt' Ident '{'
                Stmt*
              '}'

Stmt       := 'let' Ident ':' TypeExpr '=' Expr
            | 'step' Ident '=' TokenExpr 'on' Expr                -- (Cover, w_t, Prior₀, Alt) 步进
            | 'scope' Ident 'push' '(' 'save' Expr ',' 'enter' Expr ')' '{'
                Stmt*                                             -- 静态模态: 禁出现 cut!
              '}' PopClause
            | 'cut' Ident ':' WorldType '<-' Ident 'by' Expr ('probe' Expr)?
            | 'verdict' VerdictTag Ident ':' TypeExpr ':=' WitnessOrHole

PopClause  := 'pop' 'rollback'
            | 'pop' 'seal' '(' 'face' Expr ',' 'embed' Expr ')'
              'export' TypeExpr 'by' WitnessOrHole

VerdictTag := '定' | '缺' | '悖' | '未'
WitnessOrHole := Expr | '?' Ident                                 -- ?洞永远降落为核检过的余律
```

**四个关键设计取舍（直接封堵第一部分的脆弱点）：**
1. **`prior` 块即 `Prior₀` 握手对象：** 跨主体对话前，双方对 `prior` 块内排序后的 `(FaceHash, PositId)` 求哈希即可秒级核对是否同核（防 `B3` 同字异核）。
2. **`alt ... closed | open`：** 彻底解决逐词填 `Alt` 的灾难——`closed` 降为有限归纳族（支持穷尽分类）；`open` 自动携带 `验` 设定标记，禁止静默宣称「已穷尽所有可能」。
3. **`cover` 与 `scope` 语法级分立：** `cover` 表达交叠非树区间与 `overlap ... glue` 义务（无粘合见证时只能写 `?hole` 得 `未` 或写 `悖` 反驳）；`scope ... push ... pop` 严格只管可撤销试探与显式有损闭面。
4. **`cut w1 <- w0` 显式消耗世界句柄：** 任何试图把 `cut` 写进 `scope { ... }` 内或复用 `w0` 的程序，在进入 `KERNEL-0` 前就被 `WIR-1` 静态拦下。

### 2.3 Stage 1 类型化 IR（`WIR-1`）最小数据结构

`WIR-1` 是解析与静态模态检查的产物（非受信，约 400–600 行 Rust 即可实现完整校验）：

```rust
/// WIR-1 核心模块 IR（所有引用已解析为内容寻址 FaceId 或局部索引，零裸字符串前提）
pub struct WirModule {
    pub prior0: PriorSnapshot,        // 排序的 (LocalId -> FaceId, Option<PositMeta>)
    pub alts: Vec<AltSlotIr>,         // Closed(IndFace) | Open(CarrierFace, OpenPositId)
    pub covers: Vec<CoverSiteIr>,     // 仅允许引用已封口的 FaceId / 局部常量，禁引用未关闭 scope 变量
    pub charts: Vec<ChartIr>,
}

pub struct PositMeta {
    pub posit_id: [u8; 32],           // 区分同类型不同观察（防 甲=乙 靠 refl 混同）
    pub tag: PositTag,                // Yan | Yuan | Wen（严格 3 种）
    pub receipt_anchor: Option<String>, // 仅写入 Sidecar，不进 KERNEL-0 字节
}

pub enum ModalCap {
    WorldLive { live_world: LocalVar }, // 可执行一次 cut（消耗 live_world，生成新句柄）
    Rehearsal { depth: u16 },           // scope push 内部：只读世界快照，严禁 cut
}

pub enum IrStmt {
    KeyedStep {
        cover_id: CoverId, prior_hash: [u8; 32], alt_id: AltId,
        token: WireTerm, state_in: LocalVar, state_out: LocalVar,
    },
    ScopedBlock {
        mk_frame: WireTerm, enter: WireTerm,
        body: Vec<IrStmt>,              // 不变量：body 内 ModalCap = Rehearsal(d+1)，零 Cut
        pop: PopIr,                     // Rollback | LossySeal { face, embed, exported_prop, witness }
    },
    IrrevCut {
        world_in: LocalVar,             // 仿射检查：必须处于 live_world 集合并立即移除
        world_out: LocalVar,            // 新世界句柄加入 live_world
        action: WireTerm,
        pre_probe: Option<WireTerm>,    // 缺失时显式带入未决义务，不伪造安全证
    },
    VerdictEmit {
        tag: VerdictTag,                // 定 | 缺 | 悖 | 未
        claim: WireTerm,
        witness: VerdictWitnessIr,      // Ding(pf) | Que(w_pos, w_neg | split_pf) | Bei(refut) | Wei(holes, res_pf)
    },
}
```

### 2.4 端到端完整范例（融合 `SerialStream.lean` 四大结构 + 真实渔场落刀决策）

下面用同一份极小 `.wen1` 模块同时演示 **(1) 四元组键控 `(Cover, w_t, Prior₀, Alt)`、(2) 非树交叉 `CoverSite` 粘合、(3) `ScopedCharts` 精确回滚 vs 有损闭面触发 `缺`、(4) 不可逆 `Cut` 模态隔离、以及 (5) 四值裁决 `定 / 缺 / 悖 / 未`**：

```wen1
-- 1. 显式绑定 Prior₀（内容寻址哈希 + 带唯一标识与回执锚的 验 设定）
prior {
  Bool       : #f001_bool
  Prod       : #f002_prod
  SerialCore : #f010_serial_stream     -- Prelude-0 内的 ScopedState / FiberSplit / Process / Trace
  BayBalance : #f099_bay_balance posit 验 "receipt://ebs-snow-crab-v1/balance.json"
}

-- 2. 显式声明对比槽 Alt：动作槽封闭，现实致死因槽诚实标为开放
alt FisheryAct = { halt, harvest } closed
alt EcoCause   = { overfishing, heatwave } open

-- 3. 非树交叉 CoverSite：直接表达 (0,2) 与 (1,3) 交叠跨度（互文/双传感器片区）
cover CrossSensors over [0..3] {
  span North [0..2] : (Nat -> Bool) => (fun i => eqNat i 0 || eqNat i 2)
  span South [1..3] : (Nat -> Bool) => (fun i => eqNat i 1 || eqNat i 3)
  -- 重叠区 [1..2] 上两片区在位置 1 取值不同：无法伪造粘合，只能交出环戾/分裂见证
  overlap North ∩ South on [1..2] glue ?h_sensor_agree
}

-- 4. 受控图册执行流：同时展示 Rollback、LossySeal(缺)、缺失前提(未) 与 不可逆 Cut
chart SeasonDecision (w0 : World, epi0 : ScopedState (Prod Bool Bool) Bool)
  with prior BayBalance, cover CrossSensors, alt FisheryAct
{
  -- 4A. 精确反事实试探（ScopedCharts + Rollback）：推演态可任意回溯，严禁在块内落刀
  scope Rehearsal push (save (fun s => s), enter (fun _ => mkPair true false)) {
    step e1 = harvest on cur
    -- 若在此处写 `cut w1 <- w0 by harvest`，WIR-1 立即静检报错 E_CUT_IN_SCOPE！
  } pop rollback
  verdict 定 v_rollback_exact : Eq (cur_after_Rehearsal) epi0 :=
    pushPopRollbackExact stepEpi enterFn epi0 [harvest]

  -- 4B. 有损闭面（ScopedCharts + LossySeal）：只暴露表层 Prod.fst，隐藏底层存量 Prod.snd
  scope SurfaceSummary push (save fst, enter (fun _ => mkPair true false)) {
    step e_hi = (set_snd true)  on cur
    step e_lo = (set_snd false) on cur
  } pop seal (face fst, embed (fun b => mkPair b false))
    export (fun s => Eq (snd s) true)
    by ?h_closed_under_fst

  -- 对有损闭面给出的两个同面异值见证：核验产出 缺（FiberSplit），绝不静默升级为 定
  verdict 缺 v_lossy_split : FiberSplit fst (fun s => Eq (snd s) true) :=
    lossySealWitness

  -- 4C. 不可逆落刀（Cut）：必须在 scope 外，仿射消耗 w0 -> w1
  -- 若 BayBalance 回执在外部账本中失效（如雪蟹 11.304×），本项实例化自动退回 未 余律
  cut w1 : World <- w0 by harvest probe ?h_precut_stock_probe

  -- 若此后写 `cut w2 <- w0 by halt`，WIR-1 静检报错 E_WORLD_REUSE！
  -- 落刀进吸收态 dead 后，即便再做认识层 rollback，物理 dead 仍不可返 alive（定）
  verdict 定 v_cut_irreversible :
    And (Eq (world_of after_rollback) dead) (Not (Reach BayProc dead alive)) :=
    irrevCutEscapesRollback hAbs hDiff stepEpi id id reflId enterFn epi0 [harvest]

  -- 4D. 开放洞自动降落为核检查过的条件余律（未）：缺 h_sensor_agree 与 h_precut_stock_probe
  verdict 未 v_safe_next_season : SafeNextSeason w1 := ?h_precut_stock_probe
}
```

**对应的 `WIR-1` 静态检查与产出摘要：**
- `CrossSensors`：`overlap North ∩ South` 带洞 `?h_sensor_agree`，若用户试图封口全局结论，输出 `未`（若补入 `North 1 = false ≠ true = South 1` 见证，则输出 `悖` 环戾反驳）。
- `Rehearsal`：`ModalCap = Rehearsal(1)` 内无 `Cut`，`pop rollback` 降落为 `定`（`PositSet = ∅`，纯 `理`）。
- `SurfaceSummary`：有损闭面 `export` 处带洞 `?h_closed_under_fst` → 自动生成 `未` 余律 `Π (_ : Closed fst P), ...`；同时 `v_lossy_split` 交出双边分裂见证 → 经核验为 **`缺`**（`PositSet = ∅`）。
- `cut w1 <- w0`：`w0` 从 `live_world` 集合移除，`w1` 注入；`v_safe_next_season` 降落为核检查过的条件余律 `Π (h_precut_stock_probe : ...), SafeNextSeason w1`（裁决 **`未`**，并在 `PositSet` 中精确列出 `{BayBalance.posit_id}`）。

---

## 三、如何干净降落到 `KERNEL-0` 规范字节（翻译层彻底离开受信路径）

核心原则：**`KERNEL-0` 不新增任何第 8 种项、第 4 种条目或模态规则；一切 Stage 1 动力学均降落为 `Prelude-0` 内的普通归纳族/定义 + 核内精确 `Posit` 条目。**

### 3.1 `WIR-1` → `KERNEL-0` 降落映射表

| Stage 1 (`WIR-1`) 构造 | 降落后的 `KERNEL-0` 规范字节表示 | `KERNEL-0` 实际核验什么 | 不变量 / 防空壳保证 |
|---|---|---|---|
| `prior` 内的外部 `posit` | **条目类 3：`设定`（`Posit`）**，带 `tag ∈ {验,愿,闻}` 与唯一 `posit_id` | 沿依赖图精确并出 `PositSet`；同类型不同 `posit_id` 永不定义相等 | 外部回执 URI 只写进 `Sidecar`，绝不污染 `FaceId` |
| `alt ... closed` | **条目类 2：`归纳族`（`Ind`）**（按 [`KERNEL-0 §2.3`](../wen-unification/KERNEL-0.zh.md#L78-L94) 描述格式 + 区分号） | 严格正性由格式保证；穷尽性由递归子 `ι` 核验 | 两个同形枚举（如 `然否` vs `DBool`）因区分号永不误混 |
| `alt ... open` | 载体类型 + 一条显式 `Posit(验, open_id)` | 任何宣称「遍历完所有原因」的证明必然在 `PositSet` 中暴露 `open_id` | 堵死「把开放现实当封闭集合」的隐性外推 |
| 键控步进 `(Cover, w_t, Prior₀, Alt)` | 对 `Prelude-0` `runUnder` 显式传入键三元组实参 `(cover_val, prior_key, alt_key)` | 核检查转移函数类型确实接受并使用了键参数 | 绝不把四元组擦除成裸 `List W` |
| `CoverSite` + `overlap` | `Prelude-0` 归纳记录 `CoverSite` + 显式 `CompatCocone` 见证（或 `→ 空` 反驳，或带洞 `Π` 余律） | 核检查每个重叠区的相等见证或环戾反驳 | 缺粘合证明时绝不静默跳过，必产出 `Π h_glue` 洞 |
| `ScopedCharts` (`push/pop`) | `Prelude-0` 的 `ScopedState / ChartOp / evalChartOp / runInner / rollbackSeal / lossyFaceSeal` 项 | 核直接归约并验证回滚等式或 `FiberSplit` 分裂见证 | 与 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L267-L405) 保持 1-to-1 可架桥同构 |
| 不可逆 `Cut` | `Prelude-0` `Process World Act` + 显式只增轨迹 `Trace P w0 acts w_end` 与 `World × ScopedState` 分层项 | 核检查 `World` 确沿 `P.step` 前进且认识 `pop` 不触碰 `World` 分量 | 仿射句柄由 `WIR-1` 静检 + 宿主禁 `Store::lin()` 外溢兜底，核内只验纯轨迹 |
| 四值裁决 `定 / 缺 / 悖 / 未` | `定`: `C`；`悖`: `C → 空`；`缺`: `FiberSplit` 或双边反驳对；`未`: `Π (h₁:T₁)…(hₖ:Tₖ). C` | **四种裁决（含 `未` 余律）全部是闭合的 `KERNEL-0` 条目**，由核验完返回 `(FaceId, RootId, PositSet)` | 彻底消灭模板兜底与无检查占位符 |

### 3.2 为什么翻译层彻底不在受信路径上？

1. **三把钥匙零翻译直读同一字节：**
   - **Key 1（`daoli-wen-kernel`，NbE 求值归一）**、**Key 2（净室独立实现，代入 + WHNF）**、**Key 3（`daoli-wen-lean`，共享图导出到 Lean 4 零公理编译）** 三者**只吃同一份自足的 `CanonicalBytes`**，完全不读取 `.wen1` 源码、`WIR-1` 或 `Sidecar`。
   - 因此，哪怕 `wen1` 解析器或 `WIR-1` 降落器存在 bug，也**绝对不可能让一条假定理通过核验**（健全性由三把钥匙闭环兜底）。
2. **用「逆投影复读 + 语义变异」防住 `DE-27` / `DE-28`（保真性兜底）：**
   - 健全性不等于保真性（正如 [`KERNEL-0-PLAN 原则 4`](../wen-unification/KERNEL-0-PLAN.zh.md#L18) 所警醒：翻译器可能偷偷把难句降成 `P → P` 让三把钥匙全绿）。
   - Stage 1 强制配一个极小、确定的 **`decompile(CanonicalBytes, Sidecar)` 复读器**：直接从核准入后的规范字节反推出「核真正检查的陈述类型 + 精确 `PositSet`」，并与作者原句做结构对照；同时所有 CI 门禁配备**语义变异测试**（改动原句任一前提/跨度/对比槽/结论，若 `FaceId` 未变即直接红灯）。
3. **活回执与不可变核解耦（修补雪蟹 `S3-ADV-04` 漏洞）：**
   - 外部回执结果（如 `EBS-SNOW-CRAB-V1` 残差 `11.304×`）写入核外 `ReceiptLedger`，将 `BayBalance.posit_id` 标为 `Refuted(counter_receipt)`。
   - 任何上层查询读取 `FaceId` 时，先查其 `PositSet ∩ ReceiptLedger`：只要交集含 `Refuted` 或 `Stale`，上层**强制收回 `定` 实例化，吐出含该失效设定的 `未` 余律（并附失效设定已 `悖/未` 的实证锚）**。`KERNEL-0` 字节流保持只增不改，历史重放零破坏。

---

## 四、Stage 0 与 Stage 1 的具体验收测试与停机线

遵循 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) 与 [`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)，每阶段同时绑定**过关验收（Pass Gates）**与**证伪停机/转向线（Stop Rules）**。

### 4.1 Stage 0（`KERNEL-0` 死地板 + `Prelude-0`）

| 编号 | 验收测试（聚焦可执行，先写测试后写实现） | 通过硬指标 |
|---|---|---|
| **S0-T1** | **规范字节向量与反撞形门**（独立算出的十六进制向量） | 覆盖 7 项 / 5 层级 / 3 条目 / 描述式归纳族；`然否` vs `DBool` 带区分号不合并；同类型不同 `posit_id` 拒证 `甲 = 乙`；截断/尾随字节/多报或少报 `PositSet` 100% 拒绝 |
| **S0-T2** | **健全性永久负回归门（防 `DE-29`）** | `lit_nonuniform_param_kernel_refuses_empty_proof` 及非法自指、越界宇宙、坏大消去变异向量，Key 1 与 Key 2 100% 拒绝 |
| **S0-T3** | **双钥匙差分 + 随机模糊门** | Key 1（NbE）与 Key 2（净室代入）在全部迁移条目 + `Prelude-0` + `≥1,000` 个随机变异小项上 `(FaceId, RootId, PositSet, Accept/Reject)` **100% 一致**，`0` 例 `Accept vs Reject` 分歧（`BudgetExhausted` 与 `Reject` 严格分离） |
| **S0-T4** | **单向 Lean 导出与同面双根门** | 纯条目 + `Prelude-0` 共享图导出（消除 384× 重复锥），Lean 4 编过且 `#print axioms` 零公理；藏定义导出为 `opaque` 不可展开；同一 `FaceId` 的两份 `RootId` 互换即令回执失效 |
| **S0-T5** | **零附表独立重放门** | 删除全部 `Sidecar` / 名字表 / `.wenc` 后，仅凭 `CanonicalBytes` 在干净进程重放，所得 `FaceId / RootId / PositSet` 逐字节一致 |

**Stage 0 停机 / 转向规则：**
- **S0-STOP-1（描述格式表达力撞墙）：** 若 `Prelude-0`（`SerialStream / CoverSite / ScopedCharts`）或任一必经 `Dao.Core` 桥在「单个非嵌套描述式归纳族 + 显式燃料」下写不下去、非加公理不可或燃料爆炸 → **立即暂停冻结 `LawId`**，带最小失败归纳族报告并决定是否扩展描述格式。
- **S0-STOP-2（缺证明无关/结构 η 导致膨胀）：** 若移植核心桥与 `Prelude-0` 仅因缺少证明无关或记录 η 而使证明长度膨胀 **>3×**（[`KERNEL-0 §10`](../wen-unification/KERNEL-0.zh.md#L290)）→ **停在冻结前**，量化上报后由 Ren 裁决是否纳入 `Law v1`。
- **S0-STOP-3（双钥匙分歧零容忍）：** 出现任意 1 例 Key 1 vs Key 2 的 `Accept/Reject` 分歧即刻阻断 Stage 0，查清根因并固化为永久回归向量前禁止进入 Stage 1。

### 4.2 Stage 1（`wen1` 原生表层 + `WIR-1` + 无翻译降落）

| 编号 | 验收测试（均须过 Key 1 + Key 2 + Key 3） | 通过硬指标 |
|---|---|---|
| **S1-T1** | **`SerialStream.lean` 四大反例族原生落地门** | 用纯 `.wen1` 原生写出并核验：(1) 三键消融 `ablationNotBareRepresentable`；(2) `syncedIffJointReset` / `involutionNeverSyncs` / 假共识与决前探针；(3) `cover` 交叉跨度 `(0,2)/(1,3)` 与拍扁致 `FiberSplit`；(4) `ScopedCharts` 精确回滚、有损闭面分裂 `lossySealWitness`、不可逆落刀 `irrevCutEscapesRollback` —— **全部 0 模板过三把钥匙** |
| **S1-T2** | **语义变异保真门（防 `DE-27`）** | 对 S1-T1 全部用例及迁移版 `器守不竭`，逐一变异：(a) 删/换 1 条 `prior` 设定、(b) 改 1 个 `cover` 端点、(c) 把 `alt` 从 `closed` 改 `open`、(d) 改 1 处结论原子。要求 **100% 变异必须改变 `FaceId` 或报错**，`0` 例静默沿用旧 `FaceId` |
| **S1-T3** | **零静默丢词门（防 `DE-28`）** | 注入未知关键字、多余子句、未声明变量、缺失 `overlap` 粘合的负面夹具；要求 **100% 报带源位置错误或吐出带洞 `未` 余律**，`0` 次静默丢弃或回落读 0 |
| **S1-T4** | **模态隔离与仿射 `Cut` 门** | `scope` 内写 `cut` → 必报 `E_CUT_IN_SCOPE`；`cut` 后复用 `w0` → 必报 `E_WORLD_REUSE`；`cover` 粘合引用未封口内栈变量 → 必报 `E_UNSEALED_ESCAPE`；宿主在 [`Store::lin()`](../../../wen/crates/daoli-wen-ti/src/store.rs#L570) 内触发外部 `Cut` → 必报 `E_CUT_IN_REHEARSAL` |
| **S1-T5** | **四值裁决严格区分门** | 有损闭面下导出隐藏维陈述：给双边分裂见证 → 必得 `缺`；不给见证 → 必得 `未`（含显式 `Closed` 洞），绝不冒充 `缺` 或 `定`；给环戾反驳 → 必得 `悖`；外部回执标为 `Refuted` 时，依赖该 `PositId` 的活查询自动退回 `未` 余律 |
| **S1-T6** | **盲检逆投影审计门** | 10 份 `.wen1` 模块中对 5 份暗埋语义错（错绑前提、调换 `alt` 构造子、隐瞒 `open`、删 `Cut` 守卫、有损封口漏维）；仅看 `decompile(CanonicalBytes, Sidecar)` 输出，自动化差分与独立盲读须 **5/5 检出** |

**Stage 1 停机 / 转向规则：**
- **S1-STOP-1（键控样板爆炸停机线）：** 若用 `.wen1` 书写常规 30 行定理/策略时，仅为满足 `(Cover, Prior₀, Alt)` 所增样板行超过对照 `.wenz` / Lean 版本的 **3×**，或测试中出现人为填假 `Alt` 敷衍检查的现象 → **停止继续扩张语法**，将 `Prior₀ / Alt` 收敛为「模块级默认声明 + 槽位级显式覆写」。
- **S1-STOP-2（核污染停机线）：** 若实现 `CoverSite / ScopedCharts / Cut` 过程中出现「必须往 `KERNEL-0` 塞第 8 种项或第 4 种条目」的压力 → **立刻停工复审**，回到 `Prelude-0` 库编码或 `WIR-1` 静态约束，绝不妥协污染 `KERNEL-0`。
- **S1-STOP-3（保真退化停机线）：** S1-T2 语义变异门只要出现任意 1 例「改了语义而 `FaceId` 不变」→ **阻断 Stage 1 放行**，说明降落器存在静默擦除，必须先修补再推进。
- **S1-STOP-4（范围蔓延红线，守 `DE-23` / `DE-24`）：** Stage 1 严禁回流去解析开放自然古汉语（[`08-slice2-admission-test.zh.md`](08-slice2-admission-test.zh.md) 已 `STOP`），也严禁拿 Stage 1 静态规则去豁免 `mirror/` 的 `SINGLE_KERNEL_TRUST_BOUNDARY`（[`09-slice3-blind-guardrail-test.zh.md`](09-slice3-blind-guardrail-test.zh.md) 已 `DEFEATED / STOP`；任何新护栏须先在盲锁留出集上正面击败 `Arm2_ProvenanceOnly` / `B5c_provenance_only`）。

---

## 五、从现状到 Stage 0 → Stage 1 的务实过渡建议

[`10 §3`](10-conclusions-and-native-wen.zh.md#L105-L120) 把四阶段画成了偏理想化的瀑布顺序；结合 [`KERNEL-0-PLAN.zh.md`](../wen-unification/KERNEL-0-PLAN.zh.md#L15-L36)「目的先行、旁边建、逐个双跑、一次启用」的工程经验，建议按下述 **最小细脊柱** 过渡，避免陷入数月无反馈的重写隧道（防 `DE-33`）：

1. **先钉死两项 1 页前置合同（不动任何旧 crate）：**
   - 统一墙/设定口径为 **`3` 种设定标签（`验 / 愿 / 闻`）+ 精确 `PositSet` + 核外 `ReceiptLedger`**（正式修正 `10` L75「回执失灵降为 `缺`」为「失灵设定标 `悖/未`、依赖实例化退回 `未` 余律」）；
   - 冻结 `WIR-1` 降落契约与 `Prelude-0` 最小条目清单（仅含 `空/真/同/然否/自然数/列表/积/和` + `SerialStream / CoverSite / ScopedCharts`）。
2. **用「8 条目 + `SerialStream` 极小细脊柱」先贯通 Stage 0 + Stage 1，再迁移 929 条全库：**
   - 与其先花数周把 929 条旧原生语料全部迁上新字节再开始做 Stage 1，不如在旁路新 crate（`daoli-wen-kernel` + 净室 Key 2 + `daoli-wen1`）上，**先只灌入 `闭蕴破证`（8 条目）+ `Prelude-0`（约 25 条目）**，把 S0-T1..T5 与 S1-T1..T6 全部跑通！
   - 一旦 `SerialStream` 四大反例族经 `.wen1 → WIR-1 → KERNEL-0 规范字节 → Key 1 / Key 2 / Lean` 全链路贯通且未触发 S0/S1 任何停机线，再启动 929 条旧库的全量迁移与真源翻转（复用 [`KERNEL-0-PLAN §5–§6`](../wen-unification/KERNEL-0-PLAN.zh.md#L128-L155) 的 `kernel_migration.json` 双跑与回退演练）。
3. **坚持旧栈冻结与聚焦验证：**
   - 迁移期间旧 `wen/` 与 `mirror/` 保持原门禁守护不提前拆门；
   - 严格按 [`AGENTS.md#verification`](../../../AGENTS.md#verification) 执行聚焦编译与单测，仅在 Stage 0 细脊柱收口与 Stage 1 全通两个大节点后跑全量门。
4. **把「无括号文言」与「自由散文」牢牢钉在正确层级：**
   - Stage 1 唯一可写源码是 `.wen1`（含双语清晰关键字）；无括号文言只做 `decompile` 只读投影试验；开放自然语言与 LLM 自由推理永远留在 `mirror/`（器官六 `S2` 显影镜），绝不跨过受控四元组门槛偷渡入核。
