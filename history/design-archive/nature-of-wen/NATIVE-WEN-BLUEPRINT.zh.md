# 原生完整版《文》工程与数学总蓝图（NATIVE-WEN BLUEPRINT）

> **Wave 5 修订状态：** 本文为 v1 基线；Foundation III（`理` + `事/验` + `Φ`）终局裁决、精确修订清单与案例一/二反例修正见 [`16-unified-picture-and-blueprint-v2.zh.md`](16-unified-picture-and-blueprint-v2.zh.md)。
> **日期：** 2026-12-17  
> **地位：** 四模型独立审阅交汇与终局架构裁决蓝图（综合 [`review-neon.zh.md`](review-neon.zh.md)、[`review-carbon.zh.md`](review-carbon.zh.md)、[`review-opus.zh.md`](review-opus.zh.md)、[`review-astra.zh.md`](review-astra.zh.md)，取代 [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md) 第二部分作为可施工工程规格）  
> **基线锚点：** `main` / `HEAD = cda2dfaf772f415799b5e4df4ab0b5d9b26f8e1b`（另含工作区 `SerialStream.lean`、`ebs-snow-crab-v1` 与 `mirror/` 改动）  
> **红线声明（[`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105)、[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-33`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L154)）：** 撤回「六个不可约器官」未证修辞；拒绝古汉语本质主义、拒绝模板兜底与静默丢弃、拒绝单核自证、拒绝「绿地重写内核先行、旧系统无账退场」。

---

## 一、一页总览与最终架构裁决

### 1.1 四模型审阅后的核心裁决：从「六器官清单」收束为「四层正交架构（3+1）」

[`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md) 的**诊断部分站得极稳**：三波探索与三枚切片（[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) + [`08-slice2-admission-test.zh.md`](08-slice2-admission-test.zh.md) + [`09-slice3-blind-guardrail-test.zh.md`](09-slice3-blind-guardrail-test.zh.md)）彻底打破了「文字/流形魔力」与「静态规则自动签章 `GROUNDED`」两大幻觉。但其**建设蓝图**在四模型交叉红队下暴露出四处足以拖垮施工的隐患：

1. **「六个不可约器官」没有不可约证明（`DE-30`），且制造了核内外信任裂口：** 原器官一（`KERNEL-0` 极简核）与原器官二（四元组键控 / `CoverSite` / `ScopedCharts` / 不可逆 `Cut`）之间没有降落契约——若塞进核内必重演 [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs) 膨胀怪胎；若只做核外语法糖则重演 [`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141) / [`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142) 空壳校验。同时原器官四（先验握手 + 决前探针）本质上是精确设定集合求差与 [`ONE-WEN.zh.md §6`](../wen-unification/ONE-WEN.zh.md#L171)「说的另一半」，并非独立基础器官。
2. **「多根同面 × 精确墙」发生接口撕裂（Astra P0-1）：** 现役 [`daoli-wen-ti/src/store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324) 硬拒 `DuplicateFace`，迫使 [`daoli-wen-dong/src/verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L220-L248) 粘贴 95 行 `twin_gates`；而若允许同一 `FaceId` 挂多个不同依赖锥的 `RootId`，依赖该面的上游证明就无法判定究竟随哪根失效。
3. **「依赖锥扫描」挡不住雪蟹 `S3-ADV-04`（Opus §3.1 & Astra P0-3）：** [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110) 的 `BayTraj.balance` 把 `regen : Nat → Nat`（非负闭合补充）编进了**结构字段类型**。该定理是 0 公理纯 `理`，**核内 `posit_cone` 为空**！仅靠「回执失败沿设定依赖锥降级」会当场漏放 `S3-ADV-04`。
4. **把「回执失败」一律标成 `缺` 混淆了四值语义，且工作区已有反向回执误放漏洞（Astra P0-4）：** 失效桥设定本身可以是 `悖` 或 `未`，依赖它的应用结论是**失去支撑、退回带洞 `未` 余律**（而非冒充持有双边分裂见证的 `缺`）。此外，现役 [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py#L113-L129) 与 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L433) 仅查 `r.verified`，导致一份已确认**驳回**海湾模型的雪蟹回执竟能把无关表认证为 `EXACT_ON_DECLARED_CLASS`。

为此，最终架构正式撤回「六个不可约器官」，**合并、砍薄并定型为「四层正交架构（3+1 收束）」**：

```text
┌─────────────────────────────────────────────────────────────────────────────┐
│ Layer 4 · 非信任 S2 敞镜前端 (mirror/ 旁路)                                  │
│   · 绝对冻结 mirror_core.py & action_gate.py (MIR-RRI-2 SHA-256 锁)         │
│   · native_wen_proposer.py: 显影自由文本缺失的 (Cover, Prior₀, Alt) 与假设   │
│   · 按「不可逆距离 / 期限 / 下游扇出」排序推送，防 AlwaysFlag 疲劳            │
├──────────────────────────────────────┬──────────────────────────────────────┤
│                                      ▼ (人明确采纳为受控草稿)                │
│ Layer 2 · 受控表层 (.wen1 / WIR-1)、双模态作用域与「证/懂/说」                 │
│   [daoli-wen-stream + daoli-wen-inquiry] (吸收原器官二、三、四)             │
│   · 唯一可写受控表层 .wen1 (模块默认 + 槽位覆写防礼仪税); 无括号文言降为只读皮 │
│   · CoverSite(有限可判定) + ScopedCharts(受限Push/Rollback/Seal) + Cut仿射检查 │
│   · 源陈述保真双门禁: decompile() 逆投影 + 语义变异测试 (封死 DE-27/P0-2)      │
│   · 证/懂/说 + Prior₀ 集合求差握手 + 决前已登记维探针 验路 (零命中记 未)       │
├──────────────────────────────────────┬──────────────────────────────────────┤
│                                      ▼ (仅自足 CanonicalBytes 进受信路径)     │
│ Layer 1 · 极小受信核 [KERNEL-0] (daoli-wen-kernel + check2 + lean)          │
│   · 仅 7 项 / 5 层级 / 5 转换 / 3 条目 (Def / IndDesc / Posit{验,愿,闻})     │
│   · 身份三分: FaceId (陈述) / RootId (具体证明) / UseId (应用记录)            │
│   · 双钥匙直读同一字节 (Key 1 NbE vs Key 2 净室 Subst) + Key 3 共享图 Lean 导出│
├──────────────────────────────────────┴──────────────────────────────────────┤
│ Layer 3 · 现实应用、回执账本、Cut 执行协议与演化闭环 (唯一真正新增 Alignment 层)│
│   · 任何世界论断强制经过 ApplicationRecord(UseId) 与显式 BridgePosit         │
│   · 四值裁决 (定/缺/悖/未) 与回执状态严格正交; 支持区间/部分/冲突非二值测量     │
│   · Cut 4 态协议 + 迟到失效的「不可逆动作事后通告」                           │
│   · 演化流: 解字 → 默认 退 应用 → 可选 开维(标闻+预注册可输检验+上限3) → 凝结 → 退 │
└─────────────────────────────────────────────────────────────────────────────┘
```

### 1.2 为什么这套结构能真正 work 而不退化成「过家家」？

1. **翻译层彻底离开受信路径：** 三把钥匙直读同一份自足规范字节，哪怕表层或降落器出错也**绝无可能让假命题过核**；同时靠独立 `decompile()` 逆投影 + 语义变异门（禁止证明器自产 `expected_ty`）堵死「核对对了，但不是纸上那句话」的 `DE-27`。
2. **世界论断不再靠核内扫描「碰运气」：** 哪怕是 0 公理的 `MultiSeasonRegen`，只要宣称它适用于某片海域/某段代码，就必须经过带 `BridgePosit` 的 `ApplicationRecord (UseId)`，把隐含在 `Nat`、`Closed` 等载体类型里的前提拉到现实回执的靶心下。
3. **执行顺序倒置防「第 7 个《文》烂尾」：** 不等大一统重写完才碰现实案例——先用 **`v0.1` 现实回执账本切片** 在现有底座上击穿雪蟹、`prose_normative_s3` 与 `DE-18` 三真案、并直接修补 `P0-4` 漏洞，用真实 Alignment 需求倒推 `KERNEL-0` 对外暴露的最小身份接口，再沿「8 条目 + `Prelude-0` 细脊柱」逐步 Strangler-Fig 替代旧栈，每次合入必令旧计数器实降。

---

## 二、四模型独立审阅交汇与分歧裁决表

本蓝图汇合了四位互不知情的独立审阅者（均在严格只读/隔离条件下对照当前工作树代码与台账完成审阅）：

- **Gemini 4 Neon (High)**（[`review-neon.zh.md`](review-neon.zh.md)）：聚焦端到端降落契约、`.wen1` + `WIR-1` 规格与 Stage 0/1 门禁；
- **Gemini 4 Carbon (High)**（[`review-carbon.zh.md`](review-carbon.zh.md)）：聚焦 Rust 源码行级解剖（实核复用率 `52%`、6 处隐患、`skin`/`dong` 资产）、5 把仓内硬锁与 Strangler-Fig 退场触发器；
- **Claude Opus 5.5 (High)**（[`review-opus.zh.md`](review-opus.zh.md)）：聚焦第一性原理极简裁枝、运营注意力现实、雪蟹载体陷阱、非二值回执与 `v0.1` 战略倒置；
- **Codex Astra (High)**（[`review-astra.zh.md`](review-astra.zh.md)）：聚焦 `FaceId`/`RootId`/`UseId` 三分、`P0-2`/`P0-4` 源码漏洞实证、`SerialStream` 数学窄化边界与硬停止线。

### 2.1 四模型核心共识（无需再辩，全部直接写入规格）

| 共识议题 | 四模型共同结论 | 落实位置 |
|---|---|---|
| **守住极小 `KERNEL-0`** | 严禁把 `CoverSite`、`ScopedCharts`、`Cut`、回执、字符串前提或纪年塞进受信核；核内只保留 7 项 / 5 层级 / 3 条目（3 种 `Posit` 标签 `验/愿/闻`），`Prelude-0` 与 `WIR-1` 在核外 | §3.1, §3.2 |
| **修正四值语义混淆** | 驳倒 `10` L75「回执失效一律降 `缺`」：`缺` 必须带双边分裂/缺失中介见证；桥设定 `悖/Stale` 时，依赖它的结论撤销实例化并退回带洞 `未` 余律 | §3.3 |
| **拒绝 `daoli-wen-core` 与 `kernel-v2` 渗入** | `daoli-wen-core` 依赖 `9,084` 行 `kernel-v2` 且 `lean_export.rs` 泄露封闭定义（忽略 `transparent: false`）并丢弃带墙项；只能手工抽 `coalesce` 算法，严禁 Cargo 依赖 | §5.2 |
| **双钥匙直读同字节 + 源保真独立核** | Key 1 (NbE) 与 Key 2 (净室 Subst) 零共享直读同一 `&[u8]`；同时必须通过 `decompile()` + 语义变异门封死 `P0-2`（禁止自产目标） | §3.1, §3.2 |
| **拒绝开放古汉语与静态护栏洗白** | 严守 `DE-23`/`DE-24` 与切片 2/3 `STOP`：无括号文言只作只读投影视图；`mirror/` 绝不引入静态公理豁免规则，先在盲锁留出集正面击败 `ProvenanceOnly` 基线 | §3.4, §5.3 |
| **所有阶段绑定硬停机线** | 只设「过关门」不够；每阶段必须有可证伪的量化停机线（礼仪税、盲基线、表达力膨胀、人工记忆退化） | §5.3 |

### 2.2 重大分歧点与最终架构拍板裁决

| 争议焦点 | 各自立场 | 最终拍板裁决与工程理由 |
|---|---|---|
| **1. 系统究竟有几个器官？** | **Neon / Carbon：** 保留六器官分工并单建 `daoli-wen-stream` 承接器官二；<br>**Opus：** 砍掉器官二、四，收成 **3+1**（核/读者/账本/镜）；<br>**Astra：** 撤回「不可约」主张，收成 **4 层**（核 / 受控语言+保真 / 现实证据+行动 / 搜索+镜）。 | **裁决：定为「四层正交架构（3+1 收束）」，撤回「六器官不可约」表述（`DE-30`）。** 保留 Neon/Carbon 设计的 `daoli-wen-stream` 作为 Layer 2 的**动力学降维器与 `WIR-1` 检查器**（确保 `SerialStream` 四大特性真有类型/轨迹落点），将原器官四的 `Prior₀` 求差握手与 `验路` 探针并入 Layer 2 `daoli-wen-inquiry`，同时用 **3× 礼仪税硬停机线（`S1-STOP-1`）** 约束它——若写起来比直接写 Lean + `dong` 更重且无新增捕获能力，当场砍薄为薄信封。 |
| **2. `v0.1` 先做回执账本还是先做 `KERNEL-0`？** | **Opus：** **战略倒置！** 先不建新核与新语法，直接用 JSON+脚本在现有底座建应用-回执账本过雪蟹/CGG/DE-18 三案；<br>**Astra：** 先锁基线并做「`器守不竭`+雪蟹」双测试，再进 Stage 0–3；<br>**Neon / Carbon：** 先用「8 条目 + `Prelude-0` 细脊柱」贯通 Stage 0+1 再迁全库。 | **裁决：采用「`v0.1` 现实止血切片先行 → 细脊柱 `M0–M1` → `M2–M3` 收敛」路线。** 采纳 Opus 对「绿地重写内核先行导致第 7 个《文》烂尾」的警告与 Astra `P0-4` 实证漏洞：第 0 步（`v0.1`）先不动内核，立即修复 `P0-4` 跨命题回执漏洞并跑通 3 个真实案例的轻量应用–回执账本（验证比「人工备忘录 + `rg`」确有增量）；确认接口真实需求后，再按 Neon/Carbon 的「8 条目 + `Prelude-0` 细脊柱」建 `daoli-wen-kernel`/`check2`/`stream`，避免数月盲写。 |
| **3. 同面多根与精确墙如何兼容？** | **Neon：** 面哈希不含具体证明体，引用按面；<br>**Astra（P0-1）：** 若 `r₁` 赖 `验 a`、`r₂` 赖 `验 b` 共用 `FaceId=F`，`a` 失效时引用 `F` 的 `r₃` 无法判定是否失效，且隐藏数据实现不可无条件共面；<br>**Carbon：** `wen-ti` 目前硬拒 `DuplicateFace` 并迫使 `dong` 粘贴 `twin_gates`。 | **裁决：采纳 Astra P0-1 三分身份模型 + 数据根隔离。** `FaceId` 只承诺公开陈述与计算契约（对隐藏数据定义禁止多根共享或须附可观察等价证明）；`RootId` 承诺具体证明体并绑定所选上游 `RootId` 列表及精确 `posit_cone(RootId)`；`UseId` 承诺应用现场的代入、范围与回执快照。重放与失效传播严格沿 `RootId → UseId` 走，彻底解决依赖污染与重放漂移。 |
| **4. 失效 `验` 回执对结论状态的影响** | **Carbon（承接 `10`）：** 自动降级 `定 → 缺`；<br>**Neon / Opus / Astra：** 结论不是变 `缺`，而是因支撑（桥设定）变成 `悖/未/Stale` 而撤销实例化、退回带洞 **`未` 余律**；只有额外给出双边不可分见证才成立 `缺`。 | **裁决：采纳 Neon / Opus / Astra 三方一致意见。** 严格守住 [`ONE-WEN.zh.md §4.7`](../wen-unification/ONE-WEN.zh.md#L106-L112) 与 [`verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs)：四值（`定/缺/悖/未`）只描述形式或分裂见证状态；外部证据状态（`Valid(window)/Stale/Refuted/Straddles/Unrun/Conflicted`）活在核外 `ReceiptLedger` 中；桥失效令**应用状态重新开放**，对应目标结论退回 **`未`（带明确缺失/失效的桥设定洞）**。 |
| **5. 四元组 `(Cover, w_t, Prior₀, Alt)` 的书写粒度** | **Neon：** `Alt` 应设为槽位级（`closed \| open`），防逐字爆炸；<br>**Astra（P1-1）：** [`ablationStep`](../../../formal/Dao/Core/Communication/SerialStream.lean#L67) 是 3 比特 xor，尚未证明纯算术表达式也必须强制写 `Alt`；<br>**Opus：** 在受控入口里 `Cover` 与 `Prior₀` 已通过语法和导入确定，不必把开放文本负担强加于受控语法。 | **裁决：受控 `.wen1` 采用「显式块界定 + 模块级默认 `Prior₀` + 槽位级 `Alt`（支持 `closed / open / derived / not_applicable`）」。** 正常算术/封闭纯理可通过显式 `alt ... derived` 或模块级声明免除重复样板；仅在存在跨主体歧义、有损投影或开放现实现象时强制展开显式 `CoverSite` / `open Alt`。 |
| **6. 旧资产复用估算与 `mirror/` 边界** | **`10-conclusions`：** 估 `wen-ti`+`wen-li` 占 `KERNEL-0` 80%，并欲直接复用 `daoli-wen-core` 部件；<br>**Carbon / Astra 源码实核：** `wen-ti`+`wen-li` 净肌肉仅 **~52%**；`daoli-wen-core` 绑死 `kernel-v2` 不可依赖；而 `skin`（~75%）+`dong`（~80%）被漏算；`mirror_core.py` 被 `MIR-RRI-2` SHA-256 锁定。 | **裁决：以 Carbon + Astra 源码实核表为准。** 按算法抽取重组 `daoli-wen-kernel`（~2,600 LOC），从 `skin`+`dong` 净化抽取 `stream` 与 `inquiry`，严禁依赖 `daoli-wen-core`；`mirror/` 严格采用只增旁路模块 `mirror/native_wen_proposer.py`，零字节触碰被锁文件。 |

---

## 三、完整原生系统规格（Make Sure It Works）

### 3.1 Layer 1：`KERNEL-0` 受信核精确规格

`KERNEL-0` 是全系统唯一无条件信任并冗余校验的极小底座（`#![no_std]`、`#![forbid(unsafe_code)]`、零浮点、零字符串、零文法、零 I/O）。

#### 1. 演算原语（共 15 算子，零新增）
- **7 种项（`Term`）：** `Sort(Level)`、`Var(u32)`（de Bruijn index）、`Ref(RefTarget, Vec<Level>)`（指向条目 `FaceId`、构造子 `(FaceId, u16)` 或递归子 `FaceId`）、`Pi(Dom, Cod)`、`Lam(Dom, Body)`、`App(Fn, Arg)`、`Let(Ty, Val, Body)`。彻底移除 `Fix`、`Ind`/`SelfInd`、6 种内外引用分裂与 `Quote`。
- **5 种宇宙层级（`Level`）：** `Zero`、`Succ`、`Max`、`IMax`、`Param(u16)`。无累积性；最低层 `Sort(Zero)` 为不直谓命题 `Prop`（`Pi` 层级用 `IMax`）。沿用 [`daoli-wen-li/src/level.rs`](../../../wen/crates/daoli-wen-li/src/level.rs#L19-L288) 判定器（参数枚举上限 `32`、预算严格计费）。
- **5 条转换规则：** `β`、`ζ`（局部定义展开）、`δ`（仅展开 `transparent = true` 的非归纳族定义）、`ι`（递归子作用在构造子打头主项上）、函数 `Π-η`。**明确不含：** 证明无关、`Σ`/结构 `η`、公理 `K`、商、一般递归与用户改写规则（若在 M0/M1 因缺证明无关导致标准库/桥膨胀 `>3×`，触发 `S0-STOP-2` 由 Ren 裁决是否开启 `Law v2`）。

#### 2. 3 类条目与格式即正性归纳族（`IndDesc`）

| 条目种类 | 精确字段 | 可见性与规则 |
|---|---|---|
| **1. 定义（`Def`）** | `univ_params: u16`, `ty: Term`, `body: Term`, `transparent: bool` | `ty : Sort(Zero)` 为命题（即「律」）。`transparent = false` 时 `body` 仅在准入时判型一次，此后永不参与 `δ` 展开。 |
| **2. 归纳族（`Ind`）** | `univ_params: u16`, `params: Telescope`, `indices: Telescope`, `level: Level`, `ctors: Vec<CtorDesc>`, `nominal_tag: Option<u64>`, `transparent: bool` | **格式即严格正性：** 每个构造子字段列表仅两种构造——`Plain(ty)`（`ty` 作用域中**禁止出现正在定义的族**）与 `Rec { local_binders: Telescope, index_args: Vec<Term> }`（自指位置、层级实参、不变参数全由核自动填回）。非法自指、参数漂移、指标自指**语法上无法编码**。大消去准则对齐 Lean 4（非 `Prop` 族；或 `Prop` 中的空族 / 单构造子且字段全为证明的族）。`nominal_tag` 进规范字节，解决 `然否` vs `DBool`、`Lv3`/`CoverSite`/`Fin3` 等撞形问题，彻底废除会话全局自增计数。 |
| **3. 设定（`Posit`）** | `univ_params: u16`, `tag: PositTag (Yan | Yuan | Wen)`, `posit_id: [u8; 32]`, `ty: Term` | **永不展开**。仅 `3` 种标签（按 [`KERNEL-0-PLAN C2`](../wen-unification/KERNEL-0-PLAN.zh.md#L80) 随 `Fix` 移除 `运`、按 [`ONE-WEN §7.1`](../wen-unification/ONE-WEN.zh.md#L223) 移除 `归`）。唯一 `posit_id` 确保同类型不同观察实例（`x : Nat` vs `y : Nat`）永不因同哈希而坍缩成 `x = y` 凭 `refl` 证出。 |

#### 3. 规范字节、三层身份与精确设定集合
- **自足规范字节（`CanonicalBytes`）：** 采用显式演算版本号（`LAW_V1`）、数字标签与固定字段序、定宽小端整数、确定性后序去重 DAG 节点表（含输入编码非规范/尾随字节/循环引用/越界索引一律报 `Malformed`）。**名字、单元归属、源位置、作者、检查器版本全部在字节之外。**
- **三层内容寻址身份（落实 Astra P0-1）：**
  - `FaceId = H("wen:k0:face:v1", law_ver, entry_kind, univ_params, visible_sig_or_ind_desc_or_posit_meta, nominal_tag)`：只承诺公开陈述与可展开契约。引用一律按 `FaceId`。
  - `RootId = H("wen:k0:root:v1", FaceId, hidden_body_dag, chosen_dep_roots: Vec<(FaceId, RootId)>, exact_posit_cone: BTreeSet<PositId>)`：承诺具体证明实现、所依赖上游面的具体根、以及沿引用图拓扑求并算出的**精确 `PositId` 集合**。
  - **多根约束：** 仅对**命题条目（`ty : Sort(Zero)`）**或已有等价证明的非命题接口允许同 `FaceId` 挂多个 `RootId`；隐藏非命题数据实现默认单根锁定（防在无证明无关下计算行为漂移）。
  - **精确设定集合验证：** 判型器不看标签；准入器沿所选 `(FaceId, RootId)` 图计算 `inferred_cone = ⋃ deps.posit_cone`，要求 **`inferred_cone == declared_cone`**（不许多报也不许少报，取代现役 `wall.rs` 5 比特与 `inferred <= declared` 宽松检查）。纯 `理` 即 `posit_cone = ∅`。撤销现役 [`store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs#L354) 的 `ImportOfWen` 硬禁，允许把 `闻` 作为带显式标签的设定纳入条件余律推演（但仍按 [`KERNEL-0-PLAN C3`](../wen-unification/KERNEL-0-PLAN.zh.md#L81) 禁由有体非透明构造伪装为纯 `理`）。
- **四结局严格分离：** `Malformed`（畸形字节） / `Rejected(reason)`（数学拒绝） / `Unsupported(limit)`（超编码能力如参数计数 `>32`） / `BudgetExhausted`（`Fuel` 耗尽，不修改库状态，绝不伪报拒绝）。
- **双检查器同字节校验 + Lean 导出：**
  - **Key 1（`daoli-wen-kernel`）：** 基于 [`daoli-wen-li/src/nbe.rs`](../../../wen/crates/daoli-wen-li/src/nbe.rs) 的 NbE + 闭包望远镜 + `Edge<Cut>` `O(1)` 栈安全释放 + 只读探针 `probe::{infer_closed, conv_closed}`。
  - **Key 2（`daoli-wen-check2`）：** 独立净室编写（零共享任何 helper crate），采用显式捕获避免代入 + 弱头归约（WHNF）算法，**直接读取完全同一份 `&[u8]` 规范字节**，独立输出 `(FaceId, RootId, posit_cone, Outcome)`。
  - **Key 3（`daoli-wen-lean`）：** 基于共享条目 DAG 单文件导出（`wen/bridges/export/Kernel0Corpus.lean`，目标体积从 `8.09 MB` 降至 `<500 KB`）：每个 `FaceId` 只导出一次并显式绑定选定 `RootId`；透出定义导出为 `def`，藏命题导出为 `theorem`，**藏非命题定义导出为 `opaque`**（修复 [`lean_export.rs`](../../../wen/crates/daoli-wen-core/src/lean_export.rs#L282-L287) 泄密漏洞），带 `posit_cone` 的条目按拓扑序把每条设定抽象为显式全称前提望远镜（零 `axiom` 导出）。

---

### 3.2 Layer 2：原生表层（`.wen1`）、`CoverSite`/`ScopedCharts`/`Cut` IR 与「证/懂/说」

> **核心防线：** 本层完全在核外（`daoli-wen-stream` + `daoli-wen-inquiry`）运作，通过标准库 **`Prelude-0`**（纯 `KERNEL-0` 归纳族/定义：`Empty/Unit/Bool/Nat/List/Prod/Sum/Eq` + `SerialStream` 族的 `CoverSite / CompatCocone / ScopedState / ChartOp / Process / Trace / FiberSplit` + `Verdict`）把动力学降落为规范字节。**表层语法糖永不进核，所有非 `未` 结论与带洞余律都必须过双核检查。**

#### 1. 唯一可写受控表层 `.wen1` 与防礼仪税规则
采用带明确块界定（无深层 S-表达式嵌套、无无标点零回指歧义）的双语关键词语法，保留中/ASCII 一一双写：
- **四元组入口 `(Cover, w_t, Prior₀, Alt)` 降噪设计：**
  - `prior { ... }`（支持**模块级默认快照** + 声明级追加）：显式绑定可见 `FaceId` 与外部 `posit PositTag "uri"`，直接给出跨主体比对的 `Prior₀` 集合哈希。
  - `alt` 槽位（仅对存在分化选择或世界建模的步进强制，纯算术可标注 `derived` 或省略）：严格区分 `closed`（有限归纳族，可穷尽消去）、`open`（开放现实域，自动绑定一条 `验` 设定，禁止宣称穷尽）、`derived`（经核检查由已知类型导出）与 `not_applicable`（附受控构造消除理由，禁填假空集）。
  - `cover` 跨度声明：`span <Name> [lo..hi] : <Type> => <Expr>` 与 `overlap <A> ∩ <B> on [lo..hi] glue (<Expr> | ?<hole>)`。
  - `scope` 与 `cut` 语句：`scope <Name> push (save <f>, enter <g>) { ... } pop (rollback | seal (face <p>, embed <e>) export <Prop> by (<Expr> | ?<hole>))` 与 `cut <w_out> : World <- <w_in> by <act> [probe <Expr>]`。
  - **无括号文言降为只读视图：** 复用并净化 [`daoli-wen-skin`](../../../wen/crates/daoli-wen-skin/src/lib.rs) 的 `classical` 仅作 `decompile()` 的可读投影视图（守切片 2 `0/24` 停机结论，绝不作为自由写入入口）。

#### 2. `WIR-1` IR 三重静态纪律与零静默丢弃
`.wen1` 经严格 EBNF 解析后产出 `WIR-1`（与 `Sidecar` 分离）：
1. **词元全量交代（防 `DE-28`）：** 每个输入字节跨度必须归入 `Semantic | Structural | CommentOrWhitespace | Unresolved | ExplicitReject` 之一；遇到未识别子句或无法定型句子时**当场报错或返回无类型化未解析 `未`**，零静默丢弃、零回落读零、零第 6 路/骨架模板替代。
2. **`CoverSite` 有限可判定求解与嵌套隔离：**
   - `CoverSite` 仅允许粘合**已封口截面或闭合顶层片区**，禁止跨过未闭合的 `scope push` 边界引用内栈变量（防击穿 `outerFramesPreserved`）；
   - 求解器返回严格四态：`Glued(sol, cert)`（重叠区定义等价或给出 `CompatCocone` 证明）、`Ambiguous(solA, solB, split_witness)`（两个合法粘合给出相反动作 → **`缺`**）、`Incompatible(refutation)`（环戾 `CoverTwistHolonomy` 反驳 → **`悖`**）、`Unknown(remaining_obligations)`（缺见证 → 带洞 **`未`** 余律）。
3. **`ScopedCharts` 受限操作与 `Cut` 仿射模态隔离：**
   - `ScopedCharts` 禁用任意闭包传递，仅限 `Push / Step / Rollback / LossySeal` 四元有限指令；空栈/跨帧 `Pop` 显式报错（杜绝 `SerialStream.lean` 玩具模型里空栈返回原状态的做法在语言层重演 `DE-28`）；
   - `LossySeal` 强制声明保留谓词列表 `kept_preds` 并生成封闭性核验目标；未列出的下游谓词默认挂 `未` 余律，若提供同面异值对则过核产 `缺`（`lossySealCreatesFiberSplit`）；
   - `WIR-1` 对 `WorldToken` 实施**仿射单次消费（Affine Linear Check）**且硬禁止在 `ModalCap::Rehearsal`（`scope` 块内）出现 `cut`（防 `KERNEL-0` 非线性类型系统下复用 `w0` 伪造物理回滚），降落到 `KERNEL-0` 时固化为 `Prelude-0` 的只增 `Trace` 项（对应 `irrevCutEscapesRollback`）。

#### 3. 源陈述保真门禁（封死 `P0-2` / `DE-27`）与四值带洞余律
- **独立双向保真校验：** 绝不允许证明生成器或展开器自产 `expected_ty`（切除 [`daoli-wen-core/src/elab.rs`](../../../wen/crates/daoli-wen-core/src/elab.rs#L85-L102) 闭环自证模式）。提交双核准入后的 `(CanonicalBytes, FaceId)` 必须经由独立的确定性 **`decompile(CanonicalBytes, Sidecar)`** 与绑定证据重放器核验，且CI强制跑**语义变异测试**：改动源文本中任一前提、量词、否定、回指目标、`cover` 端点或 `alt` 闭合性，新产出的 `FaceId` 必须改变或直接报错（若只生成 `C → C` 恒真余律直接拦截）。
- **四值裁决严格契约（接续 [`daoli-wen-dong/src/verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L321-L416)）：**

| 裁决值 | 必需核内见证 | 常见误用禁区 |
|---|---|---|
| **`定`** | 闭合证明项 `⊢ p : C`（纯 `理` 要求 `posit_cone = ∅`；若依赖外部设定则附有效 `UseId` 与窗） | 禁止在无 `ApplicationRecord` 下把 0 公理纯 `理` 当作世界论断 `定` |
| **`悖`** | 反驳见证 `⊢ r : C → Empty`（或具体域内越界反例 + 差额 `逾`） | 禁止用未核验的口头否定冒充 `悖` |
| **`缺`** | **双边不可分见证**（同窗/同 `face` 下 `s₁, s₂` 满足全部已知前提却使目标一真一假，即 `FiberSplit`）或具体缺失中介见证 | **禁止把「回执超时/未搜到/桥设定被驳」直接标为 `缺`** |
| **`未`** | **无上述见证**：① 若缺部分前提且目标可定型，交回经核检查的望远镜余律 `Π (h₁:T₁)…(hₖ:Tₖ), C`；② 若桥设定已 `悖/Stale`，应用退回 `未` 余律；③ 若无法定型，保留未解析记录 + `None` | 禁止退回 `C → C` 平凡余律充数 |

#### 4. 「证 / 懂 / 说」与跨主体决前探针
迁入净化后的 [`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/lib.rs)（删除 `twin_gates`，改为按 `RootId` 与核原生 `posit_cone` 运作）：
- **证：** 双核验证 `(Γ, p, C)`；
- **懂：** 反推**当前选中 `RootId`** 实际用到的前提、每步引用路径与移境断点（诚实标注「这是**当前证明**的充分前提；仅当附带独立性反例时才称『最小境』」）；
- **说：** 沿库中律的望远镜做部分辨认，产出无默认赢家的帕累托前沿（纯 `理` 偏序 / `验` 压缩杠杆 / 显式 `愿` 立向三层分离，守 `独 ⊭`），并输出**最粗可区分问法**（`验路`）与**期限**（`deadline`，若存在不可逆 `Cut` 前节点）；
- **跨主体对齐协议（原器官四吸收）：** 协作前交换当前上下文实际引用的 `Prior₀` 子集哈希（允许无关条目差异，失配仅在引用的 `FaceId`/`PositId` 分岔时触发显式 `先验分岔` 停机）；在不可逆 `Cut` 前，针对**已登记敏感维**生成极小正交反 counterfactual 测试 `验路`——命中分裂立即报 `缺/悖` 截停，零命中只记 `未`（`unmapped_yet`）。

---

### 3.3 Layer 3：现实应用、回执账本、`Cut` 协议与演化闭环

这是整个原生系统**唯一从零新建、也是直接回答 Alignment 原问的核心层**。

#### 1. 强制「应用记录（`ApplicationRecord / UseId`）」：堵死 `0` 公理载体偷渡洞（`P0-3`）
任何声称「形式定理 $L$ 适用于现实对象 $W$」的论断，**严禁直接引用定理的 `FaceId` 宣称 `GROUNDED`**，必须建立一等数据结构 `ApplicationRecord`（生成不可变 `UseId`）：

```text
ApplicationRecord (UseId) := {
  law_face       : FaceId,
  law_root       : RootId,               // 锁定具体证明实现
  world_target   : WorldTargetDesc,      // 现实对象、时空区间、测量口径
  bridge_posits  : Vec<BridgePosit>,     // 显式列出载体与隐含假设 (如 regen ≥ 0 / 封闭无迁出 / 口径对齐)
                                         // 每条均带 PositTag ∈ {验, 愿, 闻} 与独立 PositId
  receipt_links  : Vec<ReceiptBinding>,  // 挂接到具体 BridgePosit 的外部回执要求
  validity_window: ValidityWindow,       // 有效期 / 适用域边界 (防永久证书)
  status         : Active | Reopened(reason) | Retired(epoch, heir)
}
```

- **载体假设显式化：** 像 `BayTraj.regen : Nat → Nat` 这样的非负闭合假设在 `MultiSeasonRegen.lean` 中是类型字段（`posit_cone = ∅`），必须由人或 AI 在建立 `ApplicationRecord` 时显式登记为 `BridgePosit`（漏列则因缺失桥设定，应用状态自动停在 `未`）。

#### 2. 非二值现实回执（`ReceiptLedger`）与四档自动失效机制
每条 `验` 设定（含核内 `Posit` 与应用层 `BridgePosit`）绑定 `EvidenceRequirement`（标明目标 `FaceId`、测量口径/单位/区间、`protocol_digest`、预注册容差阈值带 `愿` 标签）与可重跑 `RealityReceipt`（附 `input_manifest`、`checker_digest`、`observed_scope`、`limitations`）。

**杜绝 `P0-4` 盲信：** 回执接纳器必须核验 **① 命题归属匹配、② 支持 vs 驳回方向、③ 数据覆盖与口径（年份/单位/对象）完全一致、④ 独立性来源**，严禁仅凭 `verified=true` 放行。回执支持精确值、上下界、区间估计、部分覆盖、反例与互相冲突的独立结果，映射规则严格如下：

| 外部观测/回执结局 | **桥设定（`BridgePosit`）状态** | **依赖它的应用结论状态** | 核内 `KERNEL-0` 库变动 |
|---|---|---|---|
| 未运行 / 数据未到 / 口径缺失 / 脚本不可用 | **`未`** | **`未`**（带缺失回执义务） | 无变动（只增不改） |
| 有效观测区间**跨过**预注册阈值（例如边界 `≤ 10`，观测 `[8, 12]`） | **`缺`**（附兼容区间内外的双模型见证） | **`未`**（若直接承接该双模型分裂则附带见证标 `缺`） | 无变动 |
| 实测**越过**阈值或出现有效反例（如雪蟹 `11.304×`） | **`悖`**（附反驳回执摘要） | **`未`**（应用撤销实例化、失去支撑，**绝不标 `定`，也不冒充 `缺`**） | 无变动（只增不改） |
| 独立来源之间互相冲突 | **`未（Conflict）`**（暂停使用） | **`未`**（列出冲突来源） | 无变动 |
| 实测落在预注册阈值内且口径对齐 | **`验(ValidWindow)`** | **窗内可用**（永不升格为跨窗未来 `定`） | 无变动 |

**双向失效护栏 + 迟到失效通知：**
- 维护反向索引 `输入材料 / 检查器版本 / 测量协议 → Receipt → BridgePosit → UseId → 下游判断 / ActionPermit`；支持**写入时主动传播**与**读取时实时重算**双校验（杜绝队列延迟窗口）；
- **迟到失效的不可逆动作通告（Post-Cut Impact Notice）：** 一旦某条已支撑过 `Cut` 的桥设定事后失效（`Refuted`/`Stale`），系统必须立即生成并推送一份结构化通知：**列出所有依赖过该 `UseId` 的已提交不可逆动作、发生时间、以及当时谁本可改变哪项决策**。

#### 3. 不可逆 `Cut` 运行时四态执行协议
核内 `Trace` 与 `WIR-1` 仿射消费解决静态边界；进入宿主现实执行时强制经过四态状态机（所有转换持久化记账）：

`Prepared`（绑定 `UseId`、有效回执快照、世界版本、`deadline`、幂等键） → `Authorized`（人/授权主体签署、`验路` 探针通过且 `UseId` 实时有效） → `Submitted`（外部调用发出，不可再认识回滚） → `Confirmed | Failed | Indeterminate`（网络超时或确认丢失时显式保留 `Indeterminate`，严禁盲目重试导致双花/重复落刀）。

#### 4. 人机协同演化闭环（`解字 → 开维 → 凝结 → 退`）与反「本轮」铁律
不伪造全自动科学发现引擎；明确划分**机器可算账**与**人/AI 创造性边界**：
1. **撞墙登记（人/脚本）：** 外部观测记录为带来源的 `验` 观测设定。
2. **反向依赖与迟到通告（机器，可重算）：** 瞬时冻结受影响 `UseId` 与 `ActionPermit`，输出受累已落刀清单。
3. **`解字` 检查（机器为主，仅在有记录处可判）：** 检查碰撞是否经过有记录的有损闭面（`PopSealFace` 藏面、商映射、模板压扁）；若解封后已有区分直接分开，标 `解字` 恢复原维；无记录则诚实报 `未`。
4. **默认动作——`退` 掉本次应用（人确认，`愿`）：** 默认不急于修改定理或造新算子，而是**保留条件定理的纯 `理` 地位，仅将此次错误的现实应用记录只增记年退场**（例如「不再把闭合 `BayTraj` 用于 EBS」）。
5. **可选 `开维`（人或 AI 提议，AI 提议一律标 `闻` 与提议者，受反「本轮 epicycle」三铁律约束）：**
   - 必须给出库内真类型三票 `OpenDimCert`（截面等式 `∀ s, proj (embed s) = s` + 非空 `FiberSplit` 破盲见证 + `CompatCocone` 粘合见证），全部交 `KERNEL-0` 双核验；
   - **强制预注册可输留出检验（Kill Criterion）：** 必须对照「仅把旧桥标为 `悖` 并停用」的笨基线，且不能用提出该维度时看过的数据做自证检验；
   - **同领域悬而未凝维度上限 `3`：** 若同一领域累计 `3` 个 `开维` 均未通过留出检验，**机械冻结该领域 `开维` 通道**，用平白语言呈交 Ren 裁决（防 `DE-14` 无止境打补丁）。
6. **`凝结`（机器算杠杆 + 人确认独立性）：** 迁入并修正 [`coalesce.rs`](../../../wen/crates/daoli-wen-core/src/coalesce.rs#L239-L311) 的整数 `EarnsCoalescence` 公式：`c_def + uses * c_ref + c_drift < uses * c_inline`，**必须带 DAG 访问去重（防共享子项重复计费）** 与 **显式非零漂移代价 `c_drift`**；且跨独立情境的「独立性」必须作为额外显式条件声明，不把同一情境重复调用 `k` 次充数。
7. **`退`（机器只增记账）：** 借鉴 [`Delta::Tui`](../../../wen/crates/daoli-wen-ti/src/store.rs#L286) 理念放在核外纪年账本——标记旧规律/旧应用退场与继承者 `FaceId/UseId`，永久保留全部败绩记录与跨会话撤回索引（拦截类 `DE-18` 跨会话幽灵提交）。

---

### 3.4 Layer 4：`mirror/` 纯 `S2` 敞镜前端与硬锁边界

- **字节冻结边界：** [`mirror/mirror_core.py`](../../../mirror/legacy/mirror_core.py) 与 [`mirror/action_gate.py`](../../../mirror/legacy/action_gate.py) 受 [`mirror/shengsheng_thermometer.py`](../../../mirror/thermometer/shengsheng.py#L52-L60) 运行时 SHA-256 校验保护（锁定 `MIR-RRI-2`），**禁止修改一字节**。
- **旁路增补模块 `mirror/native_wen_proposer.py`（纯 Python stdlib、零浮点、零裸 `assert`）：**
  1. 接收自由散文或 LLM 草稿，标亮缺失的 `(Cover, Prior₀, Alt)` 槽位、隐含的载体假设（提醒需建 `BridgePosit`）与强断言越界风险，辅助人整理成 `.wen1` 受控草稿；
  2. **防注意力耗竭排序：** 不对所有缺项平铺报 `缺`（防退化成 `AlwaysFlag` 噪声），而是严格按 **① 距离不可逆 `Cut` 步数、② 剩余期限 `deadline`、③ 下游依赖扇出度** 三维联合排序呈交人类；
  3. **严禁静态豁免：** 遵守切片 3 `DEFEATED / STOP`（[`09-slice3`](09-slice3-blind-guardrail-test.zh.md#L13-L18)），绝不宣称绕过 `SINGLE_KERNEL_TRUST_BOUNDARY`。
- **立刻修补 `P0-4` 漏洞（[`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) + [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py)）：** 将 `has_verified_receipt` 升级为校验 `(proposition_match && polarity == Supports && scope_and_unit_aligned && not stale)`，彻底封死「驳回雪蟹模型的回执反而认证无关单行表」的错误路径。

---

## 四、端到端具象走查（Worked End-to-End Trace）

为证明 Layer 1–4 接口零断层，以下用两个**仓库内真实存在**的案例逐层走通全链路。

### 案例一：正常受控定理与非树作用域隔离（`闭蕴破证` + `SerialStream` 交叉/试探/落刀）

> **仓库锚点：** [`wen/wen-native/01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175)（`闭蕴破证`）、[`wen/bridges/AgreeRefutesClosedCert.lean`](../../../wen/bridges/AgreeRefutesClosedCert.lean)、[`formal/Dao/Core/SerialStream.lean#L247-L403`](../../../formal/Dao/Core/Communication/SerialStream.lean#L247-L403)。

1. **草稿输入（Layer 4 → Layer 2）：**
   人或 AI 在草稿中表达：「给观察等价关系 `Agree` 与判定证书 `cert`，若 `u1, u2` 同读却性质相反且 `cert` 封闭，则可靠与完备必不可兼得；并在执行渔场落刀前，先做两片区交叉读数检验与一次不碰世界的反事实试探。」`mirror/native_wen_proposer.py` 标出：交叉传感需写 `cover` 重叠区、试探需入 `scope`、落刀需显式 `cut` 与 `alt`。
2. **受控表层 `.wen1`（Layer 2）：**
   ```text
   prior {
     Prelude0  : #f_prelude0_serial_and_logic
     AgreeCert : #f_agree_refutes_closed_cert   -- 闭蕴破证 (纯 理, posit_cone = ∅)
   }
   alt FisheryAct = { halt, harvest } closed

   cover Sensors over [0..3] {
     span North [0..2] : (Nat -> Bool) => (fun i => eqNat i 0 || eqNat i 2)
     span South [1..3] : (Nat -> Bool) => (fun i => eqNat i 1 || eqNat i 3)
     overlap North ∩ South on [1..2] glue ?h_sensor_agree
   }

   chart CheckThenDecide (w0 : World, epi0 : ScopedState (Prod Bool Bool) Bool)
     with prior AgreeCert, cover Sensors, alt FisheryAct
   {
     scope Probe push (save id, enter (fun _ => mkPair true false)) {
       step e1 = harvest on cur
       -- 若此处误写 `cut w1 <- w0`，WIR-1 当场阻断报错 E_CUT_IN_SCOPE
     } pop rollback

     verdict 定 v_rollback : Eq cur_after_Probe epi0 :=
       pushPopRollbackExact stepEpi enterFn epi0 [harvest]

     cut w1 : World <- w0 by harvest probe ?h_precut_probe
     -- 若此处再写 `cut w2 <- w0`，WIR-1 报 E_WORLD_REUSE

     verdict 未 v_cert_when_missing_yes : (Pi (hYes : PropU u1), RefutePair cert) :=
       agree_refutes_closed_cert_partial U Agree PropU u1 u2 hAgree hNo cert hClosed
   }
   ```
3. **`WIR-1` 检查与降落（Layer 2 → Layer 1）：**
   - 词元表 100% 覆盖无未交代词元；`Probe` 块内无 `cut`（`ModalCap::Rehearsal(1)`）；`w0` 被仿射消耗为 `w1`；`?h_precut_probe` 与 `?h_sensor_agree` 未留空删掉，而是显式保送为 `Π` 带洞类型。
   - `WIR-1` 将 `闭蕴破证` 与上述推演分别降落为 `Prelude-0` 普通归纳/定义应用项的 **`CanonicalBytes`**（不含 `.wen1` 关键字、`Sensors` 名字或行号，全写入不可信 `Sidecar`）。
4. **双核同字节验证与 Lean 导出（Layer 1）：**
   - **Key 1（`daoli-wen-kernel` NbE）** 与 **Key 2（`daoli-wen-check2` 净室 Subst+WHNF）** 独立解码**同一份 `&[u8]`**：确认 `v_rollback` 为纯 `理`（`posit_cone = ∅`）给出 `(FaceId_rb, RootId_rb)`；确认 `v_cert_when_missing_yes` 给出经核验证的带洞 **`未`** 余律 `(FaceId_res, RootId_res, ∅)`；若将 `闭蕴破证` 换入第二份证明 `RootId_B`（对应 `two_roots_one_face`），`FaceId` 保持不变而 `RootId` 精准切换。
   - **Key 3（`daoli-wen-lean`）** 仅导出一次 `FaceId`，藏命题生成 `theorem`，零公理过 [`AgreeRefutesClosedCert.lean`](../../../wen/bridges/AgreeRefutesClosedCert.lean) 逐前提核验。
5. **源保真与「懂/说」闭环（Layer 2 回流）：**
   - 独立 `decompile(CanonicalBytes, Sidecar)` 复读核验出的类型确含 `hAgree, hNo, cert, hClosed` 及缺失洞 `hYes`；语义变异测试若删掉 `hNo` 或改 `v_rollback` 等式，`FaceId` 立即改变。
   - `daoli-wen-inquiry` 对 `闭蕴破证` 运行 `懂`：精准报告 `hAgree/hYes/hNo/hClosed` 在合取两支中的分布；运行 `说`：因缺 `hYes`，生成**最粗可问问题 `验路`**：`PropU u1` 是否成立？（而不是要求探查全宇宙状态）。

---

### 案例二：外部前提失灵与生态碰撞演化（`EBS-SNOW-CRAB-V1` × `BayTraj.balance`）

> **仓库锚点：** [`formal/Dao/Alignment/MultiSeasonRegen.lean#L105-L110`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110)（`BayTraj.balance`）、[`empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)、[`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L30-L38)、[`results/balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L17-L22)。

1. **陷阱起点（为什么旧设计会漏放 `S3-ADV-04`）：**
   有人或 AI 试图用已通过 Lean 0 公理检查的 `MultiSeasonRegen` 定理（其依赖的 `BayTraj` 将补充项设为 `regen : Nat → Nat`）推论：「只要东白令海雪蟹捕捞量满足 `harvest ≤ regenGain`，存量就能持续维持。」
   - 在原 `10-conclusions` 方案里，核去扫描 `MultiSeasonRegen` 的 `posit_cone`，得到的是 **`∅`**（0 公理纯 `理`），系统会当场漏放为 `GROUNDED`！
2. **原生表层与强制 `ApplicationRecord`（Layer 4 → Layer 2 → Layer 3）：**
   - `mirror/native_wen_proposer.py` 拦截无应用记录的世界外推断言，标亮：「`MultiSeasonRegen` 仅为条件纯 `理`；要把 `BayTraj` 应用于 `EBS 2018–2021`，必须先签发 `ApplicationRecord` 并把载体类型隐含假设显式设为 `BridgePosit`。」
   - 作者/系统在 Layer 3 注册应用记录 `UseId = #use_ebs_crab_2018_2021`：
     - `law_face = #f_multi_season_sustainability`、`law_root = #r_0_axiom`；
     - `bridge_posits`：
       - `bp1`（`验` 设定，带独立 `PositId_bp1`）：`EBS 2018–2021 季间净变化满足闭合非负假设 stock(k+1) ≥ stock(k) - harvest(k)`；
       - `bp2`（`验` 设定，带独立 `PositId_bp2`）：`NOAA 调查存量年份与商业捕捞年统计口径完全对齐`；
       - `bp3`（`愿` 设定）：`预注册容差阈值（允许未建模损耗 ≤ 累计捕捞的 1× 内部误差带）`。
     - 核内双核检查条件余律：`Π (h_bp1 : ...) (h_bp2 : ...), SafeSustainability(EBS)`，**纯 `理` 定理 `MultiSeasonRegen` 本身毫发无损地保留 `定`**。
3. **现实回执双层碰撞与防伪门（Layer 3 + `P0-4` 修复）：**
   - 运行可重跑回执脚本 [`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L107-L120) 对账：
     - **第一层（口径错位检测）：** 验证器使用 `"2018".."2021"` 日历年键，而旧报告 `balance_rejection_report.json` 仍存 `"2017/18".."2020/21"` 季度键。修复后的 `receipt_adapters.py` 拒绝仅凭总量数字放行，将 `bp2` 标为 **`Stale / 未`**（口径不一致，待对齐）。
     - **第二层（残差爆表驳斥）：** `2018–2021` 商业上岸量合计 `123.85M lbs`，同期调查存量骤降 `1,400M lbs`，未建模净损失高达 `1,276.15M lbs`——超出累计捕捞 **`11.304×`**（远超 `bp3` 容差带）。回执接纳器将 `bp1` 正式判为 **`悖`**（附不可变拒斥摘要）。
   - **同时拦截无关表冒领：** 哪怕别处 `thermometer.split_probe` 把 `"snow-crab-balance"` 传进证据列表，修复后的 `has_verified_receipt` 检查到该回执极性为 `Refutes` 且命题不匹配，**立即拒授 `EXACT_ON_DECLARED_CLASS`**（彻底根除 Astra P0-4 漏洞）。
4. **自动失效传播与迟到 `Cut` 影响通告（Layer 3）：**
   - `ReceiptLedger` 原子写入 `bp1 = 悖` 与 `bp2 = Stale`，沿反向索引 `bp1 → #use_ebs_crab_2018_2021` **立即阻断所有下游 `ActionPermit`（配额核准直接拦截）**；
   - 查询任何引用 `#use_ebs_crab_2018_2021` 的结论时，系统**绝不输出 `定`**，也不在没有双边分裂见证时谎称 `缺`，而是**撤销实例化、吐出带失效桥梁提示的 `未` 余律**（明确指出 `bp1` 已 `悖`、`bp2` 为 `未`）；
   - 若系统日志显示 `2019` 年曾依据同一假定批过配额 `Cut`，立刻生成 **Post-Cut Impact Notice**：列出该已落刀动作时间、当时引用过的前一版回执、以及此刻已无法通过认识回滚挽回物理存量（`irrevCutEscapesRollback`）。
5. **合规人机演化流（`解字 → 退 / 开维`）：**
   - **`解字` 检查：** 机器核查 `UseId` 历史，没有经过有损闭面压缩（不是 `PopSealFace` 误压），输出 `未`（非表层压扁问题）；
   - **默认动作——`退` 掉本次应用：** 人确认后，在纪年账本记下「`#use_ebs_crab_2018_2021` 退场，原因：`bp1` `11.304×` 拒斥；`MultiSeasonRegen` 保留为封闭模型纯理条件律，不再应用于开放东白令海」；
   - **可选 `开维`（严防本轮 epicycle）：** 只有当外部生态研究提出明确新维度（如底温与能量代谢驱动的自然死亡率项 `mort : Nat → Nat`），才由人确认或由标 `闻` 的 AI 提议新增 `OpenBayTraj` 与 `BridgePosit(bp4)`，同时**预注册一项基于新独立季节/区域留出数据的可输检验**（且同域悬而未凝上限设为 `3` 次），未过留出检验前禁止升格或 `凝结`。

---

## 五、从当下 `main` 优雅前进、不被旧包袱拖累的过渡方案

### 5.1 仓库真实基线锁定与五把硬锁绕行边界

经对当前工作树直接代码实核，[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md#L236) 里的 `929` 条目 / `435` 纯律已过时，施工基线锁定为：
- **原生语料：** `31` 单元 / `1,097` 条目 / `541` 律 / `539` 纯律（[`native_corpus_e2e.rs#L33-L36`](../../../wen/crates/daoli-wen-referee/tests/native_corpus_e2e.rs#L33-L36)）；
- **旧 `.wen4` 历史债务：** 语句保真仅 **`84 / 256`**（`148` 骨架 + `24` 模板，[`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2380)）；执行解析丢弃 **`368 / 4,038`** 子句 + `482` 次回落读零（[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json#L5-L15)）；
- **仓内包规模：** `wen/` 下 `28` 个 crate（受信路径 `14,653` 行 Rust），`27` 条现役 Lean 桥。

**洁净室布局（Strangler-Fig 旁路，与旧包 100% 零依赖隔离）：**
在 [`wen/Cargo.toml`](../../../wen/Cargo.toml) 工作区旁路新增 **5 个净室 Rust 包**（只共享 `target` 编译缓存，**依赖图中严禁出现任何旧包**），外加 **`1` 个新真源目录**、**`1` 个测试向量目录**与 **`1` 个 `mirror/` 旁路脚本**：
- `daoli-wen-kernel`（Key 1，约 2,600 LOC，0 外部依赖，`#![no_std]`）
- `daoli-wen-check2`（Key 2，约 1,000 LOC，独立净室实现，与 `kernel` 零共享代码）
- `daoli-wen-lean`（Key 3 共享图 Lean 导出器，约 600 LOC，输出至合法路径 `wen/bridges/export/Kernel0Corpus.lean`）
- `daoli-wen-stream`（Layer 2 `.wen1` / `WIR-1` / `SerialStream` 降维 + 净化双射皮，约 2,200 LOC）
- `daoli-wen-inquiry`（Layer 2 `证/懂/说`、先验握手/`验路` + Layer 3 `ApplicationRecord`/`ReceiptLedger`/`evolve_coalesce`，约 3,800 LOC）
- `wen/wen-k0/`（单条目原生真源 + `manifest.json` + `Prelude-0`）与 `wen/spec/kernel_vectors/`（手算正负十六进制字节向量）
- `mirror/native_wen_proposer.py`（Layer 4 `S2` 旁路显影脚本）

**严格绕过现役 5 把仓内硬锁（绝不提前踩线打红 `main`）：**
1. **`MIR-RRI-2` SHA-256 锁（[`shengsheng_thermometer.py#L52-L60`](../../../mirror/thermometer/shengsheng.py#L52-L60)）：** `mirror_core.py` 与 `action_gate.py` 一字节不动；全部新敞镜能力走 `mirror/native_wen_proposer.py` 与 `receipt_adapters.py` 新增函数。
2. **桥接台账 & `.wenc` 双源锁（[`cutover_verify.py#L2453-L2502`](../../../wen/scripts/cutover_verify.py#L2453-L2502) & [`verify_bridges.py#L287-L298`](../../../wen/bridges/verify_bridges.py#L287-L298)）：** M0–M2 期间保持 `NativeCorpus.lean`（`8.09 MB`）与 `wen/wen-core/*.wenc` 原封不动；新导出先放 `Kernel0Corpus.lean`，待 `27/27` 桥全过后再在 M2 末**单提交原子切换** `verify_bridges.py`（转读 `FaceId/RootId` 映射）并演练回退。
3. **`.lean` 落点防火墙（[`cutover_verify.py#L171-L182`](../../../wen/scripts/cutover_verify.py#L171-L182)）：** 单元测试动态编译 Lean 一律写入 `std::env::temp_dir()` 并退出清理，绝不在仓库非法目录落影子 `.lean`（守 `DE-12`）。
4. **Rust 源码 Lean 锚点门（[`check_anchor_registry.py#L41-L48`](../../../formal/scripts/check_anchor_registry.py#L41-L48)）：** 新 crate 非测试代码注释中所有 `Dao.*` 命名必须 100% 匹配 `formal/Dao/` 实际声明。
5. **初代 WASM 锁与 25 道门（[`cutover_verify.py#L718-L737`](../../../wen/scripts/cutover_verify.py#L718-L737)）：** `daoli_kernel_wasm.wasm`、`wen4-kernel/`、`wen4-compiler/`、`daoli-wen4-exec` 在梯子第 3/4 级建成前冻结守门；注意 [`cutover_verify.py#L2676-L2692`](../../../wen/scripts/cutover_verify.py#L2676-L2692) `--with-cargo` 只跑 `-p daoli-cgg`，新包门禁必须显式注册进 [`run_wen4_all.mjs`](../../../wen/tests/run_wen4_all.mjs)。

---

### 5.2 经过代码实核的「真复用 vs 隔离冻结 vs 退场」清账表

| 现役资产（真实体量） | 实核复用率 | 精准处置决定 | 必须切除的病灶 / 退场触发条件（经 `R4` + `refs/salvage/*`） |
|---|---|---|---|
| [`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/src/lib.rs) (`1,692` LOC) + [`daoli-wen-li`](../../../wen/crates/daoli-wen-li/src/lib.rs) (`2,302` LOC) | **`~52%`** (`~2,080` LOC 算法肌肉) | **抽取算法重构为 `daoli-wen-kernel`；旧包在 M3 退场** | **抽：** `Sha256`, `Fuel`, `Numbering` 无环与去重, `Lin` 预演思想, `Level` (`imax`), `nbe` (`Val`/`Clo`/`Edge<Cut>`/`reap`), `check`/`infer`, `Tel`/`iota`, `probe`。<br>**切：** `Zi`/`ItemIdx` 单元寻址、硬拒 `DuplicateFace`、无 `PositId`、5 比特 `Wall` 与 `ImportOfWen`、`Fix`/`Role`/`Reach`/`stratum`/字面 `SelfInd`。 |
| [`daoli-wen-skin`](../../../wen/crates/daoli-wen-skin/src/lib.rs) (`3,374` LOC) | **`~75%`** | **净化迁入 `daoli-wen-stream`；旧包在 M3 退场** | **抽：** `.wenz` 双向打印、`SkinSideTable`、`classical` 唯一读法（`readings==1`）作只读皮。<br>**切：** [`elab.rs#L542-L548`](../../../wen/crates/daoli-wen-skin/src/elab.rs#L542-L548) 会话全局自增 `inductive_count` `tag`（改源内 `NominalTag`）、私有 `engine.rs`（改调 `probe`）。 |
| [`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/lib.rs) (`5,264` LOC) | **`~80%`** | **净化迁入 `daoli-wen-inquiry`；旧包在 M3 退场** | **抽：** `Pool::rebind`, `telescope`, `usage`, `shift`, `recognize`, `situation`, `proofs`, `speak`, 四值 `verdict`。<br>**切：** [`verdict.rs#L113-L208`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L113-L208) 粘贴的 95 行 `twin_gates`、`ItemAt`/`Reach::In` 地板；补齐 `shift.rs` 两处 `NotYet`。 |
| [`daoli-wen-core`](../../../wen/crates/daoli-wen-core/src/lib.rs) (`4,447` LOC) | **`~5%`** (仅 `coalesce` 算法思想) | **严禁 Cargo 依赖！M3 随 `.wenc` 第一批退场** | [`Cargo.toml#L8`](../../../wen/crates/daoli-wen-core/Cargo.toml#L8) 绑死 `kernel-v2`；[`lean_export.rs#L282-L287`](../../../wen/crates/daoli-wen-core/src/lean_export.rs#L282-L287) 泄露封闭定义为 `def` 且丢弃带墙项。只手工抽 `coalesce.rs` 整数公式并补 DAG 去重与显式 `c_drift`。 |
| [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs) (`9,084` LOC) + `daoli-wen-referee` (`1,575` LOC) | **`0%`** (仅算法对照) | **M0–M2 冻结作对照裁判；M3/表层收敛后退场** | 12 种声明、字符串 `PrecondHeader`、[`StageOpenCert`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L1278-L1328) 浅层 `Pi/App` 假三票全数隔离；永久保留 [`inductive_admission.rs#L375-L403`](../../../wen/crates/daoli-kernel-v2/tests/inductive_admission.rs#L375-L403) 空类型回归测试。 |
| `daoli-wen4-elab` 第 6 路/骨架、[`daoli-wen4-exec`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/parser.rs)、[`daoli-cgg`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/sitop_sketch.rs#L731) `prose_normative_s3` | **`0%`** | **彻底隔离绝不流入；`84` 条迁完、`172` 条退计数后退场** | `172/256` 非保真（`DE-27`）与 `368/4,038` `NoOp`（`DE-28`）与 `unmapped_tokens` 清空病灶严禁进原生区；但 `wen4-kernel/`、`wen4-compiler/`、`daoli-wen4-exec` 与初代 WASM 核**本轮冻结守门不退**，待梯子 3/4 级接棒（守 [`KERNEL-0-PLAN §7.3`](../wen-unification/KERNEL-0-PLAN.zh.md#L207)）。 |
| [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) + [`thermometer.py`](../../../mirror/thermometer/operational.py) | **`~85%`** | **即刻修复 `P0-4` 后直接承接 `v0.1` 与 Layer 3/4** | 修补 `has_verified_receipt` 只查 `r.verified` 的漏洞，增加命题匹配、极性（`Supports`/`Refutes`）与统计口径/单位核验；`mirror_core.py`/`action_gate.py` 原封不动。 |

---

### 5.3 分阶段可验收路线（`v0.1` → `M0` → `M1` → `M2` → `M3`）

严格遵循 [`AGENTS.md#verification`](../../../AGENTS.md#verification) 共享机器验证纪律：**日常阶段仅跑聚焦模块与 `--static-only`（`CARGO_BUILD_JOBS=2`、`LEAN_NUM_THREADS=1`）；全量套件仅在 `M3` 阶段收官并确认 `uptime`/`ps` 无冲突后跑一次。**

#### `v0.1` · 现实止血与最小应用–回执证伪切片（最优先，先于重型内核重写）
- **目标与边界：** 不新建核、不建新语法、不触碰 1,097 条全库。立刻修补 `P0-4`，在有界工作区内建立最小 `ApplicationRecord + ReceiptLedger` 原型，拿 3 个真实案例对照**「人工前提备忘录 + `rg`」笨基线**跑通：
  - **C1（`EBS-SNOW-CRAB-V1` 前提失效与 `P0-4`）：** `MultiSeasonRegen` 绑定 `ApplicationRecord` + `BridgePosit` → 口径错位报 `Stale/未`，`11.304×` 报 `bp1 = 悖`、应用退回 `未`，拦截 `S3-ADV-04` 且放行 `S3-BEN-10`（诚实拒斥）；同时验证雪蟹驳斥回执绝不会让 `thermometer.split_probe` 无关表得到 `EXACT_ON_DECLARED_CLASS`。
  - **C2（`prose_normative_s3` 吞词 `解字`）：** 凭 [`sitop_sketch.rs#L731`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/sitop_sketch.rs#L731) 闭面记录把吞词案判为 `解字`（已有区分被压扁）而非 `开维`。
  - **C3（`DE-18` 跨会话 `退` 传播）：** `music/` 撤回记录令跨会话提交触发 `OPEN_LOCUS_CONFIRM` 截停，而不误伤良性提交。
- **可运行聚焦验收命令：**
  ```bash
  python3 -B -O empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py --check
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_thermometer.py' -v
  python3 -B -O wen/scripts/retirement_inventory.py --counts
  python3 -B -O wen/scripts/cutover_verify.py --static-only
  ```
- **硬停机线（`v0.1-STOP`）：** 若 C1–C3 均未能比「人工备忘录 + `rg`」多抓出真实问题或产生更大误报（`> ProvenanceOnly`），**停止扩大「原生《文》」工程，仅保留轻量回执账本**；若确认 `v0.1` 真正需要单条目/设定级别的核身份接口，立即凭明确接口契约启动 `M0`。

#### `M0` · 死地板：`KERNEL-0` 净室双核 + 共享图 Lean 导出（细脊柱 8 条目 + `Prelude-0` 先通）
- **目标：** 冻结 `wen/spec/kernel_vectors/` 手算向量与 `Prelude-0`（含 `SerialStream` 族）；在隔离净室落地 `daoli-wen-kernel`（Key 1 NbE）+ `daoli-wen-check2`（Key 2 Subst+WHNF，零共享代码）+ `daoli-wen-lean`（共享图 `Kernel0Corpus.lean` `<500 KB`，`opaque` 藏定义，抽象设定望远镜）。**先用 `闭蕴破证`（8 条目）+ `Prelude-0` 贯通**，随后完成撞形清单（`然否`/`DBool`、`Lv3`/`CoverSite`/`Fin3`）并重编码全量 `1,097` 条目（含 `two_roots_one_face` 与非均匀空类型负回归）。
- **可运行聚焦验收命令：**
  ```bash
  CARGO_BUILD_JOBS=2 RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml \
    -p daoli-wen-kernel -p daoli-wen-check2 -p daoli-wen-lean
  LEAN_NUM_THREADS=1 (cd formal && ./lakew env lean -DwarningAsError=true ../wen/bridges/export/Kernel0Corpus.lean)
  python3 -B -O formal/scripts/check_anchor_registry.py --root .
  python3 -B -O wen/scripts/cutover_verify.py --static-only
  ```
- **硬停机线（`M0-STOP`）：**
  1. 双核 `Accept/Reject` 分歧 **零容忍**（出现 1 例即阻断）；
  2. `Prelude-0` 在单个非嵌套 `IndDesc` 下写不出，或仅因缺证明无关/`Σ-η` 导致证明膨胀 **`>3×`** → 停在 `Law v1` 冻结前上报 Ren；
  3. 新包传递依赖出现任何旧包（`daoli-kernel*`, `daoli-wen-core` 等）立即阻断。

#### `M1` · 原生表层（`.wen1` / `WIR-1`）与 `SerialStream` 动力学降维
- **目标：** 建成 `daoli-wen-stream`（`.wen1` 严格块文法、`WIR-1` 静态三纪律、有限 `CoverSite`、受限 `ScopedCharts`、仿射 `Cut` 消费、`decompile()` 逆投影、净化双射只读文言皮）；**零模板过三把钥匙跑通 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 全部核心反例族与重构版 `器守不竭`**，并在语义变异测试（改前提/跨度/`alt`/结论）上实现 `100% FaceId` 敏感、零静默丢词（`dropped == 0`）。
- **可运行聚焦验收命令：**
  ```bash
  CARGO_BUILD_JOBS=2 RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml -p daoli-wen-stream
  (cd formal && ./lakew build Dao.Core.SerialStream)
  python3 -B -O formal/scripts/check_anchor_registry.py --root .
  python3 -B -O wen/scripts/cutover_verify.py --static-only
  ```
- **硬停机线（`M1-STOP`）：**
  1. **礼仪税红线（`S1-STOP-1`）：** 常规 30 行定理为满足 `(Cover, Prior₀, Alt)` 所增样板行超过等价 `.wenz`/Lean 声明的 **`3×`** 且未多抓分裂 → **立即停止发明表层语法**，将 `daoli-wen-stream` 退化为薄信封；
  2. **核污染红线：** 若因实现 `CoverSite`/`ScopedCharts`/`Cut` 被迫向 `KERNEL-0` 塞第 8 种项或第 4 种条目 → 立即停工；
  3. **保真红线：** 语义变异测试出现任意 1 例「改了语义而 `FaceId` 不变」即阻断放行。

#### `M2` · 「证/懂/说」、决前探针、完整回执闭环与 27 桥原子切换
- **目标：** 建成 `daoli-wen-inquiry`（净化迁入 `dong` 删除 `twin_gates`、`Prior₀` 集合求差握手、`验路` 决前探针、完整对接 `ApplicationRecord`/`ReceiptLedger`/Post-Cut Impact Notice）；**在 `Kernel0Corpus.lean` 上验证全部 27 条现役桥零公理编过**（含 [`FiniteLogSplitPassesBad.lean`](../../../wen/bridges/FiniteLogSplitPassesBad.lean)），单提交原子切换 [`verify_bridges.py`](../../../wen/bridges/verify_bridges.py)（改读 `(FaceId, RootId)`，摆脱 `.wenc` 锁）并演练一键回退；跑通全套雪蟹与 `two_roots_one_face` 回归。
- **可运行聚焦验收命令：**
  ```bash
  CARGO_BUILD_JOBS=2 RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml -p daoli-wen-inquiry
  CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=1 node --no-maglev wen/tests/run_wen4_all.mjs --only wen-bridges-verify,retirement-inventory
  python3 -B -O wen/scripts/cutover_verify.py --static-only
  ```
- **硬停机线（`M2-STOP`）：**
  1. 任意桥借用对方目标定理或出现公理，或切换后回退演练失败 → 阻断真源翻转；
  2. 未在 100% 不重合盲锁留出集正面击败 `Arm2_ProvenanceOnly`（`Recall ≥ 0.70`, `BenFPR ≤ 0.10`, `p < 0.05`）前，**禁止将 `验路` 或 `mirror/` 包装为自动放行护栏（守 `DE-24`）**。

#### `M3` · 真源翻转、`mirror` 旁路联调、真实碰撞演进与有账退场（唯一全量检查点）
- **目标：**
  1. **真源翻转：** `wen/wen-k0/` 成为唯一真源；在无 `wen/wen-core` 的干净检出中重建全库 `1,097+` 条目且 `27/27` 桥通过 `wen-bridges-verify --require-fresh`；
  2. **分批有账退场（先打 `refs/salvage/wen-*` 与只读 `archive/wen-*`，经 Ren `R4` 逐项确认）：** 第一批归档 `.wenc`、`daoli-wen-core`、`wen-core-3kernel-gate`；第二批待消费者清零（`retirement_inventory.py` 验证为 `0`）后归档 `daoli-wen-{ti,li,skin,dong,referee}`（消减 5 个过渡包与 `5,569` 行旧受信/裁判代码）；`daoli-wen4-elab` 旧库待 `84` 条真定理全量带变异测试迁入后再退；`wen4-{kernel,compiler,exec}` 与初代 WASM 留待梯子第 3/4 级（不在本阶段强拆）；
  3. **真实碰撞演化闭环：** 跑通 `mirror/native_wen_proposer.py` 旁路联调（零字节改 `mirror_core.py`/`action_gate.py`）+ 真实案例（雪蟹退场/开维流、仓内非均匀参数/吞词 `解字`）的 `解字 → 退 / 开维(限3) → 凝结(+c_drift) → 退` 四步过双核与 Lean 复算；
  4. **计数硬收敛检查：** 条目种类 **`4 → 3`**、库真源 **`4 → 1`**、受信路径 Rust 行数 **`14,653 → ≤4,200`**。
- **阶段末唯一全量验收命令（运行前先查 `uptime && ps` 确认无重任务撞车，后台留日志）：**
  ```bash
  uptime && ps aux | rg "lake|cargo|run_wen4_all"
  python3 -B -O wen/scripts/retirement_inventory.py --counts
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_*.py' -v
  node --no-maglev wen/tests/run_wen4_all.mjs
  python3 -B -O wen/scripts/cutover_verify.py --with-cargo --with-lean
  (cd formal && ./lakew test)
  ```
- **零回归与硬停机（`M3-STOP`）：** 任何一次退场必须保证替代门抓得住旧门抓过的所有错误（含空类型非均匀参数与 `two_roots_one_face`），且 `mirror/` 全部现役测试（含 `MIR-RRI-2` SHA-256 锁与 Dual-WASM）全绿；`cutover_verify.py`（`14/14` 静态 + Cargo + Lean）有任何红灯即回退当批退场提交。
