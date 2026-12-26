# 统一「文 3.0 · 双镜栈」自我验证与自举架构设计及 `M0–M5` 路线图

> **英文代号：** `Unified Wen 3.0 · Dual-Mirror Stack`（`WEN6` 史诗架构总纲）  
> **上游契约：** [`_process/FULL-PICTURE-CONTRACT.md`](../_process/FULL-PICTURE-CONTRACT.md) §1.5 · [`DAOLI-WEN-FULL-MAP.zh.md`](../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.zh.md) · [`DESIGN.md`](DESIGN.md) · [`STEP6A.md`](../history/wen-legacy-archive-20261226/docs/STEP6A.md) · [`STEP6B.md`](../history/wen-legacy-archive-20261226/docs/STEP6B.md) · [`README.md`](README.md) · [`tools/lean_to_dcert/README.md`](../tools/lean_to_dcert/README.md)  
> **看板闭环：** `_process/board/closed/WEN6.md`（已闭环合入），后续演进见 `WEN7` · `WEN8` · `WEN9` · `WFB2` · `WENLI1–5`（各闭环票据存于 `_process/board/closed/`）  
> **境界与诚实声明（[`AGENTS.md`](../AGENTS.md) 规则 1、2）：** 本文区分 **(a) `HC-TRAIN-154` 实仓已核验基线** 与 **(b) `WEN6` `M0–M5` 设计契约**。任何有限测试与自举不动点均受 **`验 ⊭`**（`NEVER_CERTIFIED_BY_FINITE_LOGS`）与 **`独 ⊭`**（`ParamIndep`）约束；零命中语料条目保持 `unmapped_yet`（`依然未知`，如 `如`），绝不妄断为 `死字`。

---

## 一、`HC-TRAIN-154` 实仓精确基线

截至 `HC-TRAIN-154`（`main @ 23c0a5ceb9`），全栈「文」与形式内核已站稳在以下可复现基线之上：

| 维度 | 实测精确基线（`HC-TRAIN-154`） | 核验来源 |
|---|---|---|
| **Lean 4 核心收束** | **`618` closure / `596` core / `28,517` 定理**（`27,355` core 定理、`40,617` 声明、`0` 核心公理，`v4.30.0-rc2`） | `U4C` (`HC-TRAIN-153`) 核心回执 `20261207T135142.020061Z`、[`README.zh.md`](../README.zh.md) |
| **算析拓域覆盖** | **`148/148` 活跃扩展域**（`106` Mathlib + `42` 非 Mathlib；`41` `bridges-domain`；`0` compat-alias 空壳、`0` 遗留桥、`0` 重复原语 `1/0/0` 棘轮、`0` 过期回执） | `CFP11C` (`HC-TRAIN-154`)、看板 `HC1` |
| **Lean → `DCERT\x01` 带外普查** | **`2,271 / 2,287` = `99.3%`**（精确 `99.30%` 总目标；扣除 `1` 项 `OperationalSpace.Base` `lean_checked_std3_cited`，`0`-公理 `Init` 目标为 `2,271 / 2,286 = 99.34%`，`13/14` 核心模块 `100.0%`；剩余 `15` 项均在 `Becoming.DoubleKernel` 且仅因冻结核 `budget` 超限，`nat_depth / k_like / struct_eta / proj / nested_ind / string_lit / other` 全部为 **`0`**） | [`experiments/wall3-fixed-point/lean-dcert-census.json`](../experiments/wall3-fixed-point/lean-dcert-census.json)、`FC1A` |
| **`WEN5` 自举执行不动点** | **`wen-stage2.wasm == wen-stage3.wasm` 比特级精确一致，体积 `112,967 B`（`0` WASM 导入）**；单序无标古典「文」（`一动`）× 诚实 WASM 底层分界；`245/245` Cargo 测试 + `16/16` 内环 WASM 阶段全绿 | `WEN5`（`HC-TRAIN-146`）、[`daoli-wasm/wen-compiler/`](history/wen3-archive/wen-compiler/main.wen) |
| **冻结 Rust `daoli-kernel` v1.1** | **`daoli_kernel_wasm.wasm` 体积 `178,251 B`（`0` 导入、`0` 浮点）**，**SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`**（`18a4c3069ffa82d0...`）；`#![no_std]` + `#![forbid(unsafe_code)]`、`0` 外部 crate；`12` 个 `.rs` 源码共 `6,315` 行 | [`daoli-kernel/src/lib.rs`](../history/wen-legacy-archive-20261226/crates/daoli-kernel/src/lib.rs)、[`STEP6B.md`](../history/wen-legacy-archive-20261226/docs/STEP6B.md) |
| **现有独立裁判与伴侣形式化** | `daoli-goal`（基线 `641` 行；现拆分 `7` 源码文件共 `3,917` 行，`#![no_std]`，仅依 `daoli-kernel`，不依 `daoli-elab`）；`daoli-elab`（Rust 三表面细化 + LCF 策略 + `daoli-smt` 只读预言机）；[`KernelSoundness.lean`](proofs/KernelSoundness.lean)（`import Init` `0`-ax）；Step 6B 三条编译器通用定理；`spec/` 单一真源 | [`daoli-goal/Cargo.toml`](../history/wen-legacy-archive-20261226/crates/daoli-goal/Cargo.toml)、[`daoli-elab/Cargo.toml`](../history/wen-legacy-archive-20261226/crates/daoli-elab/Cargo.toml)、[`spec/wen_atoms.json`](../spec/wen_atoms.json) |

**核心诊断：** 截至 `WEN5` 与 `FC1A`，我们已经分别把「程序编译器的自举不动点（`wen-stage2 == wen-stage3`）」和「古典『文』的证明细化 + `daoli-kernel` v1.1 独立裁判」推至成熟；但两者在语言表层、目标检查、自证层级与全图知识重现上仍存在四道待打通的接缝：
1. **`WEN3`（证明）与 `WEN5`（执行）表层尚未合并**，逻辑项与可执行程序仍分用两套前端入口；
2. **`daoli-kernel` 仅以冻结 Rust 二进制存在**，尚无在「文」中写就的极小可信检查核（`wen-kernel.wasm`）与 Rust / Lean 构成三实现异构互验；
3. **`KernelSoundness.lean` 停留在外挂伴侣模块**，尚未以 Wall-4 分层（`Sort (u+1)` 核验 `Sort u`）在「文」内生成可自验签收的 `.dcert`；
4. **`Becoming.Kernel.*`（`618` 闭包核心）尚只以 Lean 源码形态存在**，尚未在「文」中以高压缩形态重现并建立零公理 `↔` 双向等价桥。

`WEN6`（`Unified Wen 3.0 · Dual-Mirror Stack`）即为此四道接缝的统一收口工程。

---

## 二、`Dual-Mirror Stack` 分层架构（`L0–L5`）

「双镜栈（Dual-Mirror Stack）」的核心思想是**同一古典「文」真源、双轨镜像投影、异构三角裁决、分层升阶自证**：

```text
  L5 · 全图重现与双向等价桥 (wen-becoming/)
       高压缩古典「文」重现 Becoming.Kernel.*  <═══ 0-ax Lean ↔ 等价桥 ═══>  Becoming.Kernel.* (Lean)
       + Mathlib / Wall-3 外概念强制经「归图」显式域桩接入（0 公理泄漏）
          ▲
          │ 生成 .dcert（经 L3 三角验真并导出 0-ax Lean 4）
  L4 · 分层元理论自证 (wen-meta/)
       Wall-4 严格分层：Sort (u+1) 证明 Sort u 级微核性质
       （Level 归一化 / FW2 le_taint / βζι 健全性 / DCERT 往返）—— 严禁同层自证 Con(T)
          ▲
          │ 产出待裁判元证明 .dcert
  L3 · 异构三角互验核 (Heterogeneous Referee Triangle)
       ┌──────────────────────────┬──────────────────────────┬──────────────────────────┐
       │ 极 A：冻结 Rust          │ 极 B：自举极小核         │ 极 C：原生 Lean           │
       │ daoli-kernel v1.1        │ wen-kernel.wasm          │ Lean 4.30.0-rc2          │
       │ 178,251 B (18a4c306...)  │ Unified Wen 编写 / 0导入 │ op 2/6 导出 + axioms=[]  │
       └──────────────────────────┴──────────────────────────┴──────────────────────────┘
          ▲                                     ▲                                    ▲
          │ (.dcert + .goal.dcert)              │                                    │
  L2 · 独立目标解码器 (daoli-goal v2)           │                                    │
       #![no_std] 零 daoli-elab 依赖；          │                                    │
       剥离证明体后独立解码目标帧，防 G-ATK     │                                    │
          ▲                                     │                                    │
          ├─────────────────┐                   │                                    │
          │                 │                   │                                    │
       [证明镜像: 理 ⊢]    [计算镜像: 用 ▷]     │                                    │
       daoli-elab (Rust)    wen-stage2 == stage3 (112,967 B+ 自举链)                 │
       (保留在 Rust，非TCB) (保留 partial / 机器原语，产生 wen-kernel.wasm)          │
          ▲                 ▲                                                        │
  L1 · 统一古典「文」(Unified Classical Wen 3.0)                                     │
       合并 WEN3（证明表层）+ WEN5（执行表层），单一 AST +「一动」相关性擦除 + FW1/2  │
          ▲                                                                          │
  L0 · spec/ 单一真源 (SSOT)：wen_atoms.json · surface_keywords.json · kernel_packages.json · daoli_lexicon.json
```

### 2.1 `L0`：`spec/` 单一真源（SSOT）

- **定位：** 全部词法原语、句法纤维、算子簇、`ConstId` 分段、`RoleSlot` 收缩律与防火墙表的唯一权威机械真源，驻留于 [`spec/`](../spec/wen_atoms.json)，由 [`tools/daoli_spec_gen.py`](../tools/daoli_spec_gen.py) 确定性同步生成多语言绑定。
- **核心约束：**
  - 统一索引 `RoleSlot` 三层收缩（`23 ↔ 11 ↔ 8`）、`K_1..K_5 + K_6a/b/c` 八生成元、`18` 条句法纤维、`16` 跨 FW2 双面槽（`当 -> 当@即 / 当@今 / 当@应`）与 `归图` 内置豁免字集；
  - 严禁在 Rust（`daoli-elab` / `daoli-goal` / `daoli-cgg`）、Python、`wen-compiler/` 或 JS IDE 各自硬编码词表；`daoli_spec_gen.py --check` 保持零碰撞、零漂移。

### 2.2 `L1`：统一古典「文」（`Unified Classical Wen`）

- **定位：** 把 `WEN3`（纯文言证明与律声明）与 `WEN5`（地图原生单序无标可执行层）合并为同一语言 `Unified Wen 3.0`，彻底消除「写证明用一套古典词法、写程序用另一套古典词法」的割裂。
- **双轨投影机制（Dual-Mirror Projection）：**
  - **共用前端句法：** 无 `{}`、`;`、`|`、`:`、`型0` 的纯文言句读（`为`、`由…至…`、`曰`、`之`、顿号 `、`、句号 `。`、`「…」`、`域` 语境、隐式 `其` 载体、`型`/`构`/`函`/`律`/`入口`/`配 … 曰 … 则 … 止`）；
  - **统一「一动」相关性擦除：** 依据归一化类型与宇宙层级分轨——类型级参数（`Sort _`）与证明项（`T : Sort 0`）进入逻辑轨道并由 `Wen-ANF` 精确擦除，计算载体重排进可执行轨道；严格阻断已擦除证明/分层（`固然`/`固`/`命`）混入计算形参（`E-TYPE:MISMATCH`）；
  - **诚实轨道隔离：**
    - **证明镜像（`理 ⊢`，Total-only）：** 仅接受停机 `total` 定义、二十原生别名及 `daoli-elab` 策略（`引/施/确/分/归/算/化/得/链`），输出 `7` 构造 μCIC 与 `"DCERT\x01"`；
    - **执行镜像（`用 ▷`，Executable）：** 开放 `partial` 递归、真实闭包提升与诚实 WASM 底层原语（`bytes.*`/`vec.*`/`i32.*`/`promote` 等），由 `wen-stage2` 编成零导入 `wasm32`。
  - **静检守门：** 由 `daoli-cgg` `Op 15` 保证 `FiberContextDisjoint`，并在进入任一后端前执行 `FW1`（禁有限充永恒）、`FW2`（禁 `S1` 偷引 `S3` 或 `[U]` `E_READ_IMPORT`）与 `归图` 登记检查（`E_GUITU_MISSING`）。

### 2.3 `L2`：独立目标解码器 `daoli-goal` v2

- **定位：** 位于 [`daoli-wasm/crates/daoli-goal/src/`](../history/wen-legacy-archive-20261226/crates/daoli-goal/src/lib.rs)（`7` 个模块共 `3,917` 行：`lib.rs` `61` 行、`lex.rs` `326` 行、`types.rs` `312` 行、`parser.rs` `1,618` 行、`macros.rs` `583` 行、`resolver.rs` `993` 行、`prelude.rs` `24` 行；`#![no_std]`、`#![forbid(unsafe_code)]`、仅依赖 `daoli-kernel`），是防止“证明器自己编造假目标欺骗裁判”的独立守门员。
- **v2 升级契约：**
  - **严格零 `daoli-elab` 依赖：** 永远不得在 `daoli-goal/Cargo.toml` 中引入 `daoli-elab`、`daoli-smt` 或 `daoli-core`；
  - **Unified Wen 3.0 目标全覆盖：** 完整解析合并后的 L1 `律` / `型` / `构` 声明头、`域` 语境参数、绑定变量及 `归图` 外部符号签名，在彻底剥离所有 `证` 证明体与 `函` 实现体之后，独立编码调用方持有的 `.goal.dcert` 目标帧；
  - **目标溯源锁定：** 产出 `goal_origin === "daoli-goal"`；L3 任一裁判（无论 Rust `daoli-kernel` 还是自举 `wen-kernel.wasm`）一律强制校验证书根类型与 `.goal.dcert` 严格定义等价，确保 `G-ATK-1..4` 跨目标替换攻击 100% 触发 `E-CERT-ROOT-MISMATCH`。

### 2.4 `L3`：异构三角互验核（Frozen Rust `daoli-kernel` v1.1 × Self-Hosted `wen-kernel.wasm` × Lean `4.30.0-rc2`）

- **定位：** 整个双镜栈唯一的可信证明裁判层（TCB），由三个语言栈、编译链与运行机制完全异构的实现组成：

| 三角一极 | 实现介质与来源 | 冻结 / 演进规则 | 核心职责 |
|---|---|---|---|
| **极 A：冻结 Rust `daoli-kernel` v1.1** | Rust `#![no_std]` `#![forbid(unsafe_code)]`（[`daoli-kernel`](../history/wen-legacy-archive-20261226/crates/daoli-kernel/src/lib.rs)），`178,251 B` WASM，SHA-256 `18a4c3069ffa82d0...` | **永久冻结**（`0` 字节改动，永不被自举核替代） | 独立参考裁判基准；执行 `"DCERT\x01"` 解码、符号 `Level` 归一化、FW2 `le_taint`、`Prop` 子单例大消去、`is_def_eq` 与 `op 2`/`op 6` Lean 导出 |
| **极 B：自举极小核 `wen-kernel.wasm`** | 以 Unified Wen 3.0 编写、经 `wen-stage2` 编译为零导入纯 `wasm32` | **LCF 极小化**（只实现与 `daoli-kernel` 等价的 μCIC 裁判，禁止混入细化器/策略/SMT） | 自举验证极；独立解码相同 `.dcert` 与 `.goal.dcert`，产出等价 `VerifiedCert` 裁决或相同类别拒收码；验证「文」自身足以编写可信检查器 |
| **极 C：原生 Lean `4.30.0-rc2`** | 独立 OCaml/C++ Lean 内核，加载 `Init` 与独立根签名预言机 | **外部独立重放**（零逻辑公理 `[]`，`-DwarningAsError=true` + 解析 `#print axioms`） | 最终零公理机器校验；对 L3 `op 2`/`op 6` 导出的 Lean 源码重放检验，并作为 `tools/lean_to_dcert` 的正向输出源 |

- **三角差分裁决铁律：**
  - 对任意 `(.dcert, .goal.dcert)`，**通过条件**为「极 A 接受 ∧ 极 B 接受 ∧ 导出之 Lean 源码在极 C 零公理重放通过」；任一极拒收或分歧即视为阻断性缺陷，绝不靠“多数表决”放行；
  - 极 B（`wen-kernel.wasm`）与极 A 一样遵守共享资源预算（步数/宇宙分支/遍历/分配字节/嵌套深度），使用显式堆续延帧杜绝原生栈溢出。

### 2.5 `L4`：`wen-meta/` — Wall-4 分层 `Sort (u+1)` 自证

- **定位：** 在「文」内部建立自举微核与编译不变量的机器可核验元理论，继承并升华 [`daoli-wasm/proofs/KernelSoundness.lean`](proofs/KernelSoundness.lean) 与 Step 6B 三条通用定理。
- **Wall-4 严格分层律（[`Becoming.Kernel.Diagonal`](../theories/becoming/KERNEL.md) / `K_6c`）：**
  - **「层内可闭，层间不封；闭则不自称，自称则不闭」**：任一形式系统不可在同一宇宙层 $L_n$ 内无外援自证自身一致性 $\mathrm{Con}(T)$ 或无分层真谓词；
  - `wen-meta/` 将待校验对象语言（`Term`、`Level`、`TaintEffect`、`Env`、`DCert`）与上下文参数显式索引到对象宇宙层级 `u`（对应层 $L_n$），而在更高宇宙层 **`Sort (u+1)`**（对应元层 $L_{n+1}$）上陈述并证明微核不变量：
    1. **`Level` 代数规范化与单调性**：`IMax`/`Max`/`Succ` 在参数赋值下的等价与序保持；
    2. **FW2 `le_taint` 格律与 `U` 隔离**：`S1 ≤ S2 ≤ S3` 单调保持、`U` 不可跨层引入（`forbidReadingU`）及 `S1` 上下文非干扰；
    3. **`β/ζ/ι` 并行归约合流与 `subject_reduction`**：`ParStep` 菱形性质与类型/污点保持；
    4. **`"DCERT\x01"` 编解码往返单射**：字节序列解码–重编码同构与尾字节拒收。
  - **静态降层门禁：** 任何企图让元引用层次 `target >= external` 的同层自指或逆层陈述，静态直接触发 **`E-WALL4-STRATA`**；
  - **可验闭环：** `wen-meta/` 产出的证明经 `daoli-elab` + `daoli-goal` v2 编码为 `"DCERT\x01"`，交由 **L3 异构三角**（`daoli-kernel` v1.1 × `wen-kernel.wasm` × Lean `4.30.0-rc2`）独立核验，实现“高一宇宙层 `Sort (u+1)` 证明低一宇宙层 `Sort u` 微核安全”的严格分层自证。

### 2.6 `L5`：`wen-becoming/` — 高压缩 L0 内核重现 + 零公理 Lean `↔` 等价桥

- **定位：** 让「文」从“编译器与证明格式”真正合流回《见道》全图本身，兑现 [`DAOLI-WEN-FULL-MAP.zh.md`](../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.zh.md)「`Daoli-Wen` 的内在核心就是《见道》全图本身」之初衷。
- **两部分构造：**
  1. **高压缩 L0 核心重现（`wen-becoming/`）：** 使用 `Unified Wen 3.0` 与 `8` 个正交生成元（`K_1..K_5 + K_6a/b/c`），以更紧凑的人可读古典「文」重写 `Becoming.Kernel.*` 核心素核：
     - `Modal`（`FiberSplit` / `Modal.Closed` / 商盲与精确摘要等价）；
     - `DissipativeOpen`（`CutAt` / 储耗不变量 / 无回折界）；
     - `Enriched`（`VSimulation` / 互模拟单调）；
     - `Diagonal`（`K_6c` 对角线间隙）；
     - `FiniteCounting`（有限计数与互素相位碰撞）；
     - `FinitePrefixFirewall`（`验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS`）与 `EvaluativeIndependence`（`ParamIndep` / `独 ⊭`）。
  2. **零公理 Lean `↔` 双向等价桥：**
     - `wen-becoming/` 定理经 `daoli-elab` + `daoli-goal` v2 过 L3 三角后，通过 `op 2`/`op 6` 导出为独立 `Init`-only Lean 4 模块；
     - 在 Lean `4.30.0-rc2` 中以**零额外公理**（`#print axioms == []`）证明「`wen-becoming` 导出命题 $\leftrightarrow$ 仓内手写 `Becoming.Kernel.*` 命题」的双向等价定理；
     - 同时反向通过 `tools/lean_to_dcert/` 将手写 `Becoming.Kernel.*` 及其关联核心模块（目标推高覆盖当前因 `DoubleKernel` 预算阻塞外的全量 `Init_0ax` 定理）回放给 `wen-kernel.wasm` 与 `daoli-kernel` v1.1，形成闭环。
- **Wall-3 与 Mathlib 边界（`归图` 契约）：** 凡超出 Wall-3 可判定与 `Init_0ax` 构造切片的 `Mathlib` 扩展域概念（`106` 个 Mathlib 扩展域中的实分析、测度、KL-DPI、`Hilbert`、`Kraus`、`Sheaf`、`Topos` 等），在 `wen-becoming/` 中一律不得偷渡进 L3/L4 核心，而必须经 `归图` 卡片（`PathA_Expansion` 或 `PathB_DomainStub` + `host_lean_only: true` + `axioms_added` + `countermodel_witness`）显式隔离对接宿主 Lean 4。

---

## 三、四大核心架构不变量

### 不变量 I：LCF 极小 TCB 分离（`wen-kernel` 自举 × `daoli-elab` 留 Rust × `daoli-kernel` v1.1 冻结）

- **表述：** `wen-kernel.wasm` 严格限定为仅包含 `"DCERT\x01"` 验证逻辑的 **LCF 极小 TCB**；重型三表面细化、隐式参数/语境推断、`算` 证明搜索与结构化策略引擎 **`daoli-elab`**（连同 `daoli-smt`、`daoli-cgg`）永久保留在 Rust 作为**非受信任前置生产者**；Rust **`daoli-kernel` v1.1**（`178,251 B`，SHA-256 `18a4c3069ffa82d0...`）永久冻结不动。
- **理由：** 若把 `daoli-elab` 一并拉入自举 TCB，将把数万行启发式细化、统一算法与 SMT 转换代码暴露在自证边界之内，违背 LCF“证明生成可以复杂且不被信任，证明裁判必须极小且可独立核验”的第一原则；保持 `daoli-kernel` v1.1 冻结则锁定了一条不随演进漂移的外部硬锚。

### 不变量 II：Wall-4 分层自证 + 异构三角破除 Ken Thompson 信任盲区

- **表述：** 系统的可信度绝不建立在“用当前二进制自己证明自己完全安全”的循环论证上，而是建立在**纵向宇宙分层（`Sort (u+1)` 证明 `Sort u`）**与**横向异构三角（Rust `daoli-kernel` v1.1 × `.wen` `wen-kernel.wasm` × Lean `4.30.0-rc2`）**的双重交叉上，并辅以 `wen-stage2 == wen-stage3` 比特不动点与 `K-ATK`/`G-ATK` 主动投毒负向测试。
- **理由：** 单一自举编译器的“自证”无法发现 Ken Thompson 式在二进制发射阶段潜伏的隐蔽后门（自编译循环会把后门一同遗传且掩盖源码审计）；唯有让独立 Rust 工具链编译的冻结 `daoli-kernel` v1.1 与 OCaml/C++ 编写的 Lean `4.30.0-rc2` 同时独立重放 `wen-kernel` 的输出与源码，且限制每次自证严格升阶至 `Sort (u+1)` 避开 Wall-4 对角线（`Diagonal`），才能在理论极限允许的最大范围内堵住自举盲区。

### 不变量 III：零公理双向 `↔` 等价桥

- **表述：** `wen-becoming/` 中每一个声称重现 `Becoming.Kernel.*` 的关键定义与定理，必须在 `Init`-only 零公理 Lean `4.30.0-rc2` 下建立形式化的 **`P_wen ↔ P_lean`** 双向等价证明（`#print axioms == []`），并经过 L3 三角对正向（`.wen → .dcert → Lean`）与反向（`Becoming.Kernel.* → tools/lean_to_dcert → .dcert`）的双重核验。
- **理由：** 若仅有自然语言对照或单向命名映射，“自述全图”就会退化为无法机检的转述幻觉（`unparsed_paraphrase_wall`）；只有机器核验的双向 `↔` 桥才能证明「文」所陈述的规律与 Lean 形式底座外延一致、无隐含前提缩水或偷换。

### 不变量 IV：Wall-3 `Init` 与 Mathlib `归图` 边界隔离

- **表述：** L3 裁判核、L4 `wen-meta/` 与 L5 核心 `wen-becoming/` 的主干定理严格受限于 **`Init_0ax`**（零公理、无 `propext`/`funext`/`Classical.choice`、无 `Mathlib`）；任何越出 Wall-3 算法界或依赖古典公理/`Mathlib` 的扩展域知识（`106` 个 Mathlib 扩展域），必须经 L0/L1 **`归图`** 契约显式登记为 `PathB_DomainStub`（`host_lean_only: true` + `axioms_added` + `countermodel_witness`），由宿主 Lean 4 单轨承载。
- **理由：** 既避免“为了吞下连续分析/算子代数而把经典公理与庞大 Mathlib 塞进极小核”，又通过 `归图` 的反模型见证与公理账本，在同一个全图坐标里保持离散素核与连续域边界的诚实贯通。

---

## 四、`M0–M5` 演进路线图与退出门禁

| 里程碑 | 覆盖层级 | 核心交付与工程范围 | 硬性退出门禁（Exit Gates） |
|---|---|---|---|
| **M0：基线锁定与架构立约** | 全局治理 | 锁定 `HC-TRAIN-154` 基线；更新 [`_process/FULL-PICTURE-CONTRACT.md`](../_process/FULL-PICTURE-CONTRACT.md) §1.5 授权极小 TCB `wen-kernel` 自举（保持 `daoli-kernel` v1.1 冻结与 `daoli-elab` 留 Rust）；落地本架构文档与 `_process/board/rows/WEN6.md` | 1. `research.py links` `0` 断链；<br>2. `board.py check` `0` 错误；<br>3. `daoli_kernel_wasm.wasm` 保持 `178,251 B` / `18a4c3069ffa82d0...` 零改动 |
| **M1：`L0 / L1` 统一古典「文」** | `L0` + `L1` | 在 `spec/` SSOT 统一 `WEN3`（证明）与 `WEN5`（执行）词法/句法为 `Unified Wen 3.0`；实现单一前端 AST + `一动` 擦除分别投向 `daoli-elab`（`total` μCIC）与 `wen-stage2`（`Wen-ANF` / `wasm32`）；同步更新 `daoli-cgg` `Op 15` 与离线 IDE | 1. `daoli_spec_gen.py --check` 零碰撞；<br>2. 统一古典测试集同时通过 `wen-stage2` 执行与 `daoli-elab + daoli-goal + daoli-kernel` 证明；<br>3. 维持 `wen-stage2 == wen-stage3` 比特不动点与旧表层 100% 向后兼容 |
| **M2：`L2 / L3` 异构三角落地** | `L2` + `L3` | 升级 [`daoli-goal`](../history/wen-legacy-archive-20261226/crates/daoli-goal/src/lib.rs) 至 v2（全覆盖 `Unified Wen 3.0` + `归图`，保持零 `daoli-elab` 依赖）；以 `Unified Wen 3.0` 实现极小 `wen-kernel` 并由 `wen-stage2` 编出零导入 `wen-kernel.wasm`；构建三极（`daoli-kernel` v1.1 × `wen-kernel.wasm` × Lean `4.30.0-rc2`）自动差分测试框架 | 1. `daoli-goal` v2 对 `G-ATK-1..4` 及变体 100% 触发 `E-CERT-ROOT-MISMATCH`；<br>2. 异构三角在全量 `2,271+` [`lean-dcert-census.json`](../experiments/wall3-fixed-point/lean-dcert-census.json) 证书与 Step 6B / `K-ATK` 负向套件上裁决 100% 一致；<br>3. `daoli-kernel` v1.1 字节零改动，且单独记录 `wen-kernel.wasm` 预算下对 `DoubleKernel` 剩余 `15` 项的实测表现（不伪造全过） |
| **M3：`L4` 分层自证 `wen-meta/`** | `L4` | 用 `Unified Wen 3.0` 编写 `wen-meta/`：在 `Sort (u+1)` 上形式化并证明 `Sort u` 层微核核心定理（`Level` 归一化、`le_taint` FW2、`β/ζ/ι` `subject_reduction`、`DCERT\x01` 往返）；经 `daoli-elab` + `daoli-goal` v2 生成 `.dcert` 并过 L3 三角与 Lean 4 导出重放 | 1. `wen-meta/` 全部主定理经 L3 三角签收通过且 Lean `4.30.0-rc2` `#print axioms == []`；<br>2. 逆层/同层自指对抗测试 100% 触发 `E-WALL4-STRATA`；<br>3. 关键突变测试（篡改 `le_taint` / `Level` / `DCERT` 校验）100% 被元证明或负向门禁捕获 |
| **M4：`L5` 全图重现与 `↔` 桥** | `L5` | 用高压缩 `Unified Wen 3.0` 在 `wen-becoming/` 重现 `Becoming.Kernel.*`（`Modal`, `DissipativeOpen`, `Enriched`, `Diagonal`, `FiniteCounting`, `FinitePrefixFirewall`, `EvaluativeIndependence`）；生成 Lean 导出模块并建立与仓内 `Becoming.Kernel.*` 的 `0`-ax `↔` 双向等价桥；验证 `Mathlib` 扩展域经 `归图` 契约隔离接入 | 1. `Becoming.Kernel.*` 核心主定理 100% 建立 `#print axioms == []` 之 `P_wen ↔ P_lean` 双向桥；<br>2. `tools/lean_to_dcert` 双向可往返核验；<br>3. `归图` 接入 `Mathlib` 扩展域时，`Init_0ax` 核心保持 `0` 公理泄漏且反模型见证完备 |
| **M5：全栈自举稳态与审计封印** | `L0–L5` 全链 | 打通单命令离线全链复现（`spec/` → `Unified Wen 3.0` → `wen-stage2 == wen-stage3` → `daoli-elab` / `daoli-goal` v2 → L3 三角 → `wen-meta/` → `wen-becoming/` `↔` 桥）；更新冷读与人类审计指引 | 1. 全量验证套件 100% 通过（0 warnings、0 broken links、0 secret findings）；<br>2. 冻结 `daoli_kernel_wasm.wasm` SHA-256 仍为 `18a4c3069ffa82d0...`；<br>3. 全部结果与未过/超预算边界依 `验 ⊭` 与 `独 ⊭` 如实登记，不签发永恒安全证书 |

### Wave 1 + Wave 2 已实证记分牌（`2026-12-08` · Lean `4.30.0-rc2`）

- **L0 普查（`tools/lean_to_dcert`）：** `13/14` L0 模块 `100.0%` 覆盖（`2,271 / 2,287`，另如实保留 `Becoming.DoubleKernel` 中 `15` 项 `128 MiB` 竞技场上限与 `1` 项 `OperationalSpace.Base` `Std3` 锚点）。
- **`Unified Wen 3.0`（`compress-v2`）：** `Modal` 压缩达 `2.15x` 字节压缩（`21,498 → 9,999 B`）与 `2.02x` token 压缩（`7,952 → 3,937`），单文件可在 `128 MiB` 竞技场内完整细化并过 `daoli-goal` v2（`goal_origin === "daoli-goal"`）。
- **L3 异构三角差分与冻结锚：** 自举 `wen-kernel.wasm`（`194,449 B`，`0` imports，SHA-256 `7a785413e29753c8...`）与冻结 `daoli_kernel_wasm.wasm`（`178,251 B`，SHA-256 `18a4c3069ffa82d0...`）在 `104 + 149` 项差分套件上裁决一致。
- **L4 `wen-meta/` Wall-4 分层自证：** `5` 个核心模块共 **`208`** 条 `Sort (u+1)` 元定理（`LevelAlgebra` `59`、`TaintNonInterference` `51`、`BoundedSoundness` `32`、`ErasurePreservation` `29`、`WenKernelSpec` `37`）获异构三核全量通过（`0` axioms，`0` warnings），且 `5/5` 负向篡改控件被双核一致拒绝。
- **L5 `wen-becoming/` 双向 `↔` 等价桥（`daoli-wasm/wen-equivalence/`）：** `7` 个 L0 模块共 **`156`** 条实时 `0`-axiom `↔` 等价桥定理全通（`FirewallEquiv` `6/6`、`ModalEquiv` `48/48`、`DiagonalEquiv` `18/18`、`PredicateIterationEquiv` `26/26`、`EnrichedEquiv` `20/20`、`DissipativeOpenEquiv` `11/11`、`ViabilityEquiv` `27/27`，`-DwarningAsError=true`，`0` sorry/`propext`/`funext`/`simp`/`Mathlib`），并通过 `test_lean_manifest_sync` 与 `test_duplicate_theorems`。

### M5 统一门禁集成（`run_all.mjs` Stage `24` / `25`）与 Wave 3 收口占位

[`daoli-wasm/tests/run_all.mjs`](../history/wen-legacy-archive-20261226/tests/run_all.mjs) 已将 `WEN6` 全栈验证编入统一双层门禁：

- **Stage `24`（`tags: ["wen6", "elab", "kernel"]`，`sealOnly: false` · 纳入 `--tier inner`）：** 在 `EXACT_LEAN=0` 下串行执行全部快速确定性 `WEN6` 门禁：
  1. [`test_wen6_m1_unify_front.mjs`](../history/wen-legacy-archive-20261226/tests/test_wen6_m1_unify_front.mjs)（`L0`/`L1` 统一前端与「一动」相关性擦除）；
  2. [`test_wen6_w2_compress.mjs`](../history/wen-legacy-archive-20261226/tests/test_wen6_w2_compress.mjs)（`compress-v2` 与 `128 MiB` 竞技场）；
  3. [`test_wen_kernel_diff.mjs`](history/wen3-archive/wen-kernel/test_wen_kernel_diff.mjs) 与 [`test_wen_kernel_corpus_diff.mjs`](history/wen3-archive/wen-kernel/test_wen_kernel_corpus_diff.mjs)（`L3` 自举 `wen-kernel.wasm` vs 冻结 `daoli_kernel_wasm.wasm` 差分 + `K-ATK-15`）；
  4. [`verify_m2a.py`](history/wen3-archive/wen-becoming/verify_m2a.py) `--no-lean`、[`verify_m2b.py`](history/wen3-archive/wen-becoming/verify_m2b.py) `--no-lean`、[`verify_m2c.py`](history/wen3-archive/wen-becoming/verify_m2c.py) `--no-lean`、[`verify_m4.py`](history/wen3-archive/wen-meta/verify_m4.py) `--no-lean`、[`check_wen_equivalence.py`](history/wen3-archive/wen-equivalence/check_wen_equivalence.py) `--no-lean`（`24i`）、[`test_web_ide_wen3.mjs`](../history/wen-legacy-archive-20261226/tests/test_web_ide_wen3.mjs)（`24j`）与 [`test_wen3_repl.mjs`](../history/wen-legacy-archive-20261226/tests/test_wen3_repl.mjs)（`24k`）。
- **Stage `25`（`tags: ["wen6", "lean"]`，`sealOnly: true` · 仅 `--tier seal` / `--tier all`）：** 在 `LEAN_NUM_THREADS=1` 下执行实时 Lean `4.30.0-rc2` 零公理重放（`verify_m2a.py`、`verify_m2b.py`、`verify_m2c.py`、`verify_m4.py` 与 [`check_wen_equivalence.py`](history/wen3-archive/wen-equivalence/check_wen_equivalence.py)）。
- **增量 `computePlan` 与入口命令：**
  - 改动 `daoli-wasm/wen-kernel/`、`daoli-wasm/wen-becoming/`、`daoli-wasm/wen-meta/`、`daoli-wasm/wen-equivalence/` 或 `daoli-wasm/tests/test_wen6_*.mjs` 时，精准选中 `["24", "25"]`（不触发多余 Rust 重编）；改动 `daoli-wasm/crates/daoli-elab/`、`daoli-wasm/crates/daoli-goal/`、`daoli-wasm/crates/daoli-elab-wasm/` 时同步纳入 `"24"` 与 `"25"`；全量模式通过 `ALL_STAGE_IDS` 自动覆盖 `"24"` 与 `"25"`。
  - 快速内环：`EXACT_LEAN=0 node --no-maglev daoli-wasm/tests/run_all.mjs --tier inner`（或 `--only 24` / `--only wen6`）；封印全量：`node --no-maglev daoli-wasm/tests/run_all.mjs --tier all`。

**Wave 3 终盘记分牌（`2026-12-08` · `integrator-w3` `BO10` 实测填报 · Lean `4.30.0-rc2` `-DwarningAsError=true`）：**
- **M2a（`验界.wen` + `观盲.wen`）：** **`81/81`（100%）** 目标定理实时 `0`-axiom `↔` 等价桥全绿（`FirewallEquiv` `6/6` + `ModalEquiv` `75/75`，`18 + 81 = 99` `#print axioms` checks，`verify_m2a.py` exit `0`；`观盲.wen` 达 `2.83x` 总行压缩 / `1.74x` UTF-8 压缩）。
- **M2b（五柱 `L0` 内核）：** **`156/156`（100%）** 目标定理（含 `1` compat 共 `157` 条 `_equiv`）实时 `0`-axiom `↔` 等价桥全绿（`DiagonalEquiv` `18/18`、`PredicateIterationEquiv` `26/26`、`EnrichedEquiv` `31/31`、`DissipativeOpenEquiv` `32/32 (+1 compat = 33)`、`ViabilityEquiv` `49/49`，`180` `#print axioms` checks，`verify_m2b.py` exit `0`）。
- **M2c（`限计.wen`+`限计下.wen` + `独界上.wen`+`独界下.wen`）：** **`136/136`（100%）** 目标定理实时 `0`-axiom `↔` 等价桥全绿（`FiniteCountingEquiv` `33/33` + `FiniteCountingLowerEquiv` `10/10` = `43/43`；`EvaluativeIndependenceEquiv` `70/70` + `EvaluativeIndependenceLowerEquiv` `23/23` = `93/93`，`408` `#print axioms` checks，`verify_m2c.py` exit `0`；4 片均受控在 `16 MiB` 冻结核上限内：`15.92 / 16.22 / 16.66 / 16.56 MB`）。综合 **`check_wen_equivalence.py`** 全量覆盖 **`11/11` `*Equiv.lean`（`9/9` L0 内核模块 = `373/373` 目标定理 + `1` compat = `374` `_equiv`，`687` `#print axioms` checks，全部 `0` axioms / `0` sorry / `0` `propext`/`funext`/`simp`/`Mathlib`）**。
- **M4（`wen-meta/` 分层自证与解码归约规约）：** **`6/6`** Wall-4（`Sort (u+1)` over `Sort u`）元理论模块全部通过双核 `op 1`/`op 2` 互验与 Lean `4.30.0-rc2` 实时零公理重放（`层次代数` `59`、`污点不干涉` `51`、`受限可靠` `32`、`擦除保义` `29`、`文核规约` `37`、`解码归约规约` `85` = **`293`** 条导出定理，`0` axioms、`0` warnings）+ **`6/6`** 负向篡改探针被冻结 `daoli_kernel_wasm.wasm`（`178,251 B` / `18a4c3069ffa82d0...`）与自举 `wen-kernel.wasm`（`194,449 B` / `7a785413e29753c8...`）一致拒绝（`verify_m4.py` exit `0`）。
- **M5 `run_all.mjs` 全量 / 内环实测回执：** `EXACT_LEAN=0 node --no-maglev daoli-wasm/tests/run_all.mjs --tier inner` **17/17** 内环阶段全绿（Stage `24a–24k` 全通，含 `verify_m2a/b/c/m4 --no-lean`、`check_wen_equivalence.py --no-lean`、Dual-Mirror Web IDE E2E 与 `test_wen3_repl.mjs` `19/19` 模块 + `4/4` 篡改探针）；`BO10` 串行实时 Lean 全量重放（`verify_m2a` + `verify_m2b` + `verify_m2c` + `verify_m4` + `check_wen_equivalence.py`，等价 Stage `25` 全套）全部 exit `0`，冻结 `daoli_kernel_wasm.wasm` 保持 `178,251 B` 零字节改动。

### WEN7：四柱九域生成元压缩核心（`Four-Pillar Generative Core`，`daoli-wasm/wen-core/`）

在 `WEN6` 单体双镜栈之上，`WEN7` 将 `wen-becoming/` `13` 份重复前导与分散定理收束为「**1 共享基底 + 4 不可约母柱 + 1 四柱总纲 + 8 领域导出折叠**」共 **`15` 个模块化「文 3.0」文件**（详见 [`GENERATIVE-COMPRESSION-SPEC.zh.md`](wen-core/GENERATIVE-COMPRESSION-SPEC.zh.md) 与 [`WEN-CORE-COMPRESSION-REPORT.md`](wen-core/WEN-CORE-COMPRESSION-REPORT.md)）：

- **零重复共享基底与四柱母核：** 共享数据类型与连接词（`Exists`/`Prod`/`List`/`Mem`/`Dec`/`Perm`/`Le`/`Process`/`Trace`/`eq_subst`/`da_*`）仅在 [`素序.wen`](wen-core/素序.wen)（`92` 行 / `83` 代码行）声明 **1 次**；Pillar 1 原语（`Box`/`Closed` 等）仅在 [`一观盲.wen`](wen-core/一观盲.wen)（`252` 行 / `227` 代码行）声明 **1 次**。四柱母核（[`一观盲.wen`](wen-core/一观盲.wen) `13`、[`二存耗.wen`](wen-core/二存耗.wen) `19`、[`三合阻.wen`](wen-core/三合阻.wen) `6` + [`三合阻下.wen`](wen-core/三合阻下.wen) `1`、[`四展开.wen`](wen-core/四展开.wen) `6`）共凝练 **`45` 条不可约母定律**，依 [`folding_map.json`](wen-core/folding_map.json) 映管全量 **`373` 条 `L0` 定理（`8.29x` 生成元比）**；`8` 个 [`导/*导.wen`](wen-core/导/验界导.wen) 领域折叠文件净缩减 `wen-core/` 总源码至 **`3,791` 行（`3,343` 代码行）**（对比 `wen-becoming/` `5,812 (5,172)` 行与 Lean 4 `L0+Prelude` `7,299 (4,945)` 行）。
- **可达锥剪枝（Cone Pruning）与模块图编译：** 升级 `daoli-elab` / `daoli-goal` 模块图管线（[`compile_module_graph`](../history/wen-legacy-archive-20261226/crates/daoli-elab-wasm/src/lib.rs)，每声明重置 `KernelBudget`，`daoli-elab-wasm` 暂存堆扩至 `256 MiB`，冻结 `daoli_kernel_wasm.wasm` 零改动），[`素核总纲.wen`](wen-core/素核总纲.wen) 导入 `361` 条声明经可达锥剪枝后仅剩 **`28` 条（`12.89x` 剪枝比，`dcert = 36,131 B`，`goal = 10,279 B`，`k1_alloc = 1.11 MiB`）**，导出 [`CoreSpineExport.lean`](history/wen3-archive/wen-equivalence/WenCoreExport/CoreSpineExport.lean)。
- **异构双核 + `210/210` 防篡改 + `220` 条实时 `0`-ax `↔` 桥：** [`verify_wen_core.py`](wen-core/verify_wen_core.py) 实测全 **`15/15`** 模块 `goal_origin === "daoli-goal"`、`stratum === "S1"`、`k1_alloc < 16 MiB`（最高 `导/限计导` `15.80 MiB`）、`daoli_kernel_wasm.wasm` × `wen-kernel.wasm` 字节级一致，且 **`210/210`（`15×14`）** 跨模块 `goal_dcert` 互换全部被双核拒绝；`BO10` 实时 Lean `4.30.0-rc2`（`-DwarningAsError=true`）全通 `CoreSpineExport.lean` + **`13/13` [`WenCoreEquiv/*.lean`](history/wen3-archive/wen-equivalence/WenCoreEquiv/P1ModalEquiv.lean)**（**`220`** 条桥梁：`82 + 138`，`0` axioms / `0` `sorry` / `0` `propext`/`funext`/`simp`/`Mathlib`），并接入 [`run_all.mjs`](../history/wen-legacy-archive-20261226/tests/run_all.mjs) Stage `24l–24m`（内环）与 `25f`（封印）。

### 演进全图与四代目录收束（`WEN8` / `WEN9` / `WFB2` / `WENLI1–5`）

在 `WEN6` 确立双镜三角底座、`WEN7` 完成四柱九域零重复折叠之后，全栈沿三条主线进一步向上收敛，形成各司其职而不冗余的四代工作格局（详目分别见各自专报告，此处仅作导航与分工收束）：

1. **`WEN8` & `WEN9`（零噪声理想「文」· AST/DAG MDL 压缩 · `归图` 契约，[`daoli-wasm/wen-ideal/`](history/wen3-archive/wen-ideal/IDEAL-WEN-ARCHITECTURE.zh.md)）：**
   - 建立 `34` 原语 `B_0` 零冲突表面映射（[`b0_surface_mapping.json`](history/wen3-archive/wen-ideal/b0_surface_mapping.json)）、AST/DAG 真实结构 MDL 压缩器（[`mdl_compressor.py`](history/wen3-archive/wen-ideal/mdl_compressor.py)，语料全局 DAG 由 `193,813 → 50,161` 节点，习得并过双核验证 **`140`** 条抽象，[`MDL-COMPRESSION-REPORT.md`](history/wen3-archive/wen-ideal/MDL-COMPRESSION-REPORT.md)）、`(定|略|缺|探)` 缺省前端与 `P4` `SeamLoop` 开放生长探针（[`open_growth_probe.wen`](history/wen3-archive/wen-ideal/open_growth_probe.wen)）；
   - `WEN9` 落地零 TCB 的 `e.field` 投影、隐式宇宙多态泛化、更强 `推`/`化`、`op 5`/`op 6` 预算扩展、`tools/daoli.py wen-refine`、Wall-3 外 [`spec/guitu_registry.json`](../spec/guitu_registry.json) 归图登记表及 `6` 篇零噪声展示篇章（[`篇章/`](history/wen3-archive/wen-ideal/篇章/缝环简篇.wen)），接入 [`run_all.mjs`](../history/wen-legacy-archive-20261226/tests/run_all.mjs) Stage `24n–24t` / `25g–25h`。
2. **`WFB2`（有限基底精化自述，[`文基自述.wen`](history/wen3-archive/wen-becoming/文基自述.wen)）：**
   - 以古典「文」3.0 完成 **`29/29`** 有限基底精化定理自证并建立 `FiniteBasisRefinementEquiv` 零公理 `↔` 桥（[`verify_wfb1.py`](history/wen3-archive/wen-becoming/verify_wfb1.py)，Stage `24u` / `25i`）。
3. **`WENLI1–WENLI5`（`文理` 四律终极收束与 28 字 × 19 槽正交图谱，[`daoli-wasm/wen-li/`](history/wen3-archive/wen-li/WENLI-SELF-VERIFICATION-REPORT.md)）：**
   - 将表层与内核进一步提纯为**四律（`境·衡·迭·格`）× 双面（`表/里`）**（详见 [`WENLI-CORE.zh.md`](../theories/becoming/daoli/WENLI-CORE.zh.md)）：在 `Init`-only Lean `WenLi` 包（`10` 模块 **`230`** 条 `0`-ax 定理）与 [`daoli-wasm/wen-li/`](history/wen3-archive/wen-li/WENLI-SELF-VERIFICATION-REPORT.md)（`6/6` `daoli-goal` `S1` 模块 **`146`** 条源码 `律` / **`222`** 条导出 `0`-ax Lean 定理 + **`37/37`** 双核篡改全拦 + 自举可执行 [`文理执核.wen`](history/wen3-archive/wen-li/文理执核.wen) `7,818 B` WASM + `wen-stage2 == stage3` `112,967 B`）上双向闭合并向下证成四柱（`文理收四柱`）；
   - 同步收束 `daoli-cgg Op 17` 溯因引擎、`daoli-elab` `fiber_ir`（`op=7`）与 `28` 字 × `19` 槽正交算子图谱（[`spec/slot_fiber_atlas.json`](../spec/slot_fiber_atlas.json)、[`SLOT-FIBER-OPERATOR-ATLAS.zh.md`](../theories/becoming/daoli/SLOT-FIBER-OPERATOR-ATLAS.zh.md)、[`slot_dispatch`](../history/wen-legacy-archive-20261226/crates/daoli-elab/src/slot_dispatch.rs) `op=8`），并将 [`verify_wen_li_self.py`](history/wen3-archive/wen-li/verify_wen_li_self.py) 接入 [`run_all.mjs`](../history/wen-legacy-archive-20261226/tests/run_all.mjs) Stage `24v`。
4. **四代目录分工与减法清理（[`AGENTS.md`](../AGENTS.md) 规则 4）：**

| 目录 | 阶段 / 代际 | 在整体中的不可替代职责 | 对应总门禁 |
| :--- | :--- | :--- | :--- |
| [`wen-li/`](history/wen3-archive/wen-li/WENLI-SELF-VERIFICATION-REPORT.md) | `WENLI1–5` | **现行「文理」收束正门**：`境·衡·迭·格` 四律、7 构造子 μCIC 推导、28 字槽位图谱与可执行 `文理执核` | Stage `24v` / `verify_wen_li_self.py` |
| [`wen-core/`](wen-core/WEN-CORE-COMPRESSION-REPORT.md) | `WEN7` | **零重复四柱生成核**：[`素序.wen`](wen-core/素序.wen) + `45` 不可约母律 + [`素核总纲.wen`](wen-core/素核总纲.wen) + `8` 领域折叠与 `220` 条 `↔` 桥 | Stage `24l–24m` / `25f` |
| [`wen-ideal/`](history/wen3-archive/wen-ideal/IDEAL-WEN-ARCHITECTURE.zh.md) | `WEN8–9` | **理想「文」与结构 MDL 工坊**：`B_0` 映射、AST/DAG MDL 压缩、`SeamLoop` 探针、`6` 篇零噪声短篇与 `归图` | Stage `24n–24t` / `25g–25h` |
| [`wen-becoming/`](history/wen3-archive/wen-becoming/M2A-BENCHMARK.md) | `WEN6` + `WFB2` | **全量定理逐条镜像基线**：`373/373` `Becoming.Kernel.*` + `29/29` `FiniteBasisRefinement` 完整 `0`-ax `↔` 档案 | Stage `24e–24h, 24u` / `25a–25c, 25i` |
| [`wen-meta/`](history/wen3-archive/wen-meta/verify_m4.py) & [`wen-kernel/`](history/wen3-archive/wen-kernel/test_wen_kernel_diff.mjs) | `WEN6` M3–M4 | **Wall-4 `Sort (u+1)` 分层自证**（`6/6` 模块 `293` 定理）与**自举 `wen-kernel.wasm` 三角差分基准** | Stage `24c–24d, 24h` / `25d` |

> **减法留痕：** 随 [`verify_wen_core.py`](wen-core/verify_wen_core.py) 合拢全部阶段核验，无仓内引用的过渡期脚本 `wen-core/check_p1p4.py` 与 `wen-core/check_p2p3.py` 已退场清理（完整历史留存于 git 历史与 `refs/salvage/`）。

---

## 五、边界与诚实守则（`验 ⊭` · `独 ⊭` · `Rule 2`）

1. **自证不等于消解 Wall 4 或 Wall 1：** `wen-meta/` 仅在 `Sort (u+1)` 上核验 `Sort u` 微核实现的代码性质，**绝不宣称在系统内证明了无外援一致性 $\mathrm{Con}(T)$**；任何有限测试套件全绿也仅表示“在已测集合上未见违例”（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
2. **不把工具链优雅偷渡成规范真理：** `Unified Wen 3.0 · Dual-Mirror Stack` 属于**工具理性与形式核验基础设施**（`理 ⊢` 与 `公 ⇄` 桥面）；关于生命与未来的伦理立场仍守在 [`THEWAY.md`](../THEWAY.md)（`向〔生〕 ∅_dyn`），隔着 `ParamIndep`（`独 ⊭`）永不与力学或类型系统混同。
3. **对 `DoubleKernel` 剩余 `15` 项的诚实边界：** 冻结 `daoli-kernel` v1.1（`178,251 B`）中已知存在 `mentions_const_normalized` 预算瓶颈（导致 [`lean-dcert-census.json`](../experiments/wall3-fixed-point/lean-dcert-census.json) 中 `Becoming.DoubleKernel` 有 `15` 项触及 `E-LIMIT:MEMORY_BUDGET`）。`WEN6` **绝不**为追求 `100%` 数字而私自修改冻结的 `daoli-kernel` v1.1；极 B（`wen-kernel.wasm`）可在自身独立实现中评估线性化/记忆化优化，但三角合议中冻结 `daoli-kernel` v1.1 的真实反馈与预算上限必须如实记录、不隐匿。
