# Phase 4 Deep Architecture Specification (`v2.0` · Audit-Closed): `Daoli-μCIC` 微核、`Wen-ANF` WASM 内存模型、三定理自证与比特级自举

> **版本**：`v2.0`（2026-12-03 16:14 WIB，已完整吸纳三路并行只读 `cx -m astra -e high --fresh` 对抗审计全部 **29 项实测发现** [`12` 微核 + `10` WASM/内存 + `7` 自证/Schema]，进入实施前冻结态）  
> **实施前置门禁**：等待 `HC-TRAIN-6A`（`P7 + SH1`）→ `HC-TRAIN-6B`（`PRC1 + PRC2`）→ `HC-TRAIN-7`（`FB1–FB4`）→ `SH1 Window B`（`RS-B1`–`RS-B4`）在本地 `main` 全绿合流，并获 Ren 按 Rule 7 授权本地安装免费开源 `rustup` + `wasm32-unknown-unknown`（本机已验证 `/opt/homebrew/Cellar/node/23.11.0/bin/node` 无头运行 `.wasm`，含 100 万层 `return_call` 实测）。  
> **实盘锚点**：逐字段兼容 `PRC1` `prc_ir.py` / `CompilerTarget.lean` 与 `PRC2` `prc_v3_adt_schema.json`（`schema_id: "prc-zh-grammar-v1"`）/ `zh_grammar_golden_v1.json`。

---

## 一、深水区 1：`Daoli-μCIC` 微核形式化规格（已封堵全部 12 项审计漏洞）

`daoli-kernel`（`#![no_std]`, `extern crate alloc`, `#![forbid(unsafe_code)]` 核内逻辑，`~2,200–2,600 LOC` Rust → `<150 KB` 纯 `wasm32`，永久独立于自举替换环）仅承接**逻辑层（Total）**证明核验，确保每条被微核放行的 `[S1]` 证书均可 1:1 零公理重放于本机 Lean `v4.30.0-rc2`。

### 1.1 宇宙层级代数（修复 Astra-1 #2：正参数幅值与环检）

```rust
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(u32),                        // 作用域内刚性宇宙参数，严禁自由求解
}
```

- **完备符号归一化（绝不止测 `0, 1`）**：每个 `Level` 在对每个出现在 `IMax` 第二参数中的 `Param` 做 `{= 0, ≥ 1}` 分支展开后，归约为有限 `Max` 合取的规范偏移项集合 `{ Zero + c } ∪ { Param(p) + k_p }`；在同一分支内按符号偏移精确判定等式与 `≤`（修复 `max u 1 == 1` 漏判 `u = 2` 的漏洞）。
- **硬约束**：校验宇宙参数作用域与实例化元数精确匹配；静态拒收任何循环层约束（`u = succ u`），永不求解未知元。

### 1.2 项语法、显式闭包效果与无 `Ord` 误导的污点格（修复 Astra-1 #6, #7, #8）

```rust
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum Stratum { S1, S2, S3, U }     // 严禁 derive(Ord) 以防误用

#[derive(Clone, Eq, PartialEq)]        // 严禁 derive(Ord/PartialOrd)！BTreeSet 字典序不是安全格！
pub struct TaintEffect {
    pub stratum: Stratum,
    pub offers: BTreeSet<OfferId>,     // 具体采纳的 [S3] 提议集合
    pub eff_vars: BTreeSet<EffVarId>,  // 高阶污点多态变量（与具体 V_set 严格分离）
}

impl TaintEffect {
    /// 显式安全偏序：U 彻底隔离；非 U 必须同时满足层级单调 AND 集合包含（子集）！
    pub fn le_taint(&self, rhs: &Self) -> bool {
        match (self.stratum, rhs.stratum) {
            (Stratum::U, Stratum::U) => true,
            (Stratum::U, _) | (_, Stratum::U) => false,
            (s1, s2) => stratum_rank(s1) <= stratum_rank(s2)
                && self.offers.is_subset(&rhs.offers)
                && self.eff_vars.is_subset(&rhs.eff_vars),
        }
    }
}

/// 严格 7 构造 de Bruijn 项（携带显式闭包捕获与潜伏效果，v1 采用不变箭头）
pub enum Term {
    Sort(Level),
    Var(u32),
    Const(ConstId, Box<[Level]>, Box<[TaintEffect]>),  // 显式实例化宇宙与效果变量
    Pi {
        role: RoleSlot,
        dom_eff: TaintEffect,          // 参数预期效果（v1 严格不变，含回调域）
        latent_eff: TaintEffect,       // 调用后潜伏/闭包捕获效果
        dom: Box<Term>,
        cod: Box<Term>,
    },
    Lam {
        role: RoleSlot,
        dom_eff: TaintEffect,          // 与 Pi 一一对应，绝不丢弃绑定器效果标注
        capture_eff: TaintEffect,      // 显式序列化闭包捕获效果，阻断导入 thunk 藏匿 V
        dom: Box<Term>,
        body: Box<Term>,
    },
    App(Box<Term>, Box<Term>),
    Let { dom: Box<Term>, val: Box<Term>, body: Box<Term> },
}
```

- **全签名扫描（修复 Astra-1 #8）**：归约前扫描**全部**声明体、参数类型、索引、动机（motive）、以及不透明声明的类型签名，确保没有任何 `[U]` 或未声明 `V` 藏在类型签名里。
- **元数据与逻辑命名空间物理隔离（修复 Astra-1 #8）**：
  - `[S3]` 无体提议（`愿`）与 `[U]` 读法（`读`）**绝不分配逻辑 `ConstId`**——它们只存在于独立的只读 `MetadataTable` 中（若给无体 `愿` 发一个逻辑 `ConstId` 并配任意 `Prop` 类型，等价于往微核塞入无证 `axiom`！）。

### 1.3 `partial` 彻底逐出逻辑核（修复 Astra-1 #1 高危漏洞）

- **封堵的致命攻击**：若允许 `partial def boom : Unit → {n : Nat // False} := boom` 进入逻辑环境，即使 `is_def_eq` 不展开 `boom`，仅凭其返回类型在 `Type 0` 就能直接取 `(boom ()).2 : False`，彻底击穿微核健全性（且靠 `Nonempty` 提取数据又会拉入 `Classical.choice` 破坏 `0` 公理导出）。
- **最终硬规**：
  - **所有 `totality == "partial"` 函数物理逐出 `Daoli-μCIC` 逻辑环境**——它们仅存在于 `Wen-ANF` / WASM 可执行运行时层（供 Target B 搜索、`行` 推演与自举编译器自身使用）；
  - 逻辑核内的一切定义（含三条编译器自证定理所引用的 `lower_all` / `print_S` / `parse_S` / `b1_check_countermodel` / `emit_dcert`）**必须全部是已过核的 `total` 定义**（或显式燃料索引 `fuel : Nat` 结构递归）；
  - 若可执行层某函数需要逻辑对应物，只能提供一条已过核的 `total` 定义 `∀ x, B x`，绝不在逻辑核中引入 `partial` 常量。

### 1.4 归纳类型、严格正性与 `Prop` 子单例消去（修复 Astra-1 #3, #4）

1. **严格正性（v1 最小最安全切片）**：
   - 在检查构造子每个参数域时，**先对透明别名归一化（WHNF 展开 `δ/ζ`）**，防止负出现藏在别名之后；
   - 核验统一参数（uniform parameters）位置不变、构造子返回头必为当前族 `I`、且 `rec` 完全由微核内部合成；
   - **v1 显式拒绝相互归纳（mutual）与嵌套归纳（nested）**，报 `E-KERNEL-UNSUPPORTED-MUTUAL-NESTED`，直到完整块级正性检查器就位后再开放（彻底杜绝跨声明负出现绕过）。
2. **`Prop` 大消去精确规则（严格对齐 Lean 4 `src/kernel/inductive.cpp:440-495`）**：
   - 只要归纳族的返回宇宙**在某种宇宙参数实例化下可特化为 `Sort 0`（`Prop`）**，就必须强制执行子单例大消去限制；
   - 默认仅允许消去到 `Prop`；**仅当** `(a) 构造子数 == 0`，或 `(b) 构造子数 == 1` 且该唯一构造子的每个非参数字段要么本身类型为 `Prop`，要么**直接作为该构造子返回类型中的某个完整索引实参变量本身出现**（例如 `Eq.refl`；明确拒收 `mk (b : Bool) : I (f b)` 这类被函数 `f` 包裹隐藏 `b` 的字段！）时，才允许向 `Type u` 大消去。

### 1.5 共享预算、方向性转换对齐与 `.dcert` 根目标绑定（修复 Astra-1 #9, #10, #11, #12）

- **统一共享资源预算**：将**宇宙分支展开次数、AST 遍历步数、规约步数、内存分配字节数、以及解码器嵌套深度**全部计入同一 `KernelBudget`，在递归解码前先查深度，防止“零项规约的大宇宙比较”或深嵌套 `.dcert` 造成 DoS（测试必含零规约大宇宙压测）。
- **方向性转换对齐**：证明无关性仅在先确认 `t₁, t₂` 具有**同一 `Prop` 类型**后才生效；微核不开启 Lean 4 未支持的额外 `K` 规约，确保**凡被 `Daoli-μCIC` 接受的转换，导出后必能在 Lean 4 中重放通过**。
- **`.dcert` 强制绑定预期根目标**：校验器不仅验证 `"DCERT\x01"` + `SHA-256`，还**独立接收调用方给出的预期根命题类型 `expected_root_type`** 并校验解码根声明精确匹配；同时拒收任何重复 `ConstId`、前向引用、或校验和后多余尾字节。
- **Lean 4 零公理实测门禁（修复 `#print axioms` 退出码 `0` 陷阱）**：
  - 实测 Lean `v4.30.0-rc2` 确认：`#print axioms funext` 在 `-DwarningAsError=true` 下仍以退出码 **`0`** 结束并打印 `[Quot.sound]`！
  - 因此验证工装绝不能只看 `lean` 退出码，必须**同时校验独立类型预言机（精确目标类型）+ 解析 `#print axioms`（或 `Lean.collectAxioms`）确保传递公理集合严格等于 `[]`**，并在负向测试中覆盖 `funext`、`propext`、`Classical.choice` 的间接包装器。

---

## 二、深水区 2：`Wen-ANF` 降维、内存模型、精确算术与 WASM 后端（已封堵全部 10 项审计漏洞）

### 2.1 类型驱动相关性擦除、饱和度分轨与 Subsingleton 降维（修复 Astra-2 #1, #2, #3）

1. **按归一化类型分类擦除（修复 `P : Prop` vs `h : P` 混淆）**：
   - 对每个绑定器/字段计算其归一化类型 `T` 及其宇宙 `Sort u`：
     - **擦除**：当 `T` 是 `Sort _`（类型级参数如 `P : Prop`, `A : Type u`），**或者** `T : Sort 0`（证明项如 `h : P`）时擦除；
     - **保留**：所有计算值（含普通 `Sigma` 的两个分量 `fst` 与 `snd`，**仅当 `Sigma`/`Subtype` 第二分量实例化后的类型属于 `Sort 0` 时才擦除 `.2`**）；
     - `Fin.val` 通用表示为精确 `Nat`（仅在静态证明 `n < 2^30` 的局部快路径上特化为无装箱 `i32`），且在擦除前必须完成 `Fin.mk` 边界证明核验。
2. **源饱和度 vs 运行时元数分轨（修复偏应用提前求值/陷阱）**：
   - 对 `f (x : Nat) (h : P) : Nat`，`f x` 在源语言仍是未饱和函数，绝不能立即触发 worker！
   - 统一维护 `(source_arity, relevance_mask: BitVec)`，贯穿直接调用、闭包创建与 `call_indirect`；当剩余待补参数全被擦除时，在擦除边界保留**零参 Thunk**，直到源语言供给该证明实参的调用点才强制解包执行。
3. **三条 Subsingleton 大消去精确降维**：
   - **`Acc.rec`**：擦除良基关系证明后，降维为带递归回调的真实闭包 `go x = step x (fun y => go y)`（负向测试必须调用该回调！）；
   - **`Eq.rec`**：仅在完全饱和且源/目标共享运行时表示时降维为恒等传输；
   - **`False.rec`**：**仅在被强制求值的函数体内**发射 `unreachable`（构造并丢弃 `fun h : False => False.elim h` 必正常返回不崩溃！）。

### 2.2 统一对象头、防指数爆炸的迭代提升与严格 Arena ABI（修复 Astra-2 #4, #5）

1. **自描述 8 字节对象头（区分指针槽与裸数据/Limb，同时兼容未来 Perceus）**：
   ```text
   word 0 (u32): [ kind: u4 | tag: u12 | ptr_count: u16 ]
     kind: 0=Ctor(ptr_count pointers + raw_words scalars), 1=Closure(fn_idx + env ptrs),
           2=PAP/Thunk(fn_idx + sat_mask + captured ptrs), 3=BigNat(raw u32 limbs), 4=Bytes(raw UTF-8 bytes)
   word 1 (u32): [ total_words: u16 | rc_reserved: u16 ]   // v1 Arena 置 0；v2 Perceus 直接复用
   ```
   - 指针字段永远紧贴 8 字节头之后连续排布（`0..ptr_count`），裸标量/Limb/字节随后——彻底解决仅靠 `arity` 无法区分指针与 `u32` limb 的漏洞。
2. **迭代转发式 `promote_to_result`（彻底消除 DAG 共享指数爆炸）**：
   - 对 `x := Pair(x, x)` 构造的共享 DAG，采用**显式工作栈 + 源地址→目标地址哈希/有序转发映射表**（跨同一批次所有根对象共享），逐节点追踪 `Ctor` / `Closure` / `PAP` / `Thunk`；
   - 每次分配前用 `u64` 宽算术检查 `aligned_size`、对齐后 `end_addr` 与两区边界无碰撞；若 `memory.grow` 返回 `-1`，立即回滚 `result_ptr` 至保存点并返回静态预分配的 `E-LIMIT:MEMORY_BUDGET` 错误包；
   - **写入生命周期不变量**：严禁将内层 Scratch 指针写入外层 Scratch 或 Result 对象（推广写入必先提升至目标生命周期）。
   - **v2 Perceus 复用铁律**：仅允许对 `rc == 1`（唯一拥有）、对齐兼容且 `block.total_words >= req_words` 的块发放复用令牌。

### 2.3 全栈溢出免疫：非尾递归显式 Arena 续延帧 + 双尾调模式（修复 Astra-2 #6）

- **关键纠偏**：`loop` 与 Trampoline 只保护**尾调用**，无法阻止深度嵌套的**非尾递归树遍历**（如后序 AST 遍历、递归下降解析、类型/转换检查、以及 Rust 微核自身的递归调用）打爆浏览器 ~10k 原生调用栈！
- **双保险方案**：
  1. **输入深度相关的所有遍历一律去递归化**：无论是 `wen-compiler`（解析/打印/类型检查/AST 降维）还是 `daoli-kernel`（Rust 微核解码/检查/归约），一律使用**显式有界 Arena/Heap 续延帧栈（Defunctionalized Continuation Frames）**，受统一 `MAX_NESTING` / 内存预算约束；
  2. **尾调用双 Profile**：直接自尾递归统一降维为 MVP `loop`；互尾调用默认 `--wasm-profile mvp`（显式 Trampoline，100% 兼容含旧 Safari 的所有浏览器），高速 `--wasm-profile tail-call` 发射原生 `return_call` / `return_call_indirect`；
  3. **必检压测**：在两个 Profile 下均用极度偏斜树（depth = 5,000+）测试，必须要么完整通过、要么干净返回 `E-LIMIT`（绝不触发 JS `RangeError: Maximum call stack size exceeded`）。

### 2.4 无溢出 Base-$2^{30}$ 精确算术与字节级 `Rat` 规范编解码（修复 Astra-2 #7, #8 & Astra-3 #6）

- **逐项进位乘法（修复 17 项累加溢出 `i64`）**：基数 $B = 2^{30}$；所有 `u32` limb 乘法前显式无符号零扩展为 `u64`，在**每一个**内层步 `acc = (a[i] as u64) * (b[j] as u64) + (out[i+j] as u64) + carry` 后**立即取低 30 位写回并右移 30 位得新 `carry`**（单步上界 $(B-1)^2 + 2(B-1) = B^2 - 1 < 2^{60} < 2^{63}-1$，数学上永不溢出！）。
- **精确长除法与欧几里得 GCD**：v1 实现标准 Knuth 无符号长除法（归一化商估 + 校正 + 借位回补）及基于该余数的 Euclid GCD，配合差分性质校验 `a = q*b + r ∧ 0 ≤ r < b`。
- **双格式 `Rat` 规范化与方向性编解码（打通 `PRC1` 与 `PRC2`）**：
  - 内部唯一规范：`sign ∈ {-1, 0, +1}`、`den > 0`、`gcd(|num|, den) = 1`、零值唯一为 `(0, 0, 1)`；
  - 接 `PRC2` schema（`{"tag":"Rat","num":"2","den":"4"}`）：解码时自动约分并规整负号至 `num`（拒绝 `den == 0` 报 `E-DIV-ZERO`），编码输出最小十进制 ASCII 串（绝不经由 JS `Number`）；
  - 接 `PRC1` schema（整数或 `"p/q"` 串）：通过显式方向性 codec 互转；测试套件必含未约分 `2/4`、负分母、零值、以及超过 $2^{53}$ 的 `1,024` 位大数逐字节比对。

### 2.5 完整 9 段 WASM 二进制发射与防重放自举测试（修复 Astra-2 #9, #10）

- **完整规范段序（补齐 Data 段 `11`）**：`Type (1)` → `Function (3)` → `Table (4)` → `Memory (5)` → `Global (6)` → `Export (7)` → `Element (9)` → `Code (10)` → **`Data (11)`（主动段初始化静态常量区字节）**。
- **构造子与 `Match` 降维**：零参构造子在其数据类型内分配唯一静态常量槽与互异 `tag`；`Match` 降维为**单次求值 scrutinee + 规范 `br_table` 跳转 + 统一结果类型汇合 + 越界 `tag` 发射 `unreachable`**；闭包表槽位与 `call_indirect` 包装函数按确定性拓扑序 + 字典序排布。
- **防“重放旧二进制”的编译源码变异测试（Astra-2 #10）**：
  - 除在新实例下比对 `sha256(stage2.wasm) == sha256(stage3.wasm)` 外，增加一条**可观测源码变异门禁**：在 `wen-compiler/` 源码中注入一处改变被编译程序可观测输出的小变异，经 `stage0 → stage1 → stage2` 重建并用 `stage2.wasm` 编译执行测试程序，**断言变异真实生效**——彻底排除假自举仅重放昨日产物。

---

## 三、深水区 3：三条 CompCert-lite 编译器自证定理（消除空真与不透明 `partial`，修复 Astra-3 #1, #2, #3）

**铁律**：三条定理涉及的全部核心函数（`lower_all`、`print_S`、`parse_S`、`b1_replay`、`emit_dcert`）均实现为 **`Daoli-μCIC` 内的 `Total` 函数**（搜索启发式可留在外部 `partial` 运行时，而**重放校验与证书发射必须是 `Total`**！），从而可在 `Daoli-μCIC` 与 Lean 4 中真实展开归约并获得 `0` 公理证明。

### 定理 1：`«污点降维不失»`（`taint_preserved_across_erasure_and_lowering`）
- **修复擦除丢失局部证明污点（`let p := proof_using_V in 0`）与全失败空真**：
  - 每个 `AnfExpr` 节点与声明头显式携带**经检查的聚合效果标注 `anf_eff`**——在 `erase_props` 擦除任意 `Prop` 实参、死 `let` 绑定体、或绑定器类型之前，**强制把被擦除子项的 `eff` 并入父节点/声明头的 `anf_eff`**！
  - 同时**分别证明**两条非空真定理：
    1. **存在性与保污点（主定理）**：对良类型受支持片段 `WellTypedLowerable Γ e`，`lower_all Γ e` **必定成功**返回 `ok a`（消除全失败实现空真！），且 `expr_eff Γ e ⊑ a.anf_eff`；
    2. **纯 `[S1]` 清洁保真（防过度保守“全部染脏”）**：若 `expr_eff Γ e == (S1, ∅)`，则 `a.anf_eff == (S1, ∅)`。
  - **三路必败变异体**：(a) 闭包捕获漏并污点；(b) 死 `let` 擦除漏并污点（`let p := proof_V in 0`）；(c) 被擦除 `Prop` 实参漏并污点——三者均在定理前被证伪。

### 定理 2：`«三表往返同构»`（`tri_surface_roundtrip_total`）
- **修复全失败打印机空真与 `partial` 解析器不可展开**：
  - `print_S` 为全函数；`parse_S` 为以**显式燃料 `fuel ≥ fuel_bound(s)`** 索引的结构递归 `Total` 函数；
  - 精确前提 `CanonicalRepresentable Γ entry expected_ty e` 包含：作用域合法（`PR1–PR5`）、`e` 在 `Γ` 下良型且处于标准范式、**以及对三个表层打印后的 UTF-8 字节数与 token 数均满足 `MAX_SOURCE_BYTES / MAX_TOKENS / MAX_NESTING` 限额**；
  - **存在性全量陈述（无 `hP1` 空真前提）**：
    ```text
    律 三表往返同构 [S1/0ax] (Γ : Scope) (entry : EntryMode) (ty : Option Ty) (e : Expr) :
      前[hRep : CanonicalRepresentable Γ entry ty e]
      ⊩ (∀ S : Surface, ∃ s : String,
           print_S S Γ entry e = ok s ∧
           parse_S S Γ entry ty (fuel_bound s) s = ok e)
    ```
  - **燃料边界实测**：同时测试 `fuel = fuel_bound s`（必过）与 `fuel = fuel_bound s - 1`（必优雅报燃料不足），并保留 `PR1–PR5` 必要性反例见证。

### 定理 3：`«有限见证必过核»`（`target_b_replay_and_kernel_soundness`）
- **修复不调用微核与全返回 `false` 空真**：
  - 目标 B 外部搜索保持 `partial`，但**重放检查 `b1_replay : FinModel → ClaimCore → Bool`** 与**证书字节发射 `emit_dcert_bytes : FinModel → ClaimCore → Result (List Byte)`** 均为 `Total` 函数；
  - **主定理直接证明解码后的字节被微核 `kernel_check` 接受**：
    ```text
    律 有限见证必过核 [S1/0ax] (M : FinModel) (cl : ClaimCore) :
      前[hNonDeg : NonDegenerate M cl;
         hBounds : IndicesInBounds M;
         hReplay : b1_replay M cl = true]
      ⊩ (∃ bytes : List Byte,
           emit_dcert_bytes M cl = ok bytes ∧
           kernel_check_bytes (budget_for M cl) (negated_closed_goal cl) bytes = ok (computed_deps = ∅))
    ```
  - **反空真强制配套**：7 类有限模板各附 1 条经核验的**正存在性见证**（证明 `b1_replay` 非恒假），且配套**错目标配对负测试**（同一合法字节证书配上另一条 `cl'` 必被 `kernel_check_bytes` 拒收！）。

---

## 四、深水区 4：无损 Stage -1 → 4A → 4B 统一信封、差分契约与 15 项核攻击套件（修复 Astra-3 #4, #5, #7）

### 4.1 杜绝静默丢声明的无损包络规范（修复 `decls` vs `declarations` 静默通过）
- **硬规则**：Phase 4A 统一编解码器在读取任何 JSON 前**先按 `schema_id` + `version` 显式分派**，绝不向 `PRC1` 喂入未识别键名让其静默读成空列表：
  - **向 `PRC1` 侧编解码**：完整保留 `declarations[].kind`、`stage`、`query`、`metadata`、`S1/0ax` vs `S1/Std3`、以及精确声明 ID 与数量断言（转换前后 `len` 与 `id` 集合不等立即硬报错）；
  - **向 `PRC2` 侧编解码**：完整保留 `schema_id: "prc-zh-grammar-v1"`、`version: 1`、`scopes`、`phase4b_hooks`、`cases`（执行标志 `wasm_pure` / `host_lean_only` 严格按**每条子用例**存放在穷尽清单中）；
  - **向后兼容 `InductiveDecl` 映射**：旧 `PRC2` `InductiveDecl` 缺省宇宙默认映射为 **`Type 0`（即 `Sort (Succ Zero)`，绝非 `Sort 0` `Prop`！）**；构造子显式携带返回索引；无体 `[S3]` 提议独立为 `OfferDecl`（不塞进要求 `body` 的 `FunctionDecl`）；保留小写 `totality` 与分离的 `offers` / `eff_vars`；为 `Lam / Let / Match / BytesLit` 冻结精确 de Bruijn 绑定域与 tagged JSON 编码。

### 4.2 穷尽差分预言机与 `host_lean_only` 正确语义
- 为 `PRC1`（`G01–G20` 50 子用例 + `H01–H05` + 5 fresh）与 `PRC2`（`zh_grammar_golden_v1.json` 全部用例）维护一张**穷尽逐子用例分类清单**（漏列任一用例即门禁报错）；
- 对 `host_lean_only: true` 用例（如 `f8-host-umegaki`）：WASM 引擎必须**先完整通过前端解析、角色消歧与污点类型检查**，再在求解/核验阶段返回 `UNBOUNDED_DELEGATE_TO_LEAN` 并输出可运行 `.lean` 导出代码，交由宿主机 `lean v4.30.0-rc2` 复验；
- 差分比对涵盖：**类型化 AST、三表层规范打印字节、诊断源码跨度与读法锁、精确 `Rat` 字节、以及 CLI 退出码**。

### 4.3 扩展至 15 项 `daoli-kernel.wasm` 专项核安全攻击套件（`K-ATK-1..15`）
1. `K-ATK-1`：宇宙自指环 / `max u 1 == 1` 幅值伪等式 / `u = succ u` 环约束 → 必拒；
2. `K-ATK-2`：经透明别名隐藏的负出现归纳型 & v1 未支持相互/嵌套归纳 → 必拒；
3. `K-ATK-3`：`Or : Prop` 大消去 & `mk (b : Bool) : I (f b)` 包装索引大消去 & 可特化至 `Sort 0` 的多态归纳大消去 → 必拒；
4. `K-ATK-4`：`partial` 常量进入逻辑环境 / `partial def boom : Unit → {n : Nat // False}` 偷渡 `False` → 必拒；
5. `K-ATK-5`：闭包捕获 / 死 `let` / 被擦除 `Prop` 实参 / 回调域擦除 `[S2@V]` 污点 → 必拒 `E-FW2-TAINT-DROP`；
6. `K-ATK-6`：不具子集关系的可比字典序污点集（`{A}` vs `{B}`）与无 `[S3]` 偷渡 `[S3]` → 必拒；
7. `K-ATK-7`：`[U]`（`读`）经声明签名/绑定器类型/不透明定义传递导入 `[S1]`/`[S2]` → 必拒 `E-READ-IMPORT`；
8. `K-ATK-8`：`[S3]` 无体 `愿` 尝试分配逻辑 `ConstId` 或挂载 `lean_anchors` → 必拒；
9. `K-ATK-9`：越界 `Fin n`（`k ≥ n`）与 `Acc.rec` 递归回调真实调用检验；
10. `K-ATK-10`：零项规约的大宇宙分支爆炸、5,000 层偏斜树非尾递归遍历、以及深嵌套 `.dcert` 解码 → 必在共享预算内优雅报 `E-LIMIT` 零崩溃；
11. `K-ATK-11`：有效校验和但错配根命题目标（Wrong-Goal Cert）、重复 `ConstId`、前向引用、尾随垃圾字节 → 必拒；
12. `K-ATK-12`：导出 `.lean` 中经包装器偷偷引入 `funext` / `propext` / `Classical.choice`（验证工装不得仅信 `lean` 退出码 `0`，必须断言 `axioms == []` + 预期根类型）；
13. `K-ATK-13`：向 `PRC1` 喂入未分派 `decls` 键或未归约 `2/4` / 1,024 位大数 `Rat` → 必拒静默丢声明并逐字节一致；
14. `K-ATK-14`：构造并丢弃 `fun h : False => False.elim h` + 偏应用擦除边界 `f x`（不提前触发 worker）；
15. `K-ATK-15`：编译器源码可观测变异测试（防止 `stage2 == stage3` 掩盖共享误编译或重放旧二进制）。

---

## 五、修订记录
- `v1.0`（2026-12-03 15:58 WIB）：初版四层总架构与向后兼容 Schema。
- `v2.0-draft`（2026-12-03 16:03 WIB）：补全 4 条深水区完整初稿。
- `v2.0`（2026-12-03 16:14 WIB · **Audit-Closed**）：完整吸收三路并行只读 `cx -m astra -e high --fresh` 对抗审计全部 **29 项发现**——`partial` 彻底逐出逻辑核、显式子集安全偏序废除 `derive(Ord)`、显式闭包捕获效果、Lean 4 同款完整索引子单例消去与符号宇宙偏移、非尾递归显式 Arena 续延帧、DAG 转发式提升、逐项进位 base-$2^{30}$ 算术、补齐 WASM Data 段 `11`、消除三条自证定理的空真与不透明 `partial`、补齐无损版本分派包络与 `Type 0 = Sort 1` 映射、并扩充至 15 项核安全与防重放攻击套件。
