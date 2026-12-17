# 原生 `.wenv5` 表层语法与无损往返规范（V5 Surface Grammar Spec）

> **对应蓝图：** [`26-blueprint-v5-final.zh.md §2.2`](../26-blueprint-v5-final.zh.md#L90-L110)  
> **实现工具：** [`surface_wen.py`](surface_wen.py) · **三靶标样例：** [`tb1_tb3_examples.wenv5`](tb1_tb3_examples.wenv5)  
> **目标核结构：** [`d_phi.py`](d_phi.py)（`UseDecl`、`AdmittedDomain`、`OpenSlot`、`Obligs`、`CheckerRecord`、`extract_obligs_from_lean`）与 [`targets.py`](targets.py)（`T-B1`、`T-B2`、`T-B3`）

---

## 一、设计定位与零降级约束

`.wenv5` 是 V5 原生规格的最小可读表层声明语言，用于把人可读的 `UseDecl`、稀疏 `OpenSlot` 覆写、域约束（`AdmittedDomain`）、依赖边图（`dep_edges`）、Lean 靶标提取规格（`lean`）或已消解义务结构（`obligs`）以及校验器锚点（`checker`），**确定性编译**为 [`d_phi.py`](d_phi.py) 的不可变 `UseDecl` 数据结构，并在逆向**反编译（decompile）**时实现**零静默子句丢失（zero silent clause drops）**与**闭锁拒收（fail-closed）**。

硬性实现约束（与 [`cost_counter.py`](cost_counter.py) 审计标准一致）：
- 纯 Python 标准库实现，零外部依赖，零 `mirror/` 或 `wen/` 导入；
- 零裸 `assert`，零浮点字面量（词法阶段即拒绝 `1.5`、`1e-5` 等浮点字面量，有理数统一采用精确 `Fraction`）；
- Python 源码行宽严格 `<= 100` 字符。

---

## 二、`.wenv5` 语法 EBNF

```ebnf
Program        := "wenv5" "1" UseDecl+ ;

UseDecl        := "use" String "{" UseItem+ "}" ;
UseItem        := ScalarField
                | DomainBlock
                | SlotsBlock
                | EdgesClause
                | LeanBlock
                | ObligsBlock
                | CheckerBlock ;

ScalarField    := ("target_ref" | "stage_epoch" | "scope" | "unit"
                   | "source" | "target_claim" | "default_tag"
                   | "actual_in_d") "=" String
                | "m4_risk_authorized" "=" (Bool | "none") ;

DomainBlock    := "domain" String "init" String "{" DomainItem+ "}" ;
DomainItem     := ("init_cover_ok" | "invariant_w_ok") "=" Bool
                | ("init_cover_anchor" | "invariant_w_anchor") "=" String
                | "witness" "=" "none"
                | "witness" "{" KeyValEntry* "}"
                | "rules" "{" RuleEntry* "}" ;
KeyValEntry    := Key "=" Value ;
RuleEntry      := Key RuleOp Value ;
RuleOp         := "eq" | "gt" | "ge" | "in" ;

SlotsBlock     := "slots" "{" SlotDecl+ "}" ;
SlotDecl       := "slot" String "role" String "ty" String
                  ("{" SlotOverride* "}")? ;
SlotOverride   := ("target_ref" | "epoch" | "scope" | "unit"
                   | "source" | "tag") "=" String
                | "taint_flags" "=" (Int | "none")
                | "eff_termination_proved" "=" (Bool | "none") ;

EdgesClause    := "edges" "=" "[" (EdgePair ("," EdgePair)* ","?)? "]" ;
EdgePair       := String "->" String ;

LeanBlock      := "lean" "{" LeanItem+ "}" ;
LeanItem       := "kind" "=" String
                | "refs" "=" StrList
                | ("claim_fields" | "carrier_req") "=" StrList
                | "aliases" "=" "{" AliasEntry* "}"
                | "branch_index" "=" (PosInt | "none") ;
AliasEntry     := Key "=" String ;

ObligsBlock    := "obligs" "{" ObligsItem+ "}" ;
ObligsItem     := "kind" "=" String
                | ("binders" | "proof_used" | "carrier_req"
                   | "claim_fields") "=" StrList
                | "expr_kinds" "=" (StrList | "none") ;

CheckerBlock   := "checker" String "{" CheckerItem+ "}" ;
CheckerItem    := "anchor" "=" (String | "none")
                | "residual" "=" StrList ;

StrList        := "[" (String ("," String)* ","?)? "]" ;
Value          := String | Int | Frac | Bool | "none"
                | "[" (Value ("," Value)* ","?)? "]" ;
Key            := Ident | String ;
Bool           := "true" | "false" ;
Frac           := Int "/" PosInt ;
Comment        := "--" [^\n]* ;
```

### 词法与元指令闭锁规则

1. **禁止浮点字面量**：匹配 `-?\d+(?:\.\d+|\d*[eE][+-]?\d+)` 直接抛 `SurfaceSyntaxError`。
2. **禁止不安全元指令与元关键字**：词法器拒绝 `#...`（如 `#eval`、`#check`、`#axiom`）及 `@[...]` Lean 属性指令；标识符及文本块中出现 `UNSAFE_META_KEYWORDS`（含 `FORBIDDEN_LEAN_TOKENS`：`sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `partial`, `opaque`, `MetaM`, `TacticM`, `CoreM`, `TermElabM`, `CommandElabM`, `native_decide`, `implemented_by`, `extern`, `HigherOrderCallback`, `UnknownPred`, `TypeclassBlackbox`, `RecursiveUnexpanded` 以及 `import`, `open`, `macro`, `syntax`, `elab`, `eval` 等）直接抛 `UnsafeMetaDirectiveError`。
3. **`lean` 与 `obligs` 互斥且必选其一**：每个 `use` 块必须恰好包含 `lean { ... }` 或 `obligs { ... }` 之一；同出现报 `SurfaceDuplicateError`，均缺失报 `SurfaceValidationError`。
4. **v4 域证明锚点与停机证据默认闭锁（Fail-Closed）**：省略 `init_cover_ok` / `invariant_w_ok` 且未提供可核验 `init_cover_anchor` / `invariant_w_anchor` 时默认取 `False`（绝不静默放行）；带 `TAINT_EFF`（`8`）且省略 `eff_termination_proved` 时保持未消解并在 `eval_use` 阻断；`lean.refs` 支持 `file:sym:kind#branch` 与 `lean.branch_index` 精确分支依赖提取。

---

## 三、零丢失（Zero-Drop）与往返等式证明草图

设编译函数为 $\mathcal{C} : \mathrm{Src} \to \mathrm{UseDecl}$，反编译函数为 $\mathcal{D} : \mathrm{UseDecl} \to \mathrm{Src}$。

### 1. 结构字段全覆盖不变式（Schema Exhaustiveness）

`surface_wen.py` 在反编译入口显式通过 `dataclasses.fields(...)` 校验五个目标结构体的全部字段集合（若 [`d_phi.py`](d_phi.py) 未来增减任何字段即刻闭锁报错）：
- `UseDecl`（15 字段）：`use_id`, `target_ref`, `stage_epoch`, `scope`, `unit`, `source`, `target_claim`, `admitted_domain`, `open_slots`, `dep_edges`, `obligs`, `checker`, `actual_in_d_slot_id`, `default_tag`, `m4_risk_authorized`；
- `AdmittedDomain`（8 字段）：`domain_id`, `init_pred_name`, `non_empty_witness`, `domain_rules`, `init_cover_ok`, `invariant_w_ok`, `init_cover_anchor`, `invariant_w_anchor`；
- `OpenSlot`（11 字段）：`slot_id`, `role`, `slot_ty`, `override_target_ref`, `override_epoch`, `override_scope`, `override_unit`, `override_source`, `override_tag`, `taint_flags`, `eff_termination_proved`；
- `Obligs`（6 字段）：`kind`, `binders`, `proof_used`, `carrier_req`, `claim_fields`, `expr_kinds`；
- `CheckerRecord`（3 字段）：`checker_id`, `soundness_anchor`, `residual_assumptions`。

合计 **$15 + 8 + 11 + 6 + 3 = 43$ 个字段**在 $\mathcal{D}$ 中逐一显式序列化，无任何隐式省略或静默截断。

### 2. 正向编译闭锁律（Compile Fail-Closed）

- **无未知子句**：所有递归下降分支对未识别关键字抛 `SurfaceSyntaxError`，不设跳过或通配忽略分支。
- **无重复键**：`use_id`、各标量键、子块（`domain`/`slots`/`edges`/`lean`/`obligs`/`checker`）、`slot_id`、槽覆写键、`witness` 键、`rules` 键、`aliases` 键均做集合去重，重复即抛 `SurfaceDuplicateError`；7 元组 `BindingId` 碰撞由 `parse_restricted_obligs` 拒收。
- **真 Lean 在线解析校验**：当源码使用 `lean { ... }` 时，[`compile_use_ast`](surface_wen.py#L862) 调用实仓 [`extract_obligs_from_lean`](d_phi.py#L491) 解析 `.lean` 源码；若文件/声明缺失或出现禁用词（`expr_kinds` 非 `None`），或 `parse_restricted_obligs` 未通过，一律抛 `SurfaceValidationError`。

### 3. 往返等式（Round-Trip Exact Structural Equality）

对任意合法 `d : UseDecl`（满足 `compile_use_ast` 前置约束且不含不可序列化对象）：
1. $\mathcal{D}(d)$ 将全部 43 个字段以确定性顺序（`dict` 键与 `frozenset` 按字典序排列，有序 `tuple` 保持原序）输出为规范 `.wenv5` 文本（使用显式 `obligs { ... }` 保留经 Lean 解析后的精确 `Obligs`）；
2. $\mathcal{C}(\mathcal{D}(d))$ 逐字段还原各 dataclass 值，从而满足：
   $$\mathcal{C}(\mathcal{D}(d)) = d \quad \text{且} \quad \mathcal{D}(\mathcal{C}(\mathcal{D}(d))) = \mathcal{D}(d)$$
   即 **精确结构相等** 与 **规范反编译幂等性** 同时成立。

---

## 四、冻结三靶标表达（[`tb1_tb3_examples.wenv5`](tb1_tb3_examples.wenv5)）

- **`use:T-B1`**：`ForallTelescope`；在线提取 `formal/Dao/Core/Observation.lean:agreeRefutesClosedCert:theorem` 与 `wen/bridges/AgreeRefutesClosedCert.lean:DaoStatement:def`（10 绑定器）及 `D-TB1` 域证明锚点，5 个槽位与默认星形 `dep_edges` 与 `build_phi_tb1()` 全等。
- **`use:T-B2`**：`FiniteStruct` + 2 项角色别名映射 `aliases`；在线提取 `MultiSeasonRegen.lean` 中 `FisheryParams:structure`（6 字段）、`multiSeasonSustainabilityIff:theorem`、`fisheryToBayTrajZeroRegenEq:theorem` 及 `D-TB2` 域证明锚点，8 个槽位与 `build_phi_tb2()` 全等。
- **`use:T-B3`**：`FiniteStruct` + 4 个稀疏槽位 `target_ref` 覆写 + 7 条显式有向 `edges` + 4 项 `aliases`；在线提取 `Handoff.lean`（`Channel:structure`、`after:def`）与 `TimelyObservation.lean`（`TimelyOKPost:def`、`handoffPostCheckbIff:theorem`、`classifyHandoffObservedInconsistentIff:theorem`）及 `D-TB3` 域证明锚点，8 个槽位与 `build_phi_tb3()` 全等。

---

## 五、实测 CLI 验证输出

执行命令：

```bash
python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b/surface_wen.py
```

实测输出（退出码 `0`）：

```text
=== V5 Native Surface (.wenv5) Round-Trip & Fail-Closed Suite ===
Round-trip & live eval_use checks: 16/16
Negative fail-closed checks:       33/33
AST hygiene (surface_wen.py):      asserts=0, floats=0, bad_imports=0, long_lines=0, m_loc=1561
VERDICT: PASS
```

检查明细：
- **16/16 正向往返与实仓执行检查**：
  - `T-B1..T-B3` 经实时 `extract_obligs_from_lean` 编译与 `targets.build_phi_tb{1,2,3}` 结构全等（3/3）；
  - `T-B1..T-B3` 反编译 -> 重解析结构全等（3/3）；
  - `T-B1..T-B3` 规范反编译幂等性（3/3）；
  - 三靶标合并多声明文件往返全等（1/1）；
  - 往返后的 `UseDecl` 在 `T-B1-pos`、`T-B2-pos`、`T-B3-pos` 上运行 `eval_use` 全部通过且 `use_state == "Valid"`（3/3）；
  - 往返后的 `use:T-B3` 在 `T-B3-neg-empty-image` 上运行 `eval_use` 精确返回独立 `use_state == "Inconsistent"`（1/1）；
  - 扩展稀疏特性（全槽位覆写、`taint_flags`、`eff_termination_proved`、`m4_risk_authorized`、`witness = none`、`Fraction` 域规则、`in` 规则、`expr_kinds`、`anchor = none`、空 `edges = []`、非空/空 `init_cover_anchor` 与 `invariant_w_anchor`）往返全等（1/1）；
  - 省略域布尔与锚点时默认 `init_cover_ok=False`、`invariant_w_ok=False` 并在 `eval_use` 闭锁拒收（1/1）。
- **33/33 负向闭锁检查**：
  - 未知子句关键字（`use`、`domain`、`slot` 覆写、`lean`、`checker` 共 5 项）；
  - 重复键/冲突（重复 `use` 标量、重复 `slot_id`、重复 `BindingId`、`lean` 与 `obligs` 冲突共 4 项）；
  - 畸形槽位（缺 `role`、非法 `tag`、负 `taint_flags` 共 3 项）；
  - 缺失必填字段/悬空边/失配 Lean 符号/精确分支提取与 `branch_index` 校验（缺 `wenv5` 文件头、缺 `target_claim`、缺 `checker`、悬空 `edges`、缺失 Lean 符号、`branch_index=1` 漏 `hYes`、`theorem#1` 漏 `hYes`、`theorem#0` 越界共 8 项）；
  - 不安全元指令与禁止字面量（`#eval`、`@[unsafe]`、`sorry`、`sorryAx`、`HigherOrderCallback`、浮点字面量 `1.5` 共 6 项）；
  - 反编译闭锁（`witness` 含浮点、`default_tag` 非法、`RecursiveUnexpanded`、空 `target_ref`、含 `sorry` 的域锚点共 5 项）；
  - 运行时 v4 闭锁（删 `tb1_actual_in_d` 回执禁止 `slot_ref=""` 广播、`TAINT_EFF` 缺 `eff_termination_proved` 阻断共 2 项）。
