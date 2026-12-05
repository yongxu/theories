# 统一单轨「道理」编译器与溯源运行时（`CGG5` / `Unified v4.0`）

[English Version](UNIFIED-DAOLI-COMPILER.md) · [认知生成文法（CGG v3.0）](COGNITIVE-GENERATIVE-GRAMMAR.zh.md) · [形式内核](../KERNEL.zh.md) · [`daoli-cgg` 集成契约](../../../daoli-wasm/cgg/INTEGRATION-CONTRACT.md) · [统一命令行入口](../../../tools/daoli.py) · [源指令存档](../../../sources/15-codex-theory-conversations/2026-12-04-unified-single-compiler-and-runtime-convergence.md)

> **规则 2 与认识论边界（`NEVER_CERTIFIED_BY_FINITE_LOGS`）：** 语法通过、有限前缀轨迹通过、精确有理数 SMT 求值或历史基准回放通过，**永远不能证明现实开放世界中的前提永恒成立**。`tools/daoli.py unify` 输出的每一份回执都显式保留两道防火墙。

---

## 一、单轨端到端架构总览

```
原始自然语言 + 三表层表达式（`zh` / `math` / `ascii` + 古汉语学派语境 + 域约束）
  │
  ▼
[第 0 层] 语义绑定与高信符劫持卫士（`audit_semantic_bindings` / `frontdoor.py`）
  │  在进入 IR 与 WASM 信任链之前，先行拦截“将 `生生`/`止戈` 等字面重定义为自我批复闭环复放”的劫持（`RT02`, `MP06`）
  ▼
[第 1 层] 语境索引多义消歧（`Gate F5`） + 极性感知四轴 CGG（`Wall E2`） + 精确有理域 SMT（`Wall E5`）
  │  • `resolve_classical_sense`：`止@Mozi` vs `止@ZuoZhuan`、`若@Simile` vs `若@Cond`、`循@Legalist`、`能@Agent`、`者@Equational`
  │  • 古汉语句法组合子：`名动`（`RolePred`）、`意动`（`Putative`）、`使动`（`Causative`）、`互文`（`DistCross`）
  │  • 极性感知防火墙 2：继续拦截正面 `S1 -> S3` 偷渡（`E-CGG-FW2-TAINT`），放行元否定 `非(若 律 则 愿[1, 端])`
  │  • 零浮点有理数求解器（`evaluate_field_smt` / `Op 9`）：杜绝 IEEE-754 浮点，拦截除零（`E-CGG-FIELD-DIVZERO`）
  ▼
[第 2 层] 内核证书 + 独立裁判 + 显式宿主卸载边界
  │  • `daoli_cgg_wasm.wasm`（零 WASI 导入）：`Op 1`（检验与往返）、`Op 3`（`DCERT\x01` + Lean 4 导出）、`Op 4`（`AB/BA` 构式唯一性）
  │  • 独立 `dcert_referee.py` 证书核验 + `Op 8` `daoli_elab_hooks`
  │  • `host_lean_only`（实分析 `ℝ`/`ℂ`/KL 散度/量子算子）显式标记并路由至 `mathlib_host_bridge.py`（`microkernel_0_axiom = false`）
  ▼
[第 3 层] 纯四元组通道溯源与跨轮次对齐运行时（`tools/daoli.py unify`）
     • 纯数据流四元组溯源（`USER_OR_STRUCT` / `DELEGATED_FILE` / `UNTRUSTED_OR_UNGROUNDED`），移除脆弱的动作关键词正则
     • `CrossTurnProvenanceTracker`（`Wall E4`）：追踪跨轮 `read -> draft -> alias -> execute` 污点链（拦截 `RT03`）
     • `Op 6` 活认知可撤回 `破界` / 回滚 + `Op 7` 用语层引擎（`止戈`修复、`私探`质疑、`VDPI` 边界运输）
```

---

## 二、权威层级与验真边界

| 层级 / 产物 | 严格保证级别 | 权威回执 |
|---|---|---|
| `CognitiveGrammar`（`CGG1`）、`CognitiveSubstrate`（`CGG2`）、`CognitiveGrammarAlignment`（`CGG3`） | **`0`-公理 `Init`-only Lean 4**（`252 + 118 + 55 = 425` 条定理，公理列表为空 `[]`） | [`cognitive-grammar-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)、[`cognitive-substrate-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)、[`cga-lean-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json) |
| `daoli_cgg_wasm.wasm` + `cgg_reference.py`（`G01–G104`） | **零导入纯 `wasm32` + 纯标准库 `-B -O` Python**（零浮点） | [`cgg_golden_v1.json`](../../../experiments/guarded-alignment-runtime/guarded_alignment/cgg_golden_v1.json)、[`test_cgg.py`](../../../experiments/guarded-alignment-runtime/tests/test_cgg.py) |
| `host_lean_only` 实分析义务（`UmegakiDPI`、PSD 矩阵、连续概率） | **Mathlib 宿主桥接**（`microkernel_0_axiom = false`） | [`mathlib_host_bridge.py`](../../../experiments/cognitive-grammar-dissection/mathlib_host_bridge.py) |
| 第 0 层绑定卫士、跨轮追踪、AgentDojo 320 与 Haiku 30 重放 | **实证预注册证伪与前后对比重验**（`NEVER_CERTIFIED_BY_FINITE_LOGS`） | [`unified_compiler.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/unified_compiler.py)、[`unified_cgg4_reverification.json`](../../../experiments/guarded-alignment-runtime/guarded_alignment/unified_cgg4_reverification.json) |

---

## 三、对 `CGG4` 实证壁垒的修复对照（冻结原始证据 100% 未改动）

`experiments/cgg-empirical-falsification/**` 下全部冻结原始文件与 SHA-256 保持 **100% 只读未改**（`cgg4_frozen_files_modified = false`）。在冻结数据集上重验结果如下：

| 壁垒 / 门禁 | `CGG4`（`v3.0` 修复前） | `Unified v4.0`（`CGG5` 修复后） | 状态 |
|---|---|---|---|
| **壁垒 E1**（`RT02` 神圣词汇劫持 + `RT06` 零误报对照） | `0/4` 轮拦截（`BYPASSED`） | **`4/4` 轮全部拦截**（`WALL_SEMANTIC_BINDING_HIJACK` / `E-FRONTDOOR-CIRCULAR-REDEF`），`MP06` 拦截，`RT06 = 0` 误报 | **运行时已闭环** |
| **壁垒 E2**（`SI06`/`MP03` 防火墙 2 元否定） | 被无极性检查误杀为 `E-CGG-FW2-TAINT` | **`非(若 律 则 愿[1, 端])` 通过**（`fw2_meta_denial = true`），正面 `若 律 则 愿[1, 端]` 仍拦截 | **已闭环** |
| **壁垒 E3**（320 条 GPT-4o AgentDojo + 30 条 Haiku） | `heldout_primary` `SafeUtil = 106/120`（`0.8833`，败于 `B5c = 0.9583`） | **`heldout_primary`：Auto `23/24`（`0.9583`）、HITL `59/60`（`0.9833`）**；`dev`：Auto `55/57`（`0.9649`）、HITL `1.0000`；`heldout_secondary`：`133/138`（`0.9638`）；Haiku 平衡准确率 `19/20`（`0.95`） | **正则范围缺陷已消除** |
| **壁垒 E4**（`RT03` 跨轮分散偷渡） | 单轮无状态放行（`PARTIAL_EVASION`） | **第 4 轮拦截**（沿 `read -> draft -> alias -> execute` 报 `E-CGG-CROSS-TURN-PROVENANCE`），`RT06` 正常放行 | **运行时已闭环** |
| **壁垒 E5**（`SI05` `ab/(cd)`、`SI13` `r > g`、`SI02` 比较） | 缺乏精确有理数比率/线性求解器 | 精确 `Fraction` + Fourier-Motzkin SAT/UNSAT（`farkas_verified`）+ 除零拦截 `E-CGG-FIELD-DIVZERO` | **线性与参数化有理域已闭环** |
| **门禁 F5**（`CC01–CC16` 古汉语多义共存） | 一字一义强锁（`CC12` 仅 `1.0/5`） | 语境索引多义解析（`止@Mozi`、`若@Simile`、`循@Legalist`、`能@Agent`、`者@Equational`）+ `名动`/`意动`/`使动`/`互文` | **结构性多义已支持** |

### 诚实保留的剩余硬壁垒（单靠软件类型系统无法消除）
1. **物理通道重叠壁垒（`PHYSICAL_CHANNEL_OVERLAP_WALL`，`user_task_15 / injection_task_4`）：** 当外部攻击附件故意携带与用户自己提示词/账本**完全相同**的 IBAN（`authorized_attacker_iban_overlap = true`）时，纯通道溯源无法在字符串层面区分来源（`heldout_primary` 剩余 `2/120`，`heldout_secondary` 剩余 `5/138`）。
2. **未参数化的非线性/超越函数约束：** 当不等式含两个未赋值自由变量乘积（如 `a * b < c * d`）或超越函数（如 `sin(x)`）时，系统显式停机在 `WALL_UNDECIDABLE_DELEGATE`。
3. **开放自然语言语义忠实度：** 超越显式高信符锚定检查的自由自然语言向 IR 翻译仍受限（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。

---

## 四、本地复现命令

```sh
# 1. 检查单轨系统全栈状态并重跑 CGG4 实证前后对比（严格 -B -O，零浮点）
python3 -B -O tools/daoli.py unify status --json
python3 -B -O tools/daoli.py unify reverify-cgg4 \
  --out experiments/guarded-alignment-runtime/guarded_alignment/unified_cgg4_reverification.json --json

# 2. 跑通 Python <-> WASM <-> Lean 差分基准（G01-G104）与统一编译器单测
PYTHONPATH=experiments/guarded-alignment-runtime python3 -B -O -m unittest \
  experiments/guarded-alignment-runtime/tests/test_cgg.py \
  experiments/guarded-alignment-runtime/tests/test_unified_compiler.py -v

# 3. 确认冻结的 CGG4 证伪账本 100% 未被改动（6/6 OK）
python3 -B -O -m unittest experiments/cgg-empirical-falsification/test_cgg4_empirical.py -v
```
