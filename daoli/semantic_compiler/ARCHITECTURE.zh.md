# 见道全句中文语义编译器与开放关系情境引擎架构（`daoli.semantic_compiler` — `PRC8 v2`）

> 定位：以**开放关系图变换（`GraphOp` + `VerbSchema`）**、**开放类型化关系状态（`RelationalState(E, A, R, V, T)`）**、**古典句法算子真实归约**、**二道不推护栏（`验 ⊭` / `独 ⊭`）**与**零关键词作弊的组合求值器**，建立整句中文直接编译并接入跨领域情境的统一语义引擎。

---

## 一、为何 `PRC8 v2` 废除“三轴动词底座（`VerbAxis`）”与硬编码 `WorldState`

在 `PRC8 v1` 复核（[`sources/15-codex-theory-conversations/2026-12-06-open-relational-verb-semantics-correction.md`](../../sources/15-codex-theory-conversations/2026-12-06-open-relational-verb-semantics-correction.md)）中，Ren 明确指出：`指`、`拿`、`抓` 只是三个示例，绝不能将其上升为封闭的三轴基础枚举。`v1` 暴露出三项根本缺陷：

1. **词汇侧过拟合与预置道德偏见（`embodied_verbs.py` / `VerbAxis`）**：
   - 将所有动词硬塞进 `INDEX_NON_INTRUSIVE`、`BOUNDARY_HANDLE`、`FREEDOM_COUPLING` 三个固定桶，并只提供 `freedom_delta` / `handle_effect` / `inflow_effect` 三个窄字段，排除了大量日常与跨领域动词（`推/拉/移`、`切/分/拼/合`、`借/还/给/夺`、`问/答/说/藏/隐/骗`、`等/停/成/毁/破/立/溢` 等）。
   - 更严重的是把“善恶/对齐偏见”写死在词典条目里（例如给 `抓` 硬编码 `revocable_default=False` 与负向自由度惩罚）。现实中，**`抓扶手则稳` 与 `抓鸟不放则伤` 用的是同一个动词 `抓`，其稳定或伤害来自情境动力学与后续演化，而非词条自带褒贬**。
2. **情境侧领域硬编码（旧 `WorldState`）**：
   - `v1` 的 `WorldState` 硬编码了 12 个仅服务于 AI 对齐/存量场景的字段（`reserve`、`floor`、`inflow`、`freedom_deg`、`bottom_healthy`、`self_replay_only` 等），导致物理位移、局部–整体拓扑（`切/拼`）、社会借还契约（`借/还/夺`）和认知隐瞒欺骗（`藏/骗`）无法自然表达。
3. **求值侧表层关键词作弊（旧 `evaluator.py`）**：
   - 借助文本拼接与汉语关键词匹配（如扫描 `"可撤"`、`"愈枯"`、`"以小概全"`）决定真值，脱离了 `SemExpr` AST 与真实关系状态转移。

因此，`PRC8 v2` 进行彻底重构：
- **废除 `embodied_verbs.py` 与 `VerbAxis`**，以 [`verb_schemas.py`](verb_schemas.py) 的开放 `GraphOp` 原语 + `VerbSchema` + 不可变 `VerbRegistry` 取而代之；
- **以开放关系图状态 `RelationalState(entities, attrs, edges, views, transitions)` 取代固定 12 字段 `WorldState`**，支持任意新域与新关系；
- **求值器严格只走 AST 组合归约与 `RelationalState` 演进，零表层关键词作弊**。

---

## 二、开放关系动词底座（[`verb_schemas.py`](verb_schemas.py)）

### 2.1 11 个正交 `GraphOp` 图变换原语

所有动词语义均由无领域偏见、纯精确算术（`-B -O` 安全，零 `assert`、零 `float`）的 `GraphOp` 原语组合构成，并在字段中使用角色占位符（`"$agent"`、`"$target"`、`"$recipient"`、`"$means"`、`"$direction"`、`"$domain"`、`"$prop"`、`"$owner"`、`"$observer"`），由情境执行层按实际句法角色动态绑定：

| 原语类别 | `GraphOp` 数据类 | 核心作用 |
| :--- | :--- | :--- |
| **实体生命周期** | `AddEntity` / `RemoveEntity` | 增删实体节点 `entities` |
| **分体–合体拓扑** | `SplitEntity` / `MergeEntities` | 整体切分为部件（`part_of`）或部件合并并累计接缝（`seam_count`） |
| **关系边演化** | `AddEdge` / `RemoveEdge` | 增删有向关系边 `(rel, src, dst)`（如 `held_by`、`possesses`、`owes`、`observed_by`、`acted_on`） |
| **基底属性变更** | `SetAttr` / `DeltaAttr` | 设置精确属性或按数值/`delta_role` 增减（禁止 `float`，仅用 `int` / `Fraction`） |
| **观测者视角分离** | `SetView` | **仅更新 `views[(viewer, target, key)]`，绝不改写基底 `attrs`**（支持 `指/观/察/照/知/识`、`藏/隐`、`骗`） |
| **迁移权限约束** | `RestrictTransitions` / `AllowTransitions` | 封锁或放行对象上的具名迁移（如 `"free_move"`、`"free_return"`、`"inflow"`） |

### 2.2 去偏见示例与多域表达力

- **零词条褒贬**：`抓` 的图模式仅为 `(AddEdge("held_by", "$target", "$agent"), RestrictTransitions("$target", ("free_move",)))`。当 `$target` 为 `扶手`（且施动者处于失稳风险）时，限制相对位移即产生支撑稳定；当 `$target` 为需要自由迁飞或呼吸的 `鸟` 且不 `放` 时，限制 `free_move` 在情境规则下触发损伤。
- **非侵入观测与欺骗分离**：`指/观/察/照/知/识` 仅触发 `AddEdge("observed_by", ...)` 与 `SetView(..., "observed", True)`，编译为 `OperatorKind.OBSERVE`；`骗` 以 `Precondition("attr", "$prop", "truth", True, negate=True)` 为前提，并通过 `SetView("$recipient", "$prop", "truth", True)` 在受方视角建立信念而不改变客观真值。
- **动态词义编译（`compile_verb_definition`）与不可变注册表（`VerbRegistry`）**：任何未入库的新动词或古今定义句（`DEF_EQ`，如 `骗者，使彼以为真而实非真也。` 或 `藏者，使彼不知其实也。`）都可直接编译为 `VerbSchema`，通过 `VerbRegistry.register(schema)` 写时复制生成新注册表，**无需改动编译器核心代码**。

---

## 三、古典句法变换到真实算子代数的归约（[`algebra.py`](algebra.py)）

所有句法变化必须编译为可求值、可做极性检查与前提消融的真实 `SemExpr`：

1. **使动（`make_causative`）→ `OperatorKind.DO_INTERVENE`**：
   - 显式绑定 `roles = (("agent", agent), ("target", target), ("effect", effect))`，对齐 `Becoming.mechanism_intervention_underdetermined`（外部观测不等价于机制干预）。
2. **意动（`make_putative`）→ `OperatorKind.PERSPECTIVE`**：
   - 在 `args` 中显式分离主体内视角断言 `obs_agent(target) |= view_pred`（`internal_perspective`）与客观基底检验 `target |= view_pred`（`objective_ground`），配合 `SetView` 防止“主体以为如此”偷换“实然如此”。
3. **名动（`make_noun_unfold`，如“君君”）→ `OperatorKind.UNFOLD`**：
   - 将名词展开为其构成性关系动力学 `Dyn(noun)`（`OperatorKind.REL`），作用于 `subject`。
4. **互文（`expand_dist_cross`，如“不以物喜，不以己悲”）→ 双线性 `OperatorKind.AND`**：
   - 在构造阶段直接展开为 `subjects × predicates` 的合取（带极性 `NOT` 时逐项取反），语法树中绝不残留装饰性壳节点。
5. **重言 `AA`（`make_redup`）→ `OperatorKind.FIXPOINT` / `OperatorKind.QUANT`**：
   - 按语义编译为最大不动点 `gfp`、最小不动点 `lfp` 或全称量化 `forall`。

---

## 四、双不推护栏（`验 ⊭` / `独 ⊭`）与“依然未知”原则

1. **分层污点与隔离（`Stratum` + `Taint`）**：
   - `S1`（动力学/结构）、`S2`（有限视窗实证记录）、`S3`（规范性价值提议，如 `生生` 伦理向度）、`U`（孤立引用/读法层，如 `META_QUOTE`）。
   - `join_checked` 禁止 `U` 与任何非 `U` 层混用（抛出 `FirewallError("E-READ-IMPORT", ...)`）。
2. **模型–世界边界（`验 ⊭`，Rule 2）**：
   - `OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"`；`FW1_WINDOW` 明确有限时域内全通过永不蕴涵永恒前提成立。
3. **律–义边界（`独 ⊭`，Firewall 2，`polarity_check_fw2`）**：
   - `Stratum.S3` 与 `Stratum.U` 强制 `lean_anchors == ()`（`E-FW2-SMUGGLE`），拒绝正极性 `[S1]/[S2] -> [S3]` 偷渡，同时放行否定元声明 `¬(S1 -> S3)`。
4. **未知字词处理（`UNMAPPED_YET` / `依然未知`）**：
   - `make_verb_expr` 对未登记字词一律输出 `OperatorKind.UNMAPPED_YET`（`meta` 标记 `("status", "依然未知")`），严禁按“死字 / 无效填充”静默删除。

---

## 五、已核验的 Lean 定理锚点（仅限 `S1` / `S2` 动态层）

以下锚点均已在仓库 `.lean` 源码中核验名称与命名空间（且仅用于动力学结构本身，绝不向 `S3`/`U` 偷渡，亦不把情境判定写死为词汇偏见）：

- **关系核与模态/不动点（`Becoming.Kernel.Modal` / `Diagonal`）**：
  - `Becoming.Kernel.Modal.fiberDecode_exact_iff`、`exactSummary_iff_closed_fibers`、`closed_iff_respects`、`closed_iff_process_invariant`
  - `Becoming.Kernel.Modal.gfp_fixed`、`lfp_fixed`、`gfp_step_viability`、`postFixed_guardBoxOp_iff`
  - `Becoming.Kernel.Diagonal.gap_unsaid`
- **运行空间与非扩张观测（`OperationalSpace`）**：
  - `OperationalSpace.PositiveUnitMap.isNonExpansiveDPI`
- **有限窗口边界与因果欠定（`Becoming.PremiseRecognition` / `Becoming`）**：
  - `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`、`coarsening_gap_survives_misspec`
  - `Becoming.mechanism_intervention_underdetermined`
