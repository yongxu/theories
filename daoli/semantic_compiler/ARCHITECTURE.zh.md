# 见道全句中文语义编译器与情境裁决引擎架构（`daoli.semantic_compiler`）

> 定位：破除“中文关键词换皮 Lean/Rust”“20 条硬编码模板”与“空壳组合子（`fun P a b => a`）”，以**跨尺度具身动词三轴**、**古典句法算子真实归约**、**二道不推护栏（`验 ⊭` / `独 ⊭`）**与**有限视窗情境裁决**，建立整句中文直接编译并接入现实情境的统一语义引擎。

---

## 一、为何英文难载跨尺度具身多态，而中文“位序 + 槽位”组合成立

1. **英文被迫先定域再抽象，丢掉跨尺度拓扑同构**：
   - 英文动词往往绑定具体物理或制度领域（如 `point` / `inspect` / `grab` / `lock` / `seize` / `revoke` / `deplete`），一旦跨入神经训练、组织考核或因果网络，就必须改用另一套隐喻词或长串拉丁词根（`epistemic-coupling`, `irreversible-lock-in`, `boundary-handle-release`），词面与结构之间断裂。
   - 英文同时强依赖屈折词尾与显式词性标注（名词必须经过 `-ize` / `-ify` 才能作谓词），导致“同一结构动作在不同尺度上呈现同一算子”的直觉被词性壁垒切碎。
2. **中文依靠“单字具身核 + 位序槽位（主/受/凭/境）”跨尺度无损通行**：
   - 中文虚实相对、词类活用由**语序与关系槽位**（`agent`, `target`, `means`, `context`）直接决定，而非词尾屈折。
   - 同一具身动词（如 `指`、`拿`、`抓`、`开`、`闭`、`反`、`已`）在**物理系统**、**AI 模型与奖励回路**、**组织制度与指标治理**三个尺度上共享完全相同的形式增量：`freedom_delta`（自由度变化）、`handle_effect`（边界柄操作）、`inflow_effect`（供给/因果贯通变化）与 `revocable_default`（默认可撤回性）。

---

## 二、核心三轴：从“指 / 拿 / 抓”看具身动词的数学区分

在 [`embodied_verbs.py`](embodied_verbs.py) 中，动词不再是普通字符串标签，而是落在三个正交结构轴上的 `EmbodiedVerbSpec`：

| 轴（`VerbAxis`） | 代表字系 | 自由度变化 `freedom_delta` | 边界柄效应 `handle_effect` | 贯通流入 `inflow_effect` | 默认可撤回 `revocable_default` | 编译目标算子 |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **`INDEX_NON_INTRUSIVE`** | `指` `观` `察` `照` `知` `识` | `0` | `"none"` | `0` | `True` | `OperatorKind.OBSERVE` |
| **`BOUNDARY_HANDLE`** | `拿` `取` `持` `放` `舍` `交` `留` `撤` | `0`（取/持/交）或 `+1`（放/舍/留/撤） | `"acquire"` / `"hold"` / `"release"` / `"transfer"` | `0`（或 `留` 为 `+1`） | `True` | `OperatorKind.VERB_ACTION`（或显式 `DO_INTERVENE`） |
| **`FREEDOM_COUPLING`** | `抓` `束` `锁` `控` `断` `绝` `闭` / `开` `续` `生` `校` `扶` `反` `已` / `耗` `枯` `竭` `盲` `亡` `盈` 等 | `-1`（锁闭缩减）或 `+1`（开放恢复）或 `0` | 视操作而定 | `-1`（断流枯竭）或 `+1`（补给恢复）或 `0` | 抓锁系 `False`；开反系 `True` | `OperatorKind.VERB_ACTION` / `DO_INTERVENE` |

关键对比（同为“取物/用物”而在结构上截然不同）：
- **`指`（非侵入标定）**：只读纤维区分，不获取边界柄，不改变对象自由度，也不扰动系统演化（`freedom_delta = 0, handle_effect = "none"`）。
- **`拿`（边界取柄）**：在系统外边界获取可随时放下（`放` / `舍` / `撤`）或移交（`交`）的操作柄，不压缩对象内部后继自由度（`freedom_delta = 0, handle_effect = "acquire", revocable_default = True`）。
- **`抓`（自由度锁缩）**：越过边界直接攥死对象内部自由度（`freedom_delta = -1, revocable_default = False`），滑向自盲吸锁与不可逆未来丧失。

---

## 三、古典句法变换到真实算子代数的归约（零装饰壳）

在 [`algebra.py`](algebra.py) 中，所有句法变化必须编译为可求值、可做极性检查与前提消融的真实 `SemExpr`：

1. **使动（`make_causative`）→ `OperatorKind.DO_INTERVENE`**：
   - 显式绑定 `roles = (("agent", agent), ("target", target), ("effect", effect))`，记录因果干预与跨层贯通（`causal_pass_through = True`），并与 `Becoming.mechanism_intervention_underdetermined` 对齐（外部观测不等价于机制干预）。
2. **意动（`make_putative`）→ `OperatorKind.PERSPECTIVE`**：
   - **绝不退化为标签**：在 `args` 中显式分离主体内视角断言 `obs_agent(target) |= view_pred`（`internal_perspective`）与客观基底检验 `target |= view_pred`（`objective_ground`），在 `roles` 暴露 `agent`、`target`、`view`，防止“主体以为如此”偷换“实然如此”。
3. **名动（`make_noun_unfold`，如“君君”）→ `OperatorKind.UNFOLD`**：
   - 将名词展开为其构成性关系动力学 `Dyn(noun)`（`OperatorKind.REL`），再作用于 `subject`（`roles = (("role_norm", noun), ("subject", subject))`），表示“承担该名分所要求的边界不变量与供给义务”。
4. **互文（`expand_dist_cross`，如“不以物喜，不以己悲”）→ 双线性 `OperatorKind.AND`**：
   - 在代数构造阶段彻底展开为笛卡尔积 `subjects × predicates` 上每一对 `(s, p)` 的谓词合取；若 `negated = True`，则对每一对 `(s, p)` 施以 `OperatorKind.NOT` 后再合取。**语法树中绝不残留 `DistCross` 壳节点**。
5. **重言 `AA`（`make_redup`）→ `OperatorKind.FIXPOINT` / `OperatorKind.QUANT`**：
   - 按语义模式编译为最大不动点 `gfp`（如“生生”“明明”之持续不变量）、最小不动点 `lfp`（如“渐渐”“步步”之渐进可达闭包）或全称量化 `forall`（如“人人”“事事”）。

---

## 四、双不推护栏（`验 ⊭` / `独 ⊭`）与“依然未知”原则

1. **分层污点与隔离（`Stratum` + `Taint`）**：
   - `S1`（动力学/结构）、`S2`（有限视窗实证记录）、`S3`（规范性价值提议，如 `生生` 伦理向度）、`U`（孤立引用/读法层，如 `META_QUOTE`）。
   - `join_checked` 禁止 `U` 与任何非 `U` 层混用（抛出 `FirewallError("E-READ-IMPORT", ...)`）。
2. **模型–世界边界（`验 ⊭`，Rule 2）**：
   - 常量 `OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"`。
   - `FW1_WINDOW` 明确有限时域内全通过永不蕴涵永恒前提成立。
3. **律–义边界（`独 ⊭`，Firewall 2，`polarity_check_fw2`）**：
   - `SemExpr.__post_init__` 强制 `Stratum.S3` 与 `Stratum.U` 表达式的 `lean_anchors == ()`，违规即抛 `E-FW2-SMUGGLE`。
   - `polarity_check_fw2` 沿 `NOT` 与 `IMPLIES` 左支追踪极性翻转：拒绝任何正极性 `[S1]/[S2] -> [S3]` 偷渡（`E-FW2-SMUGGLE`），同时允许否定元声明 `¬(S1 -> S3)`（即“律不推义”本身），并拦截任何 `[U]` 流入 `[S1]/[S2]`（`E-READ-IMPORT`）。
4. **未知字词处理（`UNMAPPED_YET` / `依然未知`）**：
   - 对尚未录入词库的字，一律保留为 `OperatorKind.UNMAPPED_YET`，严禁按“死字 / 无效填充”静默删除。

---

## 五、已核验的 Lean 定理锚点（仅限 `S1` / `S2` 动态层）

以下锚点均已在仓库 `.lean` 源码中逐一核验名称与命名空间：

- **关系核与模态/不动点（`Becoming.Kernel.Modal`）**：
  - `Becoming.Kernel.Modal.fiberDecode_exact_iff`、`Becoming.Kernel.Modal.exactSummary_iff_closed_fibers`（`指` / `察` / `照` / `识` 与内部视角纤维分解）
  - `Becoming.Kernel.Modal.closed_iff_respects`、`Becoming.Kernel.Modal.closed_iff_process_invariant`（`观`、`名动 UNFOLD` 与全称重言）
  - `Becoming.Kernel.Modal.gfp_fixed`、`Becoming.Kernel.Modal.lfp_fixed`、`Becoming.Kernel.Modal.gfp_step_viability`、`Becoming.Kernel.Modal.postFixed_guardBoxOp_iff`（`AA` 重言不动点与 `动` / `已` 护轨）
  - `Becoming.Kernel.Diagonal.gap_unsaid`（自反盲区与 `识` / `盲` / `意动` 视角局限）
- **耗散开放与跨尺度距离（`Becoming.Kernel.DissipativeOpen` / `Enriched` / `OperationalSpace`）**：
  - `Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_step_le`、`storage_trace_le`、`neutral_pair_gfp_viability`、`Network.pooled_le`、`cyclic_pair_dissipative_invariant`（`开` / `续` / `生` / `扶` / `留`）
  - `Becoming.Kernel.Enriched.dpi_scale_comp`、`VSimulation.trace_sim`、`VSimulation.absorbing_radius_transfer`、`BoundedRankChain.stabilizes`（`用` / `校` / `移` / `盈`）
  - `OperationalSpace.PositiveUnitMap.isNonExpansiveDPI`、`OperationalSpace.OperationalChannel.baseDist_dpi`（非扩张观照与通道尺度）
- **有限窗口边界与因果欠定（`Becoming.PremiseRecognition` / `Becoming` / `Boundary` / `CaptureWorlds` / `BalancedRuin`）**：
  - `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`、`coarsening_gap_survives_misspec`（`FW1_WINDOW` 与 `观` / `知` / `察`）
  - `Becoming.Boundary.closure`、`Becoming.Boundary.only_whole`（`拿` / `取` 边界操作）
  - `Becoming.mechanism_intervention_underdetermined`、`Becoming.causal_underdetermined_of_untaken`、`Becoming.exactCausalMap_exists_iff`（`使动`、`控`、`断`、`移`）
  - `Becoming.share_rises`、`Becoming.Flow.descent_exhausted`、`Becoming.CaptureWorlds.unsupported_leave_none`、`Becoming.CaptureWorlds.share_rises_of_unsupported`、`Becoming.BalancedRuin.reflection`（`耗` / `枯` / `竭` / `绝` / `亡` / `盈`）
- **自反吸锁与开放未来（`ConstructiveSynthesis.ReflectiveCapture`）**：
  - `ConstructiveSynthesis.ReflectiveCapture.stateful_turn_locked`、`self_blinding_coarsening_irreversible`、`self_blinding_trap_core`、`openFuture_lost_under_irreversible_coupling`（`抓` / `束` / `锁` / `闭` / `盲` / `绝`）
  - `ConstructiveSynthesis.ReflectiveCapture.openFuture_invariant`、`openFuture_strictly_stronger_than_safety`、`openFuture_preserved_under_revocable_handoff`、`revocableCoupled_return_anchor`、`revocable_coupling_preserves_openFuture`（`拿` / `持` / `放` / `舍` / `交` / `留` / `撤` / `开` / `生` / `反` / `已`）
