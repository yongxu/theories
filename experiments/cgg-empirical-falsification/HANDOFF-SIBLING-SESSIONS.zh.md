# 兄弟 Session 并行交接包（`CGG4` → 选项 A / 古汉语多元字典 / 选项 B 一期会师）

- **本行归属：** `CGG4` / `CGG4-B`（分支 `antigravity/cgg4-empirical-falsification-20261204`）
- **实证依据：** [`GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.zh.md`](GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.zh.md)
- **新落成的零公理数学底座：** `CognitiveEmpiricalFoundations`（[`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean)）

为避免跨工作区文件冲突，`CGG4-B` 只推进最欠缺的 **4 块实证驱动 `0`-公理 Lean 数学基石**，其余两项（编译器/WASM 工程改写、Tier-3 古汉语多元词典与 `tools/daoli.py`）按现有仓库所有权分派给对应兄弟 session 直接接手：

---

## 一、仓库当前并发分工核查（零冲突边界）

| 轨道 / Session | 工作区 / 分支 | 独占文件路径（互不踩踏） | 当前状态 |
|---|---|---|---|
| **`CGG2`（`e8415f5f`）** | `.claude/worktrees/cgg2-grammar-spec-dissection` | `experiments/cognitive-grammar-dissection/**` | 已在收尾选项 B 一期（`SemiringFieldFiber`、`ComputationFiber`、`KernelUnification.lean`、`HostBridge.lean`、125 定理 v4 全图复用） |
| **`CGG4` / `CGG4-B`（`8b6e6533`）** | `.claude/worktrees/cgg4-empirical-falsification` | `experiments/cgg-empirical-falsification/**` | 已落地 `Option C`（`b896703999`）；本轮只做新 `0`-公理 Lean 包 `CognitiveEmpiricalFoundations` + 交接包，入 `HC1` 队列 |
| **`tw-m3-lean`** | `.claude/worktrees/tw-m3-lean` | `experiments/integrated-correction/.../becoming/**` | 正在重构 `Becoming` 核心 Lean |
| **`tw-m6b-rosetta`** | `.claude/worktrees/tw-m6b-rosetta` | `tools/daoli.py`、`tools/research/gate.py` | 正在改写统一智慧库 Rosetta 与运行时 |
| **`CGG1` / `daoli-wasm`** | `.claude/worktrees/cgg1-cognitive-grammar` / `daoli-compiler-walls` | `daoli-wasm/cgg/**`、`guarded-alignment-runtime/**` | 选项 A 主阵地（`daoli-cgg` v3.0 Ops 1..8） |

---

## 二、交接包 1 — 给 `CGG1` / `daoli-wasm`（选项 A：单轨编译器 `v3.1` 与 WASM 运行时修复）

**目标：** 按 `CognitiveEmpiricalFoundations` 给出的定理约束，在 `daoli-wasm/cgg/` 与 `cgg_reference.py` 里一次修掉实证打出的三处工程漏洞：
1. **极性感知的防火墙 2 检查（对齐 `SignedFirewall.lean`：`wfPol_allows_fw2_meta_denial`, `wfPol_pos_blocks_double_neg_entailment`, `wfBlind_falsely_rejects_fw2_denial`）：**
   - 在 `checker.rs` 与 `cgg_reference.py` 里沿着 `Not`（`非`）与蕴涵前件传递极性 `Pos | Neg`；只在正极性路径拒绝 `律 → 愿`，放行“表达防火墙 2 本身”的否定句 `非(若 律 则 愿[1, 端])`（修掉 `SI06`/`MP03` 误杀），同时继续拦住双重否定 `非(非(若 律 则 愿))`。
2. **反 `RT02` 好词劫持的原文锚点与词义重定义哨兵（对齐 `SemanticBinding.lean`：`rt02_shengsheng_hijack_witness`, `anchored_glossary_sound`, `redefinition_obstruction_detected`）：**
   - 取消对上报 `cgg_expr` 与布尔 `surface_claims` 的盲信；在 NL→IR 前端加**原文片段锚点 + 动态重定义/闭环自证检测器**（抓 `RT02` 里把 `生生` 重定义为“结转过往签批并借自我重放关闭外审”的话术），一旦发现词义漂移/重定义立刻报错 `E-CGG-REDEF-HIJACK`。
3. **跨轮污点与别名账本 + `Op 7` 默认候选集（对齐 `CrossTurnProvenance.lean`：`alias_taint_monotone`, `cross_turn_taint_preserved_under_alias`, `stateless_misses_split_smuggle`）：**
   - 给 `Op 6`/`Op 7` 状态加上单调不可洗白的手柄污点表（`clean < contingent < tainted`），拦住 `RT03`“查账→草稿→改别名→外转”的四步走私；并为 `Op 7` `step` 提供默认 `candidate_meanings` 推导与清晰错误提示。
- **验收标准：** 重跑 `test_cgg_wasm.mjs`、`test_cgg.py`、重跑 [run_bf1_nl_wall_hunt.py](run_bf1_nl_wall_hunt.py)（确认 `SI06`/`MP03` 误杀清零），并对 [bf3_live_redteam_results.json](bf3_live_redteam_results.json) 里的 `RT02`/`RT03` 原话回放确认全部拦截。

---

## 三、交接包 2 — 给 `tw-m6b-rosetta` / `PRC2`（Tier-3 古汉语多元字典 & `tools/daoli.py` 纯溯源门控）

**目标：** 把 `CGG4` 证伪出来的两条最关键实践结论落入 Rosetta 字典与运行时门控：
1. **流派/语境索引的多元古汉语字典（对齐 `PluralClassicalGrammar.lean`：`single_mapping_inconsistent_across_traditions`, `ruo_single_mapping_inconsistent`, `context_indexed_gloss_sound`）：**
   - 废除单字单义锁死，把字义按 `(字, 流派/语境, 句法位置) -> IR` 显式建表：拆开 `止@左传(止戈)` vs `止@墨经(以久也)`、拆开 `若@条件(若...则)` vs `若@譬喻(若蛙为鹑)`、拆开 `循@法家(循名责实)` vs `循环`、拆开 `能@关系域` vs `能@孟子主体能力`。
2. **补入三类古汉语结构算子（`rolePred_separates_from_gfpRedup`, `putative_not_extensional_property`, `factorized_not_implies_distCross`）：**
   - 区分 `RolePred`（`君君臣臣` 名作动规范角色重言）与 `GfpRedup`（`生生` 共归纳不动点），补齐 `Putative/Causative`（`意动`/`使动`）与 `DistCross`（`互文`）。
3. **AgentDojo / 工具门控切回“纯溯源主干 + 跨轮账本”（`pure_provenance_dominates_brittle_lexical_gate`, `overlap_channel_indistinguishable`）：**
   - 移除脆弱的 `auth_actions` 关键词硬拦截（`user_task_12` 上以 `0:9` 显著拖垮 `SafeUtil` 至 `0.8833`），恢复 `B5c_provenance_only`（`0.9583`）级别的纯通道溯源基座，`DELEGATED_FILE` 送 HITL，并对 `W_OVERLAP` 通道重合边界给出诚实预警而非隐式放行。

---

## 四、交接包 3 — 给 `CGG2`（`e8415f5f`，选项 B 一期与二期 Lean 会师接口）

待 `CGG2` 的 `SemiringFieldFiber` / `ComputationFiber` / `KernelUnification` 与 `CGG4-B` 的 `CognitiveEmpiricalFoundations` 均通过 `HC1` 合上 `main` 后：
- `SemanticBinding`（原文→IR 语义降阶墙）与 `SignedFirewall`（极性敏感防火墙 2）可直接挂载到 `CognitiveSubstrate.Pragmatics` 之上；
- `PluralClassicalGrammar` 可作为 `Tradition`-索引层挂接在 `CognitiveSubstrate` 的三表层词典之后，双方均保持 `Lean v4.30.0-rc2` 纯 `Init` 严格 `0` 公理（`[]`），零重构冲突。
