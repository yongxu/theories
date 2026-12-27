# Historical & Archaeological Atlas — Schema, Rubric & Hygiene Contract

本规范定义 `history/archaeology/` 全史考古图谱的目录分层、四级价值标尺（`A`/`B`/`C`/`D`）、处置标签（`action`）、五重历史透镜（`lenses`）、JSON 数据契约以及与 `wen/scripts/cutover_verify.py` 兼容的链接与卫生规则。

---

## 1. 目录分层与构建流

`history/archaeology/` 按三个阅读变焦层 + 一个机器可读数据层组织：

| 层级 | 文件路径（均位于 `history/archaeology/` 下） | 角色 |
|---|---|---|
| Layer 1 · 制高点与交互视图 | `README.zh.md`、`FIVE-LENSES.zh.md`、`index.html`（构建生成） | 一页全景制高点、五重透镜综合研判、零依赖离线交互图谱 |
| Layer 2 · 分期编年档案 | `epochs/01-genesis-and-foundations.zh.md`、`epochs/02-unification-sprint-cutover.zh.md`、`epochs/03-post-v1-and-astra-era.zh.md` | 2021–2026-12-16 全史十期转折点、提交/标签/模型谱系与得失复盘 |
| Layer 3 · 分域资产台账 | `ledgers/papers-49.zh.md`、`ledgers/lean-pre-v1.zh.md`、`ledgers/lean-post-v1.zh.md`、`ledgers/experiments-and-subsystems.zh.md`、`ledgers/dead-ends-and-retractions.zh.md`、`ledgers/cross-model-review.zh.md` | 逐项核验台账、红牌禁区登记与跨模型独立审阅 |
| Layer 4 · 结构化数据与构建 | `data/schema.md`、`data/epochs.json`、`data/papers.json`、`data/lean_pre_v1.json`、`data/lean_post_v1.json`、`data/experiments.json`、`data/subsystems.json`、`data/dead_ends.json`、`build_atlas.py` | 原始结构化源数据 + 合并产物 `data/lean.json` 与 `data/atlas.json` |

构建命令（仓库根目录运行，纯 Python 3.11+ 标准库，安全兼容 `python3 -B -O`）：

```bash
python3 -B -O history/archaeology/build_atlas.py --strict
```

---

## 2. 四级统一估值标尺（`grade`）

每个资产项必须给出单一 `grade` 评级，并在 `value_verdict` 中明确说明评定依据与**前提边界或失效模式**：

| 等级 | 中文标签 | 判定标准 | 典型边界与反偏差校验 |
|---|---|---|---|
| `A` | **真珍珠 · 经源码/实证核验站得住** | 具备实质非平凡数学定理、真实外部实证/GPU/生物/硬件结果、被真正搞清楚的动力学机制、经受过反例考验的系统性智慧、承重级跨领域桥接或经实测可运行的核验工具；且明确标出前提边界。 | **防怀旧**：不能只因体量大、名称宏大或位于 `archive/v1-final` 就评 `A`。<br>**防苛刻**：只要非平凡核心与外部实证确实站得住，不因历史旧名或所在分支被归档而降格。 |
| `B` | **有真核但有病灶 · 可定向提炼，不可照搬** | 确有真实可取的内核（算法、构造、桥接雏形、部分有效实测或工程资产），但伴随明显病灶：过度宣称/宏大标题、偏离主线深挖、脱离主干碎片化、或存在未清偿的技术/证明债务。 | 必须在 `value_verdict` 拆清「哪部分是真核」与「哪部分是病灶」，避免整包照搬或一棍子打死。 |
| `C` | **阶段脚手架 / 已被上位替代 · 留档备查** | 过渡期脚手架、过程记录、早期探索性草稿、已被更强上位构造/主干定理覆盖的前身版本。本身无致命造假，但在当前状态下不再值得继续投入。 | 与 `D` 的分界：**过时或被替代记 `C`，不记 `D`**；`C` 保留为历史脉络与追溯依据。 |
| `D` | **无价值 / 过家家 / 已证伪 / 死胡同 · 禁止重踩** | 满足以下任一硬条件：① 将结论内置于前提的同义反复（「过家家」）；② 脱离现实约束的有限玩具模型微循环（如纯 `by decide` 玩具堆砌）；③ 已被现实数据或严格反例证伪；④ 失控的合成循环或无停止条件的自我繁殖产物。 | 记 `D` 必须附带**可核验的失效机制或反例锚点**，纳入红牌登记以防后来会话重踩。 |

---

## 3. 处置标签（`action`）

每个资产项对应一个可执行的处置标签：

| `action` | 中文含义 | 适用情形 |
|---|---|---|
| `keep` | **留存维护** | 位于当前 `HEAD` 且具备实质价值的核心主干、可运行工具、旗舰论文或高价值实证记录。 |
| `harvest` | **定向提炼** | 具备可复用真核（`A` 或 `B`），但当前处于归档（`archive/v1-final`）、抢救区（`refs/salvage/*`）、孤立分支或噪声目录（如 `direction-review/*`）中，需要带着前提边界定向提取。 |
| `archive_ref` | **归档备查** | 保留在历史标签/磁盘作为引用依据、里程碑对照或审计记录；不主动移植，也不继续扩展。 |
| `freeze_retire` | **冻结退场** | 红牌死胡同、失控影子目录、已证伪构造或明确退场债务；立即停止扩展，禁止将其作为后续工作的默认前提。 |

常见组合参考（允许在 `value_verdict` 充分说明理由时出现例外）：
- `A` + `HEAD` → `keep`；`A` + `archive/v1-final` / `refs/salvage` / 影子目录 → `harvest` 或 `archive_ref`。
- `B` → 视提炼性价比取 `harvest`、`keep`（需标明待清债务）或 `archive_ref`。
- `C` → `archive_ref`（极少数已成维护负担的旧脚手架可取 `freeze_retire`）。
- `D` → `freeze_retire`（仅极少数作为公开证伪反例留档的实验记 `archive_ref` 并在判词中标注不可复用）。

---

## 4. 五重历史透镜（`lenses`）

回应 Ren 贯穿 2021–2026-12-16 全史的五个核心问题。每个资产项的 `lenses` 字段为数组，可含 `0` 至 `5` 个键（若不体现任何透镜，填空数组 `[]`）：

| 键值 | 中文名 | 对应原问 | 收录标准 |
|---|---|---|---|
| `truth` | **真知 / 道理** | 发现了哪些真正站得住的道理、边界或定理？ | 经得起前提审查、量词还原与反例考验的非平凡结论（包含两条铁律 `验 ⊭` 与 `独 ⊭` 等核心边界）。 |
| `farthest` | **走到最远** | 在哪些具体方向上走到了最深的前沿？ | 在数学形式化、物理/量子/引力、统计学习、真实 GPU/生物/硬件实验或语言编译工程上达到的最高真实深度。 |
| `connection` | **把东西连接起来** | 哪些跨领域或跨层连接是真正承重的？ | 实质性的结构/语义桥接（如共享核心构造、Lean↔《文》↔执行器校验链），排除仅靠重命名或结尾口号拼贴的伪连接。 |
| `wisdom` | **系统性智慧** | 沉淀出哪些方法论、架构或协作治理智慧？ | 从成败中提炼的可迁移判断原则（如预注册、反过家家、停止规则、制度失忆教训、跨模型互审）。 |
| `dynamics` | **把一种动态搞清楚** | 哪些具体动力学机制被真正搞清或证伪？ | 揭示了「什么条件改变轨迹走向、代价落在谁身上、何处不可逆」的清晰机制（无论来自数学证明还是真实实验/关键证伪）。 |

---

## 5. JSON 数据契约

### 5.1 七份分域资产源数据

适用于：
- `data/papers.json`（`section: "papers"`）
- `data/lean_pre_v1.json`（`section: "lean_pre_v1"`）
- `data/lean_post_v1.json`（`section: "lean_post_v1"`）
- `data/experiments.json`（`section: "experiments"`）
- `data/subsystems.json`（`section: "subsystems"`）
- `data/dead_ends.json`（`section: "dead_ends"`）
- `data/lean_retired.json`（`section: "lean_retired"`）

顶层封装对象：

```json
{
  "section": "papers",
  "generated_at": "2026-12-16",
  "snapshot_commit": "36e7c10268",
  "summary": {
    "notes": "分域摘要统计（可选扩展键值）"
  },
  "items": [
    {
      "id": "paper-01-example",
      "title": "简明中英双语标题",
      "era": "E3",
      "date": "2026-11-08",
      "domain": "alignment",
      "kind": "paper",
      "grade": "A",
      "action": "keep",
      "location": "HEAD:docs/papers/example.md",
      "metrics": "1200 LOC, 14 thms, 0 axioms",
      "what_it_did": "1-3 句具体说明实际证明、实测或构建了什么。",
      "value_verdict": "为何给此 A/B/C/D 评级，写清前提边界或失效模式。",
      "lenses": ["truth", "wisdom"],
      "evidence": [
        "commit:36e7c10268",
        "HEAD:formal/Dao/Core/FiniteLog.lean:1-40"
      ]
    }
  ]
}
```

#### 字段约束与合法枚举值

1. **必填字段（14 项）**：`id`、`title`、`era`、`date`、`domain`、`kind`、`grade`、`action`、`location`、`metrics`、`what_it_did`、`value_verdict`、`lenses`、`evidence`。
2. **唯一性**：`id` 在**全部七份资产文件合并后**必须全局唯一。推荐使用稳定前缀（`paper-`、`lean-pre-`、`lean-post-`、`exp-`、`sub-`、`DE-`、`RET-`）。
3. **合法枚举**：
   - `era`（11 项）：`pre-repo` | `E1` | `E2` | `E3` | `E4` | `E5` | `E6` | `cutover` | `post-v1-early` | `astra-era` | `post-cutover`
   - `domain`（12 项）：`alignment` | `foundation` | `formal-core` | `learning-ml` | `physics-quantum` | `physics-spacetime` | `biology-ecology` | `cognition-affect` | `language-wen` | `mirror-runtime` | `methodology` | `meta-process`
   - `kind`（8 项）：`paper` | `lean-pkg` | `lean-module` | `shadow-dir` | `experiment` | `subsystem` | `salvage` | `dead-end`
   - `grade`（4 项）：`A` | `B` | `C` | `D`
   - `action`（4 项）：`keep` | `harvest` | `archive_ref` | `freeze_retire`
   - `lenses` 元素（5 项）：`truth` | `farthest` | `connection` | `wisdom` | `dynamics`
4. **`location` 前缀规范**：
   - 当前主干文件：`HEAD:<repo-relative-path>`
   - 切仓前只读归档：`archive/v1-final:<archive-relative-path>`
   - 抢救分支对象：`refs/salvage/<ref>:<path>`
   - 其他分支/工作树：`branch:<branch-name>` 或 `branch:<branch-name>:<path>`
5. **`evidence`**：非空字符串数组，列出可核验的提交哈希、标签名、`git show` 路径或 `file:line` 锚点。
6. **红牌新鲜度、分类、规则映射与追加式日志（`status*` / `archetype` / `evidence_commit` / `failure_class` / `rules` / `log[]`）**：
   - 规范编号红牌 ID 正则（与 `docs/KEYS.toml`、`build_atlas.py`、`query.py`、`cutover_verify.py` 统一）：`^DE-(?:0[1-9]|[1-9]\d+)$`（拒绝 `DE-0`、`DE-1`、`DE-00`、`DE-048` 等非规范补零或单位数写法）。
   - `status`（规范编号红牌必填）：`standing` | `narrowed` | `resolved`（`resolved` 必带 `resolved_by`；`narrowed` 必带 `status_detail`）。
   - `status_as_of`（规范编号红牌 **必填**，顶层与 `log[].commit` 同规）：必须为本地可解析的不可变小写十六进制 git commit SHA（10–40 位），禁止使用浮动分支名如 `"main"` 或未解析标签。
   - `archetype`（`dead_ends.json` 规范编号红牌 **必填**，6 选 1）：`baked_in_premises_and_vacuity` | `toy_model_and_meta_guojiajia_loops` | `synthetic_overiteration_and_metric_drift` | `real_world_empirical_defeats` | `engineering_hollowness_and_packaging_inflation` | `cutover_and_governance_pathologies`。
   - `evidence_commit`（`DE-45+` 钉死证据快照，10–40 位小写十六进制 git commit SHA，且须为 `HEAD` 祖先）：`cutover_verify.py` 在 `evidence_commit` 处校验每条 `HEAD:` 证据路径（仅在省略 `evidence_commit` 时回退至 `status_as_of`）；`atlas.json` 与 `dead_ends.json` 逐字段核对 `archetype` 与 `evidence_commit` 一致性。
   - `status_note` / `resolved_by` / `status_detail` / `rules_note`（可选非空字符串）。
   - `failure_class`（可选，纯治理卡如 `DE-32`/`DE-33` 可省略或为 `null`）：`A`、`B`、`C` 或其 `+` 组合（如 `B+C`、`C+A`）。
   - `rules`（可选，与 `docs/RED-LINES.zh.md` 详则 `basis:` 及顶部快速扫描索引 `依据` 三方双向对应）：`^RL-(?:0[1-9]|[1-9]\d+)$` 字符串数组。
   - `log`（可选，**只追加不删改**；由 `cutover_verify.py` 对 `--diff-range` 基线强制前缀校验）：对象数组，每项含必填 `date`（非空字符串）、`commit`（10–40 位小写十六进制 commit SHA）、`kind`（`fold` | `correction` | `counterevidence` | `status`）、`note`（非空字符串），以及可选 `ref`、`class`、`residual_defect`。**硬约束**：当 `kind == "correction"` 时，必须提供非空 `residual_defect`（反免疫必答题：剥离一切不可能性定理引用后，仍存在的经验失败或测量缺陷是什么）。
   - `summary.by_archetype`：由逐条 `items[].archetype` **自动派生**；`build_atlas.py` 与 `cutover_verify.py` 均强制校验严格非负整数键值及**逐键精确相等**（不仅校验总和等于 `len(items)`）。
   - 运行时 `DE-30` 边界 lint（`check_runtime_de30_boundary_lint`）：默认 `require_all_targets=True`（fail-closed）；若归档、移动或删除 `RUNTIME_DE30_SCAN_TARGETS` 中列出的任何 `mirror/` 或 `wen/scripts` 目标路径，必须在同一次改动内同步更新 `RUNTIME_DE30_SCAN_TARGETS`。
7. **可选扩展字段**：允许按需附加领域元信息（如 `lineage`、`species`、`pass_defeat`、`notes`、`related_paths`、`history_path`），`build_atlas.py` 在校验必填项与枚举后会完整透传至 `atlas.json`。

### 5.2 分期时间线文件（`data/epochs.json`）

```json
{
  "section": "epochs",
  "generated_at": "2026-12-16",
  "snapshot_commit": "36e7c10268",
  "items": [
    {
      "id": "epoch-01-pre-repo",
      "code": "pre-repo",
      "title": "前仓库创世纪",
      "date_range": "2021-05 → 2026-08",
      "commits_fp": 0,
      "commits_all": 0,
      "dominant_models": ["Human / early notes"],
      "key_tags_commits": ["pre-git"],
      "original_question": "最初追问的核心问题",
      "what_was_built": "实际产出的核心材料与雏形",
      "turning_point_trigger": "触发进入下一期的事件或发现",
      "gained": "本期真正获得的资产与认知",
      "lost_or_debt": "本期遗留的债务、盲区或损失",
      "grade_mix": {"A": 0, "B": 0, "C": 0, "D": 0},
      "dossier_path": "epochs/01-genesis-and-foundations.zh.md"
    }
  ]
}
```

- `code` 应严格对应 `era` 枚举的 10 个分期代码，顺序从 `pre-repo` 到 `astra-era`。
- `dossier_path` 为相对于 `history/archaeology/` 的有效 Markdown 路径。

### 5.3 构建产物（由 `build_atlas.py` 自动生成）

- `data/lean.json`：合并 `lean_pre_v1.json` 与 `lean_post_v1.json`，逐条附加 `source_section`、`location_bucket` 与 `history_path`（当对应归档/抢救资产已解包至 `history/pieces/` 时），并输出合并汇总统计。
- `data/atlas.json`：合并 `epochs.json` 与全部六份资产文件，自动对照 `history/pieces/MANIFEST.json` 为已解包资产附加可直达的 `history_path`，并计算精确计数矩阵（`by_section`、`by_era`、`by_domain`、`by_kind`、`by_grade`、`by_action`、`by_lens`、`by_location_bucket`、`in_history_pieces` 及各维度与 `grade` 的交叉计数），供离线视图及后续自动化脚本复用。
- `index.html`：单文件离线交互式图谱，直接内嵌完整 `atlas.json` 数据（零外链 CDN/字体/脚本，可直接通过 `file://` 打开）。

---

## 6. `cutover_verify.py` 链接安全与卫生硬约束

`wen/scripts/cutover_verify.py` 将所有 `docs/**/*.md` 视为规范公开文档（`allow_retired_escape=False`），任何失效相对链接均为硬失败。所有编写与维护本图谱的作者及脚本必须遵守以下规则：

1. **现存文件才可写相对 Markdown 链接**：指向当前 `HEAD` 磁盘上真实存在的文件（如 `../../formal/Dao/Core/Kernel/FiniteLog.lean` 或 `epochs/01-genesis-and-foundations.zh.md`）。
2. **归档/抢救路径严禁写成 Markdown 链接**：指向切仓前已退场前缀（`theories/`、`_process/`、`tools/`、`experiments/`、`drafts/`、`daoli/`、`sources/`、`papers/`、`palomar/`、`worldbuilding/`、`spec/`、`wen/wen-core/`）或 `archive/v1-final`、`refs/salvage/*` 的引用，必须写成**纯行内代码**并带显式引用前缀，例如 `` `archive/v1-final:papers/CATALOG.json` `` 或 `` `git show archive/v1-final:papers/CATALOG.json` ``。
3. **关键正则陷阱（务必规避）**：`cutover_verify.py` 的 `check_relative_links` 仅跳过三反引号围栏代码块，**不会跳过行内单反引号**。因此，哪怕是举例说明「不要写指向旧路径的链接」，也必须放在三反引号围栏内：

```markdown
<!-- 正确：归档路径用纯行内代码与显式前缀 -->
参见 `archive/v1-final:papers/CATALOG.json` 与 `refs/salvage/37papers-remediated-20261210:papers/`。

<!-- 禁止：切勿在围栏外写成相对 Markdown 链接 -->
[CATALOG](papers/CATALOG.json)
[exp](experiments/EX1/README.md)
```

4. **零密钥样式字符串**：不得包含任何匹配私钥块、AWS/GitHub/OpenAI/Anthropic/Google API Key 正则的字符串（`check_secrets` 会全仓扫描）。
5. **Python 工具卫生**：`build_atlas.py` 仅使用 Python 3.11+ 标准库，安全运行于 `python3 -B -O`（零裸 `assert`，零浮点字面量）。
