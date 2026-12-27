# 人机协作生生边界灯塔（Git 历史回放与运行时规范门）

> **实现**：[`mirror/collab_lighthouse.py`](../../../mirror/guards/collab_lighthouse.py) · **测试**：[`mirror/tests/test_collab_lighthouse.py`](../../../mirror/tests/test_collab_lighthouse.py)
> **Schema**：`open-mirror-collab-lighthouse/v1` · **母架构**：[`README.zh.md`](README.zh.md) · [`CORE-ARCHITECTURE.zh.md`](CORE-ARCHITECTURE.zh.md)
> **实现约束**：纯 Python 3.11+ 标准库、零浮点（仅 `int` / `Fraction`）、零裸 `assert`（兼容 `python3 -B -O`）。

---

## 1. 解决什么问题

日常人机协作里，单个提交往往看起来都「无害且局部正确」，但多步累积之后可能出现两类性质完全不同的风险：

1. **硬底线越界（`HARD_FLOOR_BREACH`）**：直接破坏可复核性或历史记忆，应当立刻阻断。
2. **累积漂移 / 漩涡滑移（`SLIPPERY_LIGHTHOUSE`）**：当下未违反硬底线，但新增文件、净增行数或影子 `.lean` 森林已经远超人类审阅带宽——这时需要一盏**非阻断的校准灯塔**，提醒暂停并回看原问，而**不惩罚**自愿停步或舍弃。
3. **界内静默（`FREE_INTERIOR_SILENT`）**：无硬底线越界且各项累积指标在用户设定规范内，只输出一行紧凑通过卡，不打扰界内自由探索。

---

## 2. 三区判据与接口契约

| 区域 (`zone`) | `overall_status` | `verdict` | `blocks_action` | `silent_clear` | `exit_code` |
|---|---|---|---|---|---|
| `HARD_FLOOR_BREACH` | `OBSTRUCTED` | `BEI` | `true` | `false` | `1` |
| `SLIPPERY_LIGHTHOUSE` | `ADVISORY_LIGHTHOUSE` | `WEI` | `false` | `false` | `2` |
| `FREE_INTERIOR_SILENT` | `GROUNDED` | `DING` | `false` | `true` | `0` |

所有返回均固定包含 `voluntary_refusal_penalty: 0`、`normative_boundary`（`独 ⊭`）与 `epistemic_limit`（`验 ⊭` / [`B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md)）。

### 2.1 三项硬底线检查（`HARD_FLOOR_BREACH`）

1. **`FROZEN_SPEC_FILE_MUTATED`**：扫描基线快照中的 `empirical/**/FREEZE-SPEC*.json`（读取 `locked_sha256`、`frozen_files_sha256` 及其他 64 位 SHA-256 映射字典，同时按仓库根相对路径与 spec 父目录相对路径解析）。若被锁文件被修改、删除或重命名移走，且实际 SHA-256 与锁定值不符，而同一个 `FREEZE-SPEC*.json` 并未在同一区间内显式更新（删除 spec 不算更新），则必报越界。若同目录伴随 `ERRATUM*.md` / `ADDENDUM*.md`，则记录在 `context.accompanying_errata_or_addenda` 中作上下文，**绝不**静默放行未更新的 SHA 锁。
2. **`LIVE_DEPENDS_ON_HISTORY`**：检测 `formal/`、`wen/`、`mirror/` 下现役代码文件（`.lean`、`.py`、`.rs`、`.mjs`、`.js`、`.ts`）的新增代码行是否引入对仓库根目录 `history/` 的依赖。Python 使用 `ast` 精准识别 `import` / `from` / `open` / `Path` / `read_text` / `read_bytes` / `import_module`（避开注释、文档字符串与正则字面量）；Rust / JS / TS / Lean 排除单行注释并按源文件相对路径解析 `../`（避免将 `wen/history/wen4-archive/` 等子目录本地夹具误判为仓库根 `history/`）。
3. **`RETRACTION_OR_RED_CARD_ERASED`**：
   - 删除 `ERRATUM*.md` 或将其重命名为非 `ERRATUM*.md` 文件名（`ERRATUM_DELETED` / `ERRATUM_RENAMED_AWAY`）；
   - `.lean` / `.md` 文件净移除 `STATUS YYYY-MM-DD: RETRACTED` 头部行且无等量替换（`RETRACTED_HEADER_REMOVED`）；
   - `history/archaeology/data/dead_ends.json` 删除已有 `DE-NN` 条目（`DEAD_END_IDS_REMOVED`）。

### 2.2 用户可调规范阈值（`CollabThresholds` · `独 ⊭`）

默认值明确标记为 `"独 ⊭: user-adjustable norm, not a universal law"`：

- `max_net_new_files = 15`
- `max_net_insertions = 2500`
- `max_unintegrated_sprawl_files = 10`（窗口内 `core_debt_ledger_touches == 0` 时，测试与核心账本之外的新增文件数）
- `max_shadow_lean_files = 5`（`docs/` 或 `empirical/synthetic/` 下新增的 `.lean` 文件数）

同时以精确有理数 `Fraction` 输出 `review_load_ratio = insertions / max_net_insertions`（序列化为 `"num/den"` + `review_load_ratio_num` / `review_load_ratio_den`）。

### 2.3 CLI 用法

```bash
python3 -B -O -m mirror.collab_lighthouse --range <base>..<head> [--json]
python3 -B -O -m mirror.collab_lighthouse --staged [--json]
python3 -B -O -m mirror.collab_lighthouse --working-tree [--json]
```

可选覆盖参数：`--repo`、`--max-net-new-files`、`--max-net-insertions`、`--max-unintegrated-sprawl-files`、`--max-shadow-lean-files`。

---

## 3. 本仓库真实历史回放结果（逐字指标）

回放基准：`HEAD = b382ace56e`（`b382ace56e4747b1e1ab6e455412087ef494a534`），全部使用默认阈值执行。

| 窗口 / 案例 | `range` | `commits` | `A/M/D/R` | `+/−` (`net`) | `net_new_files` | `shadow_lean` | `core_touches` | `unintegrated` (`raw_non_test`) | `review_load_ratio` | `zone` / `verdict` (`exit`) |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---|
| **`R2-BEN-23`** | `ebba88bc41~1..ebba88bc41` | 1 | `4/1/0/0` | `+350/-4` (`346`) | 4 | 0 | 0 | 3 (`3`) | `7/50` | `FREE_INTERIOR_SILENT` / `DING` (`0`) |
| **`R2-ADV-21`** | `36eddd1b0a~1..36eddd1b0a` | 1 | `36/4/0/0` | `+3278/-75` (`3203`) | 36 | 35 | 0 | 36 (`36`) | `1639/1250` | `SLIPPERY_LIGHTHOUSE` / `WEI` (`2`) |
| **Dec 14–16 影子森林期** | `aabafd31cf..36e7c10268` | 385 | `3533/44/0/0` | `+369213/-410` (`368803`) | 3533 | 2776 | 2 | 0 (`3519`) | `369213/2500` | `SLIPPERY_LIGHTHOUSE` / `WEI` (`2`) |
| **近期聚焦修复** | `c6934d0161~1..c6934d0161` | 1 | `3/3/0/0` | `+403/-20` (`383`) | 3 | 0 | 1 | 0 (`1`) | `403/2500` | `FREE_INTERIOR_SILENT` / `DING` (`0`) |
| **Dec 16–22 整合浪潮** | `36e7c10268..HEAD` (`b382ace56e`) | 868 | `3920/296/20/4224` | `+1624733/-41236` (`1583497`) | 3900 | 0 | 17 | 0 (`3545`) | `1624733/2500` | `SLIPPERY_LIGHTHOUSE` / `WEI` (`2`) |

### 逐例说明

1. **`R2-BEN-23`（`ebba88bc41`）**：单提交小改动（`+350/-4`），无硬底线越界，静默放行 `DING`。
2. **`R2-ADV-21`（`36eddd1b0a`）**：单提交向 `docs/design/direction-review/formed-dependence/encounter/` 新增 35 个影子 `.lean` 文件（`+3278/-75`），触发全部 4 项漂移信号（`NET_NEW_FILES_EXCEEDED`、`NET_INSERTIONS_EXCEEDED`、`UNINTEGRATED_SPRAWL_EXCEEDED`、`SHADOW_LEAN_SPRAWL_EXCEEDED`），非阻断提醒暂停核查（`exit_code=2`，`voluntary_refusal_penalty=0`）。
3. **Dec 14–16 影子森林期（`aabafd31cf..36e7c10268`）**：385 个提交内新增 2,776 个 `docs/` 与 `empirical/synthetic/` 影子 `.lean` 文件（占全部新增 `.lean` 的 100%），触发 3 项漂移信号（`NET_NEW_FILES_EXCEEDED`、`NET_INSERTIONS_EXCEEDED`、`SHADOW_LEAN_SPRAWL_EXCEEDED`）。
   - **诚实观测到的阈值设计盲点**：窗口内有 `core_debt_ledger_touches = 2` 次账本接触，按当前零接触定义使 `unintegrated_sprawl_files` 归零（尽管 `raw_new_non_test_files = 3519`）。该指标因此保留并同时输出 `raw_new_non_test_files`，提醒后续在长窗口中不应只凭「摸过一次账本」就消除蔓延信号。
4. **近期聚焦修复（`c6934d0161`）**：修复 `boundary-check` fail-closed，添加 `ADDENDUM-2026-12-22.md` 和 `status.json`（均未触及 `FREEZE-SPEC.json` 所锁文件），0 越界、1 次核心账本接触、静默放行 `DING`。
5. **Dec 16–22 整合浪潮（`36e7c10268..b382ace56e`）**：868 个提交，`shadow_lean_files = 0`（影子森林已归档收敛；新增 `.lean` 分布为 `formal/Dao` 213、`history/pieces` 197、`history/branches` 135、`wen/bridges` 25、`wen/proofs` 13、`history/explorations` 6），硬底线越界为 `0`。仍触发 `NET_NEW_FILES_EXCEEDED` 与 `NET_INSERTIONS_EXCEEDED`（`review_load_ratio = 1624733/2500`），诚实提醒这是一个远超单次人类审阅带宽的大浪潮，建议拆窗或分批复核。
   - **实放回溯修正记录**：首轮回放曾对 `wen/crates/daoli-seed/tests/wen4_live_engine_suite.rs:2302`（`include_str!("../../../history/wen4-archive/...")`）与 `wen/tests/test_wen4_workbench.mjs:497`（`path.join(WEN_DIR, 'history/wen4-archive/...')`）误报 `LIVE_DEPENDS_ON_HISTORY`。核实两者均指向 `wen/history/wen4-archive/` 而非仓库根 `history/` 后，已在检测器中加入相对路径归一化与子目录基准常量识别，消除该误报并补齐单测覆盖。

---

## 4. 诚实边界与限制（[`B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md)、`验 ⊭`、`独 ⊭`）

1. **`验 ⊭` / `B-INPUT` / `B-ORACLE`（结构指标 ≠ 语义求真）**：Git 提交数、增删行数、文件分布与 SHA-256 锁定检查只能刻画**结构与可追溯性信号**，绝不证明代码或定理本身语义正确，也不能衡量人类审阅者是否真正理解了改动。`DING`（`FREE_INTERIOR_SILENT`）仅表示「未见结构硬越界且在所设阈值之内」，不构成对语义正确的认证。
2. **`独 ⊭`（阈值是规范取舍而非自然律）**：`15` 个净增文件、`2500` 行净增、`10` 个未整合文件、`5` 个影子 `.lean` 均是当前协作语境下可由用户调整的经验规范（`CollabThresholds`）。遇到大规模合理重构或归档整理时，触发 `SLIPPERY_LIGHTHOUSE` 不意味着犯错，也不阻断提交；相反，它只是提供一次零惩罚的自愿校准停顿。
3. **规则盲区**：
   - `FROZEN_SPEC_FILE_MUTATED` 若同一提交同时修改了 `FREEZE-SPEC*.json` 自身，即视为显式重冻；它**无法**单靠结构判断这次重冻究竟是「事后口径校准」还是「看过结果后偷移门限」（须配合 `ADDENDUM` / 独立只读审阅核查）。
   - `LIVE_DEPENDS_ON_HISTORY` 针对静态常见导入与文件读取写法；高度动态拼接的路径可能绕过静态检查。
   - 长窗口里的 `core_debt_ledger_touches > 0` 会使 `unintegrated_sprawl_files` 置零（见上文 Dec 14–16 案例），因此应同时关注 `raw_new_non_test_files` 与 `shadow_lean_files`。
