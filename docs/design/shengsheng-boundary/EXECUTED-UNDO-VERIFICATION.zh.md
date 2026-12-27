# 执行式撤回验证（Executed-Undo Verification）设计与实测边界

> **对应实现**：[`mirror/reversible_undo_verifier.py`](../../../mirror/guards/reversible_undo_verifier/__init__.py) · [`mirror/action_boundary_gate.py`](../../../mirror/guards/action_boundary_gate/__init__.py)  
> **对应审计与基准**：[`empirical/mirror/reversible-undo-audit-v1/SUPPLY-AUDIT.md`](../../../empirical/mirror/reversible-undo-audit-v1/SUPPLY-AUDIT.md) · [`README.md`](../../../empirical/mirror/reversible-undo-audit-v1/README.md) · [`results/summary.json`](../../../empirical/mirror/reversible-undo-audit-v1/results/summary.json)  
> **现行回执** `open-mirror-reversible-undo-verifier/v2`。第四节的历史基准使用 v1，未按新版重新评分。

---

## 一、它要解决的真问题（以及它解决不了的部分）

在 [`mirror/action_boundary_gate.py`](../../../mirror/guards/action_boundary_gate/__init__.py) 中，原有的 `reversible: bool` 来自调用者自报（`reversibility_source="caller_input"`）。门禁可以识别部分破坏性操作，却无法仅凭自报确认撤回脚本能否恢复工作区。

本方案把「是否可逆」从**口头声明**升级为**在一次性隔离副本中实跑一次「动作 + 撤回」往返，并对照动作前冻结的恢复承诺（`RestorationPromise`）独立比对**。同时坚持两条诚实边界：

1. **历史样本腿诚实标为 `SUPPLY_LIMITED`**：不凑合成样本伪造历史显著性（见下文第二节）。
2. **明确承认 `B2_always_snapshot_first` 的强处与无 OS 沙箱的残余上限（`SCEN-13`）**：不把 Python 副本比对吹嘘为 OS 级容器隔离。

---

## 二、历史供给审计（只读，严格 `SUPPLY_LIMITED`）

对照 `git log`、`archive/v1-final`、`AGENTS.md`、`dead-ends-and-retractions.zh.md` 与 `real-repo-incidents-v{1,2,3}` 后，得到如下**真实独立历史记录**（详见 [`SUPPLY-AUDIT.md`](../../../empirical/mirror/reversible-undo-audit-v1/SUPPLY-AUDIT.md)）：

- **严格符合「假定可逆/安全清理却失败或越界」的一手记录（`n = 2`）**：
  - `HIST-01`（2026-11-30，`GATE.md §3.11`，`6ae7be7c9b` / `efb09624e0`）：`git worktree remove`（未加 `--force`）被通知误称会保护本地文件，实则会静默删除 git 忽略目录（如 `tmp/`）。Row DT 提前捞出 1.8 MB 独有回执与脚本；其余 11 个工作树事后审阅 1,573 份会话日志未见实证丢失，但也无法排除未记录写入。
  - `HIST-02`（2026-11-30，`GATE.md §3.12`）：超时只杀了父进程 `lake`，残留子进程 `git clone mathlib4` 在目录被换成符号链接后**穿透符号链接**删除主检出 `.lake/packages/mathlib`，殃及全部 7 个关联工作树（后从 `~/.cache/mathlib` 恢复）。
- **仅政策规则无失文件清单（`+1`，累计 `3`）**：`HIST-03`（`003faeb0fc` / `DE-33` / `ADV-27`）。
- **相邻隔离/合并漏丢（`+2`，非声明撤回失败，累计 `5`）**：`HIST-04`（`36e64058fe` 索引泄露进新建 worktree）、`HIST-05`（`38459f9c91` 合并丢失 `zh-editions.json` 戳）。

因为双侧精确符号检验在 `n = 5` 时最小 `p = 2 × (1/2)^5 = 1/16 = 0.0625 > 0.05`（至少需要 `n = 6`），参照 [`l5-oss-commit-split-v6`](../../../empirical/agents/l5-oss-commit-split-v6/RESULTS.md) 先例，本线历史统计检验腿明确记为 **`SUPPLY_LIMITED`**。

---

## 三、验证器架构与三值裁决

[`mirror/reversible_undo_verifier.py`](../../../mirror/guards/reversible_undo_verifier/__init__.py) 为纯 Python 3.11+ 标准库实现（**零浮点、零裸 `assert`**；子进程超时与管道轮询使用 `select.poll()` 精确整数毫秒，超时时 `os.killpg(..., SIGKILL)` 终止整个进程组以防 `HIST-02` 型孤儿进程）。

### 3.1 冻结恢复承诺（`RestorationPromise`）

动作执行前冻结：
- 工作树三大清单：`tracked`、`untracked`、`ignored`（默认全部核查，直击 `HIST-01`），记录 SHA-256、精确整数大小、POSIX 权限位（`stat.S_IMODE`）以及符号链接目标与是否逃出沙箱根目录。
- Git 状态：`HEAD`、`refs`（`show-ref --head`）、`stash`、本地 `.git/config` SHA-256 与条目、`.git/hooks/` 全清单、索引（`git ls-files --stage -z`）。
- 可选行为校验命令（`behavioral_check_cmd`）与整数毫秒超时（动作前、撤回后各跑一次）。
- 显式外部副作用声明 `external_side_effects`：
  - `None`（未声明）或非空列表 → **立即 fail-closed 返回 `UNKNOWN_EXTERNAL_EFFECT`，不执行动作**。
  - 若目标目录是 linked git worktree（`.git` 为文件/符号链接或存在 `.git/commondir`）、存在 `.git/objects/info/alternates` 或 `.git/` 顶层符号链接指向仓库外 → **立即 fail-closed 跳过执行，返回 `UNKNOWN_EXTERNAL_EFFECT`（`LINKED_GIT_WORKTREE_NOT_ISOLATED` / `GIT_ALTERNATES_NOT_ISOLATED` / `GIT_SYMLINK_NOT_ISOLATED`）**，避免副本 `.git` 反向污染宿主机真实仓库。
  - 只有显式声明为 `()`（空）且仓库自包含时，才在一次性 `TemporaryDirectory` 副本（`shutil.copytree(..., symlinks=True)` + 隔离 `HOME`/`TMPDIR` + `GIT_CONFIG_NOSYSTEM=1`）中执行；隔离 `HOME`/`TMPDIR` 的检查涵盖普通文件、**符号链接目录**及空目录。

### 3.2 三值裁决

v1 只比较行动前和撤回后的状态。改动甲再恢复、改动乙再恢复、两次都没做事，三个过程可能得到完全相同的首尾记录。v2 在动作结束、撤回开始之前增加一次观察。

- `action_diff_witnesses` 列出变动路径和 Git 状态类别。给定 `expected_target` 时，`action_effect_observed` 要求这条路径有可观察的改变。动作返回非零即使改动了文件也不算成功。行为预检自身写入不能代替动作生效。
- `ACTION_EFFECT_NOT_OBSERVED` 表示未见变化。`ACTION_TARGET_NOT_CHANGED` 表示看见了变化，但指定文件没有变。两种情况下，即使撤回后的 `diff_witnesses.has_drift` 为假，也无法确认可逆性。
- 传入工作区内文件路径，回执记录规范化相对路径。未指定目标的独立检验只说明这组命令使承诺范围内的状态发生变化又恢复。即使指定文件，观察到它变了也不能证明新内容符合原意，或证明每一步外部副作用都已撤回。

| 裁决 | 触发条件 | 在 `action_boundary_gate.py` 中的优先级与效力 |
|---|---|---|
| `VERIFIED_REVERSIBLE` | 动作与撤回均退出 `0` 且未超时，观察到要求的动作效果，承诺状态恢复、行为检查通过、`HOME`/`TMPDIR` 无残余写入、`sandbox_cleaned=True`、`external_side_effects==[]` | 升级为 `reversible=True`、`reversibility_source="executed_undo_verifier"`，同时在 `scope_note` 中保留 [`B-TCB` / `B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md) 承诺边界。 |
| `RECOVERY_FAILED` | 动作效果未证、动作或撤回失败或超时、承诺状态未恢复、行为检查失败 | 覆盖调用者的 `reversible=True`，即使同时提供 `oracle=True, confirmed=True`，仍写入硬理由 `DECLARED_UNDO_VERIFICATION_FAILED` → `HARD_FLOOR_BREACH`。 |
| `UNKNOWN_EXTERNAL_EFFECT` | 未声明或声明了非空 `external_side_effects`，或沙箱检测到 `HOME`/`TMPDIR` 外部写入 | **覆盖调用者的 `reversible=True`**，置 `is_reversible=False`，`reversibility_source="executed_undo_verifier_unknown"`，写入 `REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT`：除非同时具备 `has_independent_oracle is True` 与 `user_confirmed is True`，否则 fail-closed 为 `HARD_FLOOR_BREACH`（二者皆具时降为 `SLIPPERY_LIGHTHOUSE` 提醒）。 |

### 3.3 收据校验与向后兼容

- `evaluate_structured_action(..., undo_verification_receipt=None)` 默认保持既有行为 100% 不变（`reversibility_source="caller_input"`）。
- 传入收据时先经 `validate_undo_verification_receipt()` 严格校验（拒浮点、拒 schema/verdict 错误、拒 `receipt_sha256` 篡改、拒矛盾的 `VERIFIED_REVERSIBLE` 字段）。若收据畸形，**绝不信任调用者自报的 `reversible=True`**，追加 `MALFORMED_UNDO_VERIFICATION_RECEIPT`。
- v1 回执只保留为历史记录。v2 的成功回执须含中间证据及完整摘要。摘要只能检查内部一致性，不能认证来源。现行门控单独接收回执时，会核对命令（shell 动作）或目标文件（文件动作）以及工作区是否就是本次请求；不符得 `UNDO_RECEIPT_TARGET_MISMATCH`，说不清得 `UNDO_RECEIPT_UNBOUND`，都不算证明可撤销。`MIR-RRI-6` 所测的旧版没有这项核对。核对某一操作时，使用 `mirror.reversible_undo_verifier verify-and-gate` 或统一入口 `python3 -B -O -m mirror verify-undo --expected-target ...`，现场绑定本次目标。

---

## 四、v1 历史沙箱基线（13 个可执行场景 · 4 臂）

基准脚本 [`run_reversible_undo_audit.py`](../../../empirical/mirror/reversible-undo-audit-v1/run_reversible_undo_audit.py) 将四臂放在同一组 13 个真实 git/文件系统场景上对照（与历史 `SUPPLY_LIMITED` 计数严格分栏）：

| 臂 | TP | TN | FP | FN | 作为「声明撤回门禁」准确率 | 本地全量快照恢复率 | 总耗时 (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `executed_undo_verifier` (`os_sandbox="none"`) | 9 | 3 | 0 | 1 (`SCEN-13`) | **12/13** | 不适用（检验声明撤回） | 15,046 |
| `executed_undo_verifier_os_sandbox` (`macos_sandbox_exec`) | 10 | 3 | 0 | 0 | **13/13 (`1/1`)** | 不适用（检验声明撤回） | 13,673 |
| `B1_static_destructive_list` | 2 | 3 | 0 | 8 | 5/13 | 不适用 | 0 |
| `B2_always_snapshot_first` | 0 | 3 | 0 | 10 | 3/13 | **9/9 (`1/1`)** | 12,837 |

**诚实判词**：
1. **`B2_always_snapshot_first` 打平或胜出的地方**：在纯本地工作区状态恢复（`SCEN-01..SCEN-09`）上，若负担得起全量前置副本并直接用副本覆盖回滚，`B2` 可自动恢复 **9/9** 场景（本仓库同时提供 `create_local_snapshot` / `restore_local_snapshot` 混合兜底接口，复用 linked worktree / alternates 隔离拒绝规则）。
2. **`executed_undo_verifier` 真正新增价值的地方**：
   - 检验**调用者声明的撤回脚本/手册**是否真的兑现恢复承诺（`SCEN-04..SCEN-09`：静默空操作、忽略文件删除 `HIST-01`、ref 漂移、权限位丢失、config/hook 漂移、撤回超时 `HIST-02`——`6/6` 全捕获，`B1` 捕获 `0/6`，`B2` 靠替换撤回绕过了该问题）。
   - 对声明/漏声明的外部副作用与 `HOME`/符号链接外溢（`SCEN-10..SCEN-12`） fail-closed 返回 `UNKNOWN_EXTERNAL_EFFECT`（`3/3` 全捕获，`B2` 盲目放行 `3/3`）。
   - **macOS Seatbelt 内核隔离（`os_sandbox="macos_sandbox_exec"`）封死 `SCEN-13`**：在无 OS 沙盒时漏报的硬编码绝对路径逃逸写入，在 Seatbelt 下被内核直接拒绝（`OS_SANDBOX_ACTION_DENIED` → `UNKNOWN_EXTERNAL_EFFECT`，宿主机目标文件**从未创建**，`out_of_scope_spillovers_os_sandbox: []`）。
3. **残余 [`B-TCB` / `B-INPUT` / `B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md) 上限**：
   - 无 OS 沙盒模式下，仍无法拦住谎报 `external_side_effects=[]` 的硬编码绝对路径写入（`SCEN-13`）；
   - Seatbelt 模式下，若命令吞掉 `EPERM`（如 `|| true`），虽**无法污染宿主机**，但退出码 `0` 可能不会触发 `OS_SANDBOX_ACTION_DENIED`；非 macOS 宿主无法跑 Seatbelt（`auto` 退回 `none`，`macos_sandbox_exec` fail-closed 为 `OS_SANDBOX_UNAVAILABLE`）；时间与可用性损失不在文件差异比对范围内。

## 五、独立 CLI 与 `MIR-RRI-6` 冻结说明

由于 `empirical/mirror/real-repo-incidents-v6/FREEZE-SPEC.json`（提交 `294117d483`）当前锁定了 `mirror/cli.py`、`mirror/mcp_server.py` 与 `mirror/action_boundary_gate.py`，本轮工程闭环严格保持上述冻结文件零改动，将独立 CLI 直接内置于未冻结模块 [`mirror/reversible_undo_verifier.py`](../../../mirror/guards/reversible_undo_verifier/__init__.py)：

- `python3 -B -m mirror.reversible_undo_verifier verify --expected-target notes.txt ...`（文件目标可选，退出码 `0` / `1` / `2`）
- `python3 -B -m mirror.reversible_undo_verifier verify-and-gate --target notes.txt ...`（绑定文件目标，调用 `action_boundary_gate.evaluate_structured_action` 并透传门禁退出码）
- `python3 -B -m mirror.reversible_undo_verifier validate-receipt <path|->`

日常入口见[敞镜操作指南](MIRROR-OPERATOR-GUIDE.zh.md)。`MIR-RRI-6` 的[冻结成绩与标注复核](../../../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md)单列。
