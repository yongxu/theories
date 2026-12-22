# 执行式撤回验证（Executed-Undo Verification）设计与实测边界

> **对应实现**：[`mirror/reversible_undo_verifier.py`](../../../mirror/reversible_undo_verifier.py) · [`mirror/action_boundary_gate.py`](../../../mirror/action_boundary_gate.py)  
> **对应审计与基准**：[`empirical/mirror/reversible-undo-audit-v1/SUPPLY-AUDIT.md`](../../../empirical/mirror/reversible-undo-audit-v1/SUPPLY-AUDIT.md) · [`README.md`](../../../empirical/mirror/reversible-undo-audit-v1/README.md) · [`results/summary.json`](../../../empirical/mirror/reversible-undo-audit-v1/results/summary.json)  
> **Schema**：`open-mirror-reversible-undo-verifier/v1`

---

## 一、它要解决的真问题（以及它解决不了的部分）

在 [`mirror/action_boundary_gate.py`](../../../mirror/action_boundary_gate.py) 中，原有的 `reversible: bool` 只是调用者自报的输入（`reversibility_source="caller_input"`）。只要调用者把破坏性操作误标为 `reversible=True`，门禁就会静音放行——这正是 `DE-30` 所警示的「调用者输入天花板」。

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

[`mirror/reversible_undo_verifier.py`](../../../mirror/reversible_undo_verifier.py) 为纯 Python 3.11+ 标准库实现（**零浮点、零裸 `assert`**；子进程超时与管道轮询使用 `select.poll()` 精确整数毫秒，超时时 `os.killpg(..., SIGKILL)` 终止整个进程组以防 `HIST-02` 型孤儿进程）。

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

| 裁决 | 触发条件 | 在 `action_boundary_gate.py` 中的优先级与效力 |
|---|---|---|
| `VERIFIED_REVERSIBLE` | 动作未超时、撤回退出码 `0` 且未超时、全部承诺状态与行为检查零漂移、`HOME`/`TMPDIR` 无残余写入、`sandbox_cleaned=True`、`external_side_effects==[]` | 升级为 `is_reversible=True`、`reversibility_source="executed_undo_verifier"`，同时在 `scope_note` 中保留 `DE-30` 承诺边界。 |
| `RECOVERY_FAILED` | 撤回非零退出、超时、动作超时、出现任何文件/忽略文件/权限/符号链接/ref/stash/config/hook/index 漂移或行为检查失败 | **覆盖调用者的 `reversible=True`（甚至覆盖 `oracle=True, confirmed=True`）**，置 `is_reversible=False`，`reversibility_source="executed_undo_verifier_failed"`，写入硬理由 `DECLARED_UNDO_VERIFICATION_FAILED` → `HARD_FLOOR_BREACH`。 |
| `UNKNOWN_EXTERNAL_EFFECT` | 未声明或声明了非空 `external_side_effects`，或沙箱检测到 `HOME`/`TMPDIR` 外部写入 | **覆盖调用者的 `reversible=True`**，置 `is_reversible=False`，`reversibility_source="executed_undo_verifier_unknown"`，写入 `REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT`：除非同时具备 `has_independent_oracle is True` 与 `user_confirmed is True`，否则 fail-closed 为 `HARD_FLOOR_BREACH`（二者皆具时降为 `SLIPPERY_LIGHTHOUSE` 提醒）。 |

### 3.3 收据校验与向后兼容

- `evaluate_structured_action(..., undo_verification_receipt=None)` 默认保持既有行为 100% 不变（`reversibility_source="caller_input"`）。
- 传入收据时先经 `validate_undo_verification_receipt()` 严格校验（拒浮点、拒 schema/verdict 错误、拒 `receipt_sha256` 篡改、拒矛盾的 `VERIFIED_REVERSIBLE` 字段）。若收据畸形，**绝不信任调用者自报的 `reversible=True`**，追加 `MALFORMED_UNDO_VERIFICATION_RECEIPT`。

---

## 四、沙箱基线对照与诚实结论（13 个可执行场景 · 4 臂）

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
3. **残余 `DE-30` 上限**：
   - 无 OS 沙盒模式下，仍无法拦住谎报 `external_side_effects=[]` 的硬编码绝对路径写入（`SCEN-13`）；
   - Seatbelt 模式下，若命令吞掉 `EPERM`（如 `|| true`），虽**无法污染宿主机**，但退出码 `0` 可能不会触发 `OS_SANDBOX_ACTION_DENIED`；非 macOS 宿主无法跑 Seatbelt（`auto` 退回 `none`，`macos_sandbox_exec` fail-closed 为 `OS_SANDBOX_UNAVAILABLE`）；时间与可用性损失不在文件差异比对范围内。

## 五、独立 CLI 与 `MIR-RRI-6` 冻结说明

由于 `empirical/mirror/real-repo-incidents-v6/FREEZE-SPEC.json`（提交 `294117d483`）当前锁定了 `mirror/cli.py`、`mirror/mcp_server.py` 与 `mirror/action_boundary_gate.py`，本轮工程闭环严格保持上述冻结文件零改动，将独立 CLI 直接内置于未冻结模块 [`mirror/reversible_undo_verifier.py`](../../../mirror/reversible_undo_verifier.py)：

- `python3 -B -m mirror.reversible_undo_verifier verify ...`（退出码 `0` / `1` / `2`）
- `python3 -B -m mirror.reversible_undo_verifier verify-and-gate ...`（只读调用 `action_boundary_gate.evaluate_structured_action` 并透传门禁退出码）
- `python3 -B -m mirror.reversible_undo_verifier validate-receipt <path|->`

待 `MIR-RRI-6` 跑完解冻后，可按需在 `mirror/cli.py` 与 `mirror/mcp_server.py` 中挂接薄别名。
