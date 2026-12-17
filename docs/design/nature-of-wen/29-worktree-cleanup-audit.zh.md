# `theories` 关联工作树与残留目录只读清理审计（Track 5）

> **日期：** 2026-12-17  
> **审计基线：** `/Users/ren/theories`（`main @ a1fe51a979`）· 卷 `/System/Volumes/Data` 当前可用空间 **`30Gi`**（已用 `825Gi` / `926Gi`，使用率 `97%`）  
> **严格只读声明：** 本次审计严格遵守 [`AGENTS.md`](../../../AGENTS.md) 保留工作现场与只读边界——**初版审计未执行任何删除**；后续经协调推进，仅执行了下列零工作树破坏的缓存释放与快照保护，**全部 3 个已登记 git 链接工作树（第 `12`–`14` 项）仍完整保留，待 Ren 逐项批示后再决定是否卸载**。
> **已执行的安全缓存释放回执（2026-12-17）：**
> 1. 第 `1–10` 项无 `.git` 空占位目录（`28 KiB`）与第 `11` 项无 `.git` 的 `wen4-lanes-target` Cargo 缓存（`1.74 GiB`）已安全清理；
> 2. 第 `14` 项内被 `.gitignore` 忽略的可重建 `formal/.lake/` 缓存（`6.9 GiB`）已安全清理（`organizing-action` 工作树、分支与 7 个提交完整保留）；
> 3. 已非破坏性地为第 `12` 项工作树脏现场补打不可变快照 **`refs/salvage/wt-c5bd4205-20261217` (`e3f746877a90a6e70c11ea7bb8193d7c313e2185`)**；未运行 `git worktree remove`、`git prune` 或 `git clean`。

---

## 一、总览与可回收空间汇总

本次审计覆盖三大范围并去重合并（`theories-fork-20261217-0019-c5bd4205` 与两处 Codex `theories` 工作树同时出现在 `git worktree list` 与目录扫描中，**计入总空间时不重复累加**）：

1. **(a) `git -C /Users/ren/theories worktree list` 全部 3 个已登记链接工作树**（另含主工作树 `/Users/ren/theories`，仅作基线保留）。
2. **(b) `/Users/ren/.gemini/antigravity/worktrees/theories/` 下全部 12 个目录**。
3. **(c) `/Users/ren/.codex/worktrees/*/theories` 及全部 `.git` 指针 / `remote` 扫描**：在 239 个 Codex 工作树根目录下，严格跳过 `bonfire`（及 1 个指向 `manifold` 的 `manifold-quality-20261118/acceptance-qualification`），共命中 **2** 个 `theories` 工作树（与 (a) 中两条 Codex 条目完全重合）；另有 29 个 `0B` 空父目录（如 `causal-unfolding`、`formation-of-concern`、`yi-handoff` 等），因占 `0B` 且部分命名跨仓/未标明归属，不混入本次待删主机清单，仅在附录单列备注。

### 分类统计（去重后共 14 项审计对象）

| 分类 | 项数 | 精确磁盘占用（`du -sk` KiB） | 可回收空间（GiB / GB） | 说明 |
|---|---:|---:|---:|---|
| **`[SAFE-ORPHAN/EMPTY]`** | **11** | `1,823,008 KiB` | **`1.74 GiB`（`1.87 GB`）** | 10 个 Antigravity 占位/空目录（`28 KiB`）+ 1 个无 `.git` 的旧 Rust 编译缓存 `wen4-lanes-target`（`1.74 GiB`） |
| **`[SAFE-MERGED-CLEAN]`** | **0** | `0 KiB` | **`0.00 GiB`** | 3 个已登记工作树均存在未清理脏文件或未合入提交，严格不归入此档 |
| **`[NEEDS-SALVAGE-FIRST]`** | **3** | `7,747,064 KiB` | **`7.39 GiB`（`7.93 GB`）** | 3 个已登记链接工作树（含 `organizing-action/theories/formal/.lake` 单项 `6.9 GiB` 构建缓存） |
| **`[ACTIVE-KEEP]`**（14 项内 / 主仓） | **0**（主仓 `1`） | `0 KiB`（主仓 `15G`） | **`0.00 GiB`** | `lsof`/`ps` 显示当前活进程仅在 `/Users/ren/theories`（及无关 `bonfire` 仓），14 项审计对象均无活进程引用 |
| **总计可回收（14 项去重合计）** | **14** | **`9,570,072 KiB`** | **`9.13 GiB`（`9.80 GB`）** | 全清可使 `/System/Volumes/Data` 可用空间从 `30Gi` 增至约 **`39 GiB`** |

> *单位换算说明：macOS `du -sh` 使用二进制千兆字节（`1 GiB = 1,048,576 KiB`，`1 MiB = 1,024 KiB`）。上表同时给出 `du -sk` 精确 `KiB`、`GiB` 与十进制 `GB`（`× 1024 / 10^9`）。*

---

## 二、基线与活进程核查（`lsof` / `ps`）

- **主工作树（基线保留）：** `/Users/ren/theories`，分支 `main`，`HEAD = a1fe51a979`，`du -sh = 15G`（其中 `formal/.lake = 7.1G`）。当前活进程（`claude`、`lake`/`lean`、`zsh` 等）工作目录在此。
- **审计对象活进程扫描：**
  - `lsof +D /Users/ren/.gemini/antigravity/worktrees/theories`：无任何打开文件句柄。
  - `lsof +D /Users/ren/.codex/worktrees/learning-to-combine/theories` 与 `lsof +D /Users/ren/.codex/worktrees/organizing-action/theories`：均无任何打开文件句柄。
  - `lsof -d cwd` 与 `ps aux`（检索 `theories-fork-`、`wen4-lanes-target`、`learning-to-combine`、`organizing-action`）：**0 条命中**。

---

## 三、全量逐项审计明细表

> 状态字段约定：`登记状态` 为 `已登记 (worktree list)` 或 `未登记 / 孤儿`；`未提交数` 为 `git status -s` 行数；`未合入提交` 为 `git log main..HEAD --oneline` 行数。

### 3.1 `[SAFE-ORPHAN/EMPTY]`（11 项，合计 `1,823,008 KiB` / `1.74 GiB`）

| # | 路径 | 来源 | `du -sh`（KiB） | Git / 登记状态 | 目录内实态与唯一性核查 | 活进程 |
|---:|---|---|---:|---|---|---|
| 1 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261206-1305-614c2197` | (b) | `4.0K` (`4`) | 孤儿（无 `.git`，未登记） | 仅 1 个 `.cwd-placeholder`（75B，`temporary cwd placeholder while working in cs3-geometric-capacity-20261206`），mtime `2026-12-06 15:52` | 无 |
| 2 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261206-1354-5c4d86d0` | (b) | `4.0K` (`4`) | 孤儿（无 `.git`，未登记） | 仅 1 个 `.cwd_placeholder`（32B，`placeholder for run_command cwd`），mtime `2026-12-06 15:57` | 无 |
| 3 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261207-0241-6729aa0d` | (b) | `4.0K` (`4`) | 孤儿（无 `.git`，未登记） | 仅 1 个 `.cwd-keep`（9B，`cwd-keep`）；主仓已有同名分支与 `refs/salvage/worktree-prune/theories-fork-20261207-0241-6729aa0d-246bc32ea8` | 无 |
| 4 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261207-0302-161cb9fa` | (b) | `4.0K` (`4`) | 孤儿（无 `.git`，未登记） | 仅 1 个 `.cwd-anchor`（7B，`anchor`）；主仓已有同名分支与 `refs/salvage/worktree-prune/theories-fork-20261207-0302-161cb9fa-e7ea8ea17b` | 无 |
| 5 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261208-2323-c7cfc1f0` | (b) | `4.0K` (`4`) | 孤儿（无 `.git`，未登记） | 仅 1 个 `.cwd-keep`（5B，`keep`）；主仓已有同名分支与 `refs/salvage/cleanup-20261209/theories-fork-20261208-2323-c7cfc1f0` | 无 |
| 6 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed` | (b) | `4.0K` (`4`) | 孤儿（无 `.git`，未登记） | 仅 1 个 `.cwd_anchor`（7B，`anchor`）；主仓已有同名分支与 `refs/salvage/wt-e83991ed-dirty-20261210` | 无 |
| 7 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0941-56b75835` | (b) | `4.0K` (`4`) | 孤儿（无 `.git`，未登记） | 仅 1 个 `.cwd_stub`（86B，`Placeholder directory so run_command chdir succeeds after external worktree deletion.`）；主仓已有 `refs/salvage/cleanup-20261209-1521/theories-fork-20261209-0941-56b75835` | 无 |
| 8 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261210-1015-6bba3bde` | (b) | `0B` (`0`) | 孤儿空目录（无 `.git`，未登记） | 完全空目录，mtime `2026-12-10 10:40`；主仓已有同名分支 `74267446f9` | 无 |
| 9 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261210-1016-7fe4673d` | (b) | `0B` (`0`) | 孤儿空目录（无 `.git`，未登记） | 仅 0 字节 `.keep` 文件，mtime `2026-12-10 10:41`；主仓已有同名分支 `74267446f9` | 无 |
| 10 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261210-1021-8e94eaa3` | (b) | `0B` (`0`) | 孤儿空目录（无 `.git`，未登记） | 完全空目录，mtime `2026-12-10 10:42`；主仓已有同名分支 `74267446f9` | 无 |
| 11 | `/Users/ren/.gemini/antigravity/worktrees/theories/wen4-lanes-target` | (b) | **`1.7G`** (`1,822,980`) | 孤儿构建缓存（无 `.git`，未登记） | Rust Cargo `target` 产物（`.rustc_info.json`、`CACHEDIR.TAG`、`debug/`、`release/` 含 `dgoal_dump_base`/`dgoal_dump_new`、`tmp/` 空），mtime 均止于 `2026-12-11 09:16–09:33`；全仓 `rg -n "wen4-lanes-target"` 0 引用 | 无 |

---

### 3.2 `[NEEDS-SALVAGE-FIRST]`（3 项，合计 `7,747,064 KiB` / `7.39 GiB`）

| # | 路径 | 来源 | `du -sh`（KiB） | 分支 / `HEAD` / 登记状态 | `status -s` | `main..HEAD` | 与 `main` / `history/` / `refs/salvage/` 实态比对 | 活进程 |
|---:|---|---|---:|---|---:|---:|---|---|
| 12 | `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261217-0019-c5bd4205` | (a)+(b) | **`222M`** (`227,260`) | `theories-fork-20261217-0019-c5bd4205` @ `cb6784e46a`（落后 `main` 5 提交；`gitdir: .git/worktrees/theories-fork-20261217-0019-c5bd4205`） | **22**（20 `M` + 2 `??` 目录含 3 文件） | **0**（`cb6784e46a` 已是 `main` 祖先） | **实测对比：** 20 个 `M` 中有 19 个与 `/Users/ren/theories` 当前工作树 **SHA-256 完全一致**；其余 4 处差异（`docs/design/README.md` 与 `docs/design/shengsheng-boundary/{README.zh.md,CORE-ARCHITECTURE.zh.md}` 均已由 `main` 提交的 v2.0 覆盖；`docs/design/nature-of-wen/README.zh.md` 12,410B 较 `main` 工作树 24,489B 更旧，其全部 81 行非空内容均包含于 `main` 工作树版本）。因工作区不洁（22 项），建议先补打一条 `refs/salvage/` 快照或再确认后移除。 | 无 |
| 13 | `/Users/ren/.codex/worktrees/learning-to-combine/theories` | (a)+(c) | **`78M`** (`80,192`) | `codex/learning-to-combine` @ `6cc9f03ca2`（落后 `main` 543 提交；`gitdir: .git/worktrees/theories16`） | **12**（全部为 `??` 未跟踪文件） | **0**（`6cc9f03ca2` 已是 `main` 祖先） | **实测对比：** 12 个 `??` 文件（`docs/design/direction-review/learning-renewal/` 下 `COMBINE-CHECK.zh.md`、`COMBINE.zh.md`、`Combine.lean` 等）经 SHA-256 逐一核对，**12/12 与既有 `refs/salvage/20261215-learning-to-combine`（`58f9bfef91`）完全一致**；`history/explorations/direction-review-20261216/learning-renewal/` 中 18 文件一致、6 文件为更新的 12-13 晚至 12-15 修订版。需先确认保留已有 salvage ref 后再 `--force` 移除工作树。 | 无 |
| 14 | `/Users/ren/.codex/worktrees/organizing-action/theories` | (a)+(c) | **`7.1G`** (`7,439,612`) | `codex/organizing-action` @ `c95dc6406b`（落后 `main` 26 提交；`gitdir: .git/worktrees/theories35`） | **0**（工作区完全干净） | **7**（7 个未合入 `main` 的提交：`5c95a74d58..c95dc6406b`） | **实测对比：** 7.1G 中 **`6.9 GiB` 为被忽略的 `formal/.lake/`**（`packages/` 6.9G + `build/` 22M），仓库追踪文件仅 ~0.2 GiB。7 个提交包含 138 个 `feedback/*` 文件与 3 个差异文件，**尚未进入 `main` 的 `history/explorations/direction-review-20261216/organizing-action/`**；但主仓已有 **`refs/salvage/20261216-organizing-action-head`** 与分支 `codex/organizing-action` 精确指向同一 `c95dc6406b`（`git diff` 为空）。可先单独清理 `formal/.lake/` 立省 6.9 GiB，再决定是否合并或移除工作树。 | 无 |

---

## 四、请 Ren 逐项确认的清理清单与安全命令

> **执行原则：** 以下所有命令均为**建议参考命令**，本审计尚未执行任何一条。建议按「先孤儿缓存（零风险 `1.74 GiB`）→ 再 `organizing-action/formal/.lake`（立省 `6.9 GiB` 且不删任何 git 状态）→ 最后按需保留 `refs/salvage/*` 后卸载 3 个链接工作树」的顺序逐项确认执行。**严禁运行 `git prune` / `git gc --prune` / `git clean`。**

### 批 A：`[SAFE-ORPHAN/EMPTY]`（11 项，确认后共可立即回收 `1.74 GiB`）

- [ ] **第 1–10 项（10 个 Antigravity 2026-12-06..10 占位/空目录，合计 `28 KiB`）：** 确认均无 `.git` 与有效代码后安全删除空壳目录：
  ```bash
  rmdir /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261210-1015-6bba3bde \
        /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261210-1021-8e94eaa3
  rm -rf /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261206-1305-614c2197 \
         /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261206-1354-5c4d86d0 \
         /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261207-0241-6729aa0d \
         /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261207-0302-161cb9fa \
         /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261208-2323-c7cfc1f0 \
         /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0415-e83991ed \
         /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261209-0941-56b75835 \
         /Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261210-1016-7fe4673d
  ```
- [ ] **第 11 项（`wen4-lanes-target`，可回收 `1.74 GiB`）：** 确认 `wen4` 12-11 构建缓存不再复用后清理：
  ```bash
  rm -rf /Users/ren/.gemini/antigravity/worktrees/theories/wen4-lanes-target
  ```

### 批 B：`[NEEDS-SALVAGE-FIRST]`（3 项，确认后共可再回收 `7.39 GiB`）

- [ ] **第 12 项（`theories-fork-20261217-0019-c5bd4205`，可回收 `222 MiB`）：** 确认无任何前端 Antigravity 会话仍停在该路径后，先将工作区脏文件快照写入 `refs/salvage/wt-c5bd4205-20261217`，再安全移除链接工作树（保留分支或按需另清）：
  ```bash
  # 1) 在主仓以外的临时索引打快照并保护到 refs/salvage/wt-c5bd4205-20261217
  WT="/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261217-0019-c5bd4205"
  TMP_IDX="$(mktemp)"
  cp "$(git -C "$WT" rev-parse --git-path index)" "$TMP_IDX"
  GIT_INDEX_FILE="$TMP_IDX" git -C "$WT" add -A
  TREE="$(GIT_INDEX_FILE="$TMP_IDX" git -C "$WT" write-tree)"
  COMMIT="$(git -C "$WT" commit-tree "$TREE" -p HEAD -m "salvage: dirty snapshot of theories-fork-20261217-0019-c5bd4205")"
  git -C /Users/ren/theories update-ref refs/salvage/wt-c5bd4205-20261217 "$COMMIT"
  rm -f "$TMP_IDX"
  # 2) 验证 salvage ref 可读后再强制移除工作树
  git -C /Users/ren/theories rev-parse --verify refs/salvage/wt-c5bd4205-20261217
  git -C /Users/ren/theories worktree remove --force "$WT"
  ```
- [ ] **第 13 项（`codex/learning-to-combine/theories`，可回收 `78 MiB`）：** 12 个未跟踪文件已核验 100% 匹配主仓既有 `refs/salvage/20261215-learning-to-combine`（`58f9bfef91`）。确认无需额外保留工作树后移除（并可选删空父目录）：
  ```bash
  git -C /Users/ren/theories rev-parse --verify refs/salvage/20261215-learning-to-combine
  git -C /Users/ren/theories worktree remove --force /Users/ren/.codex/worktrees/learning-to-combine/theories
  rmdir /Users/ren/.codex/worktrees/learning-to-combine
  ```
- [ ] **第 14 项（`codex/organizing-action/theories`，可回收 `7.095 GiB`）：**
  - **推荐低风险第一步（立省 `6.9 GiB`，保留完整工作树与 Git 状态）：** 仅删除可由 `lake` 重建的 `.lake/` 缓存：
    ```bash
    rm -rf /Users/ren/.codex/worktrees/organizing-action/theories/formal/.lake
    ```
  - **第二步（可选，若确认 `codex/organizing-action` 的 7 个提交无需保留工作树检出，再省 ~`0.2 GiB`）：** 主仓已有 `refs/salvage/20261216-organizing-action-head`（`c95dc6406b`）与分支 `codex/organizing-action` 完整保存该 `HEAD`；验证后移除干净工作树（此处**无需** `--force`）：
    ```bash
    git -C /Users/ren/theories rev-parse --verify refs/salvage/20261216-organizing-action-head
    git -C /Users/ren/theories worktree remove /Users/ren/.codex/worktrees/organizing-action/theories
    rmdir /Users/ren/.codex/worktrees/organizing-action
    ```

---

## 五、附录：扫描中已跳过与跨仓备忘项

1. **严格跳过的非 `theories` 仓库：**
   - `/Users/ren/.codex/worktrees/*/bonfire`（全部忽略，未改动或计入）。
   - `/Users/ren/.codex/worktrees/manifold-quality-20261118/acceptance-qualification`（`gitdir` 指向 `/Users/ren/repos/manifold/.git/worktrees/acceptance-qualification`，跳过）。
2. **`/Users/ren/.codex/worktrees/` 下的 29 个 `0B` 遗留空父目录：**
   - 包括 `after-landing`、`before-reserving-1215`、`causal-unfolding`、`common-response`、`contact-readout`、`correction-dynamics`、`correction-handoff`、`effect-formation`、`field-recovery-1213`、`formation-of-concern`、`formed-dependence`、`inquiry-inheritance`、`joint-redirection`、`learned-review`、`learning-renewal`、`one-head-1215`、`propagation-clocks`、`reading-horizon`、`renewal-conditions`、`review-20261211`、`revisable-learning`、`scope-of-evidence-1216`、`shared-consequences`、`shared-reserve-1213`、`std-replay-refusal`、`timely-evidence`、`transfer-lean`、`withdrawal-evidence`、`yi-handoff`。
   - 均占 `0B` 且内无子目录或 `.git` 指针，无法从空目录本身单义区分此前所属仓库（虽部分名称对应 `theories` 探索专题），故未计入本表清理项。
