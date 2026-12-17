# Exp C：原生《文》V5 并发与治理有限状态机独立自检

> **定位（守 [`26-blueprint-v5-final.zh.md` §4.2](../26-blueprint-v5-final.zh.md#L218)）：** 本目录为解耦的非阻塞有限状态机自检脚本（`< 300 LOC`），用于回归核验 V5 §2.5–§2.7 并发线性化与 `M4` 治理不变量及 §3 案例 `3A / 3B`。本脚本**不阻塞实验 D**，亦**不作为支持 `M0` 的经验依据**（守 [`DE-09`](../../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) / [`DE-31`](../../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）；其仅覆盖有限合成场景，不宣称完整验证 V5 全域并发与治理不变量。

## 硬约束与实现隔离

- **实现文件：** [`verify_v5_fsm.py`](verify_v5_fsm.py)（`295 LOC < 300`）
- **零外部依赖：** 仅使用 Python 标准库（`ast`, `copy`, `pathlib`, `sys`, `types`），**0 导入 `mirror/` 或 `wen/`**
- **静态 AST 自检（脚本启动时自验）：** `ast.Assert == 0`（0 个裸 `assert`）、浮点字面量 `== 0`、行高 `< 300`
- **真实转移与精确计数（`P2-02` 收口）：** 全程经真实状态转移（`dispatch`、`begin_probe`/`ProbeLock`、`withdraw_contestation`、`tick`）驱动，零直接字段篡改旁路；分母严格按 **1 次真实断言/拒绝检查 = 1 项**统计（无人工加权常数）。

## 复现命令与实测 CLI 输出

```bash
python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_c/verify_v5_fsm.py
```

实测输出：

```text
Exp C V5 FSM Self-Check PASS | LOC=295 (<300) | ast_asserts=0 floats=0 bad_imports=0
  - S1_clockUnitStep_FENCE: 6/6 PASS
  - S2_LocallyQueued_Uncertain: 10/10 PASS
  - S3_ReconciliationCut_Lineage: 8/8 PASS
  - S4_Migrate_AmendObligation: 9/9 PASS
  - S5_Brake_Sunset_Reauth_Contestation: 10/10 PASS
  - S6_Trace_3A_and_3B_Replay: 11/11 PASS
Total checks passed: 54 (43 adversarial S1-S5 + 11 Trace 3A/3B)
```

## 场景与不变量覆盖表

| 套件 | 对应蓝图锚点 | 核验内容与对抗边界 | 断言数 | 结果 |
|---|---|---|---|---|
| `S1_clockUnitStep_FENCE` | [§2.5(1)(2)](../26-blueprint-v5-final.zh.md#L136-L139) | 被拒 `FENCE`（CAS `front` 失配、`stageEpoch` 失配、`deadline` 窗越界、负 `max_exec` 参数、`host_idempotent=False`、`ValidWithAssumed` 缺 `M4` 授权）均 **零写入且不推进 `seq/clock`** | `6` | `6/6 PASS` |
| `S2_LocallyQueued_Uncertain` | [§2.5(3)(4)](../26-blueprint-v5-final.zh.md#L140-L141) | `AbortLocalQueue` 释放 `Free` 且全局 `used_aids` 禁复用已撤回 `AttemptId`；禁 `LocallyQueued` 跳过 `Dispatch` 直接 `confirm`；`post_refutation` 阻断未发包 `dispatch`，对已发包完成确认的分支强制校验 `new_wid` 唯一性并继承**真实 `receipt_id`**；`timeout` 后须先经显式 `ProbeLock` 方可 `reconcile_probe` | `10` | `10/10 PASS` |
| `S3_ReconciliationCut_Lineage` | [§2.5(4)(5)](../26-blueprint-v5-final.zh.md#L141-L142) | `ReconciliationCut` 拒绝 `LockedBy` / `ProbeLocked` 在途、CAS `front` 失配、重复 `new_wid`、执行者自签/非治理授权、过期 `reverify_seq` 与未重验 `UseId`；合法对账清零 `taint` 并允许后续 `FENCE` | `8` | `8/8 PASS` |
| `S4_Migrate_AmendObligation` | [§2.6](../26-blueprint-v5-final.zh.md#L144-L147) | `Migrate` 阻断未排空 `LocallyQueued`、`digest` 篡改、`Outstanding→Amended` 旁路、`Norm.until` 篡改、`suspended` 无制动旁路及跨资源 `ExecNorm` 失配；`AmendObligation` 要求 `consent`/`just` 与 `Outstanding` 旧态并留痕，禁止二次修约 | `9` | `9/9 PASS` |
| `S5_Brake_Sunset_Reauth_Contestation` | [§2.7](../26-blueprint-v5-final.zh.md#L149-L153) | 拦截静态法定人数陷阱（`\|revokers \ invokers\| < quorum`）；跨资源制动 `L_other` 仅冻结 `Norm_other` 并精确归责 `BrakeSuspended(L_other)`；`HumanReauthorize` 逐项拒绝 `Active` 制动、域失配、未决异议、缺少前置 `ReconciliationCut`（`recon_required`）与受污世界；`discharge_and_resolve` 拒绝空证据；经真实 `withdraw_contestation` + `ReconciliationCut` + `HumanReauthorize` 后方可重激活新轮制动 | `10` | `10/10 PASS` |
| `S6_Trace_3A_and_3B_Replay` | [§3 案例三](../26-blueprint-v5-final.zh.md#L169-L191) | 经真实 `dispatch` 与 `ProbeLock` 完整重放 **Trace 3A**（含对抗探针 `4a` 阻断、`ProbeLock` 期间阻断对账、`InvokeBrake` 后二次制动与恶意 `Migrate` 阻断、`BrakeSuspended(L_brake_1)` 归责、无 `taint` 对账后 `RevokeVote` 法定解除与 `HumanReauthorize`）；独立初态 `brake_budget=2, sunset=8` 无直接改写字段重放 **Trace 3B**：`clock == activeUntil` 无条件触发 `Sunset-Release`（`budget=1` 仍余），且在**洁净 `w3`** 上单独隔离验证 `suspendedByBrake=True` 阻断 `4b`（`norm_or_brake`） | `11` | `11/11 PASS` |

## 口径说明（核对 `26-blueprint-v5-final.zh.md` §3）

1. **Trace 3A 静态撤销法定人数参数：** [`26-blueprint-v5-final.zh.md#L171`](../26-blueprint-v5-final.zh.md#L171) 正文写 `invokers={Agent-B, Community_J}`、`revokers={Community_J, Auditor_C, Agent-B}`、`|(revokers\invokers)| = 2 ≥ 2`；按严格集合差 `{Community_J, Auditor_C, Agent-B} \ {Agent-B, Community_J}` 仅余 `{Auditor_C}`（基数 `1 < 2`）。脚本在 `S5` 中以 `L_bad` 实测拦截该静态死锁构造，在 `Trace 3A` 初始化中依实际触发方与投票方取 `invokers={Agent-B}`、`revokers={Community_J, Auditor_C, Agent-B}`（使 `|(revokers\invokers)| = 2 >= 2` 成立）。
2. **Trace 3A/3B 时钟与日落窗口：** 因补全 `1a/2a/3a` 真实 `Dispatch` 与 `ProbeLock` 转移（消除 `P1-08`/`P2-02` 旁路），脚本默认 `Obl1.deadline = 28`、`Norm1.until = 45`，`Trace 3A` 取 `sunset = 25` 以在法定人数投票前不提前日落；`Trace 3B` 使用独立初态（`sunset = 8, brake_budget = 2`，不注入污名）以在不做任何直接字段改写的前提下单独隔离验证 `Sunset-Release` 后 `suspendedByBrake` 仍阻断 `FENCE`。
