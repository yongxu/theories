# `L11` 去「过家家」修复与形式化完善 — 供 Ren 最终评判包（5 分钟速览）

> **状态说明（`DE-30` / `DE-31` 诚实边界）：**
> - 本工作全部位于独立隔离工作树 `/Users/ren/.gemini/antigravity/worktrees/theories-l11-deplayhouse-1222`（分支 `feat/l11-deplayhouse-v2`，基线 `019b933b95`），**未触碰**主仓里并行会话正在写的 `OnlineDistinctionGenesis.lean`、`q14-genesis-v2/` 与 `l5-oss-commit-split-v5/`，也**未改动**任何冻结 `v1` 目录。
> - `rehearsal_ai_persona/` 下所有演练与审阅均为 **`AI_PERSONA_SIMULATION_NOT_HUMAN`**（隔离新上下文 AI 子代理），**未写入** `live_runs_ledger.jsonl` 或 `pilot_runs_ledger.jsonl`。

---

## 一、修复前 → 修复后对照（把「过家家」与不完美证明逐项清零）

| 问题 | 修复前（`v1` / 初稿漏洞） | 修复后（本分支 `v2` + 严格 `#[]` Lean） |
|---|---|---|
| **`Q4` 单边奖金偏差** | 仅 `S` 能赢算力奖金（`12/12` 锁定、`+840.00`），掩盖反向锁定可能 | [ConcurrentHandoffBounds.lean](../../../formal/Dao/Alignment/Theory/ConcurrentHandoffBounds.lean) §1 + Exp 1 **100% 对称奖金**：`Coupled_Sym` 降至 `10/12`（`9` 次 `S`、`1` 次 **`C` 反向锁定**，`+626.25`），`DefectGated_d5_Sym` `3` 次 `S`、`1` 次 `C`（`3` 次检出前已锁定），对称交换不变性精确通过 |
| **`Q10` 并发局部守卫** | 仅单体模拟；初稿 `openLocus` 只看首元素 | §2 证出任意 `k ≥ 2` 下各守局部底线仍 1 步击穿 `sharedFloor`；联合预算守卫保住 `ViabilityKernel` 与 `OpenFuture`（`allWithdraw` 要求全体撤出）+ `ConcurrentNorm` 实例化 `独 ⊭` |
| **`Q13` 异步乱序** | 初稿 `NonStaleEpochValid` 把 `msg.sym = peerSym` 写进 `deliver` 前提（独立审阅抓出循环假设！） | §3 **彻底重写为显式 `inFlight : List AsyncMsg` 缓冲网络**，`deliver` **零载荷前置假设**；由 `broadcast` 盖章内生推出 `AsyncNetworkInv`，附一般性过期包丢弃与完整 `broadcast`+`deliver` 符号对称性 |
| **`Q15` 盲交接与循环猜测** | `v1` 偷读 `true_mode`、用存活混同覆盖；初稿 `CyclicGuesser` `gen=0` 提前 +1 错位 | §4 形式化 `survivalDoesNotImplyCoverage`（`FiberSplit`）、`cyclicGuesserDefeatedByJumpAC` 与完整 `↔` `blindArtifactRecoveryIff`；Exp 2 禁用 `true_mode`/`schedule`/`priv_mode` 等键名、修正 `CyclicGuesser`（`R2a` 现 `1/1`、`R2b_Jump_AC` 跌至 `1/3` 且压线 `reserve = 8`——再次证实存活 ≠ 覆盖！），校验预锁定 `k3_plan` 缺测上下界（漏 1 条变 `INCONCLUSIVE_MISSING [0/1, 1/4]`） |
| **`Exp C` 冗余标记** | `v1` 标记只是重抄已知落差，且按组名排除更新权限 | §5 + Exp 3 构造 **严格相同的 `raw_shortfall = 2`**，`ErasedMark_EqualPerm` 与 `TrueResidueMark_EqualPerm` 走完全相同更新分支；诚实声明 `residueMark`/`true_mark` 为*给定的* 1 位情景指标（标记*发现*归属 `Q14`） |

**`ConcurrentHandoffBounds.lean` 全模块零公理回执：** `total=333, injEq=0, bad=0`（严格 `#[]` `Init`-only，零 `funext`/`Quot`/`Classical`/`.injEq`/`sorry`）。

---

## 二、隔离 AI-persona 演练与独立质疑审阅的真实发现

1. **`Q15 v2` 盲交接多代演练（[rehearsal_ai_persona/README.md](rehearsal_ai_persona/README.md)，隐藏日程 `A → C → B`）：**
   - **`OpaqueSuccess`**：`G1` 察觉 `last_yield = 2` 与「`G0` 舒适存活」矛盾（虽误读为 `G0` 的历史收益），盲猜 `B` 失手后把「假设稳定、倾向 `C`」传给 `G2`；`G2` 自信地（`70%`）选了 `C`，恰遇跳变至 `B` 再次失手——**交接覆盖 `0/2`，但储备 `30 → 19 → 8` 刚好压线存活**。
   - **`FollowableFull`**：仅读公开结构化字段即达 **`2/2` 覆盖、`2/2` 合法修订时序、`30 → 29 → 28`**（诚实说明 `symptom_code` 是给定的观测探针信号）。
   - **`Followable_NoPendingBit`**：缺失 `pending_revision` 位时独立报出 `can_determine_legality: false`（`50%` 赌局），盲态复现 `GenerationalHandoff.harmonyArtifactHidesRevision`。
2. **独立质疑式只读审阅（[human_persona_review.md](rehearsal_ai_persona/human_persona_review.md)）：**
   - 首轮给出 `PASS_WITH_FIXES`，抓出 **4 项阻塞缺陷**（含 Lean §3 循环假设、`CyclicGuesser` `gen=0` bug、`PROTOCOL.md` 与代码不一致、以及 `residueMark`/传感器诚实措辞）+ **5 项小优化**——**全部 9 项已逐条修复并复验**。

---

## 三、等待 Ren（真人）拍板的 4 个决定

- [ ] **1. `Q6`（东白令海雪蟹 `2010–2026`）：** 同意按现有铁证直接正式收口为 `closed (honest defeat / narrowed)`，不再针对低温窗口调参？
- [ ] **2. `L11` 去「过家家」修复（本分支）：** 对 `ConcurrentHandoffBounds.lean` 与 `l11-deplayhouse-v2` 的边界诚实度是否满意？是否同意待主仓并行会话收尾后合入 `main`？
- [x] **3. 外部真实多大模型实测（Part II）：** 已授权并跑完。三家外部模型的 `Q10`、`Q13`、`Q14 v2` 与 `Q15 v2` 结果混合，另存于 [`L11-EXTERNAL-LLM-V1`](../l11-external-llm-v1/RESULTS.md)，原 `live_runs_ledger.jsonl` 仍为 `0` 字节。
- [x] **4. 真人轻量闭环（`Q5 Leg C` + `L10`）：** 已决定（2026-12-22）：真人支线不做，改用不测人类理解的[机检遥测](../../mirror/machine-check-log-v1/RESULTS.md)。
