# 外部同行评审与人类冷读入口包（`EX1-PUB` 中文索引）

[English](README.md) · **中文索引** · [15 分钟人类冷读指南](../../theories/becoming/review/HUMAN-COLD-READ-GUIDE.zh.md) · [形式内核](../../theories/becoming/KERNEL.zh.md) · [对齐基石](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) · [检验总账](../../TESTS.md)

> **规则七本地纪律与人类实测状态（`status: awaiting_human_run`）：**
> 本目录全部材料严格遵循 [`AGENTS.md`](../../AGENTS.md) 规则七，**仅在本机保留**（零对外发布、零 `git push`、零付费运行），且**绝不伪造或回填任何人类评分**（统一保持 `status: awaiting_human_run`）。待获准开展真实人类评审时，请先用 [`coldread_logger.py`](../../experiments/human-coldread-confrontation/coldread_logger.py) 锁定原文回答的 SHA-256 哈希，再开启评分标准。

---

## 一、三份独立同行评审冷读包（每份约 15–20 分钟）

> **更新状态：** 第一档 Slots 1–8（`SS1` → `CFP7` → `CS3` → `BGK2` → `BGK3` → `PNP4` → `UFOLD1` → `UNIFY1`）已全部机检落地 `main`，且授权 Modal 云端真机大模型实验 **`EX1..EX9` 已全部完成归档**；所有人类盲测字段仍严格保留为 `awaiting_human_run`。

| 评审包 | 面向读者 | 已在 `main` 核验的核心底座与回执 | 统一第一档升级与真机实证状态 | 冷读状态 |
|---|---|---|---|---|
| [**Packet I — 跨尺度大统一**](PACKET-I-CROSS-SCALE-UNIFICATION.md) | 数学家、范畴论与测度论审稿人 | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) · [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json)（`112` 定理，含 `CS3` `GeometricCapacity` 与 `ExteriorCAR`）· [`EndogenousDiscovery`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/endogenous-discovery-verification.json)（`71` 定理，L1 `0` 公理） | **`CS3` + `CFP7`（`#124`，`104` 定理）+ `UFOLD1`（`TIER1_REWIRE_FULFILLED`）+ `UNIFY1`（`#128 Tier1UnifiedSpine`，`21` 定理，`23/23` 篡改）全部已入 `main`** | `awaiting_human_run` |
| [**Packet II — 容错浅层量子与复杂度边界**](PACKET-II-SHALLOW-QUANTUM-ADVANTAGE.md) | 量子信息与电路复杂度审稿人 | [`QuantumShallowAdvantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json)（`BGK1`+`BGK2`：`401` 定理，`25` 篡改）· [`FaultTolerantShallowQuantum`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/fault-tolerant-shallow-quantum-verification.json)（`BGK3` `#125`：`374` 定理）· [`QuantumAC0Advantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/quantum-ac0-advantage-verification.json)（`88` 定理） | **`BGK2` + `BGK3`（3D RHG `深度=6` `> 8/9`）+ `PNP4`（`WhiteBoxTC0FastCAPP` `104` 定理）+ `TC0-1` + `KRW3`/`4` Wall 5B/5C 全部落地** | `awaiting_human_run` |
| [**Packet III — 形式对齐壁垒、护轨与真机 GPU 实证**](PACKET-III-ALIGNMENT-GUARD-AND-DEFEATS.md) | AI 对齐与系统安全审稿人 | [`AlignmentFrontiers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json)（`AF1`：`51` 定理）· [`PolyTimeOversight`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/polytime-oversight-verification.json)（`PTO1`：`153` 定理）· [`AD4`](../../experiments/prospective-causal-oversight/RESULTS.md) · [`TC1`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md) · [`FC1`](../../experiments/live-repo-oversight-dogfood/RESULTS.md) | **`EX1..EX9` Modal 真机 GPU 归档完成**：`5` 大模型家族 `36/36` checkpoint 几何复现 + 全部诚实 `DEFEATED` 败例原文留存 | `awaiting_human_run` |
| [**Packet IV — 四轴合流十分钟一键审计包（`CONV1 + OBJ1 + EV19 + 生生`）**](PACKET-IV-CONVERGENCE-CRUCIBLE.zh.md) | 跨学科综合审稿人（约 10 分钟） | [`audit_launcher.py`](../../experiments/convergence-crucible/audit_launcher.py) · [`convergence-crucible`](../../experiments/convergence-crucible/README.md) · [`EV19 冻结`](../../experiments/horizon-and-system/PROTOCOL-FREEZE.md) · [`daoli/demo_objects.py`](../../daoli/demo_objects.py) · [`THEWAY.md`](../../THEWAY.md) | **常驻 `界体+行迹` × `CCE1` `拓界` + `EX8` `180` + `AgentDojo` `320` + `EV19` `data_opened: false`（`IT12` 独立主责第 12 题）** | `awaiting_human_run` |

---

## 二、规则九减法改接已完成（`UFOLD1` 兑现 → `UFOLD2` / `M5`）

[`tier1_rewire_plan.py`](../../experiments/external-review-kit/tier1_rewire_plan.py) 已证实全部 `7` 个下游调用包（`11` 行 `.lean` 导入及检查器引用）完成向母柱的迁移（`TIER1_REWIRE_FULFILLED`，`0` 残留调用），使 19 个零声明兼容壳全部归零入度，现正随 `UFOLD2` 汇入最终 M5 原子拆除队列。

---

## 三、三份评审包共守的三道非蕴含火墙（`⊭`）

1. **模型—世界边界（`验 ⊭`）：** 任何有限日志或仿真检验（`NEVER_CERTIFIED_BY_FINITE_LOGS`）只能证伪或存疑，永不证明永恒前提成立。
2. **是—应当边界（`独 ⊭`）：** 与评价参数无关的动力学定理永不自动蕴含规范伦理承诺。
3. **复杂度边界（`⊭ P ≠ NP` / `⊭ P ≠ BQP`）：** 浅层电路分离与条件不可区分界均不假定也不判定 `P ≠ NP` 或 `P ≠ BQP`。
