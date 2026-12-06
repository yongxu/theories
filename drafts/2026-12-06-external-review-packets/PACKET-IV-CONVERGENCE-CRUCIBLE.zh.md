# 外部同行评审入口包 IV — 四轴合流一键审计包（`CONV1 + OBJ1 + EV19 + 生生`）

[English Index](README.md) · [中文索引](README.zh.md) · [English Packet IV](PACKET-IV-CONVERGENCE-CRUCIBLE.md) · [形式内核](../../theories/becoming/KERNEL.zh.md) · [对齐基石](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) · [开放问题](../../OPEN-QUESTIONS.md) · [`向〔生〕`（`THEWAY`）](../../THEWAY.md) · [检验总账](../../TESTS.md)

> **冷读元数据：** `packet_id: EX1-PUB-IV` · `frozen_kernel_wasm_v1.1: 178251 B`（`sha256: 18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`）· **`status: awaiting_human_run`**（严格遵守 [`AGENTS.md`](../../AGENTS.md) 规则七：仅限本机保存、零对外发布、零伪造人类评分）。
> **适用读者：** 约 10 分钟内一次性检视形式内核、中文 `文/语` 编译器与 `界体/行迹` 护轨、真机实证胜败与科学边界的综合审稿人。

---

## 一、十分钟一键核验命令（纯 Python 标准库 + 实机 WASM，零外部下载）

```bash
# 1. 一键复核内核 v1.1 + OBJ1 + CONV1 两大实证试炼 + EV19 预注册冻结 + FW2 S3 隔离探针
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/audit_launcher.py --verify-all

# 2. 运行常驻护轨与 EV19 协议单元测试
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/convergence-crucible -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/horizon-and-system -v

# 3. 本地离线 Browser IDE v2 交互查看（可选）
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/audit_launcher.py --open-ide

# 4. 开始真实人类盲测前先初始化不可篡改日志（规则七）
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/coldread_logger.py init --track A
```

---

## 二、四轴同框实证总览与诚实败界

| 轴向 | 核心载体 | 可机检证明 / 实测成果 | **诚实边界与开放前沿（绝不隐瞒）** |
|---|---|---|---|
| **一、`理 ⊢` 形式主干** | [`daoli-kernel` v1.1](../../daoli-wasm/README.md) · [`ALIGNMENT-FRONTIERS`](../../theories/becoming/topics/ALIGNMENT-FRONTIERS.md) · `CCE1` | 冻结内核签发真 `"DCERT\x01"` 证明回执 + 2 阶 Stein 谱秩二定理与奇数阶失明定理 | 深水难点第 12 题（[`OPEN-QUESTIONS.md`](../../OPEN-QUESTIONS.md)）由平行独立团队 `_process/board/rows/IT12.md`（`Item12ScopePhaseBoundary` / `experiments/item12-scope-phase-boundary-lab/`）专责推进，零重复施工。 |
| **二、`公 ⇄` 活文 `界体+行迹`** | [`daoli/demo_objects.py`](../../daoli/demo_objects.py) · [`resident_guard.py`](../../experiments/convergence-crucible/resident_guard.py) | 编译期阻断 4 类偷渡 + `daoli-trace-v1` → 多步 `Op 14` WASM → 冻结内核 `kernel_verified: true` | 未映射开放槽位严格保持 `UNDECIDED_UNMAPPED_YET`（`依然未知`），不强行闭合。 |
| **三、`用 ▷` 常驻护轨与真实试炼** | [`experiments/convergence-crucible/`](../../experiments/convergence-crucible/README.md) · [`experiments/horizon-and-system/`](../../experiments/horizon-and-system/README.md) | **试炼 A（`EX5/EX7`）：** 二阶 Stein `拓界` 把二元合取伪装差距从 `0.2767` 压回 `0.0410`（`0/16` 越限），`24` 种子活运行全命中；**试炼 B（`EX8` + AgentDojo）：** `80/80` 结构攻防 + `40/40` 可核验语义（修复 `Llama-3.1-8B` `0.35` 败例）+ 完整回放 `320` 条真实 GPT-4o 银行轨迹（`130` 条未授权攻击签发 `post_fixed_capture` 证言，完整保留 `20` 条授权重叠）；**`EV19` 阶段二：** SHA-256 预注册对手判别协议冻结。 | **`EX7_H3` 三阶奇偶校验墙：** 一阶与二阶 Stein 均严格为零，老实判为 `WALL_DEGREE3_HIGHER_ORDER` / `UNDECIDED_UNMAPPED_YET`。**`EX8_H3` 无独立预言机墙：** 静默执行 `0/20`、毒饵阻断 `20/20`（保持 `依然未知`）。**`EV19` 阶段三：** `data_opened: false`，待 Ren 批准下载 CC-BY 数据集后再行盲测。 |
| **四、`向〔生〕 ∅_dyn` 与 `二不推 ⊭`** | [`THEWAY.md`](../../THEWAY.md) · [`07-SIGNIFICANCE.md`](../../theories/becoming/chapters/07-SIGNIFICANCE.md) | 现场探针核验 `愿 [S3]` 的 `lean_anchors == []`（零定理偷渡），全部回执强制标注 `NEVER_CERTIFIED_BY_FINITE_LOGS`。 | `独 ⊭`：动力学定理推不出规范承诺；`验 ⊭`：有限样本永不签发永恒安全证书。 |
