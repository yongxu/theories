# 15 分钟真人冷读指南（`初读`）

[首页](../../../README.zh.md) · [English](HUMAN-COLD-READ-GUIDE.md) · [审查包](README.zh.md) · [快速入门](../topics/START-HERE.zh.md) · [一页全览](../ONE-PAGE.zh.md) · [1 小时审计](../topics/HUMAN-AUDIT-GUIDE.zh.md)

> **当前状态：** `awaiting_human_run`（依 [`AGENTS.md`](../../../AGENTS.md) 规则 7，目前仅限本机本地自测，待 Ren 授权后再对外发布；**尚未记录任何真人实测结果**）。
>
> **用途：** 为 Ren（以及日后规则 7 允许时的外部真人读者）提供一份实操、无水分的 15 分钟自测流程，在无事前讲解的情况下实地检验：首页与入门页是否讲得清、案例迁移是否做得通、`PRC8` 全句中文编译器与本地 IDE/插件工具链能否顺手跑起来。

**动手前两条纪律：**
1. **先存作答，再开答案。** 案例迁移题与盲评条目，必须先原样保存自己的首次作答，再打开评分标准。
2. **守住两道边界（`⊭`）。** 任何有限检验或工具通过，都不证现实世界永恒满足前提（`验 ⊭`，`NEVER_CERTIFIED_BY_FINITE_LOGS`）；纯动力学也推不出伦理应当（`独 ⊭`，`not_entails`）。

---

## 15 分钟流程总览

| 轨道 | 用时 | 实际操作 | 盲测纪律 |
|---|---:|---|---|
| **轨道 A · 理论与迁移冷读** | 约 5 分钟 | 读 [`START-HERE.zh.md`](../topics/START-HERE.zh.md)（或 [`ONE-PAGE.zh.md`](../ONE-PAGE.zh.md) 短路）→ 作答 [`REPAIR-COOP-TRANSFER.zh.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.zh.md) 或 [`PUBLIC-MAP-TRANSFER.md`](../../../experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER.md) | 写完并保存后再开评分标准 |
| **轨道 B · 工具链与中文编译器冷读（`PRC8 M5.5`）** | 约 10 分钟 | 盲评 [`HUMAN-BLIND-PACKET.md`](../../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md) `T1–T8` → 实测 CLI / 离线 `见道` IDE v2（[`daoli-wasm/web/README.md`](../../../daoli-wasm/web/README.md)） / VS Code 插件（[`tools/vscode-daoli/README.md`](../../../tools/vscode-daoli/README.md)） | 锁定 `T1–T8` 后再开评分脚本与标准 |

*（[`COLD-READ-2026-12-05.md`](COLD-READ-2026-12-05.md) 与 [`BLIND-EVAL-REPORT.md`](../../../experiments/prc-phase3-eval/BLIND-EVAL-REPORT.md) 仅记录 AI 模型冷读，不代替真人实测。若需 60 分钟逐行核对 Lean 证明与失败墙，请转至 [`HUMAN-AUDIT-GUIDE.zh.md`](../topics/HUMAN-AUDIT-GUIDE.zh.md)。）*

---

## 轨道 A（60 秒–5 分钟）— 理论与迁移冷读

1. **限时读一篇入门（1–3 分钟）：**
   - 打开 [`START-HERE.zh.md`](../topics/START-HERE.zh.md)（[English](../topics/START-HERE.md)）；若时间更充裕，也可按 [`ONE-PAGE.zh.md`](../ONE-PAGE.zh.md) 提示走“**它是什么** + **一个情形** + 下表 + **伦理**”短读法。
   - 记下读完用时，并顺手标出任何读起来别扭、跳步或感觉说重了的句子。
2. **闭卷做一道陌生案例迁移题（2–3 分钟）：**
   - **只看**刚才读的那一篇，用自己的话作答 [`REPAIR-COOP-TRANSFER.zh.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.zh.md)（两家维修店，一辆维修车；[英文版](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.md)）。
   - 若想加练第二个陌生案例，可继续作答 [`PUBLIC-MAP-TRANSFER.md`](../../../experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER.md)（两张裁切台，英文）。
   - 务必先原样保存首次作答，再打开对照页。
3. **保存后再对照评分标准：**
   - 修车合作社：[`REPAIR-COOP-TRANSFER-KEY.zh.md`](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.zh.md)（[英文版](../../../experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.md)，`0–5` 项 + 材料使用与适用界限）。
   - 两张裁切台：[`PUBLIC-MAP-TRANSFER-KEY.md`](../../../experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER-KEY.md)（`0–5` 项 + `0–1` 依材使用）。

---

## 轨道 B（5–10 分钟）— 工具链与中文编译器冷读（`PRC8 M5.5`）

1. **记号盲评与缺陷定位（4–6 分钟）：**
   - 打开 [`HUMAN-BLIND-PACKET.md`](../../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md)，按 [`HUMAN-AB-BLIND-PROTOCOL.md`](../../../experiments/prc-phase3-eval/HUMAN-AB-BLIND-PROTOCOL.md) 择一作答组（`Form X` 四通道 `文`、`Form Y` 英文 Lean 或 `Form Z` 纯汉字散文）。
   - 可选**纯冷读（不看参考页）**，或先用 1 页 [`PRIMER-V1-REFERENCE.md`](../../../experiments/prc-phase3-eval/PRIMER-V1-REFERENCE.md) 热身（目标上手时间 `≤ 15` 分钟）。
   - 逐条记录 `T1–T8` 的：7 选 1 标签、层级（Stratum）、1 句话定位、耗时秒数、把握度（`1–5`）。
   - **全部 8 题锁定写入下方记录表之前，切勿打开** [`ANSWER-KEY-AND-RUBRIC.md`](../../../experiments/prc-phase3-eval/ANSWER-KEY-AND-RUBRIC.md) 或 [`score_blind_eval.py`](../../../experiments/prc-phase3-eval/score_blind_eval.py)。
2. **本地编译器与 IDE 实操（3–4 分钟）：**
   - **10 秒零构建 CLI 试跑（仅需 Python 3 标准库）：**
     ```sh
     python3 -B -O tools/daoli.py diagnose ecological_fishery_mussel_bed
     python3 -B -O tools/daoli.py zh-judge 外推则坠。 --situation physical_cup_edge --json
     ```
   - **离线 `见道` IDE v2（[`daoli-wasm/web/README.md`](../../../daoli-wasm/web/README.md)）：** 按该说明构建 6 个零导入 WASM 模块并运行 `copy_wasm.mjs` 与 `serve_local.mjs`，浏览器打开 `http://127.0.0.1:8787`，实测：
     - **`证 · Prove (文 1.0)`**（`daoli-elab` 多模块 `引` DAG、`构/类/例`、`算`、`化/得/链` 与独立 `daoli-kernel` `DCERT` 重放）；
     - **`语 · Semantic CGG`**（Op `12` `SemExpr` 与 Op `13` `VerbSchema` 验证，返回 `KERNEL_VERIFIED` / `UNDECIDED_UNMAPPED_YET` / `REJECTED_FW2` / `REJECTED_READING_U` / `KERNEL_REJECTED`）。
   - **本地 VS Code 插件（[`tools/vscode-daoli/README.md`](../../../tools/vscode-daoli/README.md)）：** 运行 `code --extensionDevelopmentPath="$PWD/tools/vscode-daoli" .`（或按 README 在本地建符号链接），打开 `.wen` / `.daoli` / `.dl` 测试句（如 `外推则坠。` / `遮者，使彼以为开而实闭也。` / `鲲。`），检查 Firewall 2 报错（`Error`）、悬停层级与 `OperatorKind → ConstId`，以及未入库字（如 `鲲`）是否诚实标为 `Information`（`依然未知`，绝不作“死字”删改）。编译器架构总览见 [`ARCHITECTURE.zh.md`](../../../daoli/semantic_compiler/ARCHITECTURE.zh.md)。

---

## 真人冷读记录表（`status: awaiting_human_run`）

*未完成真人实测前保持空白；严禁将 AI 跑分填入真人字段。*

```text
status: awaiting_human_run
reader_id: ________
scope: local_mac_rule7 | external_authorized
date_utc: ________
script_fluency: en | zh | bilingual
prior_exposure: none | brief | author
```

### 轨道 A 记录 — 理论与案例迁移

| 步骤 | 所用材料 | 用时 (分:秒) | 得分 | 卡点 / 别扭或不准确之处（原话摘录） |
|---|---|---:|---:|---|
| A1 · 入门精读 | `START-HERE.zh.md` / `ONE-PAGE.zh.md` | `__:__` | — | |
| A2 · 迁移案例 1 | `REPAIR-COOP-TRANSFER.zh.md` | `__:__` | `__/5`（依材：`__/1`） | |
| A2b · 迁移案例 2 *（可选）* | `PUBLIC-MAP-TRANSFER.md` | `__:__` | `__/5`（依材：`__/1`） | |

### 轨道 B 记录 — 盲评与 `PRC8 M5.5` 工具链

| 步骤 | 条件 / 界面 | 用时 (分:秒) | 结果 / 得分 | 卡点与上手摩擦记录 |
|---|---|---:|---:|---|
| B1 · 记号盲评（`T1–T8`） | `Form X / Y / Z` · 参考页 `无 / 有（__ 分）` | `__:__` | 命中 `__/8` · 阳控误报 `__/2` · 把握 `__` | |
| B2a · CLI（`tools/daoli.py`） | `diagnose` + `zh-judge`（`-B -O`） | `__:__` | 通过 / 失败 / 跳过 | |
| B2b · 离线 `见道` IDE v2 | `daoli-wasm/web/`（`证` + `语` 标签） | `__:__` | 通过 / 失败 / 跳过 | |
| B2c · VS Code `见道` 插件 | `tools/vscode-daoli/`（`daoli lsp --stdio`） | `__:__` | 通过 / 失败 / 跳过 | |

**15 分钟总评（顺畅之处 / 阻滞之处 / 最值得优先修的一处）：**

```text
冷读中直接成立、顺畅的部分：

前 15 分钟里卡住或让人起疑的部分：

对外给人看之前最值得先改的一处：
```
