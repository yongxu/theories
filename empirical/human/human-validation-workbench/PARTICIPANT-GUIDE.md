# Participant Guide · 参与者指南 (`HVW1`)

[README](README.md) · [Protocol](PROTOCOL.md) · [Cold-Read Guide](../../theories/becoming/review/HUMAN-COLD-READ-GUIDE.md)

> **Privacy & Local-Only Guarantee / 隐私与纯本地承诺:**  
> All logs stay strictly on your local machine (`127.0.0.1`). There is zero telemetry, zero external network traffic, and zero paid API calls.  
> 所有记录仅保存在你的本地机器（`127.0.0.1`），无任何外部网络请求、无遥测、无付费算力调用。

---

## English Guide

1. **Who this is for:** Real human participants (`actor_type == "human"`) testing whether Open Mirror / Wen live-feedback cards help spot blind spots over 7 distinct days without causing alert fatigue or atrophy.
2. **Initialize your local workspace (10 sec):**
   ```sh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py init --workspace ./local_hvw_runs --participant reader_01
   ```
3. **Daily use (~2–3 min/day for 7 distinct days):**
   - Launch the calm local web UI (`127.0.0.1` only):
     ```sh
     PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py serve --workspace ./local_hvw_runs --host 127.0.0.1 --port 8791
     ```
   - Or log directly via CLI `session` after an actual human–AI exchange.
   - For each session, record honestly:
     - **`user_kept_on` (`true`/`false`)**: Did you keep the mirror/feedback enabled, or turn it off?
     - **`mode` (`compact`/`deep`)** and **`flag_count`**: How many flags/badges did the compact card show?
     - **`helped_spot_blindspot` (`true`/`false`)** and **`too_verbose` (`true`/`false`)**.
     - **`unmapped_edge` (optional text)**: Any real-world situation or concept the mirror missed (`依然未知` / `unmapped_yet`) — never deleted as "deadwood".
     - **`verbatim_notes`**: Your honest unedited observation before viewing any scoring report.
4. **Check integrity & 7-day report:**
   ```sh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py validate --workspace ./local_hvw_runs
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py report --workspace ./local_hvw_runs
   ```
5. **No coercion & boundary honesty (`验 ⊭`, `独 ⊭`):** Turning the mirror off or reporting `too_verbose` is valuable data, not a failure on your part. Finite logs carry `NEVER_CERTIFIED_BY_FINITE_LOGS` and `lean_anchors == []`.

---

## 中文指南

1. **适用对象：** 真实人类参与者（强制 `actor_type == "human"`，严禁任何 AI/合成日志冒充），用于检验敞镜（Open Mirror）与文理实时反馈在连续 7 个不同自然日内，是否真能照见盲区而不造成疲劳或依赖萎缩。
2. **初始化本地工作区（10 秒）：**
   ```sh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py init --workspace ./local_hvw_runs --participant reader_01
   ```
3. **每日记录（连续 7 个不同日期，每日约 2–3 分钟）：**
   - 启动本地安静网页界面（仅限 `127.0.0.1`）：
     ```sh
     PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py serve --workspace ./local_hvw_runs --host 127.0.0.1 --port 8791
     ```
   - 或在真实人机交互后通过命令行 `session` 记录。
   - 请按真实体验如实填写：
     - **`user_kept_on`（开启/关闭）**：你是否愿意继续开着提示，还是关闭了它？
     - **`mode`（`compact`/`deep`）** 与 **`flag_count`**：精简卡片给出了几条提示标记？
     - **`helped_spot_blindspot`**（是否帮你想到了原本漏掉的盲区）与 **`too_verbose`**（是否觉得啰嗦/打扰）。
     - **`unmapped_edge`（选填）**：工具没覆盖到的真实边缘情境（作为 `依然未知` 保留，绝不当死字删掉）。
     - **`verbatim_notes`**：如实记下原始感受；提交即自动生成 SHA-256 锁定摘要。
4. **校验完整性与查看 7 日终止判据报告：**
   ```sh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py validate --workspace ./local_hvw_runs
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py report --workspace ./local_hvw_runs
   ```
5. **诚实边界（`验 ⊭` · `独 ⊭`）：** 关掉工具或标为“太啰嗦”正是最关键的负向证伪信号。任何有限人机日志均锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS` 且 `lean_anchors == []`。
