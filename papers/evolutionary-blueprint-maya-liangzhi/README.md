# Paper 7 — 从因果穿透到去蔽与扩充：演化蓝图、语言妄想（*Maya*）与王阳明“良知”的机检形式化研究

> **本地独立稿件声明（`AGENTS.md` 规则 7）：** 本目录属于统一论文集 [Mapping Wisdom (道理) Paper Collection](../README.md)，严格保存在本地 Mac 上，未推送、未投稿、未外发。

## 目录内容

- **[paper-zh.md](paper-zh.md)** — 完整中文跨学科论文（系列编号 **Paper 7**，行 `PP4`），包含：
  - **§1**：内在因果流（`08-METHOD.md`）与跨尺度因果穿透（`x + f(x)` 严格标注为说明性结构类比而非 Lean 定理）；
  - **§2–§4（Stratum 1）**：基于当前 `main` 上 **`12` 份 SHA-256 绑定验证收据、`39` 个 Lean 文件、`72` 条核心声明**（`Lean v4.30.0-rc2`，`44` 条零公理 `[]` + `28` 条标准三公理 `Std 3`，零 `sorryAx`）的三支柱形式证明体系；
  - **§5（Stratum 2 / Firewall 1）**：真实生物（`UE31b`、`MQ1/2/6`、`UE32`、`MQ3/7`）、状态系统（`ECL-B1..B4`、`R3_SUB_CADENCE_STEALTH_BURST`、`CAHR`、`LSO-TCLAB`、`RAD-GZIP-1`）、神经/大模型审计（`RT Stage 2`、`NASL-B5`、`PL-P1`、`LLM-AUDIT-RESULTS`）、前沿大模型因果接口基准（`AD1`–`AD3`）与本文配套 `EL1` 预注册计算压力实验室的经验记录、失败墙及同行评审勘误；
  - **§6（H1 / H2 / H3 专题探索）**：王阳明“良知”究竟是局部演化底盘（H1）、深层跨尺度结构共振（H2）还是先验本然事实（H3），与 `06-CLASSICAL-TEXTS.md` D54 读法、`#cx-zhishan-liangzhi` 分歧记录及 `THEWAY.md` `19` 说法 / `21` 链接（`0/21` 一致、`0/21` 相反）盲审记录对勘，并给出 **4 组可区分 H1 与 H2 的跨学科实证设计**；
  - **§7（AI 对齐）**：基于感知、更新与可撤回接口属性（而非简单类比类别）讨论构造性防线与 `tools/daoli.py`（`83` 项 `-O` 单元测试通过）；
  - **§8**：覆盖全部 `72` 条 `main` Lean 定理的 6 列**前提—定理—主张—反例审查表**。
- **[citations.json](citations.json)** — 机器可读声明锚点清单，记录 `P1.1`–`P1.32`、`P2.1`–`P2.19`、`P3.1`–`P3.21` 共 `72` 条定理的精确声明名、源码路径、行号、声明类型、公理谱、所属 `main` 收据路径及规范化 **`header_signature`**（用于防 Lean 重构时静默篡改定理陈述）。
- **[companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md)** & **[companion/REFEREE-GUIDE.md](companion/REFEREE-GUIDE.md)** — 双模型家族（OpenAI Codex `cx -m astra` 与独立只读 `research` 子代理 `pro`）匿名同行评审意见、逐条修订对照矩阵与本地一键复现审稿指南。
- **[verify_citations.py](verify_citations.py)** — 纯标准库 `-O` 安全防过期核查脚本，支持三种模式：
  - `--strict-lines`（默认）：强校验 12 份 `main` JSON 收据、SHA-256、零 `sorryAx`、零禁用词、精确行号、公理谱、`header_signature` 与 §8.1 审查表一致；
  - `--gate`（门禁保护模式）：纳入仓库 `gate.py`，对数学/收据/公理/`header_signature` 漂移与缺失声明**硬失败**，对单纯无害的行号位移发出 `[NOTICE]` 提示；
  - `--sync`（自动同步行号）：当 Lean 重构仅移动了声明位置而陈述未变时，自动同步 `citations.json` 与 `paper-zh.md` 的行号并复验 `--strict-lines`。

## 本地验证与同步命令

```bash
# 1. 严格全检（含精确行号）
python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --strict-lines

# 2. 门禁模式（防 Lean 重构静默破坏）
python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --gate

# 3. 若 Lean 重构仅导致行号位移，自动同步行号并复检
python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --sync
```
