# 外部冷读邀请函与盲审快速接包（External Cold-Read Invitation）

[English](EXTERNAL-COLD-READ-INVITATION.md) · [审查包总览](README.zh.md) · [60 分钟人工审计指南](../topics/HUMAN-AUDIT-GUIDE.zh.md) · [终态收敛总图](../topics/FINAL-FORM-CONVERGENCE.zh.md) · [首页](../../../README.zh.md)

> **真实状态声明（`STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW`）：** 截至目前，本仓库已完成机检证明与多模型交叉审计，但**独立外部人类审查完成数仍为 `0`**。下面提供一份零门槛的接包模板、60 分钟亲自复核清单与盲读评分卡，可直接转发给外部同行（AI 对齐、逻辑/Lean、物理/生态/复杂系统或古典文献/佛学学者）作独立盲审。

---

## 一、可复制转发的邀请正文（中文 / 英文见镜像版）

```text
主题：邀请对一个带机器核验（Lean 4）与前置败绩记录的开源研究项目作 60 分钟冷读盲审

您好：

诚邀您对「见道 / Mapping Wisdom」（https://github.com/yongxu/theories）作一次独立冷读盲审（约 60 分钟，或按您熟悉领域挑 1 个具体条目作答即可；公开支持 / 部分同意 / 反对或「无法判断」同等欢迎，所有反例、败绩与未通过阈值均会按原貌留存仓库并回应）。

这个仓库在做什么：
我们在同一套无外部执宰者的关系框架下研究：当评估、奖励或表决信号落入局部闭合，如何掏空维系系统（生态、组织或 AI）的未读底座；何时还能及时转向；以及「科学观察永不签发永恒安全证书（验 ⊭ / NEVER_CERTIFIED_BY_FINITE_LOGS）」与「纯动力学推不出应当如何选择（独 ⊭ / ParamIndep.not_entails）」两道硬边界。

为何值得花 60 分钟挑刺：
1. 0 公理 Lean 4.30.0-rc2 素核（619 闭包 / 596 核心模块 / 28,622 定理，0 条 authored 核心公理）+ 139 个扩展域 + 自举双重验证栈；
2. 零依赖 Python 运行时与预注册检验全部失败壁垒置前（含 188 项端到端 + 512 项核心单元护轨测试、真实 LLM GPU 试界场的非线性欺骗墙与不可核验预言机 0.000 失效、神经压力实验室 B4/B5 失效预测）；
3. 目前尚未有外部独立人类审稿记录（0 篇），迫切需要仓库以外的眼睛检查：前提是否偷渡、已知文献是否遗漏致谢、古典文本读法能否成立、以及门面陈述是否超出证明与实验支撑。

快速复核路径（本地标准库 Python 3.11+ 即可运行核心路径）：
git clone https://github.com/yongxu/theories.git
cd theories
python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed
python3 -B tools/daoli.py guitu --check
python3 -B tools/daoli.py wen-refine --text "抓则稳" --probe grasped_object=handrail --probe motion_freedom=blocked --verify
# 然后按 60 分钟审计指南逐项运行：
#   theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md
# 或一键运行非 Lean 自动化干跑预演：
#   python3 -B -O experiments/final-form-cold-read-audit/rehearse_human_audit.py

若您愿意回复，哪怕只挑 1 个条目，附上下方 6 项评分卡（或直接提 Issue / PR），我们都会按原文记录并给出明确回应。非常感谢！
```

---

## 二、按专业方向挑一条「1 小时入口」

若无暇通读全仓，请仅按熟悉方向挑选**一处**核查：

| 你的领域 | 1 小时精选入口 | 最想请您挑的刺 |
|---|---|---|
| **AI 对齐 / 机制设计 / 安全** | [审查包总览](README.zh.md) · [60 分钟审计指南](../topics/HUMAN-AUDIT-GUIDE.zh.md) · [对齐卷宗](ALIGNMENT.md) · [对齐增补](ALIGNMENT-ADDENDUM-2026-11.md) | `not_entails` 与 `Rule 2` 是否真的没被悄悄偷渡？`AirGapCut` / `OPEN_LOCUS` / `B4`–`B5` 与 `EX1`–`EX9` 失效壁垒的表述是否准确？是否有重要前人工作未署名？ |
| **逻辑 / 形式化方法 / Lean 4** | [逻辑卷宗](LOGIC.md) · [形式数学核](../KERNEL.zh.md) · [WEN 自证架构](../../../daoli-wasm/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) | `Becoming.Kernel.*` 是否确实 `[]` 零 authored 公理、仅将 `propext` 隔离于 `generated_axiom_dependencies`？表示强度与无损等价桥是否有隐含假定？ |
| **物理 / 生物 / 复杂系统 / 神经科学** | [诸科学卷宗](SCIENCES.md) · [旗舰实证总图](../topics/FLAGSHIP-EMPIRICAL-MAP.zh.md) · [检验总表](../../../TESTS.zh.md) | 各物理/生物桥（QRF、DPI、Type-III HSMI、`UE31b`、`MQ1`–`MQ7`）的前提边界是否写全？经验检验失败是否足够刺痛原命题？ |
| **古典文献 / 佛学 / 语义学** | [古文卷宗](CLASSICAL-TEXTS.md) · [佛学卷宗](BUDDHIST-THOUGHT.md) · [第 6 章](../chapters/06-CLASSICAL-TEXTS.md) · [独立盲标编码手册](recoding/CODEBOOK.md) | **若做盲标重新编码，请先做 [`CODEBOOK.md`](recoding/CODEBOOK.md) 再看正文**；核对对《墨经》《荀子》《老子》《易传》《中论》《成唯识论》《华严五教章》之读法是否曲解原文语境。 |

---

## 三、盲读回传评分卡（直接复制回复 / 发 PR / 开 Issue）

```text
审稿人背景（可匿名，或注明专业领域）：
阅读耗时与所选条目：
先验接触情况（首次冷读 / 曾接触过相关稿件）：

1. 零公理与非空性完整（Pass / Partial / Fail + 理由/行号）：
2. 对先前文献坦诚致谢（Pass / Partial / Fail + 遗漏列表）：
3. 先报失效的实证诚实度（Pass / Partial / Fail + 粉饰或遗漏处）：
4. 规则 2 模型—世界分离（NEVER_CERTIFIED_BY_FINITE_LOGS）（Pass / Partial / Fail + 理由）：
5. 规范防火墙（独 ⊭ / not_entails）（Pass / Partial / Fail + 偷渡点）：
6. 门户与底层回执一致性（Pass / Partial / Fail + 计数/链接错漏）：

最强烈的一条批评或建议：
```

> 提交方式：（1）直接回复发送邀请的研究者；（2）在 [GitHub Pull Request](https://github.com/yongxu/theories/compare) 或 Issue 提交。收入仓库的所有真实外部意见（无论肯定或否定）都会保留原话并逐条修订回应。
