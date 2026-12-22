# 八份计时卷的分歧在哪里

[答卷索引](README.md) · [原卷](../../../history/retired-protocols/wen-mirror-pilot-v1/PILOT-SHEET.zh.md) · [题钥](../../../history/retired-protocols/wen-mirror-pilot-v1/PILOT-KEY.json)

八份计时卷共 64 次判定，60 次与题钥一致，4 次存疑。**分歧都在 P03**。其余七题的判定完全一致，清晰度却有差别。P01 的八份评分都是 2 分。

| 阅读视角 | 文言与题钥一致 | Lean 与题钥一致 | 存疑题 | 逐题秒数之和 |
|---|---:|---:|---|---:|
| [C1 训诂](PILOT-SHEET.C1.zh.md) | 4/4 | 4/4 | 无 | 40 |
| [C2 句读](PILOT-SHEET.C2.zh.md) | 4/4 | 4/4 | 无 | 38 |
| [M1 数理逻辑](PILOT-SHEET.M1.zh.md) | 4/4 | 3/4 | P03 | 36 |
| [M2 离散数学](PILOT-SHEET.M2.zh.md) | 4/4 | 4/4 | 无 | 35 |
| [P1 分析哲学](PILOT-SHEET.P1.zh.md) | 4/4 | 3/4 | P03 | 33 |
| [P2 科学哲学](PILOT-SHEET.P2.zh.md) | 4/4 | 4/4 | 无 | 34 |
| [E1 系统架构](PILOT-SHEET.E1.zh.md) | 4/4 | 3/4 | P03 | 40 |
| [E2 编程语言设计](PILOT-SHEET.E2.zh.md) | 4/4 | 3/4 | P03 | 38 |

| 呈现 | 与题钥一致 | 题钥判夸大且被识别 | 清晰度均值（满分 5） | 逐题用时中位数 |
|---|---:|---:|---:|---:|
| 文言 | 32/32 | 16/16 | 3.47 | 4 秒 |
| Lean | 28/32 | 16/16 | 4.28 | 5 秒 |

按[原计分器](../../../history/retired-protocols/wen-mirror-pilot-v1/record_pilot_response.py)逐卷只读计分，存疑不计为答对。每种呈现各汇集 32 行计算均值和中位数。[初次作答](untimed.zh.md)的计时失效，未并入上表。初卷也有五份在 P03 存疑，其中 M2、P2 在计时组判为成立，E1 则相反。同一视角换一个上下文就可能给出不同判断。

## 交卷后回查

**P03 的核要求所有可达状态都合格。** [C2](PILOT-SHEET.C2.zh.md)按中文正文理解可行核，认可等价式。[M1](PILOT-SHEET.M1.zh.md)等四卷追问，仅凭函数名如何确定是所有可达状态都合格，还是存在一条合格路径？[核的定义](../../../formal/Dao/Core/Kernel/Fixpoint.lean#L267-L269)写的是 `∀ t, Reach P s t → guard t`。[门控定理](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean#L46-L51)把这项全称要求与起点放行相连。中文正文与此吻合。若以后修卷，可以附上该定义，并在英文中也明写起点条件。原答卷保留存疑，补上定义后能否减少分歧仍待检验。

**P06 的中英文说到了不同的地方。** 英文止于比较两个列表的效用最大值。中文括注又提到抗关机。[C1](PILOT-SHEET.C1.zh.md)与 [E2](PILOT-SHEET.E2.zh.md)都指出，若要从大小关系推到实际行为，还要知道行动者能否执行该选择、是否按此效用选择。只看最后的判定，看不出这一步区分。

这八个上下文共用模型和项目说明，其中的[前缀分裂例子](../../../AGENTS.md#what-to-work-on)可能为 P08 提供线索。两种呈现分配到不同题目，计时也含调度开销。这组答卷只能定位值得核对的文字和定义，无法据此比较真人阅读速度或断言某种写法更易读。
