# 《文》与 Lean 试卷的 AI 答卷

准备自己试答时，请先完成[空白卷](../../../history/retired-protocols/wen-mirror-pilot-v1/PILOT-SHEET.zh.md)。下列答卷和[计分与分歧](RESULTS.zh.md)含答案。

四个方向各有两份计时卷。每份保留原卷末尾的八行作答表。各卷独立填写，未按题钥改写。

| 方向 | 第一份 | 第二份 |
|---|---|---|
| 古汉语 | [C1 训诂](PILOT-SHEET.C1.zh.md) | [C2 句读](PILOT-SHEET.C2.zh.md) |
| 数学 | [M1 数理逻辑](PILOT-SHEET.M1.zh.md) | [M2 离散数学](PILOT-SHEET.M2.zh.md) |
| 哲学 | [P1 分析哲学](PILOT-SHEET.P1.zh.md) | [P2 科学哲学](PILOT-SHEET.P2.zh.md) |
| 工程与语言 | [E1 系统架构](PILOT-SHEET.E1.zh.md) | [E2 编程语言设计](PILOT-SHEET.E2.zh.md) |

## 答卷如何取得

2026-12-20，取本地 `cb5169f12b` 的试卷。八个同模型 AI 在各自的新上下文里通读原卷，依顺序逐题提交。每次提交后锁定该行。协调者看过交接材料和含答案的说明，未参与作答。答卷者未获分发题钥、规格、交接材料或其他人的回答。会话自带的项目总纲含相关例子，不能保证毫无线索。角色指定阅读视角，不代表真人资历或独立模型样本。

[第一组八份作答](untimed.zh.md)的计时工具跨进程取差失效。为补齐用时，另开八个新上下文，沿用同一组视角和原卷。上表只列这次计时有效的答卷。两组相同编号对应不同答卷者。

用时从通读后逐题再次显示到提交，含模型生成、工具调用和调度时间，按秒四舍五入。清晰度是答卷者给出的 1–5 分。两组均不写入真人试运行账本。复核计时卷时请在仓库根使用只读计分，例如下行命令。

```sh
python3 -B history/retired-protocols/wen-mirror-pilot-v1/record_pilot_response.py --dry-run --input empirical/agents/wen-mirror-pilot-v1/PILOT-SHEET.C1.zh.md
```

原卷 SHA-256 为 `6853c15744d29cd8982c85f3560cde00d25de3f4a35ea01bc2b068e64a300646`。
