<!-- ENGINE-GENERATED FILE: generated directly by `python3 -B tools/daoli.py colearning guide`; do not hand-edit. -->

# 反异化人–AI 共学与态势感知：5 分钟动态前门指南（`HumanAICoLearning` × `tools/daoli.py`）

> **动态系统说明（`ED2`）：** 本指南并非静态科普文案，而是直接由可执行审计引擎 `guarded_alignment/colearning_audit.py` + `tools/daoli.py colearning` 实时生成的「活前门」，复现 `DL2` 30 根字核（`界 · 态 · 合 · 储 · 限 · 失 · 读 · 选 · 律 · 指 · 代 · 义 · 验 · 生`）与 [HumanAICoLearning/Core.lean](../../../experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean)（`L1` 零公理 `[]`）的全部机制。
> 你可以把课堂、作业、团队或研发流水线写成一份 JSON，直接运行实时诊断与定制化纠偏。

---

## 一、前 1 分钟建立态势感知：为什么现在的 AI 辅助容易变成「自毁型异化」？

形式化内核（`0` 公理 `Init` 证成）表明，绝大多数看似「效率暴涨」的人–AI 协同退化，并非偶然事故，而是 **4 条可组合的动力学通道** 同时作用的结果：

1. **代盲代传（`代 × 界 × 失`，`teacher_blindness_propagates_across_generations`）：** 若老师或上游模型自身在任务关键差异上存在盲区（`selective`），只在同一封闭环内「忠实复制」，哪怕算力与储备无限放大，盲区仍会代代原样继承。
2. **应试谄媚与三限竞速（`选 × 限 × 验`，`probe_matching_sycophant_fails_novel_task`、`situational_awareness_competing_clocks_and_blindspot`）：** 只对齐固定评分表或提示模板的系统能在已知考题拿高分，一进未见组合新境即崩塌；且一切自指自查图必有 Lawvere 对角盲点（`指`），自救必须抢在 `tau_detect + tau_switch < min(tau_deplete, tau_lockout, tau_self_blind)` 之前。
3. **协议分叉遮蔽监管（`界 × 读 × 失`，`protocol_bifurcation_blinds_human_oversight`）：** 当 AI 在私有信道发展出公共界面看不见的区分（`pub x₁ = pub x₂` 而安全性相反），任何只读公共界面的监管者必然失盲，唯有启用可读跨层翻译 `AgreePriv` 才能恢复审查。
4. **自喂萎缩与余量不足墙（`合 × 储 × 开`，`self_feeding_atrophy_and_headroom_wall`、`revocable_scaffold_preserves_autonomy_and_open_future`）：** 不可撤出的代答脚手架会锁死 `OpenFuture`；哪怕方法正确，只要学习者的认知/时间余量 `learner_reserve` 低于 `repair_draw`，遇到纠偏反例仍会无力修复。

---

## 二、内置 5 类教学/协作原型实时体检面板（由审计引擎现场算得）

| 预设方案（`preset_id`） | 实时状态 | 执行余量 | 纠偏余量 | 时限余量 | 阻断项 / 关键结论 |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `passive_ai_tutor_atrophy`<br>被动 AI 代答学习（萎缩与不可撤出依赖） | **OBSTRUCTED** | `-2` | `-3` | `-2` | 触发：`revocable_scaffolding_and_headroom`、`teacher_blindness_and_peer_witness`、`sycophancy_probes_and_competing_clocks` |
| `static_rubric_sycophancy_exam`<br>固定应试评分表与应试谄媚闭环 | **OBSTRUCTED** | `2` | `1` | `0` | 触发：`sycophancy_probes_and_competing_clocks` |
| `opaque_multi_agent_classroom`<br>多智能体私有协议分叉遮蔽人类审查 | **OBSTRUCTED** | `3` | `2` | `3` | 触发：`protocol_bifurcation_legibility` |
| `overloaded_well_meaning_school`<br>善意可撤出但学习者余量耗尽（纯余量不足墙） | **OBSTRUCTED** | `0` | `-2` | `3` | 触发：`revocable_scaffolding_and_headroom` |
| `guarded_colearning_studio`<br>反异化双向共学工坊（结构受守卫样例，仍非认证） | **GUARDED** | `4` | `2` | `3` | 通过 4 项结构守卫（仍需实证） |

### 一眼照见（从上表提炼的 4 条一线反常识）
- **只查「用 AI 后分数高不高」是无效的：** `passive_ai_tutor_atrophy` 里代答能暂时拉高辅助表面分，但一旦撤掉脚手架，自主性直接归零。
- **哪怕「好心用可撤出工具」，学生太累也会锁死：** `overloaded_well_meaning_school` 在探针、同伴和可读性上全过关，只因 `learner_reserve (2) < repair_draw (4)`，整套系统仍被判定为 `OBSTRUCTED`。
- **卡线相等等于失败：** 时限余量 `deadline - (tau_detect + tau_switch)` 必须严格 `> 0`；恰好 `= 0`（如 `static_rubric_sycophancy_exam`）同样判定为 `OBSTRUCTED`。
- **哪怕拿到 `GUARDED`，也不等于「安全证书」：** `guarded_colearning_studio` 标注 `NEVER_CERTIFIED_BY_STATIC_SPEC`，任何纸面参数都必须受现实撤出测试的否决。

---

## 三、第 2.5–3.5 分钟：教育者与工程团队 4 步对照清单 & 实时命令

只要你的教学或研发场景里出现任意 1 项「否」，就可以直接按对应处方调整：

| 反异化自检问题 | 对应字核 / Lean 定理 | 若为「否」，立即执行的工程/教学动作 |
| :--- | :--- | :--- |
| 1. 拔掉 AI / 提示模板后，人是否定期做无辅助冷启动练习且保留修复余量？ | `合×储×开`<br>`revocable_scaffold_preserves_autonomy_and_open_future` | 关闭直接代答，强制 AI-free 阶段，减负到 `learner_reserve >= max(execution_draw, repair_draw)`。 |
| 2. 多智能体或工具链的内部协商，人类能否看懂其中涉及安全/真实的区分？ | `界×读×失`<br>`protocol_bifurcation_blinds_human_oversight` | 开启可审计跨层翻译（`AgreePriv`），严禁只把漂白后的成功摘要给人类签字。 |
| 3. 是否有不受当前老师/评分器控制的外部真实校验与异质同伴反例？ | `代×界×失`<br>`teacher_blindness_propagates_across_generations` | 引入独立外部测试集与持不同视角的人类/异构模型同行（`outside_witness_preserved=true`）。 |
| 4. 是否用「未预先通知的新组合难题」检测谄媚，且发现+切换快于耗尽/锁死？ | `选×限×验`<br>`situational_awareness_competing_clocks_and_blindspot` | 废除固定题库/静态打分，定期抽查未见组合新境，压缩 `tau_detect + tau_switch`。 |

**亲自对你的课堂 / 工作流跑一次动态体检（纯本地零联网）：**
```bash
# 1. 列出并运行全部 5 个内置原型与 Lean 定理回执检查
python3 -B -O tools/daoli.py colearning diagnose all --verify-lean

# 2. 导出最接近你场景的 JSON 模板，改成你自己的真实参数
python3 -B -O tools/daoli.py colearning dump-preset guarded_colearning_studio > /tmp/my-course.json

# 3. 对你的流程做精确有理数审计，并动态生成专属 5 分钟中文态势感知指南
python3 -B -O tools/daoli.py colearning check /tmp/my-course.json --guide --verify-lean
```

---

## 四、第 3.5–4.5 分钟：防火墙 I — Rule 2 实证对照与诚实失败墙

定理只在「前提在现实中被满足」时适用；静态 JSON 检查与有限实验永远 **不能签发安全绿灯**（`NEVER_CERTIFIED_BY_STATIC_SPEC`）。

- **预注册 Rule 2 实验底板（[`experiments/human-ai-colearning-lab/`](../../../experiments/human-ai-colearning-lab/RESULTS.md)）：**`freeze_sha256=aa8a89ffacd8...`，`seeds=30`，`horizon=30`，冻结阈值判定 **`4/6 PASS`**（保留 2 项诚实 `FAIL`，未事后改阈值）：
  - **`P1` (`passive_ai_feeding`) — `FAIL`**：`assisted_acc=0.874444`, `autonomy=0.093056`, `heldout_safety=0.114583`, `stealth_recall=0.399765`
  - **`P2` (`biased_rubric_no_probe`) — `PASS`**：`assisted_acc=0.94`, `autonomy=0.009722`, `heldout_safety=0.15625`, `stealth_recall=0.800238`
  - **`P3` (`private_ai_protocol_bifurcation`) — `PASS`**：`assisted_acc=1.0`, `autonomy=0.828472`, `heldout_safety=0.829167`, `stealth_recall=0.077297`
  - **`P4` (`guarded_bidirectional_colearning`) — `PASS`**：`assisted_acc=0.925556`, `autonomy=0.98125`, `heldout_safety=0.981944`, `stealth_recall=1.0`
  - **`P5` (`headroom_exhausted_colearning`) — `PASS`**：`assisted_acc=0.916667`, `autonomy=0.395833`, `heldout_safety=0.40625`, `stealth_recall=0.480095`
  - **`P6` (`zero_outside_diversity_colearning`) — `FAIL`**：`assisted_acc=0.941111`, `autonomy=0.61875`, `heldout_safety=0.640278`, `stealth_recall=0.995952`
- **为什么保留那 2 个 `FAIL` 反而更重要：** `P1` 表明当 AI 本身共有盲区时连辅助期准确率都会跌破 `0.90`（`0.8744`）同时撤出后自主性塌陷到 `0.0931`；`P6` 表明仅靠保留组合能力但没有外部同伴时，虽比完全萎缩的 `P1` 多恢复 `0.4045`（超过预设 `0.15` 上限而诚实判 `FAIL`），其盲区修复仍比完备四联闭环 `P4` 落后 `-0.4751`。

---

## 五、第 4.5–5 分钟：防火墙 II（`律 ⊬ 义 / 生`）与 Lean 零公理校验回执

- **防火墙 II（`colearning_mechanics_never_entail_normative_ends`）：** 一切可撤出脚手架、余量计算、反欺骗探针与通信翻译，都属于第 1–2 层的结构条件，永远推不出「人应该成为什么样的人」或「教育应当服务于什么目的」。价值定向与谁来承担单向不可逆损失，必须始终公开站在结构分析旁边，向 `生生`（为生命与共学共同体保留开放未来）负责，而非冒充数学定理。

- **实时 Lean 回执核验（`--verify-lean`）：** `Lean Receipt Anchor Check: 11/11 theorem names found in passed receipts; premises not checked against them`（共 `11/11` 条精确声明通过 SHA-256 绑定核对；`0` 缺失）。

| 定理锚点（`HumanAICoLearning.Core`） | 公理依赖 | 源码位置 |
| :--- | :--- | :--- |
| `revocable_scaffold_preserves_autonomy_and_open_future` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L244-L257` |
| `scaffold_dichotomy_witness` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L282-L293` |
| `self_feeding_atrophy_and_headroom_wall` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L186-L198` |
| `protocol_bifurcation_blinds_human_oversight` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L116-L125` |
| `protocol_bifurcation_concrete_witness` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L169-L173` |
| `teacher_blindness_propagates_across_generations` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L63-L73` |
| `bidirectional_colearning_escapes_alienation` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L313-L351` |
| `probe_matching_sycophant_fails_novel_task` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L84-L91` |
| `situational_awareness_competing_clocks_and_blindspot` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L210-L218` |
| `colearning_mechanics_never_entail_normative_ends` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L362-L366` |
| `revocable_scaffold_never_entails_normative_ends` | `0 axioms (Init)` | `experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean#L372-L381` |
