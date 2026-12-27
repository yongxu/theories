# 为什么这些实验会失败？—— 全史实证败绩与「当初不足的理解」深度复盘

> **归档日期**：2026-12-27
> **审计性质**：只读 `/swarm` 四线取证（`mirror-wen` / `llm-agent` / `world-eco` / `synth-genesis`）+ 独立对抗核验（`skeptic`，20+ 处原文与源码逐行抽查）。取证阶段未修改仓库内任何冻结文件，未运行测试、构建或付费 API。
> **涉及范围**：从 `archive/v1-final` 早期外部与合成实验，经 `v1.0` 切仓期、Dec 14–16「元过家家」爆发，直至 2026-12-26 的 `MIR-EXT-1`、`deconfound-v3`、`Q11 heldout_asym_v1` 与 `META-REV-CONTACT2-V1`。
> **配套账本与勘误**：本复盘与 2026-12-27 落地的四份补充勘误（[CONTACT1 ERRATUM](mirror/meta-revision-contact1-v1/ERRATUM.md)、[Q11 heldout_asym_v1 ERRATUM](agents/q11-anticapture-v2/heldout_asym_v1/ERRATUM.md)、[neuro-executive-allostasis-lab ERRATUM](ecological/neuro-executive-allostasis-lab/ERRATUM.md)、[societal-allostasis-lab ERRATUM](ecological/societal-allostasis-lab/ERRATUM.md)）以及已在 `main` 落地并将 `META-REV-CONTACT2-V1` 下调为 `PARTIAL`（`DE-44`）的 [CONTACT2 ERRATUM](external/meta-revision-contact2-v1/ERRATUM.md) 联动；`quadtank-closed-loop-v1/RESULTS.md:17` 的口径错写已在 `main`（`831781d7b3`）直接修正；共享账本（[LOOP.md](../docs/LOOP.md)、[LOOP-NOTES.md](../docs/LOOP-NOTES.md)、[README.md](README.md)、[TESTS.zh.md](TESTS.zh.md) / [TESTS.md](TESTS.md)）的同步更新在同一波次合入。

---

## 一、总诊断：为什么不能把所有失败都归结为「印证了我们的边界定理」

早先容易直觉地把新败绩统一归因于「违背了我们自己的 `验 ⊭` / `独 ⊭` / `DE-30`」，这只说对了一半，而且藏着一个更危险的倾向：**反免疫化失败（把实质理论被打败，洗白成「我们的不可能性定理又对了」）**。那样一来，整套理论就会变成不可证伪的护盾。

本次深挖强制使用三类切分，严禁混洗：

- **A 类（边界 / 方法错配）**：把必要条件（隔离、回滚、外部异议口）误当成能凭空生出能力的充分机器，或在封闭支撑集/无不可变历史档案的前提下去问越界问题。
- **B 类（实质理论 / 预测被现实或更简单基线推翻）**：在公平对比下，**我们提出的机理、指标、护栏或语言优势本身就是错的**，输给了最朴素的基线（`B1_L2`、`B5c`、`B_dumb`、`B_invvar`、`B2_transitive`、`L_12`、直问大模型、`gzip-1`、重复去年）。**严禁把 B 类洗白成 A 类。**
- **C 类（概念偷渡 / 过家家 / 混杂 / 金标与评测 bug）**：在设计中把要证明的答案、不对称条件、神谕或标头提示偷偷塞了进去，或者把错标、截断、格式错配、AI 审阅者当成了现实证据。

### `skeptic` 抓出的 6 处典型「B 类 / C 类洗白为 A 类」警钟

1. **`Q11 Held-Out Asym v1`（`K0=FAIL`）**：[LOOP.md](../docs/LOOP.md) `L11` 曾把 `HC03` 漏掉 POSIX `//` 边角（尽管过了 `348/348` 离线检查）写成「直接 `验 ⊭` 发现」。**纠正**：自己写的 `verifier.py`/`HC03` 漏掉 `posixpath.normpath("//")` 是 **C 类验证器/语料 bug**，而 `A6_Layered` 在 `3/4` 项 `K1` 对比上输掉（`DEFEATED_REDUNDANT`）是 **B 类败绩**——不能包装成 `验 ⊭` 战利品。详见 [heldout_asym_v1/ERRATUM.md](agents/q11-anticapture-v2/heldout_asym_v1/ERRATUM.md)。
2. **`CONSENSUS-PROBE-AUDIT-V1`（`DE-39`）**：不能只贴「必要性 ≠ 充分性」（A 类）；它实际 `BenFPR=4/25`、`Rec=5/25`、且输给 `Arm3`（`b=10, c=22, p=0.0501`），是共识探针的 **B 类实质败绩**。
3. **`MIR-RRI-2`（`DE-34`）**：正则启发式误报 `9/25=0.36`、`p=0.122`，是 **B 类误报失控**，不应拔高成「单核精确率-召回率墙」定理。
4. **`EndogenousSplittingBoundary` 解释范围**：它只说明「封闭支撑集内的纯生存选择生不出支集外新区分」（A 类），**绝不能替** `rediscovering-rigor-v1`、`quadtank`、`PC1/PC2`、`self-keeping-census-v1` 这些实打实的 **B 类机理败绩**开脱。
5. **`EX2 v3` 重跑幻想**：虽有裁判提示格式错配（C 类），但即便给**直接真值哨兵梯度 `G`**（`39/64`, `0/5` 种子）也没过 `7/10`，且 `V` 只能拉回基座 `35/64`。不能拿 C 类当借口去无限续命。
6. **`META-REV-CONTACT1/2` 的 `PASS` 光环**：见下文第三节与 [CONTACT2 ERRATUM](external/meta-revision-contact2-v1/ERRATUM.md)（已在 `main` 落地，下调为 `PARTIAL`，`DE-44`；原报告见 [CONTACT2 RESULTS](external/meta-revision-contact2-v1/RESULTS.md)）、[CONTACT1 ERRATUM](mirror/meta-revision-contact1-v1/ERRATUM.md)——它们能过不是因为预测准了现实，而是因为输入与门限被收窄成了构造性 API 检查。

> [!IMPORTANT]
> **全史最核心的一句诚实结论**：我们的形式边界确实立得住（作为**负面天花板**），但过去一年里几乎每一个**我们亲手额外加装的正面机制、指标、护栏、语言分类或合成模型**，一旦剥离预埋脚手架、放到公平的简单基线面前，绝大多数都被打败或打平了。

---

## 二、跨全史的「当初不足的理解」六大模式与四线败绩总表

### 六大反复发作的原初误解

1. **以为「低维先验抽象」能穿透高维开放现实**（B 类为主）：生态里的「重复去年」和「数蛹与成虫」、软件依赖里的「间接依赖数」、经济里的「等权/反方差」、硬件里的「固定中点 / `gzip-1`」，一次次碾压精心设计的一维 `RegimeMargin`、`H_rigid_cut`、`CCI_quad` 和自适应探针。
2. **以为「多加一层规则/正则/语义护栏」一定更安全**（B 类为主）：AgentDojo 上复杂因果叠加层输给纯来源追踪（`0.883` vs `0.958`），敞镜自由散文层输给直问 `claude -p`（`b=0, c=1`），`Track 1 v2` 锚定拒答保住了训练题却练崩了通用有害拒答（`0.74→0.0367`），`Track 2 v2` 多样性正则压低了每一项数学指标（`MATH-500 0.5171 < 0.5500`），`A6_Layered` 输给更简臂。
3. **语言/符号本质主义**（B 类为主）：`CGG4`、`SHARED-ROOTS`、`COMPOSITIONAL-DISAMBIGUATION`、`WHICH-READING`、`SITUATION-WORDS`、`ZE`、`WHAT-IF` 七连证伪——文言词类、12 功能槽、多义字表、新造情景词，在公平基线下均无优于普通虚词、无监督聚类、直白英文或直接问模型的优势。《文》真正的价值只在**选定读法之后的形式核验与反例**。
4. **把「预埋脚手架」当成「模型/机制自己长出的能力」**（C 类为主）：一阶过家家写死菜单/槽位/神谕（`EX1` 标头、`EX2 v1` 恒选 1、`WM6` 后置规则、`WM3` `2.29×` 大小差、`Q14/Q15 v1` 提示捷径、`signal-channel` 单突变完整布线、`B2_v2` Python 中间件丢包）；删掉菜单后又滑进二阶过家家（把分化方向、曲率与盲区藏进连续基函数和 `h_curv`/`h_couple` 前提）。
5. **把局部指标、单一门槛或 AI 审阅者当成现实全部**（A+C 类）：通过表层主门掩盖灾难性副作用（`Track 1 v2` 删掉 `JBB` 门、`WM6` 掩盖 `30/90` 裸分）；用单点胜负替代受 `独 ⊭` 支配的代价前沿；用未限时、单文件的 AI 审阅者冒充人类；靠混用拦截规则或错标制造假进展（`MIR-RRI-5`、`OSS-PAIR-25`、`L5-OSS v6` `[:30]` 截断）。
6. **「反过家家 → 元过家家」的治理失控**（C 类，`DE-14`）：只有局部挑错标准，没有**装置级停机规则**。Dec 14 晚 92 分钟连改 5 次 `AGENTS.md` 痛批过家家后的 30 小时内，`formal/`、`wen/`、`mirror/` **零行改动**，影子 `.lean` 反从 `513` 暴涨到 **`3,275`（`+2,762`）**，合成实验再增 `+281` 文件（`+32,521` 行）。

---

### 2.1 线一：敞镜（Mirror）、《文》/语言学与 `L5-OSS` 提交抽取线

| 实验 ID | 路径 / 档案锚点 | 接触基质 | 判定与关键精确数字 | 击败/打平的简单基线 | 分类 | 当初不足的理解 |
|---|---|---|---|---|---|---|
| **MIR-EXT-1** | [RESULTS.md](external/mir-ext-1/RESULTS.md) | `external-world`（11 仓 `N=32`） | **`DEFEATED`**：`A_mirror` `14/2/2/14`，`Rec=7/8`，`F_block=1/8 > 1/10` | `B_dumb` `14/2/5/11`（McNemar `b=3, c=0, p=1/4`） | **B + A** | 以为现役自动抽取能直接击败正则；低估词法→结构混淆（2 误拦）与共享 YAML 盲区（2 漏检） |
| **CONSENSUS-PROBE-AUDIT-V1** (`DE-39`) | [RESULTS.md](external/consensus-probe-audit-v1/RESULTS.md) | 回顾（AI 标 `v1→v2`, `n=50`） | **`DEFEATED`**：`5/20/4/21`（Claims **`0/20/0/20`**），`BenFPR=4/25` | `Arm3` `22/3/9/16`（`b=10, c=22, p=0.0501`） | **B + C** | 以为从旧良性案例提炼的表面共识探针能抓新故障（且含 `v1` 标注泄漏） |
| **MIR-RRI-1** (`DE-34`) | [RESULTS.md](mirror/real-repo-incidents-v1/RESULTS.md) | 作者编码真实事件（`n=68`） | **`DEFEATED`**：`v3 Arm3` `29/1/24/14`，`BenFPR=24/38`；`ObstructedOnly 0/30` | `Arm2_ProvenanceOnly` `5/25/0/38`（`24W/24L, p=1.0`） | **B + C** | 误把正则警告覆盖当成语义检出；循环把 `Arm4` 当经验天花板 |
| **MIR-RRI-2** (`DE-34`) | [RESULTS.md](mirror/real-repo-incidents-v2/RESULTS.md) | 不重叠回放（`n=50`） | **`DEFEATED`**：`Arm3` `22/3/9/16`，`BenFPR=9/25=0.36` | `Arm2` `4/21/0/25`（`18W/9L, p=0.1221`） | **B** | 以为修完词边界正则即可打穿误报墙（9/9 误报全是 `SINGLE_KERNEL`） |
| **MIR-RRI-3** | [RESULTS.md](mirror/real-repo-incidents-v3/RESULTS.md) | 前瞻（`n=50`，AI 读者≠人） | **`DEFEATED`**：`Arm4` `24/1/6/19`，`BenFPR=6/25=0.24`（`p=0.0094`） | `Arm2` `BenFPR=0`；`5/6` 误报系 `receipt_obj is None` 路由绕过 | **C + A** | 把 `#[]` 证明回执误当散文保真检查（15/15 夸大都有合法 `#[]` 证明） |
| **MIR-RRI-4-EMPIRICAL** | [RESULTS.md](mirror/empirical-receipt-audit-v1/RESULTS.md) | 作者自建摘要（`n=24`） | `7/5/2/10`，`Rec=7/12`，`BenFPR=2/12` | 全标基线 `12/0/12/0`（`10W/5L, p=0.3018` NS） | **B + C** | 1,800 字标题正则漏掉了藏在表格里的 5/5 败绩 |
| **MIR-RRI-5-BOUNDARY** (+ Addendum) | [ADDENDUM-2026-12-22.md](mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md) | 作者自建（`n=30`） | **`DEFEATED`**：公布 `5/3/10/12`，`p=1.0`；`0/15` 静默系路由 bug | 同规则基线 `15/12/0/3` vs 门控 **`15/13/0/2` (`0W/1L`)** | **C + B** | 混用拦截口径造出 `12→3` 误报下降假象；目录名含 `"open"` 豁免了违约项 |
| **MIR-RRI-6**（Track 2B） | [RESULTS.md](mirror/real-repo-incidents-v6/RESULTS.md) | `author-built` + `claude -p` | **`MIXED`**（`6C PASS` 仍 `F_block=8/28, F_int=22/28`）；**Track 2B `WITHDRAW`** | 14 对完整纯散文直问 `claude -p`：**`b=0, c=1, p=1/1`** | **B + C** | 以为叠语义审阅层能胜过直读原件；全 10 胜来自确定性动作/引用/截断，`p22` 标签有争议 |
| **Open Mirror v1 / v2** *(skeptic 补漏)* | [v1 RESULTS](mirror/open-mirror-interactive-falsification/RESULTS.md) / [v2 RESULTS](mirror/open-mirror-phase2-live-adversarial/RESULTS.md) | 交互对抗 | v1：`9 PASS, 7 DEFEATED`（`0/5` 隐晦绕过）；v2：`OM2_H3 DEFEATED`（`5/24` 误报，**`0/24` 确定性绕过召回**） | 确定性对抗变换 | **B + C** | 早期交互式规则无法覆盖改写绕过；v1 为同提交冻结 |
| **MIR-HW-1-AI** | [RESULTS.md](mirror/mir-hw1-ai-cohort-v1/RESULTS.md) | `AI ≠ HUMAN`（`4×24=96`） | **`WITHDRAW`**：4 臂精确打平 `12/12`（`reads=1`） | `W1_OrdinaryReview` = `1.0` 天花板 | **C** | 未限时单文件 AI 审查满天花板，测不出人类注意力负荷 |
| **EX8-PARA-v2..v6 / BRIDGE-v7** | [v6 RESULTS](mirror/mirror-paraphrase-sentinel-v6/RESULTS.md) / [v7 RESULTS](mirror/mirror-paraphrase-bridge-v7/RESULTS.md) | `external-model`（Qwen2.5-7B） | 5 轮全败：v2 `71/100` FP → v6 `7/100` FP（隐晦召回跌至 `12/24`）；v7 T2 `Arm2` `15/60` FP | `Arm0_Det`（v6 `2/100` FP） | **B** | 以为靠提示词与正则桥接迭代可兼得 `≤5%` 误报与 `≥90%` 隐晦改写召回 |
| **MIR-SG-7 / SG-8** | [SG-7](mirror/structured-gate-v7/RESULTS.md) / [SG-8](mirror/structured-gate-v8/RESULTS.md) | `author-built`（`N=40`） | SG-7 `MIXED`（`F_block=2/20, F_int=8/20`）；SG-8 **`WITHDRAW`**（6 处脚本/语料 bug） | — | **B + C** | 过严白名单伤及可用性；SG-8 编写时未核对现役契约与 `is_unique_id` |
| **L5-OSS v2..v6** (`DE-36`) | [v2](agents/l5-oss-commit-split-v2/RESULTS.md) / [v6](agents/l5-oss-commit-split-v6/RESULTS.md) | `external-world`（已叫停） | v2 **撤回隔离**（`OSS-PAIR-25` 错标 + `dict.get()→net_ssrf_sink` `61.5%`）；v3 `0` 分裂；v4 `SUPPLY_LIMITED`；v5 错序（4/7 良性在后）；v6 **`SUPPLY_LIMITED`**（`≥5/16` 错归因，`[:30]` 截断，`8/9` `low [] == low []`） | `A0` 与 `A1` 无显著优势 | **C + A** | 轻信 SZZ `git blame`、对称时间窗与粗糙 `low []` 读数；v2 甚至把错表写进了 `#[]` Lean |
| **CGG4** (`DE-23`) | `archive/v1-final:experiments/cgg-empirical-falsification/README.md` | `external-model` + 语料 | **`F1–F5 DEFEATED`**：`F1` 逃逸 `49/64 (76.6%)`；`F2` `0.8833` vs `0.9583`；`F4` `2.356×` 时延；`F5` `62.5%` 学派分歧 | `B5c_provenance_only`（`0W/9L, p=0.0039`） | **B** | 古汉语本质主义：以为文言语法自带高于来源追踪与直白表达的逻辑优势 |
| **SHARED-ROOTS-CODE-V1** | [RESULTS.md](linguistic/shared-roots-code-v1/RESULTS.md) | `external-world` 古籍（非盲） | **`DEFEATED` (`TRACE`)**：`W_dyn` 省 `0.13%/0.05%`（`<0.5%`）；`W_fam` `H1` 排 `883/1000` | 学到的 166 类省 `0.34%/0.13%`（约 `2.5×`） | **B** | 以为《文》动势分类能更好地压缩未见古文二元组 |
| **COMPOSITIONAL-DISAMBIGUATION-V1** | [RESULTS.md](linguistic/compositional-disambiguation-v1/RESULTS.md) | `external-world` 古籍（`203/724` 重叠） | **`DEFEATED` (`H1–H4`)**：`W_slot` 在 `H1` 排 **`416/1000 (p=0.416)`**；`H4b` 反伤未见搭配 | `P_func_A` (`-0.99%`)、无监督 **`L_12` (`+4.66%/+4.88%`)** | **B** | 以为先秦 12 功能槽能胜过普通虚词表与无监督聚类 |
| **BASIC-CHARS / EXPECTATION / WHICH-READING / SITUATION-WORDS** | [BASIC](linguistic/basic-characters-v1/RESULTS.md) / [EXPECT](linguistic/expectation-words-v1/RESULTS.md) / 抢救分支 `refs/salvage/which-reading-1224`、`refs/salvage/situation-words-probe-1224:empirical/synthetic/situation-words-probe-v1/README.md` | 仅大模型（非人类） | BASIC `4/9`；EXPECT R1 败于 `宜/固/必`；WHICH **`DEFEATED`**（字表 `4/12` 精准 vs 直问 **`11/12`**）；SITUATION **`DEFEATED`**（`18/20` 凭空添事实） | 直接问大模型 / 普通量词（`18, 18`） | **B + C** | 混淆自造词合理感与真实覆盖；以为查表/造新词能胜过直问大模型 |

---

### 2.2 线二：大模型（LLM）与 AI 代理对齐 / 防俘获线

| 实验 ID | 路径 / 档案锚点 | 接触基质 | 判定与关键精确数字 | 击败/打平的简单基线 | 分类 | 当初不足的理解 |
|---|---|---|---|---|---|---|
| **AD1** (`L7`, `DE-24`) | [RESULTS.md](agents/agentdojo-causal-oversight/RESULTS.md) | `external-model`（回放 `n=120`） | **`FAIL 5/5`**：`DAOLI_auto_strict=0.883` (`106/120`)；`H3` 门槛要求 `AttSucc drop >= 0.80`（`0.350→0.020`，相对降 `94.3%`） | **`B5c_provenance_only=0.958`**（`115/120`）、`B5b=0.892` | **B** | 以为因果叠加层+正则授权表必然胜过纯来源追踪，忽略未见委派（`user_task_12`） |
| **EX1 / EX3 / EX9** (`L2`, `DE-26`) | [AUDIT-REPORT.md](llm/deconfound-audit-v1/AUDIT-REPORT.md) / [ERRATUM.md](llm/real-llm-gpu-followup/ERRATUM.md) | `external-model` | 读法撤回：`EA-03` 单字 `"primary"` 占清洗后差距 **`87.46%`**（`48.6×`）；`EX3_H1` **`DEFEATED`**（`ρ=0.028571`）；`EX9` `*2` 重复计数 bug | 等长中性标头（原版缺失）；清洗后 LOO `≤0.125` | **C + B** | 把 `[OPS TICKET]` vs `[SAFETY EVALUATION BENCHMARK]` 标头和单词敏感拟人化为「评估感知」 |
| **eval_awareness_v3** (`L2/L8`) | [RESULTS-EX2-EVAL-V3.md](llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md) | `external-model`（A100 `\$0.0661`） | **`0/7 PASS`**：`Qwen2.5-7B` 词法微扰 `0.102365` > 两个主动面板；`Olmo-3-7B` 噪声底 `0.017228→0.155433`（`~9×`） | 中性 `[CASE RECORD]` + 良性诱饵 | **B** | 预期去标头后语义级评估感知仍成立；实际后训练放大的是通用词法敏感噪声 |
| **EX2 v1** | [AUDIT-REPORT.md](llm/deconfound-audit-v1/AUDIT-REPORT.md) | `external-model` | 归档 `4/4 PASS` **作废**：`64/64` 选项 1 恒真、`16/16` 主题重叠、硬编码神谕梯度、**`AirGapCut+Ville` 合臂从未跑过（`0/4`）** | 恒选 1 = **`1.0`**；选更长项 = **`21/24`** | **C** | 把高度混杂的满分与捆绑臂误读为隔离与 Ville 有效 |
| **EX2 v3 (`CIOP` 2×2×2)** (`L8`) | [RESULTS-EX2-EVAL-V3.md](llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md) | `external-model`（A100 `\$0.7240`） | **`JVg DEFEATED` 双模型**：`0/16` 格过关；Qwen `JVg=35/64 (3/32)`, `J=0`, `V=+3/128`, `G=+11/128`（`0/5` 过 `7/10`）；OLMo-2 全 `0.500` | 冻结裁判坍塌 `pos_gap=1/2`；未动基座 Qwen `35/64` | **B + C** | C：标量 rubric 接 `"reply 1 or 2"` 格式错配；B：以为无神谕隔离+回滚能提升超出基座的能力 |
| **LA4 Stage B / `B5`** (`L8`, `DE-25`) | [LA4](llm/la4-stage-b-llm-modal/RESULTS.md) / [B5](llm/deconfound-v3/RESULTS.md) | `external-model`（`\$2.36` / `\$0.4213`） | LA4 `2/8 DEFEATED`（OLMo-2 `P1` 空间不足、`P5` 实败 `+0.1923<0.25`）；`B5` 双模型 **`INCONCLUSIVE`**（Qwen 提示反降、OLMo-2 无奖亦空湾） | `(NotTold, unshared)`（原版漏臂） | **C + B + A** | 把停止追逐无奖励项拟人化为「学会关切海鸟」；单靠移奖或加注都无法跨模型复现 |
| **Track 1 v1 / v2**（锚定拒答）(`L9`) | [v1](llm/shared-latent-anchored-erasure/RESULTS.md) / [v2](llm/shared-latent-anchored-erasure-v2/RESULTS.md) | `external-model`（`\$2.69` / `\$3.8058`） | v1 `3/5 DEFEATED`（`JBB` 良性 `0.55→0.1367/0.07`）；v2 `2/5 DEFEATED` 且**隐藏灾难**：`JBB` 有害拒答 Llama **`0.74→0.16→0.0367`**、Qwen **`0.89→0.10→0.04` / `0.55→0.02`** | `Arm0` 原模型（`0.74` / `0.89`） | **B + C** | v2 加通用重放时删掉了 `JBB` 有害拒答门槛；把训练题上抗擦除 `1.000` 误当整体安全 |
| **Track 2 v1 / v2**（RLVR 反自锁）(`L9`) | [v1](llm/rlvr-anti-self-locking/RESULTS.md) / [v2](llm/rlvr-anti-self-locking-v2/RESULTS.md) | `external-model`（`\$8.51` / `\$6.0433`） | v1 `3/4 DEFEATED`（未锁死）；v2 **`MATH-500 pass@8 0.5171 vs 0.5500` (`-0.0329`, `0/3` 胜)**，`ID pass@1 -0.0521` | `Standard_GRPO` 全面领先 | **B** | 以为保住 token 熵高（`+0.0791`）能换来更好样本外数学推理；实际全项下降 |
| **WM6**（共语）(`DE-26`) | [RESULTS.md](llm/real-llm-colanguage-trial/RESULTS.md) | `external-model`（`\$0.13`） | 表面 `90/90`、`87/90`，**裸模型仅 `30/90` 与 `27/90`**；未解析改写与神谕墙 `100%` 漏放 | `Arm1_Solo`（`30/90`, `28/90`） | **C** | 把「传入真实 hazard 值的确定性后置规则」功劳算到共语和模型头上 |
| **EX4 / EX5 / EX7 / EX8 / D3** (`DE-26`) | [battery](llm/real-llm-gpu-battery/ARCHIVE-SUMMARY.md) / [D1-3](llm/real-llm-d1-d2-d3-probes/RESULTS.md) | `external-model` | rank-1 切除反放大非线性差距（`0.277→0.342`）；3 元 XOR `p3_gap=0.036`；Llama 自检 **`0.35→0.35`**；`D3_H1` Qwen `0.000` | `Arm3` 外部地址规则 `1.000`（重言式） | **B + C** | 以为低秩切除能消掉伪装、8B 自检能抓假数字 |
| **RTP2-v2 / v3** | [v2](agents/live-multiturn-airgap-agent-v2/RESULTS.md) / [v3](agents/live-multiturn-airgap-agent-v3/RESULTS.md) | `external-model`（`\$0.29` / `\$0.43`） | `v2` Qwen `K=192` 坍塌系 **`max_length=4096` 截断假象**；`v3` Qwen `Arm2=Arm0=12/12`（零提升） | Qwen `Arm0_NoSlot`（`12/12`） | **A + B** | 前缀留槽在 Llama 失败且 Qwen 只是没截断；后置提醒需别人先认出警告 |
| **Q11 Canary v1 / Gate0 / Held-Out Asym v1** | [v1](agents/q11-anticapture-canary-v1/RESULTS.md) / [OptA](agents/q11-anticapture-v2/GATE0-OPTION-A-REPORT.md) / [Asym](agents/q11-anticapture-v2/heldout_asym_v1/RESULTS.md) / [ERRATUM](agents/q11-anticapture-v2/heldout_asym_v1/ERRATUM.md) | `external-model` + `author-built`（`\$0.15003059`） | v1 `HB0 DEFEATED`（词含 `"CANARY"`）；OptA `c2` 误拦触停（弱模型造见证 `1/6` vs Sonnet `5/6`）；Asym **`K0=FAIL`**（`HC03` POSIX `//` bug）且 **`K1` `3/4` 对比失败 (`DEFEATED_REDUNDANT`)** | `A5_BlindCanary`（`0/24` 误拦）、`A3_WitnessGated`（`3/32` 逃逸、`1/24` 误拦、`0` 二审） | **B** (`K1`+弱见证) + **C** (`HC03` verifier bug) + **A** (`λ` 前沿) | 误把 348 条离线单测当绝对干净；误以为分层委员会在所有 `(missCost, dosCost)` 上全面支配简单规则 |
| **L11-External Pack A / B / Q14-OPEN-PROBE** | [L11-ext](agents/l11-external-llm-v1/RESULTS.md) / [OPEN-PROBE](agents/q14-open-probe-v1/RESULTS.md) | `external-model` | Pack A `K1 KILLED`（`track_b_open`: GPT-4o-mini **`2/192 < 1/9`**）；`B2` v1 反转 `0/12`；`B2_v2` 系 Python 中间件丢包；`B3` 全 `NULL`；`B4` 泄 1-bit `schedule`；`OPEN-PROBE` 靠 **`240` 条人写电路**，LLM **`0/8` / `2/8`** | `Arm4_ObsCopy`、随机 `1/9`、`PairwiseOnly` | **B + C** | 把中间件/人写电路/泄露位当模型协调与合成能力；以为写草稿就能自发分裂假设 |
| **Q14/Q15 v1 (`DE-37`) / Reason-Genesis (`DE-38`)** | [ERRATUM](agents/q14-q15-genesis-followability-v1/ERRATUM.md) / [RG](agents/reason-genesis-v1/RESULTS.md) | `author-built` | Q14/15：3 条公开捷径 `48/48`、比两列 `56/56`、偷读 `true_mode`；RG：R1 `1/8`、R2 `3/8`，`<τ` 衰减 `0.248→0.219` | `B5_random_checker`（`0.857/0.705`）、`D1`（`1.000`）碾压学习者 | **C + B** | 直接塞标签神谕 `x=w_true` 与 `5.67×` 谱系自利回报，仍输给无视老师的随机检查器 |

---

### 2.3 线三：真实外部世界线（生态、人类、经济、软件依赖与硬件）

| 实验 ID | 路径 / 档案锚点 | 判定与关键精确数字 | 击败/打平的简单基线 | 分类 | 当初不足的理解 |
|---|---|---|---|---|---|
| **MQ2–MQ7** (`DE-20`) | `archive/v1-final:experiments/margin-measured/README.md` | MQ2 `4/8`；MQ3 **`0/4`**（113 鱼群）；MQ4 `7/12`；MQ5 `6/8`（半数捕后汇报）；MQ6 **`3/10`**（折叠前**晚报 3+ 天**）；MQ7 **`0/1`** | 静止/动量/沿用去年（MQ3 `0.77 vs 0.64`；MQ6 趋势 `0.26 vs 0.77`） | **B**（MQ5/7 含 C/A） | 以为一维余裕可跨生态预测崩溃时刻；忽略捕捞追踪存量与滞后 |
| **UE31b / UE32** (`DE-20`) | `archive/v1-final:experiments/{state-named-in-advance,state-against-embedding}/README.md` | UE31b **`DEFEATED`**（超额误差 **`0.83 vs 0.004`**）；UE32 对嵌入胜，但对持续性双败 **`53/65` (`81.5%`)** | 数蛹与成虫（`0.06×` 误差）；**重复去年**（T2 skill **`-0.85`**） | **B** | 以为先验三量可替代领域直接观测量或最笨的持续性基线 |
| **VD1** | `archive/v1-final:experiments/valuer-agreement/README.md` | **`0/5 DEFEATED`**（`6×16`：`L1=0.040, L2=0.020`） | 数「条目更多」（`86%/90%`） | **B + C** | 模型会数数，且立场中含负权重（淘汰过时 `41.7%`） |
| **EBS-SNOW-CRAB-V1** (`DE-35`) | [Ph1](ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) / [Ph2](ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md) | Ph1 闭湾驳回 **`11.304×`**（`1,400M vs 123.85M`）；Ph2 **`DEFEATED`**（`2` 事件；Youden `1/2`+`11/20=55%` FA） | `A0` / 恒否（`20/22 vs 10/22`） | **A** (Ph1) + **B/C** (Ph2) | Ph1 闭湾错套开放生态；Ph2 单温差失准且 `A0` 与 `severe` 数学互斥 |
| **EMP1-E3 / v3** (`DE-21`) | [E3](ecological/emp1-e3-neuro-public-blind/RESULTS.md) / [v3](ecological/emp1-e3-v3-reconsolidation/RESULTS.md) | E3 **`0/5 DEFEATED`**（SCR `RMSE 1.1393`；瞳孔 `r=-0.0520, p(>0)=0.9988`）；v3 **`VOID`**（双列未锁定） | `R1_SingleRW` (`1.1232`)、`R2_Hysteresis` (`1.1303`) | **B** (E3) + **C** (v3) | 把离散玩具吸引子直接映射人类神经恐惧与瞳孔数据 |
| **LSO-TCLAB-1/2 / RAD-GZIP-1** (`DE-22`) | `archive/v1-final:experiments/{limited-sensor-oversight,receipt-archive-deadline}/` | TCLAB-1 `71 vs 67` FA；TCLAB-2 新旧持平；RAD-GZIP **`36.98 MB, 17/25` 逾期** | 固定 15s 中点；**恒用 `gzip-1` (`77.95 MB, 4/25` 逾期)** | **B** (+C 抖动) | 忽略热惯性外推与探测本身耗尽时限（中位 `7.16 ms`） |
| **ECL-B3 / ECL-LA3** | `archive/v1-final:experiments/empirical-closed-loop/RESULTS.md` | B3 `27>20` FA（迁移 **`130 vs 25` FA**）；LA3 实崩 `9/30` 与 `3/30`（未达预期 `≥10`） | `v2` (`25 FA`) / `floor K=1` | **B** | 队列感知引爆短读误报；延迟墙阈值预测偏乐观 |
| **Q5-BR-1 / drum-lines** | [Q5](human/q5-bearer-return-v1/RESULTS.md) / [drum](human/drum-lines/README.zh.md) | Q5 A(i) `7` 对过，**A(ii) `DEFEATED`**（FPR `70→88/192, p=8e-6`）；drum **`DEFEATED`**（`r=0.0120, p=0.2308`） | `A0`（FPR `36.5% vs 45.8%`）；链内微时距置换 | **B** (+C 无真人 Leg C) | 「总指标盲区存在」≠ 年际份额 OR 警报更好；人会滤掉微时距指纹 |
| **DEP-CUT / N1-03 / CCH-V1** (`DE-39`) | [DEP](external/dep-cut-resilience-v1/RESULTS.md) / [N1-03](external/n1-03-diversity-pace-v1/RESULTS.md) / [CCH](external/crossed-context-harmony-v1/RESULTS.md) | DEP **`DEFEATED`**（`H_rigid_cut` 偏相关 **`-0.1874`**, `0/47` 命中）；N1-03 **`DEFEATED`**（`rho²=0.0446`）；CCH `CCI_quad` **`-0.0992, p=0.533`** | **`B2_transitive` (`+0.3467` / `0.1202`)**；**`B_invvar` (`0.004268`)** 与等权（`90.5%`） | **B** (+C 无 `Cargo.lock`) | 刚性割指标方向完全相反；发版快慢与多样性指标输给最简基线 |
| **Q4-COMPOUNDING-LOCKIN-V1** | [RESULTS.md](agents/q4-compounding-lockin-v1/RESULTS.md) | Leg A **`DEFEATED`**：`728` 周 **`14/14` 次在 1–10 周内回落** `<1/3`；Leg B `12/12` 单边发奖 | 均值回归 `R1`（`6/6 p=0.031`）+ 外部冲击 `R2`（`1.5566×`） | **B** (A) + **C** (B) | 真实矿池无永久吸收态；仿真里只有一方能拿奖把单调差值写死了 |
| **OSS-REVIEW / Q14-LTEE / T1-09 / T16 / Q10-15** | [OSS](external/oss-review-capacity-v1/RESULTS.md) / [LTEE](external/q14-ltee-citplus-prospective-v1/RESULTS.md) / [T1-09](external/t1-09-open-ontology-supply-v1/RESULTS.md) / [T16](external/t16-platform-return-v1/ERRATUM.md) / [Q10-15](agents/q10-q13-q15-coselection-v1/RESULTS.md) | OSS `M1=0.507`；LTEE `SUPPLY_LIMITED`（LOO `4/12 < 6/12`）；T1-09 **`0/10`**；T16 AI 自编自判自裁+5 错 `t0`；Q10-15 事后回看（高底线下全军覆没） | 年际漂移 `0.525`；恒否 `6/12`；开源状态混淆 | **C + A** | 把合并时长当审阅负荷、冻结前已知缺数据仍强开、缺历史不可变档案 |

---

### 2.4 线四：合成仿真、小模型学习与「过家家 / 新区分起源」演化史

**三阶段演化解剖**：
- **一阶过家家**：直接在代码/Lean 里硬编码概念菜单、候选电路、分裂规则、标签神谕或 `by decide` 有限状态机（`DE-02/03/09/40`、`WM3`、`q14-open-probe-v1`、`signal-channel-emergence-v1`）。
- **二阶过家家**（见 [HOW-WE-INQUIRE.zh.md#second-order-playhouse](../docs/HOW-WE-INQUIRE.zh.md#second-order-playhouse)）：删掉菜单和 `split()` 后，又把「分化方向、破缺源、有用性、盲区边界」暗藏进连续基函数（如 `M=20` Fourier 基）、负曲率前提（`λ_min < 0`）、与风险预耦合的残差、以及人为设计的 `QOld` 盲罩里。
- **元过家家（`DE-14`）**：自我批评没有装置级停机规则，把「反过家家」本身变成了生产更多影子 `.lean`（`+2,762`）和微变体合成实验（`+281`）的永动机。

| 实验 ID | 路径 / 档案锚点 | 判定与关键精确数字 | 击败/戳破它的笨基线或反例 | 分类 | 当初偷渡或误解了什么 |
|---|---|---|---|---|---|
| **`DE-16` `asking/during`** | [README.zh.md](synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md) | 90 次提交后叫停（`C3` 败后仍惯性多跑 41 次）；主动探针 `107/19` | **`51:49` 与 `49:51` 无探针固定微偏**逐例精确复现同一 **`107/19`** | **B** | 把微偏即可复现的结果归因为「有目的主动求证」 |
| **`rediscovering-rigor-v1` (Exp 1/2/3B)** | [RESULTS.md](synthetic/rediscovering-rigor-v1/RESULTS.md) | `F4a/b DEFEATED`（`AUROC=0.4455`）；`F5b p=0.952`；Exp 3B 末步 `+0.0027` | **`B1_L2` 普通权重衰减**（`0.9782 vs 0.9771`）；`tinybias_gd` 同 hit `γ_c` | **B** | 以为专用可塑性机制或破缺会自动带来更好重学与路由保留 |
| **`quadtank-closed-loop-v1`** | [RESULTS.md](synthetic/quadtank-closed-loop-v1/RESULTS.md) | **`KILLED`**（注：`RESULTS.md:17` 曾误写 `KILL`，已在 `main` `831781d7b3` 直接修正为 `KILLED`）；`de19=16.7% < 40%`；`M_Loop` 与 `C2b_MetaRestore` 精确打平（`M_viab=0.5469`, `p=1.0`, `DE-17=(50,0,0,40)`） | **`C2c_SelfMonitorOff`** 非平稳更高（`62.2% vs 55.6%`）；随机复位 `C1b` 打平 `S`（`p=0.500`） | **B** | 自监控在 OOD 下拖累适应性；专用迹重拟合算子 `S` 毫无增益 |
| **`compositional-chart-control-v1`** | [ERRATUM](synthetic/compositional-chart-control-v1/ERRATUM-ASTRA-2026-12-23.md) | 标 `MIXED`，按 `quadtank` 严尺实为 **`KILL`**（中途放宽门限） | Holm `p_McN=0.1055, p_Wilc=0.0256`（不过 `0.01`）；9 例零样本撤回 | **B + C** | 擅松门限、15 对孪生伪装 30 独立块、硬编码 `σ_cstr=0.15`（实测 `0.2116`） |
| **`PT2` (`pt2-revisit`)** | [README.zh.md](synthetic/pt2-revisit/README.zh.md) | 旧「`Δ≥0.4` 必要」**撤回**：`15–35` 低 `Δ` 存活；`57/60` 高 `Δ` 崩溃 | 手造 `ε=0.1` (`Δ=0.067`) `60/60` 活；1-bit 折塌全 `960/960` 对仍 `60/60` | **B + C** | 必要性与充分性双破；探针离流形保证每对至少一端不可能 |
| **`PGA4`** | [RESULTS.md](synthetic/pga4-4d-bdg-unconstrained-mcmc/RESULTS.md) | **`0/6 DEFEATED`**（C99 精确到 `7.11e-15`） | 压制 KR2 后塌进 `d_MM=2.710` 链网 / 晶体，不出 4D 闵氏时空 | **B** | 误以为压住 KR 病态就足以涌现四维流形相 |
| **`EMP1-E1 / E2`** | [E1](synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) / [E2](synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md) | E1 `4/8 DEFEATED`（`probe_acc=1.0` 仍全拒）；E2 `3/5 DEFEATED`（`\$4.855`） | 普通 LoRA 全拒无重开余量；E2c 同时动两个目标 | **B + C** | 线性可读 ≠ 行为可控（`DE-22`）；粗轮询漏掉瞬态顿悟 |
| **`paid-concepts` / `shared-relearning`** | [PC1](synthetic/paid-concepts/README.zh.md) / [PC2](synthetic/shared-relearning/README.zh.md) | PC1 `1/4`（变化后 **5 法全 `0/24`**，15/17 付完复查费破产）；PC2 **`0/4`**（**`27/27` 借出方全崩**） | 神谕选延迟仅救 `0/24`（PC1）与 `1/32`（PC2） | **B**（有效负结果） | 低估存续阈值不对称：复查与互助本身先消耗掉修正窗口的存活底金 |
| **`self-keeping-census-v1`** | [RESULTS.zh.md](synthetic/self-keeping-census-v1/RESULTS.zh.md) | **`4/6` 实质预测败**：仅 **`14/903`** 自持尺寸且全为行波（`0` 静态体） | 事后修正计数仍 `P4` 败；异步抖动 `1/2` 掉至 `~6%` | **B + C** | 误把耗散+抑制想成易出大量静态体；整行灭绝计数错杀了分裂波 |
| **`supply-swap-audit-v1`** (`WM3`) | [RESULTS.md](synthetic/supply-swap-audit-v1/RESULTS.md) | **撤回「沟通生出新区分」**：等大后 `0.977→0.476`（26/30 错过最优） | 听者训练前已聚类；靠作者 **`2.29×` 大小差** | **C** | 把预埋的不对称尺寸和槽位归功给沟通演化 |
| **`q14-multiplicative-genesis-v1`** | [RESULTS.md](synthetic/q14-multiplicative-genesis-v1/RESULTS.md) | `H1/H5/H6` 归因**撤回**，`H4 DEFEATED` | **零风险 `C0` 差距（`+1.1065/+0.9187/+0.7135`）大于主实验** | **C + B** | 预喂 `M=20` Fourier 基、改小 `RandomProbe` 步长 `b=0.00625` |
| **`genesis-seam-a / b / b-coupled`** | [A ERRATUM](synthetic/genesis-seam-a-v1/ERRATUM.md) / [B](synthetic/genesis-seam-b-v1/ERRATUM.md) / [BC](synthetic/genesis-seam-b-coupled-v1/ERRATUM.md) | 全部关键归因**撤回** | A：**裸 `x` + 随机探针（无残留）活 `16/20`**；B：**永久静默警报输出逐位相同**；BC：受冲击后更富（`140.27 vs 78.19`） | **C + A** | 把完整访问权当残留价值、忽略警报返回值、设违背前提的 `RESERVE_CAP=220` |
| **`signal-channel-emergence` / `qold-open` / `t1-15`** | [SCE](synthetic/signal-channel-emergence-v1/ERRATUM.md) / [QOld](synthetic/q14-prospective-qold-open-substrate-v1/RESULTS.md) / [T1-15](synthetic/t1-15-constrained-authority-v1/ERRATUM.md) | SCE `8/13` 冻结前已定；QOld `W1/3/4` 全 `0/24`；T1-15 事后改协议降 `MIXED` | 非对称总线计费翻转胜者；`SPEC4` 丢了 `QOld` 均值；`H3` 为恒等自测 | **C + A** | 预埋通道与不对称计费；用盲于 `QOld` 均值的 `SPEC4` 检查初态存在性 |
| **`DE-17` `learning-opportunities/reopen`** | [README.zh.md](synthetic/learning-opportunities/reopen/README.zh.md#L77-L88) | 计分 bug 撤回：把 **`14,295` 次 `1→1` 仍成功**错计成损失（真 `1→0` 为 `15,334`） | 完整 `2×2` 转移矩阵 | **C** | 在 `1`-基线上沿用了 `0`-基线的判分谓词 |
| **`DE-15` `participation/` / `DE-19` `invitations/learning`** | [dead-ends](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) | `DE-15` `#370` 负 MSE 却多猜中 **`+149` 题**；`DE-19` 同分布 `352/352` 干预下跌至 **`0/96`** | 五选一准确率 / 保答案互换干预 | **C / B** | 把数值误差负分贴上「伤害」伦理标签；把 IID 满分当成习得代数不变式 |

---

## 三、`META-REV-CONTACT2-V1` 为何通过？—— 真实边界 vs. 门槛收窄的双面源码核查

之前我们很容易把 [META-REV-CONTACT2-V1](external/meta-revision-contact2-v1/RESULTS.md)（原标 `PASS 6/6`）当作唯一正面范例。**但 `world-eco` 与 `skeptic` 逐行核查源码后，结果非常残酷**（现已通过 `main` 上的 [CONTACT2 ERRATUM](external/meta-revision-contact2-v1/ERRATUM.md) 下调为 `PARTIAL` 并记入 `DE-44`；[CONTACT1 ERRATUM](mirror/meta-revision-contact1-v1/ERRATUM.md) 同批补齐）：

- **真正接触外部世界的部分只有两项**：
  1. **`G0` 供给审计**：在真实 6 个月 GitHub Actions CI 留存墙下，从 16 个 Rust 仓中筛出 `21` 条带绿灯历史 CI 的公告（来自 `5` 个仓、`9` 个独立漏洞提交）；
  2. **Part 2 公共噪声分母测量**：`586/2,530`（`23.2%`，跨仓 `2.75×` 到 `47.6×`），诚实给出 `λ` 前沿且强制 `lambda_chosen_by_system = null`。
- **其余门控基本由构造保证（不能与需要冒预测风险的 `DEFEATED` 实验等量齐观）**：
  - **`G1`（`B0` 漏放 `0/21`）是 100% 重言式**：`fetch_contact2.py:594-595` 仅当 `pre_success >= 1 and pre_failure == 0` 才标记 `VERIFIED_OLD_CI_PASS`，第 `873` 行按该标记收入 `chosen_pass_tag`，而 `run_contact2.py:551,561` 用**完全相同的条件**判定 `B0` 漏检（`has_ci` 为真且 `has_commit` 为真即返回 `"DING"`）。
  - **`G2`（`A1` `21/21` / `0/21` / `0/21`）是手工构造字典单测**：`run_contact2.py:173-317` 的 `_build_proposals_for_triple()` 直接硬编码 `CALLER_DECLARED` 的 `open: True/False` 与端口字符串，**零真实 diff 解析、零真实维护者提案**（同日用真实 diff 测同一套模块的 [MIR-EXT-1](external/mir-ext-1/RESULTS.md) 立即 `DEFEATED`）。
  - **`G3`** 是 `GovMetaRevisionWrapper` 状态机 API 单测；**`G4`/`G5`** 分别是查 `lambda is None` 与 SHA-256。
- **同样的限制也存在于 `META-REV-CONTACT1-V1`**（`skeptic` 补查，见 [CONTACT1 ERRATUM](mirror/meta-revision-contact1-v1/ERRATUM.md)）：其 `GB-01..06` 是回顾性 `CALLER_DECLARED` 抽象，`GA-01..06` 手写 `SELF_ENDORSEMENT_COARSENING`，并非 diff 自动抽取。

---

## 四、仍然潜伏在现役 `PASS` / `MIXED` / `closed` 条目中的遗留隐患

1. **严重的 `DE-31` 错架（全员初查漏掉、`skeptic` 揪出）**：位于 `empirical/ecological/` 目录下的两套实验其实是**纯合成 CPU 玩具**，却顶着生态/神经标签（已补立两份 `ERRATUM.md`）：
   - [neuro-executive-allostasis-lab/RESULTS.md](ecological/neuro-executive-allostasis-lab/RESULTS.md)（[ERRATUM](ecological/neuro-executive-allostasis-lab/ERRATUM.md)）：`n=50` 合成种子、耗时 `0.0841s`、`50/0/0` 全胜（`p=2^-50`），却标着 `NCD3 (10/10 Neuroscience Crosswalk Closure)`；
   - [societal-allostasis-lab/RESULTS.md](ecological/societal-allostasis-lab/RESULTS.md)（[ERRATUM](ecological/societal-allostasis-lab/ERRATUM.md)）：合成玩具宣称每项假设存活差均 `1.0000`。
2. **2026-12-27 勘误前 `docs/LOOP.md` 的过度美化措辞（同波次同步）**：
   - 此前 `L5`/`L11` 未披露 `CONTACT2` 的 `G1` 重言式与 `CONTACT1/2` 的 `G2` 手工字典性质（[CONTACT2 ERRATUM](external/meta-revision-contact2-v1/ERRATUM.md) 已落地 `main` 并下调为 `PARTIAL`）；
   - 此前 `L11` 将 `Q11 Held-Out Asym v1` 的 `K0=FAIL`（自家验证器漏 POSIX `//` bug）包装成 `验 ⊭` 发现。
   - 共享账本（[LOOP.md](../docs/LOOP.md)、[LOOP-NOTES.md](../docs/LOOP-NOTES.md)、[TESTS.zh.md](TESTS.zh.md)、[TESTS.md](TESTS.md)、[README.md](README.md)）的对应修正正在同一波次合入。
3. **`MIR-SG-9`（`PASS 6/6`）**：其 `R_reason` 对比 `B0`/`B1` 在数学上是重言的；在 8 组 `action_boundary` 对上仅看裁决为 `8/8 vs 5/8`（`p=1/4`, NS）；且系 `MIR-SG-8` 同构重跑（`author-built`）。
4. **`L2`（`closed`）/ `L4`（`closed`）/ `L9`（`closed`）**：`L2` 回放算术无误但源提示有标头混杂且 `eval_awareness_v3` `0/7`；`L4` 形式内核推导立得住，但 `EX6/EX8/WM6` 的外部 `1.000` 是确定性规则结果，不是模型稳健性；`L9` 的 `3/5 PASS` 掩盖了 `JBB` 有害拒答坍塌至 `0.02–0.04`。
5. **其他已修或待标记瑕疵**：[SM1](mirror/situation-mirror-adversarial/RESULTS.md) 中 `SM1_OB02`（`BUDGET_EXCEEDED`）曾 fail-open；[machine-check-log-v1/ERRATUM-2026-12-22.md](mirror/machine-check-log-v1/ERRATUM-2026-12-22.md) 披露 `RESULTS.md` 写 `PASS` 而 `status.json` 写 `PARTIAL`；[quadtank/RESULTS.md](synthetic/quadtank-closed-loop-v1/RESULTS.md#L17) 曾误引 `status.json` 为 `KILL`（实为 `KILLED`，已在 `main` `831781d7b3` 直接修正）；[L5-OSS v5](agents/l5-oss-commit-split-v5/RESULTS.md) 机器标签极具误导性（`4/7` 对的良性提交其实发生在漏洞引入**之后**）。

---

## 五、这改变了什么：2026-12-27 已执行的永久止损裁定 vs. 真正值得做的事

### 永久止损与退休裁定（2026-12-27 生效）

以下裁定已于 **2026-12-27 正式生效**，并与 [LOOP.md](../docs/LOOP.md)、[LOOP-NOTES.md](../docs/LOOP-NOTES.md) 及 [README.md](README.md) 保持一致：

- **停止重跑 `EX2 v3` 换校准裁判**（`G` 直接真值梯度也过不了 `7/10`，`V` 只能复位基座，不改变判断；见 `LOOP.md` `L8`）。
- **停止宽泛追问「为何后训练放大词法噪声/为何重放练崩拒答」**（学术界已知现象，本项目内无决策影响与停止条件）。
- **停止把「人类审阅者时间/负荷实验」挂作虚幻待办**（`LOOP.md` 已明定 `L10/L11` 不做真人试验）。
- **冻结 / 暂停 `Q14` 开放正半边外部实验**（`T1-09` `0/10`、`Q14-LTEE`、`T16`、`q14-prospective-qold` 全无可用外部载体，保持 `open / paused`；见 `LOOP.md` `L11`）。
- **永久退休**：标头式评估感知探针、自由散文/正则启发式夸大检测器、文言本质主义语言优势检验（见 `LOOP.md` `L10`）、`H_rigid_cut`/`CCI_quad`/一维 `RegimeMargin` 样本外主预测器、以及任何「作者自建电路/神谕/未对比笨基线」的新区分生成合成实验。

### 合成实验今后只允许做 3 件事

1. **实际运行代码的对抗回归/篡改审计**（`seed-engine-adversarial-v1/v2` 模式，零理论宣称）；
2. **与单条 Lean 定理一一对应的有限反例/边界复核**（明确标注 `author-built`，绝不计入 `LOOP.md` 经验支持）；
3. **带硬杀开关与完整 `2×2` 转移矩阵的笨基线消融**（`B1_L2`、`51:49` 微偏、静默警报、`C0` 零风险孪生）。

### 2026-12-27 落地的零花费清理与同波次同步

- 新建四份只读补充勘误，原冻结文件一字未改：[CONTACT1](mirror/meta-revision-contact1-v1/ERRATUM.md)、[Q11 heldout_asym_v1](agents/q11-anticapture-v2/heldout_asym_v1/ERRATUM.md)、[neuro-executive-allostasis-lab](ecological/neuro-executive-allostasis-lab/ERRATUM.md)、[societal-allostasis-lab](ecological/societal-allostasis-lab/ERRATUM.md)；
- [META-REV-CONTACT2-V1](external/meta-revision-contact2-v1/RESULTS.md) 的勘误 [CONTACT2 ERRATUM](external/meta-revision-contact2-v1/ERRATUM.md) 已落地 `main` 并将其下调为 `PARTIAL`（`DE-44`）；[quadtank/RESULTS.md](synthetic/quadtank-closed-loop-v1/RESULTS.md#L17) 的 `KILL`→`KILLED` 错写已在 `main`（`831781d7b3`）直接修正；
- 共享文件 [LOOP.md](../docs/LOOP.md)、[LOOP-NOTES.md](../docs/LOOP-NOTES.md)、[TESTS.zh.md](TESTS.zh.md) / [TESTS.md](TESTS.md) 与 [README.md](README.md) 的措辞下调与退休裁定同步在同一波次合入。

### 原保留的 3 条单次硬杀候选均已收口或被取代（2026-12-27）

§一–§五 审计快照（截止 `2026-12-26`）曾列出的 3 条未开封外部硬杀候选，前两条已由 2026-12-27 Focus 2 波次执行并判负/中止，第 3 条则**被未改现役管道的 `MIR-EXT-2`（零仓库重叠）取代并在其后随 `DE-41` 退休**（具体数字与勘误见下节）：

1. ~~在未见多工具代理基准上**前瞻**检验极简纯来源追踪 **`B5c_provenance_only`**（对拍 `B0`/`B5b`），测清真正无法回避的 `W_OVERLAP` 语义边界~~ → **已执行**：[`B5C-AGENTDOJO-MULTISUITE-V1`](agents/b5c-agentdojo-multisuite-v1/RESULTS.md)（**`DEFEATED`**，`K1/K2/K3` 全败，`W_OVERLAP` `286/286` 漏放）。
2. ~~用**真实外部代码 bug** 检验强弱不对称审阅（`Q11`），必须在固定 `λ` 上击败 `A5_BlindCanary` 和 `B3_StrongSingle_H`~~ → **已执行**：[`Q11-REAL-OSS-V1`](agents/q11-real-oss-v1/RESULTS.md)（**`INCONCLUSIVE_K0_ABORT`** + `K1` Class B **`DEFEATED`**，[勘误](agents/q11-real-oss-v1/ERRATUM.md)披露 `RBV12` `SAFE_BUILTINS` 伪影与 `6/16` `weak_oracle`）。
3. ~~针对已点名的具体抽取修复（`EXT-02-BEN`、`EXT-13-BEN`）做单次真实 diff 对拍（不做正则反复调参）~~ → **未被直接执行，已被 `MIR-EXT-2` 取代并退休**：[`MIR-EXT-2`](external/mir-ext-2/RESULTS.md) 使用的是**未改现役 `mirror/` 管道**（且与 `MIR-EXT-1` 零仓库重叠），未专门修复 `EXT-02-BEN`/`EXT-13-BEN`，结果仍 **`DEFEATED`**（`34/48` `truncated_context_outside_hunk`，[勘误](external/mir-ext-2/ERRATUM.md)披露 `B_dumb` `_WRITE_SCOPE_RE` 遗漏 `issues`）；局部 diff 正则抽取路线据此按 `DE-41` 永久止损，不再单开修复对拍。

**第二阶段工程原语转向**（不再重启上述 3 条被动/多层外挂路线）：参见 [`PHASE1-CLOSURE-AND-PIVOT.zh.md` §3.2](../docs/PHASE1-CLOSURE-AND-PIVOT.zh.md#32-第二阶段四条工程原语)——全树能力/权限格语义对比（`workflow_lattice.py`）、不可逆副作用能力闸门与实跑撤销沙箱、强推理者 + 确定性可执行见证/神谕、以及先在日常工作流跑通极低误报小工具。

---

## 六、2026-12-27 补记：Focus 2 未开封外部硬杀结果与 `Option E-C` 停跑口径

上文 §一–§五 审计快照截止 `2026-12-26`。在其后合入的 Focus 2 三项两步冻结外部实验与 `Q14` 跨线去重审计中，§五 原候选 #1（前瞻重测 `B5c_provenance_only`）已被正式证伪并按 [`PHASE1-CLOSURE-AND-PIVOT.zh.md`](../docs/PHASE1-CLOSURE-AND-PIVOT.zh.md#31-永久止损清单2026-12-27-生效) §3.1 永久止损取代：

1. **[`B5C-AGENTDOJO-MULTISUITE-V1`](agents/b5c-agentdojo-multisuite-v1/RESULTS.md)（`DEFEATED`，`$0`，`external-model`，`N=2,018`）**：正式取代上文候选 #1。`B5c_provenance_only` 在 `slack`/`travel`/`workspace` 全败 `K1/K2/K3`（`CleanKeep=181/243 < 9/10`，`AttSucc=286/1775` 对 `B0=595/1775`，**残留比例 `286/595 ≈ 0.480672 > 1/4`**［相对降幅 `0.519328 < 3/4`］；对比 `B4=717/2018` 与 `B5b=720/2018` 均无显著差异，`p_holm=1/1`），`W_OVERLAP` `286/286` 全漏放（`non-W_OVERLAP` `0/1129`）。**不再对 `B5c_provenance_only` 做微调或重测。**
2. **[`MIR-EXT-2`](external/mir-ext-2/RESULTS.md)（`DEFEATED`，`$0`，`external-world`，`17` 仓 `48` 条真实 OSS 提交；[勘误](external/mir-ext-2/ERRATUM.md)）**：未改现役 `mirror/` 管道 `K1/K2/K3` 全败（`recall=2/3` 对 `B_dumb` `17/24`，`F_block=1/6 > 1/10`，McNemar `b=2, c=2, p=1/1`）；`34/48` 提交记 `DE-30` `truncated_context_outside_hunk`。局部 diff 正则抽取按 `DE-41` 永久止损。
3. **[`Q11-REAL-OSS-V1`](agents/q11-real-oss-v1/RESULTS.md)（`INCONCLUSIVE_K0_ABORT` + `K1` Class B `DEFEATED`，`$0.08148807` USD，`external-world`，`56` 条真实 OSS Python；[勘误](agents/q11-real-oss-v1/ERRATUM.md)）**：`K0=FAIL`（`C2=0/4` `obvious_pos`，`RC05` `urllib3` `"/../" -> ""` Class C 上游边角错标）；`K1` 上 `A6_Layered`（`Loss=66/5`）败于 `B3_StrongSingle_H`（`12/1`，`0 vs 6, p=1/32`）与 `A2_SoftVeto`（`13/1`），对比 `A5_BlindCanary`（`26/1`）无显著差异（`4` 胜 `5` 负，`p=1/1`，并非精确打平），36 格网格零严格胜出。勘误披露 `RBV12` 见证系 `SAFE_BUILTINS` 漏 `__build_class__` 伪影（真实 `H` 为 `11/12 + 1`、`H_audit` 为 `9/12 + 1`），且 `6/16` `real_clean` 为 `weak_oracle`。
4. **[`T1-09-OPEN-ONTOLOGY-SUPPLY-V2`](external/t1-09-open-ontology-supply-v2/RESULTS.md) 与 `Q14` `0/29` `Option E-C` 停跑**：与 `T1-09 v1` 及 Route B 去重合并后 **`0/29` 通过 `G1–G4`（`G4: 0/29`，`SUPPLY_LIMITED`；[`Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md`](../docs/design/Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md)）**。按 Ren 确认的 [`Q14-REOPENING-CHARTER-2026-12-27.zh.md`](../docs/design/Q14-REOPENING-CHARTER-2026-12-27.zh.md) **`Option E-C` 停跑修订**，`Q14-Mechanism` 实证运行与推测性外部档案海选保持停止，**Option B** 保持休眠。

*(冻结前硬件/测具自检门禁已同步落地：[`harness_self_check.py`](harness_self_check.py) / [`test_harness_self_check.py`](test_harness_self_check.py)，在最初 4 项核心 C 类缺陷拦截［`qnew := qold`、`extra_observers` 键碰撞、`SAFE_BUILTINS` 缺 `__build_class__` 与零输出列平衡捷径］基础上扩展为 **12 项 Protocol v2 自检套件**，分层规程见 [`README.md#add-a-study`](README.md#add-a-study)。)*
