# 全局一页纸

*第一次来，先读这一页，大约十分钟。[English](THE-WHOLE-PICTURE.md)*

这一页说我们在问什么，查到了什么，又错在哪里。这里有意少写数字：每个数字都留在它所属的研究或证明里，顺着链接就能找到。想继续往下走，看[地图](README.md)。

## 我们在问什么

> **生其所未生，而不绝其所由生。**

一件事做成了。它是在养护自己所依靠的东西，还是在用尽它？身在其中的人和 AI，能不能在还来得及的时候看出来，一起改变方向？倘若这次改变也错了，后来的人还能不能发现，又改得动吗？

这个问题也问到生命、学习、语言和物理。眼下最急的是 AI 对齐。各个方向按自己的证据来判断，一个方向的深度不算作另一个方向的证据。

## 两道始终在的边界

**到此刻为止的记录，未必能断定以后。** 两个海湾都在季末捕空，一个明年会再有鱼，另一个再也没有，而本季的记录可以完全相同。若一条安全的路和一条危险的路至今记录相同，只看这段记录又从不误报的警报，必会漏掉危险的那条（[证明](../formal/Dao/Core/Kernel/FiniteLog.lean)）。现实里有没有这样的两条路，要回到现场去辨认。我们把这道边界记作 `验 ⊭`。

**事情怎样变化，说不出我们该要什么。** 同一套动力学若与彼此冲突的取向都相容，只凭它推不出该选哪一种（[证明](../formal/Dao/Core/Kernel/Boundaries.lean)）。我们自己的取舍另外写在 [THEWAY](../THEWAY.md) 里，不声称有证明。我们把这道边界记作 `独 ⊭`。

## 证明的中心

一个**单元**是一个过程、一扇看它的窗、一道守卫，也就是要守住的条件。同一条算子取出守卫之内对某种关系封闭的最大区域。按「走一步」取，得到守卫在哪里守得住。在那里面再按「看起来一样」取，得到读的人在哪里能断定守得住。两种一起取，得到怎样走、怎样在看起来一样的状态间互换都守得住的地方（[同一条算子](../formal/Dao/Core/Kernel/OneOperator.lean)）。

证明也往回看。凡是会显出样子的，都叫一个地方：一块表、一个人、机器的一个部件。先画出每个地方接下来的样子要看哪些地方，再拿两段经过来比。它们若在某处不同，这处差别总能顺着连线一步步往回追，追到开头，或者追到图上说不清的一处：那里不同，图上说它要看的那些地方刚才却都相同。这对任何两段经过、任何一张图都成立。

再设有两种开头，无论哪一种是真的，都要守住同一样东西，而没有哪一串事先定好的动作在两种情形下都守得住。这时要凭看见的去做来守住，图上就得有路：有一处差别传得到看的人那里，他随后做的事送得到要守的东西，而且就在那一刻，有一处差别也影响得到它。少了一条，记性再好也不行。这里假定图上没有漏画，也没有偶然掺进来，每个地方接下来的样子全由它所看的那些地方和所做的事来定；还假定从一种开头守得住的那串动作，从另一种开头至少也做得了（[Differences](../formal/Dao/Core/Communication/Differences.lean)，建在 [Link](../formal/Dao/Core/Kernel/Link.lean) 上）。有路，不等于差别真会传到。

过程、窗、守卫和动作都是我们给定的。往回看时，那张图、谁看得见什么、要守的是什么，也是给定的。它们从何而来，这里大体没有解决。几个单元能不能合成一个，一套词汇会不会有尽头，各有自己的前提，不由上面那条算子得出。阅读次序见[形式主干](../formal/README.md)。

## 什么站得住，到哪里为止

- **证明。** 核心部分除了 Lean 本身的规则，不用任何公理。Lean 核对结论是否从前提推得出，核对不了前提是否合乎现实，也核对不了我们的话是否说准了那条定理。[索引](../formal/INDEX.md)写明每个模块的现状，包括哪些由另一个独立的检查器按现在的源文件确认过。2026-12-27 形式层的三分收口（含新增跨轴支柱、<!-- auto:total_pinned_count -->151<!-- /auto:total_pinned_count --> 条签名锁定契约［<!-- auto:spine_pinned_count -->22<!-- /auto:spine_pinned_count --> Tier-S + <!-- auto:extension_pinned_count -->129<!-- /auto:extension_pinned_count --> Tier-E］与 <!-- auto:nanoda_v3_verified -->301<!-- /auto:nanoda_v3_verified --> 项 `VERIFIED` 独立核回执［`strict_module_receipts.json` 共 <!-- auto:nanoda_v3_total -->305<!-- /auto:nanoda_v3_total --> 条，含 <!-- auto:nanoda_v3_import_only -->4<!-- /auto:nanoda_v3_import_only --> 项 `IMPORT_ONLY`］，同时保留 `验 ⊭`、`独 ⊭` 与 `L11` `open`）见[形式核心有界收束报告](design/shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md)。
- **《文》。** 写下的句子由一个很小的核来核对，其中一些与 Lean 定理对应。它还不能直接读平常的文章。[它要做什么，今天还做不到什么](../wen/README.md#aim)。
- **敞镜。** 对结构化的东西，它是管用的：摘要、引用，以及在临时副本里真跑一遍撤销，看文件是否复原。没有证据表明它能评判平常的散文。[说明](../mirror/README.md)。
- **由 Lean 写出的程序。** 有两个小的零导入、零浮点 WebAssembly 模块由 Lean 程序生成并接入运行时，均已在写明的边界内给出零公理精化证明：[裁决微核 `daoli_verified_verdict.wasm`](design/l4-verified-wasm-refinement.zh.md)与[全 21 动作治理执行器 `daoli_verified_gov_exec.wasm`](design/l4-verified-gov-exec-wasm.zh.md)（含动作溢出闭锁、双 WASM 步进契约与权威运行时接入及四方逐步比对）。另两个零生产调用方的实验模块（遗留 `DCERT\x01` 解析微核与 P3-A [`daoli_verified_xing.wasm`](design/p3-verified-xing-wasm.zh.md)）已于 2026-12-27 归档至[归档说明](../history/verified-wasm-experimental-20261227/README.md)。运行它们的宿主与 WASM 引擎、编译器、操作系统、硬件、外部时钟与密码学验证仍在证明之外，把平常的话变成结构化输入时漏掉的东西也不在。
- **`agent_guard`（Phase 2 操作预览，尚未经外部验证）。** 纯 Python 3.11+ 标准库的本机代理护栏雏形（`tx` macOS APFS 克隆与 Seatbelt 沙箱、`cap` HMAC-SHA256 能力代理［CLI `cap serve` 为 `executor=None` 干跑模式］、`verify` 沙箱反例见证），目前**没有**任何外部世界正面对齐 `PASS`，详见[说明](../agent_guard/README.md)。

## 什么没有站住

败绩摆在前面，因为它们比通过更常让我们改口。

- **修好一个安全问题，打开了另一个。** 我们练出一种受攻击也不失效的拒答，模型对别的有害请求却拒绝得少多了，而我们自己定的过关条件没有管到这项损失（[结果](../empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md)）。
- **我们给 AI 代理做的护栏，输给了它自己的一个零件。** 只追踪指令从哪里来，比整套装置更好（[结果](../empirical/agents/agentdojo-causal-oversight/RESULTS.md)）。
- **一个探针看上去表明模型知道自己在受测，其实它读到的是我们写的标签**（[更正](../empirical/llm/real-llm-gpu-followup/ERRATUM.md)）。
- **我们说过，两个代理在沟通中形成了一种新区分。并没有。** 那是我们事先定好的（[复查](../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)）。
- **对外来数据的预测多数失败**，鱼群、雪蟹、甲虫、经济和软件都是如此。
- **为评判散文多加的一层，没有显出好处。** 那句话已经撤回（[结果](../empirical/mirror/real-repo-incidents-v6/RESULTS.md)）。
- **一项安全漏洞的研究建立在错误的标签上。** 文件锁好了，重放也分毫不差，标签却是错的（[撤回](../empirical/agents/l5-oss-commit-split-v2/RESULTS.md)）。
- **三项未开封的外部复测都没过关。** 来源追踪、敞镜自动抽取（前作 `MIR-EXT-1` 定制抽取器［[v1](../empirical/external/mir-ext-1/RESULTS.md)］与 Focus 2 未改现役管道 `MIR-EXT-2`［[v2](../empirical/external/mir-ext-2/RESULTS.md)、[v2 勘误](../empirical/external/mir-ext-2/ERRATUM.md)］）、以及真实开源代码上的多层审阅委员会，在公平基线前分别被判负或中止（[来源追踪](../empirical/agents/b5c-agentdojo-multisuite-v1/RESULTS.md)、[审阅委员会](../empirical/agents/q11-real-oss-v1/RESULTS.md)［[勘误](../empirical/agents/q11-real-oss-v1/ERRATUM.md)：`RBV12` 见证系 `SAFE_BUILTINS` 漏 `__build_class__` 伪影，真实 `H` 为 `11/12 + 1`、`6/16` `real_clean` 为仅查异常/类型的 `weak_oracle`］）；此前一份看似通过的报告也被降级为描述性供给审计与模板回放（[勘误](../empirical/external/meta-revision-contact2-v1/ERRATUM.md)）。**2026-12-27 补记：** 全树工作流权限格前瞻盲测两轮亦均判负并止损：`MIR-WL-EXT-1`（`N=42`，`PARSE_INCOMPLETE=15/42`，`F_block=11/21`，[v1](../empirical/external/workflow-lattice-blind-v1/RESULTS.md)）与 `MIR-WL-EXT-2`（`N=46`，修好解析后 `PARSE_INCOMPLETE=0/46` 但 `F_block=3/23 > 1/10`、`p=67/1024`，[v2](../empirical/external/workflow-lattice-blind-v2/RESULTS.md)）；去标头混淆后的 `eval_awareness_v3`（`0/7`）与 `EX2 v3`（`0/16`）双双判负并止损（[结果](../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)），文言词类与功能槽优势检验（`CGG4`、`SHARED-ROOTS-CODE-V1`、`COMPOSITIONAL-DISAMBIGUATION-V1` 等）正式退休。

第一阶段的完整收口与第二阶段范式转向见[第一阶段收口与范式转向](PHASE1-CLOSURE-AND-PIVOT.zh.md)，全史败绩深挖见[实证败绩复盘（2026-12-27）](../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)。[实验教会了我们什么](../empirical/README.md)（英文）按问题把这些逐一讲完。[对齐账本](LOOP.md)（英文）给每条对齐论断写明答案。[不再重提的说法](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)记着我们已经收回了什么。

**几条线现在停在哪里。** 以下是到目前为止的结果，或 Ren 作出的决定。它们不是禁令，有了新的根据都可以重开。寻找成对安全漏洞的那条线，由 Ren 决定停在第六版。眼下没有理由再为散文加一层审阅。暂不做真人和真实机构的试验，这也是 Ren 的决定；这里的机器日志都不能说明有人看懂了。

## 什么还没有解决

1. **新的区分怎样开始。** 没有人替它备好菜单、零件或问题时，一个系统能不能分出原来分不出的东西，并把这种能力保持下去？
2. **能力变大以后，照护怎样延续。** 在我们的模型里，它靠的都是我们放进去的规则或边界。
3. **看对了，来不来得及。** 有人已经认出的证据，能不能在期限以前改变一个真实组织的做法？
4. **证明之外还有什么。** 现实是否合乎我们的前提，平常的话变成形式句子时又丢了什么。

## 自己核对几处

需要 Python 3.11 或更高的版本。在仓库根目录运行，不用联网，也不改动任何文件。

```bash
# 1. 读出一项研究的判定，连同它的局限
python3 -B -O -m mirror cite empirical/mirror/real-repo-incidents-v6/RESULTS.md
```

输出一行，写着 `verdict=MIXED`，并说明为什么只算混合。

```bash
# 2. 抓出一次对冻结文件的真实改动
python3 -B -O -m mirror collab-lighthouse --range 01ff72d103~5..01ff72d103
```

报出两处对冻结档案的改动，来自我们自己的历史。命令以 1 退出，因为它确实查到了东西。

```bash
# 3. 用存下的原始输出重算一项模型研究
python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
```

三行，都以 `[CHECK PASS]` 开头。

```bash
# 4. 确认没有已撤回的模块被主干引用
python3 -B -O formal/scripts/check_architecture.py
```

没有输出就是通过。

```bash
# 5. 核对全仓库的链接、隐私和各本账
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

报告末尾有 `overall_ok`。这一条比前几条慢。

这些命令读的是存下的东西，既不重建证明，也不重跑实验。

**接下来：** [用存下的读数，亲手试一次判断](LIVING-SEED.zh.md#is-it-still-timely)，或[使用这些证明和工具](SDK.md)（英文）。
