# Reading transfer: does a classical relational code help a reader reconstruct structure? (WL)

Board item WL, 22 October 2026. AI-written (a Claude Code session). The reading test has not been run; the fidelity measure was run as board item FC1 ([results](FIDELITY-RESULTS.md)).

A later [bilingual experiment on which judgments survive translation](#questions-and-actions) joins this study to the formal map.

The question comes from the 文理生生 project ([sources](../../sources/wenli-shengsheng-v0.4/research/README.md)), whose hypothesis H2 says that understanding compositional classical concepts improves the reconstruction, explanation and transfer of structure to unseen cases ([plan §1.1, §八](../../sources/wenli-shengsheng-v0.4/research/references/01_文理生生_以古文为基的最小概念文法_研究总计划_v0.1.md)). In this repository it bears on one claim: that the 中华本's classical code ([THE-THEORY-OF-BECOMING-ZHONGHUA](../../theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md)) reads the frozen core better than a controlled English code of equal length. The claim is untested; the chapter [WENLI-AND-BECOMING](../../theories/becoming/history/WENLI-AND-BECOMING.md) states what is and is not established.

- [DESIGN-H2.md](DESIGN-H2.md): a pre-registered design for the reading test (humans decide H2; language models a separate family). To freeze it, commit it unchanged before any material is shown to a reader and name the commit here.
- [FIDELITY.md](FIDELITY.md): a measure on the two editions: for each 條 of the 中华本 and the English statement of the same law, the referents (relata, agents, entities) the wording introduces that the Lean statement lacks. Run as FC1: [FIDELITY-RESULTS.md](FIDELITY-RESULTS.md).
- [CONTROLLED-ENGLISH.md](CONTROLLED-ENGLISH.md): the 經 of every 條 rendered into English under an English name table with the same discipline (board item ZE), one source with the Chinese; it is also a candidate for the reading test's controlled English code. The fidelity measure run on it: [CONTROLLED-ENGLISH-RESULTS.md](CONTROLLED-ENGLISH-RESULTS.md).

The fidelity result (FC1) favours the classical code on these two texts: the 經 introduce fewer excess referents and agents than the English clauses, with one coder on both sides of the main set and both coders agreeing in direction on the calibration set. It is LLM-coded and provisional. The control ZE then separated language from the name table's discipline: under the Claude coder a controlled English in the same discipline and register does as well as the 經, and the GPT coder leaves a smaller residual for the 經 on 60 pairs; see both results for their limits. As designed, a fidelity win supports "the most exact reading code" for this core, not "the best language"; the reading test, not run, could refute the stronger claim.

<a id="questions-and-actions"></a>
## 同一件事，两种问法 · Which judgments survive translation?

AI-written local experiment, 26 November 2026. [Ren's question](../../sources/15-codex-theory-conversations/2026-11-26-a-public-map-across-languages.md) · [双语结果及其前提 / Registered result and premises](../../theories/becoming/results/records/common-responses-across-question-languages.md).

两套表述可以用不同的词、不同的编码，甚至有不同数量的问题。先约定双方讨论哪些情形、有哪些行动，以及在每个情形中哪些行动可接受。若两边都能正确回答各自的问题，而且在所有答案相同的情形给出同一编码，再给出双向逐情形保留答案的翻译，同一套应对方案就在两边都成立或都不成立。一套方案在每个情形至少允许一个行动，也可以保留多个选择。证明允许几个同义问法译成同一个。哪个生活情形符合这套约定，仍可由读者提出异议。[形式陈述](PresentationResponse.lean)

Fix the situations, the possible acts and their admissibility. Each presentation must answer its own questions exactly and give the same code to situations that agree on every answer. If each question in either language has a translation that preserves its answer at every situation, exactly the same response relations work on both sides. A response can offer several acceptable acts. The two translations need not be inverses. There is also a converse about retaining distinctions. If a new code supports every requirement achievable with the old code as the set of possible reports, asking it to report the old code suffices to show it can distinguish any change of old code. [Theorems and the two-bit counterexample](PresentationResponse.lean)

法藏问「無一椽時豈非舍耶？」《墨经》另问部分去而部分存的「损」。这两段曾促使仓库补进「所有部分都在」与「还剩多少」两种形式。下面只取三根列名原椽检验一次。对列中各部分的活动都可判定、且整体的活动等价于所有列名部分都活动的模型，数清还在的部分就能回答完整性。在三椽模型中，登记余数或缺数支持同一套完整性判断。只报「尚有原椽」则把正确答案相反的两个时刻合并。房屋还能否使用，是另一个须给出条件的问题。[原阅读及其对核心的影响](../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md#zh-gaps) · [一般证明与三椽实例](WholeReading.lean)

| 三根原椽 / Three named originals | 尚存数 / Present | 缺数 / Missing | 尚有原椽 / Any remain? | 原件齐全 / All present? |
|---|---:|---:|---|---|
| 取走之前 / Before removal | 3 | 0 | 是 / Yes | 是 / Yes |
| 取走一根 / After removing one | 2 | 1 | 是 / Yes | 否 / No |

The existing three-rafter model specifies activity at each step. Its conclusion concerns those named parts. Inspecting an actual building would require separate evidence about the load and the condition of its structure. Within the model one can follow the use of the original rafter witness in the proof about coarse observation, then follow that result and the theorem on presentations into the common judgment for counts present and counts missing. [Rafter witness](../integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Wholes.lean) · [Proofs joining the two results](WholeReading.lean)

**中英读者试题 · Wording probe.** We fixed the two prompts and scoring rule at `cbb43dc53` before giving one prompt each to two fresh AI sessions of the same model family. The four stipulated inspections add replacements, so total installed and number of originals can diverge. Each reader recovered all six judgments about which reports suffice for which questions and gave a valid pair of inspections for each of the three impossibilities. For the total-installed report and the question about any originals, the Chinese reader chose inspections 1 and 4, the English reader 3 and 4. Both identified missing information about occupancy. 这是两份 AI 答卷。原定由真人参加的阅读迁移实验仍待进行。若后来两种措辞使读者得出相反的判断，应保留具体分歧及其理由。 [Frozen prompts, answer key and both first responses](rafter-probe.json)

**生活经验怎样改题 · A case from the project.** 一次会话只给出「先看形式」与「改做数据」两个按钮。Ren 用自由文本答 “i think it is reasonable to do both”。如果按这两个互斥按钮来登记，这个回答没有位置。改为分别询问两项要不要做，就能把当事人实际给出的第三种回答保留下来。Here the proposed revision changes what a reply can express. The free-text channel is how the unrepresented answer reached the project. [Original exchange](../../sources/15-codex-theory-conversations/2026-11-20-read-first-a-part-of-the-map.md)

**同答之后发现的歧义 · A challenge after the probe.** 英文 B 报屋上装有几根椽。中文 B 的「现场」也可以包括拆下后留在院里的旧椽。若全数留下，四次检查时装在屋上的数量是 3、2、3、3，场地内的总数是 3、3、4、6。对于「屋上还有原椽吗」，第三、四次的安装数相同而正确答案相反。场地总数却能在这四次检查里区别所有需要相反答案的情形。两位读者都通过了原题，这一对读法仍有真实的形式差别。后续题面若要表达英文的意思，可写「当时装在屋上的椽一共有几根」。The yard scenario was supplied after both replies. It exposes an ambiguity in the original Chinese wording and a four-inspection counterexample to treating the two readings as interchangeable. Both first responses and the frozen prompts are preserved. [Four-inspection model](WholeReading.lean)

**各自能回答，能否共同回答？ · When readings only partly overlap.** A rule that works for one observer and a rule that works for another may offer different acts. For the same admissibility requirement, a single response relation works for both exactly when each starting situation has an act acceptable everywhere reachable by finitely many steps that either observer treats alike. 在四格模型里，一人只能看到行，另一人只能看到列。任务允许如实报出自己看到的是哪一位及其值。两人各有正确的办法，但从任何格先沿同行、再沿同列即可到达四格，任何固定的报告总会在其中一格错。再告诉看列的人「行和列的值是否相同」，他就能推回行值，两人于是可以用同一套报告。这里明确给出了传递什么信息足以使共同判断成为可能。[判据、反例与修复](OverlappingReadings.lean)

**一次行动怎样改变下一次的共同判断？** 两种做法都能完成眼前任务。要判断下一轮两方是否还能独立给出相同且正确的答复，需要知道该行动可能留下哪些情形、每一方到截止时能读到什么，以及什么答案在那些情形中可接受。四格试验把核验记录、冗余记录和按时或迟到的替代记录逐一换入。 [两轮协议、结果与复算](TWO-ROUND.md)

从仓库根目录重跑。The command checks the study declarations with the repository's pinned Lean, compares the stated links with its compiled proof terms, and verifies the source-bound [formal receipt](public-links-verification.json). Separately, the script enumerates the four inspections and checks the six coded cells and counterexample pairs for each reader. We compared the coding with the first responses and read both occupancy answers by inspection. Readers can inspect those transcriptions and challenge our coding.

```sh
python3 -B experiments/wenli-reading-transfer/check_public_links.py
```
