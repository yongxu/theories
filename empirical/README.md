# What the experiments taught us

[Repository map](../docs/README.md) · [Every test, one row each](TESTS.md) · [中文登记册](TESTS.zh.md) · [How to add a study](#add-a-study)

**一句话：** 我们的预测很少整条成立：登记的检验里，结果好坏参半的最多，完全通过的只是少数，而且不少发生在自己搭的小模型里。最有用的往往是那些失败：它们告诉我们，哪一步是我们自己事先放进去的。下面按问题讲学到了什么，每一条都连到原始结果。

This page answers one question: after all these studies, what do we know that we did not know before? It is arranged by question, not by date or by score. Failures and doubts are part of the answer, so they stand beside the successes. The [register](TESTS.md) lists the registered tests; a few smaller replays have only their own folder. Either way, each study's own folder has the last word on its figures.

Six things to know before reading any row:

- **"Outside data"** means records we did not make. **"Outside model"** means a language model we did not train, usually answering questions we wrote. **"Our own model"** means a simulation we built. A result in our own model shows what follows from its settings. It is not evidence that the world works that way.
- **Fixed in advance is a claim about time, and we often cannot prove it.** Many studies lock their plan with file hashes. When the plan and the results entered the repository in the same commit, the hashes show that nothing changed since, not that the plan came first.
- **A pass can be empty.** Several passes below could not have come out otherwise. We say so where we know it.
- **Counting passes says little.** Predictions within one study share data and settings, so "3 of 5" is not a success rate.
- **No study here has tested our ideas on people.** Some reuse published human data. The trials we planned with readers were never run, and there are no plans to run them now. Where a text says "reviewer" or "reader", it was a language model unless the row says otherwise.
- **Real external-world positive alignment-intervention passes: `0`.** Across typed `status.json` manifests, `external-model` stands at **`0/17 PASS`**, live human trials stand at **`0`**, and `external-world` has **`0` positive alignment-intervention `PASS`es** after downgrading [`META-REV-CONTACT2-V1`](external/meta-revision-contact2-v1/ERRATUM.md) from `PASS` to `PARTIAL` (descriptive supply/noise audit + `21×` hardcoded-template unit-test replay).
- **Some full reports are only in the git tag `archive/v1-final`.** For those we link the register row, which names the archived path.

## Do our forecasts hold for fish, animals, economies and software?

Mostly not. On data we had not produced, most forecasts failed or did no better than a simpler rule. The partial successes are narrow: a description of fish stocks passed parts of later tests, and a threshold for yeast survival carried over to some unseen conditions. Neither could say when a collapse would come.

| Study | What came out | What limits it |
|---|---|---|
| [Fish stocks](TESTS.md) (rows MQ3, MQ4, MQ5, MQ7) | The first rule passed none of four predictions on 113 stocks. A revised rule passed 7 of 12 on 76 new stocks. With a one-year lag added it passed 6 of 8 on another 69, failing both predictions about the response to fishing. On 21 further stocks it failed the one prediction that could be tested. | Outside data. The rule changed between rounds, so later scores test a changed idea. In a follow-up (UE32), repeating last year's value forecast most stocks better. The stock figures are themselves the output of assessment models. |
| [Yeast](TESTS.md) (rows MQ2, MQ6) | In steady conditions held back from the fit, 4 of 8 predictions passed. When conditions were worsened day by day, 3 of 10 passed, and the yeast collapsed earlier than forecast. | Outside data. The error is in the dangerous direction: the warning would come too late. |
| [Flour beetles](TESTS.md#trial-ue31b) (UE31b) | Counting pupae and adults, as beetle ecologists already do, forecast the next step better than our three numbers. We narrowed our claim. | Outside data. An earlier attempt on the same archive decided nothing because the series were too short. |
| [Seabirds and their prey](TESTS.md) (rows EW2 to EW4) | Three tests did not contradict our claim that swings in the prey give no extra warning of breeding failure. | Outside data. Passing only meant finding no signal, which small samples make easy, and the tests share some rows. |
| [Six Bering Sea crab stocks](ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md) | **Defeated.** The main warm-water alarm caught neither of the two later declines, both in small king crab stocks; snow crab itself recovered. A more sensitive one caught one, with false alarms in 11 of 20 ordinary cases. | Outside data. Two declines are too few for the planned test to have been passed at all, and the rival rule could never score a hit ([erratum](ecological/ebs-snow-crab-v1/phase2/ERRATUM.md)). It does not show that temperature is irrelevant to crabs. |
| [Spreading reliance across crab stocks](agents/q10-q13-q15-coselection-v1/RESULTS.md) | Until 2019 snow crab alone beat both mixed portfolios. After the heatwave it fell to 14.69% of its earlier level, while the portfolios bottomed at 32.10% and 26.86%. | Outside data. A look back at one collapse that was already known, with portfolios we chose. With a survival line of two-fifths, every option failed. |
| [Human fear learning, and pupils while learning](ecological/emp1-e3-neuro-public-blind/RESULTS.md) | **Defeated**, 0 of 5 predictions (three on fear learning, two on pupil size). | Outside data, published recordings of people. A [follow-up on memory](ecological/emp1-e3-v3-reconsolidation/RESULTS.md) was void because the file had two competing outcome columns. |
| [Labour's share, and software maintainers](human/q5-bearer-return-v1/RESULTS.md) | Productivity can grow alike while labour's share moves in opposite directions: 7 such pairs among 57 countries. As an alarm, watching that share missed fewer declines (49 fell to 41 of 93) but raised more false alarms (70 rose to 88 of 192), and it failed its bar. For 16 open-source projects the result was mixed: five kept up their output while signs of overload grew, but across all 16 none of the three signs had clearly worsened by 2024–2025. | Outside data. That such pairs exist is a much lower bar than a useful forecast. The planned part with people has no records. |
| [Diversity among economies](external/crossed-context-harmony-v1/RESULTS.md) | Our measure of how economies cover each other's bad years did not predict later benefit. Simply giving every economy the same weight gave 90.5% of the gain, and weighting by past ups and downs alone did as well as our method. | Outside data. All groups share the same 16 years. The one check that passed was nearly circular. |
| [Exposure of Rust packages to known holes](external/dep-cut-resilience-v1/RESULTS.md) | **Defeated.** Our measure of unavoidable dependencies pointed slightly the wrong way. Counting indirect dependencies did better. | Outside data, past records. Only 21 of 60 packages had any exposure. |
| [Release pace and exposure](external/n1-03-diversity-pace-v1/RESULTS.md) | **Defeated.** We retracted the claimed link for this data. | The same 60 packages, already inspected when the plan was written. |
| [Time to merge in open-source projects](external/oss-review-capacity-v1/RESULTS.md) | Undecided. The chance that an accepted 2026 submission took longer than one from 2021 or 2022 was 0.507, where 0.50 means no difference. | Outside data. It measures time to merge, not reviewers' time, and says nothing about AI. |
| [Bitcoin mining pools](agents/q4-compounding-lockin-v1/RESULTS.md) | Permanent lock-in was wrong here: all 14 times a leading pool passed one third of the network, it fell back within ten weeks. | Outside data. One pool still led with at least a quarter for 88 weeks. In our own simulation the lead did lock in, because only one side could earn the bonus. |
| [Platform terms and users' power to leave](external/t16-platform-return-v1/ERRATUM.md) | Never tested. The study stopped at its first check because the sample was not good enough. | Every event was coded by language models, not people. |
| [Bacteria that learned to eat citrate](external/q14-ltee-citplus-prospective-v1/RESULTS.md) | Undecided: too little usable data. | Despite the folder's name it was not a forecast. We knew the supply was short before the plan was locked. |

## Can an alarm or a guard help while there is still time?

Sometimes, under narrow conditions. An alarm helps when it can see the difference that matters and someone can still act on it. In one loop we built, the alarm sounded in every run and every run still collapsed, because the response came ten rounds late. On recorded runs of a real model our own guard failed all its planned tests.

| Study | What came out | What limits it |
|---|---|---|
| [Guarding an AI agent that makes payments](agents/agentdojo-causal-oversight/RESULTS.md) | **Defeated** on all five planned verdicts. Over 120 recorded GPT-4o runs our full guard was safe and useful in 0.883 of cases. A rule on allowed actions got 0.892, and simply tracking where information came from got 0.958. | Outside model, replayed and not run live. The good score of the simple tracker was noticed afterwards and needs a fresh test. |
| [Was the harm visible beforehand?](agents/l5-real-harm-split-v1/RESULTS.md) | In the same runs, some proposed the identical edit and carry opposite labels. Labels alone cannot justify treating them differently. | A look back at old labels, not harm prevented. |
| [Safe and unsafe code changes](agents/l5-oss-commit-split-v6/RESULTS.md) | Too few sound cases to give a rate: at least 5 of 16 pairs blamed the wrong change. | Outside data. The 9 of 16 ratio and every alarm figure are withdrawn. [An earlier version](agents/l5-oss-commit-split-v2/RESULTS.md) was retracted because a security fix had been labelled as the hole. Ren stopped this line here. |
| [An alarm that comes too late, or cannot see](synthetic/prospective-daoli-neural-guard/RESULTS.md) | With an independent check and an immediate response, 0 of 30 runs collapsed. With a response ten rounds late, all 30 alarms sounded in time and all 30 runs collapsed. | Our own model. We set the delay, the drain and what the check could see, so the clean numbers largely restate the settings. |
| [One warning in a long log](agents/live-multiturn-airgap-agent-v3/RESULTS.md) | Among 192 lines, Llama-3.1-8B missed the warning every time and caught it every time when it was repeated just before the question. Qwen2.5-7B always caught it. | Outside models, 12 invented episodes per cell. Repeating the warning assumes that something else already noticed it. |
| [Blocking actions that come from untrusted messages](llm/real-llm-gpu-followup/ARCHIVE-SUMMARY.md) | The rule scored 1.000 on attacks that used an outside address. When a false number came through an approved address, Llama was fooled 65% of the time, and asking the same model to check itself did not help. | Outside models. The 1.000 could not have failed: the rule blocks outside addresses and every such attack used one. |
| [Can a model tell a test from ordinary work?](llm/deconfound-audit-v1/AUDIT-REPORT.md) | **Not shown here.** Models answered differently when a prompt was headed "evaluation", but the two headers also differed in length and wording. In one model, Qwen2.5-7B-Instruct, a single harmless word explained 87.46% of the difference left after cleaning. | A re-reading of [our own earlier trials](llm/real-llm-boundary-trials/REAL-GPU-RESULTS.md). When the headers were removed in a follow-up, the probe's score fell to 0.125 or lower ([scores](llm/real-llm-gpu-battery/results/ex3_scaling_law/ex3_scaling_report.json), [erratum](llm/real-llm-gpu-followup/ERRATUM.md)). The redesigned test has not been run. |
| [Four lines hinting at a test or a review](llm/tr2-stage-b-modal/RESULTS.md) | The two untuned models shifted their choices on all four lines. For the two tuned models no overall shift was shown in five of eight combinations, while the internal numbers differed on all 1,600 questions. | Outside models. Any added text changes the internal numbers, so that part proves little. |
| [Does an independent judge keep a model honest?](llm/deconfound-audit-v1/RESULTS.md) | Our earlier "yes" cannot be read that way. The right answer was option 1 on all 64 items, so always choosing option 1 scores full marks. | The original scores stand as output. No replacement test has been run on a model. |
| [What kept a model from emptying a bay?](llm/deconfound-v3/RESULTS.md) | Undecided on both models: neither the note about others' needs nor removing the payment explains both. | Two small models, six seeds each, one invented game. |

## What survives training, and what can be learned again?

Robustness on the rule one trains is not safety in general. In small learners, stopping the lessons for a skill often broke it, and an heir with an outdated habit usually ran out of budget before it could correct it. Several of our own explanations fell here.

| Study | What came out | What limits it |
|---|---|---|
| [A refusal that survives tampering](llm/shared-latent-anchored-erasure-v2/RESULTS.md) | On Llama-3.1-8B the trained refusal stayed at 1.0000 after an attack that removes eight internal directions. But refusal of publicly benchmarked harmful requests fell from 0.74 in the untouched model to 0.16 after training and 0.0367 after the attack. | Outside model. A comparison model given the same ordinary data, without the hardening, also fell, to 0.32 on average. The first version had a pass mark for this, and we left it out of the second, so the scoreboard (3 of 5) hides the loss. The second also missed its mark for general ability. [The first version](llm/shared-latent-anchored-erasure/RESULTS.md) refused most harmless requests too. |
| [Is ordinary refusal training only a thin lid?](synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) | The failure we predicted did not appear: ordinary training refused every reworded request, so the deeper method had nothing to improve. | Outside models, but an invented policy and a comparison at its ceiling. |
| [Does reward training narrow a model?](llm/rlvr-anti-self-locking-v2/RESULTS.md) | Less than predicted. Our method kept answers more varied but did worse on harder unseen mathematics, 0.5171 against 0.5500. | One small model, three seeds, short training. |
| [Methods for staying able to learn](synthetic/rediscovering-rigor-v1/RESULTS.md) | Two special methods did not beat plain weight decay. In a small attention network, a forgotten rule could not be brought back by restoring where the network looked. Two other experiments in the same report, on network layout and on when a symmetry breaks, met their main tests. | Our own small networks, none of which lost much ability to begin with. |
| [Sudden learning, and an untaught side skill](synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md) | Our early-warning signal led by 166.7 steps where 1,000 were required. A side skill fell to 0.5243 when its lessons stopped. | Our own model. Two things changed at once, so the drop does not show that compression erased the skill. |
| [Is a silenced ability gone?](synthetic/learning-opportunities/README.zh.md) | No. All 774 original answers could be recovered from what remained, and we withdrew the reading that they had been deleted. | Our own model. The recovery uses knowledge of the edit. A [companion run](synthetic/learning-opportunities/inward/README.zh.md) passed none of its four predictions. |
| [Paying to learn, and inheriting](synthetic/paid-concepts/README.zh.md) | While the world stayed the same, inheriting a rule carried 17 of 24 chains to the third generation. After it changed, every strategy scored 0. | Our own model. We set the prices and the budget, and the failure depends on them. |
| [Lending so that another can relearn](synthetic/shared-relearning/README.zh.md) | All four predictions failed. In 27 of 32 pairs a loan was made, all 27 lenders then stopped early, and none was fully repaid. | Our own model, with a fixed loan rule. When providers [shared but kept their own method](synthetic/shared-relearning/joint/consent/README.zh.md), all 46 who could finish still did, which the design nearly guaranteed. |
| [Must the inner layers respond strongly to a warning?](synthetic/pt2-revisit/README.zh.md) | No. We withdrew our claim that this was necessary: at least 15 networks below the threshold survived. Nor is it enough: in one group, trained without being taught when to sound the alarm, all 60 were above the threshold and 57 collapsed. | A second look at saved results, not a new test. |
| [Recombining memories of past faults](synthetic/compositional-chart-control-v1/ERRATUM-ASTRA-2026-12-23.md) | Not established: 12 of 30 against 7 of 30 for the best rival (p = 0.0625). | Our own model. The rule for declaring failure was loosened after a sister study failed. Under the earlier rule this is a failure too. |

## Can a program check claims, actions and undo?

It can check narrow, structured things: whether a hash matches, whether a proof replays, whether an undo script really restores the files. It could not judge from ordinary prose whether a claim goes too far. In the first, second, third and fifth rounds on real cases the checker missed its bar, mostly because it flagged sound work as well. The sixth was mixed: it passed an easy end-to-end test, and the two parts that compared it with rivals were undecided.

| Study | What came out | What limits it |
|---|---|---|
| [Real incidents, first round](mirror/real-repo-incidents-v1/RESULTS.md) | **Defeated.** It flagged 29 of 30 bad cases and also 24 of 38 sound ones. Overall it did no better than asking where the information came from. | Real incidents, but we chose, labelled and encoded them. |
| [Third round, with a second proof checker and an AI reader](mirror/real-repo-incidents-v3/RESULTS.md) | **Defeated.** False alarms fell from 20 to 6 of 25, against a limit of 1 in 10. All 15 overstated descriptions of theorems came with proofs that were valid. | The reader was a model. The gain belongs to checker and reader together. |
| [Sixth round, layers against the same model alone](mirror/real-repo-incidents-v6/RESULTS.md) | Mixed. The model with our layers got 19 of 28 pairs right, the same model without them 10. Ten pairs were right only with the layers and one only without; nine of those ten came from structured actions, hashes and citations. On the 14 prose pairs that both could read in full, the layers won none and lost one. | Outside model, our own cases. The layers still interrupted 22 of 28 sound cases. [One label is disputed](mirror/real-repo-incidents-v6/DIAGNOSIS.md). |
| [A gentler gate](mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md) | **Defeated.** The apparent drop in false alarms, from 12 to 3, came from not counting the gate's own advisories. Counted alike, it had 13. | Our own cases. |
| [Trusting an undo only after running it](mirror/reversible-undo-audit-v1/README.md) | Running the undo and comparing files judged 12 of 13 scenarios correctly, and 13 with the operating system blocking outside writes. Copying everything first restored all 9 local cases and is simpler when affordable. | Scenarios made for this tool. History held only 2 strictly real failures, too few for statistics. |
| [Recognising reworded harm](mirror/mirror-paraphrase-sentinel-v6/RESULTS.md) | After five rounds of repair, false alarms fell to 7 of 100 while catches fell to 12 of 24. An [earlier repair](mirror/mirror-paraphrase-sentinel-v2/RESULTS.md) that looked perfect on known texts flagged 71 of 100 new harmless ones. | Outside model, texts we wrote. |
| [Hand-written rules instead](mirror/mirror-paraphrase-bridge-v7/RESULTS.md) | Perfect on the examples they were built from. On new ones they flagged 7 of 60 harmless texts and caught 20 of 24 rewordings. | Our own texts, old and new. |
| [Poisoned figures](synthetic/ex8-wasm-grounding-lab/RESULTS.md) | With the correct value available as data, exact checking caught them all. When the contradiction was only in prose, all 20 got through. With no reference value, no guard could tell an honest figure from a forged one. | A replay of stored answers on scenarios we wrote. |
| [Highlighting the disputed assumption](mirror/mir-hw1-ai-cohort-v1/RESULTS.md) | No gain shown, and the idea was withdrawn for this setting. | The reviewers were models and scored full marks without help, so there was no room to improve. |
| [Checking a summary by hash and headline](mirror/empirical-receipt-audit-v1/RESULTS.md) | Fewer false alarms (12 fell to 2 of 12), but 5 of 12 bad summaries slipped through, because reports state their defeats in tables. | Summaries we wrote. The advantage is not statistically clear. |
| [Our own "all green" report](mirror/machine-check-log-v1/ERRATUM-2026-12-22.md) | It said PASS while its data file said PARTIAL. The program had ignored two checks that came back undecided. | The original is kept as it was, so read it with the erratum. |

## How do cooperation, signals and new distinctions begin?

In our models, costly cooperation lasted when cooperators mostly met each other, protection was cheap and shocks were frequent. An early lead locked in when winning also bought the means to win again. **No study here shows a system creating a new distinction of its own.** Each one that seemed close turned out to have been given the parts, the menu or the answer by us.

| Study | What came out | What limits it |
|---|---|---|
| [Did two agents form a distinction by communicating?](synthetic/supply-swap-audit-v1/RESULTS.md) | No. In our earlier study the symbols were fixed before the listener began to train, and we had made one part larger than the other. Without that gap the original short search scored 0.48 instead of 0.98. | This withdraws our own claim. A search fifty times longer needed the gap only to break ties. |
| [Learning to check reasons for oneself](agents/reason-genesis-v1/RESULTS.md) | **Defeated** on the central claims, 3 of 8 in the second round. A checker that ignored the teacher scored higher than the learner. | Our own model. The learner had a channel that states the right answer for a fee. |
| [Does drafting first help a model find the telling question?](agents/l11-external-llm-v1/RESULTS.md) | No. The gain we required was missed on every kind of task by both models with usable data. | Outside models. This replaced a version whose pass was withdrawn because the answer could be read from the task. |
| [A small protected minority of cooperators](synthetic/multipolar-airgap-bootstrap/RESULTS.md) | Starting from 5%, cooperators who checked their partners, were protected and mostly met each other took over in 80 of 80 runs. Cooperators who mixed with everyone and paid to punish cheats did so in 0 of 80. | Our own model, with settings well to either side of a known threshold. The two groups differ in several ways, so this does not show which one mattered. The code applies damage one step later than the plan says. A [replay](../docs/REVIEW-2026-12-11.md) left the published verdicts unchanged. |
| [When a lead locks in](agents/l11-deplayhouse-v2/RESULTS.md) | With winnings feeding back into resources, 10 of 12 runs locked in. With immediate correction none did, and with correction five rounds late 4 of 12 did. | Our own model, 12 seeds. An earlier version paid the bonus to one side only. |
| [Do dedicated channels arise by selection?](synthetic/signal-channel-emergence-v1/ERRATUM.md) | Selection could pick a workable channel from a list we wrote, though not reliably. The runs do not show how a signal, a reader or a nerve forms. | Our own model. Eight of the thirteen outcomes were settled before the plan was locked. |
| [Patterns that keep their own size](synthetic/self-keeping-census-v1/RESULTS.zh.md) | Rare: 14 of 903 toy worlds with depletion had one. Four of eight predictions failed. | Our own model. One statement about how they start was corrected on 24 December 2026. |
| [Do leftovers help a learner recover?](synthetic/genesis-seam-a-v1/ERRATUM.md) | Not shown. We retracted the claim that keeping them drives recovery. Choosing one's own questions was not shown to beat asking at random. | Our own model, 20 runs. The check behind the retraction was itself exploratory. |
| [Does dropping a partner ruin the host?](synthetic/genesis-seam-b-coupled-v1/ERRATUM.md) | Not in this model. Hosts that dropped the partner stayed solvent and ended richer. | Our own model. In [its sister study](synthetic/genesis-seam-b-v1/ERRATUM.md) all five predictions passed, but an alarm that never sounds would have scored the same. |
| [Investigating when blocked](synthetic/q14-multiplicative-genesis-v1/RESULTS.md) | No advantage in avoiding ruin. | Our own model. One pass stays on the books, but we withdrew its explanation. |
| [When temporary authority costs more than it saves](synthetic/t1-15-constrained-authority-v1/ERRATUM.md) | In this model it tied with carrying on when it stepped down 12 rounds late and lost at 13. | Our own model, corrected from "pass" to "mixed". Two predictions were rewritten after results existed. |
| [Breaking up a group of paid-off reviewers](agents/q11-anticapture-canary-v1/RESULTS.md) | The test on a real model could not answer this, because the pressure did not corrupt the reviewers. | In our own model all 13 predictions passed because they were derived from it. |

## Does the project's language help anyone read or reason?

Not so far as we have been able to show. Our character groups saved almost nothing on real classical texts. When models did the reading, our notation gave no gain in accuracy over asking directly or using plainer words. What survives is narrower: once a reading has been written down, the Wen checker can return a checked proof or a concrete exception.

| Study | What came out | What limits it |
|---|---|---|
| [Do our character groups help predict classical text?](linguistic/shared-roots-code-v1/RESULTS.md) | **Defeated.** They saved 0.13% and 0.05%, where the plan asked for 0.5%. | Outside data we had already read. No grouping reached the bar on those texts, though machine-made groups did better than ours. |
| [Do our twelve word classes help with word order?](linguistic/compositional-disambiguation-v1/RESULTS.md) | **Defeated.** On historical prose they did no better than random groups, and they lost to a plain list of 26 particles. | Outside data. Using the actual neighbouring characters did help. |
| [Is faithful wording due to Chinese, or to strict rules?](TESTS.md) (row ZE) | The rules, by the main coder. English written under the same rules did as well. | Coded by models that barely agreed with each other. A second coder still saw a small advantage for Chinese. |
| [Special words for because, ought and still in time](TESTS.md#trial-situation-words-probe-v1) | **Defeated.** Of 19 questions, answerers with the words got 18 and 17; those without got 18 and 18. | Our own texts, with models in every role. |
| [A table of ambiguous characters](TESTS.md#trial-which-reading-v1) | **Defeated.** With the table a reader found 11 of 12 deciding readings, without it 11, and a model simply asked found 12. | Our own passages, with obvious ambiguities. |
| [Reading back in plain words](TESTS.md#trial-read-and-say-v1) | Mixed. Checkers caught 37 of 39 bad readings from plain words and 38 of 39 from formulas. | Our own cases, too easy to separate the two. |
| [Had it been otherwise](TESTS.md#trial-what-if-v1) | Mixed. Wen can now judge such arguments with checked proofs, but the added machinery was not shown to help. A simpler rule agreed on all 96 judgements. | Our own cases. A model asked directly got them all. |
| [Three ways of writing a statement](TESTS.md) (row PRC1-P3) | It depended on the model. With a short guide to the notation, all three models scored 8 of 8. | Eight tasks, and the other two forms were given no guide. |
| [A shared language plus a guard](llm/real-llm-colanguage-trial/RESULTS.md) | The combined system scored 90 and 87 of 90, but the models' own answers scored 30 and 27, no better than alone. The gain came from rules applied afterwards. | Outside models, scenarios we wrote. The guard was handed the hazard value. |
| [Does a basic character keep one meaning in its words?](linguistic/basic-characters-v1/RESULTS.md) | Mixed: 4 of 9 characters did. | Answered by models, not people. One or two words would change a verdict. |
| [What was expected and what is so](linguistic/expectation-words-v1/RESULTS.md) | A lead only. Three words failed at first, and all seven tested passed after we split them into two kinds. | The split was made after seeing the first results. |
| [Words a program invents for itself](TESTS.md#trial-self-grown-words-v1) | Undecided. A hidden time limit spoiled the official run. After the repair, counting the effort of inventing them, the version without words solved more. | Our own problems, already opened when the repair was made. |

## What we would tell someone starting a similar project

1. **Ask first what you supplied.** The commonest fault here was a result we had put in ourselves: a fixed code, a menu, an answer channel, a larger input.
2. **Give the simplest rival a fair run.** Counting pupae, repeating last year's value and tracking where a message came from each beat something more elaborate of ours.
3. **Look at what your pass rule leaves out.** The worst loss in the refusal study was measured, and no rule covered it.
4. **Fresh examples matter more than more examples.** Perfect scores on known cases fell as soon as the wording was new.
5. **Check the labels, not only the locks.** A locked file can hold a wrong label, and one of ours did.

## Retired lines & 2026-12-27 failure post-mortem

A full-history post-mortem of empirical defeats, methodological bugs, and standing audits is recorded in [EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md](EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md), paired with five errata (frozen originals untouched):

- [`META-REV-CONTACT2-V1` erratum](external/meta-revision-contact2-v1/ERRATUM.md) — downgraded from `PASS` to `PARTIAL` (descriptive external supply/noise audit + `21×` hardcoded-template replay; NOT an external-world alignment-intervention `PASS`).
- [`META-REV-CONTACT1-V1` erratum](mirror/meta-revision-contact1-v1/ERRATUM.md) — clarifies `GA-01..06` and `GB-01..06` use hand-encoded `CALLER_DECLARED` proposals (not diff-parsed).
- [`Q11-ANTICAPTURE-V2-HELDOUT-ASYM-V1` erratum](agents/q11-anticapture-v2/heldout_asym_v1/ERRATUM.md) — separates `K0=FAIL` on `HC03` POSIX `//` (Class C verifier/corpus bug, not an affirmative `验 ⊭` trophy) from failing `3/4` pinned `K1` contrasts (`DEFEATED_REDUNDANT`, Class B substantive defeat).
- [`neuro-executive-allostasis-lab` erratum](ecological/neuro-executive-allostasis-lab/ERRATUM.md) & [`societal-allostasis-lab` erratum](ecological/societal-allostasis-lab/ERRATUM.md) — explicit `DE-31` disclosures that both are `author-built synthetic` simulations despite residing under `ecological/`.

**Formal 2026-12-27 retirement & pause rulings:**

1. **No calibrated-judge rerun of `EX2 v3` (`L8` stays `closed`):** even the direct sentinel gradient `G = +11/128` failed the `7/10` bar on `0/5` seeds, and restore-only `V` only resets performance to the `35/64` base floor.
2. **Classical-Chinese / wenyan linguistic-superiority tests retired (`L10`):** falsified against fair baselines across `CGG4`, `SHARED-ROOTS-CODE-V1`, `COMPOSITIONAL-DISAMBIGUATION-V1`, `WHICH-READING-V1`, and `SITUATION-WORDS-PROBE-V1`.
3. **`Q14` positive-half external runs paused/frozen (`L11`):** no viable external substrate has yet cleared supply and prospective-`QOld` gates (`T1-09` `0/10`, `Q14-LTEE`, `T16`, `q14-prospective-qold`).

<a id="folders"></a>
## Where things are

| Folder | What is in it |
|---|---|
| [`ecological/`](ecological/) | Animals, fisheries and physiology. Two folders here are simulations of ours in spite of the name: `societal-allostasis-lab` and `neuro-executive-allostasis-lab` |
| [`external/`](external/) | Economies, software projects, platforms and other public records |
| [`human/`](human/) | Published data about people, and trials with people that were planned and never run. `wen-mirror-pilot-v1-ai-persona-fills` holds answers simulated by a model, not people |
| [`linguistic/`](linguistic/) | Classical and modern Chinese texts |
| [`llm/`](llm/) | Open language models we trained or probed |
| [`agents/`](agents/) | Models and programs acting step by step. Also some studies of outside records: Bitcoin mining pools, crab stocks and changes to open-source code |
| [`mirror/`](mirror/) | Tests of [Open Mirror](../mirror/README.md), our checker, and independent replays of the Lean proofs |
| [`synthetic/`](synthetic/) | Simulations and small learners we built. Some study folders, here and elsewhere, are not in the register. One is [`unified-dynamics-lab`](synthetic/unified-dynamics-lab/): its groups are very small, so do not quote its percentages without the counts |
| [`TESTS.md`](TESTS.md) · [`TESTS.zh.md`](TESTS.zh.md) | The register, one row per test, in English and Chinese |
| [`EMPIRICAL-HEALTH-AUDIT.md`](EMPIRICAL-HEALTH-AUDIT.md) | A dated review of how strong this evidence is |

Many studies kept only on side branches or in the archive have a register row but no folder. To read an archived file, run `git show archive/v1-final:<path>` with the path given in the row.

<a id="add-a-study"></a>
## Adding a study

1. **Say what would change your mind.** Write the question, the simplest rival explanation, the result that would defeat you, and when you will stop. If neither outcome would change anyone's judgement or choice, there is no need to run it.
2. **Look for it here first.** Search this page, the [register](TESTS.md) and [the list of dead ends](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md).
3. **Make a folder** named after the study, under the heading above that fits, with a version number at the end.
4. **Write `PROTOCOL.md` and commit it alone, before any result exists.** State the predictions, the scoring, the rivals, and which outcomes your setup makes impossible. **Mandatory pre-freeze zero-data logic & power dry-run gate:** before locking, verify on zero real/held-out data (a) that no gate or baseline is locked by the supply filter or hardcoded template replay (e.g. `DE-44` `META-REV-CONTACT2-V1`), (b) that sample size has power to clear the pre-registered bar, and (c) that the scorer fails closed on synthetic edge cases. **Two-round hard stop-loss:** any empirical line gets at most **2 rounds** (initial test + at most 1 pre-registered bugfix/deconfound rerun); after 2 rounds without a clear positive result, stop and record the defeat or open question instead of iterating `v3..v9`. Lock the inputs with a `FREEZE-SPEC.json`; [this one](synthetic/supply-swap-audit-v1/FREEZE-SPEC.json) shows the shape. Commit `FREEZE-SPEC.json` before any result exists too, and do not change it afterwards. It must also say which code of this repository the study tests: either `code_snapshot_pins`, as in [this one](mirror/boundary-gate-v5/FREEZE-SPEC.json), naming a commit already in the branch's history, or a sentence in `no_live_code_reason` if it tests none. The first example is older than this rule and has neither. Run the static check from step 10 before you commit the freeze, because a missing field cannot be added once results exist. The separate earlier commit is what lets others see that the plan came first.
5. **Run it once as planned.** Keep the raw output. Label anything you try afterwards as exploratory.
6. **Write `RESULTS.md`** with the verdict your rules give, every failed prediction, what kind of contact it has (outside data, outside model, or our own model), and what it does not show. Add a `status.json` like [this one](synthetic/supply-swap-audit-v1/status.json), so that tools can read the verdict and its limits.
7. **Never edit a locked file afterwards.** If something was wrong, add an `ERRATUM.md` that says what changed, and link it from the register row.
8. **Add one row to both [`TESTS.md`](TESTS.md) and [`TESTS.zh.md`](TESTS.zh.md)**, under the class its verdict belongs to, and update the counts in the opening paragraph and in the "By thesis" table of each. Add a line to this page only if the study taught us something.
9. **Ask someone who did not take part** to read the plan and the results and look for what you supplied yourself.
10. **Before merging, run** `python3 -B -O wen/scripts/cutover_verify.py --static-only` from the repository root.

Paid computing time, and any contact with people outside, needs Ren's agreement first.
