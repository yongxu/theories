# 两人的经历，能否让后来者学会问一个新问题？

[保到 F 或多留给 G，哪几对改变了结果？](../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#pairs) · [从旧账逐对复算](check_reserve_pairs.py)

这里的「问」先限于给定材料、费用、选题或造分界的办法。具体选哪一项会随经历而变。**谁提出了要问的事？** [后来的一次反驳](../../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md#boundary)让我们收回了由成绩认定主动求证的推论。

先看[1268361 的同一条前史](../../../../empirical/synthetic/inquiry-inheritance/feedback/README.zh.md)。两人各自训练。共同学习者收到两份程序，从带噪的共同经历中学出合用的算式。后人保留、撤掉、反用或从错误里提议新的区别。它在三次局部变化中依次找到了 40 个输入里的第 32、34、36 项。切点都是估计。最后一位只取来信与新证据，在 128 对从未用于选词的输入中分开了 115 对。超过了任何对每对输入都同答的办法所能达到的平均质量。

**这件事很少发生。** [第四组](../../../../empirical/synthetic/inquiry-inheritance/renewal/README.zh.md)128 对里，4 对在互斥的几种后续分别通过原定纠错和两次新发现、收入再付复核。另给这 128 对各一次新后续，1 对还做到两路回本、保持路再发现与交接。给同样四个入选起点各重走 32 次，达到后一项的次数为 2、14、8、0。起点没有增加。终点所剩的资源已经再次减少。

这套合成检验给定了主体、读数、正负测量、可用的算符和费用。它让程序的内容和再次开口的能力一起改变。[四次冻结及其后的续走](../../../../empirical/synthetic/inquiry-inheritance/README.zh.md)保留了所有失败，不能据此推出生命由物理规律自发形成，或自然语言已经发生。

[换成三结果测量](METERS.zh.md)以后，双方各看自己的完整读数都不能辨认共同关系。但[各自在输入中学到的稳定结构](../../../../empirical/synthetic/inquiry-inheritance/forms/README.zh.md)能使同样的共同证据更有用。这组另取起点，给定测量费和初始余额。

## 怎样认定新认识

| 要分开的解释 | 数学接点 | 撤掉一项会怎样 |
|---|---|---|
| 新列只是重复旧话，还是能解释预测所漏的部分 | [Residual](Residual.lean) 从旧列张成的空间扣除已能预测的分量。剩余方向 $v$ 非零，加入该列的最大训练降差为 $\langle r,v\rangle^2/\|v\|^2$。有穷候选取最优，另查编码、裁剪、购买及新资料上的风险 | 只查训练误差会选到不可交付的列。对真均值 $m,n$ 仍同答的任何预测，相对不押的平均改善至多 $((m+n)/2)^2$。独立读者必须在保留区实际分答并过界 |
| 两人各管自己的读数，怎样给共同读数定价 | [PairEcho](PairEcho.lean) 用[两次接触后的真实矩阵计算](../quantum-systems/late-read/LateRead.lean)。给定制备后两侧独立，轴上有符号均值为 $a,b$，同号率恰为 $(1+ab)/2$。平方损失之差可在均值上算 | 混掉共同来源后多出协方差项。横纵投影不对易，各用新制备。只看一侧也能做得好的任务不能充作共同贡献 |
| 知道问什么，能否同时解释回答 | [Inquiry](Inquiry.lean) 用[GeneralInquiry](../learned-review/GeneralInquiry.lean) 的共享方案，在给定有限菜单、步限和逐步有限的可能后继上合成且穷尽策略树，读数类型可无限。用归档的 EncounterEntry 实际复核 | 一路首问后停，六路续问。三格可复核、交接且还可再问，两格不行。只把绝对读数改成相对旧值的改变量，首问不变，必需类别从三类变七类 |
| 知道何时值得买，能否据此处置买到的证据 | [Recall](Recall.lean) 直接使用[《文》导出到 Lean 的同词判据](../../../../wen/bridges/ExactSummaryIffFibers.lean)。三模型先验下全套价格只需保留 $\lvert f\rvert$。要恢复读后判断，必须保留全部 $f(q)f(t)$，恰允许全局同时反号 | $x$ 和 $\lvert x\rvert$ 的每项价格相同。在 $+1$ 收到同一正号后，预测 $-1$ 处要分别报 $-32/75$ 与 $+32/75$。只传价格，等权混合时不能胜过不押 |

可执行的[实验来信](../../../../empirical/synthetic/inquiry-inheritance/WORDS.zh.md)是有上限的整数指令。另一个解释器逐条重算收到的内容。《文》用在上表的数学判据，实验程序没有经《文》编译。

## 一问、两问与交付幅度

[Worth](Worth.lean)给出有限先验下，一次有符号读数对另一目标在连续平方损失下的价值。设问的条件均值为 $a$，目标为 $b$，读数均值为 $\mu$。当 $|\mu|<1$ 时，价值为 $\operatorname{Cov}(a,b)^2/(1-\mu^2)$。确定的读数不增加价值。这里给定假设后，取证结果不能再改变目标的条件风险。

真正能交出去的答案会改变询价。把 $-f,0,f$ 三个模型等权混合，符号均值为模型值的 $4/5$，只准交 $-v,0,v$。[一问所得为零，满幅两问最多得 $7v^2/50$](TwoQuestions.lean)，还要扣费用。允许[半幅](HalfWord.lean)，单问免费时有正价值恰需 $v\ne0$ 且 $|u|>75/128$。这解释了[第三组实验](../../../../empirical/synthetic/inquiry-inheritance/questions/README.zh.md)为何会开启调查。它也记录了连续两次新发现仍为零。

[Evidence](Evidence.lean)把一次复核的三个提议置于同一证据预算下。条件公平符号、有限试验树、先预测再读，至少一个提议曾达到 10 的概率至多十分之一。看完再填，六次即可必过。不能把单次启动的上界当成许多代、许多人的共同保证。

## 收入何时真的变成了再学习的条件

1. [Stake](Stake.lean)按两户实账、整数格与半数取偶求最大安全档。[Funded](Funded.lean)直接调用 [PC1 的费用定理](../../../../empirical/synthetic/paid-concepts/Price.lean)。[从原账出具见证](check_funds.py)，逐步查四对在自主、强制照抄、没有使用收入时能否继续。前三段都能付清，只有自主且计收入才付得起 G。另取当次长路径，核两路分别恢复两户的入场数，以及保持路继续承担 H、I 的费用。
2. [Returns](Returns.lean)给出已发生的事可以改变下一笔下注时的上界。[实际输入表](../../../../empirical/synthetic/inquiry-inheritance/renewal/RETURN.zh.md)上三批收入的期望至多 271.06。按现行程序连续交两次新提议并走完至少要 364。按规定的条件均值重新抽符号，两次交新词且补回全额这件事的联合概率小于 4%。不把它解释成已经提出两次以后再回本的概率。
3. 改变工作量，才有另一种机会。[Feedback](Feedback.lean)在另有 256 行工作、收费 48、两户共留 96 和整数档下刻画预先固定整批行动仍有可能净赚的精确门槛 196.982421875。另一个构造从 188 开始，半批后再决定一次，不另收反馈费，任何结果至少余 106，一路可到 200。[Prefix](Prefix.lean)查实际另付费的逐行反馈法。平方根取整得到恰合八分之一风险约束的最大档。开工前保留的款在任意符号下都有，但总有一路亏掉开工费。
4. [交接账和决策时点](../../../../empirical/synthetic/inquiry-inheritance/feedback/README.zh.md#timing)由冻结方案 `99831f0415`、原账 `23146ddb4f` 与独立重放 `f5862c4b6d` 标定。每笔支出和入账要留两户。G 两路互斥，H、I 只从保持这路续走。每户复原、能付入场费、真有能力反驳、后来者有新发现，逐项查。1268346 的一次开工保住了 G 资格，却削弱了反用的实际效果。[再把决定交给出钱的人](../correction-handoff/README.zh.md#case)，可以逐户撤去垫款或补充证据。只比较两户中的最低余额，会放过其中一户尚未回本的情形。

## 旧的三结果测量，能否支持尚未提出的问题？

[三结果接线](Ternary.lean)另做一个数学检验。固定[原来用于排除端口 2 或 3 的装置](../quantum-systems/late-read/SelectiveRead.lean)，把它用于同一赤道制备族的任意输入。第三个结果原来表示暂时不能判定。对任意给定的有限先验和记录通道，给定源后另制备一份。设 $X,Y$ 为乘保留率后的两个条件坐标均值，三个结果的概率为

$$
((5+3X+4Y)/16,\quad (5+3X-4Y)/16,\quad 3(1-X)/8).
$$

因此 $X=1-8p_2/3$，$Y=2(p_0-p_1)$。由 [EchoPrediction.linear](../learned-review/EchoPrediction.lean) 给出任何后来有限结果测量的分布。对这一个装置的完整概率律保真，恰好足以使每个后续问题的[条件相对熵损失](../InformationGap.lean)为零。[原来的拆词算法](../learned-review/LearnedWords.lean)真的给出一条达到该条件的路径。有限记录，只有正概率记录要保真，拆词时用精确概率。这里没有说单次测量能知道它的分布。

反过来，先固定任一单个二值测量，再容许整个赤道作为制备，有一对相反的相位让这个测量给出相同分布。对等权两态的三项概率预报，任意据此解码的平均超额 Brier 损失至少为 $k^2/8$，按三项平方和计。保留率 $k=0$ 时一切制备同答。换着问两道不同的二值题也能取齐信息。固定仪器的限制不能套到任意编码、已知有限表上挑仪器或多份样品。前述 128 对使用的是两侧符号合成试验，未拿到这里的概率表。

[仪器按表选择、有限次读数的损失与双侧对齐的界](METERS.zh.md)把这里的完整分布问题推到有限次使用。

## 从哪里重放

在仓库根目录执行。先备好本仓锁定的 Lean、Mathlib 编译缓存和本地 `archive/v1-final`。若使用另一工作树已有的同版缓存，把 `formal` 换成该路径。接触证明只需建一次。已有可信的构建可替换 `$tmp/contact`，脚本会逐份对源码。

```sh
formal="$PWD/formal"
d=docs/design/direction-review
f=$d/inquiry-inheritance
tmp=$(mktemp -d)
bash "$f/InquiryCheck.sh"
python3 -B "$f/check_funds.py"
python3 -B "$d/contact-readout/check.py" --formal "$formal" --save "$tmp/contact"
python3 -B "$f/check_echo.py" --formal "$formal" --build "$tmp/contact"
python3 -B "$f/check_three.py" --formal "$formal" --build "$tmp/contact"
PYTHON=python3 bash empirical/synthetic/inquiry-inheritance/check.sh --audit
PYTHON=python3 bash empirical/synthetic/inquiry-inheritance/alignment/check.sh --audit
PYTHON=python3 bash empirical/synthetic/inquiry-inheritance/forms/check.sh --audit
```

首批 14 个模块共 197 项显式公开定理。后续增加 7 个模块 64 项。核对公理依赖，Inquiry 只许 `propext` 和 `Quot.sound`，其余至多再用 `Classical.choice`。另有按账生成的四个短见证和一个长见证。Lean 核验输入的整数序列与数学断言，文件解析、数值拟合、伪随机生成和独立解释器由[聚焦重放](../../../../empirical/synthetic/inquiry-inheritance/README.zh.md#check)覆盖。可另查《文》导出。

```sh
CARGO_BUILD_JOBS=1 CARGO_TARGET_DIR="$tmp/target" WEN_NATIVE_EXPORT_PATH="$tmp/native.lean" \
  cargo test --locked --offline --manifest-path wen/Cargo.toml -p daoli-wen-referee --test native_corpus_e2e
cmp "$tmp/native.lean" wen/bridges/export/NativeCorpus.lean
```

## 回看旧问题

- [旧成果索引](../CONTINUITY.zh.md)与[已拆开的三个词](../learned-review/WORDS.zh.md)给出来源。上述证明直接用到观察、归档的 EncounterEntry、拆词、量子接触、条件相对熵、PC1 与《文》判据。
- 还有两个决定检验方式的旧反例。用 `git show archive/v1-final:路径`，以下从 `experiments/integrated-correction/general-framework/generative-basis/lean/` 起找。`inquiry-root/CompositionalTransmission.lean` 有 `extra_funding_does_not_fix_transmitted_content`，`history/connected/pretraining/sources/PairedPlasticity.lean` 有 `consumed_closed_trace_cannot_restart`。本次分别撤掉来信和可再动用的收入。两条旧结果用来提出对照，没有作为本次结论的 Lean 前提。
