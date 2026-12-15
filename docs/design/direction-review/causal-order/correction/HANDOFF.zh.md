<a id="start"></a>
# 已经用过的输入，后来还能换吗？

一个输入已经进入过程并固定了一段历史，后来还能把尚未用到的同类输入换成别的值吗？上游完成补救与后续行动后，能否把结果转交给已读过旧输入的下游，又能否在下游停在某个保留状态时切入新律？这里承接[早先的换源之问](../formation/SOURCE-CHANGE.zh.md#now)与[主文](README.zh.md#start)，并衔接[同一过程内如何改变动作](RECEIPTS.zh.md#start)与[另一条研究线的交接](../../joint-redirection/WHEN-THE-OLD-PLAN-RETURNS.zh.md#who)。下文逐节区分固定旧史与重配整图、单值外传与过程回溯、以及带保留状态的耦合切换与释放条件之间的逻辑关系。

## 一、保留旧历史与已消费输入

把输入从旧值族 $X$ 换成新值 $w$，先要区分两件事。重配整图只问新输入下是否存在任一可行运行，允许改写早先节点。保留旧历史则先锁住一段不含未用公开输入的向下封闭前缀 $A$ 及其已记取值 $a$，即[固定旧历史](FixedPast.lean)的 `PendingInput` 与 `Continues`，再问凡在每个 $m \in X$ 下都能沿 $(A, a)$ 接续的良基开放图，在 $w$ 下是否仍能沿 $(A, a)$ 接续，即[换入后接续](AfterSwitch.lean)的 `Survives`。

对一般律 $R$ 与非空旧值族 $X$（取见证 $i$ 满足 $X\ i$），`Survives` 可归结到单张通用试验图 `Trial R X` 与其共同无输入前缀 `Agreed R X`。在[换入后接续](AfterSwitch.lean)的 `survives_iff` 中，`Survives R X w` 成立当且仅当 `Trial R X` 在 `Agreed R X` 上锁为坐标 $i$ 的取值后仍能以 $w$ 接续。必要性直接把 `Survives` 实例化到 `Trial R X`，借[固定旧历史](FixedPast.lean)的 `agreed_pending` 与 `trial_runs` 即得。充分性用 `past_maps` 把任意 $(D, A, a)$ 映入 `(Trial R X, Agreed R X)`，再拉回 $w$-运行。面对目标族 $Y$，`continue_each` 只需对每个 $w \in Y \setminus X$ 检验该单图条件（用到经典排中律），而在只需挑出一个输入时，`continue_some` 表明在某个旧值已能接续且 $X \subseteq Y$ 的前提下，直接沿用该旧值即可推出存在性，这既非必要条件，也未保证会用到任何新值。此类刻画只断言存在性，非计算也非学习，且 $A$ 外节点可随输入改变。

两问是否重合取决于确定性与前提范围。若 $R$ 满足 `Determinate`，在 $X$ 为单点且公开输入尚未进入已锁历史 $A$ 时，良基归纳唯一决定 $A$ 上的取值，[已消费输入](ConsumedInput.lean)的 `determinate_continues` 与 `determinate_switch` 由此证明 `Survives R (· = x) w` 等价于整图重标 `Relabels R x w`。若允许非确定律，两者可能分离，[改写旧事反例](ChangingThePast.lean)的 `refitting_not_enough` 在任意 $x \in X$ 且 $w \notin X$ 时给出反例，该律下所有开放图在 $w$ 下皆可行，却因逼迫改写已锁旧节点而使 `Survives R X w` 失败。

当旧输入 $x$ 已被用过，模型以 `pin R x` 为新基律区分两层端口，内层 `some none` 及其已影响闭前缀均可锁在 $A$ 中，外层 `none` 表示未来端口。[已消费输入](ConsumedInput.lean)定义 `AfterUse R x w` 为 `Survives (pin R x) (· = x) w`，并由 `after_use_trial` 与 `determinate_after_use` 给出单图充要条件及确定律下与 `Relabels (pin R x) x w` 的等价。

若要求换入对全体确定（含部分）接收律同时成立，即[已读输入分离](AlreadyRead.lean)的 `AllReceivers x w`，`all_receivers_iff` 证明其充要条件为 $x = w$。核心见证 `same_law_separates` 构造仅要求两路输入相等的部分确定律 `agree`，它对任意 $x, w$ 均满足 `Relabels`，却在汇合 `some none` 与 `none` 的三节点图上迫出 $x = w$。这一等式源于对全体确定（含部分）接收律的全称要求，若只固定某一个接收者，不可强行要求相等。

<a id="witness"></a>
## 二、承诺—补救族上的外传、过程察觉与末尾集合

在带锚的承诺—补救族（`Anchored B`，含互斥承诺 $a, b$ 即 `first`, `second`，证据 $q, s$ 即 `report`, `review`，补救 $r$ 即 `fixup T`，后续行动 $k$ 即 `job T`）上，转交一个值、逐步察觉过程与比较末尾集合是三个需要分开追问的问题。

先看单值外传。[外传兼容](Forwarding.lean)的 `Transferable` 在补救控制 `Backup` 之外，要求被补救接续的承诺输出与 $k$ 的输出满足 `AllReceivers`。在即时前驱匿名信号 $v$ 与外传映射 `send` 下，`Background.transferable_iff` 与 `Background.forwarding_iff` 证明汇点总线上存在实现 `Transferable` 的 `runOn` 控制器，当且仅当内部满足 `Adequate v` 且 $\mathrm{send}(v(b)) = \mathrm{send}(v(a))$。证明利用 $k$ 与 $a$ 同高为 $1$ 因而 $v(k) = v(a)$，再借 `all_receivers_iff` 化为等式。内部控制必须分开 $a, b$，故 `Background.raw_fails` 排除直接外传原始信号 $v$，而面向全体上述接收者的外传又必须合并 $a, b$。

再看过程察觉与末尾集合。[回溯辨认](Retrospect.lean)的 `Delivery.retrospect` 证明，当 $\mathrm{out}(b) = \mathrm{out}(a)$ 且 $\mathrm{out}(k) = \mathrm{out}(a)$ 时，两条交割记录的末尾匿名集合完全相等。但对于从分岔前状态 $y$ 起每步读取完整累积集合、且对同一集合的读取满足幂等律 $\mathrm{step}(\mathrm{step}(p, U), U) = \mathrm{step}(p, U)$ 的无时钟观察者，`Tells` 刻画的是存在一台这样的幂等机器能分开两条轨迹（并不保证每台幂等机器都能分开），其充要条件为 $\mathrm{out}(q)$、$\mathrm{out}(a)$、$\mathrm{out}(s)$ 两两不同。由于终集 $F$ 的重复读取被幂等律吸收，分辨依赖分岔后的中间快照，仅对这一对轨迹而言，一位内部状态记是否曾见过含 $a$ 类输出而无 $s$ 的档案即够。`Delivery.may_miss` 给出失效边界，只要两支分岔后的首次观察各自可能读到分岔前快照 $r(y)$，错过该中间快照就会坍缩为对同一终集 $F$ 的重复幂等读取，任何幂等观察者都无法保证分开。

[三值外传](ThreeOutputs.lean)将上述外传兼容与回溯辨认合为 `Reviewed`，`Background.reviewed_iff` 给出充要条件，而 `Background.conveys` 以三值字母表 `Output` 与投影 `convey` 配 `update5` 及 `operate B v`，证明三种匿名外传值具体可行。

<a id="live"></a>
## 三、到达保留状态后的单向耦合切换

前两节未处理下游已走到某个真实保留状态 $p$ 后的就地切换。[联立运行](JoinedRun.lean)构造不含全局 `gate` 神谕的单向耦合系统 `joined`，合并在线控制器 `(push, ask, start)`、上游呈现 $H$、路由记忆 `(V, step, initial)` 与下游系统 $L$。在入口满足 `Reader`、非受控事件自由放行 `free`、重复重放保持不变式 `RepeatsOn` 且初值满足 `fits D.root start` 时，`joined_sound`、`joined_reach_iff` 与 `joined_move` 证明其可达性与非自环本地步（$p \neq q$）与带 `gate` 的 `linked` 一致。

[联立切换](JoinedSwitch.lean)据此定义 `Switches`，经 `switches_iff` 归结到[余后切换](ResidualSwitch.lean)的 `CanResume`。在原根可迈出非自环步（`Productive L L.root`）且上游存在满足 `want` 的可达状态这两条假设下，`switch_test`（结合 `resume_criterion`）给出充要条件
$$\mathrm{Switches} \iff \mathrm{Visible}\ H\ \mathrm{gate}\ \mathrm{route}\ \mathrm{want} \land \mathrm{Preserves}\ L\ \mathrm{replace}.$$

其中开关规则 `permit` 可同时读取记忆 $v$ 与本地状态 $p$，整体开闭 $p$ 的全部本地转移。末端不可动状态（`¬ Productive L p`）可被彻底关闭，因而 `replace` 在末端不受约束。但对旧律下每个可达且可动的状态 $p$，`Preserves L replace` 要求 `replace` 精确保留其非自环后继集，即对一切 $q \neq p$ 有 $\mathrm{replace}(p, q) \iff L.\mathrm{step}(p, q)$。不能以第一步相同代替，因为一旦上游到达满足 `want` 的状态，旧律下所有可达 $p$ 都会在耦合运行中出现。此处保留状态 `L.root` 作为下游起点，旧律与换后共用状态空间 $U$，不比较自环，`Productive L p` 在构造中仅作为命题使用而未必算法可判定，存在量词也不代表自动学习，且模型不含下游反馈。

<a id="job"></a>
## 四、上游纠错后的下游释放与端口界限

将耦合切换接回带锚的承诺—补救系统，[纠错接续](FromCorrection.lean)的 `Background.installed_iff` 证明，对任意满足 `Meets` 的无 `gate` 上游控制器（允许外部随时重放已发公告），在下游起点可动且仅允许 $k$ 发生后释放时，`publish out` 之上存在 `Switches` 当且仅当 `out k` 与 `out a, out b, out q, out s` 全部不等且满足 `Preserves L replace`。

由此立得[纠错接续](FromCorrection.lean)的 `Background.no_plain`，对任意按即时前驱取值集合更新的信号赋值 $v$ 与映射 `send`，因 $k$ 与 $a$ 同高为 $1$ 而取值相同，`publish (fun e => send (v e))` 无法实现该切换。

引入真实的多端口区分是打破此限的一种充分办法（而非唯一或必要途径）。[端口计数](WireCount.lean)以 `Multiple H e` 表示 $e$ 至少有两个不同直接物理输入，并用 `wireFlag`（对应的位计算见 `flagBit` 与 `flagBit_eq`，此处不作硬件实现承诺）在信号为 `.low` 时附带这一位。`Background.multiple_job`、`Background.single_first` 与 `Background.flag` 证明 `wireFlag` 在 $k$ 处为真、在 $a, b$ 处为假，从而将 $k$ 与 $a, b$ 分开。[纠错接续](FromCorrection.lean)的 `Background.with_ports` 由此表明，在汇点外发[无标号流](IntrinsicStream.lean)的 `terminal`（由 `convey` 与 `wireFlag` 组成，并在 `terminal_rename` 与 `recovered` 下跨呈现不变）之上，`Switches` 恰好等价于 `Preserves L replace`。这一位依赖物理输入端口的真实区分，不能伪装成在同一输入值集合上的计算。

对照外传通道关闭重放（`dup = False`）的情形。这里考察[两次回执](TwoReceipts.lean)的 `Background.counts`，它对带锚背景、五值信号和起点可动的下游，固定上游门控 `operate B v`，经由 `count_once` 证明，在原本三种外传值 `convey` 下，用三态计数 `Tally` 收到两次 `.receipt` 已足以判定 $k$ 发生。这项计数只针对外传通道。若外传允许重送，同一个承诺的回执就可能被计两次。上述构造未证最优。无论端口位还是计数，这些条件刻画的都是交接时预装的释放规则与物理前提，所有锚定例证均严格限于各自规定前提，不可误解为系统自生能力。
