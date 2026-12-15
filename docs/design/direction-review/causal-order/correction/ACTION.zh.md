<a id="start"></a>
# 一件事已经做了，后来还能改什么？

一个决定落定之后，更完整的线索才到达现场，已发生的事无法从因果记录里抹去，此时还能改变什么？要回答这个原问，先把一般结构说清，再落到具体竞态与边界。本文承接[本线主文](README.zh.md#start)，关于读数滞后的讨论见[延迟](TIMING.zh.md#start)，有限信号落地执行见[实际收信与行动](RECEIPTS.zh.md#start)，来源更替与旧事实辨认见[旧事实与换源](HANDOFF.zh.md#start)。

## 一、响应控制与匿名局部反馈

如果一条规则从一开始就筛掉某个动作，它确实可以一直避免风险，但这种做法只证明了事前防范，无法证明动作选择真的受反证触发。要在因果演化中刻画响应，[响应控制](ReactiveControl.lean)把物理可能、外部目的与当下许可拆开。$H$ 描述哪些单步事件在物理上可用，委托 $K$（`Mandate`）给出目的与权限边界，其中 `K.free` 是外部列为不可阻拦的步，`K.optional` 是可能永远不来的外部事件且满足 `K.optional` 蕴含 `K.free`，`need` 标出当前需要处置的状态，`allow` 规定容许的单步转移，而门控 `gated` 用放行谓词 `gate` 筛选全部物理可用步。

一条放行规则满足 `Reacts`，包含安全与进展两项要求。`Reacts` 本身只要求安全与进展，放行 `K.free` 步靠 `Reads`、`Feedback` 或另立条件保证。安全指从根可达的每一步放行转移都满足 `K.allow`。进展一方面排除需动前缀上没有任何非可选容许步的死锁，另一方面要求从任意可达前缀出发（即便此前已经离开过 `K.need`），只要不再依赖任何 `K.optional` 外来变化，每一条由剩余非可选容许步组成的演进都在有限步内抵达 $\neg K.\mathrm{need}$。这种进展由良基下降关系 `reactLt` 刻画（见 `reactive_iff`），保证的是每个需动前缀都有有限步终止，并没有设下统一的全局时限。

在[局部反馈](LocalFeedback.lean)里，匿名局部读数 `observation I C` 把每个待决步骤 $(x, e)$ 映成一对信息，第一项是 $e$ 自身沿因果信息流 $I$ 算出的固定匿名消息 `I.view e`，第二项是当前状态 $x$ 下沿可见通道 $C$ 已存且对 $e$ 可见的旁信通告集合 `notice`。`feedback_iff` 与 `feedback_viable_iff` 证明，两个待控（非自由）提议只要给出相同匿名读数，规则就必须作出相同决定。对待控（非自由）事件 $e$，单步事件 $q$ 能使存在某条反馈规则在 $x$ 放行 $e$ 而在后继状态 $y$ 禁止 $e$，当且仅当 $q$ 沿 $C$ 向 $e$ 递送了一条此前未曾出现的 `Fresh` 信号（见 `atomic_difference`、`switch_requires` 与 `can_switch_iff`），这仅断言存在这样一条反馈规则，并未保证当前规则必定翻转、$e$ 在两处物理可用或该规则满足 `Reacts`。当观测存在不确定性时，稳健性 `Robust` 量化所有在每个 $(x, e)$ 上满足 $R(x, e, p(x, e))$ 的固定映射 $p$（允许各 $(x, e)$ 独立取值），要求同一条读数规则对每个这样的 $p$ 都满足 `Reacts`，这只是模型量化方式，并未证明真实通道在各处彼此独立。

<a id="coverage"></a>
## 二、事后照料与覆盖判据

在[事后照料](Aftercare.lean)中，一个控制规则同时管辖承诺类 `act` 与补救类 `repair`，其余事件一律自由且可选。承诺在做出时须满足 `good`，但随后续事件推进，原先合意的承诺后来可能失效。若状态 $x$ 里已经发生的每一条承诺 $d \in \mathrm{act}$ 都满足 `good x d` 或 `fixed x d`，则称 $x$ 已结清（`Settled`）。`aftercare` 委托规定，承诺只许在当下 `good` 时放行，补救只许在 $\neg \mathrm{Settled}$ 时放行以防提前施救，只要现场存在合意承诺可做或留有未结清的旧债，状态就处于 `need`。

当承诺与补救各自互斥（每条历史里两类事件最多各发生一次）且两类互不相交时，[服务窗口](ServiceWindow.lean)给出了封闭的覆盖条件。先界定未曾施救的前置状态 `Prior`，它要求尚未发生 `repair`，并且已经见过的任何承诺都经由满足 `good` 且被选入关系 `pick` 的一步进入。再界定局部安全 `SafeHere`，在 $(x, d)$ 处，若 $d$ 属 `act` 则须满足 `good x d` 与 `pick x d`，若 $d$ 属 `repair` 则须满足 $\neg \mathrm{Settled}$ 且从该步之后任意物理可达的后续状态 $z$ 都保持 `Settled`。

最后一次补救之所以必须使后续全部结清，是因为 $\neg \mathrm{Settled}$ 说明历史里已有一次承诺（`has_commitment`），一旦唯一的补救机会也用掉，此后便再无任何 `act` 或 `repair` 可选（`no_more_choices`），剩下所有物理延续都由自由事件组成且全部可达（`after_reachable`）。倘若某个后续状态重新失结，现场便再没有能推进的非可选步，进展必然破裂。

在此基础上，若每个能从 `Prior` 状态发出读数 $o$ 的可用 `act` 或 `repair` 提议都满足 `SafeHere`，则称读数 $o$ 为 `Acceptable`。若每个需动 `Prior` 状态 $x$ 都存在一个可用提议 $d$，使得所有满足 $R(x, d, o)$ 的读数 $o$ 皆 `Acceptable`，则称系统满足 `Coverage`。

[覆盖判据](ServiceCriterion.lean)的 `aftercare_iff` 证明，在 $R$ 满足全定义（$\forall x\, e,\, \exists o,\, R(x, e, o)$）的前提下，稳健规则存在当且仅当存在某个关系 `pick` 使 `Coverage` 成立。关系 `pick` 标明规则容许进入哪些承诺。当某处存在多个 `good` 选项时，规则只需择一进入，不必把所有曾合适的分支都算进必须兜底的历史。一旦每个状态至多只有一个 `good` 选项，对任意放行全部自由步的响应规则，`aftercare_at_offer` 证明在尚未动用补救的可达状态上，任何可用承诺都满足 `gate` 当且仅当 `good`，`pick` 随之消去（同样在 $R$ 全定义下得 `aftercare_unique_iff`），落到确定性局部读数 `Snap I C` 上即得 `joint_coverage_iff`。

对唯一合意情形下的覆盖判据取反，[物理或隐蔽失败](PhysicalOrHidden.lean)的 `failure_iff` 把无解归结为两类可核查见证之一，至少存在一个需动 `Prior` 状态满足 `NoRemedy` 或 `AmbiguousOffers`。前者是物理无解，状态未结清且每个可用补救之后仍存在未结清延续。后者是信息混淆，现场确有安全提议，但每个安全提议都至少存在一个可能读数，与某处 `Prior` 状态的不安全提议撞号。在同一个状态上两者互斥（`NoRemedy.not_ambiguous`），但从全局看，不同状态完全可以分别因不同原因失败。

<a id="least"></a>
## 三、读数压缩与必要区分

沿用唯一合意假设，[可用读数](UsableReadings.lean)的 `rule_iff`、`aftercare_compression_iff` 与 `joint_compression_iff` 把 `aftercare` 与 `Joint` 局部反馈的读数规则，等价化约到[必要区分](Indispensable.lean)的选择框架 `Choices` 上。对原始提议读数空间 $O$ 做压缩映射 $\mathrm{obs} \colon O \to V$，压缩后仍能支撑稳健规则，当且仅当 $\mathrm{obs}$ 满足 `enough`。

哪些原始读数之间的区别绝对不能抹平？`clean`（即 `Acceptable`）是读数性质，一个可用提议只有当其全部容许读数均清白时才进入 `required` 的全称范围。在 `P.serves P.clean`（清白读数足以服务全部需动状态）的前提下，`P.required_iff` 表明每条合法规则都必须放行 $o$（`required`），当且仅当存在某个需动状态，使其所有全部容许读数均清白的可用提议都有可能发出 $o$。同样在 `P.serves P.clean` 前提下，`apart_iff` 证明两个读数 $o$ 与 $p$ 必须被所有足够压缩保持分开（`apart`），当且仅当其中一个是 `required` 而另一个不满足 `clean`。注意不满足 `clean` 的读数本身也可能与某些好提议的读数重叠，只要它在某处 `Prior` 状态下可能来自不安全提议，就必须与必选读数隔开。

由此进一步追问是否存在最粗的足够划分。[最粗观测](LeastObservation.lean)的 `least_iff` 表明，在全发射前提下，最粗足够压缩 `hasLeast` 存在当且仅当 `clean` 能服务所有需动状态，且满足以下三种退化情形之一，即没有任何状态需要处置，或所有实际出现的读数全都清白，或所有实际出现的清白读数全都是 `required`。

只要存在需动状态、存在实际出现的不清白读数，又存在实际出现但清白且非必选的第三类读数 $o$，最粗压缩就不存在。道理很直接，这类清白而可省的读数既可以安全地并入放行一侧，也可以安全地并入拒绝一侧。若存在最粗压缩，它必须同时粗于这两种合法压缩，结果被迫把 $o$ 与两侧全部粘在一起，最终让不清白读数混入放行集合。同时应当看清，即便在退化情形下仅凭一位许可标志 `flag` 就够做提议时刻的数学压缩，这也只刻画了动作提出时已有原始读数的分类，并没有算出动作提出之前所需的在线记忆或因果布线。

<a id="race"></a>
## 四、竞态、不可逆承诺与事后补救

将上述一般结构落到一个具体情形，设有两个可交换的外部信号 $q$ 与 $s$，以及两个互斥承诺 $a \ne b$，目标是在且仅在 $q$ 已到而 $s$ 未到（`disputed H q s`）时选 $b$，其余时刻选 $a$。在满足 `OpenPair` 等前提时，[撤回与恢复](WithdrawAndRestore.lean)的 `Follows.turn` 指出，沿 $q$ 先 $s$ 后一路推演，待决授权必经历 $a \to b \to a$ 的撤回与恢复（`Turn`），而沿 $s$ 先 $q$ 后授权始终留在 $a$。在匿名局部反馈下，`Turn.needs` 要求 $q$ 与 $s$ 分别递送 `Fresh` 信号，`Turn.distinct` 要求两者拥有不同视图（故等因果高度下 `allEarlier` 必然失败，见 `merged_impossible`）。

如果系统在 $q$ 到来后、$s$ 到来前的反转窗口里已经执行了 $b$，随后 $s$ 才抵达，由于 $a$ 与 $b$ 互斥，后来便再也不能改选 $a$，旧证据 $q, s$ 与承诺 $b$ 都留在因果记录里，而 $b$ 按当下条件已不再合意。[补救路径](CorrectionPath.lean)的 `Joint.corrected`（配合 `corrected_iff`）把这段过早承诺竞态与事后补救接在同一条历史和同一个 `Joint` 控制器下。`Joint.corrected` 本身不要求补救互斥，只需承诺互斥、$a \ne b$、`OpenPair`、承诺与补救分离，以及 `clear`（存在未动用补救且两信号俱全的待选状态）和 `unpaid`（未补救前同时见到 $b$ 与 $s$ 时 $\neg \mathrm{fixed}$）。落到具体覆盖判据[覆盖判据](ServiceCriterion.lean)的 `corrected_coverage_iff` 时，才额外需要补救互斥。最终到达的补救后状态 $t$ 满足 `fixed t b`，同时 $b$ 与 $s$ 仍在记录中、$a$ 依然永久排除，补救没有抹去旧事，但仅凭 `Joint.corrected` 本身只能断言 $t$ 处满足 `fixed t b`，不能直接断言此后一切延拓永久保持 `fixed`。触发修复第一步 $d$ 的原因，要么是 $s$ 到 $d$ 的直接因果边，要么是 $s$ 沿 $C$ 向原本已物理可用但被关闭的 $d$ 送来了一条 `Fresh` 信号。

对于 $a \to b \to a$ 的授权反转，[机会反转](OpportunityTurn.lean)给出进一步的因果约束。`Turn.not_one` 表明，这一反转无法用 $a$ 之后任意单一序凸性质（例如某个固定事件的可用性）来解释。若把对 $a$ 的放行解释为 $a$ 之后某类事件 $K$ 里至少有一个可用，`Turn.substitute` 迫使 $K$ 内部发生真替换 $k \ne f$，原先可用的 $k$ 在 $q$ 后丧失，另一个不同的 $f$ 在 $s$ 后借由直接因果边 $(s, f)$ 新近解锁。

至于能否在原控制规则不变的前提下给 `fixed` 附加一项事件级验收条件 $Q$，[暴露选择](ExposedChoice.lean)的 `strengthen_iff` 与[承诺风险](CommitmentRisk.lean)的 `exposed_iff`、`joint_stronger_iff` 给出精确等价。在承诺与补救各自互斥、唯一合意，且满足 `NoRelabel`（补救步不会把旧承诺重新标回 `good`）时，同一 `Joint` 控制器满足 `fixed ∧ Q` 当且仅当它满足原 `fixed` 且 $Q$ 对所有落入 `Risk`（按原稳态约束可能在某 `Prior` 状态变坏）的承诺都成立。

这里必须强调，`fixed` 始终是外部给定的目的判据，数学定理不会替人生成或证明目的本身的恰当性，它仍须独立检验。在[实测开放](MeasuredOpening.lean)的参数族 `Background T` 中，`fixed` 被具体化为[重开可达](ReopenAccess.lean)定义的 `access`（即后续步骤 `job T` 已发生或当前物理可用）。`Background.delivery` 与 `Background.opens_job` 证明，过早承诺后 `job T` 原本关闭，放行补救步 `fixup T` 后存在延拓使 `job T` 开放并被放行执行，但并未断言此后每条延拓都必执行 `job T`。`Background.not_by_itself` 证明单从根状态孤立执行 `fixup T` 并不能打开 `job T`，因为 `job T` 还依赖背景先驱（`Background.finite_run` 给出有限信号实现）。同一参数族上的消融结果见[机制边界](MechanismLimits.lean)的 `Background.no_earlier`、`Background.no_shared`、`Background.no_stale` 与 `Delivery.not_from_availability`。本节各定理所依赖的前提彼此不同（例如 `Joint.corrected` 无需补救互斥，覆盖判据与风险加强则依赖补救互斥与唯一合意），不能将全节前提笼统等同，也不可当作通用模板向各自前提之外外推。
