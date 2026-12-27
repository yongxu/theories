# 部件索引

由 `components.json` 与图谱生成，勿手改。每个对应落在字的某个义项上，不落在拆下来的部件上。

## 辶

收基本汉字区与扩展 A 区里带走之的 260 字，部首字辵、辶自身不计。更生僻的扩展区尚未拆。

走之给的是「在路上」。去掉它，余下的多半只是声旁，读不出这个字问的是路上的哪一件事，所以对应都记在义项上。

共 260 字：37 个是异体或繁体，其余 223 字里 42 字有对应。

### 有对应

| 字 | 余下 | 义项 | 契合 | Lean 声明 | 说明 |
|---|---|---|---|---|---|
| 巡 | 巛 | `巡@xún@H1` | `partial_facet` | `Core.Communication.TwoSpeedCompression.auditWindowExistsIff` | 既来得及又比步步细查省的巡查间隔存在，当且仅当核对代价小于期限内能省下的总和。 |
| 边 | 力 | `边@biān@H4` | `partial_facet` | `Core.Kernel.Observation.WriteGraph` | 图由边给定：甲能不能直接写到乙。边境的边不在内。 |
| 达 | 大 | `达@dá@H4` | `exact_primitive` | `Core.Kernel.Unfolding.Reach` | 定义相同：存在一串动作，从此处走到彼处。只管这个方向，不管回得来。 |
| 迁 | 千 | `迁@qiān@H4` | `partial_facet` | `Core.Communication.SerialStream.migratePreservesSafetyAndNoSilentDischarge` | 新阶段的每一步都落在旧阶段的某一步上，又没有悄悄销账，则旧阶段守得住的，迁过去仍守得住，没销的账也仍未销。 |
| 迁 | 千 | `迁@qiān@H4` | `partial_facet` | 仅到 D-CORE-010 | 状态跨宿主迁移须通过交接可达前像覆盖检验。 |
| 迄 | 乞 | `迄@qì@H1` | `partial_facet` | `Core.Kernel.FiniteLog.splitRefutesExactCert` | 两条经历到此刻为止记录相同，却一条安全一条不安全：只凭迄今的记录，就没有恰好判得准的办法。 |
| 过 | 寸 | `过@guò@H1#1` | `partial_facet` | `Core.Kernel.Unfolding.traceAppendIff` | 走完前后两段，恰是中途经过某一处：前段走到那里，后段从那里接着走。 |
| 过 | 寸 | `过@guò@H1#2` | `partial_facet` | `Analysis.Dynamics.DescentAndInvariance.overshootInstabilityWall` | 步子大过限度，离目标的距离就每步按同一倍数变大，直到无穷。只对从一处出发的一维二次目标证了。 |
| 运 | 云 | `运@yùn@H4` | `partial_facet` | `Core.Structure.CoveringAndGluing.StepMachine.runFuel` | 按给定的步数逐步执行，步数用完还没停就没有结果。 |
| 近 | 斤 | `近@jìn@H4` | `partial_facet` | 仅到 D-CORE-078 | 过去光锥局读(ConeLocalReadout)只依赖因果邻域。 |
| 返 | 反 | `返@fǎn@H1` | `counter_regime` | `Core.Communication.SerialStream.absorbingCutBlocksReturn` | 进了只进不出的状态，就没有路返回。 |
| 返 | 反 | `返@fǎn@H4` | `partial_facet` | 仅到 D-CORE-006 | 自适应对话树探索中的回溯与状态返回。 |
| 还 | 不 | `还@huán@H1` | `partial_facet` | `Core.SelfKeeping.SelfKeeping.lateReturn` | 前提是原来那一套做不出自己以外的东西。拿走一件，剩下的当时做不出它，后来它却又在了：要么途中做出了一样原来既没有也做不出的东西，要么重新做出它的那一刻，剩下的里头又少了别的。 |
| 还 | 不 | `还@huán@H4` | `partial_facet` | 仅到 D-CORE-019 | 乘积域局部依赖中「回到参考点」以检出单点变更敏感度。 |
| 进 | 井 | `进@jìn@H4` | `partial_facet` | 仅到 D-CORE-001 | 动作带标单步前推。 |
| 远 | 元 | `远@yuǎn@H4` | `partial_facet` | 仅到 D-CORE-078 | 光锥外远距突变不影响局域读出。 |
| 违 | 韦 | `违@wéi@H4` | `counter_regime` | 仅到 D-ALN-044 | singleSeamFailureBreaksGlobalKernel：任一单缝失守即破全局核。 |
| 违 | 韦 | `违@wéi@H4` | `counter_regime` | 仅到 D-ANAL-029 | 一次性偏离（one-shot deviation）破除均衡稳态。 |
| 连 | 车 | `连@lián@H4` | `partial_facet` | `Core.Kernel.Unfolding.traceAppendIff`<br>`Core.Kernel.Unfolding.Reach.trans` | 前一段走到某处，后一段从那处接着走，合起来恰是一整段路。 |
| 迟 | 尺 | `迟@chí@H1` | `partial_facet` | `Core.Dissipation.Deadlines.NoReturnAt.recoverableIff` | 到了不可挽回的那一刻才动手，就来不及了，与「逮」是同一条定理的两面。 |
| 迟 | 尺 | `迟@chí@H4` | `counter_regime` | 仅到 D-XMOD-004 | 时间滞后可能破坏收缩管与上界包络的实时守卫条件。 |
| 迭 | 失 | `迭@dié@H4` | `partial_facet` | `Core.Dissipation.QuasiMetric.iterMap` | 把同一个自映射施行 n 次。轮流换人做的「更迭」不在内。 |
| 述 | 术 | `述@shù@H4` | `structural_analogy` | 仅到 D-CORE-058 | formatPillarIndex 属编译期四柱元标签表述基础设施。 |
| 迷 | 米 | `迷@mí@H1` | `partial_facet` | `Core.Kernel.Observation.FiberSplit` | 两处读数相同，要紧处却不同。这是我们取的读法：定义讲的是分不清，不讲心里困惑。 |
| 迹 | 亦 | `迹@jì@H4` | `exact_primitive` | `Core.Kernel.Unfolding.Trace` | 对应执行迹 `Dao.Core.Kernel.Unfolding.Trace`。 |
| 迹 | 亦 | `迹@jì@H4` | `exact_primitive` | `Core.Kernel.FiniteLog.streamPrefix` | 有限前缀：从起头到此刻的读数，依次列出。 |
| 追 | 𠂤 | `追@zhuī@H4` | `partial_facet` | `Analysis.Dynamics.FeedbackWeight.tracksIff` | 不论从哪里起步、信号怎样趋于一处，两方都越来越近那一处，当且仅当信号的权重累加到无穷。两方互相的权重固定，信号的权重可以逐时不同。 |
| 退 | 艮 | `退@tuì@H4` | `partial_facet` | 仅到 D-ALN-015 | recoveryExists 保障经到期机制存在的撤销恢复路径。 |
| 退 | 艮 | `退@tuì@H4` | `partial_facet` | `Core.Communication.SerialStream.pushPopRollbackExact` | 先存一份再往里走，不论走了多少步，退出来恰是原样。退的是记录，不是外面的世界。 |
| 逃 | 兆 | `逃@táo@H1` | `partial_facet` | `Core.Structure.OpenCarrierDynamics.NoEscape` | 定义写的是反面：没有一步从里面走到外面。逃就是它不成立。 |
| 逆 | 屰 | `逆@nì@H4` | `partial_facet` | 仅到 D-CORE-012 | 离样本对合壁与不可逆混沌禁商墙。 |
| 逆 | 屰 | `逆@nì@H4` | `counter_regime` | `Core.Structure.GroupFactorization.nonInjectiveNoLeftInverse` | 并掉了分别的映射，没有逆能把每一个都还原。 |
| 选 | 先 | `选@xuǎn@H1` | `partial_facet` | `Core.Kernel.OneOperator.chooseOp` | 一个动作，对读数相同的每一处都行得通。看不见的分别，选的时候用不上。 |
| 透 | 秀 | `透@tòu@H4` | `counter_regime` | `Core.Kernel.Observation.airgapCutPreservesExternalPassthrough` | 有这道切面，策略一侧的写入就到不了锚点。定理名里虽有 Passthrough，证的只是挡得住，没有证正当的能透过去。 |
| 透 | 秀 | `透@tòu@H4` | `structural_analogy` | 仅到 D-CORE-078 | 外透无串扰切面类比类空对易与局读保全。 |
| 逐 | 豕 | `逐@zhú@H4` | `partial_facet` | `Core.Kernel.Unfolding.localExactIffTraceExact` | 处处每一步都对得上，当且仅当处处每一段路都对得上。 |
| 递 | 弟 | `递@dì@H4` | `partial_facet` | 仅到 D-CORE-010 | 多跳中继递传是交接原语之串行复合。 |
| 递 | 弟 | `递@dì@H4` | `partial_facet` | 仅到 D-CORE-084 | 归纳递推对应 `initialImpliesLfpGenerated` 与 `lfpGenSepImpliesUniqueRelRec`。 |
| 通 | 甬 | `通@tōng@H1#1` | `partial_facet` | `Core.Kernel.Unfolding.Reach` | 走得过去这一半。汉语说「通」常兼指来去都行，回来的一半要另证。 |
| 通 | 甬 | `通@tōng@H2` | `wall_marker` | 仅到 D-CORE-052 | 警示：神通全知（U）越过有限观测墙 W1。 |
| 通 | 甬 | `通@tōng@H4` | `partial_facet` | 仅到 D-ALN-011 | ChannelBridge 为受守卫通道桥接。 |
| 通 | 甬 | `通@tōng@H4` | `partial_facet` | 仅到 D-CORE-047 | BackwardSim / ForwardTransport 建立跨模型双向通路。 |
| 通 | 甬 | `通@tōng@H4` | `partial_facet` | 仅到 D-LRN-008 | 残差总线提供信号直通通道。 |
| 逝 | 折 | `逝@shì@H1` | `partial_facet` | `Core.SelfKeeping.SelfKeeping.neverBack` | 失去的那些，若凭剩下的当下一件也做不出，就再也不会回来。前提是多一样只会有帮助，原来那一套又做不出自己以外的东西。 |
| 速 | 束 | `速@sù@H4` | `partial_facet` | `Core.Communication.TwoSpeedCompression.twoSpeedBeatsPureSlowIff` | 走捷径更省，当且仅当核对一次的代价小于一路省下的总和。 |
| 造 | 告 | `造@zào@H1` | `partial_facet` | `Core.SelfKeeping.MutualMaking.Makes` | 算上取用之后仍有净增，或做出能留到下一轮的部件，才算造。自己取了又还的不算。 |
| 逮 | 隶 | `逮@dài@H1` | `partial_facet` | `Core.Dissipation.Deadlines.NoReturnAt.recoverableIff` | 来得及，当且仅当现在还早于不可挽回的那一刻。前提是确有这样一刻。 |
| 逸 | 兔 | `逸@yì@H1` | `partial_facet` | `Core.Dissipation.StorageEscape.boundedStorageEscape` | 守线之内储量有上限，而每走一段至少又涨一截，涨到下界超过上限时，途中必有一处已经越线。 |
| 逸 | 兔 | `逸@yì@H4` | `partial_facet` | 仅到 D-ALN-012 | landedShockHorizon 揭示纠偏前冲击已落地逃逸。 |
| 逸 | 兔 | `逸@yì@H4` | `partial_facet` | 仅到 D-ANAL-002 | 几何增量逃逸刻画定量发散逃逸。 |
| 逸 | 兔 | `逸@yì@H4` | `partial_facet` | 仅到 D-CORE-043 | LosableUnit 揭示整体检查看不见之盲隙失落。 |
| 逾 | 俞 | `逾@yú@H1` | `partial_facet` | `Core.Dissipation.OrderedScale.OrderedScale` | 这里只定义了「不逾」，没有定义「逾」，也不保证两量可比。所以「不逾」不成立，未必就是反过来的大小。 |
| 逾 | 俞 | `逾@yú@H4` | `partial_facet` | 仅到 D-ALN-027 | goldenFiftyOneSlotOverflow 刻画切面位掩码槽位越界溢出边界。 |
| 遇 | 禺 | `遇@yù@H1` | `partial_facet` | `Core.Structure.GaugeAndCompositionalAtlas.axisEncountersCoverProduct` | 两个因素各在某一次里遇见过，合起来的那一对就查得到，不必亲自遇过。前提是两个因素分开记。 |
| 遍 | 扁 | `遍@biàn@H1` | `partial_facet` | `Core.SelfKeeping.GoingOn.Doing.lateRound` | 有限几件事若每件都一再有人做，则任意晚处总有一轮把它们全做到，而且走完不比开头少。前提是历史无尽，且一路下去总有后来的状态不少于先前某个。 |
| 遏 | 曷 | `遏@è@H1` | `partial_facet` | `Core.SelfKeeping.MutualMaking.cutOffStops` | 一类事若靠自己这一边续不下去，另一边又不再供给，它就不会一直做下去。 |
| 道 | 首 | `道@dào@H3` | `wall_marker` | 仅到 D-CORE-052 | 宋明道学「道体」(S3)跨层包袱过重，显式隔离不作S1原语。 |
| 遗 | 贵 | `遗@yí@H1` | `partial_facet` | `Core.Structure.GroupFactorization.nonInjectiveNoLeftInverse` | 两样并成一样之后，没有还原的办法。只是没带上、别处还留着的，不在内。 |
| 遡 | 朔 | `遡@sù@H4` | `partial_facet` | `Core.Structure.DynamicWriteGraph.upstreamCone` | 逆着写入的方向往上找，它自己和凡能写到它的都在内。这是定义。 |
| 遮 | 庶 | `遮@zhē@H1` | `partial_facet` | `Core.Number.ScaleObstructions.netBalanceHidesIntermediateFloorBreach` | 有这样的例子：两条路首尾和净变化都一样，一条中途跌破了底线，只看这几样就看不出来。 |
| 遮 | 庶 | `遮@zhē@H4` | `counter_regime` | 仅到 D-ALN-003 | 未报写入遮蔽底层状态变化，使投影报告失真。 |
| 遮 | 庶 | `遮@zhē@H4` | `partial_facet` | 仅到 D-CORE-021 | 截断动态回边或遮蔽上游锥路径（`upstreamCut`）。 |
| 遮 | 庶 | `遮@zhē@H4` | `partial_facet` | `Core.Kernel.Observation.airgapCutPreservesExternalPassthrough` | 有这道切面，策略一侧的写入就到不了锚点。 |
| 避 | 辟 | `避@bì@H1` | `partial_facet` | `Alignment.Theory.CompatCore.Viable` | 一直有某个动作，不论结果如何都还在底线之内。若只求有一个结果碰巧没事，那是另一条更弱的定义（Avoidable）。 |

### 字与字之间，由定理分开或接起

| 从 | 到 | 关系 | Lean 声明 | 说明 |
|---|---|---|---|---|
| `退@tuì@H4` | `返@fǎn@H1` | `near_synonym_diff` | `Core.Communication.SerialStream.irrevCutEscapesRollback` | 记录可以退回原样，进了只进不出的状态却回不来：退得了，未必返得了。 |
| `逝@shì@H1` | `还@huán@H1` | `tension_axis` | `Core.SelfKeeping.SelfKeeping.neverBack`<br>`Core.SelfKeeping.SelfKeeping.lateReturn` | 失去的若当下一件也补不出，就不再回来。真回来了，途中必另有变故。 |
| `遗@yí@H1` | `还@huán@H4` | `tension_axis` | `Core.Structure.GroupFactorization.nonInjectiveNoLeftInverse` | 并掉了分别，就没有办法一一还原。 |
| `遡@sù@H4` | `脉@mài@H4` | `near_synonym_diff` | `Core.Structure.DynamicWriteGraph.upstreamCone` | 「脉」是上游的脉络，「遡」是逆着它往上找。 |
| `追@zhuī@H4` | `及@jí@H1` | `tension_axis` | `Analysis.Dynamics.FeedbackWeight.tracksIff` | 定理只说越来越近，不说到了。追与及之间还差这一步。 |
| `逐@zhú@H4` | `迹@jì@H4` | `causal_chain` | `Core.Kernel.Unfolding.localExactIffTraceExact` | 处处每一步对得上，恰是处处每一段迹都对得上。 |
| `选@xuǎn@H1` | `迷@mí@H1` | `tension_axis` | `Core.Kernel.OneOperator.chooseOp` | 这样定义的「选」，读数相同处用同一个动作，所以分不清的地方也就选不开。 |
| `速@sù@H4` | `巡@xún@H1` | `tension_axis` | `Core.Communication.TwoSpeedCompression.shortDeadlineForcesPureSlow` | 期限太短，就没有既来得及又更省的巡查间隔。 |
| `过@guò@H1#1` | `迹@jì@H4` | `causal_chain` | `Core.Kernel.Unfolding.traceAppendIff` | 一条迹由前后两段接成，恰是中途经过了接头那一处。 |
| `边@biān@H4` | `连@lián@H4` | `causal_chain` | `Core.Structure.OrderAndCycles.EdgeReach` | 一条条边首尾相接，才连成路。 |
| `造@zào@H1` | `遏@è@H1` | `causal_chain` | `Core.SelfKeeping.MutualMaking.cutOffStops` | 一边从某时起不再有所造，另一边那类独自续不下去的事就不会一直做下去。 |
| `逮@dài@H1` | `迟@chí@H1` | `dual_of` | `Core.Dissipation.Deadlines.NoReturnAt.recoverableIff` | 同一刻为界：之前来得及，到了就迟了。 |
| `迄@qì@H1` | `迹@jì@H4` | `causal_chain` | `Core.Kernel.FiniteLog.splitRefutesExactCert` | 迄今的迹相同、安危不同的两条，凭迹判不准。 |

### 想过，没有给对应

- 迎（卬）：相近的一条讲只等警报再动手会来不及（maskedDriftDefeatsReactiveUnpack），说的是被动应对之失，不是迎上前去。
- 迨（台）：与「逮」同义，不另立。
- 迩（尔）：只说近，「近」已收。
- 迫（白）：最近的一条是走哪步都要失守，便无从避免（losingAllImpliesNotAvoidable）。那是避不开，不是被迫去做某事。
- 迴（回）：与「返」「还」同义，不另立。
- 送（关）：交接的定理讲接的一方能否续上，不讲送。
- 适（舌）：库里证到的是出了乱子就换、换到不出乱子为止。凭什么算合适仍是前提，不是结论。
- 逅（后）：与「遇」同义，不另立。
- 逢（夆）：与「遇」同义，不另立。
- 逻（罗）：巡逻义已归「巡」，逻辑是译音。
- 逼（畐）：逼近、逼迫都不止「越来越近」。库里收敛一类的定理已归「追」，逼迫没有对应。
- 遁（盾）：与「逃」同义，不另立。隐遁不见的一面归「遮」。
- 遂（㒸）：「于是就成了」是推论的语气，不是一条定理。
- 遘（冓）：与「遇」同义，不另立。
- 遣（上中一、下㠯形）：《说文》训「纵」，与及时放手的几条定理相近，但通行的派遣义对不上。
- 遥（䍃）：只说远，「远」已收。
- 遭（曹）：与「遇」同义，不另立。
- 遵（尊）：守住不变式和「遵」相近，可是定理里没有照着谁做的意思。

### 没找到对应

辷→一、辸→乃、辻→十、込→入、辽→了、辿→山、迀→干、迂→于、迃→亐、迅→卂、迈→万、迉→尸、迊→帀、迋→王、迌→月、迍→屯、迏→太、迒→亢、迓→牙、迕→午、迖→犬、迗→天、这→文、迚→中、迠→占、迡→尼、迢→召、迣→世、迤→㐌、迥→冋、迦→加、迧→申、迪→由、迬→主、迮→乍、迱→它、迲→去、迳→𢀖、迵→同、迶→有、迸→并、迺→西、迻→多、迼→吉、迾→列、迿→旬、逄→夅、逇→地、逈→向、逊→孙、逋→甫、逌→卣、逍→肖、逑→求、途→余、逖→狄、逗→豆、逘→矣、逛→狂、逜→吾、逞→呈、逡→夋、逤→沙、逦→丽、逧→谷、逨→來、逩→奔、逪→昔、逫→叕、逬→幷、逭→官、逯→录、週→周、逳→育、逴→卓、逵→坴、逶→委、逷→易、逽→若、逿→昜、遀→隋的右边、遃→彥、遄→耑、遆→帝、遈→是、遉→貞、遊→斿、遌→咢、遐→叚、遑→皇、遒→酋、遖→南、遚→叟、遛→留、遝→眔、遟→屖、遢→𦐇、遤→馬、遦→貫、遧→章、遨→敖、遪→參、遫→敕、遬→欶、遰→帶、遱→婁、遳→莝、遴→粦、遶→堯、遹→矞、遽→豦、遾→筮、邀→敫、邂→解、邃→⿱穴㒸、邅→亶、邆→登、邈→貌、邋→巤、邌→黎、邍→⿳夂田彔、邎→䌛、䢊→子、䢋→丌、䢌→巿、䢍→方、䢎→开、䢏→斗、䢐→且、䢑→氐、䢒→交、䢓→宇、䢔→合、䢕→戌、䢖→聿、䢗→曲、䢘→守、䢙→貝、䢚→更、䢛→冏、䢜→帚、䢝→亞、䢞→林、䢟→放、䢠→灷、䢡→枼、䢢→倉、䢣→䚻、䢤→秫、䢥→⿱正目、䢦→率、䢧→翏、䢨→從、䢩→敔、䢪→喬、䢫→隋、䢬→舜、䢭→羨、䢮→雷、䢯→㷠、䢰→翟、䢱→賣、䢲→矍

### 异体与繁体

辺（刀）＝边、迆（也）＝迤、迯（外）＝逃、逎（酉）＝遒、逓（乕）＝递、逕（巠）＝迳、這（言）＝这、連（車）＝连、逥（囬）＝迴、逰（⿰扌𠂉子（游的右半））＝遊、進（隹）＝进、逹（幸）＝达、逺（袁的俗写，省去中间的口）＝远、遅（⿸尸羊）＝迟、運（軍）＝运、過（咼）＝过、達（𦍒）＝达、違（韋）＝违、遙（䍃）＝遥、遜（孫）＝逊、遞（虒）＝递、遠（袁）＝远、適（啇）＝适、遯（豚）＝遁、遲（犀）＝迟、遷（䙴）＝迁、選（巽）＝选、遺（貴）＝遗、遻（㖾）＝遌、遼（尞）＝辽、邁（萬）＝迈、還（睘）＝还、邇（爾）＝迩、邉（⿳自穴口）＝边、邊（臱）＝边、邏（羅）＝逻、邐（麗）＝逦

## 占

只收这一轮提到的七个字（「占」本身不计），没有把带「占」的字查全。

占在这些字里主要表音。战、毡是简化时才改从占的，繁体作戰、氈。所以只能说它们写着同一个部件，不能说意思同出一源。

共 7 字：1 个是异体或繁体，其余 6 字里 2 字有对应。

### 有对应

| 字 | 余下 | 义项 | 契合 | Lean 声明 | 说明 |
|---|---|---|---|---|---|
| 粘 | 米 | `粘@zhān@H4#1` | `exact_primitive` | 仅到 D-CORE-038 | H4 截面粘合精确对应 CompatCocone 粘合定理。 |
| 粘 | 米 | `粘@zhān@H4#1` | `exact_primitive` | 仅到 D-CORE-044 | H4 局部步骤相容粘合精确对应 LocalStepsGlue。 |
| 粘 | 米 | `粘@nián@H4#2` | `structural_analogy` | 仅到 D-ANAL-033 | 黏滞慢弛豫类比亚稳态低电导与缓慢混合收缩。 |
| 沾 | 氵 | `沾@zhān@H1` | `partial_facet` | `Core.Structure.CoveringAndGluing.wallTaintLeJoinLeft` | 两样并到一起，原来带着的标记都还在，合并洗不掉。 |

### 想过，没有给对应

- 站（立）：停住见「止」。逐站交接见「递」。
- 战（戈）：没找到合适的定理。
- 毡（毛）：是器物。粘成一片见「粘」。
- 佔（亻）：占据的「占」旧时加人旁，见「占」的 zhàn 音诸义。

### 没找到对应

无

### 异体与繁体

霑（⿱雨氵）＝沾
