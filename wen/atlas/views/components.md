# 部件索引

由 `components.json` 与图谱生成，勿手改。每个对应落在字的某个义项上，不落在拆下来的部件上。

## 辶

收基本汉字区与扩展 A 区里带走之的 260 字，部首字辵、辶自身不计。更生僻的扩展区尚未拆。

走之给的是「在路上」。去掉它，余下的多半只是声旁，读不出这个字问的是路上的哪一件事，所以对应都记在义项上。

共 260 字：37 个是异体或繁体，其余 223 字里 41 字有对应。

### 有对应

| 字 | 余下 | 义项 | 契合 | Lean 声明 | 说明 |
|---|---|---|---|---|---|
| 巡 | 巛 | `巡@xún@H1` | `partial_facet` | `Core.Communication.TwoSpeedCompression.auditWindowExistsIff` | 既来得及又比步步细查省的巡查间隔存在，当且仅当核对代价小于期限内能省下的总和。 |
| 边 | 力 | `边@biān@H4` | `partial_facet` | `Core.Kernel.Observation.WriteGraph` | 图由边给定：甲能不能直接写到乙。边境的边不在内。 |
| 达 | 大 | `达@dá@H4` | `exact_primitive` | `Core.Kernel.Unfolding.Reach` | 定义相同：存在一串动作，从此处走到彼处。只管这个方向，不管回得来。 |
| 迁 | 千 | `迁@qiān@H4` | `partial_facet` | `Core.Communication.SerialStream.migratePreservesSafetyAndNoSilentDischarge` | 阶段迁移直接对应串行算子流安全迁态。 |
| 迁 | 千 | `迁@qiān@H4` | `partial_facet` | 仅到 D-CORE-010 | 状态跨宿主迁移须通过交接可达前像覆盖检验。 |
| 迄 | 乞 | `迄@qì@H1` | `partial_facet` | `Core.Kernel.FiniteLog.PrefixSplit` | 到此刻为止记录相同，往后却一安一危：只凭迄今的记录就分不出来。 |
| 过 | 寸 | `过@guò@H1#1` | `partial_facet` | `Core.Kernel.Unfolding.traceSplit` | 一段路可以在中途任一处切成前后两段，那一处就是经过的地方。 |
| 过 | 寸 | `过@guò@H1#2` | `partial_facet` | `Analysis.Dynamics.DescentAndInvariance.overshootNormBallEscape` | 步子大过限度，每一步都越过目标，而且越离越远，迟早出任何一个圈。只对二次目标证了。 |
| 运 | 云 | `运@yùn@H4` | `partial_facet` | `Core.Structure.CoveringAndGluing.StepMachine.runFuel` | 按给定的步数逐步执行，步数用完还没停就没有结果。 |
| 近 | 斤 | `近@jìn@H4` | `partial_facet` | 仅到 D-CORE-078 | 过去光锥局读(ConeLocalReadout)只依赖因果邻域。 |
| 返 | 反 | `返@fǎn@H1` | `counter_regime` | `Core.Communication.SerialStream.absorbingCutBlocksReturn` | 进了只进不出的状态，就没有路返回。 |
| 返 | 反 | `返@fǎn@H4` | `partial_facet` | 仅到 D-CORE-006 | 自适应对话树探索中的回溯与状态返回。 |
| 还 | 不 | `还@huán@H1` | `partial_facet` | `Core.Structure.SelfKeeping.lateReturn` | 拿走的部件，剩下的又做不出它，后来却还了回来：要么途中有外来的东西补进，要么它回来的那一刻另有部件不在。 |
| 还 | 不 | `还@huán@H4` | `partial_facet` | 仅到 D-CORE-019 | 乘积域局部依赖中「回到参考点」以检出单点变更敏感度。 |
| 进 | 井 | `进@jìn@H4` | `partial_facet` | 仅到 D-CORE-001 | 动作带标单步前推。 |
| 远 | 元 | `远@yuǎn@H4` | `partial_facet` | 仅到 D-CORE-078 | 光锥外远距突变不影响局域读出。 |
| 违 | 韦 | `违@wéi@H4` | `counter_regime` | 仅到 D-ALN-044 | singleSeamFailureBreaksGlobalKernel：任一单缝失守即破全局核。 |
| 违 | 韦 | `违@wéi@H4` | `counter_regime` | 仅到 D-ANAL-029 | 一次性偏离（one-shot deviation）破除均衡稳态。 |
| 连 | 车 | `连@lián@H1` | `partial_facet` | `Core.Kernel.Unfolding.Reach.trans` | 甲到乙、乙到丙，接起来就是甲到丙。 |
| 连 | 车 | `连@lián@H4` | `exact_primitive` | `Core.Kernel.Unfolding.traceProductIff`<br>`Core.Kernel.Unfolding.projectionExactIff` | 同步乘积进程与串行联结上的使能/迹分解及投影精确性。 |
| 迟 | 尺 | `迟@chí@H1` | `partial_facet` | `Core.Dissipation.Deadlines.NoReturnAt.recoverableIff` | 到了不可挽回的那一刻才动手，就来不及了，与「逮」是同一条定理的两面。 |
| 迟 | 尺 | `迟@chí@H4` | `counter_regime` | 仅到 D-XMOD-004 | 时间滞后可能破坏收缩管与上界包络的实时守卫条件。 |
| 迭 | 失 | `迭@dié@H4` | `partial_facet` | `Core.Dissipation.QuasiMetric.iterMap` | 把同一个自映射施行 n 次。轮流换人做的「更迭」不在内。 |
| 述 | 术 | `述@shù@H4` | `structural_analogy` | 仅到 D-CORE-058 | formatPillarIndex 属编译期四柱元标签表述基础设施。 |
| 迷 | 米 | `迷@mí@H1` | `partial_facet` | `Core.Kernel.Observation.FiberSplit` | 两处读数相同，要紧处却不同。这是我们取的读法：定理讲的是分不清，不讲心里困惑。 |
| 迹 | 亦 | `迹@jì@H4` | `exact_primitive` | `Core.Kernel.Unfolding.Trace` | 对应执行迹 `Dao.Core.Kernel.Unfolding.Trace`。 |
| 迹 | 亦 | `迹@jì@H4` | `exact_primitive` | `Core.Kernel.FiniteLog.PrefixSplit` | 对应有限前缀观测日志 `FiniteLog.PrefixSplit`。 |
| 追 | 𠂤 | `追@zhuī@H4` | `partial_facet` | `Analysis.Dynamics.FeedbackWeight.tracksIff` | 追得上，当且仅当所给信号的权重累加到无穷。只证了两方互相影响、权重固定的模型。 |
| 退 | 艮 | `退@tuì@H4` | `partial_facet` | 仅到 D-ALN-015 | recoveryExists 保障经到期机制存在的撤销恢复路径。 |
| 退 | 艮 | `退@tuì@H4` | `partial_facet` | `Core.Communication.SerialStream.pushPopRollbackExact` | 先存一份再往里走，不论走了多少步，退出来恰是原样。退的是记录，不是外面的世界。 |
| 逃 | 兆 | `逃@táo@H1` | `partial_facet` | `Core.Structure.OpenCarrierDynamics.NoEscape` | 定义写的是反面：没有一步从里面走到外面。逃就是它不成立。 |
| 逆 | 屰 | `逆@nì@H4` | `partial_facet` | 仅到 D-CORE-012 | 离样本对合壁与不可逆混沌禁商墙。 |
| 逆 | 屰 | `逆@nì@H4` | `partial_facet` | `Core.Structure.GroupFactorization.nonInjectiveNoLeftInverse` | 并掉了分别的映射没有逆。 |
| 选 | 先 | `选@xuǎn@H1` | `partial_facet` | `Core.Kernel.OneOperator.chooseOp` | 一个动作，对读数相同的每一处都行得通。看不见的分别，选的时候用不上。 |
| 透 | 秀 | `透@tòu@H4` | `exact_primitive` | `Core.Kernel.Observation.airgapCutPreservesExternalPassthrough` | 直接对应 `airgapCutPreservesExternalPassthrough` 外透切面保留正当外部透传。 |
| 透 | 秀 | `透@tòu@H4` | `structural_analogy` | 仅到 D-CORE-078 | 外透无串扰切面类比类空对易与局读保全。 |
| 逐 | 豕 | `逐@zhú@H4` | `partial_facet` | `Core.Kernel.Unfolding.localExactIffTraceExact` | 每一步都对得上，当且仅当整段路都对得上。 |
| 递 | 弟 | `递@dì@H4` | `partial_facet` | 仅到 D-CORE-010 | 多跳中继递传是交接原语之串行复合。 |
| 递 | 弟 | `递@dì@H4` | `partial_facet` | 仅到 D-CORE-084 | 归纳递推对应 `initialImpliesLfpGenerated` 与 `lfpGenSepImpliesUniqueRelRec`。 |
| 通 | 甬 | `通@tōng@H1#1` | `partial_facet` | `Core.Kernel.Unfolding.Reach` | 走得过去这一半。汉语说「通」常兼指来去都行，回来的一半要另证。 |
| 通 | 甬 | `通@tōng@H2` | `wall_marker` | 仅到 D-CORE-052 | 警示：神通全知（U）越过有限观测墙 W1。 |
| 通 | 甬 | `通@tōng@H4` | `partial_facet` | 仅到 D-ALN-011 | ChannelBridge 为受守卫通道桥接。 |
| 通 | 甬 | `通@tōng@H4` | `partial_facet` | 仅到 D-CORE-047 | BackwardSim / ForwardTransport 建立跨模型双向通路。 |
| 通 | 甬 | `通@tōng@H4` | `partial_facet` | 仅到 D-LRN-008 | 残差总线提供信号直通通道。 |
| 逝 | 折 | `逝@shì@H1` | `partial_facet` | `Core.Kernel.Openness.Unfolds.neverReturns` | 后面的阶段说得出的，不会全都回到前面阶段说得出的范围。讲的是说得出多少，不是时间本身。 |
| 速 | 束 | `速@sù@H4` | `partial_facet` | `Core.Communication.TwoSpeedCompression.twoSpeedBeatsPureSlowIff` | 走捷径更省，当且仅当核对一次的代价小于一路省下的总和。 |
| 造 | 告 | `造@zào@H1` | `partial_facet` | `Core.Structure.MutualMaking.Makes` | 算上取用之后仍有净增，或做出能留到下一轮的部件，才算造。自己取了又还的不算。 |
| 逮 | 隶 | `逮@dài@H1` | `partial_facet` | `Core.Dissipation.Deadlines.NoReturnAt.recoverableIff` | 来得及，当且仅当现在还早于不可挽回的那一刻。前提是确有这样一刻。 |
| 逸 | 兔 | `逸@yì@H1` | `partial_facet` | `Core.Dissipation.StorageEscape.boundedStorageEscape` | 有界存储下无法永续存续必致逃逸。 |
| 逸 | 兔 | `逸@yì@H4` | `partial_facet` | 仅到 D-ALN-012 | landedShockHorizon 揭示纠偏前冲击已落地逃逸。 |
| 逸 | 兔 | `逸@yì@H4` | `partial_facet` | 仅到 D-ANAL-002 | 几何增量逃逸刻画定量发散逃逸。 |
| 逸 | 兔 | `逸@yì@H4` | `partial_facet` | 仅到 D-CORE-043 | LosableUnit 揭示整体检查看不见之盲隙失落。 |
| 逾 | 俞 | `逾@yú@H1` | `partial_facet` | `Core.Dissipation.OrderedScale.OrderedScale` | 尺度自带的「不逾」是原始关系。两量未必可比，所以「逾」不总等于「不是不逾」。 |
| 逾 | 俞 | `逾@yú@H4` | `partial_facet` | 仅到 D-ALN-027 | goldenFiftyOneSlotOverflow 刻画切面位掩码槽位越界溢出边界。 |
| 遇 | 禺 | `遇@yù@H1` | `partial_facet` | `Core.Structure.GaugeAndCompositionalAtlas.axisEncountersCoverProduct` | 两个因素各在某一次里遇见过，合起来的那一对就查得到，不必亲自遇过。前提是两个因素分开记。 |
| 遍 | 扁 | `遍@biàn@H1` | `partial_facet` | `Core.Structure.GoingOn.Doing.lateRound` | 若每件事都一再有人做，则任意晚处总有一轮把它们全做到。前提里还要求历史无尽、状态可比。 |
| 遏 | 曷 | `遏@è@H1` | `partial_facet` | `Core.Structure.MutualMaking.cutOffStops` | 一类事若靠自己这一边续不下去，另一边又不再供给，它就不会一直做下去。 |
| 道 | 首 | `道@dào@H3` | `wall_marker` | 仅到 D-CORE-052 | 宋明道学「道体」(S3)跨层包袱过重，显式隔离不作S1原语。 |
| 遗 | 贵 | `遗@yí@H1` | `partial_facet` | `Core.Structure.GroupFactorization.nonInjectiveNoLeftInverse` | 两样并成一样之后，没有还原的办法。只是没带上、别处还留着的，不在内。 |
| 遮 | 庶 | `遮@zhē@H1` | `partial_facet` | `Core.Number.ScaleObstructions.netBalanceHidesIntermediateFloorBreach` | 只看首尾和净变化，中途跌破底线就被遮住了。 |
| 遮 | 庶 | `遮@zhē@H4` | `counter_regime` | 仅到 D-ALN-003 | 未报写入遮蔽底层状态变化，使投影报告失真。 |
| 遮 | 庶 | `遮@zhē@H4` | `partial_facet` | 仅到 D-CORE-021 | 截断动态回边或遮蔽上游锥路径（`upstreamCut`）。 |
| 遮 | 庶 | `遮@zhē@H4` | `partial_facet` | 仅到 D-CORE-064 | 气隙切面遮断非法写回流以护写闭包外界。 |
| 避 | 辟 | `避@bì@H1#1` | `partial_facet` | `Core.Number.ModalFixpoint.notMuReachIffNuAvoid` | 走不到，当且仅当每一步之后都还没碰到。定理只对一个固定的动作说。 |
| 避 | 辟 | `避@bì@H1#2` | `partial_facet` | `Alignment.Theory.CompatCore.Avoidable` | 一直有某个动作、某个结果能留在底线之内。「某个结果」要靠运气配合，不是稳躲得开。 |

### 字与字之间，由定理分开或接起

| 从 | 到 | 关系 | Lean 声明 | 说明 |
|---|---|---|---|---|
| `达@dá@H4` | `避@bì@H1#1` | `dual_of` | `Core.Number.ModalFixpoint.notMuReachIffNuAvoid` | 走不到，恰是每一步都没碰到。对一个固定的动作成立。 |
| `退@tuì@H4` | `返@fǎn@H1` | `near_synonym_diff` | `Core.Communication.SerialStream.irrevCutEscapesRollback` | 记录可以退回原样，进了只进不出的状态却回不来：退得了，未必返得了。 |
| `逝@shì@H1` | `返@fǎn@H1` | `dual_of` | `Core.Kernel.Openness.Unfolds.neverReturns` | 逝是去而不回，返是去而复回。 |
| `逝@shì@H1` | `生@shēng@H4` | `causal_chain` | `Core.Kernel.Openness.Unfolds.neverReturns` | 每一阶段说出上一阶段说不出的，于是回不到从前。 |
| `遗@yí@H1` | `还@huán@H1` | `dual_of` | `Core.Structure.GroupFactorization.nonInjectiveNoLeftInverse` | 并掉了分别，就没有办法一一还原。 |
| `遇@yù@H1` | `遍@biàn@H1` | `causal_chain` | `Core.Structure.GaugeAndCompositionalAtlas.axisEncountersCoverProduct` | 因素各自都遇见过，组合便都查得到。 |
| `追@zhuī@H4` | `及@jí@H1` | `causal_chain` | `Analysis.Dynamics.FeedbackWeight.tracksIff` | 追而能及，是另要条件的。 |
| `逐@zhú@H4` | `迹@jì@H4` | `causal_chain` | `Core.Kernel.Unfolding.localExactIffTraceExact` | 逐步都对得上，恰是整条迹都对得上。 |
| `选@xuǎn@H1` | `迷@mí@H1` | `tension_axis` | `Core.Kernel.OneOperator.chooseOp` | 读数相同处只能用同一个动作，分不清的地方便选不开。 |
| `速@sù@H4` | `巡@xún@H1` | `tension_axis` | `Core.Communication.TwoSpeedCompression.shortDeadlineForcesPureSlow` | 期限太短，就没有既来得及又省的巡查间隔，只好步步细查。 |
| `过@guò@H1#1` | `迹@jì@H4` | `causal_chain` | `Core.Kernel.Unfolding.traceSplit` | 整条迹在经过处切开，前后两段仍各是迹。 |
| `边@biān@H4` | `连@lián@H4` | `causal_chain` | `Core.Structure.OrderAndCycles.EdgeReach` | 一条条边首尾相接，才连成路。 |
| `造@zào@H1` | `遏@è@H1` | `dual_of` | `Core.Structure.MutualMaking.eachMakesTheOther`<br>`Core.Structure.MutualMaking.cutOffStops` | 两边都不能独自续下去时，一边若一再有所造，两边便都一再有所造；一边断了供给，另一边就停。 |
| `逮@dài@H1` | `迟@chí@H1` | `dual_of` | `Core.Dissipation.Deadlines.NoReturnAt.recoverableIff` | 同一刻为界：之前来得及，到了就迟了。 |
| `迄@qì@H1` | `迹@jì@H4` | `causal_chain` | `Core.Kernel.FiniteLog.PrefixSplit` | 迄今所留的迹，分不出往后一安一危的两条。 |

### 想过，没有收

- 迎（卬）：没有找到讲迎受或预先应对的定理。
- 迨（台）：与「逮」同义，不另立。
- 迩（尔）：只说近，「近」已收。
- 迫（白）：「不得不」散在许多下界定理的说法里，没有一条专讲它。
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

辷→一、辸→乃、辻→十、込→入、辽→了、辿→山、迀→干、迂→于、迃→亐、迅→卂、迈→万、迉→尸、迊→帀、迋→王、迌→月、迍→屯、迏→太、迒→亢、迓→牙、迕→午、迖→犬、迗→天、这→文、迚→中、迠→占、迡→尼、迢→召、迣→世、迤→㐌、迥→冋、迦→加、迧→申、迪→由、迬→主、迮→乍、迱→它、迲→去、迳→𢀖、迵→同、迶→有、迸→并、迺→西、迻→多、迼→吉、迾→列、迿→旬、逄→夅、逇→地、逈→向、逊→孙、逋→甫、逌→卣、逍→肖、逑→求、途→余、逖→狄、逗→豆、逘→矣、逛→狂、逜→吾、逞→呈、逡→夋、逤→沙、逦→丽、逧→谷、逨→來、逩→奔、逪→昔、逫→叕、逬→幷、逭→官、逯→录、週→周、逳→育、逴→卓、逵→坴、逶→委、逷→易、逽→若、逿→昜、遀→隋的右边、遃→彥、遄→耑、遆→帝、遈→是、遉→貞、遊→斿、遌→咢、遐→叚、遑→皇、遒→酋、遖→南、遚→叟、遛→留、遝→眔、遟→屖、遡→朔、遢→𦐇、遤→馬、遦→貫、遧→章、遨→敖、遪→參、遫→敕、遬→欶、遰→帶、遱→婁、遳→莝、遴→粦、遶→堯、遹→矞、遽→豦、遾→筮、邀→敫、邂→解、邃→⿱穴㒸、邅→亶、邆→登、邈→貌、邋→巤、邌→黎、邍→⿳夂田彔、邎→䌛、䢊→子、䢋→丌、䢌→巿、䢍→方、䢎→开、䢏→斗、䢐→且、䢑→氐、䢒→交、䢓→宇、䢔→合、䢕→戌、䢖→聿、䢗→曲、䢘→守、䢙→貝、䢚→更、䢛→冏、䢜→帚、䢝→亞、䢞→林、䢟→放、䢠→灷、䢡→枼、䢢→倉、䢣→䚻、䢤→秫、䢥→⿱正目、䢦→率、䢧→翏、䢨→從、䢩→敔、䢪→喬、䢫→隋、䢬→舜、䢭→羨、䢮→雷、䢯→㷠、䢰→翟、䢱→賣、䢲→矍

### 异体与繁体

辺（刀）＝边、迆（也）＝迤、迯（外）＝逃、逎（酉）＝遒、逓（乕）＝递、逕（巠）＝迳、這（言）＝这、連（車）＝连、逥（囬）＝迴、逰（⿰扌𠂉子（游的右半））＝遊、進（隹）＝进、逹（幸）＝达、逺（袁的俗写，省去中间的口）＝远、遅（⿸尸羊）＝迟、運（軍）＝运、過（咼）＝过、達（𦍒）＝达、違（韋）＝违、遙（䍃）＝遥、遜（孫）＝逊、遞（虒）＝递、遠（袁）＝远、適（啇）＝适、遯（豚）＝遁、遲（犀）＝迟、遷（䙴）＝迁、選（巽）＝选、遺（貴）＝遗、遻（㖾）＝遌、遼（尞）＝辽、邁（萬）＝迈、還（睘）＝还、邇（爾）＝迩、邉（⿳自穴口）＝边、邊（臱）＝边、邏（羅）＝逻、邐（麗）＝逦
