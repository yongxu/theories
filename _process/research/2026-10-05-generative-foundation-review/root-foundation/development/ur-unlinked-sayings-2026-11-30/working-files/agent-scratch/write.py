import json
base='_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ur-unlinked-sayings-2026-11-30/v6/'
pk={}
for l in open(base+'zh-read-packet.jsonl'):
    d=json.loads(l); pk[d['line']]=d
def field(line,i,f):
    s=pk[line]['situations'][i]
    if f=='where.zh': return s['where']['zh']
    if f=='where.en': return s['where']['en']
    if f=='witness.detail': return s['witness']['detail']
    if f=='declarations': return json.dumps(s['declarations'],ensure_ascii=False)
    if f=='holds': return s['holds']
W=lambda line,i,f: field(line,i,f)
F=[]
def add(line,i,f,old,new,kind,reason):
    if old is None: old=field(line,i,f)
    assert old in field(line,i,f),(line,i,f,old)
    F.append(dict(line=line,index=i,field=f,old=old,new=new,kind=kind,reason=reason))

# ---- meaning / premise / quantifier / witness ----
add(184,2,'where.en',None,
 "Where what stands is listed at each step, rising at arbitrarily late steps needs, at arbitrarily late steps, steps across which what stands does not run down; rising at every step needs a world open enough that no list holds what the course passes through.",
 'meaning',"Becoming.more_needs_open has the premise 'more than now at every step' (∀ n, MoreThanNow q g n), not 'at arbitrarily late steps'; a quantity going 0,1,0,1,… rises at arbitrarily late steps through a list of two states, so the sentence as written is false. Becoming.Flow.more_needs_unrun also has the premise StandingCensus (what stands is listed at each step), which the sentence dropped.")
add(184,2,'where.zh',None,
 "凡所立者每步都被列出：要在任意晚的步上上升，就要在任意晚的步上有所立者不衰减的步；要每一步都上升，就要世界足够开放，没有哪个列表容纳历程所经过的状态。",
 'meaning',"Same error as the English: the zh ties openness to rising at arbitrarily late steps (more_needs_open needs rising at every step) and drops the census premise of more_needs_unrun. Terms as the record: 所立者, 衰减, 被列出, 上升.")
add(184,0,'where.en',"in an open world, where no list holds the states the course passes through, coin can rise at every step without end, as counting on does;",
 "coin can rise at every step without end, as counting on does, and rising at every step needs an open world, one no list of the states the course passes through holds;",
 'quantifier',"Becoming.more_needs_open proves openness necessary for rising at every step, not that an open world lets coin rise; succ_more gives one course that does. 'In an open world … coin can rise' reads openness as the sufficient condition; the corrected text keeps the witness and states the direction the Lean proves.")
add(184,0,'where.zh',"在开放的世界里，没有哪张清单装得下历程所经过的状态，钱可以像逐一往上数那样，每一步都增加，没有尽头。",
 "钱可以像往上数那样，每一步都增加，没有尽头；而每一步都增加，需要开放的世界，即没有哪个列表容纳历程所经过的状态。",
 'quantifier',"Same direction issue as the English (openness is what rising at every step needs, by more_needs_open; not what makes it possible). Record's terms: 往上数, 列表 容纳.")
add(184,1,'witness.detail',"Census: the list [s, m] holds, each once, whatever stands at each step.",
 "Census: at each step, the conditions at positive level, each once: [s] at step 0, [s, m] at steps 1 to 4, [m] from step 5 (StandingCensus lists a condition at a step exactly where its level there is positive); the family [s, m] holds whatever stands before and after every step, as RunsDown asks.",
 'witness',"Web.StandingCensus is Listed (fun c t => 0 < W.level t c) stand, and Population.Listed requires a ∈ stand t ↔ 0 < level t a. The constant list [s, m] fails it: m is at 0 at step 0 and s is at 0 from step 5. The census that the premise needs exists, and the rest of the witness goes through (s: 10,8,6,4,2,0; m: 0..5; DissipatesOn 1+1 ≤ 2 when taking, 0 ≤ 0 after), so this is a fix to the text, not to the verdict.")
add(45,0,'witness.detail',"the test at n is true for n < N and, for n ≥ N, says some term up to N is true, which the history through step N + 1 fixes",
 "the test at n (true where it fails, as Passes reads it: the reading is that no test is true) is false for n < N and, for n ≥ N, is true exactly where no term up to N is true, which the history through step N + 1 fixes",
 'witness',"In Horizon.lean the tests are `fails : Nat → Run P → Bool` and `Passes fails r := ∀ n, fails n r = false`. A test 'true for n < N' therefore fails every run, and the reading would be empty, not 'the thing happens at some step up to N'. The polarity has to be reversed; with it, ByPrefixes holds and refutable_passes applies as the detail says.")
add(98,0,'where.en',None,
 "Where only the conjunction is observed: where each configuration is met once, the record fixes no outcome of a move other than the one taken there; and where the move varies in step with something hidden that decides the outcome, a determined model in which the move decides the outcome fits every observed step.",
 'witness',"The English joins two premises from different theorems as if they were one. Run.not_fixes_other_of_new needs configurations that never return (and a determined process with two configurations). Confound.confounded, the witness, needs the move to be aligned with the hidden bit. In Confound the configuration (hidden bit, outcome) returns at steps 1 and 3, so the witness does not meet 'each configuration met once'. The correction gives each half its own premise.")
add(98,0,'where.zh',None,
 "在只观察到相伴的情形：若每个配置只遇到一次，记录不固定在那里所取动作以外任何动作的结果；若动作与决定结果的隐藏之物同步变化，一个“由动作决定结果”的确定模型符合每一观察到的步。",
 'witness',"As for the English: two premises, each with its own half. Terms are also corrected. The record has 配置 (not 构形) and 动作 for a move (the zh used 步 for move and 步骤 for step, so the two collide), and 固定 for 'fixes' (the zh had 确定, which also means 'determined', so '记录不确定…' reads 'the record is uncertain').")
add(98,2,'where.en',"relative to determinacy the record fixes a move's outcome at a configuration exactly where that move was taken there;",
 "relative to determinacy, in a determined process with two different configurations, the record fixes a move's outcome at a configuration exactly where that move was taken there;",
 'premise',"'Exactly where' joins fixes_of_takes (no premise) with not_fixes_of_untaken, which needs `Determined P` and two configurations x ≠ y (not_fixes_other_of_new needs the same two). Without these the converse direction is not proved.")
add(98,2,'where.zh',None,
 "决定的是返回：相对于确定性，在一个确定、且有两个不同配置的过程中，记录恰在某动作曾于某配置被取过之处固定它在那里的结果；在配置从不返回之处，除了所取的动作，什么都不固定。",
 'premise',"Adds the premise as in the English. Terms are corrected to the record's: 返回, 配置, 动作, 取过, 固定. The zh's '确定' for 'fixes' collides with 确定性, so '什么都不确定' reads 'nothing is certain'.")
add(183,2,'where.en',"A statement that does not read the valuation entails the target exactly where",
 "A statement that does not read the valuation and holds at a dynamics entails the target there exactly where",
 'premise',"Independent.entails_iff_universal_at_dep has the premise `holds : law d v`. Without it, a statement false at d entails any target at d vacuously, and 'exactly where' fails. The zh has the same gap, and 'that dynamics' has nothing to refer to.")
add(183,2,'where.zh',"一个不读取评价的陈述蕴涵目标，恰在",
 "一个不读取评价、且在某一动力学下成立的陈述，在那里推出目标，恰在",
 'premise',"Same dropped premise (holds at d). The record's zh for 'entails' is 推出, and it states the satisfiability premise as 满足/成立.")
add(319,2,'where.en',"A statement that does not read the valuation entails the target exactly where",
 "A statement that does not read the valuation and holds at a dynamics entails the target there exactly where",
 'premise',"As line 183 index 2. Both entails_iff_universal_at_dep and entails_iff_universal take `holds : law d v`.")
add(319,2,'where.zh',"一个不读取评价的陈述蕴涵目标，恰在",
 "一个不读取评价、且在某一动力学下成立的陈述，在那里推出目标，恰在",
 'premise',"As line 183 index 2.")
add(45,1,'where.en',"in a process where any continuation can follow",
 "in the process of all sequences, where any continuation can follow",
 'premise',"Sequences.eventually_not_refutable and splice_agree are stated for Sequences.process, the process of all sequences. 'A process where any continuation can follow' is wider than what is proved; no general theorem for processes closed under splicing was found among the record's declarations.")
add(45,1,'where.zh',None,
 "未说明时间的话，读作此事在某一步发生：在由所有序列构成、任何后续都可能出现的过程中，此事永不到来的运行，在每一界内都与它稍后到来的运行一致，所以任何有限的一段都不能显示它没有到来。",
 'premise',"Names the process the Lean proves it in, as in the English. Terms are corrected to the record's: 界 for 'horizon', 运行 for 'run/course'. The zh's '每一个期限' for 'every horizon' collides with 期限, the word's own named time in index 0, and so reads as 'every deadline'.")
add(128,0,'where.en',"Members all of one kind, consuming one condition, none of them giving to it over the stretch:",
 "In a list closed under feeding, the condition balancing and positively taken from at each step, members all of one kind, consuming one condition, none of them giving to it over the stretch:",
 'premise',"list_stock_bound takes `closed` (FedClosed), `balances`, `requires` and `uptake` (0 < taken at each step) besides `noGiving`. lasting_composition_two_needs takes the section premises closed/balances/consumes/beyond. The where dropped them. The link's own text states them, but each situation is read on its own.")
add(128,0,'where.zh',None,
 "在供给下闭合的列表中，该条件每步收支平衡且汲取为正，成员都是同一类、消耗同一条件，期间没有谁给予这个条件：经过 n 步汲取后，水平至多是起始减 n，所以这个列表撑不过起始存量；能持久的列表里必有两个消耗不同条件的成员。",
 'premise',"Adds the premises as in the English. Terms are corrected to the record's: 汲取 (not 摄取), 给予 (not 补充), 供给下闭合.")
add(179,1,'where.en',"a parent active beyond its support still gives to a descendant, which inherits its dependence and need.",
 "a parent active beyond its support can still give to a descendant, which inherits its dependence and need.",
 'quantifier',"Unchecked.unchecked is one witness (¬ Dependent, the child descends, its need exceeds the pool's level). It shows that this can happen, not that it does wherever activity does not need support.")
add(179,1,'where.zh',None,
 "在活动不需要支持之处：一个超出其支持而活跃的亲代，仍可以给予一个后代，后代承继它的依存与所需。",
 'quantifier',"'仍会给出' states a general law from one witness; it should be '仍可以'. Terms are corrected to the record's: 支持, 活跃, 给予, 依存, 所需, 承继.")
add(128,1,'where.zh',"它可以撑过起始存量",
 "它撑过了起始存量",
 'quantifier',"The en says the list goes on past its starting stock, and in the witness it does (2 steps at level 1). '可以' weakens that to a possibility. Minor.")
add(232,0,'where.zh',"处在定律不改变、又满足其目标的状态",
 "处在律所不变、又满足其目标的状态",
 'meaning',"'定律不改变' reads as 'the law does not change'. Law.fixed_rests says the law leaves the state unchanged (next s = s). The record's phrase is 律所不变的状态.")
add(232,2,'where.zh',"看目标能否在某个定律不再改变的状态下满足",
 "看目标能否在某个律所不变的状态下满足",
 'meaning',"As index 0: '定律不再改变的状态' can be read as 'a state at which the law stops changing'. The record has 律所不变的状态 (next s = s). Also 定律 → 律, as in the record.")
add(228,1,'where.zh',"所欲在规律不再改变的某个状态上就得到满足的欲望",
 "所欲在律所不变的某个状态上就得到满足的欲望",
 'meaning',"'规律不再改变的某个状态' lets the law, not the state, be what stops changing. The Lean premise is next s = s; record: 律所不变的状态.")
add(228,2,'where.zh',"恰在路径到达一个规律不再改变、又满足所欲的状态之处",
 "恰当轨道到达一个律所不变、又满足所欲的状态",
 'meaning',"Same ambiguity as index 1. The record's wording of rests_iff is '轨道…恰当它到达一个律所不变、满足目标的状态'.")
add(229,1,'where.zh',"所欲在规律不再改变的某个状态上就得到满足的欲望",
 "所欲在律所不变的某个状态上就得到满足的欲望",
 'meaning',"As line 228 index 1.")
add(229,2,'where.zh',"恰在路径到达一个规律不再改变、又满足所欲的状态之处",
 "恰当轨道到达一个律所不变、又满足所欲的状态",
 'meaning',"As line 228 index 2.")

# ---- declarations ----
add(201,0,'declarations',None,
 json.dumps(["Becoming.Accretion.never_ceases","Becoming.Accretion.unceasing","Becoming.Accretion.rises","Becoming.Accretion.never_falls"],ensure_ascii=False),
 'witness',"The where says the level rises at every step and never falls. Those are Becoming.Accretion.rises and Becoming.Accretion.never_falls (Change.lean; both are in the record's declarations), and neither was named.")
add(253,2,'declarations',None,
 json.dumps(["Becoming.«生»","Becoming.«有前»","Becoming.«一之生»","Becoming.«生于粗则生于细»","Becoming.«四相无自立»","Becoming.«亡于细者不必亡于粗»"],ensure_ascii=False),
 'witness',"'What begins under a coarser class begins under every finer one, not conversely': no Lean statement of the converse failure for beginning was found in Grammar.lean, and «亡于细者不必亡于粗» is about ending. The converse failure for beginning is «四相无自立» at a chain (the pot begins under «静» and abides, so does not begin, under «一»), which should be named. That instance itself is argued, as in index 0.")

# ---- terms ----
add(45,0,'where.zh',"凡与之到那一步一致的历程都在这话之外",
 "凡与之到那一步一致的运行都在这话之外",'term',"Record: 运行 for run (the en's 'course').")
add(45,2,'where.zh',None,
 "这话之不应验能否由有限的历史显示：若有一个附着于所言而在其外的运行，所言不可否证；由每一项都由有限前缀定下的测试构成的所言，在 Markov 原则下可否证。说明了时间的话属后一种；未说明时间、读作终将发生的话属前一种。",
 'term',"Record's terms: 可否证 (not 可反驳), 运行, 测试 (not 检验), 'Markov 原则'. The meaning is right.")
add(98,1,'where.zh',None,
 "在配置返回、且在那里取了另一个动作，或者动作与隐藏之物错开变化的情形：记录固定另一个动作在那里的结果，并能排除“由动作决定结果”的模型。",
 'term',"The meaning is right. Terms are corrected to the record's: 配置, 返回, 动作 (the zh's 步/步骤 for 'move' collides with 'step'), 固定 (确定 collides with 'determined').")
add(128,2,'where.zh',"同类中是否有成员给该类所消耗的条件补充",
 "同类中是否有成员给予该类所消耗的条件",'term',"Record: 给予 (to give to a condition), not 补充.")
add(179,0,'where.zh',"在只有活动的形构才给出、且活动需要支撑之处：一个在某一步其构成不能满足其所需支撑的种类",
 "在只有活跃形成给予、且活动需要支持之处：一个在某一步其构成不能满足其所需支持的种类",'term',"Record: 活跃形成 给予, 支持 (not 形构 给出, 支撑).")
add(179,2,'where.zh',None,
 "决定的是活动是否需要支持（且只有活跃形成给予）：在这一前提下，一个关系项从之而来的形成，在它降生的那一步是受支持的。",
 'term',"Record: 支持, 活跃形成, 给予, '一个关系项跨一步从之而来的形成在该步被支持'. The meaning is right.")
add(184,1,'where.zh',"若每一步立着的东西都列在清单上，且从某一步起每一步都在耗减",
 "若所立者每一步都被列出，且从某一步起每一步所立者都在衰减",'term',"Record: 所立者, 被列出, 衰减. The zh also left unclear what runs down; the correction makes it what stands.")
add(190,2,'where.zh',"哪一类才是恰当的，记录没有表明。",
 "哪一类才有依据，记录没有表明。",'term',"In house usage 恰当 means 'exactly where' (as the record's rests_iff zh). Using it for 'warranted' invites a misreading as an exact condition.")
add(201,0,'where.zh',None,
 "一个无尽的世界：每一步都有新的形成生起，而从无一个止息（Accretion）：这是一个无限家族，其中一个水平每一步都上升，从不下降。",
 'term',"Record (counterexample zh): '无限家族：不断有新的形成生起而没有一个止息'; 形成 / 生起 / 家族, not 形构 / 生成 / 族.")
add(228,0,'where.zh',"无论何种规律，路径静止的任何一步都满足不了它",
 "无论何种律，轨道停息的任何一步都满足不了它",'term',"Record: 律, 轨道, 停息 ('在任何律之下，轨道停息的步不满足它').")
add(229,0,'where.zh',"无论何种规律，路径静止的任何一步都满足不了它",
 "无论何种律，轨道停息的任何一步都满足不了它",'term',"As line 228 index 0.")
add(232,1,'where.zh',"在一条确定的定律下",
 "在一条确定的律下",'term',"Record: 确定的律.")

order={'meaning':0,'premise':1,'quantifier':2,'witness':3,'term':4,'style':5}
F.sort(key=lambda x:(order[x['kind']],x['line'],x['index']))
with open(base+'zh-read.jsonl','w') as f:
    for x in F: f.write(json.dumps(x,ensure_ascii=False)+'\n')
print(len(F), sorted(set((x['line'],x['index']) for x in F)).__len__())
