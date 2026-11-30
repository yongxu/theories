import json, sys, re
D = "/Users/ren/theories/.claude/worktrees/ur2-v6-20261201/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ur-unlinked-sayings-2026-11-30/v7"
pk = {json.loads(l)["line"]: json.loads(l) for l in open(D + "/read-packet.jsonl")}

def get(line, field):
    d = pk[line]
    m = re.match(r"situations\[(\d+)\]\.(.*)", field)
    if m:
        s = d["situations"][int(m.group(1))]
        path = m.group(2)
    else:
        s = d; path = field
    for p in path.split("."):
        s = s[p]
    return s

F = []
def add(line, field, old, new, kind, reason):
    val = get(line, field)
    if isinstance(val, str):
        assert old in val, (line, field, old[:60])
    else:
        assert json.dumps(val, ensure_ascii=False) == old, (line, field, json.dumps(val, ensure_ascii=False), old)
    F.append({"line": line, "field": field, "old": old, "new": new, "kind": kind, "reason": reason})

# ---------- 128 ----------
add(128, "situations[1].where.en",
 "in a list that loses nothing: each member restores to the condition they consume all it takes. The record's premises admit such a list (a member's feeder may be itself), and balance keeps its level where it was, so it goes on past its starting stock.",
 "in a list meeting the record's premises (closed under feeding, the consumed condition balancing over the stretch, each member requiring it, present and taking a positive amount from it at every step of a stretch longer than its starting level), the members giving back to it what is taken. The record's premises admit such a list (a member's feeder may be itself; Becoming.WhatLasts.members_given_from_within), and on every course of it the list goes on past its starting stock, as those premises state: the law assumes the lasting there, and the argued witness shows that a list of one kind can meet them.",
 "extent",
 "Extent every over 'a list that loses nothing, each member restoring all it takes' is wider than anything proved or argued: restoring all it takes keeps the level only if nothing outside the list takes (closure under feeding constrains givers, not takers; taken is the total over all present formations, Flow.taken), and a kept level is not lasting: a lossless one-kind list whose members are present for one step does not go on past its starting stock. Going on past the starting stock is exactly the premises 'consumes' and 'beyond' of members_given_from_within, so the class on which every course fails is the class meeting those premises, and there the failure is assumed, the witness doing the work. (If a fails side whose class premise states the saying's failure is not admissible, the alternative is extent some on the argued witness; see the reply.)")
add(128, "situations[1].where.zh",
 "而且这个列表毫无损失：每个成员都把从所消耗的条件中汲取的全部补回去。记录的前提容许这样的列表（成员的供给者可以是它自己），收支平衡使它的水平保持不变，所以它撑过了起始存量。",
 "而且这个列表满足记录的前提（在供给下闭合；所消耗的条件在区间内收支平衡；每个成员在长于该条件起始水平的区间的每一步都需要它、在场并从中汲取正量），成员把所取的给回这个条件。记录的前提容许这样的列表（成员的供给者可以是它自己；Becoming.WhatLasts.members_given_from_within），在它的每一条历程上，列表都撑过了起始存量，正如这些前提所陈述：定律在那里假定了持久，论证的见证表明同一类的列表能满足这些前提。",
 "extent", "As in the English: the Chinese carries the same overreach (收支平衡使它的水平保持不变，所以它撑过了起始存量).")
add(128, "situations[1].where.en",
 "The gloss's 盡 (used up) is what the saying claims of such a list, not a condition of its terms.",
 "盡 (used up), in Shi Bo's next sentence 若以同裨同，盡乃棄矣, is what the saying claims of such a list, not a condition of its terms.",
 "term",
 "以同裨同，盡乃棄矣 is not a gloss: it is Shi Bo's own next sentence in the speech (main text of guoyu-16-zhengyu.json, governed by 若, parallel to 以他平他謂之和，故能豐長而物歸之). The gloss is Wei Zhao's commentary (裨，益也。同者，謂若以水益水，水盡乃棄之，無所成也). Calling the speaker's own words a gloss misplaces whose claim 盡 is.")
add(128, "situations[1].where.zh",
 "原句解释中的“盡”（用尽），是说法对这种列表所主张的结果，不是它所用之词的条件。",
 "史伯接下来那句“若以同裨同，盡乃棄矣”中的“盡”（用尽），是说法对这种列表所主张的结果，不是它所用之词的条件。",
 "term", "Same as the English: 盡乃棄矣 is Shi Bo's own sentence, not an explanation (解释) of the saying.")
add(128, "situations[1].witness.detail",
 "Every list of one kind whose members restore all they take keeps its level by balance alone (level after a step = level before − taken + given).",
 "Every list of one kind meeting the record's premises goes on past its starting stock, since those premises (presence and positive uptake at every step of a stretch longer than the starting level) state it; this witness shows that a list of one kind, the same feeding the same, can meet them. Here F = {g1, g2} and C = {c}, so nothing outside the list takes or gives.",
 "witness",
 "The witness itself checks premise by premise against members_given_from_within (closed: only g1, g2 exist and give; balances: 1 + 2 = 1 + 2 on each step of the stretch; consumes: each requires c, is present and takes 1 at both steps; beyond: level 1 < length 2). Its last general sentence is false as stated: restoring all they take keeps the level only where no non-member takes, and a kept level does not by itself make the list go on; the flow must also be specified at every step for FedClosed, which a two-element F secures.")
add(128, "part",
 "and balance keeps its level, so it goes on past its starting stock: a case against the saying, by a witness argued, not stated in Lean.",
 "and, meeting those premises (presence and positive uptake over a stretch longer than the starting level), it goes on past its starting stock: a case against the saying, by a witness argued, not stated in Lean.",
 "meaning", "Same overreach as the fails entry: balance with full return keeps a level; going on past the starting stock is the record's premise, met by the witness.")
add(128, "part",
 "read with its sentence's gloss 以同裨同，盡乃棄矣 (adding the same to the same, it is used up and cast aside)",
 "read with Shi Bo's next sentence 若以同裨同，盡乃棄矣 (if one adds the same to the same, it is used up and cast aside)",
 "term", "Not a gloss: the speaker's own next sentence (main text); the gloss is Wei Zhao's.")
add(128, "credits.en",
 "which the gloss says is used up and cast aside.",
 "which Shi Bo's next sentence says is used up and cast aside (若以同裨同，盡乃棄矣).",
 "term", "Not a gloss: Shi Bo's own words.")
add(128, "credits.zh",
 "原句的解释说这样就会用尽而被抛弃。",
 "史伯接下来那句说这样就会用尽而被抛弃（若以同裨同，盡乃棄矣）。",
 "term", "Not an explanation of the sentence: Shi Bo's own next sentence.")
add(128, "note",
 "The saying states one case of the record's claims:",
 "The first reader read the saying as one case of the record's claims (scope, withdrawn under version 7 below):",
 "style", "The note's first sentences give the superseded scope reading in the present tense, ahead of the version 7 sentence that contradicts them.")
add(128, "note",
 "the record does not exclude a member feeding its own condition (law 1 allows a feeder that is itself), so that reading falls outside these premises.",
 "the record does not exclude a member feeding its own condition (law 2 allows a feeder that is itself), so that reading falls outside the premises of the plural laws; that is the first reader's restriction, and under version 7 it is a fails side, since the record's premises admit such a list (Becoming.WhatLasts.members_given_from_within).",
 "term", "The feeder that may be itself is law 2 of the record (members_given_from_within), not law 1 (withinJoint/givenFromWithin). And 'falls outside these premises' read as current contradicts the version 7 map, where the same feeding the same is inside the record's premises and is the fails side.")
add(128, "note",
 "同 means the same of a pair that restores what it takes, so 盡 is the saying's claimed outcome, not its condition, and the pair is a fails side.",
 "同 applies to a pair of one kind that restores what it takes as well as to one that does not, its sense saying nothing of being used up, so 盡 is the saying's claimed outcome, not its condition, and the pair is a fails side.",
 "style", "As written the clause says 同 means 'the same of a pair that restores what it takes', which is not what is meant: the point is that denying 盡 does not use 同 in another sense (version 7's test).")

# ---------- 260 ----------
add(260, "situations[0].where.en",
 "each choice of a policy by a rule favouring it strictly raises that policy's share, and the rule is monotone in the share, so the next choice of it is favoured at least as much.",
 "each choice of the first policy by a rule favouring it strictly raises its share (Becoming.ChoiceCountCapture.choose_rises_strictly; the second policy's case is the same with the counts exchanged), and the rule is monotone in the share (Becoming.ChoiceCountCapture.weighted_reads); since a weighted rule that favours a policy gives it a positive weight (κo · other ≤ κc · carrier with other and κo positive forces κc positive), that policy's weighted count rises strictly while the other's stays, so the next choice of it is favoured strictly more. The strict step is argued from the definition of the weighted rule, not stated in Lean; a second reader checks it.",
 "meaning",
 "易 (easier) is a strict comparative, and version 7 says a holds side needs the saying's whole claim proved there, a part never being a holds side. The note concedes 'strictly easier it does not', which as written would make this entry a part and leave no holds side (divergence, not scope). The strict step does hold in the class, by arithmetic: a weighted rule favouring the first policy has κc·carrier ≥ κo·other > 0, so κc > 0 and κc·(carrier+1) > κc·carrier; for the second, κo > 0 always. Also choose_rises_strictly is stated for the first policy only; 'a policy' needs the exchange said. Reading 易 as 'at least as much' because the Lean states that is choosing the reading a law fits, which step 2 forbids.")
add(260, "situations[0].where.zh",
 "按偏向某策略的规则每选一次该策略，该策略的份额就严格上升，而规则随份额单调变化，所以下一次选它至少同样受偏向。",
 "按偏向第一策略的规则每选一次第一策略，它的份额就严格上升（第二策略交换计数后亦然），而规则随份额单调变化；偏向某策略的加权规则给它正的权重，所以该策略的加权计数严格上升而另一策略的不变，下一次选它严格更受偏向。这严格的一步由加权规则的定义论证得出，未在 Lean 中陈述，由第二读者核对。",
 "meaning", "As in the English.")
add(260, "part",
 "so the next choice of it is favoured at least as much.",
 "so the next choice of it is favoured strictly more (the strict step argued from the definition of the weighted rule: a weighted rule favouring a policy gives it a positive weight; not stated in Lean).",
 "meaning", "易 is strict; see the holds entry.")
add(260, "note",
 "易 (easier) is read as favoured at least as much, which is what the record proves; strictly easier it does not.",
 "易 (easier) is read as favoured strictly more: the share's strict rise is proved (Becoming.ChoiceCountCapture.choose_rises_strictly), the rule's monotonicity is proved (Becoming.ChoiceCountCapture.weighted_reads), and the strict rise of the favoured policy's weighted count follows from the definition of the weighted rule, a rule favouring a policy giving it a positive weight: argued, not stated in Lean, and checked by a second reader.",
 "meaning", "As written the note admits the holds entry proves less than the saying claims, which under version 7 makes it a part and no holds side; the strict step is available by argument.")
add(260, "note",
 "The map below, the re-reader's, says where each reading holds and fails;",
 "The per-reading map, the re-reader's, given later in this note, says where each reading holds and fails;",
 "style", "Version 6 sentence pointing to a map 'below' that version 7 moved into the note.")

# ---------- 228 / 229 ----------
for ln in (228, 229):
    add(ln, "situations[0].where.en",
     "A desire whose target is more than now (a quantity of one's own rising across the step): under any law,",
     "A desire whose target is more than now (a quantity of one's own rising across the step), enjoyed, its target met across some step: under any law,",
     "premise",
     "Version 7: a saying never holds in a situation where the matter it speaks of never arises. Enjoyment is the matter (upabhoga); a course on which the more-than-now target is never met has no enjoyment, yet the entry claims extent every over it. Restricting to courses on which the target is met at some step keeps extent every (more_never_rests holds at every step of every orbit) and the premise witness succ_more meets it (met at every step).")
    add(ln, "situations[0].where.zh",
     "所欲是“比现在更多”（自身某个量在这一步上升）的欲望：",
     "所欲是“比现在更多”（自身某个量在这一步上升）、且在某一步得到满足（被享用）的欲望：",
     "premise", "As in the English.")
    add(ln, "situations[1].where.en",
     "A desire whose target is met at a state the law leaves unchanged: the course reaches that state, stays there and meets the target at every step, so enjoyment brings it to rest.",
     "Under a determined law, a desire whose course reaches a state the law leaves unchanged that meets its target: from that step on the course stays at that state and meets the target at every step, so enjoyment brings it to rest.",
     "premise",
     "That the course reaches the fixed state is a premise (the right side of Becoming.Law.rests_iff), not a consequence: a desire whose target is met at some fixed state the orbit never reaches does not rest. Fixed_rests starts at the state; rests_iff (determined law) gives rest from the step it is reached on, so 'at every step' holds from that step on. The argued witness (next = id on Nat, start 1, target x = 1) checks: next 1 = 1, target 1; it starts at the state.")
    add(ln, "situations[1].where.zh",
     "所欲在律所不变的某个状态上就得到满足的欲望：路径到达那个状态后停在那里，每一步都满足所欲，所以享用使它止息。",
     "在确定的律下，路径到达一个律所不变、又满足所欲之状态的欲望：从那一步起路径停在那里，每一步都满足所欲，所以享用使它止息。",
     "premise", "As in the English.")
add(228, "credits.en",
 "the verse says enjoyment never stills desire, and its second half that desire grows by it, like fire fed with ghee.",
 "the verse says enjoyment never stills desire (its second half, that desire grows by it like fire fed with ghee, is another claim, a mechanism the record leaves unmodelled).",
 "meaning", "credits is what this saying says brings its outcome; the second half of the verse is another claim (the note says so), not this saying's credit.")
add(228, "credits.zh",
 "偈颂说享用从不能平息欲望，后半句又说欲望因享用而增长，如火得酥油。",
 "偈颂说享用从不能平息欲望（后半句说欲望因享用而增长，如火得酥油，是另一主张，记录未对这一机制建模）。",
 "meaning", "As in the English.")
add(229, "credits.en",
 "Yayāti's line says enjoyment never stills desire, which grows by it like fire fed with ghee, as he found after a thousand years of enjoyment.",
 "Yayāti's line says enjoyment never stills desire (that desire grows by it like fire fed with ghee is the verse's second half, another claim; that he found it so after a thousand years is his recognition).",
 "meaning", "The saying is the first half; the growing is another claim and the thousand years a recognition the note sets aside. credits should carry only what this saying credits.")
add(229, "credits.zh",
 "耶亚提（Yayāti）的话说享用从不能平息欲望，欲望因享用而增长，如火得酥油；这是他享用了一千年之后所发现的。",
 "耶亚提（Yayāti）的话说享用从不能平息欲望（欲望因享用而增长、如火得酥油，是偈颂后半的另一主张；他享用一千年后才发现如此，是他的认定）。",
 "meaning", "As in the English.")
add(228, "note",
 "Recognition set aside: that kāma is a target of the form more than now.",
 "The first reader set aside as a recognition that kāma is a target of the form more than now (withdrawn under version 6, below).",
 "style", "Present-tense head of a reading the note itself withdraws; under the current map kāma is not restricted to more than now.")
add(229, "note",
 "Recognition set aside: that Yayāti's desire is a more-than-now target.",
 "The first reader set aside as a recognition that Yayāti's desire is a more-than-now target (withdrawn under version 6, below).",
 "style", "As for line 228.")

# ---------- 179 ----------
add(179, "note",
 "a parent with need 2 over a pool at level 0,",
 "a parent with need 2 over a pool at level 1,",
 "witness", "Unchecked.web sets the pool's level to 1 at every step; unchecked states web.level 0 .pool + 0 < web.need 1 .child .pool, that is 1 < 2. The record's counterexample also says level one.")
add(179, "situations[0].where.en",
 "a kind not constituted to meet its support at a step leaves no descendant across it.",
 "a formation unsupported at a step (not constituted to meet its support there) leaves no descendant across it.",
 "term", "Becoming.Flow.unsupported_childless is about a formation g with ¬ W.Supported t g; the record defines no kind, and the fails entry already says formation. A map's where uses the law's own terms.")
add(179, "situations[0].where.zh",
 "一个在某一步其构成不能满足其所需支持的种类，不会跨过这一步留下后代。",
 "一个在某一步不受支持（其构成不能满足其所需支持）的形成，不会跨过这一步留下后代。",
 "term", "As in the English.")
add(179, "note",
 "Restricted to the law's premises, a kind not constituted to meet its support does not continue through descent: entailed, and only one of the record's laws, so scope.",
 "The first reader: restricted to the law's premises, a kind not constituted to meet its support does not continue through descent: entailed, and only one of the record's laws, so scope (superseded under version 7, below).",
 "style", "Present-tense head giving the superseded relation.")

# ---------- 45 ----------
add(45, "situations[0].where.en",
 "A word that names its time or horizon, so that its reading is fixed by the history up to that step:",
 "A word that names its time or horizon, so that its reading is made of tests each fixed by the history up to their step, given Markov's principle (supplied classically in the periphery):",
 "premise", "Becoming.refutable_passes takes Markov as a hypothesis and ByPrefixes as the second; the entry claims extent every over the class it proves, so both premises belong in the where. (For a word naming one time N a direct argument needs no Markov, as the witness says, but that argument is not a declaration.)")
add(45, "situations[0].where.zh",
 "说明了时间或期限的话，其所言由到那一步为止的历史就已定下：",
 "说明了时间或期限的话，其所言由每一项都由到其那一步为止的历史定下的测试构成，在 Markov 原则下（外围以经典推理提供）：",
 "premise", "As in the English.")

# ---------- 98 ----------
add(98, "situations[0].where.en",
 "Where configurations never return, each met once: at each configuration the run passes, the record fixes the outcome of no move other than the one taken there.",
 "In a determined process with two different configurations, where configurations never return, each met once: at each configuration the run passes, the record (relative to determinacy) fixes the outcome of no move other than the one taken there.",
 "premise", "Becoming.Run.not_fixes_other_of_new has the hypotheses Determined P and two configurations x ≠ y; without them a never-returning run can fix another move (a process with one configuration fixes every move's outcome). The argued premise witness meets both, so only the where drops them.")
add(98, "situations[0].where.zh",
 "在配置从不返回、每个配置只遇到一次之处：在运行经过的每个配置上，记录不固定在那里所取动作以外任何动作的结果。",
 "在一个确定、且有两个不同配置的过程中，在配置从不返回、每个配置只遇到一次之处：在运行经过的每个配置上，记录（相对于确定性）不固定在那里所取动作以外任何动作的结果。",
 "premise", "As in the English.")
add(98, "note",
 "The saying is a can-claim of a negation, so the map keeps what decides, return, as an exactly-where",
 "The saying is a plain general claim of a negation, read by step 2's quantifier rule as a never-claim (observation never shows that the burning occurs by the fire, nor that there is no other cause; no tendency is marked): its holds entries have extent every, and it stays scope only because return, where (relative to determinacy) a record does fix what the other move does, lies outside its own condition. The map keeps what decides, return, as an exactly-where",
 "quantifier", "ولا تدل على الحصول بها is a plain general negative, not 'may fail to show'. Reading it as a can-claim weakens it and makes the outside placement look idle; read as a never-claim, the outside placement is what keeps the link from situational, and should be said. PROCESS licenses decides entries in a scope link only for a can-claim, so under this reading the decides entry stands as the boundary of the outside placement, a case version 7 does not name (see the reply).")

# ---------- 183 / 319 ----------
add(183, "situations[0].where.en",
 "a description of capacities, which does not read the valuation, does not entail that standing,",
 "a description of capacities, which does not read the valuation and holds at those capacities, does not entail that standing,",
 "premise", "Independent.not_entails_dep concludes ¬ law d v from global entailment and ¬ Target d v₀: it is about a law that holds at d. A description that does not hold there entails anything vacuously; the satisfiability premise must be in the where.")
add(183, "situations[0].where.zh",
 "对能力的描述不读取评价，它不蕴涵这一地位，",
 "对能力的描述不读取评价、且在这些能力下成立，它不蕴涵这一地位，",
 "premise", "As in the English.")
add(319, "situations[0].where.en",
 "Read as the source reads it, fire power as Han's legitimate standing: the cycle of the phases, a statement that does not read who has standing, does not entail it, since at the same cycle a valuation can withhold it.",
 "Read as the source reads it, a phase's power as the successor's legitimate standing: an order of succession through the cycle of the phases, a statement that does not read who has standing and holds at that cycle, does not entail the standing, since at the same cycle a valuation can withhold it.",
 "premise", "Two things: the satisfiability premise of Independent.not_entails_dep (the statement holds at d) is dropped; and step 3 says a map's where uses the law's terms and names no actual bearer, while this names Han (the witness may name it).")
add(319, "situations[0].where.zh",
 "按出处的读法，火德是汉朝正统的地位：五行相生之序是一个不读取谁有地位的陈述，它不蕴涵这一地位，",
 "按出处的读法，某一德是继承者的正统地位：五行相生的继承之序是一个不读取谁有地位、且在该循环下成立的陈述，它不蕴涵这一地位，",
 "premise", "As in the English.")
add(319, "situations[1].where.en",
 "which give fire power as Han's legitimate standing: Read as fire power only a place in the cycle,",
 "which give a phase's power as the successor's legitimate standing: Read as a phase's power only a place in the cycle,",
 "style", "A map's where names no actual bearer (step 3).")
add(319, "situations[1].where.zh",
 "这些条件把火德给作汉朝正统的地位）：若把火德只读作在循环中的位置",
 "这些条件把德给作继承者的正统地位）：若把德只读作在循环中的位置",
 "style", "As in the English.")

# ---------- 201 ----------
add(201, "part", "proved in law 9 with no further premise", "proved in law 10 with no further premise", "term",
 "In coming-and-ceasing-keep-pace Accretion is the record's law 10 (law 9 is standing_recurs_iff); the store numbers laws from one elsewhere in this packet (e.g. seeking-boundary law 4 = more_never_rests).")
add(201, "note", "It meets law 9's premises", "It meets law 10's premises", "term", "As for part.")
add(201, "note", "not a premise of law 9.", "not a premise of law 10.", "term", "As for part.")

# ---------- 184 ----------
add(184, "situations[1].where.en", "in any world, no rank of wealth", "under any law, no rank of wealth", "term",
 "Becoming.Law.more_never_rests is stated for the orbit of any next-state map (the record: 'under any law'); 'world' names the repository's World structure, which the theorem does not range over.")
add(184, "situations[1].where.zh", "无论在什么世界，", "无论在何种律下，", "term", "As in the English.")
add(184, "part", "is met at no step at which its course rests, in any world", "is met at no step at which its course rests, under any law", "term", "As for the holds entry.")
add(184, "note", "The map below says where each reading holds and fails; the failing case is the re-reader's argued witness, which a second reader checks.",
 "The map says where each reading holds and fails; the failing case, under the amount reading alone, is the re-reader's argued witness, given later in this note, which a second reader checks.", "style",
 "Version 6 sentence; under version 7 the failing case is in the note, not in the map.")

# ---------- stale 'map below' in divergence notes ----------
add(190, "note", "The map below says where each reading holds and fails; its witnesses are the re-reader's argued ones, which a second reader checks.",
 "The per-reading map, given later in this note, says where each reading holds and fails; its witnesses are the re-reader's argued ones, which a second reader checks.", "style",
 "The link carries no situations under version 7; 'below' points at nothing.")
add(232, "note", "The map below says where the readings that a law decides hold and fail;",
 "The per-reading map, given later in this note, says where the readings that a law decides hold and fail;", "style", "As for line 190.")
add(253, "note", "The map below, the re-reader's, says where the saying holds and fails by class;",
 "The per-reading map, the re-reader's, given later in this note, says where the saying holds and fails by class;", "style", "As for line 190.")

out = D + "/read.jsonl"
with open(out, "w") as f:
    for x in F:
        f.write(json.dumps(x, ensure_ascii=False) + "\n")
print(len(F), "findings written to", out)
