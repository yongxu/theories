import json, sys

D = sys.argv[1]
P = D + '/draft/links.jsonl'
C = D + '/changes.jsonl'
rows = [json.loads(l) for l in open(P, encoding='utf-8')]
ch = {c['line']: c for c in (json.loads(l) for l in open(C, encoding='utf-8'))}
zh_changed = []


def zh_swap(i, entry_idx, old, new):
    w = rows[i - 1]['situations'][entry_idx]['where']
    assert old in w['zh'], (i, old)
    w['zh'] = w['zh'].replace(old, new)
    zh_changed.append((i, old, new))


PART = {
45: "The answer to \"How shall we know the word the LORD has not spoken?\": \"when a prophet speaks in the name of the LORD and the thing does not happen and does not come, that is the word the LORD has not spoken\" (18:21-22), read as a general claim over every word a prophet speaks: where the thing does not come, its not coming can be known. For a word that names its time or horizon, read as tests each fixed by a finite prefix, the reading is refutable given Markov's principle (Becoming.refutable_passes, Becoming.Refutable): once the time has passed without the thing, every course agreeing up to it lies outside the word, and its not coming is shown. For a word that names no time, read as the thing's occurring at some step, in the process of all sequences the run on which it never comes agrees at every horizon with a run on which it comes later (Becoming.Sequences.splice_agree), so eventual occurrence is not refutable (Becoming.Sequences.eventually_not_refutable, Becoming.not_refutable_of_adheres) and no finite stretch shows that it did not come.",
128: "同則不繼, read with its sentence's gloss 以同裨同，盡乃棄矣 (adding the same to the same, it is used up and cast aside): a list whose members are all of one kind, consuming one condition, does not go on. Where the list is closed under feeding, the condition balances and is positively taken from at each step, and no member gives to the condition its kind consumes, the level after n steps of uptake is at most the start less n, so the list does not go on past its starting stock (Becoming.WhatLasts.list_stock_bound), and a lasting list holds two members consuming different conditions (Becoming.WhatLasts.lasting_composition_two_needs). Where the same feeds the same and loses nothing, each member restoring to the condition all it takes, the record's premises admit the list (a member's feeder may be itself; Becoming.WhatLasts.members_given_from_within) and balance keeps its level, so it goes on past its starting stock: a case against the saying, by a witness argued, not stated in Lean.",
179: "Those not so constituted perished and still perish, as Empedocles says of the man-faced ox-progeny (Physics II.8, 198b29-32), the clause Aristotle reports of the view he then rejects; 'so' refers back to being suitably constituted, read as constituted to meet one's support, and perishing is read as leaving no descendant. Where only active formations give and activity needs support, a formation unsupported at a step leaves no descendant across it (Becoming.Flow.unsupported_childless, Becoming.Flow.DescendsAt.supported; premise witness Becoming.Drawdown.same_unsupported). Where activity does not need support, in the record's example Unchecked, a parent whose need exceeds its pool's level still gives to a descendant across the step, and the descendant inherits its dependence and need (Becoming.Unchecked.unchecked).",
228: "Desire is never stilled by enjoying what it desires (Manu 2.94, first half), read as an always-claim over every desire (kāma) enjoyed, being stilled read as the seeking coming to rest with its target met. Where the desire's target is more than now (a quantity of one's own rising across the step), no step at which the course rests meets it, under any law (Becoming.Law.more_never_rests, Becoming.SeekingRuns.more_never_rests; premise witness Becoming.succ_more). Where, under a determined law, what is desired is met at a state the law leaves unchanged, the course stays at that state and meets the target at every step (Becoming.Law.fixed_rests), so enjoyment brings desire to rest, by a witness argued, not stated in Lean; under a determined law, seeking comes to rest with its target met exactly where the course reaches such a state (Becoming.Law.rests_iff).",
229: "Desire is never stilled by enjoying what it desires (Ādiparvan 1.80.9d *840.1, Yayāti speaking after a thousand years of enjoyment), read as an always-claim over every desire (kāma) enjoyed, being stilled read as the seeking coming to rest with its target met. Where the desire's target is more than now (a quantity of one's own rising across the step), no step at which the course rests meets it, under any law (Becoming.Law.more_never_rests, Becoming.SeekingRuns.more_never_rests; premise witness Becoming.succ_more). Where, under a determined law, what is desired is met at a state the law leaves unchanged, the course stays at that state and meets the target at every step (Becoming.Law.fixed_rests), so enjoyment brings desire to rest, by a witness argued, not stated in Lean; under a determined law, seeking comes to rest with its target met exactly where the course reaches such a state (Becoming.Law.rests_iff).",
184: "Politics I.9, 1256b40-1257a1: there is another kind of acquisition, rightly called the art of wealth-getting, through which there seems to be no limit of wealth and acquisition (οὐδὲν δοκεῖ πέρας εἶναι πλούτου καὶ κτήσεως), read with 1257b28, that of this art there is no limit to its end, and 1257b33-34, that all money-makers increase their coin without limit. πέρας πλούτου is left open between no bound to the target the seeker pursues (more than now) and no bound to the amount that can be had. Under both readings the saying holds on a course on which the amount rises at every step, as counting on does (Becoming.succ_more); and a seeking whose target is more than now is met at no step at which its course rests, in any world (Becoming.Law.more_never_rests), so no situation fails under both readings. Under the amount reading alone a law proves a case against it, where what stands is listed at each step and runs down at every step from some step on (Becoming.Flow.more_exhausted); that case, and what decides it, are kept in the note. That the money-maker holds such a target is a recognition, and the law carries no part of Aristotle's blame of limitless acquisition.",
260: "生生不息论 chapter 19 (withheld, read at its locator in the stored file): a good act makes the next good act easier, a bad act the next bad one, with 行成习 (act forming habit) left open between the count of one's own acts and any update that follows a choice. Under both readings, for a chooser over two policies whose rule is read from the count of its own choices, weighted by a standing score, with the rule in force read from the counts, choosing a policy by a rule favouring it strictly raises that policy's share (Becoming.ChoiceCountCapture.choose_rises_strictly), and the rule is monotone in the share (Becoming.ChoiceCountCapture.weighted_reads), so the next choice of it is favoured at least as much. Under the reading of any update alone a law proves a case against it, a chooser whose counts are updated from the posterior under a standing score favouring the other policy, whose chosen share falls strictly (Becoming.ChoiceCountCapture.posterior_count_falls); that case is kept in the note. The law neither proves nor denies the chapter's further claims (acts shaping others and the world, rules and institutions, one structure with 生生), nor 善 and 恶 as values.",
}
for i, p in PART.items():
    rows[i - 1]['part'] = p
    ch[i]['what'] = ch[i]['what'].rstrip('.') + '. Part reworded to the new relation.'

# 128: note and fails entry
d = rows[127]
old = "The row's session had read the lossless pair of one kind (each member restoring all it takes) as excluded by the gloss 盡乃棄矣."
new = ("The row's session had first kept scope, reading 盡乃棄矣 as the saying's own condition and so the lossless pair of one kind "
       "(each member restoring all it takes) as excluded by it; that reading is withdrawn, since 盡乃棄矣 is what the saying claims follows "
       "from 以同裨同, not its condition.")
assert old in d['note']
d['note'] = d['note'].replace(old, new)
f = d['situations'][1]
f['where'] = {
    'en': "Members all of one kind, the same feeding the same (以同裨同), in a list that loses nothing: each member restores to the condition they consume all it takes. The record's premises admit such a list (a member's feeder may be itself), and balance keeps its level where it was, so it goes on past its starting stock. The gloss's 盡 (used up) is what the saying claims of such a list, not a condition of its terms. The witness is argued, not stated in Lean.",
    'zh': "成员都是同一类，以同补同（以同裨同），而且这个列表毫无损失：每个成员都把从所消耗的条件中汲取的全部补回去。记录的前提容许这样的列表（成员的供给者可以是它自己），收支平衡使它的水平保持不变，所以它撑过了起始存量。原句解释中的“盡”（用尽），是说法对这种列表所主张的结果，不是它所用之词的条件。此见证是论证得出的，未在 Lean 中陈述。"}
zh_changed.append((128, "成员都是同一类，以同补同（以同裨同）：每个成员给予自己所消耗的条件的，与它汲取的一样多，毫无损失。…原句解释中的“盡”（用尽），是说法对这种列表所说的话，即它主张的结果，不是它所用之词的条件；此见证是论证的，未在 Lean 中陈述。", f['where']['zh']))
ch[128]['what'] = ch[128]['what'].rstrip('.') + "; the fails entry's where now says plainly that the pair loses nothing and that the witness is argued; the note says the row's first reading (scope) is withdrawn."
ch[128]['sure'] = False

# Chinese
zh_swap(183, 1, '在说法自身的条件之外（这些条件把“出于天性”给作正当，把属于他人给作一种地位）：',
        '在说法自身的条件之外（这些条件把“出于天性”当作正当，把属于他人当作一种地位）：')
zh_swap(98, 2, '在说法自身的条件（只观察到相伴）之外：', '在说法自身的条件之外（其条件是只观察到二者相伴）：')
zh_swap(45, 1, '在这个过程中，事永不到来的历程只有每一步皆为 false 的那一条运行，在它上面，不应验永远得不到显示。',
        '在这个过程中，此事永不到来的历程只有一条，即每一步都为 false 的运行；在这条运行上，这话的不应验永远得不到显示。')
c = rows[228]['credits']
old229 = c['zh']
c['zh'] = c['zh'].replace('迅行王', '耶亚提（Yayāti）')
zh_changed.append((229, old229, c['zh']))
for i in (45, 98, 183, 229):
    ch[i]['what'] = ch[i]['what'].rstrip('.') + '. Chinese of one sentence revised on second look.'

with open(P, 'w', encoding='utf-8') as fh:
    for d in rows:
        fh.write(json.dumps(d, ensure_ascii=False) + '\n')
with open(C, 'w', encoding='utf-8') as fh:
    for i in sorted(ch):
        fh.write(json.dumps(ch[i], ensure_ascii=False) + '\n')
for z in zh_changed:
    print(z[0]); print(' OLD', z[1]); print(' NEW', z[2])
