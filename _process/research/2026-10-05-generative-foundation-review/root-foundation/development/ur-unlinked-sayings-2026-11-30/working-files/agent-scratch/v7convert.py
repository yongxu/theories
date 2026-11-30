import json, sys, copy

D = sys.argv[1]
P = D + '/draft/links.jsonl'
rows = [json.loads(l) for l in open(P, encoding='utf-8')]
EXPECT = {45: 's-abrahamic-deut-prophecy', 98: 's-abrahamic-ghazali-causation', 128: 's-chinese-guoyu-zhengyu-harmony',
          179: 's-greek-aristotle-empedocles-oxen', 183: 's-greek-aristotle-slavery', 184: 's-greek-aristotle-acquisition',
          190: 's-greek-plato-river', 201: 's-greek-plato-regime-births', 228: 's-indian-manu-desire-fire',
          229: 's-indian-yayati-fire', 232: 's-indian-gita-ocean', 253: 's-indian-nyaya-produced',
          260: 's-science-project-karma-development', 319: 's-chinese-hanshu-han-fire'}
assert [i for i, d in enumerate(rows, 1) if 'situations' in d] == sorted(EXPECT)
for i, s in EXPECT.items():
    assert rows[i - 1]['saying'] == s, (i, s)

V7 = 'Version 7 (row UR2, 1 December 2026): '
BY = "row UR2's session, bringing the link's map to version 7"
changes = []


def note(d, text):
    d['note'] = d['note'].rstrip() + ' ' + V7 + text


def revise(d, old, why):
    d.setdefault('revised', []).append({'from': {'relation': old, 'wisdom': d['wisdom']}, 'by': BY, 'why': why, 'under': 'version 7'})


def change(i, old, new, what, why, sure):
    d = rows[i - 1]
    changes.append({'line': i, 'saying': d['saying'], 'wisdom': d['wisdom'], 'old_relation': old, 'new_relation': new,
                    'what': what, 'why': why, 'sure': sure})


def setx(e, extent, basis):
    e['extent'] = extent
    e['basis'] = basis


def outside(e, en, zh):
    e['holds'] = 'outside'
    e['where'] = {'en': en + ' ' + e['where']['en'], 'zh': zh + e['where']['zh']}


# ---------------------------------------------------------------- 45
d = rows[44]; s = d['situations']
setx(s[0], 'every', 'class')
setx(s[1], 'every', 'example')
s[1]['where']['en'] += ' In that process the only course on which it never comes is the run false at every step, and on it the failure is never shown.'
s[1]['where']['zh'] += '在这个过程中，事永不到来的历程只有每一步皆为 false 的那一条运行，在它上面，不应验永远得不到显示。'
s[2]['separates'] = [1, 2]
s[2]['form'] = 'sufficient'
d['credits'] = {'en': "The thing's not happening and not coming: the saying gives that as what shows the word is one the LORD has not spoken.",
                'zh': '所说之事没有发生、也没有到来：说法认为，这就显示那话不是耶和华所说的。'}
d['relation'] = 'situational'
revise(d, 'contrary-reading', "The map has a holds side (a word naming its time, every course, by refutable_passes) and a fails side (a word naming no time, the record's example Sequences.process); version 7 gives situational where a law of the case records proves the saying in some situation its own conditions describe.")
note(d, "the relation is situational, not contrary-reading. The map has a holds side, a word that names its time or horizon (every course of the class of readings made of tests each fixed by a finite prefix, given Markov's principle, Becoming.refutable_passes, with an argued premise witness), and a fails side, a word that names no time (the record's example in the process of all sequences, Becoming.Sequences.eventually_not_refutable); version 7's step 2 gives situational, not contrary-reading, where a law of the case records proves the saying in some situation its own conditions describe, and every word a prophet speaks in the LORD's name is within them. The saying credits the thing's not coming; on the fails side the thing does not come and nothing shows it, so that condition does not decide: what decides is whether the word's reading is fixed by finite prefixes, as a word naming its time is.")
change(45, 'contrary-reading', 'situational',
       'Holds entry: extent every, basis class (argued premise witness). Fails entry: extent every, basis example (Sequences.process). Decides: separates 1 and 2, form sufficient. Credits added: the thing not coming.',
       'Version 7: a holds side (extent every) and a fails side within the saying\'s own conditions give situational; step 2\'s G sentence gives situational, not contrary-reading, where a law proves the saying within its own conditions.',
       True)

# ---------------------------------------------------------------- 98
d = rows[97]; s = d['situations']
old_holds = s[0]
h1 = {'holds': 'holds',
      'where': {'en': 'Where configurations never return, each met once: at each configuration the run passes, the record fixes the outcome of no move other than the one taken there.',
                'zh': '在配置从不返回、每个配置只遇到一次之处：在运行经过的每个配置上，记录不固定在那里所取动作以外任何动作的结果。'},
      'law': 'experiment-needs-return',
      'declarations': ['Becoming.Run.not_fixes_other_of_new', 'Becoming.Run.not_fixes_of_untaken'],
      'extent': 'every', 'basis': 'class',
      'witness': {'kind': 'argued', 'detail': 'Premise witness: the process on the natural numbers with two moves, each sending n to n + 1; it is determined and has two different configurations (0 and 1). Its run from 0 passes 0, 1, 2, … and never returns, so at the configuration of any step n, for the move not taken there, the record up to any step fixes no outcome (Becoming.Run.not_fixes_other_of_new). Argued, not stated in Lean; a second reader checks each premise.'}}
h2 = {'holds': 'holds',
      'where': {'en': 'Where the move varies in step with something hidden that decides the outcome: the determined model in which the move decides the outcome admits every recorded step, read through the outcome, at every step, so the record never excludes it.',
                'zh': '在动作与决定结果的隐藏之物同步变化之处：按结果来读，“由动作决定结果”的确定模型在每一步都容许所记录的每一步，所以记录永远排除不了它。'},
      'law': 'experiment-needs-return',
      'declarations': ['Becoming.Confound.confounded', 'Becoming.Confound.misattributes'],
      'extent': 'every', 'basis': 'example',
      'witness': {'kind': 'lean', 'name': 'Becoming.Confound.confounded'}}
o = s[1]
outside(o, "Outside the saying's own condition, which is observing the conjunction only:", '在说法自身的条件（只观察到相伴）之外：')
o['where']['en'] += ' Taking the other move at a returned configuration, or varying the move against what is hidden, observes more than the conjunction.'
o['where']['zh'] += '在返回的配置上取另一个动作，或让动作与隐藏之物错开变化，所观察到的已不只是相伴。'
dec = s[2]
dec['form'] = 'exactly-where'
d['situations'] = [h1, h2, o, dec]
note(d, "the relation stays scope. The holds entry is split by its basis: where configurations never return, the class law Becoming.Run.not_fixes_other_of_new (extent every, with an argued premise witness); where the move varies in step with the hidden bit, the record's example Confound (Becoming.Confound.confounded, every step). The situation where the configuration returns and the other move is taken, or the move is varied against the hidden bit, was entered as where the saying fails; a scope link carries no fails, and that situation observes more than the conjunction, so it is now outside the saying's own conditions. The saying is a can-claim of a negation, so the map keeps what decides, return, as an exactly-where (a move's outcome is fixed exactly where it was taken there).")
change(98, 'scope', 'scope',
       'Holds entry split in two: configurations never returning (class, every, argued premise witness) and the Confound example (example, every). Former fails entry made outside. Decides kept, form exactly-where, no separates.',
       'Version 7: a scope link carries holds entries and, for a can-claim, decides entries, never fails; the returned or varied observation is outside the saying\'s condition of observing the conjunction only.',
       True)

# ---------------------------------------------------------------- 128
d = rows[127]; s = d['situations']
setx(s[0], 'every', 'class')
f = s[1]
f['where'] = {'en': "Members all of one kind, the same feeding the same (以同裨同): each member gives back to the condition they consume as much as it takes, with nothing lost. The record's premises admit such a list (a member's feeder may be itself), and its level stays where it was, so it goes on past its starting stock. The gloss's 盡 (used up) is what the saying says of such a list, its claimed outcome, not a condition of its terms; the witness is argued, not stated in Lean.",
              'zh': '成员都是同一类，以同补同（以同裨同）：每个成员给予自己所消耗的条件的，与它汲取的一样多，毫无损失。记录的前提容许这样的列表（成员的供给者可以是它自己），它的水平保持不变，所以撑过了起始存量。原句解释中的“盡”（用尽），是说法对这种列表所说的话，即它主张的结果，不是它所用之词的条件；此见证是论证的，未在 Lean 中陈述。'}
setx(f, 'every', 'class')
f['witness']['detail'] = f['witness']['detail'].replace('Argued, not stated in Lean;', 'Every list of one kind whose members restore all they take keeps its level by balance alone (level after a step = level before − taken + given). Argued, not stated in Lean;')
dec = s[2]
dec['separates'] = [1, 2]
dec['form'] = 'sufficient'
dec['where']['en'] += ' This is sufficient for the holds side; where members of the kind restore what the kind consumes, a list of one kind can last.'
dec['where']['zh'] += '这是成立一边的充分条件；若同类成员补回该类所消耗的，单一一类的列表也可以持久。'
d['credits'] = {'en': 'Sameness itself: adding the same to the same (以同裨同), which the gloss says is used up and cast aside.',
                'zh': '同本身：以同补同（以同裨同），原句的解释说这样就会用尽而被抛弃。'}
d['relation'] = 'situational'
revise(d, 'scope', "The lossless pair of one kind is a situation the saying speaks of: 盡 is what the saying says of the same feeding the same, not a condition of its terms (version 7, step 3: a situation is one the saying speaks of when its terms apply as the speaker means the terms, not as the speaker believes the situations are). With it as a fails side and the stock bound as a holds side, the map gives situational.")
note(d, "the relation is situational, not scope. The row's session had read the lossless pair of one kind (each member restoring all it takes) as excluded by the gloss 盡乃棄矣. Version 7 does not let it stand outside: its step 3 says 'A situation is one the saying speaks of when its terms apply as the speaker means the terms, not as the speaker believes the situations are', and 'what the speaker says of the situations it covers is belief'; its step 2 says 'A condition is the saying's own only where denying it would use the term in another sense'. In 以同裨同，盡乃棄矣, 以同裨同 is the condition and 盡乃棄矣 what follows it; 同 means the same of a pair that restores what it takes, so 盡 is the saying's claimed outcome, not its condition, and the pair is a fails side. The holds side is the class of lists of one kind none of whose members gives to what the kind consumes (Becoming.WhatLasts.list_stock_bound, extent every, with Becoming.WhatLasts.singleton_attains_bound as premise witness), and what decides, as a sufficient condition for the holds side, is that no member of the kind gives to the condition its kind consumes (Becoming.WhatLasts.members_fed_by_other_kinds). The saying credits sameness itself; sameness is met on the fails side too, so it does not decide: what decides is whether the same gives back what it consumes.")
change(128, 'scope', 'situational',
       'Holds: extent every, basis class. The lossless pair of one kind kept as a fails entry (extent every, basis class, argued witness), not made outside. Decides: separates 1 and 2, form sufficient. Credits added: sameness itself.',
       "Version 7 step 3: 'A situation is one the saying speaks of when its terms apply as the speaker means the terms, not as the speaker believes the situations are'; step 2: 'A condition is the saying's own only where denying it would use the term in another sense'. 盡 is the claimed outcome of 以同裨同, not a condition of 同, so the pair is one the saying speaks of; a holds side and a fails side give situational.",
       False)

# ---------------------------------------------------------------- 179
d = rows[178]; s = d['situations']
setx(s[0], 'every', 'class')
f = s[1]
f['where'] = {'en': "A world in which activity does not need support (the record's example Unchecked): a parent active beyond its support, its need above the pool's level, still gives to a descendant across the step, and the descendant inherits its dependence and need. A formation not constituted to meet its support leaves a descendant.",
              'zh': '一个活动不需要支持的世界（记录中的例子 Unchecked）：一个超出其支持而活跃的亲代（其所需高于池的水平），仍在这一步给予一个后代，后代承继它的依存与所需。构成不能满足其所需支持的形成，留下了后代。'}
setx(f, 'every', 'example')
dec = s[2]
dec['separates'] = [1, 2]
dec['form'] = 'sufficient'
d['credits'] = {'en': 'How a thing is constituted: those not suitably constituted perished and still perish.',
                'zh': '构成是否合宜：构成不合宜的，过去灭亡，现在也仍在灭亡。'}
d['relation'] = 'situational'
revise(d, 'scope', "The record's own Lean example Unchecked, a wall for unsupported_childless, meets its own declaration's premises and lies within the saying's own conditions, so version 7 makes it a case witness; with the holds side under activity needing support, the map gives situational.")
note(d, "the relation is situational, not scope. The fails entry was mapped as outside the law's premises; but the saying's own conditions say nothing of activity needing support, and version 7 says 'a wall for one law that is itself a law or Lean example of the record, meets that declaration's own premises and lies within the saying's own conditions is a case witness, judged against that declaration'. Becoming.Unchecked.unchecked is such an example: a parent with need 2 over a pool at level 0, not constituted to meet its support, still leaves a descendant. So the map has a fails side (extent every, the record's example) beside its holds side (Becoming.Flow.unsupported_childless, extent every, with Becoming.Drawdown.same_unsupported as premise witness), and what decides, as a sufficient condition for the holds side, is that activity needs support with only active formations giving (Becoming.Flow.DescendsAt.supported). The saying credits a thing's constitution; a formation not constituted to meet its support is on both sides, so constitution alone does not decide: whether activity needs support does.")
change(179, 'scope', 'situational',
       'Holds: extent every, basis class. Fails (Unchecked): extent every, basis example, kept as a fails side. Decides: separates 1 and 2, form sufficient. Credits added: how a thing is constituted.',
       "Version 7 step 3: 'a wall for one law that is itself a law or Lean example of the record, meets that declaration's own premises and lies within the saying's own conditions is a case witness'; with a holds side, situational.",
       True)

# ---------------------------------------------------------------- 183
d = rows[182]; s = d['situations']
setx(s[0], 'every', 'class')
outside(s[1], "Outside the saying's own conditions, which give 'by nature' as just and being another's as a standing:", '在说法自身的条件之外（这些条件把“出于天性”给作正当，把属于他人给作一种地位）：')
s[2]['form'] = 'exactly-where'
d['credits'] = {'en': 'Nature, in the capacities: one who can belong to another and shares in reason so far as to perceive it but not to have it therefore (διό) belongs to another.',
                'zh': '天性，即能力：能够属于他人、对理性只分有到能感知而不能具有的人，因此（διό）就属于他人。'}
note(d, "the relation stays contrary-reading. The entry that held under a description of capacities with no standing is now outside: the source gives 'by nature' as just and being another's as a standing (1254a14-17, 1255a1-3), so a target with no standing is excluded by the saying's own conditions, and the map has a fails side (extent every, the class of statements that do not read the valuation, with an argued premise witness) and no holds side. What decides is an exactly-where (Becoming.EvaluativeIndependence.Independent.entails_iff_universal_at_dep). The saying credits the capacities; the laws show that what decides is whether the standing holds under every valuation at those dynamics, which a standing does not, so no description of capacities decides it.")
change(183, 'contrary-reading', 'contrary-reading',
       'Fails: extent every, basis class. The description-only entry, formerly holds, made outside. Decides: form exactly-where. Credits added: the capacities (nature).',
       "The description-only reading is not the source's: its own conditions give a standing, so that situation is outside; a fails side and no holds side give contrary-reading, and a map with a boundary owes credits.",
       True)

# ---------------------------------------------------------------- 184
d = rows[183]; s = d['situations']
fails184, dec184 = s[1], s[2]
d['situations'] = [
    {'holds': 'holds',
     'where': {'en': 'Under both open readings: a course on which the amount rises at every step without end, as counting on does. Read as an amount that can always rise, it rises at every step; read as a seeking whose target is more than now, no step at which the course rests meets that target.',
               'zh': '在两种开放读法下都成立：一个历程，其数量像往上数那样，每一步都增加，没有尽头。读作一个总能再增加的数量，它每一步都在增加；读作以“比现在更多”为目标的追求，历程停下来的任何一步都满足不了这个目标。'},
     'law': 'seeking-boundary',
     'declarations': ['Becoming.succ_more', 'Becoming.Law.more_never_rests'],
     'extent': 'every', 'basis': 'example',
     'witness': {'kind': 'lean', 'name': 'Becoming.succ_more'}},
    {'holds': 'holds',
     'where': {'en': 'Under the reading of a seeking whose target is more than now only: in any world, no rank of wealth reached and rested at meets that target (law 4).',
               'zh': '只在以“比现在更多”为目标的追求这一读法下：无论在什么世界，已经达到并停在那里的财富，都满足不了这个目标（第四条定律）。'},
     'law': 'seeking-boundary',
     'declarations': ['Becoming.Law.more_never_rests', 'Becoming.more_not_at_rest'],
     'extent': 'every', 'basis': 'class',
     'witness': {'kind': 'lean', 'name': 'Becoming.succ_more'}},
]
d['relation'] = 'scope'
revise(d, 'divergence', "Version 7 reads open readings off a map that holds where every reading holds and fails where every reading fails: both readings hold on a course rising at every step (succ_more), and no situation fails under both, since law 4 holds in every world; a holds side and no fails side give scope.")
note(d, "the relation is scope, not divergence. Version 7's step 2 reads a saying left open off a map: 'the saying as left open holds in a situation only where every open reading holds there, and fails only where every open reading fails there, and its relation is read off that map: situational where both sides are non-empty, scope or contrary-reading where only one is, divergence where neither is.' Both readings hold on a course on which the amount rises at every step, as counting on does (Becoming.succ_more, the record's example, every step), a holds side; no situation fails under both, since a seeking whose target is more than now is met at no step of rest in any world (Becoming.Law.more_never_rests). So the map has a holds side and no fails side: scope. Under the amount reading alone the saying is situational, and that reading's failure and boundary stand here, not in situations, since under the target reading the saying does not fail there. It fails where what stands is listed at each step and runs down at every step from some step on: no condition, the money-maker's coin included, rises at arbitrarily late steps (Becoming.Flow.more_exhausted). The re-reader's argued witness, which a second reader checks: " + fails184['witness']['detail'] + " What decides under the amount reading: where what stands is listed at each step, rising at arbitrarily late steps needs, at arbitrarily late steps, steps across which what stands does not run down (Becoming.Flow.more_needs_unrun), and rising at every step needs a world open enough that no list holds what the course passes through (Becoming.more_needs_open).")
change(184, 'divergence', 'scope',
       'Map rebuilt to the saying left open: a holds side under both readings (succ_more, example, every) and a holds entry naming the target reading (law 4, class, every). The amount reading\'s fails entry and boundary moved into the note.',
       "Version 7 step 2: 'the saying as left open holds in a situation only where every open reading holds there, and fails only where every open reading fails there ... scope or contrary-reading where only one is'. Both readings hold on a rising course; none fails under both, as law 4 holds in every world.",
       False)

# ---------------------------------------------------------------- 190, 232, 253: divergence, map into the note
def drop_map(i, intro, entries_text, decides_text, what):
    d = rows[i - 1]
    del d['situations']
    note(d, "the relation stays divergence and the link carries no situations. Version 7's step 2 reads a saying left open off a map that holds only where every open reading holds and fails only where every open reading fails, and gives divergence where neither side is non-empty; the store's check refuses a divergence link with holds or fails entries, so the per-reading map, which version 7 gives no place in situations here, stands in this note. " + intro + ' ' + entries_text + ' ' + decides_text)
    change(i, 'divergence', 'divergence', what,
           "Version 7 step 2: 'its relation is read off that map: situational where both sides are non-empty, scope or contrary-reading where only one is, divergence where neither is.' " + intro,
           True)


d = rows[189]; s = d['situations']
drop_map(190,
         "Under identity the saying holds and under the class 'the same river' it fails, in the same net; no law of the record proves a situation in which both readings hold, or one in which both fail, so both sides of the map as left open are empty.",
         "Where it holds, under identity: " + s[0]['where']['en'] + " (" + ', '.join(s[0]['declarations']) + "; the re-reader's argued witness: " + s[0]['witness']['detail'] + ") Where it fails, under the class: " + s[1]['where']['en'] + " (" + ', '.join(s[1]['declarations']) + "; argued witness: " + s[1]['witness']['detail'] + ")",
         "What decides between them: " + s[2]['where']['en'] + " (" + ', '.join(s[2]['declarations']) + ").",
         'Situations removed (holds under identity, fails under the class, decides by the class); their content, witnesses and declarations moved into the note.')

d = rows[231]; s = d['situations']
drop_map(232,
         "Of its three open readings the third, śānti as liberation (mokṣa), as Śaṅkara's commentary in the store reads it, is a state no law defines: under it the saying holds nowhere and fails nowhere that a law proves, so the saying as left open has neither side.",
         "Under śānti as rest and the desirer's target as more than now it holds: " + s[0]['where']['en'] + " (" + ', '.join(s[0]['declarations']) + "; Lean witness " + s[0]['witness']['name'] + ".) Under śānti as rest and the desirer as a seeker of objects whose target is met at some state it fails: " + s[1]['where']['en'] + " (" + ', '.join(s[1]['declarations']) + "; argued witness: " + s[1]['witness']['detail'] + ") Under that second reading alone the saying is situational.",
         "What decides between those two: " + s[2]['where']['en'] + " (" + ', '.join(s[2]['declarations']) + ").",
         'Situations removed (holds, fails and decides under the readings a law decides); their content, witnesses and declarations moved into the note.')

d = rows[252]; s = d['situations']
drop_map(253,
         "Of its three open readings one, arising relative to the effect as the kind of thing it is, has the law only take the class as given and prove its own definition of beginning, a premise: under it the saying holds nowhere and fails nowhere that a law proves, so the saying as left open has neither side.",
         "Under identity of the occurrence it holds: " + s[0]['where']['en'] + " (" + ', '.join(s[0]['declarations']) + "; the re-reader's argued witness: " + s[0]['witness']['detail'] + ") Under the one, or a class putting the pot with its clay and sherds, it fails: " + s[1]['where']['en'] + " (" + ', '.join(s[1]['declarations']) + "; argued witness: " + s[1]['witness']['detail'] + ")",
         "What decides: " + s[2]['where']['en'] + " (" + ', '.join(s[2]['declarations']) + ").",
         'Situations removed (holds under identity, fails under the one, decides by the class); their content, witnesses and declarations moved into the note.')

# ---------------------------------------------------------------- 201
d = rows[200]; s = d['situations']
setx(s[0], 'every', 'example')
note(d, "the relation stays contrary-reading. The map has a fails side, the record's example Accretion (Becoming.Accretion.never_ceases, every course: no formation ever ceases), and no holds side, since of each generated thing one by one no law of the record proves that it passes away; the finite family in which coming and ceasing keep pace counts comings and ceasings, says neither which members cease nor that each does, and is no holds side for this claim. The map has no boundary, so no credits are owed.")
change(201, 'contrary-reading', 'contrary-reading',
       'Fails (Accretion): extent every, basis example. Nothing else changed; no credits owed, the map having no boundary.',
       'A fails side and no holds side give contrary-reading under version 7.',
       True)

# ---------------------------------------------------------------- 228, 229
for i, who, zh_who in ((228, 'the verse says', '偈颂说'), (229, "Yayāti's line says", '迅行王的话说')):
    d = rows[i - 1]; s = d['situations']
    setx(s[0], 'every', 'class')
    setx(s[1], 'every', 'class')
    s[2]['separates'] = [1, 2]
    s[2]['form'] = 'exactly-where'
    if i == 228:
        d['credits'] = {'en': 'Enjoying what is desired: the verse says enjoyment never stills desire, and its second half that desire grows by it, like fire fed with ghee.',
                        'zh': '享用所欲之物：偈颂说享用从不能平息欲望，后半句又说欲望因享用而增长，如火得酥油。'}
    else:
        d['credits'] = {'en': "Enjoying what is desired: Yayāti's line says enjoyment never stills desire, which grows by it like fire fed with ghee, as he found after a thousand years of enjoyment.",
                        'zh': '享用所欲之物：迅行王的话说享用从不能平息欲望，欲望因享用而增长，如火得酥油；这是他享用了一千年之后所发现的。'}
    d['relation'] = 'situational'
    revise(d, 'contrary-reading', 'The map has a holds side (a target of more than now, law 4, every course) and a fails side (a target met at a state the law leaves unchanged, fixed_rests); version 7 gives situational where a law proves the saying in some situation its own conditions describe and a case against it in others.')
    note(d, "the relation is situational, not contrary-reading. The map has a holds side, a desire whose target is more than now (under any law no step of rest meets it, Becoming.Law.more_never_rests, extent every, with Becoming.succ_more as premise witness), and a fails side, a desire whose target is met at a state the law leaves unchanged (Becoming.Law.fixed_rests, extent every, with the argued witness above); version 7's step 2 gives situational, not contrary-reading, where a law of the case records proves the saying in some situation its own conditions describe, and every desire enjoyed is within them. The saying credits enjoyment as what does not still desire; enjoyment is met on both sides, so it does not decide: what decides, exactly, is whether the desire's target is met at a state the law leaves unchanged (Becoming.Law.rests_iff).")
    change(i, 'contrary-reading', 'situational',
           'Holds (more than now) and fails (fixed state): extent every, basis class. Decides: separates 1 and 2, form exactly-where. Credits added: enjoying what is desired.',
           "Version 7 step 2: situational, not contrary-reading, 'where a law of the case records, the same or another, proves it in some situation its own conditions describe'; a holds side of extent every and a fails side.",
           True)

# ---------------------------------------------------------------- 260
d = rows[259]; s = d['situations']
h = s[0]
h['where'] = {'en': 'Under both open readings: a chooser over two policies whose rule is read from the count of its own choices (weighted by a standing score), the rule in force read from the counts; each choice of a policy by a rule favouring it strictly raises that policy\'s share, and the rule is monotone in the share, so the next choice of it is favoured at least as much.',
              'zh': '在两种开放读法下都成立：在两种策略之间选择的人，其规则读自自身选择的计数（按常设评分加权），而且现行规则就是从这些计数读出的；按偏向某策略的规则每选一次该策略，该策略的份额就严格上升，而规则随份额单调变化，所以下一次选它至少同样受偏向。'}
setx(h, 'every', 'class')
fl = s[1]
d['situations'] = [h]
d['relation'] = 'scope'
revise(d, 'divergence', "Version 7 reads open readings off a map that holds where every reading holds and fails where every reading fails: both readings hold for the chooser counting its own choices, and the posterior-counting chooser, where the second reading fails, is not one the first reading speaks of; a holds side and no fails side give scope.")
note(d, "the relation is scope, not divergence. Version 7's step 2 reads a saying left open off a map that holds only where every open reading holds and fails only where every open reading fails: 'scope or contrary-reading where only one is'. Both readings hold for the chooser whose rule is read from the count of its own choices (Becoming.ChoiceCountCapture.choose_rises_strictly with Becoming.ChoiceCountCapture.weighted_reads, extent every, with Becoming.ChoiceCountCapture.Witness.counted_beats_score as premise witness), a holds side. The chooser counted from the posterior fails only under the reading of 行成习 as any update that follows a choice; under the reading of the count of one's own acts it is not a situation the saying speaks of, so it is no fails side of the saying as left open, and the map has a holds side and none: scope. Under the second reading alone the saying is situational, and its failing case stands here: " + fl['where']['en'] + " (" + ', '.join(fl['declarations']) + "; Lean witness " + fl['witness']['name'] + ".) No law of the record states what tells the two apart as a necessary, sufficient or exactly-where condition. 易 (easier) is read as favoured at least as much, which is what the record proves; strictly easier it does not.")
change(260, 'divergence', 'scope',
       "Holds entry renamed as holding under both readings, extent every, basis class. The fails entry (posterior counting), which fails under one reading only, moved into the note.",
       "Version 7 step 2: the saying left open fails only where every open reading fails; posterior counting fails under one reading and is not spoken of under the other, so a holds side and no fails side give scope.",
       False)

# ---------------------------------------------------------------- 319
d = rows[318]; s = d['situations']
setx(s[0], 'every', 'class')
outside(s[1], "Outside the saying's own conditions, which give fire power as Han's legitimate standing:", '在说法自身的条件之外（这些条件把火德给作汉朝正统的地位）：')
s[2]['form'] = 'exactly-where'
d['credits'] = {'en': "The generative order of the phases: wood generates fire, and Han follows Zhou, whose power was wood; therefore (故) Han holds the power of fire.",
                'zh': '五行相生之序：木生火，汉承以木德王的周，故汉为火德。'}
note(d, "the relation stays contrary-reading. The entry that held under fire power read as only a place in the cycle is now outside: the source gives 德 as a standing (共工…雖有水德…非其序也…故伯而不王; 秦以水德，在周、漢木火之間), so a place with no standing is excluded by the saying's own conditions, and the map has a fails side (extent every, the class of statements that do not read the valuation, with an argued premise witness) and no holds side. What decides is an exactly-where (Becoming.EvaluativeIndependence.Independent.entails_iff_universal_at_dep). The saying credits the generative order of the phases; the laws show that what decides is whether the standing holds under every valuation at the same cycle, which a standing does not, so no order of the phases decides it.")
change(319, 'contrary-reading', 'contrary-reading',
       'Fails: extent every, basis class. The place-in-the-cycle entry, formerly holds, made outside. Decides: form exactly-where. Credits added: the generative order of the phases.',
       "The place-only reading is not the source's: its own conditions give a standing, so that situation is outside; a fails side and no holds side give contrary-reading, and a map with a boundary owes credits.",
       True)

assert len(changes) == 14, len(changes)
with open(P, 'w', encoding='utf-8') as fh:
    for d in rows:
        fh.write(json.dumps(d, ensure_ascii=False) + '\n')
with open(D + '/changes.jsonl', 'w', encoding='utf-8') as fh:
    for c in sorted(changes, key=lambda c: c['line']):
        fh.write(json.dumps(c, ensure_ascii=False) + '\n')
print('ok', len(rows))
