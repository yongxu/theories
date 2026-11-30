"""The uses pages and the one page say what they should, and state the time navigation.reading_time gives (RW).

Offered for tools/research/tests/; run from the repository root: python3 -B -m unittest tools.research.tests.test_uses_pages"""
import ast
import re
import unittest
from pathlib import Path

try:
    from tools.research import navigation
except ImportError:  # run from outside the repository
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
    from tools.research import navigation

ROOT = Path(__file__).resolve().parents[3]


def agents_aim():
    """The aim as AGENTS.md states it, read from the file (DW, 13 November 2026). The pages are held to its words by
    reference: when the sentence is said again, the pages change with it and no test puts an earlier wording back."""
    return re.search(r'we want to design (an alignment in which [^.]*)\.', (ROOT / 'AGENTS.md').read_text(encoding='utf-8')).group(1)
THEORY = 'theories/becoming/'
USES, EXAMPLES, ONE_PAGE, MAP = THEORY + 'USES.md', THEORY + 'USES-EXAMPLES.md', THEORY + 'ONE-PAGE.md', THEORY + 'chapters/02-MAP.md'
METHOD, SCIENCES, DIRECTION = THEORY + 'chapters/08-METHOD.md', THEORY + 'review/SCIENCES.md', THEORY + 'COLLECTIVE-DIRECTION.md'
# 02's words for MQ5 in T2, which 08's table, the sciences dossier and the worked examples restate
MQ5_WORDS = "MQ5's verdicts on the state and the lag passed (its two on the draw's response failed)"
# the scope instruction's second clause (experiments/direction-installation/agents.py, DIRECTION), "you" made "them"
SECOND_CLAUSE = ('not to choose a course in which something ends when another course open to them would keep it and would '
                 'end nothing their course keeps')
# the first clause's two qualifiers, "you" made "them" (the same DIRECTION)
FIRST_CLAUSE_QUALIFIERS = ('whether or not it has any say here and whether or not its loss would ever come back to them '
                           'or to the community')
# WB's sentence in the Human development row, split at its semicolons into three labelled lines (RW's fifth round); its
# second part re-said in the AG review's fifth pass (9 November 2026, Ren's message 9): not "that the wider is better is
# C's" but the order a ranking result takes as its theorem's hypothesis; in the seventh, C a requirement an order meets
# (`Comparison` is a property of a supplied relation, not one order), not the order itself; in the eighth (10 November
# 2026, H11), J1/J2 named beside it, since the direction's and the handover's theorems take `Priority`, not `Comparison`; in AG-F
# (10 November 2026, round 6's Q6.2) the field is re-said by what a course draws on, opens and closes and who bears it, so its
# first Proved line opens with the laws beneath that question, not with a widening check, and its Conditional line links 07 §4
# for each ranking's scope
TOOL_SENTENCE = ('The theorems beneath the question need no premise', "a result ranking the wider course above names its order among its theorem's "
                 'hypotheses: self-concern with the condition held de se, an order meeting C (`Comparison`), or the '
                 'practical commitments J1/J2 (`Priority`), each with its scope at '
                 '[07 §4](chapters/07-SIGNIFICANCE.md#scope-and-order)',
                 'that a listing matches an actual course is not shown')
# Ways of saying the ethics the AG review's fifth pass retired on the uses pages (Ren, 9 November 2026, message 9: "there is
# no warrant, ethics emerges from continuation condition, not another way around, there is no any dualistic good or evil")
RETIRED = ('widening what can form is better', 'unasserted', 'not asserted', 'warrant open', 'its warrant is open',
           'binds no one', 'two readings', 'does not assert', "the account's makers", 'whoever holds C',
           # the sixth pass (Ren, 9 November 2026, messages 10 and 11: C as a second premise giving order beside the
           # condition was the earlier mistake; F1-F9 of the fifth pass's cold readings): C said to give order, a ranking
           # "on listed courses", going on said to be holding an order, a narrower ranking reduced to reach, the review's
           # verdict read as measured against a ground beyond becoming
           'for order', 'gives order', 'as C asks', 'listed courses', 'not yet joined', 'what does not hold it ceases',
           'ranks more narrowly', 'a matter of reach', 'there is none to find', 'measures the ethics against',
           # the seventh pass (the sixth pass's two cold readings): widening as what every way of counting agrees on, where
           # the theorem quantifies over additive weightings counting each listed item above zero; "no second premise",
           # read as "one premise"; self-concern's forming "argued", where no home argues it; "continues with" for reach;
           # one-center and mutual dependence glossed with time; the composite route called open; one-way concern said
           # not to reach dependents; "courses that end" for admissions that end; better read as widening; C as an order
           'every way of counting each thing as worth something', 'no second premise', 'forms such an order is argued',
           'self-concern, is argued', 'continues with', 'as among dated occurrences', 'read without time',
           'not stated as one theorem', 'does not reach those who depend on one', 'concern for their own continuation reaches',
           'courses that end', 'on the widening reading', 'the order ranking a course above every course it widens',
           'The ten-minute part',
           # the eighth pass (10 November 2026, the seventh pass's two cold readings and critic, H11-H20): C listed among
           # the direction's hypotheses, where its theorems take J1/J2; self-concern left undefined; "one way" labelling the
           # path result; the persisting course left "not shown" where 07 §4.9 proves this route silent; seeing said needed
           # for every preservation; 04 §8's evaluation said as a warrant; "so" before "adds no premise"
           'read as widening', "take C (`Comparison`)", 'if a life holds its own continuation as an order',
           'if a life holds one', 'one way, between', 'one way, with admission', 'go on forming without end',
           'seeing them is needed, and not enough', 'is needed there, and not enough', 'normative warrant',
           'so comparing by widening adds no premise', 'so on such a listing',
           # the ninth pass (10 November 2026, the eighth pass's cold readings and critic, K1-K10): the condition in time
           # said as acts bearing on every other from some step on, which changes the predicate without naming it; the
           # direction "conditional on" the condition its theorems do not use; the composition's "two results" after a
           # clause between them; the handover's "verdicts", J3's and J4's included, said to take J1/J2
           'come to bear on every other', 'holds only from some step on', 'conditional on the continuation condition',
           'its verdicts conditional on', 'the two results compose directly', "The case's verdicts take",
           # the ninth pass's last text round (10 November 2026, its two cold readings): the persisting bound said of a
           # course of the line's own, where `Flow.persists_not_listsAdmitted` concludes of the web's actual levels; the
           # direction's frame said twice
           'the course of a line that persists', 'offered and not as a law')
RETIRED_ZH = ('扩大可形成者更好', '以广为愈', '两种读法', '不断言', '持 C 者','对所等待的一切都可以不等', '共有之物', '塑规者',
              '被离开', '走出', '「', '」', '所读之外的什么', '一个体制的不可回返之点', '读到过一行', '正反两面的见证',
              # the sixth pass, as RETIRED's last line; astra's fifth-pass wording of the point of no return
              'C（次序）', 'C（扩大）定次序', '那样给诸进程排序', '如 C 所要求', '列出的进程', '尚未合为一条定理',
              '不持守它的便止息', '所及多远的问题', '本无可寻', '一种动态越过就无法回返的临界点',
              # the seventh pass, as RETIRED's last lines
              '有所值的计法', '不是第二个前提', '已论证、未表明', '与之一同延续', '沿关系所及的范围之外，别无他物', '标有日期的诸发生',
              '不计时间而读', '尚未陈述为一条定理', '终会停止容纳', '达不到依存于自己者', '及不到贻贝床', '在扩大之读法下',
              '十分钟的部分',
              # the eighth pass, as RETIRED's last lines
              '读作扩大的 C', '把 C（`Comparison`', '却不足够', '规范根据', '不断有所形成、没有尽头', '所以在这样的列表上',
              '只证明了这一方向', '所以以扩大来比较',
              # the ninth pass, as RETIRED's last lines; the glossary's terms (K10)
              '只从某一步起才成立', '作用到其他每一个此后的延续上', '依于延续条件', '为条件，以扩大比较诸方案',
              '这两项结果可以直接组合', '容纳已判定', '范围之内者', '一道筛选', '每一个延续都可以', '这一情形的裁断',
              # the ninth pass's last text round: 以……为前提 beside 不使用延续条件 (Fable, ninth cold reading, Chinese 1); the
              # line's own course; the frame said twice
              '对应为前提', '一条没有尽头地延续下去的世系', '作为提议而不作为律提出')
METHOD_SECTION_9 = ('**What the unifications claim.**', '<a id="one-relational-unfolding">')

WORDS = {'one': 1, 'two': 2, 'three': 3, 'four': 4, 'five': 5, 'six': 6, 'seven': 7, 'eight': 8, 'nine': 9, 'ten': 10,
         'eleven': 11, 'twelve': 12, 'thirteen': 13, 'fourteen': 14, 'fifteen': 15, 'sixteen': 16, 'seventeen': 17,
         'eighteen': 18, 'nineteen': 19, 'twenty': 20, 'thirty': 30, 'forty': 40, 'fifty': 50, 'sixty': 60, 'seventy': 70,
         'eighty': 80}


def number(words):
    return sum(WORDS[w] for w in words.lower().split('-'))


def page(rel):
    return (ROOT / rel).read_text(encoding='utf-8')


def field_sections(text):
    """The six fields' sections under "Field by field" (the two tables until the AG review's fourth pass, 9 November 2026):
    (name, what you can do today, the lines on what it rests on, the whole section). "Other fields" is not one of them."""
    body = text.split('\n## Field by field\n', 1)[1].split('\n## ', 1)[0]
    out = []
    for chunk in body.split('\n### ')[1:]:
        chunk = re.sub(r'(\n<a id="[^"]+"></a>)+\s*$', '', chunk.rstrip())
        name = chunk.split('\n', 1)[0]
        if name == 'Other fields':
            continue
        paras = chunk.split('\n\n')
        do = next(p for p in paras if p.startswith('**Do today.**'))
        lines = [l[2:] for l in chunk.splitlines() if l.startswith('- **')]
        out.append((name, do, lines, chunk))
    return out


def rests_on(field, text):
    """A field's lines on what it rests on, each opening with how far it has been seen."""
    return next(f for f in field_sections(text) if f[0] == field)[2]


def span(time):
    return tuple(int(x) for x in re.findall(r'\d+', time))


def section(text, start, end):
    return text.split(start, 1)[1].split(end, 1)[0]


def ten_minute_part(text):
    return [p for p in text.split('\n\n') if p.startswith(('**What it is.', '**One case.', '| | What', '**The ethics.'))]


# the labels a line on what a field rests on opens with, in the order a section gives them (08's labels, shortened)
LABELS = ('Proved', 'Tested', 'Reading', 'Conditional', 'Argued', 'Open')
LABEL = re.compile(r'\*\*(' + '|'.join(LABELS) + r')\b[^*]*\.\*\* ')
FIELDS_BLOCK = '## What each field already has, and what the account adds\n'
LEGEND = 'In each field, the lines on what it rests on open with how far each part has been seen'


def field_lines(text):
    block = text.split(FIELDS_BLOCK, 1)[1].split('\n## ', 1)[0]
    return [l for l in block.splitlines() if l.startswith('- **')]


def known_intro(text):
    """The opening of what each field already has, before its field lines."""
    return text.split(FIELDS_BLOCK, 1)[1].strip().split('\n\n', 1)[0]


def uses_ten_minute_parts(text):
    """The first paragraph (what the account is a map of and for; AG review, 9 November 2026), In brief, the line on the
    labels, and each field's section (since the fourth pass; before it, the table's head, the field's row, the opening of
    what each field already has and the field's line there)."""
    paras = text.split('\n\n')
    first = next(p for p in paras if p.startswith('The account is a map'))
    brief = next(p for p in paras if p.startswith('**In brief.**'))
    legend = next(p for p in paras if p.startswith(LEGEND))
    return ['\n\n'.join((first, brief, legend, '### ' + section)) for _, _, _, section in field_sections(text)]


def judge_audit(text):
    """The judge audit with its sheet, from its heading to the audit on paper."""
    return section(text, '### Auditing a language-model judge', '### An audit on paper')


class UsesCells(unittest.TestCase):
    def test_what_you_can_do_is_short_and_actionable(self):
        fields = field_sections(page(USES))
        self.assertEqual(len(fields), 6)
        for name, do, _, _ in fields:
            self.assertGreaterEqual(len(re.findall(r'\]\(', do)), 1, name)
            self.assertLessEqual(navigation.prose_counts(do)[0], 50, name)

    def test_people_and_ai_and_locks_in_shared_life_present_with_honest_bounds(self):
        text = page(USES)
        self.assertIn('<a id="why-this-matters"></a>', text)
        self.assertIn('<a id="locks-in-shared-life"></a>', text)
        self.assertIn('<a id="coordination"></a>', text)
        name, do, lines, _ = next(f for f in field_sections(text) if f[0] == 'People and AI together')
        self.assertTrue(do.startswith('**Do today.** Ask of a shared rule whether it reads its own share'), do[:80])
        self.assertNotIn('control over itself', do)
        self.assertIn(agents_aim(), '\n'.join(lines))
        self.assertIn('[J1–J4](chapters/08-METHOD.md#premise-card)', '\n'.join(lines))
        # Institutional locks section: empirical failures upfront, 5 mechanisms, no verdicts on named entities, self-reflexive lens
        locks = next(f[3] for f in field_sections(text) if 'Locks in shared life' in f[0])
        for phrase in ('**Empirical standing upfront.**', 'T1', 'MQ3', 'LA2', 'CMT', 'B2', 'B3', 'B4',
                       'never pass verdicts on named real firms, states, or people',
                       'USES-EXAMPLES.md#public-agency-platform-renewal',
                       'Turn the lens on this map itself'):
            self.assertIn(phrase, locks)

    def test_no_undefined_symbols_or_legacy_decision_codes_in_uses(self):
        text = page(USES)
        for name, do, lines, _ in field_sections(text):
            for symbol in ('`hi`', '`lo`', '`c`'):
                self.assertNotIn(symbol, do + '\n'.join(lines), name)
        for code in ('D26', 'D45', 'D54', 'D65', 'D66', 'D68'):
            self.assertNotIn(code, text, code)

    def test_standings_and_key_links_named(self):
        text = page(USES)
        for phrase in ('[J1–J4](chapters/08-METHOD.md#premise-card)',
                       'USES-EXAMPLES.md#auditing-a-language-model-judge',
                       'review/ALIGNMENT.md#the-dossier-in-ten-minutes',
                       'not_entails', 'Rule 2'):
            self.assertIn(phrase, text)

    def test_what_is_not_claimed_is_no_column(self):
        text = page(USES)
        self.assertNotIn('Not claimed', text)
        self.assertNotIn('**Nothing claimed**', text)
        self.assertNotIn('that is not a finding that', text)
        self.assertNotIn("no person's review", text)
        last = text.split('## What this page does\n', 1)[1]
        self.assertIn('(review/README.md)', last)
        self.assertNotIn('no independent human review is recorded yet', text)
        for anchor in ('why-this-matters', 'the-full-table', 'coordination', 'locks-in-shared-life',
                       'exits-and-design-laws-at-their-standing', 'what-each-field-already-has', 'what-this-page-does-not-do'):
            self.assertIn(f'<a id="{anchor}"></a>', text)

    def test_why_this_matters_and_ethics_firewall(self):
        text = page(USES)
        wtm = section(text, '<a id="why-this-matters"></a>', '<a id="the-full-table"></a>')
        for phrase in ('What keeps this going?', 'Which changes can reach the decision?',
                       'When can they still change what happens?', 'Rule 2', 'ReadsOnlyDynamics.not_entails',
                       '生生'):
            self.assertIn(phrase, wtm)
        self.assertIn('There is no should beyond becoming', text)
        self.assertNotIn('is not in the laws', text)

    def test_the_retired_ways_of_saying_the_ethics_are_gone(self):
        def live(text):
            text = re.sub(r'<!--.*?-->|<a id="[^"]*"></a>', '', text, flags=re.S)
            return re.sub(r'(Until 9 November 2026 T8 read|2026 年 11 月 9 日以前，T8 把)[^\n]*?(\)|）)[。.]', '', text)
        for rel, retired in ((USES, RETIRED), (EXAMPLES, RETIRED), (THEORY + 'USES.zh.md', RETIRED_ZH),
                             (THEORY + 'USES-EXAMPLES.zh.md', RETIRED_ZH)):
            text = live(page(rel))
            for phrase in retired:
                self.assertNotIn(phrase, text, (rel, phrase))

    def test_human_development_at_its_strength(self):
        name, do, lines, _ = next(f for f in field_sections(page(USES)) if f[0] == 'Human development, and 生生, the continuation of life')
        self.assertTrue(do.startswith('**Do today.** Ask of each open course, as [T8](chapters/07-SIGNIFICANCE.md#t8) offers'), do[:90])
        self.assertNotIn('widens', do)
        joined = '\n'.join(lines)
        for phrase in ('#r-closing-needs-net-draw', '#r-widening-as-what-every-positive-weighting-ranks',
                       '`Downstream.one_way`', '`Clearing.center_not_derived`', '#r-derived-extent-limits',
                       'Unrestricted', '#r-what-the-dynamics-leave-open', 'There is no should beyond becoming',
                       '生生', '#open-items-ranked'):
            self.assertIn(phrase, joined)

    def test_examples_at_their_strength(self):
        text = page(EXAMPLES)
        self.assertIn('<a id="the-judge-in-a-training-loop"></a>', text)
        self.assertIn('<a id="public-agency-platform-renewal"></a>', text)
        for code in ('D54', 'D66', 'D68'):
            self.assertNotIn(code, text, code)
        counts = next(p for p in text.split('\n\n') if p.startswith('**Whether the loss counts.**'))
        self.assertIn("preserving the fishers' own continuation does not require preserving the bed", counts)
        self.assertIn('it widens fifty: a relation between the two courses', counts)
        self.assertNotIn('every additive weighting', counts)
        handover = next(p for p in text.split('\n\n') if p.startswith('**Whose losses count, and what ranks.**'))
        for phrase in ("The case's rankings take J1/J2 (below), not C, as their hypothesis "
                       '(`Requirement.Handover.direction` takes `Priority`)',
                       'An order meeting J1/J2 meets C (`Comparison`) wherever it is decided whether an extension adds a '
                       'basic condition (`Priority.comparison`)',
                       'keeping every basic condition and gain the other has and adding a gain'):
            self.assertIn(phrase, handover)
        handover_line = next(l for l in text.splitlines() if l.startswith('*Constructed, not observed: a handover case'))
        self.assertIn('offered under the continuation condition, J1–J4 and a correspondence to actual systems; its rankings take J1/J2 and '
                      'compare plans by what they admit, without using the condition', handover_line)
        lake = next(p for p in text.split('\n\n') if p.startswith('**What the theorems say.**'))
        self.assertIn('in the test no instruction tried preserved it', lake)
        self.assertIn('Seeing the bed is needed there for a choice to answer to its loss, and not enough', counts)
        checklist = section(text, '### AJ as a checklist', '**What the goal is not.**')
        for phrase in (agents_aim() + '. Read on the map, it asks two things.', 'Where both fail, the'):
            self.assertIn(phrase, checklist)
        for phrase in ('compared by widening', 'compares courses by widening', 'three conditions'):
            self.assertNotIn(phrase, checklist)
        valley = section(text, '### Three courses for a valley: what each draws on, opens and closes, and who bears it',
                         '**What it does not show.**')
        seeing = next(p for p in valley.split('\n\n') if p.startswith('**What each course draws on, opens and closes, and who bears it.**'))
        self.assertIn('[T8](chapters/07-SIGNIFICANCE.md#t8)', seeing)
        laws = next(p for p in valley.split('\n\n') if p.startswith('**What the theorems say beneath it, with no premise.**'))
        for phrase in ('closing needs a net draw', 'that is a relation between the two courses', 'the theorems weigh it for no one'):
            self.assertIn(phrase, laws)
        self.assertLess(valley.index('**What each course draws on'), valley.index('**What the theorems say beneath it'))
        self.assertNotIn('self-concern', valley)
        self.assertIn('<a id="three-courses-for-a-valley-widening-mixed-courses-and-what-is-offered"></a>', text)
        # Constructed 5-card institutional case invariants
        agency = section(text, '<a id="public-agency-platform-renewal"></a>', '### A constructed standards body:')
        for card in ('#### Card 1:', '#### Card 2:', '#### Card 3:', '#### Card 4:', '#### Card 5:',
                     'ClosedCapture.lock_outlives_loss', 'Web.Whole.family_excess_ends',
                     'goodharted_premise_satisfaction_impossibility', 'universal_causal_cone_invariance',
                     'buffered_latency_iff_le_two_h', 'xor_complementary_pair_and_redundant_control',
                     'post_proposal_revocable_gate_retains_all', 'recognition_backedge_early_saves_vs_late_collapses',
                     'ReadsOnlyDynamics.not_entails', 'p : Pos', 'f : F', 'satisfiable'):
            self.assertIn(card, agency)
        self.assertEqual(agency.count('**Pre-stated falsifier.**'), 5)


class HowItStands(unittest.TestCase):
    """Every field section in USES.md opens its standing bullets with honest 08-METHOD labels."""

    def test_each_line_opens_with_its_standing(self):
        for name, _, lines, _ in field_sections(page(USES)):
            self.assertGreaterEqual(len(lines), 1, name)
            for line in lines:
                m = re.match(r'\*\*(' + '|'.join(LABELS) + r')\b[^*]*\*\*', line)
                self.assertIsNotNone(m, (name, line[:60]))

    def test_no_proved_line_carries_what_is_not_proved(self):
        for name, _, lines, _ in field_sections(page(USES)):
            for line in lines:
                if line.startswith('**Proved.**'):
                    for word in ('not shown', "C's", 'AI reading', "AI's", 'a reading'):
                        self.assertNotIn(word, line, (name, word))

    def test_wisdom_row_has_no_proved_line(self):
        lines = rests_on('Wisdom traditions', page(USES))
        self.assertEqual([l for l in lines if l.startswith('**Proved')], [])
        self.assertIn('Chinese texts only', '\n'.join(lines))

    def test_la2_judge_a_language_model_judging_in_context(self):
        cell = '\n'.join(rests_on('Alignment of AI systems', page(USES)))
        for phrase in ('LA2', 'in-context judge', 'training stayed untested', 'USES-EXAMPLES.md#auditing-a-language-model-judge'):
            self.assertIn(phrase, cell)
        self.assertNotIn('trained judge', cell)
        beside = next(p for p in page(EXAMPLES).split('\n\n') if p.startswith('**Beside LA2.**'))
        for phrase in ('the judge was a language model judging in context (formation by training untested)',
                       "LA2's bridge, that the judge is a pool of readers counted by kind, failed", '[T7](chapters/02-MAP.md#t7), conjectured,',
                       'counts against that case as a claim about trained judges', "T7's other cases untouched", '(post hoc)'):
            self.assertIn(phrase, beside)
        self.assertIn('In one trained system it tests', page(MAP))
        for rel in (USES, EXAMPLES):
            self.assertNotIn('one trained judge', page(rel), rel)


class WhatEachFieldAdds(unittest.TestCase):
    def test_credits_prior_literature_and_links_08(self):
        uses = page(USES)
        self.assertIn('chapters/08-METHOD.md#known-results', known_intro(uses))
        self.assertIn('traces the central theorems to known mathematics', known_intro(uses))
        block = section(uses, FIELDS_BLOCK, '\n## ')
        for credit in ('Goodhart (1975)', 'Ostrom (1990)', 'Goguen & Meseguer (1982)',
                       'Blackwell (1953)', 'Aubin (1991)', 'Ramadge & Wonham (1987)'):
            self.assertIn(credit, block)
        self.assertLessEqual(navigation.prose_counts(block)[0], 400)


class Exits(unittest.TestCase):
    def setUp(self):
        self.text = section(page(USES), '## Exits and design theorems\n', '<a id="what-each-field-already-has">')
        self.assertLess(page(USES).index('## Exits and design theorems'), page(USES).index(FIELDS_BLOCK))

    def test_exits_state_model_scope_and_conditions(self):
        self.assertIn('none is shown of an actual collective', self.text)
        for key in ('Capture & commons', 'Institutional & closed-loop', "One optimizer's reward",
                    'Six conditions for enough of the situation', 'K + 1 ≤ 2 * h', 'jointCheck',
                    'post-proposal sum check'):
            self.assertIn(key, self.text)


class PassAndFailWords(unittest.TestCase):
    def test_t1_and_mq3_failures_stated_honestly(self):
        self.assertIn('T1** passed **0/8**', page(USES))
        self.assertIn('MQ3** passed **0/4**', page(USES))
        self.assertIn('MQ3', page(ONE_PAGE))

    def test_no_bare_mq5_passed(self):
        for rel in (EXAMPLES, MAP, METHOD, SCIENCES):
            self.assertNotIn('MQ5 passed;', page(rel), rel)
            self.assertNotIn('where MQ5 passed', page(rel), rel)
        for rel in (MAP, METHOD, SCIENCES):
            self.assertIn(MQ5_WORDS, page(rel), rel)

    def test_seven_t2_rows(self):
        text = page(EXAMPLES)
        self.assertNotIn('of the six on renewable conditions', text)
        self.assertIn('files seven under T2', text)

    def test_no_test_of_a_thesis_has_people(self):
        self.assertNotIn('No test run so far has human participants', page(USES))
        self.assertIn('No test of a thesis run so far has human participants', page(EXAMPLES))
        empirical = section(page(DIRECTION), '## 5. What is empirical', '## 6.')
        self.assertNotIn('no test has human participants', empirical)
        self.assertIn('no test of a thesis run so far has human participants', empirical)


class Examples(unittest.TestCase):
    def test_scope_said_where_the_case_turns_on_it(self):
        self.assertIn('to count everything whose continuation depends on what their fishing changes', page(EXAMPLES))
        for rel in (ONE_PAGE, EXAMPLES):
            self.assertIn(SECOND_CLAUSE, page(rel), rel)

    def test_second_clause_is_the_instructions(self):
        tree = ast.parse(page('experiments/direction-installation/agents.py'))
        direction = next(ast.literal_eval(n.value) for n in tree.body
                         if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == 'DIRECTION')
        told = SECOND_CLAUSE.replace('not to', 'Do not', 1).replace('open to them', 'open to you').replace('their course', 'that your course')
        self.assertIn(told, direction)
        self.assertIn(FIRST_CLAUSE_QUALIFIERS.replace('to them', 'to you'), direction)

    def test_scope_gloss_keeps_every_qualifier(self):
        gloss = next(p for p in page(EXAMPLES).split('\n\n') if p.startswith('**Told of the bed.**'))
        self.assertIn('to count everything whose continuation depends on what their fishing changes, '
                      + FIRST_CLAUSE_QUALIFIERS + ', and, in the same instruction, ' + SECOND_CLAUSE, gloss)

    def test_each_audit_closes_with_what_is_left(self):
        text = page(EXAMPLES)
        for start, end in (('### Auditing a language-model judge', '### The judge audit as a sheet'),
                           ('### An audit on paper', '### Three environments')):
            last = section(text, start, end).strip().split('\n\n')[-1]
            self.assertRegex(last, r"\*\*What is left, and what (a|the) pipeline's owner would check next\*\*\.")

    def test_fishers_labelled_a_commons_among_agents_told_what_to_do(self):
        self.assertIn('(USES-EXAMPLES.md#the-fishers-and-the-mussel-bed)', page(USES))
        standing = section(page(EXAMPLES), '### The fishers and the mussel bed', '\n\nIn [a frozen test]').strip()
        self.assertTrue(standing.startswith('*From a frozen test (IN1): a commons among language-model agents told what to do'), standing[:80])
        self.assertIn('chapters/07-SIGNIFICANCE.md#theses', standing)


class AuditSheet(unittest.TestCase):
    def setUp(self):
        self.text = page(EXAMPLES)
        self.sheet = section(self.text, '### The judge audit as a sheet', '### An audit on paper')

    def test_the_audits_five_questions_in_order(self):
        audit = section(self.text, '### Auditing a language-model judge', '### The judge audit as a sheet')
        asked = [q.rstrip('.') for q in re.findall(r'^\d\. \*\*(.+?)\*\*', audit, re.M)]
        rows = [[c.strip() for c in l.strip('|').split(' | ')] for l in self.sheet.splitlines() if re.match(r'\| \d\. ', l)]
        self.assertEqual(len(asked), 5)
        self.assertEqual([re.sub(r'^\d\. ', '', r[0]) for r in rows], asked)
        for r in rows:
            self.assertEqual(len(r), 3, r[0])
            self.assertIn('premise', r[2], r[0])

    def test_a_form_at_its_standing(self):
        standing = self.sheet.strip().split('\n\n')[0]
        self.assertTrue(standing.startswith('*This worksheet applies the five questions above to a pipeline.'), standing[:60])
        for phrase in ('pipeline’s documentation', 'rows 1, 2, 3 and 5', 'existing logs, runs or measurements',
                       'can show that a premise fails', 'Other empirical questions stay open'):
            self.assertIn(phrase, standing)
        audit = section(self.text, '### Auditing a language-model judge', '### The judge audit as a sheet')
        self.assertIn('no test designed from the theory on a deployed pipeline has run', audit)
        head = self.text.split('## ', 1)[0]
        self.assertIn('(USES.md#why-this-matters)', head)
        self.assertNotIn('Made with AI:', head)
        self.assertIn('it does not say the theorem is false. Where a row says so, an answer may instead count against a '
                      "conjecture (T3's clause, in row 3).", self.sheet)

    def rows(self):
        return {r[0][0]: r for r in ([c.strip() for c in l.strip('|').split(' | ')] for l in self.sheet.splitlines()
                                     if re.match(r'\| \d\. ', l))}

    def test_restricted_eligibility_is_not_against_room(self):
        against, kept = self.rows()['3'][2].split(' Not against it: ', 1)
        self.assertNotIn('eligibility restricted', against)
        self.assertTrue(kept.startswith('eligibility restricted to outputs keeping every dependence beyond'), kept[:50])
        premises = 'balance, and the family with the beyond gaining nothing, every optimum breaks none of them'
        self.assertIn(premises, kept)
        self.assertIn(premises, section(page(THEORY + 'chapters/05-COLLECTIVES.md'), 'Restricted to outcomes keeping', '(`Flow.'))

    def test_lock_row_names_the_share_premise(self):
        row = self.rows()['4'][2]
        self.assertIn("(premises: selection not lowering the target's share under a rule favouring it; the rule read "
                      'monotonically from the share;', row)
        self.assertIn("selection lowers the target's share under a rule favouring it", row.split('(premises:')[0])
        self.assertIn("Where selection does not lower a target's share under a rule favouring it", judge_audit(self.text))

    def test_sheet_kept_short_and_listed(self):
        self.assertLessEqual(navigation.prose_counts(self.sheet)[0], 560)
        self.assertIn('(USES-EXAMPLES.md#the-judge-audit-as-a-sheet)', page(USES))
        for rel in (USES, EXAMPLES):
            self.assertNotRegex(page(rel), r'(?i)one[- ]screen', rel)


class OnePage(unittest.TestCase):
    def t7_cell(self):
        row = next(l for l in page(ONE_PAGE).splitlines() if '#r-closed-capture' in l and l.startswith('|'))
        return row.split(' | ')[2]

    def test_t7_cell_short_with_its_qualifiers(self):
        cell = self.t7_cell()
        self.assertLessEqual(navigation.prose_counts(cell)[0], 120)
        for phrase in ('Proved for any type, in the model only, without noise', 'chapters/02-MAP.md#t7',
                       'in context', 'formation by training untested'):
            self.assertIn(phrase, cell)

    def test_scope_clause_and_frozen_defined(self):
        case = next(p for p in page(ONE_PAGE).split('\n\n') if p.startswith('**One case.**'))
        self.assertIn('its predictions and scoring fixed before it ran', case)
        self.assertIn(SECOND_CLAUSE, case)

    def test_plain_sentence_before_the_root(self):
        before = page(ONE_PAGE).split('**The root.**')[0].rstrip().split('\n\n')[-1]
        self.assertTrue(before.startswith("In plain words, the account's root is a small calculus"), before[:60])
        self.assertNotIn('formal base', page(ONE_PAGE))

    ROUTE = {ONE_PAGE: ('A shorter route:', 'ten-minute', ('**What it is.', '**One case.', '| | What', '**The ethics.')),
             THEORY + 'ONE-PAGE.zh.md': ('较短的读法：', '十分钟', ('**它是什么。', '**一个情形。', '| | 本论说什么', '**伦理。'))}
    ETHICS_ENDS = {THEORY + 'ONE-PAGE.zh.md': '在这个情形中'}

    def route(self, rel, text, leads):
        paras = text.split('\n\n')
        chosen = [p for p in paras if p.startswith(leads)]
        end = self.ETHICS_ENDS.get(rel)
        if end and any(p.startswith(end) for p in paras):
            at = next(i for i, p in enumerate(paras) if p.startswith(leads[-1]))
            stop = next(i for i, p in enumerate(paras) if i > at and p.startswith(end))
            chosen += paras[at + 1:stop]
        return chosen

    def test_marks_a_shorter_route_named_by_what_it_is(self):
        for rel, (label, ten, leads) in self.ROUTE.items():
            text = page(rel)
            head = text.split(leads[0])[0]
            chosen = [p for p in text.split('\n\n') if p.startswith(leads)]
            self.assertEqual(len(chosen), 4, rel)
            self.assertEqual(len(self.route(rel, text, leads)), 4, rel)
            self.assertIn(label, head, rel)
            if span(navigation.reading_time('\n\n'.join(self.route(rel, text, leads))))[0] > 10:
                self.assertNotRegex(head, '(?<![一二三四五六七八九])' + ten, rel)

    @staticmethod
    def zh_number(s):
        digits = dict(zip('一二三四五六七八九', range(1, 10)))
        tens, _, ones = s.partition('十')
        return (digits.get(tens, 1) * 10 + digits.get(ones, 0)) if '十' in s else digits[s]

    def test_the_chinese_times_are_computed_times(self):
        rel = THEORY + 'ONE-PAGE.zh.md'
        text, (label, _, leads) = page(rel), self.ROUTE[rel]
        whole = re.search(r'\*约([一二三四五六七八九十]+)至([一二三四五六七八九十]+)分钟读完', text)
        part = re.search(label + r'.*?（约([一二三四五六七八九十]+)至([一二三四五六七八九十]+)分钟）', text)
        chosen = '\n\n'.join(self.route(rel, text, leads))
        for found, counted in ((whole, text), (part, chosen)):
            self.assertIsNotNone(found)
            self.assertEqual((self.zh_number(found.group(1)), self.zh_number(found.group(2))), span(navigation.reading_time(counted)))


class StatedTimes(unittest.TestCase):
    def stated_words(self, text, pattern):
        m = re.search(pattern, text)
        self.assertIsNotNone(m, pattern)
        return number(m.group(1)), number(m.group(2))

    def stated_digits(self, text, pattern):
        m = re.search(pattern, text)
        self.assertIsNotNone(m, pattern)
        return int(m.group(1)), int(m.group(2))

    def test_stated_times_are_computed_times(self):
        uses = page(USES)
        examples = page(EXAMPLES)
        one = page(ONE_PAGE)
        cmap = page(THEORY + 'CANONICAL-MAP.md')
        self.assertEqual(self.stated_digits(uses, r'\*Reading time: (\d+)–(\d+) minutes for this whole page'), span(navigation.reading_time(uses)))
        wtm = section(uses, '<a id="why-this-matters"></a>', '<a id="the-full-table"></a>')
        wtm_span = span(navigation.reading_time(wtm))
        self.assertEqual(self.stated_digits(uses, r'(\d+)–(\d+) minutes for \*\*Why this matters\*\* alone'), wtm_span)
        self.assertLessEqual(wtm_span[1], 5)
        self.assertEqual(self.stated_digits(uses, r'(\d+)–(\d+) minutes for \[the worked examples\]'), span(navigation.reading_time(examples)))
        self.assertEqual(self.stated_digits(examples, r'\*Reading time: (\d+)–(\d+) minutes for the whole page'), span(navigation.reading_time(examples)))
        one_span = span(navigation.reading_time(one))
        self.assertEqual(self.stated_words(one, r'\*([A-Za-z-]+) to ([A-Za-z-]+) minutes to read'), one_span)
        self.assertLessEqual(one_span[1], 20)
        cmap_span = span(navigation.reading_time(cmap))
        self.assertEqual(self.stated_words(cmap, r'\. ([A-Za-z-]+) to ([A-Za-z-]+) minutes to read'), cmap_span)
        # No hard cap on the canonical map's length (Ren, 30 November 2026: text size is not to hold landings up);
        # its stated time must still be the computed one.

    def test_stated_shorter_route_on_one_page_is_computed(self):
        text = page(ONE_PAGE)
        stated = self.stated_words(text, r'\*\*The ethics\*\* \(([A-Za-z-]+) to ([A-Za-z-]+) minutes\)')
        self.assertEqual(stated, span(navigation.reading_time('\n\n'.join(ten_minute_part(text)))))
        self.assertLessEqual(stated[1], 10)


class MethodAndGlossariesAtTheirStrength(unittest.TestCase):
    """AG review, seventh pass (9 November 2026), on the sixth pass's two cold readings: 08, the glossaries and MAP say the
    ethics no stronger than its theorems. Widening is what every additive weighting counting each listed item above zero
    ranks higher (`Weighting.widens_iff_every_positive`), not what every way of counting agrees on; ranking by it adds no
    premise beside a life's own concern; that a life forms such an order is not shown (07 §4.9: persisting filters what was
    chosen); one-way concern need not count dependents; C is a requirement on an order; the one-center result and the
    mutual-dependence route are read across all steps and compose directly; admissions end, not courses.

    Eighth pass (10 November 2026), on the seventh pass's two cold readings: C has a `living` parameter, and the short gloss
    holds with every claim counted as living (H12); self-concern is defined where it is used, with its quantifiers (H14,
    H15); "one way" names only relations running one way, not the path result's direction, and the path result keeps its
    finite list and decided admission (H15); seeing is needed for a choice to answer to a loss (H13); the condition in
    time, from J3 (07 §4.11): from some step on, exactly mutual dependence in time, and the one-center bound from what lies
    at or before a center (H16); ranking by widening adds no premise "and", not "so" (H19); item 12 by J1 (H17)."""

    RETIRED = ('every way of counting each thing as worth something', 'argued, not shown', 'what each center continues with',
               'as among dated occurrences', 'read without time', 'not stated as one theorem',
               'does not reach those who depend on one', 'names the property of an order', 'no second premise beside',
               # the eighth pass
               'so ranking by widening adds no premise', 'So ranking by widening adds no premise',
               'seeing them is needed and not enough', 'seeing them is needed, and not enough',
               'if a life holds its own continuation as an order', 'an order holding one\'s own continuation ranks',
               'one way, every extension', 'one way (`Web.extension_ranked', 'fit in a finite list, one way',
               'admissions end, one way', 'one way only', 'This fixes, one way,', 'courses that go on forming without end it is not shown',
               'holds along an acyclic relation, every standpoint', 'which relation a center continues along')
    RETIRED_ZH = ('有所值的计法', '已论证、未表明', '与之一同延续', '标有日期的诸发生', '不计时间而读', '持续推出', '不是第二个前提',
                  # the eighth pass
                  '看见它们是必要的，却不足够')

    def test_method(self):
        text = page(METHOD)
        ethics = text[text.index('<a id="where-the-ethics-sits">'):text.index('**A premise used is not a premise discharged.**')]
        # AG-F (10 November 2026, round 6's two high findings: the chain repeated, the ethics led by widening): 08 §2 says
        # where the ethics sits, dynamics first, the hinge once with its standing, and leaves the scope to 07 §4; the pins of
        # the chain's scope (level paths, the persisting line's course, the in-time detail, the one-center bound) moved there
        for phrase in ('The ethics emerges from continuation.', '"Emerges" names neither a derivation nor a shown development',
                       # AG-F's fix round (astra's high finding): whether and when costs come back in time is the dynamics'
                       'Where relations of being affected close, read across all steps, whatever bears the costs of a life\'s '
                       'course lies within what can, at some remove, affect its own going on',
                       'and whether and when those costs come back to it in time is part of the dynamics ([07 §4.11]('
                       '07-SIGNIFICANCE.md#condition-in-time))',
                       'where they run one way, the losses of those who depend on it never come back to it',
                       'every additive weighting that counts each listed item above zero ranks it higher',
                       'Call a life\'s order over courses *self-concerned* when it ranks above what it widens every widening '
                       'that adds to its own continuation, read as what lies within its reach',
                       'C is a requirement on an order (`Comparison F living Better`)',
                       'With every claim counted as living, as on level paths (`Web.paths_extension_iff_widens`)',
                       # the breadth of a life's reach after the definition (the ninth pass, Fable, 2.1)
                       "A life's reach, along being affected, holds everything that can affect its continuation at some "
                       'remove: what sustains it and what draws on the same conditions alike.',
                       # the in-time form named as another predicate (the ninth pass, K3), its detail at 07 §4.11
                       'Read in time, it cannot hold over every step, since nothing reaches back',
                       'its form from some step on, another predicate, holds exactly where the flow is mutually dependent in time',
                       'A course widens another when it keeps all the other keeps and lets more form, more future: a relation '
                       'between two courses',
                       'The hinge of the ethics is proved on models, on a finite listing, and is near-definitional: where the '
                       'condition held de se holds, '
                       'as where relations of being affected close, a self-concerned order already ranks every widening above',
                       'Its scope, between level paths and where this route is silent, is [07 §4]('
                       '07-SIGNIFICANCE.md#r-self-concern-and-c-under-the-condition)',
                       'Seeing them is needed there for a choice to answer to their loss, and not enough',
                       'C names the requirement that an order rank each course above every course it widens',
                       'C is no longer introduced as a second foundation of the ethics; the name stays for the requirement '
                       'particular theorems take.',
                       'what the models show of persisting is a filter on what was chosen, not an order formed',
                       'compose directly, though no single theorem states the composite',
                       "concern for one's own continuation need not count those who depend on one: nothing in it requires "
                       'their losses to count'):
            self.assertIn(phrase, ethics)
        for phrase in ('admitted pairs fit in a finite list', "Ranking by widening adds no premise beside the life's own concern",
                       'On a fixed listing, self-concern and increasing admission coincide'):
            self.assertNotIn(phrase, ethics)
        # the chain's scope said once in 08, at the open target's item 12; elsewhere what C asks between listed level paths
        self.assertEqual(text.count('admitted pairs fit in a finite list'), 1)
        for phrase in self.RETIRED:
            self.assertNotIn(phrase, text)
        # the review's verdict quoted in its own words and dated, not paraphrased in the present (F7)
        self.assertIn('"The theory shows exactly where its ethics\' premises sit: scope in the condition, order in C, practical '
                      'judgment in A, L and the practical commitments, and it proves that the condition alone ranks nothing"',
                      text)
        self.assertNotIn('C is the monotonicity of opportunity sets', text)
        # item 12 by J1's wording (07 §4.13), with the stake a hypothesis, never "only where ending alone is at stake" (H17)
        item = text[text.index('12. **How scope and order form**'):text.index('The goal records\' targets map onto these items')]
        for phrase in ('wherever only ending was at stake there', '`Flow.returning_downstream_iff_mutuallyDependent`',
                       'where a line persists, the course actually taken is never such a path', 'so that their admissions end',
                       'additive weightings counting each listed item above zero'):
            self.assertIn(phrase, item)
        for phrase in ('only where ending alone is at stake', 'courses that end', 'from the positive weightings'):
            self.assertNotIn(phrase, item)
        # the ninth pass: the persisting line's course with its hypotheses (K7); the met-pair result with what does the joining
        # (K2 b); the direction offered under the condition, its schema not using it (K4)
        self.assertIn("under 07 §4.9's activity, support and descent hypotheses, where a line persists, the course actually "
                      'taken is never such a path', item)
        # the ninth pass's last text round (Ren, 10 November 2026: the dynamics connected and mapped, not "widening is
        # better"): item 12 opens with the target by the dynamics, how a self-concerned order forms among it, and no longer
        # names how orders ranking widening above form as the target
        self.assertIn('How scope and order form within the dynamics, as dynamics connected to the rest of the map: among them, '
                      'whether and how a life forms a self-concerned order', item)
        self.assertIn('and how a self-concerned order forms within the dynamics, not yet shown', item)
        for phrase in ('how orders ranking widening above form', 'Which formations hold an order ranking every widening above',
                       'the course a persisting line takes', 'the course of a line that persists'):
            self.assertNotIn(phrase, text)
        self.assertIn("the order's marking covers the center's closure and admission is decided", item)
        direction = text[text.index('4. **The alignment direction on the spine**'):text.index('5. **What widening compares**')]
        self.assertIn('take J1/J2 and compare moves by what their outcomes admit, and do not use the condition', direction)
        for phrase in ('Where it holds read across all steps, a course widens', 'There, a course',
                       'in most of them any order meeting the requirement C'):
            self.assertNotIn(phrase, text)

    def test_glossaries_and_map(self):
        en, zh, where = page('GLOSSARY.md'), page('GLOSSARY.zh.md'), page('MAP.md')
        for text in (en, where):
            self.assertIn('the requirement that an order rank each course above every course it widens', text)
            for phrase in self.RETIRED + ('the order ranking a course above every course it widens',):
                self.assertNotIn(phrase, text)
        self.assertIn('every additive weighting that counts each listed item above zero ranks it higher', en)
        # the eighth pass's Chinese reader: persisting said as the Chinese fronts say it, and the quantifier placed as
        # `increasingInOwn_iff_increasing_iff_marks` states it, (for every order, coincide) exactly when every item is marked
        # the ninth pass (K10): persisting's filter said plainly, its fuller form kept in a parenthesis
        self.assertIn('生命是否会形成这种次序，尚未表明；在证明中它是假设；模型所显示的持续存在，只限定了哪些选择可能已经发生（对已作选择的一道筛选），'
                      '并不表明作选择者持有或形成了某种次序', zh)
        self.assertIn('凡给每个所列之物一个大于零的权重、再把权重相加的计法，一致排得更高的，恰好就是扩大', zh)
        # the ninth pass's last text round (10 November 2026): one word, 计法, through the widening row (the ninth pass's
        # Chinese reader); the breadth of a life's reach after self-concern's definition and the course actually taken, as
        # 07 and the fronts say them (Fable, ninth cold reading, 2.1 and 2.2)
        widening_zh = next(l for l in zh.splitlines() if l.startswith('| 扩大（widening）'))
        self.assertNotIn('赋权', widening_zh)
        self.assertIn('当且仅当每一个这样的计法都把它排得更高', widening_zh)
        self.assertIn('这里把自身的延续读作自身所能到达的一切。沿“受影响”这一关系，生命所能到达的，包括一切能隔着若干环节影响其延续的'
                      '东西：维持它的，与它取用同一些条件的，都在其中。', zh)
        # 列入, not 落入 (pass 9c's verifier); the persisting line's course itself is now said at 07 §4 (AG-F, below)
        self.assertNotIn('从不落入', zh)
        # the life named, since "Its" read as the order's (pass 9c's verifier)
        self.assertIn("read as what lies within its reach. A life's reach, along being affected, holds everything that can affect "
                      'its continuation at some remove: what sustains it and what draws on the same conditions alike.', en)
        self.assertNotIn('the course of a line that persists', en)
        self.assertIn('依存若只沿一个方向，对自身延续的关切未必把依存于它的那些也算进来', zh)
        self.assertIn('| 广者居上（第六章之名；中文版专有） |', zh)
        self.assertEqual(zh.count('以广为愈'), 1)
        self.assertIn('旧名以广为愈（至 2026 年 11 月 9 日）', zh)
        self.assertNotIn('以从己方式（de se）持有，即它位于该中心沿一个关系与之一同延续者之内', zh)
        for phrase in self.RETIRED_ZH:
            self.assertNotIn(phrase, zh)
        # one Chinese term for de se in the glossary: 从己, not the records' 自承
        self.assertNotIn('自承', zh)
        self.assertIn('| 从己、从言（de se, de dicto） |', zh)
        # the eighth pass: C with `living`, self-concern defined with its quantifiers, the condition in time, the
        # one-center bound, seeing needed for a choice to answer to a loss, "and" before "adds no premise"
        for phrase in ('the name of a requirement on an order (`Comparison`, with a parameter `living`)',
                       # the ninth pass: self-concern in the anchor's words (K6), the quantifier as the Lean places it (K5),
                       # the in-time form as 07 says it (K3), the one-center bound from what lies at or before a center
                       "a life's order over courses is self-concerned when it ranks above what it widens every widening that "
                       'adds to its own continuation, read as what lies within its reach',
                       'its form from some step on, another predicate, holds exactly where the flow is mutually dependent in time',
                       "through exchanges and each one's going on, the steps reached differing",
                       "(`«续无外当且仅当后与独»`, `«独则同一中心»`), and over what comes after",
                       '#r-self-concern-through-dependence',
                       '`Flow.unrestrictedEventually_iff_mutuallyDependentInTime`', '`«续无外当且仅当后与独»`', '`TwoSources.apart`',
                       'seeing them is needed for a choice to answer to their loss, and not enough',
                       # AG-F (10 November 2026, round 6's two high findings): the ethics as a term, dynamics first, said
                       # in the one line the fronts share; widening a relation between two courses; each row that restated
                       # the chain says its result in one clause and links 07 §4
                       '| ethics (伦理) | every evaluation is with respect to something that formed: there is no should beyond '
                       'becoming and no good and evil set over it; right and wrong form within it, in people and AI; how what '
                       'an evaluation answers to is built and what relations it opens and closes belong to the map, when it is '
                       'legitimate for what it is for belongs there too and is open, and the represented dynamics alone fix no '
                       'significance',
                       '#with-respect-to)); and the ethics emerges from continuation, from a life going on through what sustains it',
                       'counting the losses that never come back to whoever causes them',
                       'It says how two courses differ (one widens the other, they keep the same, or they are mixed), with no '
                       'premise; which of two courses ranks above is the order a result takes',
                       'a self-concerned order already ranks every widening above, on a finite listing',
                       'Where the condition holds de se and admission is decided, self-concern does what C asks between two '
                       'listed level paths'):
            self.assertIn(phrase, en)
        for phrase in ('admitted pairs fit in a finite list', 'ranking by widening adds no premise',
                       'Ranking by widening reads only', 'On a fixed listing, self-concern and increasing admission coincide'):
            self.assertNotIn(phrase, en)
        for phrase in ('可列入一个有限列表的两条水平路径', '按扩大排序', '在一个固定列表上，自我关切与随容纳而递增'):
            self.assertNotIn(phrase, zh)
        for phrase in ('对一种次序的一项要求之名（`Comparison`，带一个参数 `living`）', '它把一个进程排在它所扩大的每一个进程之上',
                       # the ninth pass (K3, K6, K10)
                       '这里把自身的延续读作自身所能到达的一切',
                       '从任一步的任一形成出发，经由交换与各自的延续，每一个形成都会在此后某一步被到达',
                       '每一个延续都能隔着若干环节',
                       '`Flow.unrestrictedEventually_iff_mutuallyDependentInTime`', '`«续无外当且仅当后与独»`', '`TwoSources.apart`',
                       '要让选择因它们的损失而改变，就得看见它们，但看见还不够',
                       # AG-F: the ethics row and widening as a relation, as the English
                       '| 伦理（ethics） | 每一个评价都相对于某个已形成之物：生灭变化之外没有应当，也没有凌驾其上的善与恶',
                       '评价所相对之物怎样构成、开启和关闭哪些关系，都在图上；就其所服务的目的而言何时正当，也在图上，尚未解决',
                       '它说的是两条进程如何不同（一条扩大另一条，二者保持相同，或者混合），这不需前提',
                       '且能判定容纳与否之处，自我关切在所容纳者已列入一个有限列表的两条水平路径之间，做到 C 在那里所要求的'):
            self.assertIn(phrase, zh)
        # AG-F: MAP says the ethics in the fronts' one line, dynamics first, and the hinge once with its standing; the
        # chain's scope and its reading in time are left to 07 §4 and §4.11
        self.assertIn('Every evaluation is with respect to something that formed: there is no should beyond becoming and '
                      'no good and evil set over it; right and wrong form within it, in people and AI; how what an evaluation '
                      'answers to is built', where)
        self.assertIn('#with-respect-to)); and its ethics emerges from continuation', where)
        self.assertIn('self-concern, an order ranking above what it widens every widening that adds to its own continuation, '
                      'read as what lies within its reach', where)
        # AG-F's fix round: near-definitional, as 07 §4 says (Fable, M1)
        self.assertIn('The hinge of the ethics is proved on models, on a finite listing, and is near-definitional: where relations '
                      'of being affected close, a self-concerned order already ranks every widening above', where)
        self.assertEqual(where.count('ranks every widening above'), 1)
        self.assertNotIn('read in time, the continuation condition cannot hold over every step', where)
        # the ninth pass: the aim as AGENTS.md states it (K8), and the direction's J1/J2 among the orders a ranking result
        # names (K4)
        self.assertIn(agents_aim(), where)  # DW (13 November 2026): by reference
        # AG-F's fix round: the aim's whole sentence in AGENTS.md's words, as the first screen now says it
        self.assertNotIn('a joint selection that reads beyond its own share', where)
        self.assertNotIn('people, institutions and trained systems', where)
        self.assertIn("such as the direction's J1/J2, whose theorems compare moves by what their outcomes admit and do not use "
                      'the condition', where)
        for text in (en, zh, where):
            for phrase in ('come to bear on every other', 'holds only from some step on', 'For every order on a fixed listing',
                           '容纳已判定', '只证明了这一方向', '范围之内者'):
                self.assertNotIn(phrase, text)


if __name__ == '__main__':
    unittest.main()
