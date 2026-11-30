"""Readability lint for canonical result records, and the schema-downgrade check.

Reports, never rewrites. The lint judges form only: process narration in public fields,
boundaries written out that belong in standard_boundaries, rounds accreted in one field,
evidence disclaimers or restated status in the wrong field, a statement that opens with a
negation, items of more than two sentences in does_not_show and not_required, words of
exchange, a cross-reference written as prose, and (schema 1) a title that carries a statement
after a colon. Whether a boundary is substantive stays the author's reading.

No finding concerns how long a field is or how many items a list has. Ren, 30 November
2026: "don't set a hard limit on how many words things needs to be. If there needs to be
more words that is necessary, then so be it." Cutting repetition stays the writer's
judgement, not a number's (row NW).

Severity:
- schema 1: every finding is a warning, except on the optional `statement`, which
  is checked as strictly as in schema 2;
- schema 2: process markers in public fields and round accretion are errors;
  everything else warns;
- README `overview` fields: always warnings.

`downgrade` refuses a schema-2 record that returns to schema 1.
"""
from __future__ import annotations
from collections import Counter
import re

LIST_FIELDS = ('does_not_show', 'not_required', 'progress', 'laws', 'hypotheses')

PROCESS = [
    ('receipt-timestamp', re.compile(r'\b\d{8}T\d{6}(?:\.\d+)?Z\b')),
    ('round-number', re.compile(r'(?<![A-Za-z0-9_.])P\d{2,3}[a-z]?(?![A-Za-z0-9_])')),
    ('section-reference', re.compile(r'\bSections? \d+|§+\s?\d+|第\s?\d+\s?节')),
    ('date', re.compile(r'\b20\d\d-\d\d-\d\d\b')),
    ('round-narration', re.compile(r'\b(?:this|the present|each) (?:round|session)\b|\bthis record (?:adds|registers|receives|records)\b|\bhas landed\b|\bCodex\b|本轮|本次|已落地', re.I)),
    ('session-id', re.compile(r'\[[0-9a-f]{6}\]')),
]
ROUND = re.compile(r'P\d{2,3}[a-z]?|Sections? \d+|§+\s?\d+|第\s?\d+\s?节')
EVIDENCE = re.compile(r'\bno new (?:theorem|Lean|empirical|experiment|independent|mathemat)|\bnot recounted\b|'
                      r'\bno (?:new )?independent (?:acceptance|review)\b|无新|新增[^。；]{0,12}为零|不重计|无新增', re.I)
STATUS = re.compile(r'\bremains? (?:open|unproved|unestablished)|\b(?:is|are) (?:unproved|unestablished)\b|'
                    r'\bnot (?:yet )?(?:established|derived)\b|仍(?:开放|未)|尚未|未完成', re.I)
NEGATIVE_EN = re.compile(r"\b(?:not|no|nor|neither|without|cannot|does not|do not|never)\b|n't\b|\bremains? open\b", re.I)

# Boilerplate that recurs across records and belongs in standard_boundaries (keys of the shared file).
STOCK = {
    'discrete-steps': re.compile(r'[Ss]tated for discrete steps|discrete steps'),
    'decidability': re.compile(r'needs? (?:the determination )?decid\w+ \(a logical commitment\)|decidability \(a logical commitment\)'),
    'pointwise-properties': re.compile(r'in place of function extensionality'),
    'no-evaluation': re.compile(r'[Ee]valuates neither|[Cc]ontains no ethical predicate'),
    'names-provisional': re.compile(r"names? (?:are|is) (?:the AI['’]s choice|Ren['’]s to choose)|readings? (?:remain|are) Ren['’]s"),
    'no-ethical-premise': re.compile(r'[Nn]o ethical premise and no Lean axiom'),
    'zero-axiom-target-open': re.compile(r'zero-substantive-axiom (?:grounding|normative warrant|foundation)'),
    'omission-not-refutation': re.compile(r'omission in a weaker description does not|is no counterexample to fuller'),
    'conditional-not-universal': re.compile(r'[Cc]onditional laws do not make their antecedents universal'),
}
STOCK_FIELDS = ('claim', 'statement', 'limitations', 'does_not_show')
# A cross-reference repeated as prose; better as a typed link (related).
RESTATEMENT = re.compile(r'exact restatement for every world is')

# Words of exchange. Ren on a name (6 October): “这个词选的很诡异，太市场了，不够基本”. A
# structural word says what a relation does; a market word reads it as a transaction. Warned on
# schema-2 public fields; a record whose subject is an exchange keeps its words. The spine's
# declaration names are checked with the same list in check_becoming.py (MARKET_WORDS).
MARKET_EN = re.compile(r"\b(?:cost(?:s|ly|ing)?|charg(?:e|es|ed|ing)|budget(?:s|ed)?|pay(?:s|ing|ment|ments)?|paid|"
                       r"pric(?:e|es|ed|ing)|spend(?:s|ing)?|spent|accounting|credit(?:s|ed|ing)?|fees?|"
                       r"profit(?:s|able)?|fund(?:s|ed|ing)?)\b", re.I)
# “account” is left out: here it means an explanation (“the full account”).
MARKET_ZH = re.compile(r'付费|支付|预算|(?<![生形构组完达变造促合养现落集])成本|价格|花费|费用|利润|资金|记账|账户|收费|开销|代价|免费|信用')
# Scientific terms that contain such a word.
MARKET_ALLOWED = re.compile(r"Price(?:['’]s)? equation|credit assignment|electric charge", re.I)

# Public statement of the result: process narration is never acceptable here.
PUBLIC_FIELDS = ('title', 'statement', 'claim', 'overview.', 'does_not_show', 'not_required', 'laws', 'next_delta',
                 'limitations', 'counterexamples', 'progress')


def sentences(text, lang):
    if lang == 'zh':
        parts = re.split(r'(?<=[。；！？])', text)
    else:
        parts = re.split(r'(?<=[.;!?])\s+(?=[A-Z(“"`\[])', text)
    return [p.strip() for p in parts if p.strip()]


def text(value, lang):
    return value.get(lang, '') if isinstance(value, dict) and isinstance(value.get(lang), str) else ''


def text_fields(r):
    """(field label, language, text) for every public or evidence text in a record."""
    for key in ('title', 'statement', 'claim', 'limitations', 'correspondence', 'validation_scope', 'next_delta'):
        value = r.get(key)
        if isinstance(value, dict):
            for lang in ('en', 'zh'):
                yield key, lang, text(value, lang)
    for key in LIST_FIELDS:
        items = r.get(key)
        for i, item in enumerate(items if isinstance(items, list) else []):
            if isinstance(item, dict):
                for lang in ('en', 'zh'):
                    yield f'{key}[{i}]', lang, text(item, lang)
    items = r.get('counterexamples')
    for i, c in enumerate(items if isinstance(items, list) else []):
        if isinstance(c, dict) and isinstance(c.get('detail'), dict):
            for lang in ('en', 'zh'):
                yield f'counterexamples[{i}]', lang, text(c['detail'], lang)
    overview = r.get('overview') if isinstance(r.get('overview'), dict) else {}
    for key in ('title', 'summary', 'evidence'):
        if isinstance(overview.get(key), dict):
            for lang in ('en', 'zh'):
                yield f'overview.{key}', lang, text(overview[key], lang)


def lint(r):
    """Return findings: dicts with id, field, rule, severity and detail."""
    out = []
    v2 = r.get('schema_version') == 2
    ident = r.get('id', '<missing>')

    def add(field, rule, detail, hard=False):
        error = hard and not field.startswith('overview.') and (v2 or field.split('[')[0] == 'statement')
        out.append({'id': ident, 'field': field, 'rule': rule, 'severity': 'error' if error else 'warning', 'detail': detail})

    if v2:
        for key in ('does_not_show', 'not_required'):
            items = r.get(key) if isinstance(r.get(key), list) else []
            for i, item in enumerate(items):
                if isinstance(item, dict) and len(sentences(text(item, 'en'), 'en')) > 2:
                    add(f'{key}[{i}]', 'one-sentence', 'item has more than two sentences')

    markers_by_field = {}
    for field, lang, body in text_fields(r):
        base = field.split('[')[0]
        public = field.startswith(PUBLIC_FIELDS)
        for rule, pattern in PROCESS:
            hits = sorted(set(pattern.findall(body)))
            if hits:
                markers_by_field.setdefault(field, set()).update(hits)
                if public:
                    add(field, 'process-marker:' + rule, f'{lang}: ' + ', '.join(map(str, hits[:5])), hard=True)
        if v2 and public and not field.startswith('overview.'):
            words = (MARKET_ZH if lang == 'zh' else MARKET_EN).findall(MARKET_ALLOWED.sub('', body))
            if words:
                add(field, 'market-word', f'{lang}: ' + ', '.join(sorted(set(words))[:5]) + '; name what the relation does')
        if base in ('claim', 'statement', 'limitations', 'does_not_show', 'next_delta') and EVIDENCE.search(body):
            add(field, 'evidence-in-claim', f'{lang}: evidence disclaimer belongs in validation_scope')
        if lang != 'en':
            continue
        if RESTATEMENT.search(body):
            add(field, 'prose-cross-reference', 'state the restatement as a typed related link')
        if base in ('limitations', 'does_not_show'):
            n = sum(bool(STATUS.search(s)) for s in sentences(body, 'en'))
            if n:
                add(field, 'status-restatement', f'{n} sentence(s) restate open/unproved status')
        if base in STOCK_FIELDS:
            for key, pattern in STOCK.items():
                if pattern.search(body):
                    add(field, 'stock-boundary', f'use standard_boundaries key "{key}"')
        if field == 'statement' and body:
            lead_text = re.sub(r'^(?:Target|Open target|Candidate):\s*', '', body)
            # Mathematical negation is often the content of a theorem ("never returns"), so
            # claims are not checked; only the short statement must lead positively.
            ss = sentences(lead_text, 'en')
            neg = sum(bool(NEGATIVE_EN.search(s)) for s in ss)
            lead = re.split(r'[;:]| — ', ss[0])[0] if ss else ''
            # "makes no difference to" is the relation a theorem states (which differences make a difference), not a
            # negation to lead away from (13 November 2026, after the dig into what brings a doer back into a statement)
            if (lead and NEGATIVE_EN.search(lead) and not re.search(r'\b(?:exactly|only|iff)\b', lead)
                    and not re.search(r'\bma(?:kes?|de|king) no difference\b', lead, re.I)):
                add(field, 'negation-lead', f'{neg}/{len(ss)} sentences are negations; lead with what holds')
    for field, hits in markers_by_field.items():
        rounds = {h for h in hits if ROUND.fullmatch(str(h))}
        if len(rounds) >= 3:
            add(field, 'round-accretion', f'{len(rounds)} rounds/sections cited: per-round notes belong in history/progress', hard=True)
    title = text(r.get('title'), 'en')
    if not v2 and re.search(r':\s.{60,}', title):
        add('title', 'title-is-statement', 'split into a title and a statement')
    return out


def downgrade(old, new):
    """A record committed in schema 2 may not return to schema 1. Text growing is never a finding: the growth ratchet
    that stopped changed schema-1 records from lengthening their boundaries was lifted with the length caps (row NW,
    30 November 2026); by then every record was in schema 2."""
    if new.get('schema_version') != 2 and old.get('schema_version') == 2:
        return [{'id': new.get('id'), 'field': 'schema_version', 'rule': 'schema-downgrade', 'severity': 'error',
                 'detail': 'a schema-2 record may not return to schema 1'}]
    return []


def summary(findings):
    """Counts for a check report; the full list comes from `research.py lint`."""
    return {'findings': len(findings), 'records': len({f['id'] for f in findings}),
            'by_severity': dict(sorted(Counter(f['severity'] for f in findings).items())),
            'by_rule': dict(Counter(f['rule'] for f in findings).most_common())}
