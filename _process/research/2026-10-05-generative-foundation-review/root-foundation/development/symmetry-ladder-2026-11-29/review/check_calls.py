#!/usr/bin/env python3
"""Lane S, job 2: for each call claimed on THE-LADDER.md or joined/RESULT.md, check that the
callee's name occurs in the caller's proof text in the joined Lean.

Read-only. Run: python3 -I check_calls.py  (paths are absolute).

A caller is found by the suffix of its full name (namespaces tracked) in the named file.
Proof text: the declaration block from its first ':=' (or first line starting with '|' when the
proof is by equations), up to the next declaration, doc comment or 'end'.
Match: the callee's dotted name, or a suffix of it with at least two components (one when the
callee has one), occurs as an identifier token (possibly inside a longer qualified name); else
the last component as a bare token (an opened namespace); else as dot notation ('.cancel').
The last two are reported as such and were checked by hand.
One level of indirection is also reported: a helper named in the proof, defined in the joined
files, whose own proof names the callee.
"""
import re, sys, pathlib

ROOT = pathlib.Path('/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined')
FILES = sorted(list((ROOT / 'overlay/Becoming').glob('*.lean')) + list((ROOT / 'symmetry-ladder').glob('*.lean')))

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)')
NS = re.compile(r'^\s*namespace\s+(\S+)')
SEC = re.compile(r'^\s*section\b\s*(\S*)')
END = re.compile(r'^\s*end\b\s*(\S*)')

def parse(path):
    lines = path.read_text().splitlines()
    stack = []          # list of (kind, name)
    decls = []          # (fullname, start, kind)
    starts = []
    for i, ln in enumerate(lines):
        m = NS.match(ln)
        if m:
            stack.append(('ns', m.group(1))); starts.append(i); continue
        m = SEC.match(ln)
        if m and not ln.strip().startswith('section_'):
            stack.append(('sec', m.group(1))); starts.append(i); continue
        m = END.match(ln)
        if m and stack:
            stack.pop(); starts.append(i); continue
        m = DECL.match(ln)
        if m:
            prefix = '.'.join(n for k, n in stack if k == 'ns')
            full = (prefix + '.' if prefix else '') + m.group(2)
            decls.append((full, i, m.group(1)))
            starts.append(i)
        elif ln.lstrip().startswith('/--') or ln.lstrip().startswith('/-!'):
            starts.append(i)
    starts = sorted(set(starts))
    out = {}
    for full, i, kind in decls:
        nxt = next((s for s in starts if s > i), len(lines))
        block = '\n'.join(lines[i:nxt])
        k = block.find(':=')
        if k < 0:
            mm = re.search(r'^\s*\|', block, re.M)
            k = mm.start() if mm else 0
        out.setdefault(full, []).append((path, i + 1, block[k:]))
    return out

INDEX = {}
for f in FILES:
    for full, entries in parse(f).items():
        INDEX.setdefault(full, []).extend(entries)

def find(caller, filehint):
    hits = []
    for full, entries in INDEX.items():
        if full == caller or full.endswith('.' + caller):
            for e in entries:
                if filehint in e[0].name:
                    hits.append((full,) + e)
    return hits

def tok(name):
    # a qualified longer name ending in `name` also counts (preceding '.' allowed)
    return re.compile(r'(?<![A-Za-z0-9_\'])' + re.escape(name) + r'(?![A-Za-z0-9_\'])')

def bare(name):
    # the last component alone, not after a '.', as under an `open` of its namespace
    return re.compile(r'(?<![A-Za-z0-9_\'.])' + re.escape(name) + r'(?![A-Za-z0-9_\'])')

def match(callee, text):
    parts = callee.split('.')
    need = min(2, len(parts))
    for n in range(len(parts), need - 1, -1):
        suf = '.'.join(parts[-n:])
        if tok(suf).search(text):
            return 'yes', suf
    last = parts[-1]
    if len(parts) > 1 and bare(last).search(text):
        return 'yes (bare name, namespace opened)', last
    if re.search(r'\.' + re.escape(last) + r'(?![A-Za-z0-9_\'])', text):
        return 'yes (dot notation .%s)' % last, last
    return 'no', None

def indirect(callee, text):
    names = set(re.findall(r'[A-Za-z_][A-Za-z0-9_\'.]*', text))
    found = []
    for full, entries in INDEX.items():
        short = full.split('.')
        if any(n == full or full.endswith('.' + n) for n in names if '.' in n or len(n) > 3):
            for (_, _, body) in entries:
                if match(callee, body)[0].startswith('yes'):
                    found.append(full)
    return sorted(set(found))

# (caller, file hint, callee, where the claim is made)
CLAIMS = [
    ('kept_unseen_kept', 'SymmetryLadder', 'triconj_le_both', 'LADDER 29, 54; RESULT 20'),
    ('triconj_le_both', 'ConjugatePairing', 'triconj', 'RESULT 20 ("which is triconj plus conj_unique")'),
    ('triconj_le_both', 'ConjugatePairing', 'conj_unique', 'RESULT 20'),
    ('SymmetryLadder.Storage.course', 'SymmetryLadder', 'WeightedCourses.Storage.course', 'LADDER 31, 76, 176; RESULT 22, 31'),
    ('SymmetryLadder.Storage.cycle', 'SymmetryLadder', 'WeightedCourses.Storage.cycle', 'same'),
    ('SymmetryLadder.no_storage_of_gaining_cycle', 'SymmetryLadder', 'WeightedCourses.no_storage_of_gaining_cycle', 'same'),
    ('SymmetryLadder.conserving_of_two_way', 'SymmetryLadder', 'WeightedCourses.conserving_of_two_way', 'same'),
    ('SymmetryLadder.Conserving.course', 'SymmetryLadder', 'WeightedCourses.Conserving.course', 'same'),
    ('SymmetryLadder.Conserving.same_net', 'SymmetryLadder', 'WeightedCourses.Conserving.same_net', 'same'),
    ('SymmetryLadder.dissipative_is_storage', 'SymmetryLadder', 'WeightedCourses.dissipative_is_storage', 'same'),
    ('SymmetryLadder.Storage.pullback', 'SymmetryLadder', 'WeightedCourses.Storage.pullback', 'same'),
    ('course_by_weighted', 'RealStorage', 'WeightedCourses.Storage.course', 'LADDER 76; RESULT 56'),
    ('cycle_nonneg_by_weighted', 'RealStorage', 'WeightedCourses.Storage.cycle', 'LADDER 76; RESULT 56'),
    ('Specker3.noGlobal', 'WeightedCourses', 'Potential.cycle', 'LADDER 35 ("follow from the potential law")'),
    ('CHSH4.noGlobal', 'WeightedCourses', 'Potential.cycle', 'LADDER 35'),
    ('CycleEdges.even_of_potential', 'WeightedCourses', 'Gluing.Cycle.met_iff_even', 'LADDER 35'),
    ('logMoment_conj', 'ConjugateDV', 'dvObjective_le_riskSensitiveValue', 'LADDER 54'),
    ('logMoment_conj', 'ConjugateDV', 'dvObjective_tiltedLaw', 'LADDER 54'),
    ('logMoment_conj', 'ConjugateDV', 'donsker_varadhan_isLUB', 'LADDER 21, 144 ("is the landed donsker_varadhan_isLUB in conjugate form")'),
    ('conj_eq_logMoment', 'ConjugateDV', 'conj_unique', 'LADDER 21 ("By uniqueness")'),
    ("conj'_eq_klCost", 'ConjugateDV', "conj'_unique", 'LADDER 21 ("By uniqueness")'),
    ('entails_iff_within_kernel', 'SymmetryLadder', 'postFixed_guardBoxOp_iff', 'LADDER 60'),
    ('not_entails_of_kernel', 'SymmetryLadder', 'entails_iff_within_kernel', 'LADDER 60 ("re-derives Closed.not_entails from it")'),
    ('gap_zero_by_markov', 'OpennessStorage', 'spread_eq_zero', 'LADDER 98; RESULT 94'),
    ('square_fixed_iff_gap_zero', 'OpennessStorage', 'avg_sq_of_conserved', 'LADDER 98; RESULT 94'),
    ('conserved_and_square_iff_by_gap', 'OpennessStorage', 'square_fixed_iff_gap_zero', 'LADDER 98; RESULT 94 ("from the two")'),
    ('conserved_and_square_iff_by_gap', 'OpennessStorage', 'gap_zero_iff_const_along', 'same'),
    ('conserved_and_square_iff_by_kraus', 'KrausConserved', 'fixed_and_square_iff_commute', 'LADDER 100 ("a proof term that calls the quantum law")'),
    ('core_erased_eq', 'RecurrentCore', 'Law.Lossless.cancel', 'LADDER 104 ("by calls of Recurrence\'s laws")'),
    ('coreLaw_lossless', 'RecurrentCore', 'Law.lossless_of_returns', 'LADDER 104 (same sentence)'),
    ('classical_gap_of_conserved', 'SchwarzGap', 'avg_sq_of_conserved', 'LADDER 118'),
    ('commutator_sum_sq_by_intertwine', 'SchwarzGap', 'intertwine_sum_sq', 'LADDER 118 ("the same sum at B = A")'),
    ('family_blind_on_open_course', 'ReturnInReadings', 'blind_on_open_course', 'LADDER 122; RESULT 129'),
    ('never_returns_of_unfolds', 'ReturnInReadings', 'Unfolds.never_returns', 'LADDER 122'),
    ('blind_on_open_course', 'ReturnInReadings', 'revisits_within', 'LADDER 162 ("is Recurrence\'s revisits_within")'),
    ('eventually_returning', 'ReturnInReadings', 'reads_orbit', 'LADDER 162 ("carried back by reads_orbit")'),
    ('eventually_returning', 'ReturnInReadings', 'idempotent_scale_of_list', 'LADDER 162 ("the third part\'s core theorem at the reduced law"; callee read as the list theorem)'),
    ('reflectionPairing', 'ReflectionPairing', 'reflections_keep_mutually', 'RESULT 51'),
    ('eq_zero_of_absorbing_as_case', 'LocksAndSpread', 'eq_zero_of_reach_set', 'RESULT 123 ("the lock law and its case")'),
]

def main():
    rows = []
    for caller, hint, callee, where in CLAIMS:
        hits = find(caller, hint)
        if not hits:
            rows.append((caller, callee, 'caller not found', '', where)); continue
        if len(hits) > 1:
            locs = ', '.join('%s:%d' % (h[1].name, h[2]) for h in hits)
            rows.append((caller, callee, 'caller ambiguous (%s)' % locs, '', where)); continue
        full, path, line, text = hits[0]
        verdict, suf = match(callee, text)
        extra = ''
        if verdict == 'no':
            ind = indirect(callee, text)
            if ind:
                extra = 'indirect through ' + ', '.join(ind)
        rows.append(('%s (%s:%d)' % (full, path.name, line), callee, verdict, extra or (suf or ''), where))
    w = sys.stdout.write
    w('| caller (file:line) | claimed callee | in proof text | matched as / note | claim made at |\n|---|---|---|---|---|\n')
    for r in rows:
        w('| `%s` | `%s` | %s | %s | %s |\n' % r)
    n_yes = sum(1 for r in rows if r[2].startswith('yes'))
    w('\n%d claims, %d yes, %d other\n' % (len(rows), n_yes, len(rows) - n_yes))

if __name__ == '__main__':
    main()
