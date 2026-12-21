"""Read the released table on stdin. Emit counts only. See PLAN.zh.md."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import sys
from collections import Counter, defaultdict

TABLE = 'b14ca69811c0e4c27355e8e45f0310c451452371194671e06adb6920cbbc00bc'


def replacements(code):
    # Post hoc reconciliation only. Read the list in the authors' text, never execute it.
    line = re.search(r"^o\.s\.r <- c\((.*)\)", code, re.MULTILINE)
    outside = set(re.findall(r'"([^"]+)"', line[1])) if line else set()
    if len(outside) != 3:
        raise ValueError('Could not identify the three replacement areas')
    return outside


def read_table(blob, outside=None):
    if hashlib.sha256(blob).hexdigest() != TABLE:
        raise ValueError('Expected Dataverse V1 file 3550256 in tabular format')
    rows = csv.DictReader(io.StringIO(blob.decode('utf-8-sig')), delimiter='\t')
    for row in rows:
        if outside:
            area = '.'.join(row[k + '.of.Residence'] for k in ('Division', 'Parish', 'Zone')).lower()
            if area in outside:
                continue
        yield row['Subject.ID'], int(row['Question.Number']), row['Data.Usable.mb']


def summarize(stream):
    groups = defaultdict(lambda: defaultdict(list))
    rows = usable = 0
    for source, question, code in stream:
        if (not source.strip() or source.strip().lower() in {'na', 'null'}
                or question not in range(1, 16) or code not in ('Yes', 'No')):
            raise ValueError('Missing source, unknown prompt or unexpected code')
        rows += 1
        usable += code == 'Yes'
        groups[source][question].append(code == 'Yes')

    duplicates = mixed = 0
    all_histories, single = [], []
    for by_prompt in groups.values():
        repeated = sum(len(items) > 1 for items in by_prompt.values())
        duplicates += repeated
        mixed += sum(any(items) and not all(items) for items in by_prompt.values())
        history = [any(by_prompt[q]) for q in sorted(by_prompt)]
        all_histories.append(history)
        if not repeated:
            single.append(history)

    return dict(rows=rows, usable_rows=usable, repeated_cells=duplicates, mixed_cells=mixed,
                all_sources=report(all_histories), no_repeated_cells=report(single))


def report(histories):
    out = dict(sources=len(histories), cells=sum(map(len, histories)),
               usable=sum(map(sum, histories)))
    for flag in (False, True):
        cohort = [h for h in histories if h[0] == flag]
        out['first_yes' if flag else 'first_no'] = dict(
            total=len(cohort), once=sum(len(h) == 1 for h in cohort),
            continued_same=sum(len(h) > 1 and all(x == flag for x in h) for h in cohort),
            later_other=sum(any(x != flag for x in h) for h in cohort))
    first = Counter(str(h.index(True)) if any(h) else 'none' for h in histories if not h[0])
    out['no_before_first_yes'] = dict(sorted(first.items()))
    out['filters'] = []
    for k in (1, 2, 3):
        # Subsequent recorded cells actually hidden, excluding those with no later cell.
        tails = [h[k:] for h in histories if len(h) > k and not any(h[:k])]
        out['filters'].append(dict(k=k, tails=len(tails), sources_lost=sum(map(any, tails)),
                                   hidden=sum(map(len, tails)), usable_lost=sum(map(sum, tails))))
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check-study', type=Path, help='Path to SolidWaste_BJPS.Rmd')
    study = parser.parse_args().check_study
    outside = replacements(study.read_text(encoding='utf-8')) if study else None
    print(json.dumps(summarize(read_table(sys.stdin.buffer.read(), outside)), indent=2))
