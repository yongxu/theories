"""Recompute PLAN.zh.md on the two unmodified tables. Python 3.10+, stdlib."""
from collections import Counter, defaultdict
from csv import DictReader
from hashlib import sha256
from math import fsum, log, sqrt
from pathlib import Path
from random import Random
import re
import sys

HASHES = {
    'qhnyw': 'f6d2ca191be4e499381e3d35d8c8360bc63becf23c4f7a39056861448db10fc0',
    'zhj7q': 'f0af7dcd20784f8e8fb4b0729ac8f54b76e7bf836fa05a58d99484c7b6be4da0',
}


def read(directory, name):
    path = directory / (name + '.csv')
    if sha256(path.read_bytes()).hexdigest() != HASHES[name]:
        raise ValueError('Input hash mismatch: ' + name)
    with path.open(encoding='utf-8', newline='') as stream:
        for row in DictReader(stream):
            yield (row['chainID'], int(row['generation']), int(row['trial'])), row


def gaps(rows, who='1'):
    times = sorted(int(x['timestamp']) for x in rows if x['participant_or_not'] == who)
    if len(times) == len(set(times)) == 13:
        return tuple(b - a for a, b in zip(times, times[1:]))
    return None


def center(x):
    m = fsum(x) / len(x)
    return [a - m for a in x]


def shape(v, middle=False):
    return center(list(map(log, v[3:9] if middle else v)))


def dot(x, y):
    return fsum(a * b for a, b in zip(x, y, strict=True))


def unit(xs):
    # Each column is one position, each row a different rendition.
    rows = list(zip(*(center(col) for col in zip(*xs, strict=True)), strict=True))
    norm = sqrt(fsum(dot(x, x) for x in rows)) or 1.0
    return [[a / norm for a in x] for x in rows]


def scores(group, out, gen, middle=False):
    def series(i):
        return unit([shape(out[path[i]], middle) for path in group])
    dst = series(gen - 1)
    return [[dot(x, y) for y in dst] for x in series(0)]


def matching(s, rng=None):
    idx = list(range(len(s)))
    if rng:
        rng.shuffle(idx)
    return fsum(row[j] for row, j in zip(s, idx, strict=True))


def summarize(label, groups, out, gen, middle=False, primary=False):
    chains = sorted(c for c, group in groups.items() if len(group) >= 2)
    tables = [scores(groups[c], out, gen, middle) for c in chains]
    observed = [matching(t) for t in tables]
    total = fsum(observed)
    pos = sum(x > 0 for x in observed)
    cond = defaultdict(list)
    for c, x in zip(chains, observed, strict=True):
        cond[c.split('_')[0]].append(x)
    print(label, gen, sum(map(len, tables)), len(chains), f'{total/len(chains):.6f}',
          pos, *(f'{fsum(v)/len(v):.6f}' for _, v in sorted(cond.items())))
    if primary:
        rng = Random(20261215)
        hits = sum(fsum(matching(t, rng) for t in tables) >= total for _ in range(9999))
        p = (hits + 1) / 10000
        verdict = ('undecided' if len(chains) < 16 else
                   'pass' if total > 0 and 2 * pos > len(chains) and p <= 0.05 else 'fail')
        print('permutations >= observed', hits, 'of 9999, p', p, 'rule', verdict)
        print('r by chain', ' '.join(f'{x:.6f}' for x in observed))


def lookup(directory, raw, out):
    table = defaultdict(list)
    counts = Counter()
    for key, row in read(directory, 'qhnyw'):
        table[row['UniqueChainID']].append(key)
        counts[key] += 1
    if set(counts) - raw.keys():
        raise ValueError('Cannot join lookup table')
    groups, exact = defaultdict(list), defaultdict(list)
    lost, delta, label = Counter(), Counter(), Counter()
    seeds = 0
    for path in table.values():
        path.sort()
        chain = path[0][0]
        if ([(c, g) for c, g, _ in path] != [(chain, g) for g in range(1, 7)]
                or any(counts[k] != 1 for k in path)):
            lost['conflict'] += 1
            continue
        if not all(out[k] for k in path):
            lost['taps'] += 1
            continue
        groups[chain].append(path)
        first = gaps(raw[path[0]], '0') == (500,) * 12
        seeds += first
        ok = first
        for x, y in zip(path, path[1:]):
            name = raw[x][0]['file']
            played = raw[y][0]['playback'].removesuffix('.txt')
            # Audit only. Never use timing to choose a source.
            if name == played:
                label['same'] += 1
            elif (name[:-4] == played[:-4] and name[-3:] == played[-3:]
                  and int(name[-4]) == x[1] == int(played[-4]) + 1):
                label['generation digit -1'] += 1
            else:
                raise ValueError('Unresolved source conflict')
            got = gaps(raw[y], '0')
            error = max(abs(a - b) for a, b in zip(got, out[x], strict=True))
            delta[error] += 1
            ok &= error == 0
        if ok:
            exact[chain].append(path)
    print('lookup', len(table), 'lost', dict(lost), 'seed matches', seeds)
    print('links', dict(label), 'exact', delta[0], 'max errors (ms)',
          sorted(d for d in delta.elements() if d))
    for subset in (groups, exact):
        for group in subset.values():
            group.sort(key=lambda path: path[0][2])
    return groups, exact


def audit(groups, raw, out):
    """Post hoc source checks. No re-pairing and no additional verdicts."""
    def notes(rows, who):
        return [(x['pitch'], x['velocity']) for x in sorted(
            rows, key=lambda r: int(r['timestamp'])) if x['participant_or_not'] == who]

    def sequence_order(group):
        a, b = (center([path[g][2] for path in group]) for g in (0, 2))
        return dot(a, b) / sqrt(dot(a, a) * dot(b, b))

    all_outputs = defaultdict(set)
    for k, rows in raw.items():
        for name in {row['file'] for row in rows}:
            sub = [row for row in rows if row['file'] == name]
            if gaps(sub):
                all_outputs[gaps(sub)].add(name)
    prefix, alternate = defaultdict(list), Counter()
    errors, renamed, off, wrong_note = Counter(), Counter(), 0, 0
    for chain, group in groups.items():
        for path in group:
            clean = gaps(raw[path[0]], '0') == (500,) * 12
            for k in path:
                if len({(r['file'], r['playback']) for r in raw[k]}) != 1:
                    raise ValueError('Multiple files in retained path')
            for k, y in zip(path, path[1:]):
                changed = raw[k][0]['file'] + '.txt' != raw[y][0]['playback']
                renamed[k[1]] += changed
                wrong_note += notes(raw[k], '1') != notes(raw[y], '0')
                got = gaps(raw[y], '0')
                if got != out[k]:
                    errors[chain.split('_')[0], k[1]] += 1
                    off += changed
                    alternate[len(all_outputs[got])] += 1
                    if k[1] <= 2:
                        clean = False
            if clean:
                prefix[chain].append(path)
    print('posthoc note mismatches', wrong_note, 'renamed by generation', sorted(renamed.items()))
    print('timing discrepancies by condition and generation', sorted(errors.items()))
    print('overlap with renamed', off, 'alternative exact matches', dict(alternate))
    summarize('posthoc_exact_to3', prefix, out, 3)
    stats = [sequence_order(groups[c]) for c in sorted(groups)]
    print('chain sizes', *(len(groups[c]) for c in sorted(groups)))
    print('trial order correlations', *(f'{r:.3f}' for r in stats))
    # Positive control. The coded signal sent to person 2 vs person 1's output.
    sims = []
    for group in groups.values():
        a = unit([shape(out[path[0]]) for path in group])
        b = unit([shape(gaps(raw[path[1]], '0')) for path in group])
        sims.append(fsum(dot(x, y) for x, y in zip(a, b, strict=True)))
    print('recorded transfer 1 to playback 2', f'{fsum(sims)/len(sims):.6f}')
    # A different question noticed after scoring. Retain only duration.
    for g in range(1, 6):
        duration = []
        for group in groups.values():
            a, b = (center([log(sum(out[path[j]])) for path in group]) for j in (0, g))
            duration.append(dot(a, b) / (sqrt(dot(a, a) * dot(b, b)) or 1))
        print('posthoc_duration', g + 1, f'{fsum(duration)/len(duration):.6f}',
              sum(x > 0 for x in duration))


def forks(raw, out):
    # Includes incomplete lineages. Only exact file keys with a possible
    # copy marker. Check the recorded input events and both outgoing links.
    files, listeners = defaultdict(list), defaultdict(list)
    for key, rows in raw.items():
        for f in {row['file'] for row in rows}:
            files[f].append(key)
        played = {r['playback'] for r in rows}
        if len(played) != 1:
            raise ValueError('Ambiguous playback')
        f = re.sub(r'[ _]*copy$', '', played.pop().removesuffix('.txt'))
        listeners[f].append(key)

    def events(key):
        return sorted((int(r['timestamp']), r['pitch'], r['velocity'])
                      for r in raw[key] if r['participant_or_not'] == '0')

    def diff(pair):
        a, b = (shape(out[k]) for k in pair)
        return [x - y for x, y in zip(a, b, strict=True)]

    found, signs, exact_names = 0, [], []
    for f, pair in listeners.items():
        c, g, _ = pair[0]
        if len(pair) != 2 or not 2 <= g <= 5:
            continue
        found += 1
        if (len(files[f]) != 1 or files[f][0][:2] != (c, g - 1)
                or pair[1][:2] != (c, g) or not all(out[k] for k in pair)):
            continue
        src = [r for r in raw[files[f][0]] if r['file'] == f]
        if (events(pair[0]) != events(pair[1]) or not gaps(src)
                or gaps(src) != gaps(raw[pair[0]], '0')):
            continue
        links = [listeners.get(raw[k][0]['file'], []) for k in pair]
        if not all(len(x) == 1 for x in links):
            continue
        nxt = [x[0] for x in links]
        if (nxt[0] == nxt[1] or any(k[:2] != (c, g + 1) or not out[k] for k in nxt)
                or any(gaps(raw[y], '0') != out[x] for x, y in zip(pair, nxt, strict=True))):
            continue
        prod = dot(diff(pair), diff(nxt))
        sign = (prod > 0) - (prod < 0)
        signs.append((c, sign))
        if raw[pair[0]][0]['playback'] == raw[pair[1]][0]['playback']:
            exact_names.append(sign)
    print('fork candidates', found, 'verified', len(signs), 'chains', len({c for c, _ in signs}),
          'signs', dict(Counter(s for _, s in signs)), 'same filename only', exact_names)


def main(directory):
    raw, people = defaultdict(list), defaultdict(set)
    for key, row in read(directory, 'zhj7q'):
        raw[key].append(row)
        people[key[:2]].add(row['participantID'])
    if any(len(ids) != 1 for ids in people.values()) or len(set.union(*people.values())) != len(people):
        raise ValueError('Not one distinct person per chain and generation')
    out = {k: gaps(rows) for k, rows in raw.items()}
    groups, exact = lookup(directory, raw, out)
    print('label generation paths chains mean_r positive LL LS SL SS')
    for gen in range(2, 7):
        summarize('all', groups, out, gen, primary=gen == 3)
    summarize('middle', groups, out, 3, middle=True)
    summarize('posthoc_exact', exact, out, 3)
    forks(raw, out)
    audit(groups, raw, out)


if __name__ == '__main__':
    main(Path(sys.argv[1]))
