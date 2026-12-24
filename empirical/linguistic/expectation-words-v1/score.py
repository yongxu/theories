"""Score both rounds from the predictions written before each. Run: python3 -B score.py"""
import json
import re
from pathlib import Path

HERE = Path(__file__).parent
ROUND1 = {'必': ('2', '5'), '果': ('1', '5'), '竟': ('1', '6'), '豈': ('3', '6'), '雖': ('12', '6'), '故': ('12', '5'),
          '猶': ('1', '6'), '固': ('1', '5'), '宜': ('2', '5'), '孰': ('3', '6'), '微': ('3', '567')}
ROUND2 = {c: (want,) for c, want in zip('必固宜果猶豈孰', 'AAABBCC')}


def labels(*names):
    rows = (re.match(r'\s*(\d+)\s*\|\s*([YN])\s*\|\s*([\dA-D])(?:\s*\|\s*(\d))?', line)
            for n in names for line in (HERE / n).read_text(encoding='utf-8').splitlines())
    return {int(m[1]): (m[2], m[3], m[4]) for m in rows if m}


def score(items, one, two, predicted):
    out = {}
    for char, want in predicted.items():
        used = sorted(i['id'] for i in items if i['c'] == char and one[i['id']][0] == two[i['id']][0] == 'Y')
        hit = lambda who, n: all(got in cell for got, cell in zip(who[n][1:], want))
        out[char] = {'both_say_this_use': len(used), 'scored': len(used[:6]),
                     'both_hit': sum(hit(one, n) and hit(two, n) for n in used[:6])}
    return out


def main():
    r1, r2 = (json.loads((HERE / f).read_text(encoding='utf-8')) for f in ('round1/items.json', 'round2/items2.json'))
    s1, g1 = labels('round1/sol-0.txt', 'round1/sol-1.txt'), labels('round1/gemini-0.txt', 'round1/gemini-1.txt')
    s2, g2 = labels('round2/sol.txt'), labels('round2/gemini.txt')
    if not (set(s1) == set(g1) == {i['id'] for i in r1} and set(s2) == set(g2) == {i['id'] for i in r2}):
        raise SystemExit('an answer sheet is incomplete')
    used = [n for n in s1 if s1[n][0] == g1[n][0] == 'Y']
    cells = lambda who, c: len({who[i['id']][1:] for i in r1 if i['c'] == c and who[i['id']][0] == 'Y'})
    result = {
        'round1': {'items': len(r1), 'same_use': sum(s1[n][0] == g1[n][0] for n in s1), 'both_use': len(used),
                   'same_first_column': sum(s1[n][1] == g1[n][1] for n in used),
                   'same_second_column': sum(s1[n][2] == g1[n][2] for n in used),
                   'cells_the_controls_fall_in': {c: [cells(s1, c), cells(g1, c)] for c in '乃而'},
                   'words': score(r1, s1, g1, ROUND1)},
        'round2': {'items': len(r2), 'words': score(r2, s2, g2, ROUND2)}}
    text = json.dumps(result, ensure_ascii=False, indent=2) + '\n'
    (HERE / 'RESULTS.json').write_text(text, encoding='utf-8')
    print(text)


if __name__ == '__main__':
    main()
