"""How the second round's sentences were drawn: from the sentences ../sample.py wrote, leaving out the first round's."""
import json
import random
import re

sents = [tuple(x) for x in json.load(open('sents.json', encoding='utf-8'))]
old = {o['text'] for o in json.load(open('../round1/items.json', encoding='utf-8'))}
rng = random.Random(1224)
out = []
for c in '必固宜果猶豈孰':
    hits = [(x, m.start()) for x in sents for m in re.finditer(c, x[2]) if 6 <= len(x[2]) <= 90]
    rng.shuffle(hits)
    n = 0
    for x, p in hits:
        t = x[1][-50:] + x[2][:p] + '【' + c + '】' + x[2][p + 1:] + x[3][:40]
        if t in old:
            continue
        out.append(dict(c=c, src=x[0], text=t))
        n += 1
        if n == (13 if c in '固宜果猶孰' else 7):
            break
rng.shuffle(out)
for i, o in enumerate(out, 1):
    o['id'] = i
json.dump(out, open('items2.json', 'w', encoding='utf-8'), ensure_ascii=False, indent=0)
