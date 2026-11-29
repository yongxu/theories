import sys, time
from pathlib import Path
ROOT = Path('/Users/ren/theories')
sys.path.insert(0, str(ROOT))
t0 = time.time()
from tools.research import indexes
t1 = time.time()
out = indexes.render()
t2 = time.time()
same = {p: (ROOT / p).read_text() == b for p, b in out.items()}
print(f'import {t1-t0:.2f}s render {t2-t1:.2f}s')
for p, s in same.items():
    print(('same ' if s else 'DIFF ') + p)
