import sys, time, json
from pathlib import Path
ROOT = Path('/Users/ren/theories'); sys.path.insert(0, str(ROOT))
from tools.research import indexes
t = time.time(); indexes.inventory(ROOT); print(f'inventory {time.time()-t:.2f}s')
gen = set(json.loads((ROOT/'_process/architecture/generated-manifest.json').read_text())['files'])
for name, fn in [('chapters_index', lambda: indexes.chapters_index(ROOT, gen)), ('reviews_ledger', indexes.reviews_ledger)]:
    t = time.time(); fn(); print(f'{name} {time.time()-t:.2f}s')
t = time.time(); indexes.render(); print(f'render all six {time.time()-t:.2f}s')
