import sys, time
from pathlib import Path
ROOT = Path('/Users/ren/theories')
sys.path.insert(0, str(ROOT))
from tools.research import indexes
t = time.time(); indexes.inventory(ROOT); print(f'inventory {time.time()-t:.2f}s')
for name, fn in [('sources_readme', indexes.sources_readme), ('directive_index', indexes.directive_index),
                 ('studies_index', lambda: indexes.studies_index(ROOT, frozenset({indexes.ROOT_FOUNDATION + '/INDEX.md'}))),
                 ('root_foundation_index', indexes.root_foundation_index)]:
    t = time.time(); fn(); print(f'{name} {time.time()-t:.2f}s')
