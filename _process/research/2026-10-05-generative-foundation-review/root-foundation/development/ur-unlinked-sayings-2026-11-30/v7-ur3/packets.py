from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True).strip())
sys.path.insert(0, str(ROOT / 'tools/research'))
import wisdom

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
STORE = ROOT / 'theories/becoming/results/wisdom'
PASS = STORE / 'passes/r-ur-unlinked-sayings-2026-11-30'
BASE = 'c12450c0418ea2f2469e8502209d86d8983422b2'
OUT = ROOT / 'tmp/ur3'
OUT.mkdir(parents=True, exist_ok=True)

def rows(p):
    return [json.loads(line) for line in p.read_text().splitlines() if line.strip()]

def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=1) + '\n')

def original(name):
    path = (PASS / name).relative_to(ROOT)
    return subprocess.check_output(['git', 'show', f'{BASE}:{path}'], text=True)


def record_ids(link):
    return list(dict.fromkeys(x for x in [link.get('wisdom'), *(link.get('cases') or [])] if x))

if __name__ == '__main__':
    previous = {r['line']:r for f in (STUDY/'v6').glob('packet-*.jsonl') for r in rows(f)}
    links = [json.loads(row) for row in original('links.jsonl').splitlines()]
    for n,r in previous.items():
        assert links[n-1]['saying']==r['link']['saying']
    sayings = {r['id']:r for f in (STORE/'passes').glob('*/sayings.jsonl') for r in rows(f)}
    passages = {r['saying']:r for r in rows(STUDY/'texts-found.jsonl')}
    remaining = [(n,x) for n,x in enumerate(links,1) if n not in previous]
    assert len(previous)==49 and Counter(x['relation'] for n,x in remaining)=={'divergence':210,'no-counterpart':83}
    records = {}
    for idx in range(10):
        packet=[]
        for n,x in remaining[idx*len(remaining)//10:(idx+1)*len(remaining)//10]:
            ids=record_ids(x)
            for rid in ids:
                if rid not in records:
                    records[rid]=wisdom.packet_record(rid,str(ROOT))
                    assert records[rid], rid
            packet.append(dict(line=n,link=x,saying=sayings[x['saying']],found_passage=passages.get(x['saying']),record_ids=ids))
        write(OUT/f'packet-{idx+1:02}.json',packet)
    write(OUT/'records.json',records)
    print('293 links in ten packets,',len(records),'distinct initially bound records')
