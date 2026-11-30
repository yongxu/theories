import json,sys
# usage: app.py entry.json  -> validates and appends one line
e=json.load(open(sys.argv[1]))
keys=["n","line","saying","wisdom","final_relation","part","note_append","law","witness","situations"]
assert list(e.keys())==keys, list(e.keys())
D='/Users/ren/theories/.claude/worktrees/ur2-v6-20261201/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ur-unlinked-sayings-2026-11-30/v6/'
dec={j['n']:j for j in map(json.loads,open(D+'decisions.jsonl'))}[e['n']]
for k in ['line','saying','wisdom','final_relation']: assert e[k]==dec[k],(k,e[k],dec[k])
assert e['note_append'].startswith("Version 6 re-read r-ur2-v6-2026-12-01: ")
with open(D+'decided-texts.jsonl','a') as f: f.write(json.dumps(e,ensure_ascii=False)+"\n")
print('appended',e['n'])
