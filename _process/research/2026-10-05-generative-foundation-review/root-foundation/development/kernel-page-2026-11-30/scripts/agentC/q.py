import json,re,sys,collections
S='/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentC/'
D=json.load(open(S+'decls.json'))
pat=re.compile(sys.argv[1]); kinds=sys.argv[2].split(',') if len(sys.argv)>2 else None
lim=int(sys.argv[3]) if len(sys.argv)>3 else 60
hits=[d for d in D if pat.search(d['s']) and (not kinds or d['k'] in kinds) and not d['f'] in ('Modal','DissipativeOpen','Enriched','FiniteCounting') ]
c=collections.Counter(d['f'] for d in hits)
print(len(hits),'hits in',len(c),'files:',c.most_common(25))
for d in hits[:lim]: print(f"{d['f']}:{d['l']} {d['k']} {d['n']} :: {d['s'][:260]}")
