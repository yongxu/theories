import json,sys
lines=open(sys.argv[1]).read().splitlines()
idx=[int(x) for x in sys.argv[2].split(',')]
mode=sys.argv[3] if len(sys.argv)>3 else 'all'
for i in idx:
  d=json.loads(lines[i])
  if mode in('all','link'):
    print('=====',i,d['n'],d['line'])
    print(json.dumps(d['link'],ensure_ascii=False,indent=1))
    print(json.dumps(d['saying'],ensure_ascii=False,indent=1))
    print(json.dumps(d['found_passage'],ensure_ascii=False,indent=1))
  if mode in('all','rec'):
   for r in d['records']:
    print('## REC',r['id']); print('STATEMENT',r['statement']); print('HYP',r['hypotheses'])
    for L in r['laws']:
      print('- LAW:',L['law']); print('   decl:',', '.join(x.get('name','?')+'('+str(x.get('kind',''))+')' for x in L['declarations']))
      print('   files:', sorted(set(x.get('file','') for x in L['declarations'])))
    for k in r:
      if k not in ('id','statement','hypotheses','laws'): print(k.upper(), json.dumps(r[k],ensure_ascii=False))
