import json,os,sys,collections
PU='/Users/ren/theories/theories/becoming/results/atlas/proof-uses/'
rows={}
for f in os.listdir(PU):
    if f.endswith('.jsonl'):
        for l in open(PU+f):
            d=json.loads(l); rows[d['name']]=(f[:-6],d['uses'])
json.dump(rows,open('rows.json','w'))
