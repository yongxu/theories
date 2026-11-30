"""Score the placement test exactly as TABLE-TEST.md fixes it. Read-only.
usage: python3 -B score.py   (from this folder; needs reader1.tsv, reader2.tsv, cards-index.json)"""
import json,csv,collections,sys
ROWS=['reach','kept','balance','descent','drawdown','judge','alike','lock','firewall','diagonal','count','late','other','nolaw']
COLS=['one','run','clock','parts','scale','open','rule']
NAMED=set(ROWS)-{'other','nolaw'}; PUT={'clock','parts','scale','open','rule'}
idx={r['card']:r for r in json.load(open('cards-index.json'))}
def load(f):
    d={};bad=[]
    for i,row in enumerate(csv.reader(open(f,encoding='utf-8'),delimiter='\t')):
        if not row or row[0].strip() in('card',''): continue
        row=[x.strip() for x in row]+['']*8
        c,r,k,v,s,also,law,note=row[:8]
        if c not in idx or r not in ROWS or k not in COLS: bad.append(row[:4]); continue
        d[c]={'row':r,'col':k,'verdict':v,'sure':s,'also':also,'law':law.lower()}
    return d,bad
R={}
for name in ('reader1','reader2'):
    R[name],bad=load(name+'.tsv')
    print(f'{name}: {len(R[name])} of {len(idx)} cards placed; unreadable lines {len(bad)} {bad[:5]}')
def w(c,core=True): return idx[c]['core'] if core else 1
def pct(a,b): return f'{100*a/b:.1f}%' if b else 'n/a'
print('\n== per reader, weighted by core member laws (and by kinds) ==')
for name,d in R.items():
    tot=sum(w(c) for c in d); totk=len(d)
    named=sum(w(c) for c,x in d.items() if x['row'] in NAMED); namedk=sum(1 for x in d.values() if x['row'] in NAMED)
    put=sum(w(c) for c,x in d.items() if x['row'] in NAMED and x['col'] in PUT); putk=sum(1 for x in d.values() if x['row'] in NAMED and x['col'] in PUT)
    run=sum(w(c) for c,x in d.items() if x['row'] in NAMED and x['col']=='run')
    print(f'{name}: core laws {tot}; in a named row {named} = {pct(named,tot)} (kinds {pct(namedk,totk)}); of those in a putting-together column {put} = {pct(put,named)} (kinds {pct(putk,namedk)}); in run {pct(run,named)}; row other {pct(sum(w(c) for c,x in d.items() if x["row"]=="other"),tot)}; nolaw {pct(sum(w(c) for c,x in d.items() if x["row"]=="nolaw"),tot)}')
a,b=R['reader1'],R['reader2']; both=[c for c in a if c in b]
ar=sum(1 for c in both if a[c]['row']==b[c]['row']); ac=sum(1 for c in both if a[c]['col']==b[c]['col'])
acl=sum(1 for c in both if a[c]['col']==b[c]['col'] or a[c]['col']==b[c]['also'] or b[c]['col']==a[c]['also'])
print(f'\n== agreement over {len(both)} kinds == same row {pct(ar,len(both))}; same column {pct(ac,len(both))} (counting a named second column: {pct(acl,len(both))}); same cell {pct(sum(1 for c in both if a[c]["row"]==b[c]["row"] and a[c]["col"]==b[c]["col"]),len(both))}')
def kappa(key):
    n=len(both); po=sum(1 for c in both if a[c][key]==b[c][key])/n
    ca=collections.Counter(a[c][key] for c in both); cb=collections.Counter(b[c][key] for c in both)
    pe=sum(ca[k]*cb[k] for k in ca)/n/n; return (po-pe)/(1-pe)
print(f'chance-corrected agreement (kappa): rows {kappa("row"):.2f}, columns {kappa("col"):.2f}')
tot=sum(w(c) for c in both)
named=sum(w(c) for c in both if a[c]['row']==b[c]['row'] and a[c]['row'] in NAMED)
put=sum(w(c) for c in both if a[c]['row']==b[c]['row'] and a[c]['row'] in NAMED and a[c]['col']==b[c]['col'] and a[c]['col'] in PUT)
puteither=sum(w(c) for c in both if a[c]['row']==b[c]['row'] and a[c]['row'] in NAMED and a[c]['col'] in PUT and b[c]['col'] in PUT)
print(f'\n== both readers == core laws {tot}; same named row {named} = {pct(named,tot)}; of those, same putting-together column {put} = {pct(put,named)}; both in some putting-together column {puteither} = {pct(puteither,named)}')
print('\n== cells where both agree (core laws) ==')
cell=collections.Counter()
for c in both:
    if a[c]['row']==b[c]['row'] and a[c]['col']==b[c]['col']: cell[(a[c]['row'],a[c]['col'])]+=w(c)
print('row'.ljust(10)+''.join(k.rjust(7) for k in COLS)+'   total')
for r in ROWS: print(r.ljust(10)+''.join(str(cell[(r,k)] or '.').rjust(7) for k in COLS)+str(sum(cell[(r,k)] for k in COLS)).rjust(8))
print('total'.ljust(10)+''.join(str(sum(cell[(r,k)] for r in ROWS)).rjust(7) for k in COLS))
print('\n== row totals per reader (core laws) ==')
for r in ROWS: print(r.ljust(10), *(str(sum(w(c) for c,x in R[n].items() if x['row']==r)).rjust(6) for n in R))
print('== column totals per reader (core laws) ==')
for k in COLS: print(k.ljust(10), *(str(sum(w(c) for c,x in R[n].items() if x['col']==k)).rjust(6) for n in R))
print('\n== most frequent row confusions (reader1 -> reader2, kinds) ==')
conf=collections.Counter((a[c]['row'],b[c]['row']) for c in both if a[c]['row']!=b[c]['row'])
print(conf.most_common(14))
print('== most frequent column confusions ==')
print(collections.Counter((a[c]['col'],b[c]['col']) for c in both if a[c]['col']!=b[c]['col']).most_common(10))
print('\n== verdicts where both agree on the cell, named rows (core laws) ==')
vd=collections.Counter()
for c in both:
    if a[c]['row']==b[c]['row'] and a[c]['row'] in NAMED: vd[(a[c]['row'],a[c]['verdict'])]+=w(c)
for r in sorted(NAMED,key=ROWS.index): print(r.ljust(10),{v:vd[(r,v)] for v in ('base','holds','iff','needs','fails','na') if vd[(r,v)]})
print('\n== other laws named (kinds, core laws) per reader, top 20 ==')
for n,d in R.items():
    o=collections.Counter(); ow=collections.Counter()
    for c,x in d.items():
        if x['row']=='other': o[x['law']]+=1; ow[x['law']]+=w(c)
    print(n,[(k,o[k],ow[k]) for k,_ in ow.most_common(20)])
