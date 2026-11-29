import json,sys,collections
T=json.load(open('thms_k.json'));M={m['mod']:m for m in json.load(open('mods.json'))}
u=json.load(open('../uses.json'));c=json.load(open('../cover.json'))
def stats(mod):
    rs=[r for r in T if r['mod']==mod];m=M[mod]
    k=collections.Counter(r['k'] for r in rs)
    short=sum(1 for r in rs if r['tlines']<=1)
    ub0=sum(1 for r in rs if r['usedby']==0)
    pm=u['permod'].get(mod,[0,0,0])
    return f"{mod}: lines {m['lines']} thms(scan) {len(rs)} defs {m['defs']} doc {m['doc_ratio']:.2f} 1-line {short} alias {k['bare application of one lemma (alias)']} rfl/decide {k['rfl/defeq']+k['decide']} usedByNone {ub0} usedOutside {pm[1]} uncitedUnsupp {c['unmod'].get(mod,0)} leaf {mod in u['leaf']} noext {mod in u['noext']}"
if __name__=='__main__':
    mode=sys.argv[1]
    for mod in sys.argv[2:]:
        mod='Becoming.'+mod
        print(stats(mod))
        if mode=='list':
            for r in [r for r in T if r['mod']==mod]:
                print(f"  {r['line']} {r['name']} [{r['tlines']}|{r['k'][:6]}|ub{r['usedby']}] {r['stmt'][:150]}")
