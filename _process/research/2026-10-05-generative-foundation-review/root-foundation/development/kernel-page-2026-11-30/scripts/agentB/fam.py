import json,re,collections
T=json.load(open('thms_k.json')); R={(r['file'],r['line']):r for r in json.load(open('thms.json'))}
K=set(json.load(open('/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json'))['kernel_modules'])
E=[r for r in T if r['mod'] not in K]
def proof(r): return R[(r['file'],r['line'])]['proof']
F={
 'descent/bounded-monotone-stops': lambda r: re.search(r'\(\w+ \+ 1\)\s*(≤|<)\s*\w+ \w+|\bAntitone\b|\bMonotone\b.*\bbounded|falls_not_recurring|stabiliz|eventually_const|\bsettles?\b|_not_recurring|BoundedRankChain|descent', r['stmt']+' '+r['name']) and re.search(r'¬\s*∀\s*\w+,\s*∃|∃\s*\w+,\s*∀\s*\w+,\s*\w+\s*≤\s*\w+\s*→|stabiliz|not_recurring|settle|eventually', r['stmt']+' '+r['name']),
 'gfp/kept-region/viability-kernel': lambda r: re.search(r'gfp|Gfp|greatest|largest|viabilit|Keepable|keepable|kernel_on|_kernel\b|ViabilityKernel|KeptRegion|kept_region|coinduct', r['name']+' '+r['stmt']),
 'pigeonhole/finite-recurrence': lambda r: re.search(r'revisit|pigeon|\.length \+ 1|recur|returns?_within|periodic|cycle_of|repeats', r['name']+' '+r['stmt']) and not re.search(r'CouplingRecurs|recurring_loop',r['name']),
 'reads-only-what-couples/factorisation/interface': lambda r: re.search(r'ReadsOnly|readsOnly|ExactSummary|factor|Factor|_interface|SameInterface|through_interface|Through\b|_through\b|blind|Blind|congr_of_same|depends_only|dependsOnly|sees_only|Unseen|unseen', r['name']+' '+r['stmt']),
 'diagonal/self-reference': lambda r: re.search(r'Unfolds|diagonal|Diagonal|Lawvere|lawvere|Says\b|never_returns|selfRef|fixedPoint_of_surj|cantor|Cantor', r['name']+' '+r['stmt']),
 'not_entails/evaluative-independence': lambda r: re.search(r'not_entails|cannot_entail|NotEntail|ParamIndep|ReadsNoOrder|Independent\.|admits_rival|Rival', r['name']+' '+r['stmt']),
 'premise-needed witness (named)': lambda r: re.search(r'needed|_needs?_|without_|_not_|^not_|no_|fails|counter|_breaks|witness', r['name']) and 'v' not in '' and not re.search(r'\(\w[^:]*:\s*[A-Z]',r['stmt'][:3]) and len(re.findall(r'[\(\{]',r['stmt'].split(':')[0]))==0,
 'transport of a fact to traces/runs (▸, ≤2 lines)': lambda r: re.search(r'Trace |Run |\.step |course|run_|orbit', r['stmt']) and '▸' in proof(r) and r['tlines']<=2,
 'per-step conservation (x.a + x.b = s.a + s.b)': lambda r: re.search(r'\)\.(\w+) \+ \(.*\)\.(\w+) = \w+\.\1 \+ \w+\.\2|_stock\b|_conserv|conserves|_balance', r['stmt']+' '+r['name']) ,
}
out={}
for k,f in F.items():
    hits=[r for r in E if f(r)]
    mods=collections.Counter(r['mod'] for r in hits)
    out[k]=hits
    print(f"{k}: {len(hits)} thms in {len(mods)} modules; top {mods.most_common(6)}")
    for r in hits[:0]: pass
json.dump({k:[(r['file'],r['line'],r['name']) for r in v] for k,v in out.items()},open('fam.json','w'))
# core-arith helpers: statements mentioning only Nat/Int/List/Bool vocabulary
CORE=set('Nat Int List Bool Prop Type Option true false some none Prod Sum Fin Unit max min length map foldl foldr sum append replicate all any filter succ pred decide fst snd And Or Not Iff Exists id fun ∀ ∃ ¬ head tail take drop zip get mem cons nil'.split())
idre=re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
def corestmt(r):
    s=r['stmt']
    binders=set(re.findall(r'[\(\{]\s*([^:\(\)\{\}]+?)\s*:',s)); bn=set(' '.join(binders).split())
    bn|=set(re.findall(r'[∀∃]\s*([\w\s]+?)[,:]',s) and ' '.join(re.findall(r'[∀∃]\s*([\w\s]+?)[,:]',s)).split())
    toks=idre.findall(s)
    return all(t in CORE or t in bn or t.split('.')[0] in ('Nat','Int','List','Bool','Option') or len(t)<=2 for t in toks)
cs=[r for r in E if corestmt(r)]
print('core-vocabulary-only statements (Nat/Int/List/Bool helpers):',len(cs),'in',len({r['mod'] for r in cs}),'modules', collections.Counter(r['mod'] for r in cs).most_common(8))
json.dump([(r['file'],r['line'],r['name'],r['stmt'][:100]) for r in cs],open('corehelpers.json','w'))
import random;random.seed(3)
for r in random.sample(cs,12): print('  ',r['file'],r['line'],r['name'],'|',r['stmt'][:90])
