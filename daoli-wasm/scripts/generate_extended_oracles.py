"""Read-only PRC2 oracle for adversarial cases outside the frozen 132-case corpus."""
import copy
import importlib.util
import json
from pathlib import Path
import sys
sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[2]
tail = Path('experiments/guarded-alignment-runtime/guarded_alignment')
base = next(p for p in [root.parent/'prc2-zh-grammar'/tail, root/tail] if (p/'zh_grammar.py').exists())
spec = importlib.util.spec_from_file_location('peer_zh_grammar', base/'zh_grammar.py')
g = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = g
spec.loader.exec_module(g)
gold_path = root / 'daoli' / 'zh_grammar_golden_v1.json'
gold = json.loads((gold_path if gold_path.is_file() else (base / 'zh_grammar_golden_v1.json')).read_text())
cases = []
def add(label, source, scope='math', expected=None, raw_scope=None):
    raw = raw_scope or gold['scopes'][scope]
    result, diag = g.elaborate(source, g.scope_from_dict(raw), expected_type=g.ty_from_dict(expected) if expected else None)
    want = {'ok': {'ast':g.expr_to_dict(result.ast),'type':g.ty_to_dict(result.ty),'math':result.math,'zh':result.zh,'ascii':result.ascii}} if result else {'error': {'code':diag.code.value,'span':[diag.primary.start_byte,diag.primary.end_byte],'readings':[]}}
    cases.append({'id':label,'request':{'source':source,'scope':raw,'expected_type':expected},'expect':want})
for scale in ['natOrderedScale','natEqScale']:
    ty={'tag':'IndexTy','family':'Quantity','indices':[{'tag':'Term','node':{'tag':'Global','id':scale}}]}
    for source in ['1','1/2','1 / 2','1 + 2']:
        add('expected-scale-'+scale+'-'+source,source,expected=ty)
head='∀ m : Scale, ∀ f : FnType(arg:=Quantity[m], returns:=Prop), '
for source in ['∀ x, f(x)','∀ x : Quantity[m], f(x)','∀ x, ∀ unused : Live, f(x)','∀ x : Quantity[m], ∀ unused : Live, f(x)']:
    add('dependent-'+source,head+source)
for count in [2,4,6,8,16,32]:
    names=[f'x{i}' for i in range(count)]
    add('inferred-binders-'+str(count),''.join(f'∀ {n}, ' for n in names)+' ∧ '.join(names),'logic')
add('flat-left-spine-257',' +[natOrderedScale] '.join(['1']*257))
for source in ['P ∧ Q ∧ R','P ∧ (Q ∧ R)','P ∨ Q ∨ R','P ∨ (Q ∨ R)']:
    add('grouping-'+source,source,'logic')
scope=copy.deepcopy(gold['scopes']['math'])
scope['spellings']=[{'namespace':'glyph','text':'Directed','operator':'core.div','index_roles':[],'arg_roles':['left','right']} if s['text']=='Directed' else s for s in scope['spellings']]
add('shadowed-directed','自 A 至 B',raw_scope=scope)
for ty in [dict(tag='NamedTy',id='Missing'),dict(tag='IndexTy',family='Quantity',indices=[dict(tag='Term',node=dict(tag='Bound',index=0))]),dict(tag='IndexTy',family='Quantity',indices=[dict(tag='Prop',node=dict(tag='Global',id='P'))])]:
    add('bad-expected-'+str(len(cases)),'1','logic',ty)
(root/'daoli-wasm/tests/fixtures/prc2_extended.json').write_text(json.dumps(cases,ensure_ascii=False,separators=(',',':'))+'\n')
print(f'Generated {len(cases)} independent extra PRC2 cases from {base}')
