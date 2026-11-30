"""Recount the kernel-as-found table from the proof-use print. Read-only.
For each law (a named theorem) print: dependents (theorems reaching it through proof terms),
other modules they sit in, regions of those modules, and the carrier side of the dependents.
Run from the repository root after a core run and proof_uses.py:  python3 -B <this file>
The test Ren accepted on 29 Nov 2026: a law with cases across regions, in one shared language.
A dependent is a use, not a case; the families of the map are the evidence for cases."""
import json,glob,os,collections,sys
PRINT='theories/becoming/results/atlas/proof-uses/*.jsonl'
REG='theories/becoming/results/data/regions.json'
TC='_process/research/2026-10-05-generative-foundation-review/root-foundation/THEOREM-CONNECTIVITY.json'
LAWS=[  # (what we study, law, theorems; the first is the one the row is counted on)
 ('language','closure of a relation',['Becoming.«所闭之自反»','Becoming.«缘在所闭»']),
 ('language','balance on a web',['Becoming.Flow.Balances.on']),
 ('language','iteration',['Becoming.Law.orbit_add']),
 ('language','reach carried along a map',['Becoming.«保之及»']),
 ('persists','kept along reach',['Becoming.«闭之及»','Becoming.Invariant.reach','Becoming.Kernel.Modal.postFixed_trace_preserved']),
 ('persists','the kept region is greatest',['Becoming.Viability.Certificate.kernel','Becoming.Viability.kernel_largest','Becoming.Kernel.Modal.gfp_greatest','Becoming.Kernel.Modal.gfp_step_viability','Becoming.Viability.kernel_iff_gfp','Becoming.ControlKernel.ctrlKernel_iff_policy']),
 ('drains','balance over a stretch',['Becoming.balance_over_stretch_on','Becoming.le_over_stretch','Becoming.Amounts.losses_within','Becoming.Kernel.DissipativeOpen.nat_stretch_balance']),
 ('drains','descent',['Becoming.Amounts.rests','Becoming.falls_not_recurring','Becoming.Kernel.Enriched.witnessed_rank_stabilizes']),
 ('drains what sustains it','drawdown of a family',['Becoming.Flow.family_deficit_while_met_ends','Becoming.Flow.family_deficit_while_met_below','Becoming.Flow.family_excess_ends','Becoming.Flow.joint_excess_ends','Becoming.Flow.below_of_excess','Becoming.WhatLasts.DrawGate.DrainedBy.below']),
 ('selections go blind','judge through a summary',['Becoming.Kernel.Modal.judge_alike_on','Becoming.Kernel.Modal.agree_refutes_closed_cert','Becoming.Kernel.Modal.exactSummary_iff_fibers','Becoming.carries_law_iff','Becoming.Learning.goAlike_iff_lumped']),
 ('selections go blind','alike off the closure of a difference',['Becoming.related_until','Becoming.Flow.levels_related_until','Becoming.Flow.alike_within_closed','Becoming.TimedResponse.levels_alike_before','Becoming.apart_only_downstream','Becoming.held_while']),
 ('races lock','the lock holds',['Becoming.RuleCapture.locked_stays','Becoming.RuleCapture.locked_not_below','Becoming.RuleCapture.turn_locked']),
 ('drains','dissipativity pools over a neutral network (candidate)',['Becoming.Kernel.DissipativeOpen.Network.pooled_le','Becoming.Kernel.DissipativeOpen.Network.neutral_of_links']),
 ('weighed courses','independence multiplies; most courses show their weights (candidate)',['Becoming.ConditionalWeights.mass_meetsEach','Becoming.ConditionalWeights.whole_courses','Becoming.ConditionalWeights.mass_product','Becoming.Typicality.typical','Becoming.Typicality.concentrated','Becoming.ConditionalWeights.deviates_bound']),
 ('what a law cannot say','the firewall',['Becoming.Kernel.Modal.Closed.not_entails','Becoming.Kernel.Modal.ParamIndep.not_entails']),
 ('what a family cannot say','the diagonal',['Becoming.Kernel.Diagonal.gap_unsaid']),
 ('comparing courses','widening',['Becoming.«广之传递»','Becoming.«广不可逆»','Becoming.Weighting.widens_iff_every_positive']),
 ('persists','the core (the greatest likeness kept)',['Becoming.«根»']),
 ('selections go blind','lumping on the grammar',['Becoming.«像定后当且仅当同行»']),
 ('finite recurrence','pigeonhole',['Becoming.revisits_within','Becoming.length_le_of_matched','Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded','Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list','Becoming.FiniteCycles.hasPredecessors_iff_reached_from_cycle','Becoming.FiniteCycles.returns_in_time','Becoming.FiniteCycles.PredecessorsWithin.regroup']),
 ('turning too late','the deadline cut',['Becoming.NoReturnAt.recoverable_iff']),
 ('compose across scales','a lax simulation transfers a kernel',['Becoming.lax_kernel_of_certificate','Becoming.lax_kernel_of_chain_certificate','Becoming.PolyComposition.closed_lax_kernel_with']),
 ('candidates','stated, no case yet',['Becoming.Kernel.Enriched.total_refutes_crossed_relations','Becoming.Kernel.Modal.gfp_step_viability_iff_cert','Becoming.Kernel.Enriched.iterMap_mono','Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le']),
]
uses={};fm={}
for f in glob.glob(PRINT):
    m=os.path.basename(f)[:-6]
    for line in open(f):
        r=json.loads(line); uses[r['name']]=r['uses']; fm[r['name']]=m
rev=collections.defaultdict(set)
for n,us in uses.items():
    for u in us: rev[u].add(n)
reg=json.load(open(REG))['modules']
tc=json.load(open(TC))['theorems'] if os.path.exists(TC) else {}
def side(c): return 'both' if 'both' in c else 'process' if 'Process' in c else 'web-flow' if 'World/Flow' in c else 'unclassified'
def deps(n):
    seen=set();stk=[n]
    while stk:
        x=stk.pop()
        for y in rev.get(x,()):
            if y not in seen: seen.add(y); stk.append(y)
    return seen
print('| What we study | Law | Theorem | Dependents | Modules | Regions | process / web-flow / both / unclassified |')
print('|---|---|---|---:|---:|---:|---|')
for study,law,ths in LAWS:
    for i,n in enumerate(ths):
        if n not in uses: print(f'| {study} | {law} | `{n}` | not in the print | | | |'); continue
        d=deps(n); mods={fm[x] for x in d}-{fm[n]}
        rg={reg[m]['region'] for m in mods if isinstance(reg.get(m),dict)}
        s=collections.Counter(side(tc.get(x,'')) for x in d)
        print(f"| {study if i==0 else ''} | {law if i==0 else ''} | `{n.replace('Becoming.','')}` | {len(d)} | {len(mods)} | {len(rg)} | {s['process']} / {s['web-flow']} / {s['both']} / {s['unclassified']} |")
