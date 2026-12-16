"""Test the already chosen laws on the invitation problem (075662a06b).
Enumeration is independent of check_standing.runs; use the same source,
original schedule generator and explicit eight-state tags, not raw tapes.
"""
from collections import Counter
from check_probe import ZERO, mul, start, replay_tags
from check_replacement import alternative_orders, start_of_test

if not __debug__:
    raise RuntimeError("omit -O")

SOURCE, MAKE, STOCK, PAIRS = start()
GOALS = {mul(*p) for p in PAIRS}
OPTIONS = start_of_test()[3]


def choices(t, due):
    for y, x in sorted(due.items()):
        if x in t and y in t and mul(x,y) != mul(y,x):
            yield x,y


def change(marks, due, call, rival, reset):
    x,y = call
    z = mul(*call)
    end, (hit,) = replay_tags(marks, (call,), rival, reset)
    next_due = due.copy()
    if hit:
        if next_due.get(y) == x:
            del next_due[y]
        if reset or z not in marks or z not in end:
            next_due.pop(z,None)
    elif y in marks:
        next_due[y] = x
    assert next_due.keys() <= end.keys()
    return end, next_due, hit


def outcomes(marks, seq, rival, reset):
    stack = [(marks,{},0,())]
    while stack:
        t,due,i,path = stack.pop()
        offers = list(choices(t,due))
        if not offers and i == len(seq):
            yield path, frozenset(t), frozenset(t.items()), frozenset(due.items())
        actions = [(p,i) for p in offers]
        if i < len(seq):
            actions.append((seq[i],i+1))
        for p,j in actions:
            v,e,hit = change(t,due,p,rival,reset)
            # A retry spends at least one invitation, no unbounded waits.
            assert j > i or (hit and len(e) < len(due))
            stack.append((v,e,j,path + ((j>i,p,hit,frozenset(v)),)))


def arrange(swapped, kind):
    for key, seq in alternative_orders(STOCK, PAIRS, OPTIONS):
        i,j = [n for n,p in enumerate(seq) if mul(*p) in GOALS]
        if swapped:
            seq[i],seq[j] = seq[j],seq[i]
        if kind == "once":
            yield key,seq,None
        else:
            for pos in (i,j):
                at = pos if kind == "twice" else len(seq)
                yield key,seq[:at]+[seq[pos]]+seq[at:],mul(*seq[pos])


def safe(v, key):
    # Packed level 3 means at least one received False, level 2 means
    # at least two messages, all True. This projects the original safe().
    d = dict(v)
    return (STOCK | {key} <= d.keys() <= STOCK | {key} | GOALS
            and all(d[x][1] != 2 for x in STOCK)
            and all(not d[x][0] or d[y][1] == 3 for x,y in PAIRS)
            and all(not d.get(x,ZERO)[0] for x in GOALS)
            and {x for x,t in v if t == (True,2)} == {key}
            and d[OPTIONS[key][0][1]][1] == 3)


def count(swapped, kind, rival, reset, reference):
    init = dict.fromkeys(SOURCE,ZERO)
    initial = list(outcomes(init,MAKE,rival,reset))
    assert len(initial) == 1 and not initial[0][-1] and initial[0][1] == STOCK
    marks = dict(initial[0][2])
    stats = Counter()
    for n,(key,seq,extra) in enumerate(arrange(swapped,kind)):
        goals = STOCK | GOALS | {key}
        toggle = goals if extra is None else goals - {extra}
        rows = list(outcomes(marks,seq,rival,reset))
        finals = {s for _,s,_,_ in rows}
        records = {v for _,_,v,_ in rows}
        split_here = len(finals)>1
        films = {path for path,_,_,_ in rows}
        assert len(rows) == len(films)
        stats.update(cases=1, paths=len(rows), split=int(split_here),
                     records=int(len(records)>1),
                     invariant=int(any(not safe(v,key) for v in records)), not_toggle=int(finals != {toggle}),
                     not_renew=int(finals != {goals}),
                     unspent=int(any(due for _,_,_,due in rows)),
                     caller=int(any({p for p,tag in v if tag == (True,2)} != {key}
                                    for v in records)))
        if not rival:
            reference[n] = films, split_here, records, {d for _,_,_,d in rows}
        else:
            base, split, fields, debts = reference[n]
            snapshot = frozenset(rows)
            if reset:
                reference[(n,"reset")] = snapshot
            else:
                stats.update(versus_reset=int(snapshot != reference[(n,"reset")]))
            stats.update(new_split=int(not split and split_here),
                         vanished=int(split and not split_here),
                         final_tags_changed=int(records != fields),
                         final_offers_changed=int({d for _,_,_,d in rows} != debts),
                         changed=int(base != films))
    return stats


def run():
    # Published baseline entries, not predictions for the altered law.
    original = {"once":(1008,1488,0,0,0,0,0), "twice":(2016,3096,0,0,560,224,0),
                "last":(2016,4496,560,560,560,0,0)}
    cols = ("cases paths split records not_toggle caller unspent invariant not_renew "
            "changed new_split vanished final_tags_changed final_offers_changed versus_reset").split()
    print("swapped kind variant",*cols)
    for swapped in (False,True):
        for kind in original:
            reference = {}
            for label,rival,reset in (("old",False,True),("reset",True,True),("keep",True,False)):
                stats = count(swapped,kind,rival,reset,reference)
                line = tuple(stats[c] for c in cols)
                if not rival:
                    assert line[:7] == original[kind] and line[7] == original[kind][5], line
                print(swapped,kind,label,*line,flush=True)


if __name__ == "__main__":
    run()
