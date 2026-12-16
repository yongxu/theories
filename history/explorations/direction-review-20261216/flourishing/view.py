"""Refresh only the public projection in the offline viewer. No latent clocks."""
import json

from ask import HERE, PAIRS, context, load, reach
from meeting import plans

PAGE = HERE/"index.html"
START = '<script type="application/json" id="data">'
STOP = '</script>'


def export():
    cases = {}
    for seed in [*range(20,36), *range(40,56)]:
        t,_,initial,_ = context(seed,0)
        messages = []
        for k,p in enumerate(PAIRS):
            raw = t["continued"][k]
            score = raw["extra"] if raw else None
            carried = None
            if seed >= 40:
                result = load("revisit")[seed]["results"][k]
                if result:
                    carried = [[result[w]["action"], result[w]["n"], result[w]["changed"],
                                round(result[w]["Q"],5)] for w in ("mix","mixflip")]
                    carried.append(result["both"])
            messages.append([initial[p],score["old"] if score else None,
                             score["new"] if score else None,score["end"] if score else None,carried])
        masks = [sum(1<<k for k,p in enumerate(PAIRS) if p in context(seed,lost)[3])
                 for lost in range(4)]
        cases[seed] = dict(messages=messages,masks=masks,
                           plans=[[b["new"],b["old"]] for b in t["blocks"]])
    # A second implementation recomputes each path in the browser. Test against Python.
    expected = [[*f, *[sum(1 << (j*6+k) for j in range(4) for k,p in enumerate(PAIRS)
                           if (j,*p) in reach(f,n)) for n in (1,2,None)]] for f in plans(4)]
    return json.dumps(dict(cases=cases,expected=expected),separators=(",",":"),allow_nan=False)


def rendered():
    old = PAGE.read_text()
    front,tail = old.split(START)
    return front+START+export()+STOP+tail.split(STOP,1)[1]


if __name__ == "__main__":
    PAGE.write_text(rendered())
