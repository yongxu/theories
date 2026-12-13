"""Print per-pair handoffs from preserved ledgers. No fitting or sign sampling."""
import csv
import gzip
import json
from pathlib import Path
import sys
import verdict as v

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/"renewal"))
import assess
from grade import path, route, MODES, twice, novelty, more


def panel(folder):
    with gzip.open(HERE/folder/"ledger.jsonl.gz","rt",encoding="utf8") as f:
        yield from map(json.loads,f)


def cuts(r,t):
    if not t or "letter" not in t:
        return []
    code = r["lexicon"][t["letter"]][1]
    return [(code[o[2]][1],o[3]/1024) for o in code if o[0]==3 and code[o[2]][0]==1]


def stage(row,prefix,t):
    row[prefix+"_action"] = t.get("action") if t else None
    row[prefix+"_stop"] = (t.get("stop") or "paid") if t else "absent"
    row[prefix+"_q"] = t["use"]["quality"] if t and t["stop"] is None else None
    for i,s in enumerate("LR"):
        row[prefix+"_"+s] = t["end"][i]/1024 if t else None


def first():
    for r in panel(""):
        d = v.path(r,"split")[0]
        gates = cuts(r,d)
        row = dict(seed=r["seed"],axis=r["gate"],cut=r["threshold"],
                   learned=gates[0][0] if gates else None,
                   estimated=gates[0][1] if gates else None,
                   new=v.split(r))
        stage(row,"D",d)
        for a in ("seek","copyE"):
            c = v.path(r,"after",a)
            for i,s in enumerate("EF",start=1):
                stage(row,a+"_"+s,c[i] if len(c)>i else None)
        yield row


def funding(folder,arms,modes):
    for r in panel(folder):
        for m in modes:
            for arm in arms:
                trial = route(r,m,arm)
                c = trial["steps"]
                row = dict(seed=r["seed"],mode=m,arm=arm,
                           reserve=trial.get("reserve",0),complete=v.done(c))
                row.update({k:None for k in ("start","cost","earned","end","unaided",
                                            "opened","narrowly","replaced")})
                if v.done(c):
                    row.update(assess.balances(c))
                for i,s in enumerate("DEF"):
                    t = c[i] if i<len(c) else None
                    stage(row,s,t)
                    row[s+"_cuts"] = json.dumps(cuts(r,t))
                tails = trial["tails"]
                row["available"] = bool(tails)
                for i,s in enumerate(("G_same","G_flip")):
                    stage(row,s,tails[i] if len(tails)>i else None)
                if folder=="room":
                    row["strict_split"] = m=="split" and more(r,arm)
                    row["committed"] = row["strict_split"] and trial["reserve"]==96
                    row["strict_twice"] = (m=="twice" and arm=="cover" and twice(r)
                                           and assess.continue_ok(r,m,arm))
                yield row


def write_csv(rows):
    head = next(rows)
    out = csv.DictWriter(sys.stdout,fieldnames=head)
    out.writeheader()
    out.writerow(head)
    out.writerows(rows)


if __name__=="__main__":
    sources = {"first":first(), "room":funding("room",("cover","extra"),("split","twice")),
               "renewal":funding("renewal",("test","cover"),MODES)}
    if len(sys.argv)!=2 or sys.argv[1] not in sources:
        sys.exit("choose first, room or renewal")
    write_csv(sources[sys.argv[1]])
