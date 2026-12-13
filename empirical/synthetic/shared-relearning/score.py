"""PC2. Rebuild each person's account independently from the released batch tape."""
from __future__ import annotations

import argparse
import csv
import json
import itertools
import math
from collections import Counter
from pathlib import Path

RULES = ("review","reset","copy")
ORDERS = ("ST","TS","TT")
MODES = ("solo","left","right","gate","noisy","early")
SEEDS = tuple(range(1262301,1262333))
SIDES = ("L","R")


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def table(path):
    with path.open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f,delimiter="\t"):
            check(None not in r and None not in r.values(), path)
            yield r


def load(folder, seeds):
    rows,tapes = {},{}
    for r in table(folder/"pairs.tsv"):
        key = (int(r["seed"]),r["rule"],r["order"],r["mode"])
        check(key not in rows,key)
        rows[key] = r
    check(list(rows) == list(itertools.product(seeds,RULES,ORDERS,MODES)), "panel")
    for r in table(folder/"charges.tsv"):
        key = (int(r["seed"]),r["rule"],r["world"])
        t = int(r["t"])
        tape = tapes.setdefault(key,[])
        check(t == len(tape) < 90 and int(r["need"]) > 0 and int(r["proxy"]) > 0,key)
        check(r["incoming"] in ("0","1") and r["review"] in ("0","1"), key)
        check(r["born"] in ("0","1","-") and (r["gain"] == "-" or math.isfinite(float(r["gain"]))),key)
        tape.append(r)
    check(set(tapes) == set(itertools.product(seeds,RULES,("S","T"))), "ledgers")
    for s in seeds:
        initial = {tuple((b["need"],b["proxy"],b["flow"],b["born"]) for b in v[:30])
                   for k,v in tapes.items() if k[0] == s}
        check(len(initial)==1,(s,"training differs"))
    return rows,tapes


def replay(key, row, tapes, seen, used):
    seed,rule,order,mode = key
    keys = [(seed,rule,w) for w in order]
    money, updated, count = [3200000]*2,[0]*2,[0]*2
    reason, packets, has = [""]*2,[""]*2,[False]*2
    births, gains, angle = [[],[]],[[],[]],["-"]*2
    flags, lender, due, final = "-", -1, 0, 0
    for t in range(91):
        offers = {}
        for i,k in enumerate(keys):
            if reason[i] or t == 90:
                continue
            if t % 30 == 0:
                if t:
                    if money[i] < 720000:
                        reason[i] = "fee"
                        continue
                    count[i] += 1
                    money[i] -= 720000
                has[i] = has[i] and rule != "reset"
                packets[i] += str(int(has[i]))
                if has[i] and rule == "review":
                    if money[i] < 36000:
                        reason[i] = "check"
                        continue
                    money[i] -= 36000
            cell = tapes[k][t]
            seen.add((k,t))
            check(cell["incoming"] == packets[i][-1] and
                  int(cell["review"]) == int(t%30==0 and rule=="review" and has[i]),
                  (key,t,"incoming"))
            offers[i] = cell
        if not any(reason):
            # Positive signed transfers go from left to right.
            move = 0
            if t == 30:
                if mode in ("gate","noisy","early"):
                    field = "proxy" if mode == "noisy" else "need"
                    flags = "".join("0" if int(offers[i][field]) > money[i] else "1"
                                    for i in range(2))
                    move = 720000*(int(flags[0])-int(flags[1]))
                elif mode in ("left","right"):
                    move = 720000 if mode=="left" else -720000
            if t == 60 and lender != -1:
                move = (2*lender-1)*(720000 if mode=="early" else 360000)
            if t == 90 and due == 360000:
                move = (2*lender-1)*360000
            changed = [money[0]-move,money[1]+move]
            if move and min(changed) >= 0 and max(changed) <= 3300000:
                check(sum(money)==sum(changed), "unbalanced")
                money = changed
                if t == 30:
                    lender = int(move<0)
                elif t == 60:
                    due = abs(move)
                else:
                    final = abs(move)
        for i,r in offers.items():
            if money[i] < int(r["need"]):
                reason[i] = "floor"
                continue
            used.add((keys[i],t))
            check(r["born"] != "-" and (r["gain"] != "-") == bool(int(r["review"])), key)
            if int(r["born"]):
                check(not has[i],(key,t,"occupied"))
                has[i] = True
                births[i].append(str(t))
            if r["gain"] != "-":
                gains[i].append(f'{t}={r["gain"]}')
                has[i] = float(r["gain"]) > .18
            if r["overlap"] != "-":
                check(rule=="review" and 30<t<60 and packets[i]=="01" and int(r["born"])
                      and 0<=float(r["overlap"])<=2.000001,(key,t,"overlap"))
                angle[i] = r["overlap"]
            money[i] = min(3300000,max(0,money[i]+int(r["flow"])))
            updated[i] += 1
    check((flags,lender,due,final)==(row["bits"],int(row["lender"]),
                                    int(row["paid60"]),int(row["paid90"])),(key,"transfer"))
    for i,s in enumerate(SIDES):
        want = (updated[i],count[i],money[i],reason[i] or "complete",packets[i],
                ",".join(births[i]) or "-",",".join(gains[i]) or "-",angle[i])
        got = tuple(row[s+"_"+u] for u in "updates built left stop received births gains overlap".split())
        check(tuple(map(str,want)) == got,(key,s,want,got))


def audit(folder, seeds=SEEDS):
    rows, tapes = load(folder,seeds)
    seen,used = set(), set()
    for key,r in rows.items():
        replay(key,r,tapes,seen,used)
        s,m,o,p = key
        flipped = {"left":"right","right":"left"}.get(p,p)
        other = rows[s,m,o[::-1],flipped]
        check(other["bits"] == r["bits"][::-1],(key,"swap bits"))
        check(other["lender"] == {"-1":"-1","0":"1","1":"0"}[r["lender"]],(key,"swap loan"))
        for k,v in r.items():
            if k[:2] in ("L_","R_"):
                check(v == other[("R" if k[0]=="L" else "L")+k[1:]],(key,k))
            if k in ("paid60","paid90"):
                check(v == other[k],(key,k))
    check(seen == {(k,t) for k,l in tapes.items() for t in range(len(l))},"extra bill")
    check(used == {(k,t) for k,l in tapes.items() for t,r in enumerate(l)
                   if r["born"] != "-"},"unpaid update")
    return rows


def returned(r):
    return r["lender"] == "-1" or int(r["paid60"])+int(r["paid90"]) == 720000


def done(r):
    return r["L_updates"] == r["R_updates"] == "90" and returned(r)


def relearned(r):
    side = SIDES[r["order"].index("T")] + "_"
    if r["lender"] == "-1" or r[side+"received"] != "011" or r[side+"overlap"] == "-":
        return False
    initial = r[side+"gains"].split(",")[0]
    return (initial.startswith("30=") and float(initial.split("=")[1]) <= .18
            and any(30<int(b)<60 for b in r[side+"births"].split(","))
            and float(r[side+"overlap"]) < 1.99)


def score(rows, seeds=SEEDS):
    def wins(rule,mode):
        return {s for s in seeds if all(done(rows[s,rule,o,mode]) for o in ("ST","TS"))}
    ok = {(r,m):wins(r,m) for r in RULES for m in MODES}
    solo, left, right, gate, noisy, early = (ok["review",m] for m in MODES)
    blind = solo | left | right
    harmed, reduced, unpaid, stopped = set(),set(),set(),set()
    for s,o in itertools.product(seeds,("ST","TS")):
        loan = rows[s,"review",o,"gate"]
        who = int(loan["lender"])
        if who < 0:
            continue
        side = SIDES[who]+"_"
        alone = rows[s,"review",o,"solo"]
        if alone[side+"updates"] == "90":
            if not returned(loan):
                unpaid.add(s)
            if loan[side+"updates"] != "90":
                stopped.add(s)
            elif int(loan[side+"left"]) < int(alone[side+"left"]):
                reduced.add(s)
    harmed = unpaid | stopped
    candidates = gate - (solo | early | ok["copy","gate"] | ok["reset","gate"])
    witnesses = {s for s in candidates if all(relearned(rows[s,"review",o,"gate"])
                                              for o in ("ST","TS"))}
    tests = {
        "P1":len(gate)>len(blind),
        "P2":len(gate-solo)>len(harmed),
        "P3":len(noisy)>len(blind) and bool((noisy & gate)-solo),
        "P4":bool(witnesses),
    }
    def overview(rule,mode):
        st = [rows[s,rule,"ST",mode] for s in seeds]
        return dict(completed_both_orders=len(ok[rule,mode]),
                    completed_ST=sum(map(done,st)),
                    completed_TS=sum(done(rows[s,rule,"TS",mode]) for s in seeds),
                    completed_TT=sum(done(rows[s,rule,"TT",mode]) for s in seeds),
                    loans_ST=sum(r["lender"]!="-1" for r in st),
                    unpaid_ST=sum(not returned(r) for r in st),
                    unpaid_units_ST=sum(720000-int(r["paid60"])-int(r["paid90"])
                                        for r in st if not returned(r)))
    return dict(tests=tests, result="passed" if all(tests.values()) else
                "mixed" if any(tests.values()) else "failed", seeds=len(seeds), rows=len(rows),
                blind=sorted(blind), gate=sorted(gate), noisy=sorted(noisy), solo=sorted(solo),
                new=sorted(gate-solo), losses=sorted(solo-gate), harmed=sorted(harmed),
                unpaid_original_finishers=sorted(unpaid), stopped_original_finishers=sorted(stopped),
                finishing_lenders_with_lower_balance=sorted(reduced),
                P4=sorted(witnesses),
                gate_signal=dict(Counter(rows[s,"review","ST","gate"]["bits"] for s in seeds)),
                grid={r:{m:overview(r,m) for m in MODES} for r in RULES})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("home",type=Path)
    print(json.dumps(score(audit(cli.parse_args().home)),sort_keys=True,indent=2))
