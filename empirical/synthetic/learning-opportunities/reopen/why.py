"""Replay the two V2 menus and verify the finite premises of TwoQuestions.lean.

Post-hoc witnesses only. Never imported by the reader or data generator.
"""
from functools import reduce
import gzip
from itertools import combinations, product
import json
from operator import xor
from pathlib import Path

HOME = Path(__file__).resolve().parent


def check(condition,*why):
    if not condition:
        raise ValueError(why)


# Fields are deliberately explicit so a changed coordinate or column in the
# recorded input cannot silently change the interpretation of the proof.
CASES = {
    (615301,536):dict(points=[[19,20],[9,4],[7,17],[6,6],[2,5],[18,2],[2,4],[9,3],[4,16]],
                      distances=[[29,34],[181,164]],probe=[[19,4],[4,16],0],
                      claims=(906,214,883),outside=(16,25)),
    (615306,1460):dict(points=[[1,15],[5,5],[0,2],[5,19],[10,18],[20,21],[7,12],[7,0],[1,16]],
                       distances=[[2,325],[106,85]],probe=[[1,0],[1,15],1],
                       claims=(1792,9,1783),outside=(-4,-134))
}


def distance(q,a,b,c,d):
    return sum((abs(q[a][j]-q[b][j])-abs(q[c][j]-q[d][j]))**2 for j in (0,1))


def replay(row,settings):
    q = row["q"]
    check(q==settings["points"] and row["actions"]==[1,0,0] and row["letters"]==[0,0,0])
    check(row["i"]%2==0 and row["kind"]=="new")
    chosen = settings["probe"]
    check(row["reading"]["new"]["rule"]==chosen)
    original=[(0,2),(3,4)]
    original_dist=[[distance(q,6,j,*old) for old in original] for j in (7,8)]
    original_predictions=[row["letters"][int(v<u)] for u,v in original_dist]
    original_pick=(row["i"]%2 if original_predictions[0]==original_predictions[1]
                   else original_predictions.index(1))
    check(original_pick==row["actions"][2],"original C")
    basis=[(0,2),(3,5)]
    dist=[[distance(q,6,j,*old) for old in basis] for j in (7,8)]
    check(dist==settings["distances"],"distances",dist)
    check(dist[0][0]<dist[0][1] and dist[1][1]<dist[1][0])

    def read(k,c):
        def mark(p):
            x,y=p
            return int(c<=17*(x-11)+k*(y-11))
        bits=list(map(mark,q))
        if not (bits[0]==bits[2] and bits[3]==bits[4] and bits[6]==bits[7]):
            return None
        moved = bits[3]^bits[5]
        other = bits[6]^bits[8]
        trial = [0,moved]
        predictions = [trial[int(v<u)] for u,v in dist]
        pick = int(predictions[1]>predictions[0])
        after = bits[6]^bits[7+pick]
        check(pick==moved and after==moved*other)
        return bits,after,mark(chosen[0]),mark(chosen[1])

    places=[]
    codes={}
    for k,c in product(range(-14,15,2),range(-128,129)):
        detail = read(k,c)
        if detail is None:
            continue
        bits,after,x,y = detail
        check((x,y)==((1,after) if chosen[2]==0 else (after,0)),k,c)
        check(int((x^y)==chosen[2])==after)
        places.append((bits,after))
        code = sum((v^bits[0])<<i for i,v in enumerate(bits)) | after<<9
        codes.setdefault(code,(k,c,"".join(map(str,bits)),after))
    n = len(places)
    maximum = max(sum(int((r[i]^r[j])==pol)==u for r,u in places)
                  for i,j in combinations(range(9),2) for pol in (0,1))
    check((n,sum(u for _,u in places),maximum)==settings["claims"])
    check((n,row["potential"])==settings["claims"][:2] and row["n"]==n)
    # Across these four places every old column has the same parity.
    # Any pair therefore has even parity, but the beneficial action has odd parity.
    ids = next(t for t in combinations(codes,4) if reduce(xor,t)==1<<9)
    witness=[codes[x] for x in ids]
    values=[int(t[2],2) for t in witness]
    check(reduce(xor,values) in (0,511) and sum(t[3] for t in witness)%2==1)
    for i,j in combinations(range(9),2):
        check(sum(z[2][i]!=z[2][j] for z in witness)%2==0)
    failure=read(*settings["outside"])
    check(failure is not None)
    _,actual,x,y=failure
    check(int((x^y)==chosen[2])==1 and actual==0)
    print(row["seed"],row["i"],"witness",witness,"outside",settings["outside"],failure)


if __name__=="__main__":
    seen=set()
    with gzip.open(HOME/"woven/paths.jsonl.gz") as tape:
        for row in map(json.loads,tape):
            if row.get("kind")=="new" and row["reading"]["new"]["rule"] is not None:
                pair=row["seed"],row["i"]
                check(pair in CASES and pair not in seen)
                replay(row,CASES[pair])
                seen.add(pair)
    check(seen==set(CASES))
