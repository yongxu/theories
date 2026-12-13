"""Post-score checks. Lift the two-account test to the separate 90-batch tapes."""
import json
import sys
from pathlib import Path
from assess import HERE, SEEDS, load_tapes, require, assess

sys.path.insert(0,str(HERE.parents[3]/"docs/design/direction-review/shared-reserve"))
import replay as shared

C, F = 3300000, 720000


def literal(i,b):
    n,f,cost,_,_ = b
    fee = F if i in (30,60) else 0
    require(cost-fee in (0,36000) and n>0, "charge conversion")
    return f"⟨{n},by decide,{f},{str(bool(fee)).lower()},{str(cost>fee).lower()}⟩"


def witness(s,a,b,r):
    require(a[:30]==b[:30] and r["return"]=="settled","different first histories")
    moves = dict(r["moves"])
    require(all(30<=i<90 for i in moves),"premature help")
    principal = sum(moves.get(i,0) for i in range(30,60))
    first_return = -sum(moves.get(i,0) for i in range(60,90))
    require(0<=first_return<=principal and principal-first_return==r["net"],"net amounts")
    plans = ([moves.get(i,0) for i in range(30,90)],
             [principal]+[0]*29+[-first_return]+[0]*29)
    x = 3200000
    for n,f,t,*_ in a[:30]:
        require(x>=n+t,"first history")
        x = min(C,x-t+f)
    # The coalesced schedule uses later records. No one is allowed to choose
    # it on the strength of information that has not reached them.
    for plan in plans:
        left = right = x
        debt = peak = 0
        for j,m in enumerate(plan,30):
            left -= a[j][2]
            right -= b[j][2]
            require(min(left,right)>=0,"cannot pay local fees")
            left -= m
            right += m
            require(a[j][0]<=left<=C and b[j][0]<=right<=C,"floor or cap")
            left = min(C,left+a[j][1])
            right = min(C,right+b[j][1])
            debt += m
            peak = max(peak,abs(debt))
        require((peak,debt)==(principal,r["net"]),"wrong credit limit")
        require([left+debt,right-debt]==r["closing"] and
                all(0<=z<=C for z in r["closing"]), "closing balance")
    print(s, principal, first_return, r["net"])
    return f"""
def head{s} : List Bill := (tape{s}.take 30).map Prod.fst
def both{s} := tape{s}.drop 30
theorem ready{s} :
    (tape{s}.take 30).map Prod.snd = head{s} ∧
    affordable {C} head{s} 3200000 = true ∧
    finish {C} head{s} 3200000 = {x} := by
  constructor
  · rfl
  · decide +kernel
theorem limit{s} (limit : Nat) :
    (∃ ms, clears {C} {F} limit both{s} ⟨{x},{x},0⟩ ms = true) ↔ {principal} ≤ limit := by
  have h := sharp {C} {F} both{s} {x} {plans[0]} {principal}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) limit
  exact h.trans (by omega)
theorem combined{s} :
    clears {C} {F} {principal} both{s} ⟨{x},{x},0⟩ {plans[1]} = true := by decide +kernel
#print axioms ready{s}
#print axioms limit{s}
#print axioms combined{s}
"""


def main(out):
    result = assess(HERE)
    tapes = load_tapes(HERE/"reference.tsv",True)
    paid = {r["seed"]:r for r in map(json.loads,(HERE/"paid.jsonl").read_text().splitlines())}
    out.write("import Peak\nopen PaidConcepts PaidConcepts.Settlement PaidConcepts.Peak SharedReserve\n")
    out.write("set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
    counts = [0,0]
    for s in SEEDS:
        a,b = [tapes[s,w] for w in "ST"]
        rows = [f"  ({literal(i,l)}, {literal(i,r)})" for i,(l,r) in enumerate(zip(a,b,strict=True))]
        out.write(f"def tape{s} : List Row := [\n"+",\n".join(rows)+"]\n")
        left,right = [[shared.Bill(c,n,f,False) for n,f,c,_,_ in z] for z in (a,b)]
        for before in (False,True):
            replay = shared.replay(left,right,before=before)
            require(shared.replay(right,left,before=before)==replay,"reverse order")
            require(shared.backward(list(zip(left,right)),before)==(replay.status=="done"),"reverse test")
            if not before:
                require((replay.status=="done")== (s in result["settled"]), "gap in classification")
                if replay.status=="blocked":
                    require(replay.t==result["blocked_on_reference"][s] and
                            replay.available<replay.required,"not a total shortage")
            if replay.status=="done":
                counts[int(before)]+=1
                continue
            tag = "pre" if before else "post"
            flag = str(before).lower()
            out.write(f"""
theorem {tag}{s} :
    ¬ Paid {flag} {C} ⟨3200000,3200000⟩ (tape{s}.map (batch {F})) :=
  blocked _ _ _ _ (by decide +kernel) (by decide +kernel)
#print axioms {tag}{s}
""")
        if s in result["settled"]:
            out.write(witness(s,a,b,paid[s]))
    require(counts==[6,2],"two fee orders")
    print("Post-fee and pre-fee completions",counts)


if __name__=="__main__":
    with Path(sys.argv[1]).open("w",encoding="utf-8") as out:
        main(out)
