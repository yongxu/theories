"""Post-score checks. Keep the registered panel, old pilot and derived bounds distinct."""
from pathlib import Path
import sys

import score
import pair
from score import check


def account(tape, until, first, second):
    r = 3200000
    for t, b in enumerate(tape[:until]):
        r -= {30:first,60:second}.get(t,0) + int(b["review"])*36000
        if int(b["need"]) > r:
            return t,r
        r = max(0, min(3300000, r+int(b["flow"])))
    check(len(tape)>=until, "cannot extrapolate past the last recorded bill")
    return until,r


def stand_alone(repo,rows):
    # Recreate the 27 lender/recipient histories separately, using the original
    # PC1 learning routine with the *executed* net payments. No shared updates.
    pc = pair.pc
    lab = pc.archive(repo)
    old = pc.PRICE
    count = 0
    try:
        for s in score.SEEDS:
            r = rows[s,"review","ST","gate"]
            if r["lender"] == "-1":
                continue
            check(r["lender"]=="0" and r["paid90"]=="0", (s,"orientation"))
            stream = lab.build_episode_stream(lab.generate_seed_geometry(s),lab.REGIMES[1])
            for side,env,sign in (("L","stable",1),("R","turn",-1)):
                t = pc.Trial()
                targets = pc.world(lab,stream,env)
                for i,fee in enumerate((0,720000*(1+sign),720000-sign*int(r["paid60"]))):
                    if t.stop:
                        break
                    pc.PRICE = fee
                    pc.run_epoch(lab,pc.epoch(stream,targets,i),i,"review",t)
                values = tuple(str(v) for v in t.status())
                check(values == tuple(r[f"{side}_{k}"] for k in ("updates","built","left","stop")),
                      (s,side,"separate account"))
                check((",".join(map(str,t.births)) or "-")==r[side+"_births"] and
                      (",".join(f"{n}={g:.17g}" for n,g in t.gains) or "-")==r[side+"_gains"],
                      (s,side,"learning"))
                count += 1
    finally:
        pc.PRICE = old
    check(count==54, "loan accounts")
    print("The 54 funded accounts agree with separate PC1 learners.")


def prove_segment(file,name,opening,bills):
    check(1 <= len(bills) <= 30, "empty or oversized segment")
    file.write(f"def {name} : Segment := ⟨{opening}, [\n")
    lines = []
    for b in bills:
        tax = "true" if int(b["review"]) else "false"
        lines.append(f'  ⟨{int(b["need"])},by decide,{int(b["flow"])},false,{tax}⟩')
    file.write(",\n".join(lines)+"\n]⟩\n")


def replay_contract(tapes, seed, principal, paid, fees=(0,0)):
    """Change only the amounts. Use PC2's account opening and transfer order.
    A contract fails on the first unpayable operation or missed transfer.
    """
    check(0 <= paid <= principal <= pair.LEND, "contract bounds")
    s = pair.Pair("ST","retrospective")
    for t in range(90):
        bills = [tapes[seed,"review",w][t] for w in "ST"]
        if t % 30 == 0:
            for a,b in zip(s.people,bills):
                a.open_epoch(t,int(b["incoming"]),bool(int(b["review"])))
                if a.stop:
                    return None
        if t == 30:
            for a,fee in zip(s.people,fees):
                if a.reserve < fee:
                    return None
                a.reserve -= fee
            if s.transfer(0,principal) != principal:
                return None
        if t == 60 and s.transfer(1,paid) != paid:
            return None
        for a,b in zip(s.people,bills):
            if a.reserve < int(b["need"]):
                return None
            a.reserve = max(0,min(pair.pc.CAP,a.reserve+int(b["flow"])))
            a.steps += 1
    if s.transfer(1,principal-paid) != principal-paid:
        return None
    return tuple(a.reserve for a in s.people)


def alternatives(out, tapes, cases):
    """Check all allocations against the same tapes. Keep observed prefixes
    when no member supplied a later bill. A pass on a short tape proves nothing.
    """
    failures = []
    reasons = [0,0]
    for s in score.SEEDS:
        a,b = (tapes[s,"review",w] for w in "ST")
        n,opening = account(a,30,0,0)
        check(n==30 and (n,opening)==account(b,30,0,0), (s,"first stage"))
        for tag,z in (("a",a),("b",b)):
            prove_segment(out,tag+str(s),opening,z[30:60])
        if s in cases:
            check(len(a)==len(b)==90, (s,"two complete tapes"))
            continue
        # A terminal row with no completed update is still an observed quote.
        def failed(z,price):
            steps,_ = account(z,min(len(z),60),price,0)
            return steps < min(len(z),60)
        if failed(b,0):
            reasons[0] += 1
        else:
            check(failed(a,720000) and failed(b,720000), (s,"unresolved"))
            reasons[1] += 1
        failures.append(f"({s},a{s},b{s})")
    check(reasons==[28,2] and len(failures)==30, reasons)
    out.write("def earlyStops : List (Nat × Segment × Segment) := [\n")
    out.write(",\n".join(failures) + "]\n")
    out.write((Path(__file__).parent/"Principal.lean.in").read_text(encoding="utf-8"))
    print("Excluded before next payment: full credit fails or both need credit",reasons)
    # Boundaries and their neighbors, with and without an even split.
    for s in cases:
        for d in (0,448961,448962,540000,543648,543649,546358,546360,600000,623326,623328,720000):
            for rest in (0,273179,273180,300000,311663,311664,d//2,d):
                if rest > d:
                    continue
                balances = replay_contract(tapes,s,d,d-rest)
                possible = s==1262324 and d>=543649 and 273180<=rest<=311663
                expected = (1271706,682818) if possible else None
                check(balances==expected, (s,d,rest,balances,expected))
    # For the one viable pair, charge both sides before transfer. No refund.
    for x,y in ((18000,18000),(0,38483),(38483,0),(19242,19241),(19242,19242)):
        for k in (273180+y-1,273180+y,311663-x,311664-x,292000,300000):
            balances = replay_contract(tapes,1262324,2*k,k,(x,y))
            expected = (1271706-x,682818-y) if 273180+y<=k<=311663-x else None
            check(balances==expected, ("equal instalments",x,y,k,balances))
        for d in (543648+y,543649+y,620000,720000):
            for rest in (273179+y,273180+y,311663-x,311664-x):
                balances = replay_contract(tapes,1262324,d,d-rest,(x,y))
                ok = d>=543649+y and 273180+y<=rest<=311663-x
                expected = (1271706-x,682818-y) if ok else None
                check(balances==expected, ("unequal instalments",x,y,d,rest,balances))
    print("Opening, transfers, terminal guard and balances agree at the contract edges.")


def derive(rows,tapes,dest):
    cases = {1262302:(525471,1265545),1262324:(588776,1410828)}
    counts = [0,0,0]
    for s in score.SEEDS:
        gate = rows[s,"review","ST","gate"]
        if gate["lender"]=="-1":
            continue
        check(gate["lender"]=="0" and gate["bits"]=="10","actual lender")
        check(rows[s,"review","ST","solo"]["L_updates"]=="90","solo lender")
        check(int(gate["L_updates"])<90 and not score.returned(gate),"harm")
        # The recipient is already paying zero at the first rebuild. When that
        # fails, no smaller advance could get this segment to the second payment.
        n,_ = account(tapes[s,"review","T"],60,0,0)
        counts[0 if n==30 else 1 if n<60 else 2] += 1
        check(n == min(60,int(gate["R_updates"])) and (n==60)==(s in cases),s)
    check(counts==[18,7,2],counts)
    print("Breakdown of 27 advances:",counts)
    with dest.open("w",encoding="utf-8") as out:
        out.write("import Terms\nopen PaidConcepts PaidConcepts.Settlement SharedLearning\n")
        out.write("set_option maxRecDepth 8192\nset_option maxHeartbeats 1000000\n")
        for s,(a,b) in cases.items():
            for w,price,opening in (("S",1440000,a),("T",0,b)):
                data = tapes[s,"review",w]
                check(account(data,60,price,0) == (60,opening+720000),(s,w,"balance"))
                check(36000 <= opening-720000*(w=="T") and opening+720000<=3300000,
                      "the entire return range passes the cash guard")
                check(len(data)==90, (s,w,"whole final segment required"))
                prove_segment(out,w+str(s),opening,data[60:])
        out.write((Path(__file__).parent/"Endpoint.lean.in").read_text(encoding="utf-8"))
        alternatives(out,tapes,cases)

    # An additional, retrospective payment. Each end-of-operation balance is
    # checked before repayment. This outcome is not part of the original score.
    for repayment in (408336,408337,420000,446820,446821):
        na,ra = account(tapes[1262324,"review","S"],90,1440000,720000-repayment)
        nb,rb = account(tapes[1262324,"review","T"],90,0,720000+repayment)
        debt = 720000-repayment
        ok = na==nb==90 and ra+debt<=3300000 and rb>=debt
        check(ok == (408337<=repayment<=446820),repayment)
        if ok:
            check((ra+debt,rb-debt)==(1271706,682818),"final balances")
    print("Checked separate ledger endpoints, adjacent failures and total repayment.")


def refusal(rows,tapes):
    """Only the currently computed bill is visible when taking this extra bit.
    Once refused, the execution is identical to solo, including the next gate.
    """
    counts = [0,0,0]
    saved = []
    for seed in score.SEEDS:
        gate = rows[seed,"review","ST","gate"]
        alone = rows[seed,"review","ST","solo"]
        if gate["lender"] == "-1":
            continue
        check(gate["lender"] == "0" and gate["bits"] == "10", seed)
        tape = tapes[seed,"review","T"]
        n,pre = account(tape,30,0,0)
        bill = tape[30]
        # A complete advance offsets the first price, leaving only the review toll.
        accept = pre - 36000*int(bill["review"]) >= int(bill["need"])
        check(n == 30 and accept == (int(gate["R_updates"])>30),seed)
        if not accept:
            check(alone["R_updates"] == gate["R_updates"] == "30",seed)
            check(alone["L_updates"] == "90" and int(gate["L_updates"])<90,seed)
            saved.append(seed)
            counts[0] += 1
        elif int(gate["R_updates"]) < 60:
            counts[1] += 1
        else:
            counts[2] += 1
    check(counts==[18,7,2],"refusal")
    print("Same gate bits 10. One more affordability test refuses",len(saved),"of 27 loans.")
    print("Refused seeds:", *saved)


def pilot(repo, dest):
    # Intentionally use only the already observed PC1 example. Exclude from PC2.
    pair.run(dest, repo, (1261314,))
    rows = score.audit(dest,(1261314,))
    gate = rows[1261314,"review","ST","gate"]
    early = rows[1261314,"review","ST","early"]
    check(score.done(gate) and score.relearned(gate) and gate["R_births"]=="22,47"
          and gate["L_left"]=="1444082" and gate["R_left"]=="795820"
          and early["R_updates"]=="60","old pilot")
    print("Replayed the excluded pilot.")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    target = Path(sys.argv[1])
    repo = here.parents[2]
    data,ledgers = score.load(here,score.SEEDS)
    refusal(data,ledgers)
    derive(data,ledgers,target/"Endpoint.lean")
    if sys.argv[2:] == ["--separate"]:
        pilot(repo,target/"old")
        stand_alone(repo,data)
