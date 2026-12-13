"""PC2 timing follow-up. Live learners are run before the separate tape calculation."""
from pathlib import Path
import csv
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import score
import pair
from pair import pc

check = pc.require
check(Path(score.__file__).resolve()==HERE.parent/"score.py", "wrong PC2 scorer")
SIDES = "ST"


def help_now(team, need):
    """Only two verified current floors and two post-fee balances are available."""
    for j in (0, 1):
        short = need[j] - team.people[j].reserve
        if 0 < short <= team.people[1-j].reserve - need[1-j] and need[j] <= pc.CAP:
            check(team.transfer(1-j, short) == short, "clearing rejected")
            return short if j == 1 else -short
    return 0


def execute(lab, stream, targets):
    team = pair.Pair("ST", "timing")
    concepts, moves = [(), ()], []
    seen = [[], []]
    for gen in range(3):
        active = {}
        for j,a in enumerate(team.people):
            if a.stop:
                continue
            old = pc.packet(concepts[j], "review")
            a.open_epoch(gen*30, old, bool(old))
            if a.stop:
                continue
            task = pc.epoch(stream, targets[j], gen)
            active[j] = lab.generation(task, lab.ARMS[4], eta_def=0.0, arm1_lr=0.14,
                                       inherited=old, muted=False, inspect=bool(old))
        try:
            for i in range(30):
                t = gen*30+i
                bills = {}
                for j,it in active.items():
                    loss,width,bg = next(it)
                    bills[j] = pc.cost(lab, loss, width, bg, t in (30,60),
                                       not i and bool(concepts[j]))
                    seen[j].append(bills[j])
                if len(bills) == 2:
                    move = help_now(team, [bills[0].need,bills[1].need])
                    if move:
                        moves.append([t,move])
                for j,b in bills.items():
                    a = team.people[j]
                    if a.reserve < b.need:
                        a.stop = "floor"
                        active.pop(j).close()
                        continue
                    born,gain,concepts[j] = active[j].send(a.reserve / pc.UNIT)
                    if born:
                        a.born.append(t)
                    if gain is not None:
                        a.gains.append((t,gain))
                    a.steps += 1
                    a.reserve = min(pc.CAP,max(0,a.reserve+b.flow))
        finally:
            for it in active.values():
                it.close()
    balance = sum(m for _,m in moves)
    result = {"moves":moves, "net":balance,
              "people":[{"status":list(a.status()),"births":a.born,"reviews":a.gains}
                        for a in team.people]}
    if any(a.steps < 90 for a in team.people):
        result["return"] = "unfinished"
    else:
        payer = int(balance > 0)
        if team.people[payer].reserve < abs(balance):
            result["return"] = "cash"
        elif team.people[1-payer].reserve + abs(balance) > pc.CAP:
            result["return"] = "capacity"
        else:
            check(team.transfer(payer,abs(balance)) == abs(balance), "return failed")
            result["return"] = "settled"
    result["closing"] = [a.reserve for a in team.people]
    return result,seen


def compare(seed, j, lab, stream, target, paid, seen, recorded, output):
    """Analysis only. This copy never consults the live accounts to decide an action."""
    trial = pc.Trial()
    for gen in range(3):
        pc.run_epoch(lab,pc.epoch(stream,target,gen),gen,"review",trial,unconditional=True)
    check(trial.steps==90 and len(trial.tape)==90, "missing continuation")
    done = paid["status"][0]
    check(tuple(seen) == trial.tape[:len(seen)], "bills changed with balances")
    check(paid["births"] == [i for i in trial.births if i<done], "birth changed")
    check(paid["reviews"] == [ig for ig in trial.gains if ig[0]<done], "review changed")
    gains = dict(trial.gains)
    for i,b in enumerate(trial.tape):
        check(b.need>0 and b.need+b.flow>=0, "cannot apply sum bound")
        birth = int(i in trial.births)
        review = format(gains[i],".17g") if i in gains else "-"
        if i < len(recorded):
            r = recorded[i]
            check((b.need,b.flow,int(b.review))==tuple(int(r[k]) for k in ("need","flow","review")),
                  (seed,j,i,"original quote"))
            if r["born"]!="-":
                check((str(birth),review)==(r["born"],r["gain"]), (seed,j,i,"original learning"))
        output.writerow([seed,SIDES[j],i,b.need,b.flow,int(b.review),birth,review])


def run(dest):
    lab = pc.archive(HERE.parents[3])
    _,old = score.load(HERE.parent, score.SEEDS)
    dest.mkdir(parents=True,exist_ok=True)
    with (dest/"paid.jsonl").open("x",encoding="utf-8") as actual, \
         (dest/"reference.tsv").open("x",encoding="utf-8",newline="") as out:
        writer = csv.writer(out,delimiter="\t",lineterminator="\n")
        writer.writerow("seed side t need flow review birth gain".split())
        for seed in score.SEEDS:
            stream = lab.build_episode_stream(lab.generate_seed_geometry(seed),lab.REGIMES[1])
            targets = [pc.world(lab,stream,pair.ENV[w]) for w in SIDES]
            result,seen = execute(lab,stream,targets)
            print(json.dumps(dict(seed=seed,**result),separators=(",",":"),allow_nan=False),file=actual)
            for j,w in enumerate(SIDES):
                compare(seed,j,lab,stream,targets[j],result["people"][j],seen[j],
                        old[seed,"review",w],writer)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
