"""Implementation checks only. These add no observations to the PC1 panel."""
import itertools
import sys
from pathlib import Path

import run
import score


def check(ok, why):
    if not ok:
        raise ValueError(why)


def archive_check(repo):
    # No transfer, no gate on either side. Compare to the original full trace.
    lab = run.archive(repo)
    stream = lab.build_episode_stream(lab.generate_seed_geometry(1261301), lab.REGIMES[1])
    old = lab.simulate_arm_on_stream(stream, lab.ARMS[4], eta_def=0.0, arm1_lr=0.14,
                                     record_trace=True)
    new = lab.generation(stream, lab.ARMS[4], eta_def=0.0, arm1_lr=0.14,
                         inherited=(), muted=False, inspect=False)
    born = []
    for t, step in enumerate(old["trace_steps"]):
        loss, width, bg = next(new)
        check((round(loss, 8), width, bg) == (step["residual_loss"], step["active_dim"],
                                              stream.bg_noises[t]), t)
        fresh, g, _ = new.send(0.0)  # Arm4's updates do not use the reserve.
        check(g is None, t)
        if fresh:
            born.append(t)
    check(len(old["trace_steps"]) == 90 and next(new, None) is None, "length")
    check(len(born) == old["birth_count"] and
          (born[0] if born else -1) == old["first_birth_t"], "original birth")
    print("Original trace agrees on 90 rounded losses, widths, background and birth time.")


def boundaries():
    for need, flow, limit in itertools.product([1,350001,3300000,3300001],
                                               [-5000000,0,25000,4200000],
                                               [1,3200000,3300001]):
        costs = [run.Cost(need,flow,False,False),run.Cost(limit,0,True,True)]
        for fee in (0,1,36000,720000,3300000):
            check(run.affordable(costs,fee) == (run.replay(costs,fee)[0] == 2),
                  (need, flow, limit, fee))
        run.audit_price(costs,run.ceiling(costs))
    check(run.replay([run.Cost(3200000,0,False,False)],0)[0] == 1, "equal")
    check(run.replay([run.Cost(1,-3200000,False,False),
                      run.Cost(1,0,True,False)],1)[3] == "fee", "price")
    check(run.replay([run.Cost(1,0,True,True)],3200000)[3] == "check", "review")


def diagnostics(home):
    rows = score.audit(home)
    def cohort(c, r):
        return [rows[s,c,r] for s in score.SEEDS]
    turn = cohort("turn","review")
    handed = [r for r in turn if r["received"].startswith("01")]
    reached = [r for r in handed if r["review_gain"] != "-"]
    check(len(handed) == 17 and sum(r["updates"] == "30" for r in handed) == 15,
          "turn transfer")
    check(len(reached) == 2 and sorted(int(r["updates"]) for r in reached) == [32,35]
          and all(float(r["review_gain"].split("=")[1]) <= .18 for r in reached),
          "turn deletions")
    check(sum(int(r["updates"]) == 60 for r in cohort("stable","zero")) == 15, "rebuild")
    check(max(int(r["fee61"]) for r in cohort("stable","zero")) == 716971, "charge")
    check(max(int(r["fee61"]) for r in turn) == 333074, "turn budget")
    check(max(int(r["fee61"]) for r in cohort("turn","reset")) == 231586, "reset budget")
    key = (1261314,"turn","review")
    row = rows[key]
    entries = score.read(home / "charges.tsv")[key]
    check((int(row["left"]), int(row["fee61"]), int(row["fee90"]), entries["30"]) ==
          (2040754,333074,333074,"2427680,-83861,1"), "worked example")
    print("Checked the descriptive breakdown of the observed failures.")


if __name__ == "__main__":
    boundaries()
    diagnostics(Path(__file__).resolve().parent)
    archive_check(Path(sys.argv[1]))
