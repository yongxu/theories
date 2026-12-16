"""Run the frozen PC2 updater with the preregistered extra fees. Offline, one process."""
import csv
import sys
import tempfile
from pathlib import Path
from subprocess import check_output
from types import FunctionType

from fees import PC2, REV, ROOT, insist

SEEDS = range(2076301, 2076333)
MODES = ("solo", "gate", "free", "half36", "one36", "half216", "one216", "oneTop")
PRICES = dict(free=0, half36=36000, one36=36000, half216=216000, one216=216000, oneTop=277736)


def frozen(tmp):
    for path in (PC2 + "/pair.py", "empirical/synthetic/paid-concepts/run.py"):
        dest = tmp / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(check_output(["git", "show", f"{REV}:{path}"], cwd=ROOT))
    sys.path.insert(0, str(tmp / PC2))
    import pair
    insist(Path(pair.__file__).resolve() == (tmp / PC2 / "pair.py").resolve(), "wrong generator")
    return pair


def cap(own_balance):
    return 28127 if own_balance < 1890000 else 260000


def variants(pair):
    class Priced(pair.Pair):
        quote = "none"
        fees = (0, 0)

        def clear(self, t, offers):
            if t != 30 or self.mode in ("gate", "solo") or any(a.stop for a in self.people):
                return super().clear(t, offers)
            a, b = self.people
            self.bits = "".join(str(int(person.reserve >= offers[w][0]))
                                for person, w in zip(self.people, self.order))
            if self.bits != "10" or a.reserve < pair.LEND or b.reserve + pair.LEND > pair.pc.CAP:
                # Keep the original gate action for every non-target case.
                mode, self.mode = self.mode, "gate"
                try:
                    return super().clear(t, offers)
                finally:
                    self.mode = mode
            insist(a.reserve == b.reserve, "balance premise broken")
            price = PRICES[self.mode]
            if self.mode.startswith("one"):
                x = min(price, cap(a.reserve))
                y = price - min(price, cap(b.reserve))
            else:
                x = y = price // 2
            insist(x + y == price, "inconsistent quote")
            if a.reserve < x or b.reserve < y:
                self.quote = "unaffordable"
                return
            self.fees = (x, y)
            a.reserve -= x
            b.reserve -= y
            if b.reserve + pair.LEND < offers["T"][0]:
                self.quote = "no"
                return
            self.quote = "yes"
            if self.transfer(0, pair.LEND):
                self.lender = 0

    # Keep PC2's round loop, with this class and these arms in its own namespace.
    env = {**pair.rounds.__globals__, "Pair": Priced, "ORDERS": ("ST",), "MODES": MODES}
    return FunctionType(pair.rounds.__code__, env, pair.rounds.__name__)


def generate(out):
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        pair = frozen(Path(folder))
        rounds = variants(pair)
        lab, old = pair.quoted_lab(ROOT), pair.pc.archive(ROOT)
        with (out / "pairs.tsv").open("x", encoding="utf-8", newline="") as f, \
             (out / "charges.tsv").open("x", encoding="utf-8", newline="") as g:
            records = csv.writer(f, delimiter="\t", lineterminator="\n")
            ledger = csv.writer(g, delimiter="\t", lineterminator="\n")
            records.writerow([*pair.COLUMNS, "answer", "fee_L", "fee_R"])
            ledger.writerow(pair.LEDGER)
            for seed in SEEDS:
                stream = lab.build_episode_stream(lab.generate_seed_geometry(seed), lab.REGIMES[1])
                targets = {w: pair.pc.world(lab, stream, env) for w, env in pair.ENV.items()}
                insist(targets["S"][:30] == targets["T"][:30], "training prefix")
                arms = rounds(seed, lab, stream, targets, "review", ledger)
                pair.baseline(old, stream, targets, "review", arms)
                for arm in arms:
                    records.writerow([seed, "review", *arm.fields(), arm.quote, *arm.fees])
                f.flush()
                g.flush()
                print(f"Finished {seed}", flush=True)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
