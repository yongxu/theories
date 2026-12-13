"""After scoring, build a Lean certificate from the actually observed prefixes."""
import sys
from pathlib import Path

from assess import SEEDS, load
from certificate import bill
from fees import Bill, insist, run

FULL = (2076308, 2076320)
LATE = (2076306, 2076317)
FOUR = sorted(FULL + LATE)


def segment(f, name, cash, tail):
    data = ",\n  ".join(bill(b) for b in tail)
    print(f"def {name} : Segment := ⟨{cash}, [\n  {data}]⟩", file=f)


def data(f, books, seed):
    for w, name in (("S", "a"), ("T", "b")):
        # Rebuilding payments are handled outside each segment by Terms.
        tape = [Bill(t, int(r["need"]), int(r["flow"]), int(r["review"]), False)
                for t, r in enumerate(books[seed, w])]
        n, start = run(tape[:30], 3200000)
        insist(n == 30 and len(tape) > 30, seed)
        mid, end = tape[30:60], tape[60:]
        segment(f, name + str(seed), start, mid)
        if seed in FOUR:
            insist(len(mid) == 30 and end, (seed, "missing prefix"))
            insist(seed not in FULL or len(end) == 30, (seed, "incomplete run"))
            segment(f, w + str(seed), 0, end)


def emit(out):
    _, books = load(Path(__file__).resolve().parent / "new")
    with out.open("w", encoding="utf-8") as f:
        print("import Carry\nopen PaidConcepts PaidConcepts.Settlement SharedLearning "
              "SharedLearning.Terms\nnamespace Observed", file=f)
        for seed in SEEDS:
            data(f, books, seed)
        early = [(s, f"({s},a{s},b{s})") for s in SEEDS if s not in FOUR]
        insist(len(early) == 28, "other pairs")
        print("def early : List (Nat × Segment × Segment) := ["
              + ",\n  ".join(v for _, v in early) + "]", file=f)
        print(Path(__file__).with_name("Closing.lean.in").read_text(encoding="utf-8"), file=f)


if __name__ == "__main__":
    emit(Path(sys.argv[1]) / "Closing.lean")
