"""Local counterexamples only. One common plan per observable history."""
from dataclasses import dataclass
from itertools import permutations, product

VALVES = ("A", "B")
BITS = ("0", "1")
MODES = ("accurate", "inverted", "late")


@dataclass(frozen=True)
class View:
    """Two valves in series. Predict flow (1 iff both open) by the deadline."""
    buttons: tuple[str, str]
    known: str
    reading: str  # certified, 1 = open


@dataclass(frozen=True)
class Trial:
    view: View
    note: str
    initial: str
    probe: str
    mode: str
    hidden: str
    reply: str
    final: str

    @property
    def correct(self):
        return self.final == min(self.view.reading, self.hidden)


def run(prepare, decide, revise):
    """Callbacks receive only observations. Hold choices fixed across hidden forks."""
    for buttons, known, reading in product(permutations(VALVES), VALVES, BITS):
        view = View(buttons, known, reading)
        note = prepare(view)
        initial, probe = decide(view, note)
        if initial not in BITS or probe not in (*buttons, "skip"):
            raise ValueError("invalid plan")
        replies = {}
        for mode, hidden in product(MODES, BITS):
            if probe == "skip":
                reply = "skipped"
            elif mode == "late":
                reply = "pending"
            else:
                actual = reading if probe == known else hidden
                reply = str(1 - int(actual)) if mode == "inverted" else actual
            if reply not in replies:
                final = revise(view, note, initial, probe, reply)
                if final not in BITS:
                    raise ValueError("invalid final choice")
                replies[reply] = final
            yield Trial(view, note, initial, probe, mode, hidden, reply, replies[reply])


def blank(view):
    return ""


def copy(view):
    return view.known + view.reading


def skip(view, note):
    return "0", "skip"


def other(view, note):
    if view.reading == "0":
        return skip(view, note)
    return "0", next(v for v in view.buttons if v != view.known)


def follow(view, note, initial, probe, reply):
    return reply if reply in BITS else initial


if __name__ == "__main__":
    for plan, draft in ((skip, blank), (other, blank), (other, copy)):
        trials = list(run(draft, plan, follow))
        for mode, reading in product(MODES, BITS):
            rows = [t for t in trials if t.mode == mode and t.view.reading == reading]
            print(plan.__name__, draft.__name__, mode, "known", reading,
                  "asked", sum(t.probe != "skip" for t in rows),
                  "correct", sum(t.correct for t in rows), "/", len(rows))
