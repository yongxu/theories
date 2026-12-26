"""Build a small renewal problem from instrument readings.

Each use reads every group at once. Honest groups report the input XOR
their hidden wiring bit. With a fixed faulty group, its wiring is irrelevant
and marked x. That group can return either bit independently on every use.
With moving faults, retain every wiring and allow a fresh error at each use.
Only the visible reply reaches the reader. No rule for combining reports is
supplied to the solver.
"""

from __future__ import annotations

import argparse
from itertools import product
import json

from mirror.calculators.reading import Object


def example(*, groups: int = 3, stable: bool = True, capacity: int = 2,
            refill: int = 1, moving: bool = False) -> Object:
    """A fresh binary item follows each answer. A stable panel survives handoff."""
    if type(groups) is not int or groups not in (1, 2, 3):
        raise ValueError("此例可比较一、二、三组仪器。")
    if any(type(n) is not int or n < 0 for n in (capacity, refill)):
        raise ValueError("电量与补给须为非负整数。")
    if type(stable) is not bool or type(moving) is not bool:
        raise ValueError("接线是否保持、故障是否换组须为布尔值。")

    panels = ["".join(w) for w in product("01x", repeat=groups)
              if w.count("x") == (0 if moving else 1)]

    def name(wiring, bit, charge):
        return f"p{wiring}_{bit}_{charge}"

    def readings(wiring, value):
        for report in product((0, 1), repeat=groups):
            errors = sum(r != (int(w) ^ value) for r, w in zip(report, wiring) if w != "x")
            if errors <= int(moving):
                yield "".join(map(str, report))

    initial = {}
    states = {}
    handoff = {}
    for panel, bit, charge in product(panels, (0, 1), range(capacity + 1)):
        state = name(panel, bit, charge)
        if charge == capacity:
            initial[state] = bool(bit)
        states[state] = {"open": [[str(bit), "spent"]]}
        for action, value in (("calibrate", 0), ("read", bit)):
            states[state][action] = (
                [[r, name(panel, bit, charge - 1)] for r in readings(panel, value)]
                if charge else [["empty", state]]
            )
        after = min(capacity, charge + refill)
        handoff[state] = [["next", name(p, y, after), bool(y)]
                          for p in ([panel] if stable else panels) for y in (0, 1)]

    # Opening the only instrument reveals this item but destroys the channel.
    states["spent"] = {a: [["blank", "spent"]] for a in ("open", "calibrate", "read")}
    handoff["spent"] = [["next", "spent", False], ["next", "spent", True]]
    return {"schema": "dao-renewal-v1", "question": "本轮新件的值是 1 吗？",
            "initial": initial, "states": states, "handoff": handoff}


def main() -> None:
    parser = argparse.ArgumentParser(description="生成校准与交接的有限表，供 mirror renewal 复算。")
    parser.add_argument("--groups", default=3, type=int, choices=(1, 2, 3), help="仪器组数")
    parser.add_argument("--rewire", action="store_true", help="每轮交接可更换接线与故障组")
    parser.add_argument("--moving", action="store_true", help="每次读数可更换故障组")
    parser.add_argument("--capacity", default=2, type=int, help="初始电量和容量上限")
    parser.add_argument("--refill", default=1, type=int, help="交接补给")
    args = parser.parse_args()
    try:
        packet = example(groups=args.groups, stable=not args.rewire, moving=args.moving,
                         capacity=args.capacity, refill=args.refill)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(packet, ensure_ascii=False, separators=(",", ":")))


if __name__ == "__main__":
    main()
