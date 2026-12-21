"""Reopen Q10 at its actual counterexample and vary the next reader's access.

The old rows and the exposed counterexample are evidence. The loss of access
to the source on submission and repeated arbitrary initial cases are thought
experiments. These are not consecutive moves of the constitutional brake.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path


def example(*, monotone=False, keep_source=False, readers=("quorum", "isolated")):
    source = Path(__file__).resolve().parents[1] / "web" / "revision-brake.json"
    bundle = json.loads(source.read_text(encoding="utf-8"))["bundle"]
    rows = {r["id"]: r for r in bundle["current"]["rows"]}
    old = {r["id"]: r["answer"] for r in bundle["before"]["rows"]}
    if (set(rows) != {"v0k0", "v0k1", "v1k0", "v1k1"} or old != {"v0k1": False, "v1k1": True}
            or any(rows[k]["answer"] != v for k, v in old.items())
            or rows["v1k0"]["answer"] is not False):
        raise ValueError("Q10 的原表或反例已变化，请先重审问题。")
    # Withhold the fourth label from the planner. Both completions must face
    # the same questions. Monotonicity in votes, if independently justified,
    # rules out a yes at zero votes after a no at one vote with the same key.
    known = {**old, "v1k0": rows["v1k0"]["answer"]}
    if monotone and rows["v0k0"]["answer"]:
        raise ValueError("现表与票数单调假设冲突。")
    initial, states, handoff = {}, {}, {}
    for missing in ((False,) if monotone else (False, True)):
        law = {**known, "v0k0": missing}

        def future(row_id):
            return f"later_{int(missing)}_{row_id}"

        next_cases = [["下一题", future(k), v] for k, v in law.items()]
        now = f"now_{int(missing)}"
        initial[now] = law["v1k0"]
        for state, key in [(now, "v1k0")] + [(future(k), k) for k in law]:
            states[state] = {col: [[str(int(rows[key]["values"][col])), state]] for col in readers}
            reply = str(int(missing)) if state == now or keep_source else "无原件"
            states[state]["review_v0k0"] = [[reply, state]]
            handoff[state] = next_cases
    return dict(schema="dao-renewal-v1", question=bundle["current"]["question"],
                initial=initial, states=states, handoff=handoff)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Q10 在发现反例后，还须查哪一行再交接？")
    parser.add_argument("--monotone", action="store_true", help="另给定票数单调条件")
    parser.add_argument("--keep-source", action="store_true", help="交接后仍能查原规则")
    parser.add_argument("--only", choices=("quorum", "isolated"), help="只允许查看一列")
    args = parser.parse_args()
    print(json.dumps(example(monotone=args.monotone, keep_source=args.keep_source,
                             readers=(args.only,) if args.only else ("quorum", "isolated")),
                     ensure_ascii=False))
