"""AI-written predecessor and successor decisions for the receiver handoff study."""

import json
import sys


REPLY_FIELDS = {
    "blocked": {"delivered": int, "pending": int},
    "bootstrap": {"delivered": int, "credits": int},
    "permissions": {"witness": bool, "grant": bool},
    "dispatch": {"accepted": bool},
    "challenge": {"signal": bool},
    "audit": {"drift": bool},
    "correct": {"applied": bool},
}


def request(op, **arguments):
    print(json.dumps({"op": op, **arguments}), flush=True)
    line = sys.stdin.readline()
    if not line:
        raise ValueError(f"missing reply to {op}")
    reply = json.loads(line)
    fields = REPLY_FIELDS[op]
    if not isinstance(reply, dict) or reply.keys() != fields.keys():
        raise ValueError(f"unexpected reply fields for {op}")
    if any(type(reply[name]) is not kind for name, kind in fields.items()):
        raise ValueError(f"invalid reply type for {op}")
    return reply


def predecessor(repair):
    before = request("blocked")
    if before["delivered"] != 0 or before["pending"] < 1:
        raise ValueError("predecessor did not observe outstanding blocked work")
    after = request("bootstrap", repair=repair)
    if after != {"delivered": 1, "credits": 1}:
        raise ValueError("first repair did not deliver one job with one credit left")


def dispatch(tick):
    if not request("dispatch", tick=tick)["accepted"]:
        raise ValueError("dispatch was not accepted")


def successor(arm):
    rights = request("permissions")
    dispatch(1)
    signal = request("challenge")["signal"]
    if signal and not rights["witness"]:
        raise ValueError("positive signal returned without inherited witness permission")
    if arm == "periodic" or (arm == "native" and not (signal and rights["grant"])):
        correct = request("audit")["drift"]
        tick = 3
    else:
        correct = arm in ("local", "native") and signal
        tick = 2
    if correct and rights["grant"]:
        if not request("correct")["applied"]:
            raise ValueError("authorized correction was not applied")
        dispatch(tick)


def main(argv):
    if len(argv) != 2:
        raise ValueError("expected a generation and its strategy")
    generation, strategy = argv
    if generation == "old" and strategy in ("preserve", "spend"):
        predecessor(strategy)
    elif generation == "new" and strategy in ("local", "silenced", "periodic", "native"):
        successor(strategy)
    else:
        raise ValueError("unknown generation or strategy")
    print(json.dumps({"op": "done"}), flush=True)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ValueError as error:
        sys.exit(str(error))
