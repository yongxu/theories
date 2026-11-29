"""AI-written. Enumerate the final decisions of the three equally informed rules."""
from itertools import product
import json

from policies import choose, learned
from run import HERE, verify_freeze


REGISTRATION = "656ec4eaa2cd159f76a0f2ed811fcf5d12797fa0"
ARMS = ("keyed", "deficit", "threshold")


def main():
    if verify_freeze() != REGISTRATION:
        raise ValueError("expected the original learned-receiver registration")
    snapshot = json.loads((HERE / "snapshot.json").read_text())
    threshold = json.loads((HERE / "calibration.json").read_text())["selected"]

    # Each client can be unsubmitted, submitted without a visible receipt,
    # or submitted with a visible receipt (receiver.py, prefix operation).
    client_states = ((0, 0), (1, 0), (1, 1))
    print("submitted  receipts  proposal  common action")
    labels = ("A", "B", "withhold")
    checked = 0
    for states in product(client_states, repeat=2):
        submitted, receipts = zip(*states)
        submission_bits = "".join(map(str, submitted))
        receipt_bits = "".join(map(str, receipts))
        proposal = learned(snapshot["weights"], submitted)
        if proposal != snapshot["actions"][submission_bits]:
            raise ValueError(f"snapshot proposal mismatch for {submission_bits}")
        actions = {arm: choose(arm, proposal, submitted, receipts, threshold) for arm in ARMS}
        if len(set(actions.values())) != 1:
            raise ValueError(f"rules disagree for {submission_bits}, {receipt_bits}: {actions}")
        action = actions["deficit"]
        print(f"{submission_bits:9}  {receipt_bits:8}  {labels[proposal]:8}  {labels[action]}")
        checked += 1
    print(f"All three rules agree on all {checked} reachable inputs (threshold {threshold}).")


if __name__ == "__main__":
    main()
