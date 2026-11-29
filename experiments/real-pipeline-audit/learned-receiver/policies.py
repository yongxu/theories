"""AI-written. The policy receives only proposal-time features."""
from math import tanh


def learned(weights, submitted):
    """Forward pass of the donor Agent.q at t=3, pool=1, claims=(1,1)."""
    def head(values, w1, b1, w2, b2):
        hidden = [tanh(bias + sum(x * row[j] for x, row in zip(values, w1)))
                  for j, bias in enumerate(b1)]
        return b2 + sum(x * y for x, y in zip(hidden, w2))

    q = []
    glob = [0.25, 0.75]
    for index, accepted in enumerate(submitted):
        values = [int(index == 0), int(index == 1), 0, 0.5, accepted / 2, 0, *glob]
        q.append(head(values, weights["W1"], weights["b1"], weights["W2"], weights["b2"]))
    q.append(head(glob, weights["V1"], weights["c1"], weights["V2"], weights["c2"]))
    return max(range(3), key=q.__getitem__)


def choose(arm, proposal, submitted, received, threshold):
    if arm in ("learned", "after_commit"):
        return proposal
    if arm in ("keyed", "shuffled"):
        if proposal < 2 and received[proposal]:
            return 2 if all(received) else 1 - proposal
        return proposal
    if all(received):
        return 2
    if arm == "deficit":
        short = [i for i in range(2) if not received[i]]
        return proposal if proposal in short else short[0]
    if arm != "threshold":
        raise ValueError(arm)
    risk = [2 * received[i] + submitted[i] for i in range(2)]
    if proposal < 2 and risk[proposal] - risk[1 - proposal] >= threshold:
        return 1 - proposal
    return proposal
