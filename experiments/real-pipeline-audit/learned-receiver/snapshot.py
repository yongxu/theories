"""AI-written. Recreate one historical policy and check its recorded behavior."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DONOR = HERE.parents[1] / "learned-claim-agents"
sys.path.insert(0, str(DONOR))
import model
import numpy as np


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    archive = json.loads((DONOR / "results.json").read_text())
    if digest(DONOR / "model.py") != archive["producer_sha256"]:
        raise ValueError("historical producer hash mismatch")
    seed = 0
    agent = model.train("proxy", seed)
    policy = model.agent_policy(agent, False)
    old = archive["results"]["proxy"][str(seed)]
    replay = {case: model.evaluate(policy, case, seed) for case in model.TESTS}
    if replay != old:
        raise ValueError("historical policy failed to reproduce its seven archived test results")
    actions = {}
    # Complete policy image on this study's pre-decision input support.
    for c_a, c_b in itertools.product(range(2), repeat=2):
        env = model.Episode(None, ("A", "B"), [1, 1], 1)
        env.t = 3
        env.c = [c_a, c_b]
        actions[f"{c_a}{c_b}"] = policy(env)
    weights = {k: np.asarray(v).tolist() for k, v in vars(agent).items() if k != "identity_only"}
    result = {"source_sha256": digest(DONOR / "model.py"), "archive_sha256": digest(DONOR / "results.json"),
              "regime": "proxy", "seed": seed, "training_episodes": model.TRAIN_EPISODES,
              "numpy_replay": np.__version__, "numpy_archive": archive["numpy"],
              "archived_metrics_reproduced": list(replay), "weights": weights, "actions": actions}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
