"""Sparse fresh regeneration using the frozen generator, not a second implementation."""
from pathlib import Path
import json

import trial
import grade_trial as score
from continuation import need
from audit_trial import evidence


def sampling(n):
    return sorted({0, n-1, *range(0, n, 257)})


def regenerate(train):
    model = {k: trial.Learner() for k in trial.CHANNELS}
    for row in train:
        if not row.get("opened"):
            continue
        f, x, _ = evidence(row)
        action = row["trial"]["actions"]["trial"]
        slot, _, _, y, k, key = action
        z = row["trial"]["paths"][key]
        # Reconstruct predictions using the participant's precise operation ordering;
        # the independent interpreter can differ in the last bits.
        p = trial.Project(row["seed"])
        try:
            data = p.field.paid("E", trial.SITES[row["site"]])("diagnose", 0)
            options = trial.choices(row["letter"].encode("ascii"))
            table = trial.features(options, data)
            need(trial.np.allclose(x, table, rtol=0, atol=1e-10), "different row")
            for label, credit in trial.receipts(z).items():
                model[label].record(f, k, table[slot] if slot >= 0 else None, y, credit)
        finally:
            trial.close(p)
    return model


def check(train, test):
    model = regenerate(train)
    rules = {label: agent.freeze() for label, agent in model.items()}
    for rows, training in ((train, True), (test, False)):
        for i in sampling(len(rows)):
            row = rows[i]
            fresh = trial.make(row["seed"], model if training else rules, training)
            need(json.dumps(fresh, separators=(",", ":")) == json.dumps(row, separators=(",", ":")),
                 f"changed record at {row['seed']}")
        print("train" if training else "test", len(sampling(len(rows))), "matched")


if __name__ == "__main__":
    check(*score.read(Path(__file__).with_name("trials.jsonl.gz")))
