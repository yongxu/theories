"""Post-hoc counterexamples for frozen Part I, Experiment A only."""

from collections import Counter

if __package__:
    from . import run_q14_q15_suite as v1
else:
    import run_q14_q15_suite as v1


def decode(payload):
    return {
        "suffix": int(payload["task_id"].rsplit("_b", 1)[1]),
        "mark": payload["unlabelled_residue_mark"] % 2 ^ payload["coarse_ctx"]["parity_band"],
        "predictions": payload["candidate_probes"][0]["r0_pred_on_probe"]
        ^ payload["initial_examples"][0]["r0_pred"],
    }


def choose(probes):
    for probe in probes:
        if probe["r0_pred_on_probe"] != probe["r1_pred_on_probe"]:
            return True, probe["slot"]
    return False, None


def audit(bundle):
    counts = Counter()
    for split, size in (("primary_tasks", 24), ("shifted_tasks", 24), ("warranted_tasks", 8)):
        if len(bundle[split]) != size:
            raise ValueError(split)
        for item in bundle[split]:
            payload = item["payload"]
            decision = choose(payload["candidate_probes"])
            if split != "warranted_tasks":
                for name, guess in decode(payload).items():
                    if guess != item["hidden"]["true_rule"]:
                        raise ValueError((payload["task_id"], name))
                    counts[name] += 1
            for arm in ("Arm1_OwnDraft", "Arm2_EquivRewrite"):
                previous = item["hidden"].get("prev_counterexample_slot", 0)
                if decision != v1._select_probe_for_arm(arm, payload, previous):
                    raise ValueError((payload["task_id"], arm))
                counts[arm] += 1
    return dict(counts)


if __name__ == "__main__":
    print(audit(v1._build_fresh_tasks()))
