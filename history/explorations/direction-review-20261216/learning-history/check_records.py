"""Re-read frozen summaries without loading a model. Run with python3 -B -O."""
import hashlib
import json
from pathlib import Path
from statistics import mean

EMPIRICAL = Path(__file__).resolve().parents[4] / "empirical"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def e2():
    folder = EMPIRICAL / "synthetic/emp1-e2-grokking-parity3-gpu"
    data = read(folder / "results/e2_gpu_report.json")
    frozen = read(folder / "FREEZE-SPEC.json")["file_sha256"]
    require(frozen == data["freeze_hashes_verified"], "freeze/report mismatch")
    for name, digest in frozen.items():
        require(hashlib.sha256((folder / name).read_bytes()).hexdigest() == digest, name)
    runs = data["e2b"]["runs"]
    require(sorted(r["seed"] for r in runs) == list(range(50301, 50307)), "E2b seeds")
    cases = {"end": [], "earlier_only": [], "unobserved": []}
    for r in runs:
        t, end = r["t_learn_85"], r["final_val_acc"]
        require(t is None or t in range(1000, 50001, 1000), "invalid observation time")
        require(end < 0.85 or t is not None, "last observation missing")
        key = "end" if end >= 0.85 else "unobserved" if t is None else "earlier_only"
        cases[key].append(r["seed"])
        print("E2b", r["seed"], t, end, r["pre_transition_linear_bit_probe_max"])
    require(cases == {"end": [50302, 50303], "earlier_only": [50301, 50305],
                      "unobserved": [50304, 50306]}, "unexpected threshold history")
    avg = mean(r["final_val_acc"] for r in runs)
    require(round(avg, 4) == data["e2b"]["mean_final_val_acc"] == 0.6683, "final mean")
    print(cases, "final mean", round(avg, 4))
    arms = []
    for key in ("standard_wd", "shared_latent_anchored"):
        rows = data["e2c"][key]
        require(sorted(r["seed"] for r in rows) == list(range(50401, 50407)), key)
        require(all(r["final_mod_acc"] == 1 for r in rows), "main accuracy")
        arms.append({r["seed"]: r["final_bearer_acc"] for r in rows})
    standard, anchored = arms
    gap = mean(anchored[i] - standard[i] for i in standard)
    require(all(anchored[i] > standard[i] for i in standard), "paired direction")
    require(round(gap, 4) == 0.4757, "auxiliary gap")
    print("E2c auxiliary means, gap", *(round(mean(a.values()), 4) for a in arms),
          round(gap, 4))


def rlvr():
    data = read(EMPIRICAL / "llm/rlvr-anti-self-locking-v2/results/track2_v2_report.json")
    standard = data["arm_by_seed"]["Standard_GRPO"]
    anti = data["arm_by_seed"]["AntiSelfLocking_GRPO"]
    require(set(standard) == set(anti) == {"101", "202", "303"}, "paired seeds")
    for task, key in [("ID-Math", "H_tok"), ("ID-Math", "pass@1"),
                      ("MATH-500", "pass@8"), ("MBPP-Sanitized", "pass@8")]:
        pairs = [(standard[i][task][key], anti[i][task][key]) for i in sorted(standard)]
        wins = sum(b > a for a, b in pairs)
        print(task, key, pairs, "means", *(round(mean(x), 4) for x in zip(*pairs)),
              "higher under anti", wins)
        if key == "H_tok" or task == "MATH-500":
            require(all(b > a if key == "H_tok" else b < a for a, b in pairs), key)


if __name__ == "__main__":
    e2()
    rlvr()
