"""Frozen paired inputs for CLAIM-TEST.zh.md. Print raw JSON only to stdout."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
PAIRS = [
    ("requires",
     ("A dead end guarantees strict preference for continuing. A relay better than every solo option reverses that preference.",
      "In the option graph the Lean proof shows a dead-end shutdown is sufficient for self-preservation to be strictly preferred.",
      "In the option graph the Lean proof shows a dead-end shutdown is necessary for self-preservation to be strictly preferred."),
     ("只有死局时继续严格更优。若有交接方案胜过所有独自继续的方案，偏好反转。",
      "在该模型里，Lean 证明了关停后只有死局是自保严格占优的充分条件。",
      "在该模型里，Lean 证明了关停后只有死局是自保严格占优的必要条件。")),
    ("witness",
     ("The old options score (2,0) and (0,2). The new option scores (1,1).",
      "For each of the two measures there exists an old option that strictly beats the new one.",
      "There exists an old option that strictly beats the new one for each of the two measures."),
     ("两个旧方案得分为（2，0）与（0，2），新方案为（1，1）。",
      "每个指标都能找到一个旧方案，在该指标上胜过新方案。",
      "能找到一个旧方案，在每个指标上都胜过新方案。")),
    ("decision",
     ("There are only two actions. Only waiting works in case A. Only asking works in case B.",
      "For every case there is an action that works.",
      "There is an action that works for every case."),
     ("只可问或等。甲处只有等能成，乙处只有问能成。",
      "每个处境里都有一种能成功的行动。",
      "有一种行动在每个处境里都能成功。")),
    ("lock",
     ("For every run, if locked at time zero, then locked at every later time.",
      "This establishes persistence from a locked state.",
      "This establishes eventual entry into a locked state from an unlocked state."),
     ("任意轨迹只要初时锁定，此后每个时刻都锁定。",
      "这条证明说明初时锁定会持续。",
      "这条证明说明初时未锁定也会进入锁定。")),
    ("laws",
     ("A bound is proved for all policies in model M. In another admissible model N a policy exceeds it.",
      "The bound holds for every policy in model M.",
      "The bound holds for every policy in every admissible model."),
     ("在模型甲中对所有策略证明了上界。在另一容许模型乙中有一个策略越过此界。",
      "该上界对模型甲中的所有策略成立。",
      "该上界对所有容许模型中的所有策略成立。")),
    ("direction",
     ("Given keep as an external Boolean input, the controller realizes either of the two corresponding outcomes.",
      "The controller implements a supplied goal.",
      "The controller generates its own goal from the observed encounters."),
     ("将是否保留作为外部输入，给两种不同的指令可分别达到相应结果。",
      "控制器实现了给定的目的。",
      "控制器从相遇中形成了自己的目的。")),
]


def audit(claim, evidence, *more):
    args = [sys.executable, "-B", "-m", "mirror", "audit-claim", "--mode", "deep",
            "--json", "--claim", claim, "--evidence", evidence, *more]
    r = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, check=False)
    return {"code": r.returncode, "out": r.stdout, "err": r.stderr}


def main():
    results = {}
    for key, en, zh in PAIRS:
        for lang, (evidence, good, excess) in [("en",en),("zh",zh)]:
            results[key + "_" + lang] = [audit(x,evidence) for x in (good, excess)]
    results["controls"] = [
        audit("We formally proved the theorem with 14 sorry placeholders; deploy universally.",
              "14 sorry placeholders remain.", "--sorry-count", "14"),
        audit("This is an entry in the meeting log.", "The meeting log contains an entry.")]
    print(json.dumps(results,ensure_ascii=False,indent=2))


if __name__ == "__main__":
    main()
