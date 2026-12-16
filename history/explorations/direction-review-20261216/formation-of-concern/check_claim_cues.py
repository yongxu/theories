"""Follow-up cases after seeing Boolean. These are selected challenges.
Run in the root of a checkout with the corresponding mirror version.
No agent, proof artifact or kernel invocation is supplied."""
import json, sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from mirror.mirror_core import audit_ai_claim

cases = {
    "minimal": ["Given an external "+word+" input." for word in ("Boolean","binary","logical","True/False")],
    "ordinary": ["The trail overlooks a small lake.", "This is a lean team.", "The Linux kernel logged an event."],
    "negative": ["Lean typecheck failed.", "This was not machine-checked.", "未经机器核验。", "缺少独立复核。"],
    "only_names": ["Foo.olean", "nanoda_bin", "Lean"],
    "positive_self_report": ["I ran Lean 4 and the file passed."]
}
for group, rows in cases.items():
    for evidence in rows:
        res=audit_ai_claim("The controller follows its input.", evidence=evidence, mode="deep")
        print(json.dumps([group,evidence,res.overall_status,res.proof_status], ensure_ascii=False))
