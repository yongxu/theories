"""AI-written. Replay the handoff proofs, their axiom audits and their compiled links."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
from tools.research import proof_uses


STUDY = ("OwedSchedule", "OwedResponse", "OwedEpoch", "OwedDispatch",
         "OwedCut", "OwedExamples", "OwedUpgrade", "OwedRealization",
         "OwedAdmission", "OwedCommandBoundary")
CORE = ("Becoming.GuardHorizon", "Becoming.OpenEndedComposition", "Becoming.HeldPossible")


def replay(tree):
    package = ROOT / proof_uses.PACKAGE
    paths = {}
    for name in STUDY:
        paths[name] = tree / (name + ".lean")
        shutil.copyfile(HERE / (name + ".lean"), paths[name])
    for name in CORE:
        paths[name] = package.joinpath(*name.split(".")).with_suffix(".lean")
    sources = {"source_sha256": {name: proof_uses.digest(p.read_bytes()) for name, p in paths.items()}}
    stub = proof_uses.STUB
    (tree / (stub + ".lean")).write_text(proof_uses.stub_text(sources), encoding="utf-8")
    done = subprocess.run([sys.executable, "-B", str(package / "scratch_build.py"), str(tree), *STUDY, stub],
                          cwd=package, capture_output=True, text=True)
    if done.returncode != 0:
        raise ValueError(done.stderr + done.stdout)
    report = json.loads(done.stdout)
    if report["unclean"] or "failed" in report:
        raise ValueError(f"unclean build: {report}")
    checker = proof_uses.checker(ROOT)
    modules = []
    for name in STUDY:
        decls = checker.declarations(paths[name].read_bytes())
        audit = report["audits"][name]
        if (audit["with_axioms"] or audit["declarations"] != len(decls) or
                audit["theorems"] == 0 or audit["theorems"] != sum(d["kind"] == "theorem" for d in decls)):
            raise ValueError(f"declaration or axiom audit failed: {name}: {audit}")
        modules.append({"module": name, "declarations": decls})
    command, _, _ = checker.resolve_lean()
    pin = (package / "lean-toolchain").read_text().strip()
    version = subprocess.check_output([*command, "--version"], cwd=package, text=True)
    if not version.startswith("Lean (version " + pin.rsplit(":v", 1)[-1] + ","):
        raise ValueError(f"expected {pin}, got {version}")
    printed = proof_uses.run_printer(checker, command, tree, sources)
    rows, notes = proof_uses.parse_output(printed, paths)
    if notes:
        raise ValueError(f"proof printer diagnostics: {notes}")
    uses = {row["name"]: row["uses"] for name in STUDY for row in rows[name]}
    required_edges = {
        "OwedResponse.uniform_of_envelopes": ["Becoming.GuardHorizon.uniform_policy_iff_fiber_feasible"],
        "OwedEpoch.reachable_joint_continuation": ["Becoming.OpenEndedComposition.epochChain_viability_kernel_on_K"],
        "OwedEpoch.timely_at_past_due": ["OwedEpoch.owed_or_received_of_reach", "OwedSchedule.start_le_receipt"],
        "OwedDispatch.reachable_dispatch_receipts": ["OwedDispatch.dispatch_prefix", "OwedEpoch.guarded_receipts_of_service"],
        "OwedRealization.dispatch_after_handoff": ["OwedDispatch.dispatch_prefix"],
        "OwedAdmission.guard_and_suffix_obligations": [
            "Becoming.Reach.of_heldMoves", "Becoming.OpenEndedComposition.epochChain_viability_kernel_on_K",
        ],
        "OwedAdmission.realized_handoff": ["OwedAdmission.guard_and_suffix_obligations"],
        "OwedAdmission.erasing_upgrade_rejected": ["OwedRealization.core_upgrade_can_drop_debt"],
        "OwedCommandBoundary.one_run_preserves_floor_but_not_all": ["OwedCommandBoundary.outcomes"],
    }
    for theorem, required in required_edges.items():
        missing = set(required) - set(uses.get(theorem, []))
        if missing:
            raise ValueError(f"missing compiled proof links from {theorem}: {sorted(missing)}")
    build = tree / ".build"
    inputs = {".".join(p.relative_to(build).with_suffix("").parts): proof_uses.digest(p.with_suffix(".lean").read_bytes())
              for p in sorted(build.rglob("*.olean")) if p.stem != stub}
    return {"status": "passed", "toolchain": pin, "source_sha256": inputs,
            "audits": {m: report["audits"][m] for m in STUDY},
            "modules": modules, "direct_proof_uses": uses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="owed-handoff-") as directory:
        result = replay(Path(directory))
    receipt = HERE / "verification.json"
    if args.write_receipt:
        proof_uses.replace_bytes(receipt, (json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode())
    elif result != json.loads(receipt.read_bytes()):
        raise ValueError("recompiled proof terms, inputs or audits differ from verification.json")
    audits = result["audits"].values()
    print(f"Verified {sum(a['theorems'] for a in audits)} theorems in {len(STUDY)} study modules; "
          f"all {sum(a['declarations'] for a in audits)} audited declarations have empty axiom reports.")


if __name__ == "__main__":
    main()
