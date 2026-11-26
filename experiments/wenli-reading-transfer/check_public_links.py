#!/usr/bin/env python3
"""Replay the public-map links with the repository's Lean checker and proof printer. AI-written."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
from tools.research import proof_uses

EXPERIMENT = ("PresentationResponse", "WholeReading", "OverlappingReadings")
CORE = ("Becoming.CommonResponse", "Becoming.GrammarLaws", "Becoming.Presentations", "Becoming.Wholes")
P = "Becoming.PresentationResponse."
W = "Becoming.WholeReading."
O = "Becoming.OverlappingReadings."

# The direct uses asserted in the study's account. A proof refactor can change this
# evidence even when all statements still hold. The printer reads compiled terms.
LINKS = {
    P + "translated_questions_share_common_response": [P + "extending_questions_preserves_common_response"],
    P + "extending_questions_preserves_common_response": ["Becoming.«共应之细»"],
    P + "synonymous_questions_share_common_response": [P + "translated_questions_share_common_response"],
    P + "refinement_iff_preserves_feasible_responses": ["Becoming.«映应共应当且仅当同读同应»"],
    P + "second_question_changes_available_response": ["Becoming.Presentations.first_summary_cannot_answer_both"],
    P + "exact_reduced_common_response": ["Becoming.Presentations.reduced_presentations_same_kernel"],
    "Becoming.Presentations.reduced_presentations_same_kernel": ["Becoming.Presentations.reduced_exact_kernel"],
    W + "common_answer_iff": ["Becoming.«共应当且仅当所闭之承遍»"],
    W + "grade_answers_intact": [W + "common_answer_iff", "Becoming.Web.Grade.eq_length_iff"],
    W + "OnSiteProbe.storage_changes_answerability": [W + "common_answer_iff"],
    W + "rafters_distinguish_readings": [W + "grade_answers_intact", "Becoming.Rafters.taken"],
    W + "RafterCounts.standing_grade": ["Becoming.Rafters.taken"],
    W + "RafterCounts.standing_and_missing_share_response": [
        W + "rafters_distinguish_readings", P + "exact_reduced_common_response"],
    O + "shared_iff_union": ["Becoming.«共应之细»"],
    O + "shared_response_iff_paths": [O + "shared_iff_union", "Becoming.«共应当且仅当所闭之承遍»",
                                     "Becoming.«所闭当且仅当有迭»"],
    O + "Grid.separately_feasible": ["Becoming.«依读而应则共应»"],
    O + "Grid.two_steps": [],
    O + "Grid.no_shared_response": [O + "shared_response_iff_paths", O + "Grid.two_steps"],
    O + "Grid.publishing_comparison_restores_shared": [O + "Grid.separately_feasible", "Becoming.«共应之细»"],
}


def replay(tree, *, experiment=EXPERIMENT, core=CORE, links=LINKS, local_imports=()):
    """Audit the study modules and print named uses, including those in local imports."""
    package = ROOT / proof_uses.PACKAGE
    selected = {}
    for module in (*experiment, *local_imports):
        filename = module + ".lean"
        selected[module] = tree / filename
        shutil.copyfile(HERE / filename, selected[module])
    for module in core:
        selected[module] = package.joinpath(*module.split(".")).with_suffix(".lean")
    sources = {"source_sha256": {name: proof_uses.digest(path.read_bytes())
                                 for name, path in selected.items()}}
    stub = proof_uses.STUB
    (tree / (stub + ".lean")).write_text(proof_uses.stub_text(sources), encoding="utf-8")

    done = subprocess.run([sys.executable, "-B", str(package / "scratch_build.py"),
                           str(tree), *experiment, stub], capture_output=True, text=True)
    if done.returncode:
        raise ValueError(done.stderr + done.stdout)
    report = json.loads(done.stdout)
    if report["unclean"] or "failed" in report:
        raise ValueError(f"Scratch build did not pass cleanly: {report}")

    checker = proof_uses.checker(ROOT)
    audited_modules = []
    for module in experiment:
        declarations = checker.declarations(selected[module].read_bytes())
        audited_modules.append({"module": module, "declarations": declarations})
        names = {d["name"] for d in declarations if d["kind"] == "theorem"}
        audit = report["audits"][module]
        if (not names or audit["with_axioms"] or
                audit["declarations"] != len(declarations) or audit["theorems"] != len(names)):
            raise ValueError(f"Check the theorem list and axiom report for {module}: {audit}")
        print(f"{module}: {len(names)} theorems; {len(declarations)} declarations with empty axiom reports")

    command, _, _ = checker.resolve_lean()
    version = subprocess.check_output(command + ["--version"], cwd=package, text=True)
    pin = (package / "lean-toolchain").read_text().strip()
    if not version.startswith(f"Lean (version {pin.rsplit(':v', 1)[-1]},"):
        raise ValueError(f"Expected {pin}, received {version.strip()}")
    output = proof_uses.run_printer(checker, command, tree, sources)
    rows, notes = proof_uses.parse_output(output, selected)
    if notes:
        raise ValueError(f"Unexpected proof printer diagnostics: {notes}")
    uses = {row["name"]: row["uses"] for group in rows.values() for row in group}
    for consumer, producers in links.items():
        if consumer not in uses:
            raise ValueError(f"Proof printer did not find {consumer}")
        for producer in producers:
            if producer not in uses.get(consumer, ()):
                raise ValueError(f"Direct proof use missing: {consumer} -> {producer}")
            print(f"{consumer} -> {producer}")
    print(f"Verified {sum(map(len, links.values()))} direct proof uses.")
    # scratch_build has copied the exact inputs beside their compiled outputs.
    build = tree / ".build"
    compiled = sorted(path for path in build.rglob("*.olean") if path.stem != stub)
    return {
        "status": "passed",
        "scope": "Authored study declarations and selected direct uses in their compiled proof terms.",
        "toolchain": pin,
        "source_sha256": {".".join(path.relative_to(build).with_suffix("").parts):
                          proof_uses.digest(path.with_suffix(".lean").read_bytes()) for path in compiled},
        "audits": {module: report["audits"][module] for module in experiment},
        "modules": audited_modules,
        "direct_proof_uses": links,
    }


def check_inventory():
    """Check the coded replies against every pair of inspections in the wording probe."""
    probe = json.loads((HERE / "rafter-probe.json").read_text(encoding="utf-8"))
    key = probe["scoring"]
    left = key["values"]["originals_remaining"]
    any_left = [n > 0 for n in left]
    all_left = [n == 3 for n in left]
    readings = {"A": any_left, "B": key["values"]["total_installed"], "C": [3 - n for n in left]}
    for clerk, values in readings.items():
        if len(values) != len(key["states"]):
            raise ValueError(f"Missing inspection for {clerk}")
        for q, truth in enumerate((any_left, all_left)):
            conflicts = {(i + 1, j + 1) for i, j in combinations(range(len(truth)), 2)
                         if values[i] == values[j] and truth[i] != truth[j]}
            if key["expected"][clerk][q] != (not conflicts):
                raise ValueError(f"Frozen key disagrees with inventory for {clerk}, question {q + 1}")
            for language in ("zh", "en"):
                answer = probe["readings"][language]["answers"][clerk][q]
                if (conflicts and (answer is None or tuple(sorted(answer)) not in conflicts)
                        or not conflicts and answer is not None):
                    raise ValueError(f"Reader discrepancy in {language} for {clerk}, question {q + 1}")
    print("Four-inspection inventory: both coded replies agree on all six cells; each negative has a valid pair.")


def run_study(description, receipt, *, check_cases=None, **replay_options):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--write-receipt", action="store_true", help="refresh the source-bound formal receipt")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="public-map-links-") as scratch:
            result = replay(Path(scratch), **replay_options)
        if args.write_receipt:
            payload = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
            proof_uses.replace_bytes(receipt, payload.encode("utf-8"))
        elif result != json.loads(receipt.read_text(encoding="utf-8")):
            raise ValueError("Formal result differs from the recorded receipt. Inspect the changed inputs and proof uses.")
        if check_cases is not None:
            check_cases()
    except (OSError, ValueError, KeyError, proof_uses.Refused) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    run_study(__doc__, HERE / "public-links-verification.json", check_cases=check_inventory)
