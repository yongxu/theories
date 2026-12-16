#!/usr/bin/env python3
"""Replay selected originals from the pinned archive in an empty temporary folder."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

from evidence import audit_lists, failed, printed_dependencies
from sources import ARCHIVE, git, objects, tree


BASE = "experiments/integrated-correction/general-framework/generative-basis/"
L = BASE + "lean/"
N = BASE + "noninstrumental-concern/"
I = L + "inquiry-root/"
E = L + "universal-ethics/"
U = E + "generative-capacity/"
F = BASE + "mathematical-abstraction/acquisition/feedback/"
P = "experiments/shared-renewal-capability/regulation/retention/formation/"
D = P + "learning-interface/recording/continuing-dependency/"
FORMATION = P + "formal/FormedSelection.lean"
FORMATION_COPY = L + "history/connected/pretraining/sources/FormedSelection.lean"
APP = BASE + "mathematical-abstraction/acquisition/applicability/formal/"
APP_DATA = APP.removesuffix("formal/") + "results.json"
APP_REV = "c7fca166a4308f646a05ad6b95838b572edcce2e"
APP_RUN = APP + "runs/20261006T090706Z-1791277626988980000/"
PHASE_REV = "2aeecaeddbc14517e3f938d4f0621dc532a5511d"
PHASE = I + "sufficiency/phase-period-verification.json"
PORT_REV = "e40ae55936418816616ee75ee46aebbc6ab8b2d7"
PORT = I + "sufficiency/port-direct-renewal-verification.json"
STOCK = I + "sufficiency/stock-derivation-verification.json"
READINGS = [I + "model-revision-verification.json", U + "goal-revision-verification.json",
            U + "wisdom-goal-grounds-verification.json"]
CORE = L + "GenerativeCore.lean"
VERSION = "4.30.0-rc2"
PASSING = ("f8e292233f62734fa3212d3311b035f90084d424:"
           "docs/design/direction-review/correction-dynamics/Passing.lean")
LOCAL = "e334d53598fd46b4b08a7eecbe070912b2148426:formal/Dao/Core/LocalDependence.lean"
MODULES = {
    "earlier": [FORMATION_COPY],
    "origins": ["UnificationFrontiers.MetabolicHistoricityAndRenewal",
                "EndogenousOrderEscape.OpenMirrorGovernanceMechanics",
                "OpenCarrierIdentity.IdentityPhaseBoundary", "VariationWarrant",
                "Becoming.Arising", "Becoming.RenewalBound", "Becoming.HeldPossible"],
    "deeper": ["VariationWarrant", "ReturnConditions", "RelationalContinuation",
               "DependenceWarrant", "FormationSymmetry", "OperationRoles",
               "ExplanatoryInquiry", "ExplanatorySupportChanges", "ExplanatoryCrossBranch",
               "ExplanatoryBranchingWitnesses", "ExplanatoryInfiniteBranches",
               "ExplanatoryCardinalityWall", "ExplanatoryComposition",
               "ExplanatoryDeterminism", "ExplanatoryMinimalModels", "DeductiveNecessity",
               "EnactedFoundation", "ExplanationDischarge", "MutualGrounding"],
    "formation": [CORE, L + "NewPossibilities.lean", U + "FormativeCapacity.lean",
                  U + "FormationRoutes.lean", U + "ReconfigurableRoutes.lean"],
    "choice": [CORE, FORMATION, N + "AcquiredPurposeCriterion.lean",
               N + "AcquiredActivityScope.lean", N + "AcquiredInitiationConstraint.lean"],
    "relations": [CORE, E + "OrganizationalRuleInheritance.lean",
                  E + "JointPracticeContinuation.lean", L + "NondualCore.lean",
                  N + "NondualFormation.lean"],
    "feedback": [CORE, F + "remaining-dependency/formal/RemainingDependency.lean",
                 F + "calibration-revision/formal/CalibrationRevision.lean"],
    "words": [I + "KnowledgeCorrespondence.lean", I + "CompositionalAcquisition.lean",
              I + "CompositionalFormation.lean", I + "CompositionalTransmission.lean",
              I + "AcquiredSegmentation.lean", I + "AcquiredBinding.lean",
              U + "NormativeActivity.lean", U + "StandardsBridge.lean", U + "FormedGrounds.lean",
              I + "SelectiveRevision.lean", I + "SourceReliance.lean", I + "RetrospectiveBinding.lean"],
}
ROOTS = [L + part for part in ("", "becoming/", "bipolar-open-tower/",
          "unification-frontiers/", "endogenous-order-escape/", "open-carrier-identity/", "deeper/")]


def ordered(groups, read):
    """Follow single-module imports in the named historical packages only."""
    files = {}

    def visit(name):
        rel = name.replace(".", "/") + ".lean"
        if rel in files or name in {"Std", "Init"}:
            return
        for root in ([I] if name == "KnowledgeCorrespondence" else ROOTS):
            try:
                text = read(root + rel).decode()
            except KeyError:
                continue
            for dep in re.findall(r"^(?:public )?import +([\w.]+) *(?:--.*)?$", text, re.M):
                visit(dep)
            files[rel] = root + rel
            return
        raise KeyError(name)

    for group in groups:
        for source in MODULES[group]:
            if group == "earlier":
                files["earlier/FormedSelection.lean"] = source
            elif group in ("origins", "deeper"):
                visit(source)
            else:
                files[Path(source).name] = source
    return files


def run(cmd, work, env=None):
    result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        sys.stderr.write(result.stdout)
        result.check_returncode()
    return result.stdout


def compare_files(groups, work, cmd, env):
    """Check individual names, not just the total number of axiom reports."""
    checks = []
    if "choice" in groups:
        checks.append(("SelectionCheck.lean", "Recovery", 4))
    if "readings" in groups:
        checks.append(("PortCheck.lean", "Recovery.PortCheck", 11))
    if "origins" in groups:
        checks.extend([("Passing.lean", "Correction.Passing", 6),
                       ("OriginCheck.lean", "Recovery", 5), ("Retirement.lean", "", 10),
                       ("Counting.lean", "Recovery", 11)])
    if "deeper" in groups:
        checks.extend([("LocalDependence.lean", "", 0),
                       ("PreparedCheck.lean", "Recovery.PreparedCheck", 9),
                       ("UseCheck.lean", "Recovery.UseCheck", 17)])
    pinned = {"Passing.lean": PASSING, "LocalDependence.lean": LOCAL}
    for name, namespace, n in checks:
        test = work / name
        if name in pinned:
            test.write_bytes(git("show", pinned[name]))
            print(name, "source", pinned[name], flush=True)
        else:
            shutil.copyfile(Path(__file__).with_name(name), test)
        print("Comparison", name, sha256(test.read_bytes()).hexdigest(), flush=True)
        report = run([*cmd, "-o", test.with_suffix(".olean").name, name], work, env)
        print(report, end="")
        names = re.findall(r"^#print axioms (\S+)$", test.read_text(), re.M)
        if namespace:
            names = [v if "." in v else namespace + "." + v for v in names]
        if len(set(names)) != n or len(names) != n:
            raise ValueError(f"Unexpected axiom report for {name}")
        expected = {v: ["propext"] if name == "SelectionCheck.lean" else [] for v in names}
        if name == "UseCheck.lean":
            expected[namespace + ".alwaysReady"] = ["propext", "Quot.sound"]
            expected[namespace + ".actionIffSeparation"] = ["propext", "Classical.choice", "Quot.sound"]
        if name == "PortCheck.lean":
            for decl in ("clock_forward", "clock_trace", "exhausted_cost", "reached_stop"):
                expected[namespace + "." + decl] = ["propext", "Quot.sound"]
        check_reports(report, expected)


def inline_reports(source, output):
    """A short #print name may expand to a full name or refer to an import."""
    requested = re.findall(r"^#print axioms (\S+)", source, re.M)
    reports = printed_dependencies(output)
    if len(requested) != len(reports) or not all(
            name == short or name.endswith("." + short) for short, name in zip(requested, reports)):
        raise ValueError("Printed axiom reports do not match the requests in this source")
    return reports


def lean(groups, read, work):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(work),
               ELAN_TOOLCHAIN="leanprover/lean4:v" + VERSION)
    version = run(["lean", "--version"], work, env).strip()
    if f"(version {VERSION}," not in version:
        raise ValueError(f"Unexpected compiler {version}")
    print(version, flush=True)
    cmd = ["lean", "-j1", "-DwarningAsError=true"]
    deeper = ordered(["deeper"], read) if "deeper" in groups else {}
    inline = []
    for rel, path in ordered(groups, read).items():
        file = work / rel
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(read(path))
        output = run([*cmd, "-o", str(Path(rel).with_suffix(".olean")), rel], work, env)
        if "sorryAx" in output or "warning:" in output:
            raise ValueError(f"Check {path}\n{output}")
        if rel in deeper:
            inline.append(inline_reports(file.read_text(), output))
        if path in (FORMATION, FORMATION_COPY):
            print("Lean source", path, sha256(file.read_bytes()).hexdigest())
            for line in output.splitlines():
                if "paid_formation_to_copy'" in line:
                    print(line)
        print("checked", rel, flush=True)
    if deeper:
        reports = unique_reports(inline)
        counts = len(inline), len(reports), sum(not deps for deps in reports.values())
        if counts != (44, 702, 497):
            raise ValueError(f"Unexpected deeper report counts {counts}")
        print("deeper modules, distinct printed names, empty dependencies:", *counts)
    compare_files(groups, work, cmd, env)


def cases(read, work):
    """The frozen Python histories pinned an earlier copy of FormedSelection."""
    def put(path, source=None):
        dest = work / path
        if not dest.resolve().is_relative_to(work):
            raise ValueError(path)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(read(source or path))
        return dest

    put("AGENTS.md")  # Old checkers locate the project root by this marker.
    print("Python receipt source", FORMATION_COPY, sha256(read(FORMATION_COPY)).hexdigest())
    for group in ("criterion", "scope", "initiation"):
        saved = put(D + group + "-results.json")
        original = saved.read_bytes()
        result = json.loads(original)
        for path, expected in result["source_hashes"].items():
            file = put(path, FORMATION_COPY if path == FORMATION else path)
            if sha256(file.read_bytes()).hexdigest() != expected:
                raise ValueError(f"Source changed {path}")
        saved.unlink()  # Temporary copy only. A generator that emits nothing must fail.
        for name in (group + ".py", group + "_independent_check.py"):
            put(D + name)
            run([sys.executable, "-I", "-B", name], work / D)
        if original != saved.read_bytes():
            raise ValueError(f"Regenerated {group} differs from the saved result")
        print(group, len(result["cases"]), "cases, independent check and byte match", flush=True)


def reading_sources(read):
    """Read the contact, evidence and goal packages in their own build order."""
    raw = read(PHASE)
    if git("show", PHASE_REV + ":" + PHASE) != raw:
        raise ValueError(PHASE)
    receipt = json.loads(raw)
    if failed(receipt):
        raise ValueError(PHASE)
    phase = receipt["lean"]
    sources, expected = {}, {}
    if (phase["status"], phase["audits"], phase["empty_audits"]) != ("passed", 43, 43):
        raise ValueError(PHASE)
    for mod in phase["modules"]:
        name = mod["module"]
        data = git("show", PHASE_REV + ":" + mod["source"])
        if sha256(data).hexdigest() != mod["source_sha256"] or not mod["clean"] or mod["exit_code"]:
            raise ValueError(name)
        sources[name] = data
        if name in ("PhasePeriodSelection", "FormedContactCycle"):
            expected.update({n: [] for n in re.findall(r"^#print axioms (\S+)$", data.decode(), re.M)})
    if len(expected) != phase["audits"]:
        raise ValueError("Incomplete phase/contact name list")
    for path in READINGS:
        proof = json.loads(read(path))
        if failed(proof) or proof["status"] != "passed" or not proof["source_unchanged_during_check"]:
            raise ValueError(path)
        for mod in proof["modules"]:
            name = mod["module"]
            base = I if name in ("KnowledgeCorrespondence", "SelectiveRevision",
                                 "SourceReliance", "ModelRevision") else U
            data = read(base + name + ".lean")
            if (failed(mod) or sha256(data).hexdigest() != proof["source_sha256"][name]
                    or sources.setdefault(name, data) != data or not mod["kernel_checked"]):
                raise ValueError(name)
            for decl, deps in mod["axiom_dependencies"].items():
                if expected.setdefault(decl, deps) != deps:
                    raise ValueError(decl)
    return sources, expected


def port_sources(read, sources):
    """Recover two original import closures, retaining the owners' printed names."""
    reports = {}
    for path, rev in [(PORT, PORT_REV), (STOCK, PHASE_REV)]:
        raw = read(path)
        if git("show", rev + ":" + path) != raw:
            raise ValueError(path)
        proof = json.loads(raw)
        if failed(proof):
            raise ValueError(path)
        if path == STOCK:
            proof = proof["lean"]
            if proof["audits"] != proof["empty_audits"] or proof["nonempty"]:
                raise ValueError(path)
        if proof["status"] != "passed":
            raise ValueError(path)
        count = 0
        for mod in proof["modules"]:
            name = mod["module"]
            data = git("show", rev + ":" + mod["source"])
            if (failed(mod) or sha256(data).hexdigest() != mod["source_sha256"] or not mod["clean"]
                    or mod["exit_code"] or sources.setdefault(name, data) != data):
                raise ValueError(name)
            if path == STOCK:
                if name not in ("RecoveryQuantum", "FormationDraw", "StartingStock"):
                    continue
                names = re.findall(r"^#print axioms (\S+)$", data.decode(), re.M)
                reported = {n: [] for n in names}
            else:
                # A few original #print directives use short names inside a namespace.
                names = re.findall(r"^'([^']+)'", mod["compiler_output"], re.M)
                reported = {n: mod["nonempty_audits"].get(n, []) for n in names}
                if (len(reported) != mod["audits"] or
                        not set(mod["nonempty_audits"]) <= reported.keys()):
                    raise ValueError(name)
                check_reports(mod["compiler_output"], reported)
            if reports.setdefault(name, reported) != reported:
                raise ValueError(f"Conflicting reports for {name}")
            count += len(reported)
        if count != (proof["audits"] if path == STOCK else proof["total_audits"]):
            raise ValueError(f"Incomplete reports for {path}")
    return reports


def check_reports(output, expected):
    found = printed_dependencies(output)
    for name in sorted(set(found) | set(expected)):
        if name not in expected or found.get(name) != sorted(expected[name]):
            raise ValueError((name, expected.get(name), found.get(name)))


def readings(read, work):
    """Recompile the six receipts' exact sources and compare each named report."""
    sources, expected = reading_sources(read)
    audit = "".join(f"import {m}\n" for m in sources)
    reports = port_sources(read, sources)
    audit += "".join(f"#print axioms {n}\n" for n in expected)
    cmd, env = compile_audits("Readings", work, sources, reports, audit, expected)
    compare_files(["readings"], work, cmd, env)


def recipe_sources(read):
    """Use the saved build inputs. Later files at the same paths can differ."""
    sources, reports = {}, {}
    for group in ("remaining-dependency", "calibration-revision", "recipe-grounding"):
        proof = json.loads(read(F + group + "/formal/verification.json"))
        if failed(proof) or proof["status"] != "passed" or not proof["source_hashes_stable"]:
            raise ValueError(group)
        fixture = proof["generated_fixture"]
        snapshots = str(Path(fixture).parent / "snapshots") + "/"
        inputs = {fixture: proof["generated_fixture_sha256"]}
        inputs.update({snapshots + path: digest for path, digest in proof["source_hashes"].items()})
        checked = {}
        for path, digest in inputs.items():
            data = read(path)
            if sha256(data).hexdigest() != digest:
                raise ValueError(path)
            if path.endswith(".lean"):
                checked[Path(path).stem, digest] = data
        count = 0
        for mod in proof["modules"]:
            name = mod["module"]
            data = checked[name, mod["source_sha256"]]
            audits = audit_lists(mod)
            if (failed(mod) or not audits or len(audits) != mod["audit_count"]
                    or sources.setdefault(name, data) != data or reports.setdefault(name, audits) != audits):
                raise ValueError(name)
            count += len(audits)
        if (count != proof["total_audit_count"] or
                len(reports[Path(fixture).stem]) != proof["saved_correspondence_theorem_count"]):
            raise ValueError(group)
    return sources, reports


def unique_reports(rows):
    merged = {}
    for group in rows:
        for name, deps in group.items():
            if set(deps) - {"propext", "Quot.sound", "Classical.choice"}:
                raise ValueError(f"Unexpected dependencies for {name}: {deps}")
            if merged.setdefault(name, sorted(deps)) != sorted(deps):
                raise ValueError(f"Conflicting dependencies for {name}")
    return merged


def compile_audits(label, work, sources, reports, audit="", expected=None):
    work.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(work),
               ELAN_TOOLCHAIN="leanprover/lean4:v4.29.1")
    version = run(["lean", "--version"], work, env).strip()
    if "(version 4.29.1," not in version:
        raise ValueError(f"Unexpected compiler {version}")
    print(version, flush=True)
    if not reports.keys() <= sources.keys() or bool(audit) != bool(expected):
        raise ValueError("Missing inputs for named checks")
    merged = unique_reports([*reports.values(), expected or {}])
    cmd = ["lean", "-j1", "-DwarningAsError=true"]
    for name, data in sources.items():
        print(label, name, flush=True)
        (work / (name + ".lean")).write_bytes(data)
        output = run([*cmd, "-o", name + ".olean", name + ".lean"], work, env)
        if name in reports:
            check_reports(output, reports[name])
    if audit:
        (work / "ReadingsAudit.lean").write_text(audit)
        check_reports(run([*cmd, "ReadingsAudit.lean"], work, env), expected)
    print(label, len(sources), "modules,", len(merged), "named reports matched,",
          sum(not ds for ds in merged.values()), "without axioms")
    return cmd, env


def deliveries(case):
    """Read amounts before the receipt operation, even if the receipt was missing."""
    amounts, pending = [], 0
    for event in case["account_events"]:
        if event["kind"] == "actual_arrival":
            pending += event["amount"]
        if event["kind"] == "arrival_receipt":
            amounts.append(pending)
            pending = 0
    if (pending or len(amounts) != case["result"]["actual_attempts"]
            or str(sum(amounts)) != case["result"]["income"]):
        raise ValueError("The transfer events and final account disagree")
    return tuple(amounts)


def transfer_bits(case):
    """AcquiredContact.recordBit, here read by the reviewer at the two saved points."""
    before, bits = None, []
    for event in case["trace"]:
        if event["event"] == "route_opened":
            before = event["state"]["physical"]["transferred"]
        if event["event"] == "charge" and event["details"]["kind"] == "arrival_receipt":
            after = event["state"]["physical"]["transferred"]
            if before is None or after - before not in (0, 10):
                raise ValueError("The 0-or-10 premise of record_reads_arrival is not met")
            bits.append(before < after)
            before = None
        if event["event"] == "route_closed":
            before = None
    return bits


def arrival_readings(cases):
    """Check the right side of Modal.exactSummary_iff_fibers on these rows only."""
    ordinary, end, first = {}, {}, {}
    for case in cases:
        visible = json.dumps(case["native_trace"], sort_keys=True)
        report = json.dumps(case["result"], sort_keys=True)
        received = deliveries(case)
        # An extra observation by us, absent from the controller's native trace.
        bits = transfer_bits(case)
        if tuple(10 * int(bit) for bit in bits) != received:
            raise ValueError("The physical transfer and account histories disagree")
        early = bits[0] if bits else False
        ordinary.setdefault(visible, set()).add(received)
        end.setdefault((visible, report), set()).add(received)
        first.setdefault((visible, early), set()).add(received)
    return [(len(groups), sum(len(values) > 1 for values in groups.values()))
            for groups in (ordinary, end, first)]


def applicability(read, work):
    """Reuse the original 65-history projection and independent Lean comparisons."""
    work.mkdir()
    raw = read(APP_RUN + "receipt.json")
    if raw != git("show", APP_REV + ":" + APP_RUN + "receipt.json"):
        raise ValueError("The historical receipt differs")
    saved = json.loads(raw)
    (work / "AGENTS.md").write_bytes(read("AGENTS.md"))
    for path, digest in saved["source_hashes"].items():
        dest = work / path
        if not dest.resolve().is_relative_to(work):
            raise ValueError(path)
        data = git("show", APP_REV + ":" + path)
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Historical source mismatch {path}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    # Resolve the local path to the very same binary the old checker pins.
    # Leave the original Python file and all its checks intact.
    env = dict(os.environ, LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN="leanprover/lean4:v4.29.1")
    compiler = run(["elan", "which", "lean"], work, env).strip()
    if sha256(Path(compiler).read_bytes()).hexdigest() != saved["compiler"]["sha256"]:
        raise ValueError("The archived checker requires its exact Lean 4.29.1 executable")
    bootstrap = """
import importlib.util, pathlib, sys
spec = importlib.util.spec_from_file_location('correspondence', sys.argv[1])
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
checker.COMPILER = pathlib.Path(sys.argv[2])
checker.main()
"""
    run([sys.executable, "-I", "-B", "-c", bootstrap, APP + "check_correspondence.py", compiler],
        work, env)
    receipt, = (work / APP / "runs").glob("*/receipt.json")
    new = json.loads(receipt.read_bytes())
    for key in ("source_hashes", "declaration_audit", "totals", "finite_histories"):
        if new[key] != saved[key]:
            raise ValueError(f"Unexpected correspondence result {key}")
    projection = receipt.with_name("projection.json").read_bytes()
    if (not new["accepted"] or not saved["accepted"] or projection != read(APP_RUN + "projection.json")
            or sha256(projection).hexdigest() != saved["projection"]["sha256"]):
        raise ValueError("The correspondence projection differs")
    for a, b in zip(new["builds"], saved["builds"], strict=True):
        for key in ("module", "source_sha256", "axioms_by_declaration", "passed", "audit_complete"):
            if a[key] != b[key]:
                raise ValueError(f"Unexpected build result {a['module']} {key}")
    print("Applicability", new["finite_histories"], "histories,", len(new["builds"]), "modules,",
          new["declaration_audit"]["declared"], "declarations, projection and audits match")
    data = json.loads((work / APP_DATA).read_bytes())
    readings = arrival_readings([*data["grid"], *data["cases"].values()])
    if readings != [(16, 6), (24, 2), (22, 0)]:
        raise ValueError(f"Unexpected transfer histories {readings}")
    print("Observation classes and ambiguous classes (native, +result, +first transfer)", readings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", choices=[*MODULES, "cases", "applicability", "readings", "recipes"],
                        nargs="+")
    groups = parser.parse_args().groups
    old = dict(tree(ARCHIVE))
    with objects() as get, tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()

        def read(path):
            return get(old[path])

        if "cases" in groups:
            cases(read, work)
        if "applicability" in groups:
            applicability(read, work / "applicability")
        if "readings" in groups:
            readings(read, work / "readings")
        if "recipes" in groups:
            compile_audits("Recipes", work / "recipes", *recipe_sources(read))
        if selected := [g for g in groups if g in MODULES]:
            lean(selected, read, work)


if __name__ == "__main__":
    main()
