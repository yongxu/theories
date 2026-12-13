"""Locate detached Lean audit logs in the last tree before the November reduction."""
from hashlib import sha256
from pathlib import PurePosixPath
import json
import re

from evidence import dependencies, failed
from replay import L, inline_reports, unique_reports
from sources import ARCHIVE, git, tree


PRIOR = "3d1f6998866ac5b7e38fcefa182626788084a68e"
DEEP = L + "deeper/"


def location(summary):
    """Only these four conventions include a locator for a separate receipt."""
    if isinstance(summary.get("receipt"), str):
        return summary["receipt"]
    for key, base, leaf in (("run_directory", DEEP, "receipt.json"),
                            ("retained_run", DEEP, "verification.json"),
                            ("snapshot", "", "verification.json")):
        if isinstance(summary.get(key), str):
            return base + summary[key] + "/" + leaf


def negative(data):
    return (failed(data) or bool(data.get("failure")) or data.get("clean_audit") is False or
            data.get("all_axiom_dependencies_empty") is False)


def check_summary(summary, receipt):
    if negative(summary) or negative(receipt):
        raise ValueError("Negative status in the summary or receipt")
    if "receipt" not in summary and summary != receipt:
        raise ValueError("Retained verification differs")
    for key, value in summary.items():
        if key == "receipt":
            continue
        full = receipt[key]
        if key == "empty_axiom_audits" and isinstance(value, int) and isinstance(full, list):
            full = len(full)
        if full != value:
            raise ValueError(f"Summary mismatch in {key}")


def candidate(module):
    """A search lead when a receipt has only a module name."""
    prefix = {"GenerativeCore": L, "JointContinuationClassification": L + "universal-ethics/"}
    return prefix.get(module, DEEP) + module + ".lean"


def files(receipt, root):
    """Source path, basis, snapshot, SHA, audit log, log digest, module, shared log."""
    if "snapshot" in receipt and "dependencies" in receipt:
        for mod in receipt["modules"]:
            path = mod["path"]
            yield (path, "path", root + PurePosixPath(path).name, mod["source_sha256"],
                   root + "axioms.txt", None, mod, True)
    elif "run_directory" in receipt:
        modules = receipt.get("modules") or {receipt["module"]: receipt}
        for name, mod in modules.items():
            log = name + ".log" if "modules" in receipt else "compiler.txt"
            yield (candidate(name), "module", root + name + ".lean", mod["source_sha256"],
                   root + log, mod.get("log_sha256"), mod, False)
    elif "artifact_sha256" in receipt:
        for mod in receipt["modules"]:
            name = mod["module"]
            if mod["kernel_checked"] is not True:
                raise ValueError(f"Missing kernel check {name}")
            path = receipt.get("source_paths", {}).get(name)
            if path and path.startswith("deeper/"):
                path = L + path
            yield (path or candidate(name), "path" if path else "module", root + name + ".lean",
                   receipt["source_sha256"][name], root + name + "AxiomAudit.log", None, mod, False)
    else:
        for mod in receipt.get("modules", [receipt]):
            path = mod["source"]
            name = PurePosixPath(path)
            snap = mod.get("snapshot", root + "sources/" + name.name)
            log = mod.get("log", root + name.stem + ".log")
            yield (path, "path", snap, mod.get("sha256", mod.get("source_sha256")),
                   log, mod.get("log_sha256"), mod, False)


def audit_log(receipt, mod, source, log, shared):
    """Keep imported names. A printed dependency list does not establish authorship."""
    if negative(mod):
        raise ValueError("Negative module status")
    reports = inline_reports(source.decode(), log.decode())
    if receipt.get("all_axiom_dependencies_empty") and any(reports.values()):
        raise ValueError("Contradictory empty dependency claim")
    declared = receipt["dependencies"] if shared else mod.get("axiom_audits", dependencies(mod))
    if reports != unique_reports([declared]) or len(reports) != mod.get("expected_audits", len(reports)):
        raise ValueError("Reported names or dependencies disagree")
    if shared:
        return {name: reports[name] for name in mod["declarations"]}
    return reports


def difference(before, after):
    if before == after:
        return "same"
    first, _, body = before.partition(b"\n")
    line, _, rest = after.partition(b"\n")
    if (re.fullmatch(rb"import [A-Za-z.]+", first) and rest == body and
            line.startswith(first + b" -- ") and b"\r" not in line):
        return "first-line-comment"
    return "different"


def detached(old, earlier, get):
    for path, oid in sorted(old.items()):
        if not (path.startswith(DEEP) and path.endswith("verification.json")):
            continue
        summary = json.loads(get(oid))
        target = location(summary)
        if not target:
            continue
        if earlier[path] != oid or target in old:
            raise ValueError(f"Expected an unchanged summary and detached receipt for {path}")
        root = target.rsplit("/", 1)[0] + "/"
        rec = json.loads(get(earlier[target]))
        check_summary(summary, rec)
        hashed = rec.get("artifact_sha256", rec.get("log_sha256", {}))
        if not isinstance(hashed, dict):
            hashed = {}
        for relative, digest in hashed.items():
            if sha256(get(earlier[root + relative])).hexdigest() != digest:
                raise ValueError(f"Artifact mismatch {root + relative}")
        for src, basis, snap, digest, log, log_hash, mod, shared in files(rec, root):
            rev = PRIOR
            if snap in earlier:
                before = get(earlier[snap])
            else:
                # Two bridges recorded a source commit rather than a copy in the run.
                rev, snap = rec["source_commit"]["main"], src
                before = git("show", rev + ":" + src)
            if sha256(before).hexdigest() != digest:
                raise ValueError(f"Snapshot mismatch {rev}:{snap}")
            after = get(old[src])
            data = get(earlier[log])
            computed = sha256(data).hexdigest()
            saved = log_hash or hashed.get(log.removeprefix(root))
            if saved is not None and computed != saved:
                raise ValueError(f"Log mismatch {log}")
            audit = snap
            if shared:
                audit = root + "Audit.lean"
            elif log.endswith("AxiomAudit.log"):
                audit = log.removesuffix(".log") + ".lean"
            request = get(earlier[audit]) if audit != snap else before
            reports = audit_log(rec, mod, request, data, shared)
            yield dict(kind="detached", summary=path, receipt=target, rev=PRIOR, source=src, path_basis=basis,
                       snapshot=snap, snapshot_rev=rev, sha256=digest, archive=ARCHIVE,
                       archive_sha256=sha256(after).hexdigest(), comparison=difference(before, after),
                       log=log, log_sha256=computed, recorded_log_hash=saved is not None,
                       request=audit, request_rev=PRIOR if audit != snap else rev, shared_log=shared,
                       snapshot_basis="run" if rev == PRIOR else "source-commit",
                       compiler=rec.get("lean_version", rec.get("compiler", rec.get("toolchain"))),
                       passed=rec.get("passed", True if rec.get("status") == "passed" else None),
                       kernel_checked=mod.get("kernel_checked"), audits=reports)


def combined_log(summary, data):
    if sha256(data).hexdigest() != summary["output_sha256"]:
        raise ValueError("Combined output mismatch")
    parts = data.split(b"MODULE ")
    if parts[0] or len(parts) != len(summary["modules"]) + 1:
        raise ValueError("Unexpected combined output")
    result = {}
    for item, part in zip(summary["modules"], parts[1:]):
        key, command, output = part.split(b"\n", 2)
        name = item["module"]
        output = output.rstrip(b"\n") + b"\n"
        if (key.decode() != name or not command.startswith(b"COMMAND ") or
                json.loads(command[8:]) != item["command"] or
                sha256(output).hexdigest() != item["compiler_output_sha256"]):
            raise ValueError(f"Combined output disagreement for {name}")
        result[name] = output
    return result


def rows(old, earlier, get):
    copies = {}
    for row in detached(old, earlier, get):
        copies.setdefault(row["sha256"], (row["snapshot_rev"], row["snapshot"]))
        yield row

    # Three remaining summaries reference surviving output, one only by convention.
    # Reuse a byte-identical source *as a copy*, not as evidence of the same run.
    for tail in ("verification.json", "dynamic-symmetry-verification.json",
                 "relational-dynamics-verification.json"):
        path = DEEP + tail
        summary = json.loads(get(old[path]))
        if negative(summary) or earlier[path] != old[path] or location(summary):
            raise ValueError(f"Unexpected retained summary {path}")
        group = DEEP + summary["output"] if "output" in summary else None
        combined = combined_log(summary, get(old[group])) if group else {}
        for mod in summary["modules"]:
            key = mod["module"]
            relative = mod.get("source")
            src = candidate(key)
            if relative and relative != ("../" if key == "GenerativeCore" else "") + key + ".lean":
                raise ValueError(f"Unknown relative module {relative}")
            digest = mod.get("sha256", mod.get("source_sha256"))
            after = get(old[src])
            rev, snap = ARCHIVE, src
            before = after
            if sha256(after).hexdigest() != digest:
                rev, snap = copies[digest]
                before = get(earlier[snap]) if rev == PRIOR else git("show", rev + ":" + snap)
            log = group or DEEP + mod.get("output", "verification/" + key + ".txt")
            data = get(old[log])
            computed = sha256(data).hexdigest()
            if negative(mod) or sha256(before).hexdigest() != digest or mod.get("output_sha256", computed) != computed:
                raise ValueError(f"Retained module check failed for {key}")
            reports = inline_reports(before.decode(), (combined[key] if group else data).decode())
            if (any(reports.values()) or mod.get("axiom_dependencies", mod.get("axioms")) != [] or
                    mod.get("audits", len(reports)) != len(reports) or
                    mod.get("audited_declarations", list(reports)) != list(reports)):
                raise ValueError(f"Retained log discrepancy {key}")
            yield dict(kind="retained", summary=path, receipt=path, rev=ARCHIVE, source=src,
                       path_basis="path" if relative else "module", snapshot=snap, snapshot_rev=rev,
                       sha256=digest, archive=ARCHIVE, archive_sha256=sha256(after).hexdigest(),
                       comparison=difference(before, after), log=log, log_sha256=computed,
                       recorded_log_hash=bool(group or "output_sha256" in mod), compiler=summary["lean_version"],
                       request=snap, request_rev=rev, shared_log=bool(group),
                       snapshot_basis="archive" if rev == ARCHIVE else "cross-run-copy",
                       passed=True if summary.get("status") == "passed" else None,
                       kernel_checked=None, audits=reports)


def search(args, old, get, emit):
    pattern = re.compile(args.pattern, re.I)
    selected = 0
    for row in rows(old, dict(tree(PRIOR)), get):
        matching = [name for name in row["audits"] if pattern.search(name)]
        if not matching and not any(pattern.search(row[k]) for k in ("summary", "source", "sha256")):
            continue
        selected += 1
        if args.json:
            emit(row)
            continue
        print(row["summary"].removeprefix(DEEP), row["source"].removeprefix(L),
              row["comparison"], "basis", row["path_basis"], "copy", row["snapshot_basis"],
              "passed", row["passed"],
              "log hash", "recorded" if row["recorded_log_hash"] else "computed only",
              "printed", len(row["audits"]))
        if args.links:
            refs = (("archive", "summary"), ("rev", "receipt"), ("snapshot_rev", "snapshot"),
                    ("request_rev", "request"), ("rev", "log"))
            for path in dict.fromkeys(f"{row[ref]}:{row[field]}" for ref, field in refs):
                print("  " + path)
            for name in matching:
                print(f"  {name} {row['audits'][name]}")
    if not args.json:
        print(f"{selected} matching module occurrences. Printed names may include imports.")
