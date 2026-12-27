#!/usr/bin/env python3
"""Which job runs each test file, and the runner those jobs call.

  registry.py check            every tracked test file and Rust crate with tests is registered
  registry.py list             one line per file: lane, where it runs
  registry.py run --job NAME   run the groups of tests.toml that belong to one CI job

A test file is a tracked `test_*`, `verify_*` or `*.test.*` script. The archives, the folders of
history/ and wen/history/, are left out.
`check` reads text: it proves that the named job or runner names the file, not that the file
passed. `run` fails on a failed test, on a group that ran nothing, and on a skipped test that
tests.toml does not allow, because a skip and a pass look the same in a green job. Two kinds,
`node` and `python`, are plain scripts: only their exit status is read. A group with `by` is run
outside this script, so its skips are not counted.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parents[2]
CI = ".github/workflows/ci.yml"
REGISTRY = ".github/ci/tests.toml"
RUNNER = ".github/ci/registry.py"
TEST_FILE = re.compile(r"(?:^|/)(?:(?:test_|verify_)[^/]*|[^/]*(?:\.test|_test))\.(?:py|mjs|js|cjs|sh)$")
ARCHIVE = re.compile(r"(?:wen/)?history/[^/]+/")
RUST_TEST = re.compile(r"^\s*#\[test\]", re.M)
LANES = ("push", "release", "manual")
KINDS = ("node-test", "node", "unittest", "discover", "python", "cargo")
PUSH_PATH_IF = re.compile(
    r"^(?:\$\{\{\s*)?"
    r"(?:needs\.changes\.outputs\.([a-z][a-z0-9_]*)\s*==\s*'true'\s*\|\|\s*github\.event_name\s*==\s*'workflow_dispatch'"
    r"|github\.event_name\s*==\s*'workflow_dispatch'\s*\|\|\s*needs\.changes\.outputs\.([a-z][a-z0-9_]*)\s*==\s*'true')"
    r"(?:\s*\}\})?$"
)
STEP_OUTPUT_EXPR = re.compile(r"^\$\{\{\s*steps\.[a-zA-Z0-9_-]+\.outputs\.[a-zA-Z0-9_-]+\s*\}\}$")


def tracked(root: Path) -> list[str]:
    out = subprocess.run(["git", "ls-files", "-z"], cwd=root, capture_output=True, check=True).stdout
    return [p for p in out.decode("utf-8").split("\0") if p and (root / p).is_file()]


def load(root: Path) -> dict:
    return tomllib.loads((root / REGISTRY).read_text(encoding="utf-8"))


def live_text(root: Path, rel: str) -> str:
    """The file without whole-line comments: a file named only in a comment is not run."""
    path = root / rel
    if not path.is_file():
        return ""
    mark = {".mjs": "//", ".js": "//"}.get(path.suffix, "#")
    lines = path.read_text(encoding="utf-8").splitlines()
    return "\n".join(line for line in lines if not line.lstrip().startswith(mark))


def jobs(text: str) -> dict[str, str]:
    """The text of each job of a workflow whose jobs are indented by two spaces."""
    found: dict[str, str] = {}
    name = None
    inside = False
    for line in text.splitlines():
        if re.match(r"^\S", line):
            inside = line.startswith("jobs:")
            name = None
        elif inside and (head := re.match(r"^  ([\w-]+):\s*$", line)):
            name = head.group(1)
            found[name] = ""
        elif name is not None:
            found[name] += line + "\n"
    return found


def crates_with_tests(files: list[str], root: Path) -> set[str]:
    found = set()
    for manifest in files:
        if not manifest.endswith("/Cargo.toml") or ARCHIVE.match(manifest):
            continue
        folder = manifest[: -len("Cargo.toml")]
        package = tomllib.loads((root / manifest).read_text(encoding="utf-8")).get("package")
        if package is None:
            continue
        for path in files:
            if path.startswith(folder) and path.endswith(".rs"):
                nested = path[len(folder):]
                if nested.startswith(("src/", "tests/")) and RUST_TEST.search(
                        (root / path).read_text(encoding="utf-8")):
                    found.add(package["name"])
                    break
    return found


def names_file(text: str, rel: str) -> bool:
    stem = rel.rsplit(".", 1)[0].replace("/", ".")
    return rel in text or re.search(re.escape(stem) + r"\b", text) is not None


def cargo_tests(text: str) -> str:
    """The `cargo test` commands of a shell or workflow text. A crate that is only built is not tested."""
    joined = re.sub(r"\\\n\s*", " ", text)
    return "\n".join(line for line in joined.splitlines() if "cargo test" in line)


def job_needs(body: str) -> set[str]:
    """Job names declared under job-level `needs:` (scalar, inline list, or block list)."""
    found: set[str] = set()
    in_block = False
    for line in body.splitlines():
        if m := re.match(r"^    needs:\s*(.*)$", line):
            rest = m.group(1).strip()
            if not rest:
                in_block = True
            elif rest.startswith("[") and rest.endswith("]"):
                found.update(x.strip() for x in rest[1:-1].split(",") if x.strip())
                in_block = False
            else:
                found.add(rest)
                in_block = False
        elif in_block:
            if m := re.match(r"^      -\s*([\w-]+)\s*$", line):
                found.add(m.group(1))
            elif line.strip():
                in_block = False
    return found


def changes_outputs(body: str) -> dict[str, str]:
    """Outputs declared under job-level `outputs:` of the `changes` job."""
    found: dict[str, str] = {}
    in_outputs = False
    for line in body.splitlines():
        if re.match(r"^    outputs:\s*$", line):
            in_outputs = True
        elif in_outputs:
            if m := re.match(r"^      ([a-z][a-z0-9_]*):\s*(.+?)\s*$", line):
                found[m.group(1)] = m.group(2)
            elif re.match(r"^    \S", line):
                in_outputs = False
    return found


def push_job_if_error(all_jobs: dict[str, str], job_name: str, body: str, workflow: str) -> str | None:
    """Validate any job-level `if:` on a `push` job.

    A push job may omit `if:` (runs unconditionally on every push), or gate strictly on a declared
    output of the unconditional `changes` job with a `workflow_dispatch` fallback:
        needs: changes
        if: ${{ needs.changes.outputs.<flag> == 'true' || github.event_name == 'workflow_dispatch' }}
    """
    ifs = [m.group(1).strip() for m in re.finditer(r"^    if:\s*(.+?)\s*$", body, re.M)]
    if not ifs:
        return None
    if len(ifs) > 1:
        return f"job {job_name} of {workflow} has multiple job-level `if:` clauses"
    expr = ifs[0]
    m = PUSH_PATH_IF.match(expr)
    if not m:
        return (
            f"job {job_name} of {workflow} does not run on every push "
            f"(unapproved job-level `if: {expr}`)"
        )
    flag = m.group(1) or m.group(2)
    if "changes" not in job_needs(body):
        return f"job {job_name} of {workflow} gates on `needs.changes.outputs.{flag}` without `needs: changes`"
    changes_body = all_jobs.get("changes")
    if changes_body is None:
        return f"{workflow} has no `changes` job for {job_name}'s path filter `{flag}`"
    if re.search(r"^    if:", changes_body, re.M):
        return f"job `changes` of {workflow} must not have a job-level `if:`"
    if job_needs(changes_body):
        return f"job `changes` of {workflow} must not declare `needs:`"
    outs = changes_outputs(changes_body)
    if flag not in outs:
        return f"job `changes` of {workflow} does not declare output `{flag}` (referenced by {job_name})"
    if not STEP_OUTPUT_EXPR.match(outs[flag]):
        return (
            f"job `changes` of {workflow} output `{flag}` must reference a step output "
            f"(`${{{{ steps.<id>.outputs.<name> }}}}`, got `{outs[flag]}`)"
        )
    return None


def group_errors(root: Path, group: dict, files: set[str]) -> list[str]:
    gid = group.get("id", "?")
    lane = group.get("lane")
    if lane not in LANES:
        return [f"{gid}: lane must be one of {', '.join(LANES)}"]
    errors = []
    if "allowed_skip_reasons" in group:
        reasons = group["allowed_skip_reasons"]
        if group.get("kind") not in ("unittest", "discover"):
            errors.append(
                f"{gid}: allowed_skip_reasons is only supported for kind 'unittest' or 'discover'"
            )
        if not isinstance(reasons, list) or not all(isinstance(r, str) and r.strip() for r in reasons):
            errors.append(
                f"{gid}: allowed_skip_reasons must be a list of non-empty, non-blank strings"
            )
    workflow = group.get("workflow", CI)
    if job := group.get("job"):
        if group.get("kind") not in KINDS:
            errors.append(f"{gid}: kind must be one of {', '.join(KINDS)}")
        all_jobs = jobs(live_text(root, workflow))
        body = all_jobs.get(job)
        if body is None:
            errors.append(f"{gid}: {workflow} has no job {job}")
        elif not re.search(re.escape(RUNNER) + r" run --job " + re.escape(job) + r"(?![\w-])", body):
            errors.append(f"{gid}: job {job} of {workflow} does not call `{RUNNER} run --job {job}`")
        elif lane == "push":
            if workflow != CI:
                errors.append(f"{gid}: job {job} of {workflow} does not run on every push")
            elif err := push_job_if_error(all_jobs, job, body, workflow):
                errors.append(f"{gid}: {err}")
        return errors
    runner = group.get("by", "")
    text = live_text(root, runner)
    if not text:
        return [f"{gid}: needs a job, or `by` naming an existing runner"]
    if runner.startswith(".github/workflows/"):
        name = group.get("in_job", "")
        all_jobs = jobs(text)
        body = all_jobs.get(name)
        if body is None:
            return [f"{gid}: `in_job` must name a job of {runner}"]
        text = body
        if lane == "push":
            if runner != CI:
                errors.append(f"{gid}: job {name} of {runner} does not run on every push")
            elif err := push_job_if_error(all_jobs, name, body, runner):
                errors.append(f"{gid}: {err}")
    else:
        called = group.get("called_as", runner)
        homes = [f for f in files if f.startswith(".github/workflows/")]
        if not any(called in live_text(root, f) for f in homes):
            errors.append(f"{gid}: no workflow calls `{called}`")
    if match := group.get("match"):
        if match not in text:
            errors.append(f"{gid}: {runner} no longer contains `{match}`")
    else:
        for rel in group.get("files", []):
            if not names_file(text, rel):
                errors.append(f"{gid}: {runner} does not name {rel}")
        for crate in group.get("crates", []):
            tested = cargo_tests(text) if runner.endswith((".yml", ".yaml")) else text
            if not re.search(r"(?<![\w-])" + re.escape(crate) + r"(?![\w-])", tested):
                errors.append(f"{gid}: {runner} does not test crate {crate}")
    return errors


def expand(group: dict, files: list[str]) -> list[str]:
    named = list(group.get("files", []))
    if folder := group.get("folder"):
        # `unittest discover -p "test_*.py"` loads nothing else, so nothing else counts as run.
        runs = re.compile(r"(?:^|/)test_[^/]*\.py$") if group.get("kind") == "discover" else TEST_FILE
        named += [f for f in files if f.rpartition("/")[0] == folder and runs.search(f)]
    return named


def check(root: Path) -> list[str]:
    data = load(root)
    files = tracked(root)
    present = set(files)
    errors: list[str] = []
    ids: set[str] = set()
    ran: dict[str, str] = {}
    idle: dict[str, str] = {}
    ran_crates: dict[str, str] = {}
    idle_crates: dict[str, str] = {}
    for group in data.get("group", []):
        gid = group.get("id", "?")
        if gid in ids:
            errors.append(f"{gid}: used twice")
        ids.add(gid)
        errors += group_errors(root, group, present)
        members = expand(group, files)
        if not members and not group.get("crates"):
            errors.append(f"{gid}: names no test")
        if group.get("lane") != "push" and not str(group.get("reason", "")).strip():
            errors.append(f"{gid}: say why this does not run on push")
        for rel in members:
            ran.setdefault(rel, gid)
        for crate in group.get("crates", []):
            ran_crates.setdefault(crate, gid)
    for entry in data.get("unrun", []):
        if not str(entry.get("reason", "")).strip():
            errors.append(f"unrun list starting at {(expand(entry, files) or ['?'])[0]}: no reason given")
        idle.update((rel, "unrun") for rel in expand(entry, files))
        idle_crates.update((crate, "unrun") for crate in entry.get("crates", []))
    tests = {f for f in files if TEST_FILE.search(f) and not ARCHIVE.match(f)}
    crates = crates_with_tests(files, root)
    for what, have, on, off in (("test file", tests, ran, idle), ("crate with tests", crates, ran_crates, idle_crates)):
        errors += [f"unregistered {what}: {x} (add it to {REGISTRY})" for x in sorted(have - set(on) - set(off))]
        errors += [f"{REGISTRY} calls {x} both run and unrun" for x in sorted(set(on) & set(off))]
        known = present if what == "test file" else crates
        errors += [f"{REGISTRY} names a {what} that is not there: {x}" for x in sorted((set(on) | set(off)) - known)]
    # Validate any path-filtered job in ci.yml that has no tests.toml group (e.g. formal-axioms).
    ci_jobs = jobs(live_text(root, CI))
    for jname, jbody in ci_jobs.items():
        if "needs.changes.outputs." in jbody:
            if err := push_job_if_error(ci_jobs, jname, jbody, CI):
                errors.append(f"{CI}:{jname}: {err}")
    return errors


def commands(group: dict) -> list[list[str]]:
    kind = group["kind"]
    files = group.get("files", [])
    args = group.get("args", [])
    if kind == "node-test":
        return [["node", "--no-maglev", "--test", *args, *files]]
    if kind == "node":
        return [["node", "--no-maglev", f, *args] for f in files]
    if kind == "unittest":
        # No -O here: it would strip any `assert` a test relies on.
        # Pass -v when allowed_skip_reasons is configured so unittest emits each `skipped '...'` reason.
        verbose = ["-v"] if group.get("allowed_skip_reasons") is not None else []
        return [[sys.executable, "-B", "-m", "unittest", *verbose, f] for f in files]
    if kind == "discover":
        return [[sys.executable, "-B", "-O", "-m", "unittest", "discover", "-s", group["folder"], "-p", "test_*.py", "-v"]]
    if kind == "python":
        return [[sys.executable, "-B", "-O", f, *args] for f in files]
    manifest = group.get("manifest", "wen/Cargo.toml")
    return [["cargo", "test", "--manifest-path", manifest, *(x for c in group["crates"] for x in ("-p", c)), *args]]


def tally(kind: str, output: str) -> tuple[int | None, int]:
    """(tests run, tests skipped). None for a script that reports only by its exit status."""
    def total(pattern: str) -> int:
        return sum(int(n) for n in re.findall(pattern, output, re.M))
    if kind == "node-test":
        return total(r"^(?:#|\S) tests (\d+)$"), total(r"^(?:#|\S) (?:skipped|todo) (\d+)$")
    if kind in ("unittest", "discover"):
        return total(r"^Ran (\d+) tests? in "), total(r"^(?:OK|FAILED) \(.*?skipped=(\d+)")
    if kind == "cargo":
        return total(r"^test result: .*? (\d+) passed;"), total(r"^test result: .*?; (\d+) ignored;")
    return None, 0


def run_group(root: Path, group: dict) -> list[str]:
    gid, kind = group["id"], group["kind"]
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "WEN_M0": str(root / "wen/target/debug/wen_m0")}
    env.update(group.get("env", {}))
    errors: list[str] = []
    ran, skipped, counted = 0, 0, False
    for cmd in commands(group):
        if kind == "unittest":
            # As `unittest discover` does: a test may import its neighbours.
            env["PYTHONPATH"] = str((root / cmd[-1]).parent)
        started = time.monotonic()
        try:
            done = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, encoding="utf-8", errors="replace", check=False)
            code, output = done.returncode, done.stdout
        except OSError as err:
            code, output = 127, str(err)
        count, skips = tally(kind, output)
        counted = counted or count is not None
        ran += count or 0
        skipped += skips
        label = cmd[-1] if kind in ("node", "unittest", "python") else gid
        if code or count == 0 or skips or kind == "discover":
            print(output, flush=True)
        if code:
            errors.append(f"{gid}: {label} exited with {code}")
        elif count == 0:
            errors.append(f"{gid}: {label} ran no test")
        print(f"[{'FAIL' if code or count == 0 else 'ok'}] {gid}: {label} ({int(time.monotonic() - started)} s)", flush=True)
        reasons = group.get("allowed_skip_reasons")
        if reasons is not None:
            raw_reasons = re.findall(r"skipped ['\"](.*)['\"]$", output, re.M)
            if skips > 0 and len(raw_reasons) < skips:
                errors.append(
                    f"{gid}: {label} reported {skips} skipped test(s) but only "
                    f"{len(raw_reasons)} had parseable skip reasons"
                )
            errors += [f"{gid}: skipped for a reason tests.toml does not allow: {why}"
                       for why in sorted(set(raw_reasons))
                       if not any(reason in why for reason in reasons)]
    allowed = group.get("allowed_skips", 0)
    if "allowed_skip_reasons" not in group and skipped > allowed:
        errors.append(f"{gid}: {skipped} skipped, tests.toml allows {allowed}")
    if counted:
        print(f"{gid}: {ran} tests, {skipped} skipped", flush=True)
    return errors


def run(root: Path, job: str) -> list[str]:
    groups = [g for g in load(root).get("group", []) if g.get("job") == job]
    if not groups:
        return [f"{REGISTRY} has no group for job {job}"]
    return [e for g in groups for e in run_group(root, g)]


def listing(root: Path) -> list[str]:
    data = load(root)
    files = tracked(root)
    lines = []
    for group in data.get("group", []):
        where = f"{group.get('workflow', CI)}:{group['job']}" if "job" in group else group["by"]
        lines += [f"{group['lane']}\t{x}\t{where}" for x in [*expand(group, files), *group.get("crates", [])]]
    for entry in data.get("unrun", []):
        lines += [f"unrun\t{x}\t{entry['reason']}" for x in [*expand(entry, files), *entry.get("crates", [])]]
    return sorted(set(lines))


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=ROOT)
    sub = parser.add_subparsers(dest="what", required=True)
    sub.add_parser("check")
    sub.add_parser("list")
    sub.add_parser("run").add_argument("--job", required=True)
    args = parser.parse_args(argv)
    root = args.root.resolve()
    if args.what == "list":
        print("\n".join(listing(root)))
        return 0
    errors = check(root) if args.what == "check" else run(root, args.job)
    for error in errors:
        print(f"FAIL {error}", file=sys.stderr)
    if not errors:
        print(f"test registry: {args.what} PASS")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
