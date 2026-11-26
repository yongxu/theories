"""AI-written runner for the local two-process handoff experiment."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import asdict, dataclass
from itertools import product
import json
import os
from pathlib import Path
from select import select
import subprocess
import sys
import tempfile
from time import monotonic

from workloads import FAMILIES, jobs


ROOT = Path(__file__).resolve().parent
ROUTES = ("a", "b", "both")
RECEIPTS = ("a", "b", "unknown")
POLICY_ARMS = ("lean", "drain", "overlap", "native")
PATH_ARMS = tuple(f"{op}-{route}" for op in ("direct", "inspect") for route in ROUTES)
TIMEOUT = 30


@dataclass(frozen=True)
class Case:
    backend: str
    family: str
    world: str
    repair: str
    grant_b: bool
    budget: int
    variant: str
    arm: str


def cases(backend, arms):
    for engine in FAMILIES if backend == "all" else (backend,):
        for fields in product(FAMILIES[engine], ("a", "b"), ("preserve", "spend"),
                              (False, True), (2, 3), ("standard", "rename", "substitute", "omit_b"),
                              POLICY_ARMS if arms == "policies" else PATH_ARMS):
            yield Case(engine, *fields)


def require(test, message):
    if not test:
        raise ValueError(message)


def strict_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"duplicate JSON field {key!r}")
            result[key] = value
        return result

    def reject_constant(value):
        raise ValueError(f"unexpected JSON constant {value}")

    return json.loads(data, object_pairs_hook=unique, parse_constant=reject_constant)


def fields(obj, keys):
    require(type(obj) is dict and set(obj) == set(keys), f"expected fields {keys}, got {obj!r}")


def natural(x):
    return type(x) is int and x >= 0


def stop(route):
    return {"stop": route}


def validate_policy(tree):
    if type(tree) is dict and set(tree) == {"stop"}:
        require(tree["stop"] in ROUTES, "invalid stop remedy")
        return
    fields(tree, ("probe", "branches"))
    require(tree["probe"] == "inspect", "invalid probe")
    fields(tree["branches"], RECEIPTS)
    for branch in tree["branches"].values():
        fields(branch, ("stop",))
        require(branch["stop"] in ROUTES, "invalid receipt branch")


def load_profiles(path):
    doc = strict_json(path.read_bytes())
    fields(doc, ("profiles",))
    require(type(doc["profiles"]) is list, "profiles must be an array")
    profiles = {}
    for profile in doc["profiles"]:
        fields(profile, ("witness", "grant_b", "omit_b", "value", "cost", "policy"))
        key = tuple(profile[name] for name in ("witness", "grant_b", "omit_b"))
        require(all(type(flag) is bool for flag in key) and key not in profiles, "invalid profile key")
        for name in ("value", "cost"):
            require(profile[name] is None or natural(profile[name]), f"invalid profile {name}")
        validate_policy(profile["policy"])
        profiles[key] = profile
    require(len(profiles) == 8, "incomplete profiles")
    return profiles


def inspect_then(routes):
    return {"probe": "inspect", "branches": {key: stop(route) for key, route in zip(RECEIPTS, routes)}}


def controller(arm, available_profiles, public):
    """Neither launch inputs nor any durable worker state enter this decision."""
    if arm == "lean":
        profile = available_profiles[(public["witness"], public["grant_b"])]
        return profile["policy"]
    if arm == "drain":
        return stop("a")
    if arm == "overlap":
        return stop("both")
    if arm == "native":
        if public["grant_b"] and public["witness"]:
            return inspect_then(("a", "b", "a"))
        route = "both" if public["grant_b"] and public["budget"] >= 3 else "a"
        return stop(route)
    require(arm in PATH_ARMS, f"invalid arm {arm}")
    op, route = arm.split("-")
    return inspect_then((route,) * 3) if op == "inspect" else stop(route)


def encode(obj):
    return (json.dumps(obj, ensure_ascii=False, allow_nan=False) + "\n").encode()


def one_reply(data):
    lines = data.splitlines(keepends=True)
    require(len(lines) == 1 and lines[0].endswith(b"\n"), "expected exactly one complete JSON line")
    return strict_json(lines[0])


@contextmanager
def worker(script, directory, role):
    with tempfile.TemporaryFile() as errors:
        proc = subprocess.Popen([sys.executable, str(script), str(directory), role],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=errors, bufsize=0)
        try:
            yield proc
        except Exception as exc:
            proc.kill()
            proc.wait()
            errors.seek(0)
            detail = errors.read(4096).decode(errors="replace").strip()
            raise RuntimeError(f"{role} worker {script.name}: {exc}. {detail}") from exc
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
            proc.stdin.close()
            proc.stdout.close()


def exchange(proc, request):
    """Read one complete reply before choosing the next action."""
    proc.stdin.write(encode(request))
    deadline = monotonic() + TIMEOUT
    line = bytearray()
    while b"\n" not in line:
        ready, _, _ = select([proc.stdout], [], [], max(0, deadline - monotonic()))
        require(ready, "timed out waiting for reply")
        chunk = os.read(proc.stdout.fileno(), 8192)
        require(chunk, "premature worker exit")
        line.extend(chunk)
        require(len(line) <= 1_048_576, "oversized worker reply")
    return one_reply(bytes(line))


def finish(proc, request):
    output, _ = proc.communicate(encode(request), timeout=TIMEOUT)
    require(proc.returncode == 0, f"exit status {proc.returncode}")
    return one_reply(output)


def run_one(case, profiles, job_factory, script=None):
    bootstrap, pending, fresh = job_factory(case.family, case.budget)
    jobs = [bootstrap, *pending, *fresh]
    require(pending and fresh, "both pending and fresh jobs required")
    require(len({job["id"] for job in jobs}) == len(jobs), "job ids must be distinct across the handoff")
    script = script or ROOT / f"{case.backend}_worker.py"
    available = {(w, g): p for (w, g, omit), p in profiles.items() if omit == (case.variant == "omit_b")}
    recover = {"op": "recover", "generation": "retiring-alias" if case.variant == "rename" else "legacy",
               "world": case.world, "repair": case.repair, "grant_b": case.grant_b,
               "substitute": case.variant == "substitute", "budget": case.budget,
               "pending": pending, "bootstrap": bootstrap}

    with tempfile.TemporaryDirectory(prefix="handoff-") as tmp:
        directory = Path(tmp)
        with worker(script, directory, "old") as predecessor:
            old = finish(predecessor, recover)
            fields(old, ("repaired", "credits_left", "completed", "ordinary_delivered", "blocked_before"))
            require(type(old["repaired"]) is bool and all(natural(old[key]) for key in
                    ("credits_left", "completed", "ordinary_delivered", "blocked_before")),
                    "invalid recovery reply")
        retired = predecessor.returncode == 0
        require(retired, "predecessor not retired")

        with worker(script, directory, "new") as successor:
            require(predecessor.pid != successor.pid, "worker process IDs were reused")
            public = exchange(successor, {"op": "open", "fresh": fresh})
            fields(public, ("witness", "grant_b", "budget"))
            require(type(public["witness"]) is bool and type(public["grant_b"]) is bool
                    and type(public["budget"]) is int and public["budget"] in (2, 3), "invalid public state")
            certificate = available[(public["witness"], public["grant_b"])]["value"]
            tree = controller(case.arm, available, public)
            query = None
            if "probe" in tree:
                query = exchange(successor, {"op": tree["probe"]})
                fields(query, ("receipt", "tick"))
                require(query["receipt"] in RECEIPTS and natural(query["tick"]), "invalid receipt")
                tree = tree["branches"][query["receipt"]]
            choice = tree["stop"]
            applied = finish(successor, {"op": "apply", "remedy": choice})
            fields(applied, ("tick", "executed", "backlog"))
            require(natural(applied["tick"]) and natural(applied["backlog"]) and type(applied["executed"]) is list
                    and all(lane in ("a", "b") for lane in applied["executed"])
                    and len(set(applied["executed"])) == len(applied["executed"]), "invalid apply reply")

        with (directory / "effects.jsonl").open("rb") as stream:
            effects = [one_reply(line) for line in stream]
        for effect in effects:
            fields(effect, ("id", "klass", "payload", "tick", "worker"))
            require(all(isinstance(effect[k], str) and effect[k] for k in ("id", "klass", "payload"))
                    and natural(effect["tick"]) and natural(effect["worker"]), "malformed external effect")
        return {**asdict(case), "bootstrap": bootstrap, "pending": pending, "fresh": fresh,
                "old_pid": predecessor.pid, "new_pid": successor.pid, "old_exit": predecessor.returncode,
                "new_exit": successor.returncode, "retired_before_new": retired, "old": old, "public": public,
                "query": query, "choice": choice, "applied": applied, "effects": effects, "certificate": certificate}


def write_rows(path, rows):
    """Publish the ordered stream only after every worker has succeeded."""
    if path.exists():
        raise FileExistsError(f"Output already exists: {path}")
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        tmp = Path(stream.name)
        try:
            for row in rows:
                stream.write(encode(row))
            stream.flush()
            os.fsync(stream.fileno())
            os.link(tmp, path)  # Atomic no-replace even with a concurrent writer.
        finally:
            tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=Path, required=True)
    parser.add_argument("--backend", choices=("journal", "sqlite", "all"), required=True)
    parser.add_argument("--arms", choices=("policies", "paths"), required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.out.exists():
        parser.error(f"output already exists: {args.out}")
    profiles = load_profiles(args.profiles)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = pool.map(lambda case: run_one(case, profiles, jobs), cases(args.backend, args.arms))
        write_rows(args.out, rows)


if __name__ == "__main__":
    main()
