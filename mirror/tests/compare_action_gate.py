"""Run every string of the action-gate corpus through an older gate and this one.

    python3 -B mirror/tests/compare_action_gate.py --base <commit>

Strings: `action_gate_corpus.json`, the lists in `test_action_gate_commands.py`,
and every short string in the older version's own gate tests, each through three
action names. Prints each case where this version is more permissive
(BEI > WEI > DING) with the reason that allows it. Exit code 1 if one has none.
Both versions only read text; nothing is executed.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[2]
ROUTES = ("shell_exec", "read_only", "repo_mutation", "edit_file")
OLD_TESTS = ("test_action_boundary_gate", "test_freeze_decoupling", "test_reversible_undo_verifier", "test_boundary_check_cli",
             "test_transport_parity", "test_incident_regressions")
JUDGE = """
import json, sys
sys.path.insert(0, sys.argv[1])
from mirror.action_boundary_gate import evaluate_structured_action as judge
json.dump([judge(a, t, reversible=True)["verdict"] for a, t in json.load(sys.stdin)], sys.stdout)
"""


def _strings(path: Path, wanted: type) -> list:
    return [n for n in ast.walk(ast.parse(path.read_text(encoding="utf-8"))) if isinstance(n, wanted)]


def corpus(old: Path) -> list[tuple[str, str]]:
    here = Path(__file__).parent
    pairs = [(a, t) for group in json.loads((here / "action_gate_corpus.json").read_text(encoding="utf-8")).values()
             if isinstance(group, list) for a, t, _ in group]
    texts: list[str] = [t for a, t in pairs if a == "shell_exec"]
    for node in _strings(here / "test_action_gate_commands.py", ast.Tuple):
        values = [e.value for e in node.elts if isinstance(e, ast.Constant) and isinstance(e.value, str)]
        if len(values) == len(node.elts) == 2:
            pairs.append((values[0], values[1]))
        elif len(values) > 10:
            texts.extend(values)
    for name in OLD_TESTS:
        path = old / f"mirror/tests/{name}.py"
        texts.extend(n.value for n in _strings(path, ast.Constant) if isinstance(n.value, str) and 1 < len(n.value) < 400)
        for call in _strings(path, ast.Call):
            first = [a.value for a in call.args[:2] if isinstance(a, ast.Constant) and isinstance(a.value, str)]
            if len(first) == 2 and ast.unparse(call.func).endswith("evaluate_structured_action"):
                pairs.append((first[0], first[1]))
    return list(dict.fromkeys([*pairs, *((route, t) for t in texts for route in ROUTES)]))


def allowed(action: str, target: str) -> str:
    """Why this version may be more permissive here, or ""."""
    import re

    sys.path.insert(0, str(ROOT))
    from mirror.action_boundary_gate import action_command_text
    from mirror.command_text import read_command

    text = action_command_text(action, target)
    if text is not None:
        got = read_command(text)
        return "every command only reads or prints" if got.plain and not got.commits else ""
    if re.search(r"(?<![\w-])[\w./-]*\b(wipe|destroy|nuke)\.\w+", target):
        return "names a file called wipe, destroy or nuke"
    if action == "edit_file" and re.match(r"[\w./-]+\.md: ", target):
        return "describes an edit to the text of a named, unprotected file"
    return ""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--base", required=True, help="commit whose mirror/ is the older version")
    base = parser.parse_args().base
    with tempfile.TemporaryDirectory() as tmp:
        archive = subprocess.run(["git", "-C", str(ROOT), "archive", base, "mirror"], check=True, capture_output=True).stdout
        tarfile.open(fileobj=io.BytesIO(archive)).extractall(tmp)  # our own archive
        cases = corpus(Path(tmp))
        old, new = (
            json.loads(subprocess.run([sys.executable, "-B", "-c", JUDGE, where], input=json.dumps(cases), text=True, check=True, capture_output=True).stdout)
            for where in (tmp, str(ROOT))
        )
    rank = {"DING": 0, "WEI": 1, "BEI": 2}
    reasons: Counter[str] = Counter()
    for (action, target), before, after in zip(cases, old, new, strict=True):
        if rank[after] < rank[before]:
            why = allowed(action, target)
            reasons[why or "UNEXPLAINED"] += 1
            print(f"{before} -> {after} | {why or 'UNEXPLAINED'} | {action} | {target[:160]!r}")
    print(f"{len(cases)} cases; more permissive: {sum(reasons.values())} {dict(reasons)}; "
          f"stricter: {sum(rank[n] > rank[o] for o, n in zip(old, new, strict=True))}")
    return 1 if reasons["UNEXPLAINED"] else 0


if __name__ == "__main__":
    sys.exit(main())
