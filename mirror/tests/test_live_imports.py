"""AST static import-ban test preventing live modules from calling defeated gates.

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import ast
from pathlib import Path
import subprocess
import sys
import unittest

MIRROR_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = MIRROR_DIR.parent

BANNED_SYMBOLS: frozenset[str] = frozenset(
    {
        "audit_ai_claim",
        "check_action",
        "evaluate_boundary_claim",
        "evaluate_boundary_action",
        "audit_claim_unified",
        "audit_claim_with_typed_receipt",
    }
)

# The six SHA-256 frozen modules remain untouched as immutable evidence.
FROZEN_FILES: frozenset[str] = frozenset(
    {
        "legacy/mirror_core.py",
        "legacy/action_gate.py",
        "verifiers/second_checker.py",
        "verifiers/second_checker/_tools.py",
        "verifiers/second_checker/_runner.py",
        "verifiers/second_checker/_statement_review.py",
        "verifiers/second_checker/__init__.py",
        "verifiers/empirical_receipt_verifier.py",
        "legacy/boundary_gate.py",
        "verifiers/empirical_status.py",
    }
)

# Explicit function-scoped legacy allowlist: only the deprecated `boundary-check`
# replay handler in `cli` is permitted to call frozen `boundary_gate` entrypoints.
LEGACY_FUNCTION_ALLOWLIST: dict[str, dict[str, frozenset[str]]] = {
    "cli.py": {
        "_cmd_boundary_check": frozenset(
            {
                "evaluate_boundary_claim",
                "evaluate_boundary_action",
            }
        ),
    },
    "cli/_audit_cmds.py": {
        "_cmd_boundary_check": frozenset(
            {
                "evaluate_boundary_claim",
                "evaluate_boundary_action",
            }
        ),
    },
}


def _collect_violations(path: Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    rel = path.relative_to(MIRROR_DIR).as_posix()
    func_allow = LEGACY_FUNCTION_ALLOWLIST.get(rel, {})
    violations: list[str] = []

    class _Visitor(ast.NodeVisitor):
        def __init__(self) -> None:
            self._fn_stack: list[str] = []

        def _allowed_here(self, sym: str) -> bool:
            for fn_name in self._fn_stack:
                if sym in func_allow.get(fn_name, ()):
                    return True
            return False

        def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
            self._fn_stack.append(node.name)
            self.generic_visit(node)
            self._fn_stack.pop()

        def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
            self._fn_stack.append(node.name)
            self.generic_visit(node)
            self._fn_stack.pop()

        def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
            for alias in node.names:
                if alias.name in BANNED_SYMBOLS and not self._allowed_here(alias.name):
                    violations.append(
                        f"{path.name}:{node.lineno}: forbidden import '{alias.name}' from '{node.module}'"
                    )
            self.generic_visit(node)

        def visit_Call(self, node: ast.Call) -> None:
            func = node.func
            name = (
                func.id
                if isinstance(func, ast.Name)
                else (func.attr if isinstance(func, ast.Attribute) else None)
            )
            if name in BANNED_SYMBOLS and not self._allowed_here(name):
                violations.append(
                    f"{path.name}:{node.lineno}: forbidden call to '{name}'"
                )
            self.generic_visit(node)

        def visit_Name(self, node: ast.Name) -> None:
            if node.id in BANNED_SYMBOLS and not self._allowed_here(node.id):
                violations.append(
                    f"{path.name}:{node.lineno}: forbidden reference to '{node.id}'"
                )
            self.generic_visit(node)

    _Visitor().visit(tree)
    # Deduplicate while keeping order stable.
    seen: set[str] = set()
    ordered: list[str] = []
    for item in violations:
        if item not in seen:
            seen.add(item)
            ordered.append(item)
    return ordered


class TestLiveImportsBan(unittest.TestCase):
    def test_no_live_module_imports_or_calls_defeated_decision_functions(self) -> None:
        all_violations: list[str] = []
        scanned = 0
        for py_path in sorted(MIRROR_DIR.rglob("*.py")):
            if "tests" in py_path.relative_to(MIRROR_DIR).parts:
                continue
            rel = py_path.relative_to(MIRROR_DIR).as_posix()
            if rel in FROZEN_FILES:
                continue
            scanned += 1
            all_violations.extend(_collect_violations(py_path))
        self.assertGreater(scanned, 10)
        self.assertEqual(
            all_violations,
            [],
            msg="Defeated frozen decision functions referenced from live modules:\n"
            + "\n".join(all_violations),
        )

    def test_mirror_init_does_not_export_defeated_decision_functions(self) -> None:
        import mirror

        exported = set(getattr(mirror, "__all__", ()))
        for sym in sorted(BANNED_SYMBOLS):
            self.assertNotIn(sym, exported, msg=f"mirror.__all__ must not export {sym}")
            self.assertFalse(hasattr(mirror, sym), msg=f"mirror must not expose {sym}")

    def test_live_modules_contain_zero_bare_asserts_in_entrypoints(self) -> None:
        for fname in (
            "__init__.py",
            "cli/__init__.py",
            "cli/_parser.py",
            "cli/_audit_cmds.py",
            "cli/_calc_cmds.py",
            "cli/_wen_cmds.py",
            "cli/_prose_cmds.py",
            "mcp_server.py",
            "web_ui.py",
            "contracts.py",
            "verifiers/claim_check.py",
            "guards/action_boundary_gate/__init__.py",
            "guards/action_boundary_gate/_policy.py",
            "guards/action_boundary_gate/_specs.py",
        ):
            p = MIRROR_DIR / fname
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], msg=f"Unexpected assert in {fname}: lines {asserts}")

    def test_fresh_imports_load_zero_legacy_modules(self) -> None:
        script = (
            "import json, sys\n"
            "mod = sys.argv[1]\n"
            "__import__(mod)\n"
            "legacy = sorted(\n"
            "    k for k in sys.modules\n"
            "    if k == 'mirror.legacy' or k.startswith('mirror.legacy.')\n"
            ")\n"
            "print(json.dumps(legacy))\n"
        )
        for mod_name in ("mirror", "mirror.cli", "mirror.wen.wen4_bridge"):
            with self.subTest(module=mod_name):
                proc = subprocess.run(
                    [sys.executable, "-B", "-O", "-c", script, mod_name],
                    cwd=str(REPO_ROOT),
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)
                self.assertEqual(
                    proc.stdout.strip(),
                    "[]",
                    msg=f"importing {mod_name} eagerly loaded legacy modules: {proc.stdout.strip()}",
                )


if __name__ == "__main__":
    unittest.main()
