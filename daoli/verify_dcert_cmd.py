"""Clean CLI module for `daoli verify-dcert <cert> <goal> [--export-lean OUT]`.

Pure Python 3.11+ standard library (`-B -O` safe: zero ``assert``, zero
``float`` literals). Invokes ``daoli_kernel_wasm`` v1.1 (``op 4``, ``op 5``
``OP_VERIFY_DCERT_BUDGETED``, ``op 6`` ``OP_EXPORT_LEAN4_BUDGETED``) through
``daoli/wasm_client.py`` -> ``daoli-wasm/runtime/daoli_host.mjs``.
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
from pathlib import Path
from typing import Any, Sequence

from . import wasm_client

OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

_STRATUM_RANK: dict[str, int] = {
    "S1": 1,
    "S2": 2,
    "S3": 3,
}


def stratum_le(lhs: str, rhs: str) -> bool:
    """Return True iff `lhs <= rhs` in the epistemic lattice (`U` isolated)."""
    if lhs == "U" or rhs == "U":
        return lhs == "U" and rhs == "U"
    return _STRATUM_RANK.get(lhs, 99) <= _STRATUM_RANK.get(rhs, -1)


def _clamp_budget(ceilings: dict[str, Any], budget: dict[str, int] | None) -> tuple[int, int, int, int, int]:
    req = budget or {}

    def _pick(key: str, fallback: int) -> int:
        ceil = int(ceilings.get(key, fallback))
        raw = int(req.get(key, 0))
        if raw <= 0:
            return ceil
        return min(raw, ceil)

    return (
        _pick("max_steps", 200_000_000),
        _pick("max_level_branches", 16_777_216),
        _pick("max_traversals", 2_000_000_000),
        _pick("max_depth", 2_048),
        _pick("max_alloc_bytes", 1_073_741_824),
    )


def verify_dcert_files(
    cert_path: Path | str,
    goal_path: Path | str,
    *,
    export_lean_out: Path | str | None = None,
    export_lean: bool = False,
    declared_stratum: str = "S1",
    budget: dict[str, int] | None = None,
    repo_root: Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Verify binary `.dcert` against `.goal.dcert` via `daoli-kernel` v1.1 `op 5`/`op 6`."""
    root = Path(repo_root) if repo_root is not None else wasm_client.default_repo_root()
    c_path = Path(cert_path)
    g_path = Path(goal_path)
    if not c_path.is_file():
        return {
            "ok": False,
            "code": "E-IO-MISSING-CERT",
            "detail": f"Certificate file not found: {c_path}",
            "overall_certification": OVERALL_CERTIFICATION,
        }
    if not g_path.is_file():
        return {
            "ok": False,
            "code": "E-IO-MISSING-GOAL",
            "detail": f"Goal certificate file not found: {g_path}",
            "overall_certification": OVERALL_CERTIFICATION,
        }

    cert_bytes = c_path.read_bytes()
    goal_bytes = g_path.read_bytes()

    info = wasm_client.invoke_module("kernel", 4, b"", repo_root=root, node_bin=node_bin)
    ceilings = info.get("ceilings") if isinstance(info, dict) else {}
    if not isinstance(ceilings, dict):
        ceilings = {}
    b5 = _clamp_budget(ceilings, budget)

    frame5 = b"".join(
        (
            struct.pack("<5I", *b5),
            struct.pack("<I", len(cert_bytes)),
            cert_bytes,
            struct.pack("<I", len(goal_bytes)),
            goal_bytes,
        )
    )
    res = wasm_client.invoke_module("kernel", 5, frame5, repo_root=root, node_bin=node_bin)
    if not isinstance(res, dict):
        return {
            "ok": False,
            "code": "E-WASM-INVALID",
            "detail": "Unexpected response from daoli-kernel op 5",
            "overall_certification": OVERALL_CERTIFICATION,
        }

    if not res.get("ok"):
        return {
            **res,
            "overall_certification": OVERALL_CERTIFICATION,
        }

    kernel_stratum = str(res.get("stratum", "S1"))
    if declared_stratum and not stratum_le(kernel_stratum, declared_stratum):
        return {
            "ok": False,
            "code": "E-FW2-TAINT-DROP",
            "detail": f"Recomputed kernel stratum {kernel_stratum} > declared stratum {declared_stratum}",
            "kernel_stratum": kernel_stratum,
            "declared_stratum": declared_stratum,
            "overall_certification": OVERALL_CERTIFICATION,
        }

    want_export = bool(export_lean or export_lean_out is not None)
    if want_export:
        frame6 = b"".join((struct.pack("<5I", *b5), struct.pack("<I", len(cert_bytes)), cert_bytes))
        exp = wasm_client.invoke_module("kernel", 6, frame6, repo_root=root, node_bin=node_bin)
        if not isinstance(exp, dict) or not exp.get("ok"):
            return {
                **(exp if isinstance(exp, dict) else {"code": "E-WASM-INVALID"}),
                "ok": False,
                "overall_certification": OVERALL_CERTIFICATION,
            }
        lean4_src = str(exp.get("lean4", ""))
        res["lean4"] = lean4_src
        res["export_sha256"] = exp.get("sha256")
        if export_lean_out is not None:
            out_p = Path(export_lean_out)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(lean4_src, encoding="utf-8")
            res["lean4_out_path"] = str(out_p)

    res["overall_certification"] = OVERALL_CERTIFICATION
    return res


def add_verify_dcert_command(sub: argparse._SubParsersAction[argparse.ArgumentParser]) -> argparse.ArgumentParser:
    """Register `verify-dcert <cert> <goal> [--export-lean OUT]` on an argparse subparser."""
    p = sub.add_parser(
        "verify-dcert",
        help="Verify a binary DCERT\\x01 certificate against its goal bundle in daoli-kernel v1.1 WASM.",
    )
    p.add_argument("cert", type=Path, help="Path to binary .dcert certificate bundle.")
    p.add_argument("goal", type=Path, help="Path to binary .goal.dcert expectation bundle.")
    p.add_argument("--export-lean", type=Path, metavar="OUT", help="Roundtrip-export 0-axiom Lean 4 source via op 6 to OUT.")
    p.add_argument("--declared-stratum", choices=("S1", "S2", "S3"), default="S1", help="Declared stratum upper bound.")
    p.add_argument("--max-steps", type=int, default=0, help="Caller step budget (0 = op 4 ceiling).")
    p.add_argument("--max-branches", type=int, default=0, help="Caller level branch budget (0 = op 4 ceiling).")
    p.add_argument("--max-traversals", type=int, default=0, help="Caller traversal budget (0 = op 4 ceiling).")
    p.add_argument("--max-depth", type=int, default=0, help="Caller AST depth budget (0 = op 4 ceiling).")
    p.add_argument("--max-alloc", type=int, default=0, help="Caller alloc bytes budget (0 = op 4 ceiling).")
    p.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON result.")
    return p


def run_verify_dcert_command(args: argparse.Namespace, repo_root: Path | None = None) -> int:
    """Execute the `verify-dcert` CLI subcommand."""
    budget = {
        "max_steps": int(getattr(args, "max_steps", 0)),
        "max_level_branches": int(getattr(args, "max_branches", 0)),
        "max_traversals": int(getattr(args, "max_traversals", 0)),
        "max_depth": int(getattr(args, "max_depth", 0)),
        "max_alloc_bytes": int(getattr(args, "max_alloc", 0)),
    }
    res = verify_dcert_files(
        args.cert,
        args.goal,
        export_lean_out=getattr(args, "export_lean", None),
        declared_stratum=str(getattr(args, "declared_stratum", "S1")),
        budget=budget,
        repo_root=repo_root,
    )
    if getattr(args, "as_json", False):
        print(json.dumps(res, ensure_ascii=False))
    else:
        if res.get("ok"):
            print(
                f"OK: root_id={res.get('root_id')} stratum={res.get('stratum')} "
                f"sha256={res.get('sha256')} steps={res.get('steps')} "
                f"[{res.get('overall_certification', OVERALL_CERTIFICATION)}]"
            )
            if res.get("lean4_out_path"):
                print(f"Exported Lean 4 -> {res['lean4_out_path']}")
        else:
            print(
                f"REJECTED ({res.get('code', 'E-UNKNOWN')}): {res.get('detail', '')} "
                f"[{res.get('overall_certification', OVERALL_CERTIFICATION)}]",
                file=sys.stderr,
            )
    if res.get("ok"):
        return 0
    if str(res.get("code", "")).startswith("E-IO-"):
        return 2
    return 1


def main(argv: Sequence[str] | None = None, *, repo_root: Path | None = None) -> int:
    parser = argparse.ArgumentParser(prog="daoli verify-dcert")
    parser.add_argument("cert", type=Path)
    parser.add_argument("goal", type=Path)
    parser.add_argument("--export-lean", type=Path, metavar="OUT")
    parser.add_argument("--declared-stratum", choices=("S1", "S2", "S3"), default="S1")
    parser.add_argument("--max-steps", type=int, default=0)
    parser.add_argument("--max-branches", type=int, default=0)
    parser.add_argument("--max-traversals", type=int, default=0)
    parser.add_argument("--max-depth", type=int, default=0)
    parser.add_argument("--max-alloc", type=int, default=0)
    parser.add_argument("--json", action="store_true", dest="as_json")
    args = parser.parse_args(list(argv) if argv is not None else None)
    return run_verify_dcert_command(args, repo_root=repo_root)


if __name__ == "__main__":
    raise SystemExit(main())
