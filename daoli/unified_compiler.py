"""Thin compatibility facade delegating `daoli.py unify` directly to `daoli_cgg_wasm`."""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from fractions import Fraction
import json
from pathlib import Path
from typing import Any, Sequence

from daoli.wasm_client import encode_json_no_floats, invoke_module
from daoli.zh_grammar import audit_everyday_temporal_mix

OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"


def _call_cgg(op: int, payload: dict[str, Any], repo_root: Path | None) -> dict[str, Any]:
    return invoke_module(
        "daoli_cgg_wasm",
        op,
        encode_json_no_floats(payload),
        repo_root=repo_root,
        parse_float_as_fraction=True,
    )


def _json_arg(raw: str) -> dict[str, Any]:
    text = raw if raw.lstrip().startswith("{") else Path(raw).read_text(encoding="utf-8")
    obj = json.loads(text, parse_float=Fraction)
    if not isinstance(obj, dict):
        raise ValueError("Expected JSON object")
    return obj


class SurfaceSyntaxError(ValueError):
    """Error raised when `daoli_cgg_wasm` `Op 1`/`Op 2` rejects surface syntax."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code


@dataclass(frozen=True, slots=True)
class SurfaceExpr:
    """WASM-parsed CGG surface handle backed by `daoli_cgg_wasm` `Op 1`."""

    surfaces: tuple[tuple[str, str], ...]
    report: dict[str, Any] = field(compare=False, repr=False)


def parse_surface(surface: str, source: str, *, repo_root: Path | None = None) -> SurfaceExpr:
    """Parse a CGG surface string via `daoli_cgg_wasm` `Op 1`."""
    lang = str(getattr(surface, "value", surface))
    resp = _call_cgg(1, {"surface": lang, "source": source}, repo_root)
    raw_surfaces = resp.get("surfaces")
    if not isinstance(raw_surfaces, dict):
        err = resp.get("error") or {}
        raise SurfaceSyntaxError(str(err.get("code", "E-CGG-SYNTAX")), str(err.get("message", "CGG surface parse error")))
    return SurfaceExpr(
        surfaces=tuple(sorted((str(k), str(v)) for k, v in raw_surfaces.items())),
        report=dict(resp.get("report") or {}),
    )


def check_expr(expr: SurfaceExpr, *, polarity_aware: bool = True) -> dict[str, Any]:
    """Return the polarity-aware CGG checker report from `Op 1`."""
    del polarity_aware
    rep = dict(expr.report)
    rep.setdefault("ok", len(rep.get("errors", ())) == 0)
    return rep


def print_surface(surface: str, expr: SurfaceExpr, *, repo_root: Path | None = None) -> str:
    """Print a `SurfaceExpr` to the target surface via `daoli_cgg_wasm` `Op 2`."""
    lang = str(getattr(surface, "value", surface))
    resp = _call_cgg(2, {"from": "zh", "to": lang, "source": dict(expr.surfaces)["zh"]}, repo_root)
    if not resp.get("ok"):
        err = resp.get("error") or {}
        raise SurfaceSyntaxError(str(err.get("code", "E-CGG-SYNTAX")), str(err.get("message", "CGG print error")))
    return str(resp["output"])


def inspect_unified_stack(repo_root: Path) -> dict[str, Any]:
    """Inspect `daoli_cgg_wasm` availability and v3.1/Wall3 manifests."""
    manifest = _call_cgg(8, {"version": "3.1"}, repo_root)
    return {
        "ok": bool(manifest.get("ok")),
        "overall_certification": OVERALL_CERTIFICATION,
        "manifest": manifest,
        "subsystems": {
            "daoli_cgg_wasm": bool(manifest.get("ok")),
            "zh_grammar": True,
        },
    }


def run_unified_compile(
    *,
    repo_root: Path,
    surface: str = "zh",
    source: str = "生",
    prose: str = "",
    compound: str | None = None,
    field_constraints: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Compile and check a CGG expression via `daoli_cgg_wasm` (`Op 1`, `Op 3`, `Op 4`, `Op 9`)."""
    checked = _call_cgg(1, {"surface": surface, "source": source}, repo_root)
    rep = checked.get("report", {})
    err_code = (rep.get("errors") or [{}])[0].get("code")
    fw2_status = (
        "META_DENIAL_PERMITTED"
        if rep.get("fw2_meta_denial")
        else ("BLOCKED_S1_TO_S3" if err_code == "E-CGG-FW2-TAINT" else ("CLEAN" if checked.get("ok") else "ERROR"))
    )
    dcert = None
    if checked.get("ok") and rep.get("taint", {}).get("stratum") in ("S1", "S2"):
        dcert = _call_cgg(3, {"surface": surface, "source": source}, repo_root)
    return {
        "ok": bool(checked.get("ok")),
        "firewall2_status": fw2_status,
        "surfaces": checked.get("surfaces"),
        "report": rep,
        "dcert_bundle": dcert,
        "ab_result": _call_cgg(4, {"compound": compound}, repo_root)
        if compound
        else None,
        "field_smt": _call_cgg(9, field_constraints, repo_root)
        if field_constraints is not None
        else None,
        "temporal_mix_audit": audit_everyday_temporal_mix(prose) if prose else None,
        "overall_certification": OVERALL_CERTIFICATION,
    }


def _build_unify_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="daoli.py unify", description="Unified Daoli compiler facade.")
    sub = p.add_subparsers(dest="unify_cmd", required=True)
    sub.add_parser("status").add_argument("--json", action="store_true", dest="as_json")
    p_comp = sub.add_parser("compile")
    p_comp.add_argument("--surface", default="zh", choices=("zh", "math", "ascii"))
    p_comp.add_argument("--source", required=True)
    p_comp.add_argument("--prose", default="")
    p_comp.add_argument("--compound", default=None)
    p_comp.add_argument("--field-json", default=None)
    p_comp.add_argument("--json", action="store_true", dest="as_json")
    p_ta = sub.add_parser("temporal-audit")
    p_ta.add_argument("--prose", required=True)
    p_ta.add_argument("--json", action="store_true", dest="as_json")
    for cmd, flag in (("field-smt", "--spec-json"), ("pragmatics", "--request-json"), ("live-revise", "--request-json")):
        sp = sub.add_parser(cmd)
        sp.add_argument(flag, required=True)
        sp.add_argument("--json", action="store_true", dest="as_json")
    return p


def run_unified_cli(argv: Sequence[str], *, repo_root: Path) -> int:
    """Execute `daoli.py unify <subcommand>` cleanly against WASM ops."""
    args = _build_unify_parser().parse_args(list(argv))
    if args.unify_cmd == "status":
        res = inspect_unified_stack(repo_root)
    elif args.unify_cmd == "compile":
        f_obj = _json_arg(args.field_json) if args.field_json else None
        res = run_unified_compile(
            repo_root=repo_root,
            surface=args.surface,
            source=args.source,
            prose=args.prose,
            compound=args.compound,
            field_constraints=f_obj,
        )
    elif args.unify_cmd == "temporal-audit":
        res = {**audit_everyday_temporal_mix(args.prose), "overall_certification": OVERALL_CERTIFICATION}
    else:
        op = {"field-smt": 9, "pragmatics": 7, "live-revise": 6}[args.unify_cmd]
        raw = args.spec_json if args.unify_cmd == "field-smt" else args.request_json
        res = _call_cgg(op, _json_arg(raw), repo_root)
    print(json.dumps(res, indent=2, ensure_ascii=False, default=str))
    return 0 if res.get("ok") else 3


__all__ = [
    "OVERALL_CERTIFICATION",
    "SurfaceExpr",
    "SurfaceSyntaxError",
    "check_expr",
    "inspect_unified_stack",
    "parse_surface",
    "print_surface",
    "run_unified_cli",
    "run_unified_compile",
]
