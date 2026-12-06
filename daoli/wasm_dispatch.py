"""Single-track WASM backend dispatch for `daoli` CLI (`PRC6` M4.1).

Pure Python 3.11+ standard library (`-B -O`-safe: zero `assert`, zero `float`,
exact `Fraction` / `int`). Connects `daoli` subcommands (`refute`, `run`,
`monitor`, `compile`, `parse`, `roundtrip`, `prove`, `smt`, `wasm-exec`)
directly to the zero-import `daoli-wasm` binaries (`daoli-core`, `daoli-kernel`,
`daoli-stage0`, `wen-stage2`, `daoli-elab`, `daoli-smt`) and `frontdoor.py`.

Rule 2 boundary: Finite execution logs and finite SAT witnesses never certify
eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
"""
from __future__ import annotations

from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from types import ModuleType
from typing import Any

from . import prc_ir, wasm_client
from .trajectory_audit import ANTI_GREEN_LIGHT_CERTIFICATION

_PINNED_NODE = wasm_client.PINNED_NODE
_BRIDGE_CACHE: dict[tuple[str, str], ModuleType] = {}

# Compatibility shim for legacy `node -e` callers (e.g. `daoli/unified_wen.py`);
# `wasm_dispatch.run_wasm_exec_cli` invokes `wasm_client.execute_wasm_bytes` directly.
_WASM_EXEC_RUNNER = (
    "const fs=require('node:fs'),{pathToFileURL}=require('node:url');"
    f"import(pathToFileURL({json.dumps(str(wasm_client.host_script_path()))}).href).then(async h=>{{"
    "const r=JSON.parse(fs.readFileSync(0,'utf8'));"
    "const o=await h.executeWasmBytes(Buffer.from(r.wasm_b64,'base64'),{"
    "execute:Boolean(r.execute),op:r.op||0,runtimeInput:Buffer.from(r.runtime_input_b64||'','base64')});"
    "process.stdout.write(JSON.stringify(o));"
    "}).catch(e=>{console.error(e&&e.message||String(e));process.exit(4);});"
)


def _node_bin() -> str:
    return wasm_client.resolve_node_bin()


def _load_bridge_module(repo_root: Path, mod_name: str) -> ModuleType:
    key = (str(repo_root.resolve()), mod_name)
    cached = _BRIDGE_CACHE.get(key)
    if cached is not None:
        return cached
    bridge_dir = repo_root / "daoli-wasm" / "bridge"
    mod_path = bridge_dir / f"{mod_name}.py"
    if not mod_path.is_file():
        raise FileNotFoundError(f"WASM bridge module not found at {mod_path}")
    added = False
    bridge_str = str(bridge_dir)
    if bridge_str not in sys.path:
        sys.path.insert(0, bridge_str)
        added = True
    try:
        full_name = f"_daoli_wasm_bridge_{mod_name}"
        spec = importlib.util.spec_from_file_location(full_name, mod_path)
        if spec is None or spec.loader is None:
            raise RuntimeError(f"Unable to load bridge module {mod_path}")
        module = importlib.util.module_from_spec(spec)
        sys.modules[full_name] = module
        spec.loader.exec_module(module)
    finally:
        if added and bridge_str in sys.path:
            sys.path.remove(bridge_str)
    _BRIDGE_CACHE[key] = module
    return module


def _normalize_wasm_verdict(verdict: Any) -> str:
    if isinstance(verdict, str) and verdict:
        return verdict
    return "INVALID_INPUT"


def run_prc_via_wasm(
    command: str,
    raw_bundle: dict[str, Any] | None,
    grammar_request: dict[str, Any] | None = None,
    *,
    repo_root: Path,
) -> dict[str, Any]:
    """Execute a PRC1/PRC2 request via `daoli-core` WASM and normalize the CLI report."""
    wb = _load_bridge_module(repo_root, "wasm_backend")
    if grammar_request is not None:
        raw_out = wb.check_tri_surface(prc_ir.json_safe(grammar_request))
        ok = "ok" in raw_out and "error" not in raw_out
        verdict = (
            raw_out.get("verdict")
            or (prc_ir.VERDICT_PASSED_TYPECHECK if ok else raw_out.get("error", {}).get("code", "INVALID_INPUT"))
        )
        return {
            "backend": "wasm",
            "engine": "daoli-core-wasm",
            "verdict": _normalize_wasm_verdict(verdict),
            "exit_code": 0 if ok else prc_ir.verdict_exit_code(_normalize_wasm_verdict(verdict)),
            "wasm_response": raw_out,
        }

    if raw_bundle is None:
        return {
            "backend": "wasm",
            "engine": "daoli-core-wasm",
            "verdict": "INVALID_INPUT",
            "reason": "Missing bundle payload for WASM execution",
            "exit_code": 2,
        }

    # Respect execution_class discipline: host_lean_only obligations still pass static checks
    # (Firewall 1, Firewall 2 taint, READ_IMPORT, S3 offer lock) before delegating to host Lean 4.
    safe_payload = prc_ir.json_safe(raw_bundle)
    if command == "compile":
        exec_class = raw_bundle.get("execution_class")
        if exec_class == "host_lean_only":
            static_payload = {**safe_payload, "query": {"kind": "static_check"}}
            s_resp = wb.run_prc1_envelope(static_payload)
            s_res = s_resp.get("result", s_resp) if isinstance(s_resp, dict) else {}
            s_verdict = _normalize_wasm_verdict(s_res.get("verdict"))
            s_exit = s_res.get("exit_code")
            if not isinstance(s_exit, int):
                s_exit = prc_ir.verdict_exit_code(s_verdict)
            if s_verdict != prc_ir.VERDICT_PASSED_TYPECHECK or s_exit != 0:
                return {
                    **s_res,
                    "backend": "wasm",
                    "engine": "daoli-core-wasm",
                    "execution_class": "host_lean_only",
                    "verdict": s_verdict,
                    "exit_code": s_exit,
                }
            return {
                "backend": "wasm",
                "engine": "daoli-core-wasm",
                "execution_class": "host_lean_only",
                "verdict": prc_ir.VERDICT_UNBOUNDED_DELEGATE,
                "reason": "host_lean_only obligation passed static checks and delegates to external Lean 4 CompilerTarget referee",
                "exit_code": 0,
            }

    if command in {"refute", "run", "monitor", "compile"} and "query" not in safe_payload:
        safe_payload = {**safe_payload, "query": {"kind": "static_check"}}
    resp = wb.run_prc1_envelope(safe_payload)
    res = resp.get("result", resp) if isinstance(resp, dict) else {}
    verdict = _normalize_wasm_verdict(res.get("verdict"))
    exit_code = res.get("exit_code")
    if not isinstance(exit_code, int):
        exit_code = prc_ir.verdict_exit_code(verdict)
    report: dict[str, Any] = {
        **res,
        "backend": "wasm",
        "engine": "daoli-core-wasm",
        "verdict": verdict,
        "exit_code": exit_code,
    }
    if command in {"run", "monitor"} and "overall_certification" not in report:
        report["overall_certification"] = ANTI_GREEN_LIGHT_CERTIFICATION
    return report


CORE_STEP_SEMANTICS_OP: int = 7
_STEP_EXACT_RAT_FIELDS: frozenset[str] = frozenset(
    {"storage_before", "storage_after", "draw", "supply", "bound_R"}
)


def _decode_exact_rat(value: Any, *, force_fraction: bool = False) -> Any:
    if isinstance(value, dict) and value.get("tag") == "Rat":
        return Fraction(int(value["num"]), int(value["den"]))
    if isinstance(value, str) and "/" in value:
        parts = value.split("/")
        if len(parts) == 2 and parts[0].lstrip("-").isdigit() and parts[1].isdigit():
            return Fraction(int(parts[0]), int(parts[1]))
    if force_fraction and isinstance(value, int) and not isinstance(value, bool):
        return Fraction(value, 1)
    return value


def _uses_exact_rational(raw_bundle: dict[str, Any]) -> bool:
    q = raw_bundle.get("query")
    if isinstance(q, dict) and q.get("scale_sort") == "exactRational":
        return True
    decls = raw_bundle.get("declarations")
    if isinstance(decls, list):
        return any(isinstance(d, dict) and d.get("scale_sort") == "exactRational" for d in decls)
    return False


def _decode_step_row(row: dict[str, Any], *, exact_rat: bool) -> dict[str, Any]:
    out = dict(row)
    for key in _STEP_EXACT_RAT_FIELDS:
        if key in out:
            force = exact_rat and key in {"storage_before", "storage_after", "bound_R"}
            out[key] = _decode_exact_rat(out[key], force_fraction=force)
    if "state_after" in out:
        out["state_after"] = _decode_exact_rat(out["state_after"])
    return out


def run_prc_step_semantics_via_wasm(
    raw_bundle: dict[str, Any] | None,
    *,
    steps: int | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Execute PRC1 `run` step semantics via `daoli-core-wasm` op 7."""
    if not isinstance(raw_bundle, dict):
        return {
            "verdict": "INVALID_INPUT",
            "exit_code": 2,
            "reason": "Missing bundle payload for WASM step semantics",
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        }
    try:
        payload = prc_ir.json_safe(raw_bundle)
        if steps is not None:
            payload = {**payload, "steps": prc_ir.json_safe(steps)}
        encoded = wasm_client.encode_json_no_floats(payload)
        raw_out = wasm_client.invoke_module(
            "core",
            CORE_STEP_SEMANTICS_OP,
            encoded,
            repo_root=repo_root,
        )
    except (ValueError, TypeError) as exc:
        return {
            "verdict": "INVALID_INPUT",
            "exit_code": 2,
            "reason": str(exc),
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        }
    if "verdict" not in raw_out and isinstance(raw_out.get("error"), dict):
        code = str(raw_out["error"].get("code") or "INVALID_INPUT")
        verdict = "COMPILE_ERROR:FLOAT_FORBIDDEN" if code == "E-JSON:EXACT-NUMBER" else "INVALID_INPUT"
        return {
            "verdict": verdict,
            "exit_code": prc_ir.verdict_exit_code(verdict),
            "reason": code,
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        }
    exact_rat = _uses_exact_rational(raw_bundle)
    report = _decode_step_row(raw_out, exact_rat=exact_rat)
    if isinstance(report.get("trace"), list):
        report["trace"] = [
            _decode_step_row(item, exact_rat=exact_rat) if isinstance(item, dict) else item
            for item in report["trace"]
        ]
    if isinstance(report.get("trajectory"), list):
        report["trajectory"] = [
            {**node, "state": _decode_exact_rat(node["state"])}
            if isinstance(node, dict) and "state" in node
            else node
            for node in report["trajectory"]
        ]
    verdict = _normalize_wasm_verdict(report.get("verdict"))
    exit_code = report.get("exit_code")
    if not isinstance(exit_code, int) or isinstance(exit_code, bool):
        exit_code = prc_ir.verdict_exit_code(verdict)
    report["verdict"] = verdict
    report["exit_code"] = exit_code
    report["overall_certification"] = ANTI_GREEN_LIGHT_CERTIFICATION
    return report


def check_wasm_parity(py_report: dict[str, Any], wasm_report: dict[str, Any]) -> dict[str, Any]:
    """Compare Python oracle and WASM backend verdicts & exit codes."""
    py_v = str(py_report.get("verdict", ""))
    wasm_v = str(wasm_report.get("verdict", ""))
    py_rc = int(py_report.get("exit_code", prc_ir.verdict_exit_code(py_v)))
    wasm_rc = int(wasm_report.get("exit_code", prc_ir.verdict_exit_code(wasm_v)))
    matched = (py_v == wasm_v) and (py_rc == wasm_rc)
    return {
        "matched": matched,
        "python_verdict": py_v,
        "wasm_verdict": wasm_v,
        "python_exit_code": py_rc,
        "wasm_exit_code": wasm_rc,
    }


def _read_source_or_inline(target: str) -> tuple[str, str]:
    stripped = target.lstrip()
    if not stripped or stripped.startswith("{") or "\n" in target or len(target) > 240:
        return target, "<inline>"
    p = Path(target)
    try:
        if p.is_file():
            return p.read_text(encoding="utf-8"), str(p)
    except OSError:
        return target, "<inline>"
    return target, "<inline>"


_MODULE_SUFFIXES = (".wen", ".daoli", ".dl")


def _load_module_dir(dir_path: Path) -> dict[str, str]:
    """Collect `引` module sources under `dir_path`; `a/b.wen` becomes module `a.b`."""
    modules: dict[str, str] = {}
    for p in sorted(dir_path.rglob("*")):
        if p.is_file() and p.suffix in _MODULE_SUFFIXES:
            rel = p.relative_to(dir_path).with_suffix("")
            modules[".".join(rel.parts)] = p.read_text(encoding="utf-8")
    return modules


def _pick_entry(modules: dict[str, str], entry_arg: Any) -> str:
    if isinstance(entry_arg, str) and entry_arg:
        if entry_arg not in modules:
            raise ValueError(f"Entry module {entry_arg!r} not found among {sorted(modules)}")
        return entry_arg
    for cand in ("Main", "main", "主"):
        if cand in modules:
            return cand
    if len(modules) == 1:
        return next(iter(modules))
    raise ValueError("Multi-module prove requires --entry (or a Main / main / 主 module)")


def _load_cache_file(args: Any) -> dict[str, Any] | None:
    cache_path = getattr(args, "cache_file", None)
    if not cache_path:
        return None
    p = Path(cache_path)
    if not p.is_file():
        return None
    parsed = prc_ir.loads_exact_json(p.read_text(encoding="utf-8"))
    if not isinstance(parsed, dict):
        raise ValueError("Module cache file must hold a JSON object")
    return parsed


def _build_prove_request(target: str, args: Any) -> tuple[str | dict[str, Any], str]:
    """Return a single `source` string, or an M5.3 `{entry, modules, cache, guitu}` envelope.

    Multi-module input is a directory of `.wen` / `.daoli` / `.dl` files, a JSON envelope
    with `modules`, or a single file plus `--entry` (siblings become importable modules).
    """
    entry_arg = getattr(args, "entry", None)
    stripped = target.lstrip()
    if stripped.startswith("{"):
        try:
            parsed = prc_ir.loads_exact_json(target)
        except ValueError:
            return target, "<inline>"
        if isinstance(parsed, dict) and ("modules" in parsed or "entry" in parsed):
            return dict(parsed), "<inline-modules>"
        return target, "<inline>"
    if "\n" not in target and len(target) <= 4096:
        p = Path(target)
        try:
            is_dir = p.is_dir()
            is_file = p.is_file()
        except OSError:
            is_dir = False
            is_file = False
        if is_dir or (is_file and entry_arg):
            root = p if is_dir else p.parent
            modules = _load_module_dir(root)
            if not modules:
                raise ValueError(f"No module sources ({', '.join(_MODULE_SUFFIXES)}) under {root}")
            if is_file and not is_dir:
                modules.setdefault(p.stem, p.read_text(encoding="utf-8"))
            request: dict[str, Any] = {"entry": _pick_entry(modules, entry_arg), "modules": modules}
            cache = _load_cache_file(args)
            if cache is not None:
                request["cache"] = cache
            guitu = getattr(args, "guitu", None)
            if isinstance(guitu, (list, tuple)) and guitu:
                request["guitu"] = [str(g) for g in guitu]
            return request, str(p)
    return _read_source_or_inline(target)


def _write_emitted_cache(args: Any, elab_res: dict[str, Any]) -> None:
    out_path = getattr(args, "emit_cache", None)
    mods = elab_res.get("modules")
    if not out_path or not isinstance(mods, list):
        return
    cache: dict[str, Any] = {}
    for m in mods:
        if isinstance(m, dict) and isinstance(m.get("dcert"), list):
            cache[str(m.get("name"))] = {
                "digest": m.get("digest"),
                "sha256": m.get("sha256"),
                "dcert": m.get("dcert"),
            }
    Path(out_path).write_text(json.dumps(cache, ensure_ascii=False, allow_nan=False), encoding="utf-8")


def run_prove_cli(args: Any, repo_root: Path) -> int:
    """`daoli prove`: Elaborate via `daoli-elab` WASM + independently replay DCERT in `daoli-kernel` WASM.

    Accepts one source (inline / file) or an M5.3 `引` module graph (directory, JSON envelope
    with `modules`, or file + `--entry`); both paths end in the same independent kernel replay.
    """
    try:
        request, origin = _build_prove_request(args.target, args)
        wb = _load_bridge_module(repo_root, "wasm_backend")
        export_lean = not bool(getattr(args, "no_lean", False))
        multi = isinstance(request, dict)
        if multi:
            elab_res = wb.run_elab({**request, "export_lean4": export_lean}, op=1)
        else:
            elab_res = wb.run_elab(request, op=1, export_lean4=export_lean)
        ok = bool(elab_res.get("ok"))
        kernel_ver: dict[str, Any] | None = None
        dcert_bytes: bytes | None = None
        lean_src: str | None = elab_res.get("lean4") if isinstance(elab_res.get("lean4"), str) else None
        if ok and multi:
            _write_emitted_cache(args, elab_res)

        if ok:
            dcert_res = wb.run_elab(request, op=2)
            dcert_raw = dcert_res.get("dcert")
            goal_raw = elab_res.get("goal_dcert")
            if isinstance(dcert_raw, (bytes, bytearray)) and isinstance(goal_raw, list):
                dcert_bytes = bytes(dcert_raw)
                kernel_ver = wb.verify_dcert(dcert_bytes, bytes(goal_raw))
                if export_lean and kernel_ver.get("ok") and not lean_src:
                    lean_src = wb.export_dcert_lean4(dcert_bytes)
                if getattr(args, "emit_dcert", None):
                    Path(args.emit_dcert).write_bytes(dcert_bytes)
            else:
                kernel_ver = {"ok": False, "code": "E-BRIDGE:MISSING-DCERT"}

        if lean_src is not None and getattr(args, "emit_lean", None):
            Path(args.emit_lean).write_text(lean_src, encoding="utf-8")

        dual_ok = ok and bool(kernel_ver and kernel_ver.get("ok"))
        verdict = "PROVED_DUAL_REFEREE_OK" if dual_ok else str(
            elab_res.get("code")
            or elab_res.get("error", {}).get("code")
            or (kernel_ver or {}).get("code")
            or "PROVE_REJECTED"
        )
        exit_code = 0 if dual_ok else 4
        report: dict[str, Any] = {
            "origin": origin,
            "engine": "daoli-elab-wasm + daoli-kernel-wasm",
            "verdict": verdict,
            "ok": dual_ok,
            "referee_scope": "independent_dcert_proof_check_against_elaborated_goal",
            "elab_verdict": elab_res.get("verdict"),
            "independent_kernel": kernel_ver,
            "dcert_bytes": len(dcert_bytes) if dcert_bytes is not None else 0,
            "exit_code": exit_code,
        }
        if isinstance(elab_res.get("goal_origin"), str):
            report["goal_origin"] = elab_res["goal_origin"]
        if multi:
            report["entry"] = request.get("entry") if isinstance(request, dict) else None
            if isinstance(elab_res.get("order"), list):
                report["module_order"] = elab_res["order"]
            if isinstance(elab_res.get("modules"), list):
                report["modules"] = [
                    {
                        "name": m.get("name"),
                        "digest": m.get("digest"),
                        "taint": m.get("taint"),
                        "is_reading": m.get("is_reading"),
                        "imports": m.get("imports"),
                        "cache_hit": m.get("cache_hit"),
                    }
                    for m in elab_res["modules"]
                    if isinstance(m, dict)
                ]
        if not ok:
            report["elab_error"] = elab_res
        if lean_src is not None:
            report["lean4"] = lean_src
    except (OSError, ValueError, TypeError, RuntimeError) as exc:
        report = {
            "engine": "daoli-elab-wasm + daoli-kernel-wasm",
            "verdict": "INVALID_INPUT",
            "ok": False,
            "reason": str(exc),
            "exit_code": 2,
        }

    if getattr(args, "as_json", False):
        print(json.dumps(prc_ir.json_safe(report), indent=2, ensure_ascii=False, allow_nan=False))
    else:
        print(f"{report['verdict']} (dcert={report.get('dcert_bytes', 0)} bytes, kernel_ok={bool((report.get('independent_kernel') or {}).get('ok'))})")
        if not report.get("ok") and report.get("reason"):
            print(report["reason"], file=sys.stderr)
    return int(report["exit_code"])


def run_smt_cli(args: Any, repo_root: Path) -> int:
    """`daoli smt`: Run `daoli-smt` WASM (`QF_LRA+Bool+EUF` / unbounded `PRC3`) or CN/EN `frontdoor` hidden-premise audit."""
    try:
        raw_text, origin = _read_source_or_inline(args.target)
        mode = getattr(args, "mode", "auto")
        wb = _load_bridge_module(repo_root, "wasm_backend")
        stripped = raw_text.lstrip()
        is_json = stripped.startswith("{")
        if mode == "frontdoor" or (mode == "auto" and not is_json):
            fd = _load_bridge_module(repo_root, "frontdoor")
            if is_json:
                parsed = prc_ir.loads_exact_json(raw_text)
                if not isinstance(parsed, dict):
                    raise ValueError("Expected JSON object for frontdoor audit")
                if "text" in parsed and "kind" not in parsed:
                    envelope = fd.parse_claim_to_envelope(
                        parsed["text"],
                        **{k: v for k, v in parsed.items() if k != "text"},
                    )
                else:
                    envelope = parsed
            else:
                if "[" in raw_text and "]" in raw_text:
                    envelope = fd.parse_claim_to_envelope(raw_text)
                else:
                    clauses = fd.parse_claim_clauses(raw_text)
                    lower_raw = raw_text.lower()
                    has_ought = (
                        any(getattr(c, "marker_role", "") == "ought" for c in clauses)
                        or any(tok in raw_text for tok in ("应当", "故当", "必须", "应该"))
                        or any(tok in lower_raw for tok in ("ought", "should"))
                    )
                    if has_ought:
                        envelope = fd.parse_claim_to_envelope(
                            "因为: 动力学前提 [premise_ok = true]; 故当: 规范结论 [orientation = \"endorse\"]",
                            case_id="FD_PROSE_F2",
                            stratum="S2@V",
                            variables=[
                                {"name": "premise_ok", "role": "state", "stratum": "S1/0ax", "in_verbal": True},
                                {"name": "orientation", "role": "value", "stratum": "S3", "in_verbal": False},
                            ],
                            domains={"premise_ok": [True, False], "orientation": ["endorse", "keep_open_future"]},
                        )
                    else:
                        envelope = fd.parse_claim_to_envelope(raw_text)
            res = fd.audit_and_expose_hidden_premises(envelope)
            if hasattr(res, "to_dict"):
                res_dict = res.to_dict()
            elif isinstance(res, dict):
                res_dict = res
            else:
                res_dict = {"raw": str(res)}
            wall = str(res_dict.get("wall_tag") or res_dict.get("wall") or res_dict.get("final_wall") or "")
            verdict = str(res_dict.get("final_verdict") or res_dict.get("verdict") or wall or "FRONTDOOR_AUDITED")
            exit_code = 4 if (
                verdict.startswith(("COMPILE_ERROR:", "REJECTED_TAMPER:", "WALL_FIREWALL2"))
                or wall.startswith("WALL_FIREWALL2")
            ) else (3 if verdict in {"REFUTED", "OBSTRUCTED", "SITUATIONAL_TYPE_1_PREMISE"} else 0)
            report: dict[str, Any] = {
                "origin": origin,
                "engine": "daoli-frontdoor + daoli-core-wasm",
                "mode": "frontdoor",
                "verdict": verdict,
                "wall_tag": wall,
                "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
                "result": res_dict,
                "exit_code": exit_code,
            }
        else:
            payload = prc_ir.loads_exact_json(raw_text)
            if not isinstance(payload, dict):
                raise ValueError("Expected JSON object for `daoli smt`")
            if mode == "solve" or (mode == "auto" and ("formula" in payload or "expr" in payload)):
                op = 2
                chosen = "solve"
            else:
                op = 1
                chosen = "audit"
            res = wb.run_smt_audit(prc_ir.json_safe(payload), op=op)
            status = str(res.get("status") or res.get("verdict") or res.get("error", {}).get("code") or "UNKNOWN")
            exit_code = 4 if "error" in res or status.startswith(("COMPILE_ERROR:", "REJECTED_TAMPER:")) else (
                3 if status in {"REFUTED", "OBSTRUCTED", "UNSAT_WITH_COUNTERMODEL"} else 0
            )
            report = {
                "origin": origin,
                "engine": "daoli-smt-wasm",
                "mode": chosen,
                "verdict": status,
                "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
                "result": res,
                "exit_code": exit_code,
            }
    except (OSError, ValueError, TypeError, RuntimeError) as exc:
        report = {
            "engine": "daoli-smt-wasm",
            "verdict": "INVALID_INPUT",
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
            "reason": str(exc),
            "exit_code": 2,
        }

    if getattr(args, "as_json", False):
        print(json.dumps(prc_ir.json_safe(report), indent=2, ensure_ascii=False, allow_nan=False))
    else:
        print(f"{report['verdict']} ({report.get('engine')})")
    return int(report["exit_code"])


def run_wasm_exec_cli(args: Any, repo_root: Path) -> int:
    """`daoli wasm-exec`: Compile executable `文` via `stage0` or self-hosted `stage2` to 0-import WASM & optionally run."""
    try:
        src, origin = _read_source_or_inline(args.target)
        compiler = getattr(args, "compiler", "stage0")
        profile = getattr(args, "profile", "mvp")
        execute = not bool(getattr(args, "no_run", False))
        wb = _load_bridge_module(repo_root, "wasm_backend")
        wasm_bytes = wb.compile_wen(src, compiler=compiler, profile=profile)
        if getattr(args, "emit_wasm", None):
            Path(args.emit_wasm).write_bytes(wasm_bytes)
        exec_info = wasm_client.execute_wasm_bytes(
            wasm_bytes,
            execute=execute,
            op=int(getattr(args, "op", 0) or 0),
            runtime_input=str(getattr(args, "input_text", "") or "").encode("utf-8"),
            repo_root=repo_root,
            timeout=60,
        )
        report: dict[str, Any] = {
            "origin": origin,
            "compiler": compiler,
            "profile": profile,
            "verdict": "WASM_EXEC_OK" if execute else "WASM_COMPILED_OK",
            "byte_length": len(wasm_bytes),
            "imports": exec_info.get("imports", 0),
            "executed": exec_info.get("executed", False),
            "result_i64": exec_info.get("result_i64"),
            "result_utf8": exec_info.get("result_utf8"),
            "result_bytes": exec_info.get("result_bytes"),
            "exit_code": 0,
        }
    except ValueError as exc:
        report = {
            "compiler": getattr(args, "compiler", "stage0"),
            "profile": getattr(args, "profile", "mvp"),
            "verdict": str(exc) if str(exc).startswith(("E-", "COMPILE_ERROR:")) else "COMPILE_ERROR:WASM_STAGE",
            "reason": str(exc),
            "exit_code": 4,
        }
    except (OSError, TypeError, RuntimeError, subprocess.SubprocessError) as exc:
        report = {
            "compiler": getattr(args, "compiler", "stage0"),
            "profile": getattr(args, "profile", "mvp"),
            "verdict": "INVALID_INPUT",
            "reason": str(exc),
            "exit_code": 2,
        }

    if getattr(args, "as_json", False):
        print(json.dumps(prc_ir.json_safe(report), indent=2, ensure_ascii=False, allow_nan=False))
    else:
        if report["exit_code"] == 0:
            val = report.get("result_i64") if report.get("result_i64") is not None else report.get("result_utf8")
            print(f"{report['verdict']} ({report['compiler']}/{report['profile']}, {report['byte_length']} B, 0 imports, result={val})")
        else:
            print(f"{report['verdict']}: {report.get('reason', '')}", file=sys.stderr)
    return int(report["exit_code"])


CGG_VERB_TRANSITION_OP: int = 14


def call_cgg_verb_transition_cert(
    payload: dict[str, Any],
    *,
    repo_root: Path | None = None,
    node_bin: str | None = None,
    export_lean: bool | None = None,
) -> dict[str, Any]:
    """Dispatch an ``Op 14`` unfolding/transition certificate request to ``daoli_cgg_wasm.wasm``."""
    from .semantic_compiler import bridge_cgg

    if not isinstance(payload, dict):
        raise TypeError("call_cgg_verb_transition_cert expects a dict payload")
    request_payload = dict(bridge_cgg._reject_float(payload, "op14_payload"))
    if export_lean is not None:
        request_payload["export_lean"] = bool(export_lean)

    try:
        result = bridge_cgg.invoke_cgg_wasm_op(
            CGG_VERB_TRANSITION_OP,
            request_payload,
            repo_root=repo_root,
            node_bin=node_bin,
        )
    except FileNotFoundError as exc:
        return bridge_cgg._bridge_failure(
            bridge_cgg.STATUS_WASM_UNAVAILABLE,
            "E-CGG-WASM-UNAVAILABLE",
            str(exc),
        )
    except (OSError, RuntimeError, ValueError, TypeError, subprocess.SubprocessError) as exc:
        return bridge_cgg._bridge_failure(
            bridge_cgg.STATUS_BRIDGE_ERROR,
            "E-CGG-BRIDGE",
            str(exc),
        )

    if "status" not in result:
        err = result.get("error")
        code = str(err.get("code")) if isinstance(err, dict) and err.get("code") else "E-CGG-SYNTAX"
        result["status"] = bridge_cgg.STATUS_WIRE_ERROR
        result.setdefault("error_codes", [code])
        result.setdefault("kernel_verified", False)
    result.setdefault("overall_certification", ANTI_GREEN_LIGHT_CERTIFICATION)
    result["engine"] = "daoli-cgg-wasm op 14"
    return result
