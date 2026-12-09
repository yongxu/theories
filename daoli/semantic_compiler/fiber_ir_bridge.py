"""Python Thin Bridge for Unified `FiberIR` & `SealGate` (`daoli-elab::fiber_ir` / WASM `op = 7`).

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``:
- ZERO bare ``assert`` statements
- ZERO ``float`` literals or floating-point operations
- ZERO hardcoded local user home paths

Emits the canonical ``wenli-fiber-ir-v1`` JSON schema consumed by ``daoli-elab::fiber_ir``
and invokes ``daoli_elab_wasm.wasm`` ``op = 7`` via Node 23 (``--no-maglev``) when available,
with an exact deterministic 1-to-1 Python parity fallback.
"""

from __future__ import annotations

import atexit
from collections.abc import Mapping, Sequence
import hashlib
import json
import os
from pathlib import Path
import selectors
import shutil
import subprocess
import threading
from typing import Any

from .ideal_wen_bridge import FROZEN_KERNEL_BYTES, FROZEN_KERNEL_SHA256, resolve_wasm_target_dir


FIBER_IR_SCHEMA: str = "wenli-fiber-ir-v1"
OVERALL_FW1_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"
DEFAULT_NODE_TIMEOUT_SECONDS: int = 120
_READ_CHUNK_BYTES: int = 65536

_FORMAL_S1_DIRECT_SCHEMAS: frozenset[str] = frozenset({
    "wall4_diagonal",
    "constructive_or",
    "gfp_viable_step",
    "struct_edge_chain",
})
_FORMAL_S1_PI_SCHEMAS: frozenset[str] = frozenset({
    "p3_gluing_pi_closed",
})

_NON_PI_DEBT_KINDS: frozenset[str] = frozenset({
    "unmapped_yet",
    "surface_inner_split",
    "polysemy_meta_fork",
    "fw1_finite_log_boundary",
    "negated_s1_anchor",
    "mode_isolation_violation",
    "horizon_scope_conflict",
    "normative_boundary",
    "isolated_reading",
    "horizon_shift_invalidation",
})

_NODE_OP7_WORKER_SCRIPT: str = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [trianglePath, hostPath, elabPath] = process.argv.slice(2);
const { invokeWasm } = await import(pathToFileURL(trianglePath).href);
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const elabBytes = readFileSync(elabPath);
const elabMod = new WebAssembly.Module(elabBytes);
const elabImports = WebAssembly.Module.imports(elabMod);
if (elabImports.length !== 0) {
  throw new Error(`daoli_elab_wasm.wasm must have 0 imports, got ${elabImports.length}`);
}
scanZeroFloatWasm(elabBytes, 'daoli_elab_wasm.wasm');

const utf8 = new TextDecoder('utf-8', { fatal: true });
let buf = Buffer.alloc(0);
process.stdin.on('data', (chunk) => {
  buf = buf.length ? Buffer.concat([buf, chunk]) : chunk;
  let nl;
  while ((nl = buf.indexOf(0x0a)) !== -1) {
    const line = buf.subarray(0, nl).toString('utf8').trim();
    buf = buf.subarray(nl + 1);
    if (!line) continue;
    let out;
    try {
      const req = JSON.parse(line);
      const op = Number.isInteger(req.op) ? req.op : 7;
      const payload = typeof req.payload === 'string' ? req.payload : JSON.stringify(req.payload || {});
      const raw = invokeWasm(elabMod, op, Buffer.from(payload, 'utf8'));
      const parsed = JSON.parse(utf8.decode(raw));
      out = { id: req.id ?? null, wasm_result: parsed };
    } catch (err) {
      out = {
        id: null,
        wasm_result: {
          ok: false,
          verdict: 'REJECTED',
          code: 'E-WASM-BRIDGE',
          detail: String(err && err.message ? err.message : err),
        },
      };
    }
    process.stdout.write(`${JSON.stringify(out)}\n`);
  }
});
"""


def _reject_float_recursive(value: Any, context: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int or exact discrete values")
    if isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float_recursive(k, context)
            _reject_float_recursive(v, context)
    elif isinstance(value, (list, tuple, set, frozenset)):
        for item in value:
            _reject_float_recursive(item, context)


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _resolve_node_bin() -> str | None:
    env_node = os.environ.get("DAOLI_NODE_BIN")
    if env_node and os.access(env_node, os.X_OK):
        return env_node
    found = shutil.which("node")
    if found:
        return found
    for prefix in ("/opt/homebrew/bin/node", "/usr/local/bin/node"):
        cand = Path(prefix)
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    return None


def _resolve_elab_wasm_path(repo_root: Path | None = None) -> Path | None:
    env_path = os.environ.get("DAOLI_ELAB_WASM")
    if env_path:
        p = Path(env_path)
        if p.is_file():
            return p
    root = repo_root if repo_root is not None else _repo_root()
    candidates = [
        root / "daoli-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_elab_wasm.wasm",
        root / "daoli-wasm" / "web" / "dist" / "daoli_elab_wasm.wasm",
    ]
    try:
        target_dir = resolve_wasm_target_dir(root)
        candidates.append(target_dir / "wasm32-unknown-unknown" / "release" / "daoli_elab_wasm.wasm")
    except FileNotFoundError:
        pass
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def _mode_dict(kind: str, level: int = 0) -> dict[str, Any]:
    if kind not in ("li", "yan", "yuan", "du"):
        raise ValueError(f"Invalid FiberMode kind: {kind!r}")
    if not isinstance(level, int) or isinstance(level, bool) or level < 0:
        raise ValueError(f"FiberMode level must be non-negative int, got {level!r}")
    if kind != "li" and level != 0:
        raise ValueError(f"Non-li FiberMode {kind!r} must have level 0")
    return {"kind": kind, "level": level}


def _mode_from_stratum(stratum: str, level: int = 0) -> dict[str, Any]:
    if stratum == "S2":
        return _mode_dict("yan", 0)
    if stratum == "S3":
        return _mode_dict("yuan", 0)
    if stratum == "U":
        return _mode_dict("du", 0)
    if stratum.startswith("S1@"):
        try:
            lvl = int(stratum.split("@", 1)[1])
        except ValueError:
            lvl = level
        return _mode_dict("li", lvl)
    return _mode_dict("li", level)


def _stratum_label(mode: Mapping[str, Any]) -> str:
    kind = str(mode.get("kind", "li"))
    level = int(mode.get("level", 0))
    if kind == "li":
        return "S1" if level == 0 else f"S1@{level}"
    if kind == "yan":
        return "S2"
    if kind == "yuan":
        return "S3"
    return "U"


def _strict_quote_ok(v: int, n: int) -> bool:
    return v < n


def mode_hom(a: Mapping[str, Any], b: Mapping[str, Any]) -> bool:
    """Exact Python mirror of ``daoli_elab::fiber_ir::FiberMode::mode_hom`` / ``WenLi.Laws.ModeHom``."""
    ka, la = str(a.get("kind", "li")), int(a.get("level", 0))
    kb, lb = str(b.get("kind", "li")), int(b.get("level", 0))
    if ka == "li" and kb == "li":
        return la <= lb
    if ka == "li" and kb == "yan":
        return True
    return ka == kb and ka in ("yan", "yuan", "du")


def _sanitize_wen_binder_name(raw: str, used: set[str]) -> str:
    chars: list[str] = []
    for ch in raw:
        if ch.isalnum() or ch == "_":
            chars.append(ch)
        elif chars and chars[-1] != "_":
            chars.append("_")
    while chars and chars[-1] == "_":
        chars.pop()
    base = "".join(chars)
    if not base or ("0" <= base[0] <= "9"):
        base = "debt" if not base else f"d_{base}"
    candidate = base
    idx = 2
    while candidate in used:
        candidate = f"{base}_{idx}"
        idx += 1
    used.add(candidate)
    return candidate


def _debt_is_open(debt: Mapping[str, Any]) -> bool:
    return debt.get("resolved_by") is None


def _debt_is_blocking_non_pi_kind(debt: Mapping[str, Any]) -> bool:
    kind = str(debt.get("kind", ""))
    slot = str(debt.get("slot", ""))
    return kind in _NON_PI_DEBT_KINDS or slot == "?op_如" or slot.startswith("?op_如")


def _debt_is_clean_s1(debt: Mapping[str, Any]) -> bool:
    mode = debt.get("mode")
    if isinstance(mode, Mapping):
        kind = str(mode.get("kind", "li"))
    else:
        kind = "li" if str(debt.get("stratum", "S1")).startswith("S1") else str(debt.get("stratum", ""))
    return kind == "li" and not _debt_is_blocking_non_pi_kind(debt)


def to_pi_prefix_wen(debts: Sequence[Mapping[str, Any]]) -> str:
    """Generate valid Classical Wen ``∀`` binders matching ``DebtTelescope::to_pi_prefix_wen``."""
    used: set[str] = set()
    binders: list[str] = []
    for d in debts:
        if _debt_is_open(d) and _debt_is_clean_s1(d):
            name = _sanitize_wen_binder_name(str(d.get("slot", "debt")), used)
            ty = str(d.get("ty_expr", "命")).strip() or "命"
            binders.append(f"({name} : {ty})")
    if not binders:
        return ""
    return f"∀ {' '.join(binders)}, "


def _verify_acyclic_debts(debts: Sequence[Mapping[str, Any]]) -> tuple[bool, str]:
    adj: dict[str, list[str]] = {}
    for d in debts:
        slot = str(d.get("slot", ""))
        deps = [str(x) for x in d.get("depends_on", ())]
        if slot in deps:
            return False, f"E_CIRCULAR_DISCHARGE: self-dependency on debt slot '{slot}'"
        adj[slot] = deps
    state: dict[str, int] = {}

    def dfs(node: str) -> tuple[bool, str]:
        st = state.get(node, 0)
        if st == 1:
            return False, f"E_CIRCULAR_DISCHARGE: cycle detected involving debt slot '{node}'"
        if st == 2:
            return True, ""
        state[node] = 1
        for dep in adj.get(node, ()):
            if dep in adj:
                ok, msg = dfs(dep)
                if not ok:
                    return False, msg
        state[node] = 2
        return True, ""

    for slot in adj:
        if state.get(slot, 0) == 0:
            ok, msg = dfs(slot)
            if not ok:
                return False, msg
    return True, ""


def _read_attr_or_key(obj: Any, name: str, default: Any = None) -> Any:
    if isinstance(obj, Mapping):
        return obj.get(name, default)
    return getattr(obj, name, default)


def _canonicalize_slot_dispatches(raw_items: Sequence[Any] | None) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for item in raw_items or ():
        if not isinstance(item, Mapping):
            continue
        stratum = str(item.get("stratum", "S1"))
        forbid = bool(item.get("forbid_lean_anchors", False)) or stratum in ("S3", "U")
        anchors = [] if forbid else [str(a) for a in (item.get("lean_anchors") or ())]
        out.append({
            "position": int(item.get("position", 0)),
            "glyph": str(item.get("glyph", "")),
            "surface": str(item.get("surface", "")),
            "slot": item.get("slot"),
            "sense_id": item.get("sense_id"),
            "stratum": stratum,
            "operator": str(item.get("operator", "")),
            "desugar_kind": str(item.get("desugar_kind", "")),
            "forbid_lean_anchors": forbid,
            "lean_anchors": anchors,
            "resolution_kind": str(item.get("resolution_kind", "slotted")),
            "rule_reason": str(item.get("rule_reason", "")),
            "rule2_empirical_boundary": bool(item.get("rule2_empirical_boundary", False)),
        })
    return out


def to_fiber_ir(
    eval_result: Any,
    *,
    close_debts_with_pi: bool = False,
) -> dict[str, Any]:
    """Emit the canonical ``wenli-fiber-ir-v1`` JSON payload consumed by ``daoli-elab::fiber_ir``."""
    _reject_float_recursive(
        eval_result if isinstance(eval_result, Mapping) else {
            "status": _read_attr_or_key(eval_result, "status"),
            "epistemic_l1": _read_attr_or_key(eval_result, "epistemic_l1"),
            "verdict_kind": _read_attr_or_key(eval_result, "verdict_kind"),
            "mode_base": _read_attr_or_key(eval_result, "mode_base"),
            "mode_level": _read_attr_or_key(eval_result, "mode_level"),
            "debts": _read_attr_or_key(eval_result, "debts", []),
            "unmapped_tokens": _read_attr_or_key(eval_result, "unmapped_tokens", []),
            "bridge_audit": _read_attr_or_key(eval_result, "bridge_audit", {}),
        },
        "to_fiber_ir",
    )

    mode_base = str(_read_attr_or_key(eval_result, "mode_base", "li"))
    mode_level = int(_read_attr_or_key(eval_result, "mode_level", 0))
    mode = _mode_dict(mode_base, mode_level)
    verdict_kind = str(_read_attr_or_key(eval_result, "verdict_kind", "DingV"))
    epistemic_l1 = str(_read_attr_or_key(eval_result, "epistemic_l1", "定"))
    raw_debts = list(_read_attr_or_key(eval_result, "debts", ()) or ())
    unmapped = [str(x) for x in (_read_attr_or_key(eval_result, "unmapped_tokens", ()) or ())]
    bridge_audit = dict(_read_attr_or_key(eval_result, "bridge_audit", {}) or {})
    formal_s1_schema = bridge_audit.get("formal_s1_schema")
    if formal_s1_schema is not None:
        formal_s1_schema = str(formal_s1_schema)

    if verdict_kind == "StepRetired":
        static_kind = "QueV" if raw_debts else "LueV"
    elif verdict_kind in ("DingV", "LueV", "QueV", "EmptyV", "FalseV"):
        static_kind = verdict_kind
    else:
        static_kind = "QueV"

    lue_guards: list[dict[str, Any]] = []
    ctx_horizon = str(bridge_audit.get("context_horizon") or "")
    for cal in bridge_audit.get("calibrated_edges", ()) or ():
        hg = cal.get("horizon_guard", {}) or {}
        active = bool(cal.get("active_in_horizon", True))
        scope = str(hg.get("scope") or cal.get("edge_id") or "境")
        lue_guards.append({
            "scope": scope,
            "predicate": str(hg.get("predicate") or cal.get("target") or ""),
            "requires_probe": not active,
            "invalidated_by_horizons": [str(x) for x in hg.get("invalidated_by_horizons", ())],
            "active_horizon": ctx_horizon or scope,
            "closed": active,
            "mode": _mode_dict("yan", 0),
        })
    if static_kind == "LueV" and not lue_guards and mode_base == "yan":
        lue_guards.append({
            "scope": ctx_horizon or "境:经验默认",
            "predicate": str(_read_attr_or_key(eval_result, "surface_summary", "empirical_lue")),
            "requires_probe": False,
            "invalidated_by_horizons": [],
            "active_horizon": ctx_horizon or "境:经验默认",
            "closed": True,
            "mode": _mode_dict("yan", 0),
        })

    retired_steps: list[dict[str, Any]] = []
    for rw in bridge_audit.get("retired_witnesses", ()) or ():
        retired_steps.append({
            "predicate": str(rw.get("prior", "")),
            "step_label": str(rw.get("step_id", "")),
            "footprint": [str(x) for x in rw.get("footprint", ())],
        })

    debts: list[dict[str, Any]] = []
    for d in raw_debts:
        d_kind = str(d.get("kind", "missing_premise"))
        d_stratum = str(d.get("stratum", "S1"))
        d_mode = _mode_from_stratum(d_stratum)
        default_ty = "Ctx" if formal_s1_schema == "p3_gluing_pi_closed" else "命"
        is_clean_pi = (
            bool(close_debts_with_pi)
            and d_mode["kind"] == "li"
            and d_kind not in _NON_PI_DEBT_KINDS
            and formal_s1_schema in _FORMAL_S1_PI_SCHEMAS
        )
        debts.append({
            "slot": str(d.get("slot", "?debt")),
            "kind": d_kind,
            "ty_expr": str(d.get("ty_expr") or default_ty),
            "mode": d_mode,
            "depends_on": [str(x) for x in d.get("depends_on", ())],
            "requires_probe": bool(d.get("requires_probe", not is_clean_pi)),
            "auto_pi_close": bool(d.get("auto_pi_close", is_clean_pi)),
            "resolved_by": d.get("resolved_by"),
            "constraint": str(d.get("constraint", "")),
        })

    meta_forks = [
        str(mf.get("bracket") or mf.get("locus") or "")
        for mf in (bridge_audit.get("meta_forks", ()) or ())
    ]
    has_s2_provenance = bool(
        bridge_audit.get("s2_provenance_hashes") or bridge_audit.get("calibrated_edges")
    )
    quote_level: int | None = 0 if (mode_base == "li" and mode_level >= 1) else None
    ambient_level: int = mode_level if mode_base == "li" else 0
    unit_id = formal_s1_schema or "wenli_unit"
    raw_slots = bridge_audit.get("slot_dispatches")
    if raw_slots is None:
        raw_slots = _read_attr_or_key(eval_result, "slot_dispatches", ())
    slot_dispatches = _canonicalize_slot_dispatches(raw_slots)

    return {
        "schema": FIBER_IR_SCHEMA,
        "unit_id": unit_id,
        "mode": mode,
        "mode_stratum": _stratum_label(mode),
        "epistemic": epistemic_l1,
        "fiber_kind": static_kind,
        "quote_level": quote_level,
        "ambient_level": ambient_level,
        "unmapped_tokens": unmapped,
        "lue_guards": lue_guards,
        "retired_steps": retired_steps,
        "debts": debts,
        "meta_forks": meta_forks,
        "has_s2_provenance": has_s2_provenance,
        "auto_pi_close": bool(close_debts_with_pi),
        "formal_s1_schema": formal_s1_schema,
        "slot_dispatches": slot_dispatches,
    }


def _canonicalize_fiber_ir(unit: Mapping[str, Any]) -> dict[str, Any]:
    mode_raw = unit.get("mode")
    if isinstance(mode_raw, Mapping):
        mode = _mode_dict(str(mode_raw.get("kind", "li")), int(mode_raw.get("level", 0)))
    else:
        mode = _mode_dict(str(unit.get("mode_base", "li")), int(unit.get("mode_level", 0)))

    debts: list[dict[str, Any]] = []
    for d in unit.get("debts", ()) or ():
        dm = d.get("mode")
        if isinstance(dm, Mapping):
            dmode = _mode_dict(str(dm.get("kind", "li")), int(dm.get("level", 0)))
        else:
            dmode = _mode_from_stratum(str(d.get("stratum", "S1")))
        debts.append({
            "slot": str(d["slot"]),
            "kind": str(d.get("kind", "missing_premise")),
            "ty_expr": str(d.get("ty_expr") or "命"),
            "mode": dmode,
            "depends_on": [str(x) for x in d.get("depends_on", ())],
            "requires_probe": bool(d.get("requires_probe", False)),
            "auto_pi_close": bool(d.get("auto_pi_close", False)),
            "resolved_by": d.get("resolved_by"),
            "constraint": str(d.get("constraint", "")),
        })

    lue_guards: list[dict[str, Any]] = []
    for g in unit.get("lue_guards", ()) or ():
        gm = g.get("mode")
        gmode = _mode_dict(str(gm.get("kind", "yan")), int(gm.get("level", 0))) if isinstance(gm, Mapping) else _mode_dict("yan", 0)
        lue_guards.append({
            "scope": str(g["scope"]),
            "predicate": str(g.get("predicate", "")),
            "requires_probe": bool(g.get("requires_probe", False)),
            "invalidated_by_horizons": [str(x) for x in g.get("invalidated_by_horizons", ())],
            "active_horizon": str(g.get("active_horizon", "")),
            "closed": bool(g.get("closed", True)),
            "mode": gmode,
        })

    retired_steps: list[dict[str, Any]] = []
    for rs in unit.get("retired_steps", ()) or ():
        retired_steps.append({
            "predicate": str(rs["predicate"]),
            "step_label": str(rs["step_label"]),
            "footprint": [str(x) for x in rs.get("footprint", ())],
        })

    fk_raw = str(unit.get("fiber_kind", "DingV"))
    if fk_raw == "StepRetired":
        fk_raw = "QueV" if any(_debt_is_open(d) for d in debts) else "LueV"

    ep = unit.get("epistemic")
    if ep is None:
        ep = {
            "DingV": "定",
            "FalseV": "定",
            "LueV": "略",
            "QueV": "缺",
            "EmptyV": "缺",
        }.get(fk_raw, "缺")

    return {
        "schema": FIBER_IR_SCHEMA,
        "unit_id": str(unit.get("unit_id", "wenli_unit")),
        "mode": mode,
        "mode_stratum": _stratum_label(mode),
        "epistemic": str(ep),
        "fiber_kind": fk_raw,
        "quote_level": unit.get("quote_level"),
        "ambient_level": unit.get("ambient_level"),
        "unmapped_tokens": [str(x) for x in unit.get("unmapped_tokens", ())],
        "lue_guards": lue_guards,
        "retired_steps": retired_steps,
        "debts": debts,
        "meta_forks": [str(x) for x in unit.get("meta_forks", ())],
        "has_s2_provenance": bool(unit.get("has_s2_provenance", False)),
        "auto_pi_close": bool(unit.get("auto_pi_close", False)),
        "formal_s1_schema": unit.get("formal_s1_schema"),
        "slot_dispatches": _canonicalize_slot_dispatches(unit.get("slot_dispatches", ())),
    }


def _telescope_json(debts: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    open_cnt = sum(1 for d in debts if _debt_is_open(d))
    all_clean = all(_debt_is_clean_s1(d) for d in debts if _debt_is_open(d))
    return {
        "slots": list(debts),
        "open_count": open_cnt,
        "all_open_clean_s1": all_clean,
        "pi_prefix_wen": to_pi_prefix_wen(debts),
        "preserved_count": 0,
        "safely_omitted_count": 0,
    }


def inspect_fiber_ir_python(fiber_ir: Mapping[str, Any]) -> dict[str, Any]:
    """Deterministic Python parity implementation of ``SealGate::inspect``."""
    _reject_float_recursive(fiber_ir, "inspect_fiber_ir_python")
    u = _canonicalize_fiber_ir(fiber_ir)
    debts = u["debts"]
    open_debts = [d for d in debts if _debt_is_open(d)]

    def _resp(
        *,
        verdict: str,
        code: str,
        detail: str,
        sealable: bool,
        pi_closed: bool = False,
        pi_prefix_wen: str = "",
        closed_debt_slots: list[str] | None = None,
        debt_telescope: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        out: dict[str, Any] = {
            "ok": True,
            "action": "inspect",
            "verdict": verdict,
            "code": code,
            "detail": detail,
            "sealable": sealable,
            "pi_closed": pi_closed,
            "pi_prefix_wen": pi_prefix_wen,
            "closed_debt_slots": closed_debt_slots or [],
            "open_debt_count": len(open_debts),
            "all_open_clean_s1": all(_debt_is_clean_s1(d) for d in open_debts),
            "fiber_ir": u,
        }
        if debt_telescope is not None:
            out["debt_telescope"] = debt_telescope
        return out

    acyclic_ok, acyclic_msg = _verify_acyclic_debts(debts)
    if not acyclic_ok:
        return _resp(verdict="REFUSED", code="E_CIRCULAR_DISCHARGE", detail=acyclic_msg, sealable=False)

    mode_kind = u["mode"]["kind"]
    if mode_kind == "du" or any(d["mode"]["kind"] == "du" for d in open_debts):
        return _resp(
            verdict="REFUSED",
            code="E-READ-IMPORT",
            detail="读[U] isolated gloss cannot seal into S1 DCERT\\x01",
            sealable=False,
        )

    if mode_kind == "yuan" or any(d["mode"]["kind"] == "yuan" for d in open_debts):
        return _resp(
            verdict="REFUSED",
            code="E-SEAL-S3-NORMATIVE",
            detail="独 ⊭: S3 normative stance cannot seal into S1",
            sealable=False,
        )

    if (
        "如" in u["unmapped_tokens"]
        or u["unmapped_tokens"]
        or any(
            d["kind"] == "unmapped_yet" or d["slot"] == "?op_如" or d["slot"].startswith("?op_如")
            for d in open_debts
        )
    ):
        return _resp(
            verdict="REFUSED",
            code="E-SEAL-UNMAPPED-RU",
            detail="Rule 2 guard: unmapped_yet `如` (?op_如) cannot be guessed or sealed into S1",
            sealable=False,
        )

    if u["retired_steps"]:
        return _resp(
            verdict="REFUSED",
            code="E-SEAL-STEP-RETIRED",
            detail=f"StepRetired (退) active ({len(u['retired_steps'])} retired step(s)) cannot seal directly into S1",
            sealable=False,
        )

    if any(not g["closed"] for g in u["lue_guards"]):
        return _resp(
            verdict="REFUSED",
            code="E-SEAL-UNCLOSED-LUE",
            detail="unclosed LueGuard (略(境) reopened or unprobed) refuses S1 sealing",
            sealable=False,
        )

    if (
        mode_kind == "yan"
        or u["has_s2_provenance"]
        or any(g["mode"]["kind"] == "yan" for g in u["lue_guards"])
        or any(d["mode"]["kind"] == "yan" for d in open_debts)
    ):
        return _resp(
            verdict="REFUSED",
            code="E-SEAL-S2-EMPIRICAL",
            detail=f"验 ⊭ ({OVERALL_FW1_CERTIFICATION}): S2 empirical claims stay strictly outside S1 DCERT\\x01",
            sealable=False,
        )

    if u["fiber_kind"] == "LueV":
        return _resp(
            verdict="REFUSED",
            code="E-SEAL-UNCLOSED-LUE",
            detail="LueV (略(境)) requires explicit closure before S1 sealing",
            sealable=False,
        )

    if u["quote_level"] is not None:
        q = int(u["quote_level"])
        amb = int(u["ambient_level"]) if u["ambient_level"] is not None else int(u["mode"]["level"])
        if not _strict_quote_ok(q, amb):
            return _resp(
                verdict="REFUSED",
                code="E-WALL4-STRATA",
                detail=f"E-WALL4-STRATA: StrictQuote requires quote_level < ambient_level, got v={q}, n={amb}",
                sealable=False,
            )

    if u["fiber_kind"] in ("FalseV", "EmptyV"):
        return _resp(
            verdict="REFUSED",
            code="E-SEAL-CONFLICT",
            detail=f"Conflict guard: {u['fiber_kind']} (⊥) cannot seal into S1",
            sealable=False,
        )

    if u["meta_forks"]:
        return _resp(
            verdict="NEEDS_PROBE",
            code="E-OPEN-LOCUS",
            detail=f"MetaFork ambiguity {', '.join(u['meta_forks'])} violates p=id and requires disambiguation probe",
            sealable=False,
            pi_prefix_wen=to_pi_prefix_wen(debts),
            debt_telescope=_telescope_json(debts),
        )

    if open_debts:
        all_clean = all(_debt_is_clean_s1(d) for d in open_debts)
        all_pi_ok = (
            u["auto_pi_close"]
            and all_clean
            and all((not d["requires_probe"]) or d["auto_pi_close"] for d in open_debts)
        )
        if not all_pi_ok:
            return _resp(
                verdict="NEEDS_PROBE",
                code="E-OPEN-LOCUS",
                detail=f"{len(open_debts)} open debt(s) require 探 probe or clean S1 auto_pi_close",
                sealable=False,
                pi_prefix_wen=to_pi_prefix_wen(debts),
                debt_telescope=_telescope_json(debts),
            )
        return _resp(
            verdict="SEALABLE_S1",
            code="OK",
            detail="eligible for S1 Pi-closed DCERT\\x01 sealing",
            sealable=True,
            pi_closed=True,
            pi_prefix_wen=to_pi_prefix_wen(debts),
            closed_debt_slots=[d["slot"] for d in open_debts],
        )

    if u["fiber_kind"] == "QueV":
        return _resp(
            verdict="NEEDS_PROBE",
            code="E-OPEN-LOCUS",
            detail="QueV verdict requires probe resolution before S1 sealing",
            sealable=False,
            debt_telescope=_telescope_json(debts),
        )

    return _resp(
        verdict="SEALABLE_S1",
        code="OK",
        detail="eligible for direct S1 DCERT\\x01 sealing",
        sealable=True,
        pi_closed=False,
    )


def shift_horizon_python(fiber_ir: Mapping[str, Any], new_horizon: str) -> dict[str, Any]:
    """Deterministic Python parity implementation of ``FiberUnit::shift_horizon`` (``shift_reopens_que``)."""
    _reject_float_recursive(fiber_ir, "shift_horizon_python")
    u = _canonicalize_fiber_ir(fiber_ir)
    reopened = False
    spawned: list[dict[str, Any]] = []
    for g in u["lue_guards"]:
        g["active_horizon"] = str(new_horizon)
        hit = bool(new_horizon) and any(
            bool(tok) and (new_horizon == tok or tok in new_horizon)
            for tok in g["invalidated_by_horizons"]
        )
        if hit:
            reopened = True
            g["closed"] = False
            g["requires_probe"] = True
            spawned.append({
                "slot": f"?horizon_shift:{g['scope']}",
                "kind": "horizon_shift_invalidation",
                "ty_expr": "命",
                "mode": dict(g["mode"]),
                "depends_on": [],
                "requires_probe": True,
                "auto_pi_close": False,
                "resolved_by": None,
                "constraint": f"shift_reopens_que: '{g['scope']}' ({g['predicate']}) invalidated by '{new_horizon}'",
            })
    for debt in spawned:
        existing_idx = next((i for i, d in enumerate(u["debts"]) if d["slot"] == debt["slot"]), None)
        if existing_idx is None:
            u["debts"].append(debt)
        else:
            u["debts"][existing_idx] = debt
    if reopened:
        u["fiber_kind"] = "QueV"
        u["epistemic"] = "缺"
    open_cnt = sum(1 for d in u["debts"] if _debt_is_open(d))
    return {
        "ok": True,
        "action": "shift_horizon",
        "reopened": reopened,
        "trigger": "shift_reopens_que" if reopened else "horizon_preserved",
        "verdict": "NEEDS_PROBE" if reopened else "HORIZON_PRESERVED",
        "open_debt_count": open_cnt,
        "fiber_ir": u,
    }


def discharge_probe_python(
    fiber_ir: Mapping[str, Any],
    target_slot: str,
    probe_witness: str,
) -> dict[str, Any]:
    """Deterministic Python parity implementation of ``FiberUnit::discharge_probe`` (``ProbeSubst``)."""
    _reject_float_recursive(fiber_ir, "discharge_probe_python")
    if not target_slot.strip() or not probe_witness.strip():
        return {
            "ok": False,
            "verdict": "REJECTED",
            "code": "E-FIBER-PROBE",
            "detail": "target_slot and probe_witness must be non-empty",
        }
    u = _canonicalize_fiber_ir(fiber_ir)
    acyclic_ok, acyclic_msg = _verify_acyclic_debts(u["debts"])
    if not acyclic_ok:
        return {
            "ok": False,
            "verdict": "REJECTED",
            "code": "E_CIRCULAR_DISCHARGE",
            "detail": acyclic_msg,
        }
    discharged = False
    for d in u["debts"]:
        if d["slot"] == target_slot:
            if d["kind"] == "unmapped_yet" or d["slot"] == "?op_如" or d["slot"].startswith("?op_如"):
                return {
                    "ok": False,
                    "verdict": "REJECTED",
                    "code": "E-FIBER-PROBE",
                    "detail": f"E-SEAL-UNMAPPED-RU: Rule 2 forbids discharging unmapped_yet slot '{target_slot}'",
                }
            if probe_witness == target_slot:
                return {
                    "ok": False,
                    "verdict": "REJECTED",
                    "code": "E_CIRCULAR_DISCHARGE",
                    "detail": f"E_CIRCULAR_DISCHARGE: probe_witness cannot reference its own slot '{target_slot}'",
                }
            d["resolved_by"] = probe_witness
            d["requires_probe"] = False
            discharged = True
            break
    for g in u["lue_guards"]:
        if g["scope"] == target_slot or g["predicate"] == target_slot or f"?horizon_shift:{g['scope']}" == target_slot:
            g["closed"] = True
            g["requires_probe"] = False
            discharged = True
    open_cnt = sum(1 for d in u["debts"] if _debt_is_open(d))
    if (
        discharged
        and open_cnt == 0
        and all(g["closed"] for g in u["lue_guards"])
        and not u["retired_steps"]
        and not u["unmapped_tokens"]
        and not u["meta_forks"]
        and u["fiber_kind"] not in ("FalseV", "EmptyV")
    ):
        u["fiber_kind"] = "DingV"
        u["epistemic"] = "定"
    return {
        "ok": True,
        "action": "discharge_probe",
        "discharged": discharged,
        "target_slot": target_slot,
        "verdict": "DISCHARGED" if discharged else "NO_MATCHING_SLOT",
        "open_debt_count": open_cnt,
        "fiber_ir": u,
    }


class FiberIRWasmClient:
    """Persistent Node 23 (``--no-maglev``) client invoking ``daoli_elab_wasm.wasm`` ``op = 7``."""

    def __init__(
        self,
        *,
        repo_root: Path | None = None,
        timeout_seconds: int = DEFAULT_NODE_TIMEOUT_SECONDS,
    ) -> None:
        self.repo_root: Path = repo_root if repo_root is not None else _repo_root()
        self.timeout_seconds: int = int(timeout_seconds)
        self.elab_path: Path | None = _resolve_elab_wasm_path(self.repo_root)
        self.triangle_path: Path = self.repo_root / "daoli-wasm" / "wen-kernel" / "triangle_verify.mjs"
        self.host_path: Path = self.repo_root / "daoli-wasm" / "runtime" / "daoli_host.mjs"
        self.node_bin: str | None = _resolve_node_bin()
        self._lock = threading.RLock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._buf = bytearray()
        self._seq: int = 0
        self._op7_supported: bool | None = None

    def available(self) -> bool:
        return bool(
            self.node_bin is not None
            and self.elab_path is not None
            and self.elab_path.is_file()
            and self.triangle_path.is_file()
            and self.host_path.is_file()
        )

    def _spawn(self) -> subprocess.Popen[bytes]:
        if not self.available():
            raise RuntimeError("daoli_elab_wasm.wasm or Node 23 is unavailable")
        self._buf.clear()
        proc = subprocess.Popen(
            [
                str(self.node_bin),
                "--no-maglev",
                "--input-type=module",
                "-e",
                _NODE_OP7_WORKER_SCRIPT,
                "fiber-ir-bridge",
                str(self.triangle_path),
                str(self.host_path),
                str(self.elab_path),
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=str(self.repo_root),
        )
        self._proc = proc
        return proc

    def close(self) -> None:
        with self._lock:
            proc = self._proc
            self._proc = None
            self._buf.clear()
            if proc is None:
                return
            try:
                if proc.stdin is not None:
                    proc.stdin.close()
            except OSError:
                pass
            if proc.poll() is None:
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.terminate()
                    try:
                        proc.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
            for stream in (proc.stdout, proc.stderr):
                if stream is not None:
                    try:
                        stream.close()
                    except OSError:
                        pass

    def _read_line(self, proc: subprocess.Popen[bytes]) -> bytes:
        stdout = proc.stdout
        if stdout is None:
            raise RuntimeError("FiberIR Node stdout closed")
        fd = stdout.fileno()
        sel = selectors.DefaultSelector()
        sel.register(fd, selectors.EVENT_READ)
        try:
            while True:
                nl = self._buf.find(b"\n")
                if nl != -1:
                    line = bytes(self._buf[:nl])
                    del self._buf[: nl + 1]
                    return line
                events = sel.select(timeout=self.timeout_seconds)
                if not events:
                    raise TimeoutError(f"FiberIR WASM call timed out after {self.timeout_seconds}s")
                chunk = os.read(fd, _READ_CHUNK_BYTES)
                if not chunk:
                    stderr_msg = ""
                    if proc.stderr is not None:
                        try:
                            stderr_msg = proc.stderr.read().decode("utf-8", "replace").strip()
                        except OSError:
                            stderr_msg = ""
                    raise RuntimeError(stderr_msg or "FiberIR Node process terminated unexpectedly")
                self._buf.extend(chunk)
        finally:
            sel.close()

    def call_op(self, op: int, payload: Mapping[str, Any] | str) -> dict[str, Any]:
        _reject_float_recursive(payload, "FiberIRWasmClient.call_op")
        with self._lock:
            proc = self._proc
            if proc is None or proc.poll() is not None:
                proc = self._spawn()
            if proc.stdin is None:
                raise RuntimeError("FiberIR Node stdin closed")
            self._seq += 1
            msg = json.dumps(
                {"id": self._seq, "op": op, "payload": payload},
                ensure_ascii=False,
                separators=(",", ":"),
            ).encode("utf-8") + b"\n"
            try:
                proc.stdin.write(msg)
                proc.stdin.flush()
                raw = self._read_line(proc)
            except Exception:
                self.close()
                raise
            resp = json.loads(raw.decode("utf-8"))
            return dict(resp.get("wasm_result", resp))

    def supports_op7(self) -> bool:
        if not self.available():
            return False
        if self._op7_supported is not None:
            return self._op7_supported
        try:
            probe = self.call_op(
                7,
                {
                    "action": "inspect",
                    "fiber_ir": {
                        "unit_id": "_probe",
                        "mode": {"kind": "li", "level": 0},
                        "fiber_kind": "DingV",
                    },
                },
            )
            self._op7_supported = probe.get("code") != "E-ABI-UNKNOWN-OP"
        except (OSError, RuntimeError, ValueError):
            self._op7_supported = False
        return self._op7_supported


_SHARED_CLIENT_LOCK = threading.Lock()
_SHARED_CLIENT: FiberIRWasmClient | None = None


def get_shared_fiber_ir_client() -> FiberIRWasmClient:
    global _SHARED_CLIENT
    with _SHARED_CLIENT_LOCK:
        if _SHARED_CLIENT is None:
            _SHARED_CLIENT = FiberIRWasmClient()
            atexit.register(_SHARED_CLIENT.close)
        return _SHARED_CLIENT


def _seal_python_parity(
    fiber_ir: Mapping[str, Any],
    source: str,
    *,
    export_lean4: bool = True,
    budget: Mapping[str, int] | None = None,
) -> dict[str, Any]:
    insp = inspect_fiber_ir_python(fiber_ir)
    u = insp["fiber_ir"]
    if not insp["sealable"]:
        out = {
            "ok": False,
            "action": "seal",
            "verdict": insp["verdict"],
            "code": insp["code"],
            "detail": insp["detail"],
            "fiber_ir": u,
        }
        if "debt_telescope" in insp:
            out["debt_telescope"] = insp["debt_telescope"]
            out["pi_prefix_wen"] = insp["pi_prefix_wen"]
        return out

    if not source.strip():
        return {
            "ok": False,
            "action": "seal",
            "verdict": "REFUSED",
            "code": "E-ELAB-SYNTAX",
            "detail": "empty source cannot compile to S1 DCERT\\x01",
            "fiber_ir": u,
        }

    effective_source = source
    if insp["pi_closed"] and "{{PI_PREFIX}}" in effective_source:
        effective_source = effective_source.replace("{{PI_PREFIX}}", insp["pi_prefix_wen"])

    client = get_shared_fiber_ir_client()
    if client.available():
        op1_req: dict[str, Any] = {
            "source": effective_source,
            "export_lean4": export_lean4,
        }
        if budget is not None:
            op1_req["budget"] = dict(budget)
        res = client.call_op(1, op1_req)
        if not res.get("ok"):
            return {
                "ok": False,
                "action": "seal",
                "verdict": res.get("verdict", "REFUSED"),
                "code": res.get("code", "E-ELAB-SYNTAX"),
                "detail": res.get("detail", ""),
                "fiber_ir": u,
            }
        res["action"] = "seal"
        res["pi_closed"] = insp["pi_closed"]
        res["pi_prefix_wen"] = insp["pi_prefix_wen"]
        res["closed_debt_slots"] = insp["closed_debt_slots"]
        res["effective_source"] = effective_source
        res["fiber_ir"] = u
        return res

    return {
        "ok": False,
        "action": "seal",
        "verdict": "REFUSED",
        "code": "E-WASM-UNAVAILABLE",
        "detail": "daoli_elab_wasm.wasm unavailable for sealing",
        "fiber_ir": u,
    }


def invoke_fiber_ir(
    action: str,
    fiber_ir: Mapping[str, Any],
    *,
    new_horizon: str | None = None,
    target_slot: str | None = None,
    probe_witness: str | None = None,
    source: str | None = None,
    export_lean4: bool = True,
    budget: Mapping[str, int] | None = None,
    prefer_wasm: bool = True,
) -> dict[str, Any]:
    """Invoke `FiberIR` operation via WASM `op = 7` when available, with 1-to-1 Python parity fallback."""
    _reject_float_recursive(fiber_ir, "invoke_fiber_ir.fiber_ir")
    if budget is not None:
        _reject_float_recursive(budget, "invoke_fiber_ir.budget")

    canon = _canonicalize_fiber_ir(fiber_ir)
    if prefer_wasm:
        client = get_shared_fiber_ir_client()
        if client.supports_op7():
            req: dict[str, Any] = {
                "action": action,
                "fiber_ir": canon,
            }
            if new_horizon is not None:
                req["new_horizon"] = new_horizon
            if target_slot is not None:
                req["target_slot"] = target_slot
            if probe_witness is not None:
                req["probe_witness"] = probe_witness
            if source is not None:
                req["source"] = source
            if action == "seal":
                req["export_lean4"] = bool(export_lean4)
                if budget is not None:
                    req["budget"] = dict(budget)
            return client.call_op(7, req)

    if action == "inspect":
        return inspect_fiber_ir_python(canon)
    if action == "shift_horizon":
        if new_horizon is None:
            return {
                "ok": False,
                "verdict": "REJECTED",
                "code": "E-SCHEMA:MISSING-FIELD",
                "detail": "shift_horizon requires 'new_horizon'",
            }
        return shift_horizon_python(canon, new_horizon)
    if action == "discharge_probe":
        if target_slot is None or probe_witness is None:
            return {
                "ok": False,
                "verdict": "REJECTED",
                "code": "E-SCHEMA:MISSING-FIELD",
                "detail": "discharge_probe requires 'target_slot' and 'probe_witness'",
            }
        return discharge_probe_python(canon, target_slot, probe_witness)
    if action == "seal":
        return _seal_python_parity(
            canon,
            source or "",
            export_lean4=export_lean4,
            budget=budget,
        )
    return {
        "ok": False,
        "verdict": "REJECTED",
        "code": "E-SCHEMA:ACTION",
        "detail": f"unsupported action {action!r}",
    }


def check_seal_via_fiber_ir(
    verdict: Any,
    *,
    close_debts_with_pi: bool = False,
    prefer_wasm: bool = True,
) -> tuple[bool, str]:
    """Enforce all sealing barriers via ``FiberIR`` ``SealGate`` + formal S1 schema check."""
    fiber_ir = to_fiber_ir(verdict, close_debts_with_pi=close_debts_with_pi)
    insp = invoke_fiber_ir("inspect", fiber_ir, prefer_wasm=prefer_wasm)
    if not insp.get("sealable"):
        code = str(insp.get("code", "E-SEAL-REFUSED"))
        detail = str(insp.get("detail", "sealing refused"))
        return False, f"{code}: {detail}"

    bridge_audit = _read_attr_or_key(verdict, "bridge_audit", {}) or {}
    schema = bridge_audit.get("formal_s1_schema")
    if insp.get("pi_closed"):
        if schema not in _FORMAL_S1_PI_SCHEMAS:
            return False, "no_formal_s1_theorem_schema"
        return True, f"OK: S1 Pi-closed conditional seal ({schema})"

    if schema not in _FORMAL_S1_DIRECT_SCHEMAS:
        return False, "no_formal_s1_theorem_schema"
    if schema == "struct_edge_chain" and len(bridge_audit.get("struct_edge_chain", ())) < 3:
        return False, "no_formal_s1_theorem_schema"
    return True, f"OK: S1 DingV exact seal ({schema})"


def seal_verdict_via_fiber_ir(
    verdict: Any,
    source: str,
    *,
    close_debts_with_pi: bool = False,
    export_lean4: bool = True,
    budget: Mapping[str, int] | None = None,
    prefer_wasm: bool = True,
) -> dict[str, Any]:
    """Compile and verify an eligible ``WenLiVerdict`` through ``SealGate`` (`op = 7`)."""
    fiber_ir = to_fiber_ir(verdict, close_debts_with_pi=close_debts_with_pi)
    res = invoke_fiber_ir(
        "seal",
        fiber_ir,
        source=source,
        export_lean4=export_lean4,
        budget=budget,
        prefer_wasm=prefer_wasm,
    )
    if res.get("ok"):
        dcert_list = res.get("dcert") or ()
        dcert_bytes = bytes(int(b) for b in dcert_list)
        if not dcert_bytes.startswith(b"DCERT\x01"):
            raise RuntimeError("SealGate returned payload missing DCERT\\x01 magic header")
        if res.get("goal_origin") != "daoli-goal":
            raise RuntimeError(f"Expected goal_origin == 'daoli-goal', got {res.get('goal_origin')!r}")
    return res


def verify_frozen_kernel_sha256(repo_root: Path | None = None) -> tuple[bool, str]:
    """Verify frozen ``daoli_kernel_wasm.wasm`` byte count and SHA-256 remain unchanged."""
    target_dir = resolve_wasm_target_dir(repo_root)
    frozen_path = target_dir / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm"
    h = hashlib.sha256()
    with frozen_path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    digest = h.hexdigest()
    ok = frozen_path.stat().st_size == FROZEN_KERNEL_BYTES and digest == FROZEN_KERNEL_SHA256
    return ok, digest


__all__ = [
    "FIBER_IR_SCHEMA",
    "FiberIRWasmClient",
    "OVERALL_FW1_CERTIFICATION",
    "check_seal_via_fiber_ir",
    "discharge_probe_python",
    "get_shared_fiber_ir_client",
    "inspect_fiber_ir_python",
    "invoke_fiber_ir",
    "mode_hom",
    "seal_verdict_via_fiber_ir",
    "shift_horizon_python",
    "to_fiber_ir",
    "to_pi_prefix_wen",
    "verify_frozen_kernel_sha256",
]
