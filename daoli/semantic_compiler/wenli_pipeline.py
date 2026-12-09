"""Unified WenLi Compositional Pipeline (`WENLI-FOLD`).

Folds three parallel WenLi subsystems into one composable pipeline:
  Stage 1 (`WENLI5`): Slot-driven 28-glyph / 19-slot dispatch (`slot_fiber_dispatch` / WASM `op = 8`)
  Stage 2 (`WENLI3`): Compositional Classical-Chinese abduction (`daoli_cgg_wasm` Op 17)
                      + optional naming-tree evaluation (`wenli_kernel.evaluate_wenli`)
  Stage 3 (`WENLI4`): Unified canonical `wenli-fiber-ir-v1` lowering (`lower_pipeline_to_fiber_ir`)
  Stage 4 (`WENLI4`): Single sealing authority via `daoli-elab::fiber_ir` `SealGate` (WASM `op = 7`)

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``:
- ZERO bare ``assert`` statements
- ZERO ``float`` literals or floating-point operations
- ZERO hardcoded local user home paths

Hard firewalls (`AGENTS.md` Rules 1, 2):
- ``NEVER_CERTIFIED_BY_FINITE_LOGS`` (`验 ⊭`)
- ``NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`` (`独 ⊭`)
- Monotonic sealing: `unified_sealable` is `True` ONLY when Stage 1, Stage 2,
  and Stage 4 `SealGate` all agree `S1`-clean with zero open blockers.
"""

from __future__ import annotations

import atexit
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import selectors
import shutil
import subprocess
import threading
from typing import Any

from . import fiber_ir_bridge, slot_fiber_dispatch, wenli_kernel
from .ideal_wen_bridge import resolve_wasm_target_dir


PIPELINE_SCHEMA: str = "wenli-unified-pipeline-v1"
FIBER_IR_SCHEMA: str = fiber_ir_bridge.FIBER_IR_SCHEMA
OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_FIREWALL: str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"
DEFAULT_NODE_TIMEOUT_SECONDS: int = 120
_READ_CHUNK_BYTES: int = 65536


_NODE_OP17_WORKER_SCRIPT: str = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [trianglePath, hostPath, cggPath] = process.argv.slice(2);
const { invokeWasm } = await import(pathToFileURL(trianglePath).href);
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const cggBytes = readFileSync(cggPath);
const cggMod = new WebAssembly.Module(cggBytes);
const cggImports = WebAssembly.Module.imports(cggMod);
if (cggImports.length !== 0) {
  throw new Error(`daoli_cgg_wasm.wasm must have 0 imports, got ${cggImports.length}`);
}
scanZeroFloatWasm(cggBytes, 'daoli_cgg_wasm.wasm');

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
      const payload = typeof req.payload === 'string' ? req.payload : JSON.stringify(req.payload || {});
      const raw = invokeWasm(cggMod, 17, Buffer.from(payload, 'utf8'));
      const parsed = JSON.parse(utf8.decode(raw));
      out = { id: req.id ?? null, wasm_result: parsed };
    } catch (err) {
      out = {
        id: null,
        wasm_result: {
          ok: false,
          error: {
            code: 'E-WASM-OP17',
            message: String(err && err.message ? err.message : err),
          },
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


def _canonical_sha256(payload: Mapping[str, Any]) -> str:
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def _dedup_ordered(items: Sequence[str]) -> tuple[str, ...]:
    seen: set[str] = set()
    out: list[str] = []
    for item in items:
        s = str(item)
        if s and s not in seen:
            seen.add(s)
            out.append(s)
    return tuple(out)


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


def _resolve_cgg_wasm_path(repo_root: Path | None = None) -> Path | None:
    env_path = os.environ.get("DAOLI_CGG_WASM")
    if env_path:
        p = Path(env_path)
        if p.is_file():
            return p
    root = repo_root if repo_root is not None else _repo_root()
    candidates = [
        root / "daoli-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm",
        root / "daoli-wasm" / "web" / "dist" / "daoli_cgg_wasm.wasm",
    ]
    try:
        target_dir = resolve_wasm_target_dir(root)
        candidates.append(target_dir / "wasm32-unknown-unknown" / "release" / "daoli_cgg_wasm.wasm")
    except FileNotFoundError:
        pass
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


class WenLiAbduceWasmClient:
    """Persistent Node 23 (``--no-maglev``) client invoking ``daoli_cgg_wasm.wasm`` Op 17."""

    def __init__(
        self,
        *,
        repo_root: Path | None = None,
        timeout_seconds: int = DEFAULT_NODE_TIMEOUT_SECONDS,
    ) -> None:
        self.repo_root: Path = repo_root if repo_root is not None else _repo_root()
        self.timeout_seconds: int = int(timeout_seconds)
        self.cgg_path: Path | None = _resolve_cgg_wasm_path(self.repo_root)
        self.triangle_path: Path = self.repo_root / "daoli-wasm" / "wen-kernel" / "triangle_verify.mjs"
        self.host_path: Path = self.repo_root / "daoli-wasm" / "runtime" / "daoli_host.mjs"
        self.node_bin: str | None = _resolve_node_bin()
        self._lock = threading.RLock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._buf = bytearray()
        self._seq: int = 0

    def available(self) -> bool:
        return bool(
            self.node_bin is not None
            and self.cgg_path is not None
            and self.cgg_path.is_file()
            and self.triangle_path.is_file()
            and self.host_path.is_file()
        )

    def _spawn(self) -> subprocess.Popen[bytes]:
        if not self.available():
            raise RuntimeError("daoli_cgg_wasm.wasm or Node 23 is unavailable")
        self._buf.clear()
        proc = subprocess.Popen(
            [
                str(self.node_bin),
                "--no-maglev",
                "--input-type=module",
                "-e",
                _NODE_OP17_WORKER_SCRIPT,
                "wenli-op17-bridge",
                str(self.triangle_path),
                str(self.host_path),
                str(self.cgg_path),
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
            raise RuntimeError("WenLiAbduce Op 17 Node stdout closed")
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
                    raise TimeoutError(f"WenLiAbduce Op 17 Node worker timed out after {self.timeout_seconds}s")
                chunk = os.read(fd, _READ_CHUNK_BYTES)
                if not chunk:
                    stderr_bytes = b""
                    if proc.stderr is not None:
                        try:
                            stderr_bytes = proc.stderr.read()
                        except OSError:
                            pass
                    raise RuntimeError(
                        f"WenLiAbduce Op 17 Node worker exited unexpectedly: {stderr_bytes.decode('utf-8', 'replace')}"
                    )
                self._buf.extend(chunk)
        finally:
            sel.close()

    def invoke_abduce(self, text: str, *, context: str = "") -> dict[str, Any]:
        req_payload = {"schema_version": "wenli-abduce-v1", "text": text, "context": context}
        with self._lock:
            proc = self._proc
            if proc is None or proc.poll() is not None:
                proc = self._spawn()
            if proc.stdin is None:
                raise RuntimeError("WenLiAbduce Op 17 Node stdin unavailable")
            self._seq += 1
            msg = json.dumps({"id": self._seq, "payload": req_payload}, ensure_ascii=False) + "\n"
            proc.stdin.write(msg.encode("utf-8"))
            proc.stdin.flush()
            line = self._read_line(proc)
            resp = json.loads(line.decode("utf-8"))
            res = resp.get("wasm_result")
            if not isinstance(res, dict):
                raise RuntimeError(f"Malformed Op 17 response: {resp!r}")
            return res


_DEFAULT_OP17_CLIENT_LOCK = threading.Lock()
_DEFAULT_OP17_CLIENT: WenLiAbduceWasmClient | None = None


def _get_default_op17_client() -> WenLiAbduceWasmClient:
    global _DEFAULT_OP17_CLIENT
    with _DEFAULT_OP17_CLIENT_LOCK:
        if _DEFAULT_OP17_CLIENT is None:
            client = WenLiAbduceWasmClient()
            atexit.register(client.close)
            _DEFAULT_OP17_CLIENT = client
        return _DEFAULT_OP17_CLIENT


def _mode_rank(kind: str) -> int:
    return {"li": 0, "yan": 1, "yuan": 2, "du": 3}.get(kind, 1)


def _join_mode(a: tuple[str, int], b: tuple[str, int]) -> tuple[str, int]:
    ka, la = a
    kb, lb = b
    if ka == "du" or kb == "du":
        return ("du", 0)
    if ka == "yuan" or kb == "yuan":
        return ("yuan", 0)
    if ka == "yan" or kb == "yan":
        return ("yan", 0)
    return ("li", max(int(la), int(lb)))


def _mode_from_slot_report(slot_report: slot_fiber_dispatch.ClauseSlotDispatchReport) -> tuple[str, int]:
    strata = {d.stratum for d in slot_report.dispatches}
    if "U" in strata:
        return ("du", 0)
    if "S3" in strata:
        return ("yuan", 0)
    if "S2" in strata or slot_report.unmapped_ru:
        return ("yan", 0)
    return ("li", 0)


def _mode_from_stratum(stratum: str) -> dict[str, Any]:
    if stratum == "S3":
        return {"kind": "yuan", "level": 0}
    if stratum == "U":
        return {"kind": "du", "level": 0}
    if stratum == "S2":
        return {"kind": "yan", "level": 0}
    return {"kind": "li", "level": 0}


def _slot_dispatches_to_dicts(slot_report: slot_fiber_dispatch.ClauseSlotDispatchReport) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for d in slot_report.dispatches:
        out.append({
            "position": int(d.position),
            "glyph": d.glyph,
            "surface": d.surface,
            "slot": d.slot,
            "sense_id": d.sense_id,
            "stratum": d.stratum,
            "operator": d.operator,
            "desugar_kind": d.desugar_kind,
            "forbid_lean_anchors": bool(d.forbid_lean_anchors),
            "lean_anchors": list(d.lean_anchors),
            "resolution_kind": d.resolution_kind,
            "rule_reason": d.rule_reason,
            "rule2_empirical_boundary": bool(d.rule2_empirical_boundary),
        })
    return out


def lower_pipeline_to_fiber_ir(
    *,
    text: str,
    context: str,
    slot_report: slot_fiber_dispatch.ClauseSlotDispatchReport,
    abduce_res: Mapping[str, Any] | None,
    kernel_verdict: wenli_kernel.WenLiVerdict | None,
) -> dict[str, Any]:
    """Lower Stage 1 (Op 8) + Stage 2 (Op 17) + optional naming tree into ONE `wenli-fiber-ir-v1` unit."""
    slot_mode = _mode_from_slot_report(slot_report)
    mode_pair = slot_mode

    if isinstance(abduce_res, Mapping) and abduce_res.get("ok"):
        am = abduce_res.get("mode", {})
        if isinstance(am, Mapping):
            mode_pair = _join_mode(mode_pair, (str(am.get("base", "li")), int(am.get("level", 0))))
        if abduce_res.get("fw1_finite_eternal_blocked"):
            mode_pair = _join_mode(mode_pair, ("yan", 0))

    if kernel_verdict is not None:
        mode_pair = _join_mode(mode_pair, (kernel_verdict.mode_base, int(kernel_verdict.mode_level)))

    unmapped_tokens: list[str] = list(
        _dedup_ordered([
            *(("如",) if slot_report.unmapped_ru else ()),
            *(abduce_res.get("unmapped_yet", ()) if isinstance(abduce_res, Mapping) else ()),
            *(kernel_verdict.unmapped_tokens if kernel_verdict is not None else ()),
        ])
    )

    debts_by_slot: dict[str, dict[str, Any]] = {}

    def _add_debt(slot: str, kind: str, stratum: str, prompt: str) -> None:
        if slot not in debts_by_slot:
            debts_by_slot[slot] = {
                "slot": slot,
                "kind": kind,
                "ty_expr": "命",
                "mode": _mode_from_stratum(stratum),
                "depends_on": [],
                "requires_probe": True,
                "auto_pi_close": False,
                "resolved_by": None,
                "constraint": prompt,
            }

    if slot_report.unmapped_ru:
        _add_debt(
            "?op_如",
            "unmapped_yet",
            "S2",
            "Rule 2: `如` 保持为依然未知 (?op_如)",
        )

    if isinstance(abduce_res, Mapping) and abduce_res.get("ok"):
        for d in abduce_res.get("open_debts", ()) or ():
            if isinstance(d, Mapping):
                d_slot = str(d.get("slot", "?debt"))
                d_kind = str(d.get("kind", "missing_premise"))
                if d_kind == "unmappedYet" or d_slot == "?op_如":
                    d_kind = "unmapped_yet"
                elif d_kind == "finitePrefix":
                    d_kind = "fw1_finite_log_boundary"
                elif d_kind == "normativeOffer":
                    d_kind = "normative_boundary"
                elif d_kind == "readingGloss":
                    d_kind = "isolated_reading"
                _add_debt(
                    d_slot,
                    d_kind,
                    str(d.get("stratum", "S1")),
                    str(d.get("prompt", "")),
                )
        blockers = set(str(x) for x in (abduce_res.get("mode", {}).get("seal_blockers") or ()))
        if "negated_clause_blocks_positive_seal" in blockers:
            _add_debt(
                "?negated_positive_seal_blocked",
                "negated_s1_anchor",
                "S1",
                "否定子句阻断正向 S1 封存",
            )
        if "missing_predicate_or_relation" in blockers:
            _add_debt(
                "?pred_missing",
                "missing_premise",
                "S1",
                "仅有载体而缺少谓词/关系见证，不能封存为定 (DingV)",
            )
        if abduce_res.get("fw1_finite_eternal_blocked"):
            _add_debt(
                "?fw1_finite_to_eternal",
                "fw1_finite_log_boundary",
                "S2",
                f"验 ⊭ (FW1): {OVERALL_CERTIFICATION}",
            )

    lue_guards: list[dict[str, Any]] = []
    retired_steps: list[dict[str, Any]] = []
    meta_forks: list[str] = list(slot_report.meta_forks)
    has_s2_provenance = bool(mode_pair[0] == "yan" or slot_report.unmapped_ru)

    if isinstance(abduce_res, Mapping) and abduce_res.get("ok"):
        for mf in abduce_res.get("meta_forks", ()) or ():
            if isinstance(mf, Mapping) and mf.get("pruned_to") is None:
                locus = str(mf.get("locus") or "")
                if locus and locus not in meta_forks:
                    meta_forks.append(locus)
        for rs in abduce_res.get("retired_steps", ()) or ():
            if isinstance(rs, Mapping):
                retired_steps.append({
                    "predicate": f"{rs.get('entity', '')}.{rs.get('retired_prop', '')}",
                    "step_label": str(rs.get("trigger", "")),
                    "footprint": [str(x) for x in (rs.get("footprint") or ())],
                })
        yan_s2 = abduce_res.get("mode_split", {}).get("yan_s2") or ()
        if yan_s2:
            has_s2_provenance = True

    if kernel_verdict is not None:
        base_ir = fiber_ir_bridge.to_fiber_ir(kernel_verdict, close_debts_with_pi=False)
        for d in base_ir.get("debts", ()):
            _add_debt(
                str(d.get("slot", "?debt")),
                str(d.get("kind", "missing_premise")),
                "S2" if d.get("mode", {}).get("kind") == "yan" else (
                    "S3" if d.get("mode", {}).get("kind") == "yuan" else (
                        "U" if d.get("mode", {}).get("kind") == "du" else "S1"
                    )
                ),
                str(d.get("constraint", "")),
            )
        for g in base_ir.get("lue_guards", ()):
            lue_guards.append(dict(g))
        if base_ir.get("has_s2_provenance"):
            has_s2_provenance = True
        for rs in base_ir.get("retired_steps", ()):
            if rs not in retired_steps:
                retired_steps.append(dict(rs))
        for mf in base_ir.get("meta_forks", ()):
            if mf and mf not in meta_forks:
                meta_forks.append(str(mf))

    abduce_verdict_kind = (
        str(abduce_res.get("verdict", {}).get("kind", ""))
        if isinstance(abduce_res, Mapping) and abduce_res.get("ok")
        else ""
    )
    abduce_conflicts = (
        list(abduce_res.get("conflicts", ()) or ())
        if isinstance(abduce_res, Mapping) and abduce_res.get("ok")
        else []
    )
    kernel_kind = kernel_verdict.verdict_kind if kernel_verdict is not None else ""

    if abduce_conflicts or abduce_verdict_kind == "FalseV" or kernel_kind == "FalseV":
        fiber_kind = "FalseV"
        epistemic = "定"
    elif abduce_verdict_kind == "EmptyV" or kernel_kind == "EmptyV":
        fiber_kind = "EmptyV"
        epistemic = "缺"
    elif (
        debts_by_slot
        or meta_forks
        or unmapped_tokens
        or retired_steps
        or abduce_verdict_kind in ("QueV", "StepRetired")
        or kernel_kind in ("QueV", "StepRetired")
    ):
        fiber_kind = "QueV"
        epistemic = "缺"
    elif kernel_kind == "LueV" or lue_guards:
        fiber_kind = "LueV"
        epistemic = "略"
    else:
        fiber_kind = "DingV"
        epistemic = "定"

    mode_kind, mode_level = mode_pair
    mode_dict = {"kind": mode_kind, "level": int(mode_level)}
    stratum_label = {"li": "S1", "yan": "S2", "yuan": "S3", "du": "U"}.get(mode_kind, "S1")
    quote_level = 0 if (mode_kind == "li" and mode_level >= 1) else None

    return {
        "schema": FIBER_IR_SCHEMA,
        "unit_id": "wenli_unified_pipeline",
        "mode": mode_dict,
        "mode_stratum": stratum_label,
        "epistemic": epistemic,
        "fiber_kind": fiber_kind,
        "quote_level": quote_level,
        "ambient_level": mode_level if mode_kind == "li" else 0,
        "unmapped_tokens": unmapped_tokens,
        "lue_guards": lue_guards,
        "retired_steps": retired_steps,
        "debts": list(debts_by_slot.values()),
        "meta_forks": list(_dedup_ordered(meta_forks)),
        "has_s2_provenance": bool(has_s2_provenance),
        "auto_pi_close": False,
        "formal_s1_schema": None,
        "slot_dispatches": _slot_dispatches_to_dicts(slot_report),
        "input_context": context,
        "input_text_sha256": _canonical_sha256({"text": text, "context": context}),
    }


@dataclass(frozen=True)
class UnifiedPipelineReport:
    schema_version: str
    raw_text: str
    context_text: str
    normalized_text: str
    slot_dispatch: dict[str, Any]
    abduce: dict[str, Any]
    abduce_engine: str
    kernel_eval: dict[str, Any] | None
    fiber_ir: dict[str, Any]
    seal_gate: dict[str, Any]
    seal_gate_engine: str
    unified_verdict: str
    unified_epistemic_l1: str
    unified_mode_base: str
    unified_stratum: str
    unified_sealable: bool
    seal_blockers: tuple[str, ...]
    unmapped_yet: tuple[str, ...]
    overall_certification: str = OVERALL_CERTIFICATION
    normative_firewall: str = NORMATIVE_FIREWALL

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "raw_text": self.raw_text,
            "context_text": self.context_text,
            "normalized_text": self.normalized_text,
            "slot_dispatch": self.slot_dispatch,
            "abduce": self.abduce,
            "abduce_engine": self.abduce_engine,
            "kernel_eval": self.kernel_eval,
            "fiber_ir": self.fiber_ir,
            "seal_gate": self.seal_gate,
            "seal_gate_engine": self.seal_gate_engine,
            "unified_verdict": self.unified_verdict,
            "unified_epistemic_l1": self.unified_epistemic_l1,
            "unified_mode_base": self.unified_mode_base,
            "unified_stratum": self.unified_stratum,
            "unified_sealable": self.unified_sealable,
            "seal_blockers": list(self.seal_blockers),
            "unmapped_yet": list(self.unmapped_yet),
            "overall_certification": OVERALL_CERTIFICATION,
            "normative_firewall": NORMATIVE_FIREWALL,
        }


def run_wenli_pipeline(
    text: str,
    *,
    context: str = "",
    mode_level: int = 0,
    include_kernel: bool = True,
    prefer_wasm: bool = True,
) -> UnifiedPipelineReport:
    """Execute the unified 4-stage `WENLI-FOLD` pipeline (`Op 8 -> Op 17 -> FiberIR -> Op 7`)."""
    if not isinstance(text, str):
        raise TypeError(f"run_wenli_pipeline expects str text, got {type(text).__name__}")
    if not isinstance(context, str):
        raise TypeError(f"run_wenli_pipeline expects str context, got {type(context).__name__}")
    _reject_float_recursive(mode_level, "mode_level")

    # Stage 1: WENLI5 Slot Dispatch (Op 8 / Python parity)
    slot_report = slot_fiber_dispatch.dispatch_clause(text, prefer_wasm=prefer_wasm)

    # Stage 2a: WENLI3 Compositional Abduction (daoli_cgg_wasm Op 17)
    abduce_engine = "unavailable_fallback"
    abduce_res: dict[str, Any]
    op17_client = _get_default_op17_client() if prefer_wasm else None
    if op17_client is not None and op17_client.available():
        try:
            abduce_res = op17_client.invoke_abduce(text, context=context)
            abduce_engine = "wasm_op17" if abduce_res.get("ok") else "wasm_op17_error"
        except Exception as exc:
            abduce_res = {
                "ok": False,
                "schema_version": "wenli-abduce-v1",
                "error": {"code": "E-WASM-OP17", "message": f"{exc.__class__.__name__}: {exc}"},
            }
            abduce_engine = "unavailable_fallback"
    else:
        abduce_res = {
            "ok": False,
            "schema_version": "wenli-abduce-v1",
            "error": {"code": "E-OP17-UNAVAILABLE", "message": "daoli_cgg_wasm.wasm or Node 23 unavailable"},
        }

    # Stage 2b: Optional WenLi naming-tree evaluation (`wenli_kernel.evaluate_wenli`)
    kernel_verdict: wenli_kernel.WenLiVerdict | None = None
    kernel_dict: dict[str, Any] | None = None
    if include_kernel:
        kernel_input = f"{context}。{text}" if context.strip() else text
        kernel_verdict = wenli_kernel.evaluate_wenli(kernel_input)
        kernel_dict = kernel_verdict.to_dict()

    # Stage 3: Unified FiberIR Lowering (`wenli-fiber-ir-v1`)
    fiber_ir = lower_pipeline_to_fiber_ir(
        text=text,
        context=context,
        slot_report=slot_report,
        abduce_res=abduce_res,
        kernel_verdict=kernel_verdict,
    )

    # Stage 4: Single Sealing Authority via SealGate (Op 7 / Python parity)
    seal_gate = fiber_ir_bridge.invoke_fiber_ir("inspect", fiber_ir, prefer_wasm=prefer_wasm)
    seal_gate_engine = str(
        seal_gate.get(
            "engine",
            "wasm_op7" if (prefer_wasm and fiber_ir_bridge.get_shared_fiber_ir_client().supports_op7()) else "python_parity",
        )
    )

    # Monotonic consensus: Stage 1 + Stage 2 + (optional kernel) + Stage 4 must ALL permit sealing.
    stage1_clean = (
        not slot_report.unmapped_ru
        and not slot_report.fw2_tainted
        and not slot_report.forbid_lean_anchors
        and not slot_report.meta_forks
    )
    abduce_ok = bool(abduce_res.get("ok"))
    abduce_sealable = bool(abduce_ok and abduce_res.get("mode", {}).get("sealable", False))
    kernel_sealable = bool(kernel_verdict.sealable_to_dcert) if kernel_verdict is not None else True
    gate_sealable = bool(seal_gate.get("sealable", False))

    unified_sealable = bool(stage1_clean and abduce_sealable and kernel_sealable and gate_sealable)

    blockers: list[str] = []
    if slot_report.unmapped_ru:
        blockers.append("slot_unmapped_ru:?op_如")
    if slot_report.fw2_tainted or slot_report.forbid_lean_anchors:
        blockers.append("slot_fw2_forbid_lean_anchors")
    if slot_report.meta_forks:
        blockers.append("slot_open_meta_fork")
    if abduce_ok:
        for b in abduce_res.get("mode", {}).get("seal_blockers", ()) or ():
            blockers.append(str(b))
    else:
        blockers.append("abduce_op17_unavailable")
    if kernel_verdict is not None and not kernel_sealable:
        blockers.append(f"kernel_non_sealable:{kernel_verdict.verdict_kind}")
    if not gate_sealable:
        blockers.append(f"seal_gate:{seal_gate.get('code', 'REFUSED')}")

    if abduce_ok:
        u_verdict = str(abduce_res.get("verdict", {}).get("kind", fiber_ir["fiber_kind"]))
        u_l1 = str(abduce_res.get("verdict", {}).get("l1_status", fiber_ir["epistemic"]))
    else:
        u_verdict = str(fiber_ir["fiber_kind"])
        u_l1 = str(fiber_ir["epistemic"])

    return UnifiedPipelineReport(
        schema_version=PIPELINE_SCHEMA,
        raw_text=text,
        context_text=context,
        normalized_text=slot_report.normalized_text,
        slot_dispatch=slot_report.to_dict(),
        abduce=abduce_res,
        abduce_engine=abduce_engine,
        kernel_eval=kernel_dict,
        fiber_ir=fiber_ir,
        seal_gate=seal_gate,
        seal_gate_engine=seal_gate_engine,
        unified_verdict=u_verdict,
        unified_epistemic_l1=u_l1,
        unified_mode_base=str(fiber_ir["mode"]["kind"]),
        unified_stratum=str(fiber_ir["mode_stratum"]),
        unified_sealable=unified_sealable,
        seal_blockers=_dedup_ordered(blockers),
        unmapped_yet=_dedup_ordered(fiber_ir["unmapped_tokens"]),
    )


__all__ = [
    "NORMATIVE_FIREWALL",
    "OVERALL_CERTIFICATION",
    "PIPELINE_SCHEMA",
    "UnifiedPipelineReport",
    "WenLiAbduceWasmClient",
    "lower_pipeline_to_fiber_ir",
    "run_wenli_pipeline",
]
