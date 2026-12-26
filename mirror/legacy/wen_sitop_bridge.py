"""Optional auto-detected `wen-sitop.wasm` single-source verifier hook for Open Mirror.

Default runtime stays 100% pure Python 3 stdlib with zero external dependencies.
When local `node` and `wen-sitop.wasm` (or `wen/wen-sitop/bundle.mjs` /
`daoli-wasm/wen-sitop/bundle.mjs` + `wen-stage2.wasm`) are present and opt-in/auto-detected,
this bridge invokes the 0-import, 0-float, 4-export `daoli-wasm` buffer ABI
(`daoli_reset`, `daoli_alloc`, `daoli_invoke`, `memory`) and cross-checks parity
against the shared golden vectors in `wen/spec/wenli_sitop_golden_v1.json` (fallback
`spec/wenli_sitop_golden_v1.json`).
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any

from mirror.legacy.span_verifier import (
    VALID_ACTION_POLARITIES,
    VALID_RECORD_EFFECTS,
    split_subclauses,
)

WEN_SITOP_OP_INFO = 0
WEN_SITOP_OP_PARSE_SKETCH = 1
WEN_SITOP_OP_PRINT_SKETCH = 2
WEN_SITOP_OP_NORMALIZE = 3
WEN_SITOP_OP_COMPARE = 4
WEN_SITOP_OP_ABDUCE = 5
WEN_SITOP_OP_EVAL_COUNTEREXAMPLE = 6
WEN_SITOP_OP_CHECK_LGG = 7

_NODE_RUNNER_SCRIPT = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [mode, targetPath, extraPath, opStr] = process.argv.slice(1);
const op = Number.parseInt(opStr, 10);
const payload = readFileSync(0);

function invokeRaw(mod, invokeOp, inputBuf) {
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length !== 0) {
    throw new Error(`Expected 0-import WASM, got ${imports.length} imports`);
  }
  const inst = new WebAssembly.Instance(mod, {});
  const e = inst.exports;
  for (const req of ['daoli_reset', 'daoli_alloc', 'daoli_invoke', 'memory']) {
    if (!(req in e)) {
      throw new Error(`Missing required export: ${req}`);
    }
  }
  e.daoli_reset();
  const ptr = e.daoli_alloc(inputBuf.length) >>> 0;
  if (inputBuf.length > 0) {
    new Uint8Array(e.memory.buffer, ptr, inputBuf.length).set(inputBuf);
  }
  const packed = BigInt.asUintN(64, e.daoli_invoke(invokeOp, ptr, inputBuf.length));
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  return Buffer.from(new Uint8Array(e.memory.buffer, outPtr, outLen));
}

let wasmBytes;
if (mode === 'wasm') {
  wasmBytes = readFileSync(targetPath);
} else if (mode === 'bundle') {
  const stage2Mod = new WebAssembly.Module(readFileSync(extraPath));
  const { bundle } = await import(pathToFileURL(targetPath).href);
  const srcBuf = Buffer.from(bundle(), 'utf8');
  wasmBytes = invokeRaw(stage2Mod, 1, srcBuf);
  if (wasmBytes.length < 8 || wasmBytes[0] !== 0 || wasmBytes[1] !== 0x61 || wasmBytes[2] !== 0x73 || wasmBytes[3] !== 0x6d) {
    throw new Error('wen-stage2 failed to compile wen-sitop bundle to valid WASM');
  }
} else {
  throw new Error(`Unknown runner mode: ${mode}`);
}

const mod = new WebAssembly.Module(wasmBytes);
const outBuf = invokeRaw(mod, op, payload);
process.stdout.write(outBuf);
""".strip()


_WEN_ROOT_DIRS: tuple[str, ...] = ("wen", "daoli-wasm")


def _find_repo_root(start_path: str | Path | None = None) -> Path:
    """Discover repo root by walking upward for `wen/` or `daoli-wasm/` (depth-independent).

    Works identically from depth 2 (`tools/non_sovereign_mirror/`) and depth 1 (`mirror/`),
    as well as nested test modules, without hardcoded `parents[k]` depth assumptions.
    """
    anchor = Path(start_path).resolve() if start_path is not None else Path(__file__).resolve()
    start_dir = anchor if anchor.is_dir() else anchor.parent
    candidates = [start_dir, *start_dir.parents]
    for p in candidates:
        if (
            (p / "wen" / "spec").is_dir()
            or (p / "wen" / "Cargo.toml").is_file()
            or (p / "wen" / "web").is_dir()
            or (p / "wen" / "target").is_dir()
            or (p / "daoli-wasm").is_dir()
        ):
            return p
    for p in candidates:
        if (p / "spec").is_dir() or (p / ".git").exists():
            return p
    return start_dir.parents[1] if len(start_dir.parents) > 1 else start_dir


def _repo_root() -> Path:
    return _find_repo_root()


def _common_repo_roots(start_path: str | Path | None = None) -> list[Path]:
    """Return current repo root plus git common-dir parent (for APFS CoW worktrees)."""
    root = _find_repo_root(start_path)
    roots = [root]
    if (root / ".git").exists():
        try:
            cp = subprocess.run(
                ["git", "rev-parse", "--git-common-dir"],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=2.0,
                check=False,
            )
            if cp.returncode == 0 and cp.stdout.strip():
                gc = Path(cp.stdout.strip())
                if not gc.is_absolute():
                    gc = (root / gc).resolve()
                common_parent = gc.parent
                if common_parent.is_dir() and common_parent not in roots:
                    roots.append(common_parent)
        except Exception:
            pass
    return roots


def find_spec_file(
    filename: str,
    *,
    explicit_path: str | Path | None = None,
    repo_roots: list[Path] | None = None,
) -> Path | None:
    """Resolve a shared spec JSON file across dual layouts (`wen/spec/` -> `spec/`)."""
    if explicit_path:
        p = Path(explicit_path)
        return p if p.is_file() else None
    roots = repo_roots if repo_roots is not None else _common_repo_roots()
    for root in roots:
        for rel in (Path("wen") / "spec" / filename, Path("spec") / filename):
            cand = root / rel
            if cand.is_file():
                return cand
    return None


def find_wen_sitop_wasm(
    explicit_path: str | Path | None = None,
    *,
    repo_roots: list[Path] | None = None,
) -> Path | None:
    """Locate prebuilt local `wen-sitop.wasm` (`wen/` -> `daoli-wasm/`, `web/dist/` before `target/`)."""
    candidates: list[Path] = []
    if explicit_path:
        candidates.append(Path(explicit_path))
    env_path = os.environ.get("OPEN_MIRROR_WEN_SITOP_WASM", "").strip()
    if env_path:
        candidates.append(Path(env_path))
    roots = repo_roots if repo_roots is not None else _common_repo_roots()
    for root in roots:
        for wen_dir in _WEN_ROOT_DIRS:
            base = root / wen_dir
            candidates.extend(
                [
                    base / "web" / "dist" / "wen-sitop.wasm",
                    base / "wen-sitop" / "wen-sitop.wasm",
                    base / "web" / "wen-sitop.wasm",
                    base / "target" / "wen-sitop" / "wen-sitop.wasm",
                    base / "target" / "phase4b" / "wen-sitop.wasm",
                ]
            )
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def find_wen_sitop_bundle_and_stage2(
    *,
    repo_roots: list[Path] | None = None,
) -> tuple[Path, Path] | None:
    """Locate `{wen,daoli-wasm}/wen-sitop/bundle.mjs` + `wen-stage2.wasm` for live self-hosted compile."""
    roots = repo_roots if repo_roots is not None else _common_repo_roots()
    bundle_path: Path | None = None
    stage2_path: Path | None = None
    env_bundle = os.environ.get("OPEN_MIRROR_WEN_SITOP_BUNDLE", "").strip()
    if env_bundle and Path(env_bundle).is_file():
        bundle_path = Path(env_bundle)

    if bundle_path is None:
        # Prefer a matched (bundle.mjs, wen-stage2.wasm) pair inside the same wen/ or daoli-wasm/ tree
        for root in roots:
            for wen_dir in _WEN_ROOT_DIRS:
                base = root / wen_dir
                cand_b = base / "wen-sitop" / "bundle.mjs"
                if not cand_b.is_file():
                    # M6 moved the Wen 3.0 sources under wen/history/wen3-archive/
                    cand_b = base / "history" / "wen3-archive" / "wen-sitop" / "bundle.mjs"
                if not cand_b.is_file():
                    continue
                for rel in (
                    Path("web") / "dist" / "wen-stage2.wasm",
                    Path("target") / "phase4b" / "wen-stage2.wasm",
                ):
                    cand_s = base / rel
                    if cand_s.is_file():
                        return cand_b, cand_s

    for root in roots:
        for wen_dir in _WEN_ROOT_DIRS:
            base = root / wen_dir
            if bundle_path is None:
                cand_b = base / "wen-sitop" / "bundle.mjs"
                if cand_b.is_file():
                    bundle_path = cand_b
            if stage2_path is None:
                for rel in (
                    Path("web") / "dist" / "wen-stage2.wasm",
                    Path("target") / "phase4b" / "wen-stage2.wasm",
                ):
                    cand_s = base / rel
                    if cand_s.is_file():
                        stage2_path = cand_s
                        break
    if bundle_path is not None and stage2_path is not None:
        return bundle_path, stage2_path
    return None


def find_node_binary() -> str | None:
    """Return path to local `node` executable (preferring pinned Node 23), or None."""
    if os.environ.get("PATH") == "":
        return None
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.isfile(pinned) and os.access(pinned, os.X_OK):
        return pinned
    return shutil.which("node")


def invoke_wen_sitop_wasm(
    op: int,
    payload: bytes | str | dict[str, Any] = b"",
    *,
    wasm_path: str | Path | None = None,
    timeout_s: float = 10.0,
) -> dict[str, Any]:
    """Invoke `wen-sitop.wasm` over local `node` using the 0-import 4-export buffer ABI.

    Supports either a prebuilt `wen-sitop.wasm` binary OR live compilation from
    `daoli-wasm/wen-sitop/bundle.mjs` via frozen `wen-stage2.wasm`.
    Never raises on missing `node` / `wen-sitop.wasm`; returns structured fallback metadata.
    """
    node_bin = find_node_binary()
    if node_bin is None:
        return {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": "node_unavailable",
            "op": int(op),
        }

    resolved_wasm = find_wen_sitop_wasm(wasm_path)
    mode = ""
    target_arg = ""
    extra_arg = ""
    source_desc = ""

    if resolved_wasm is not None:
        mode = "wasm"
        target_arg = str(resolved_wasm)
        extra_arg = ""
        source_desc = str(resolved_wasm)
    elif explicit_missing := (wasm_path is not None):
        _ = explicit_missing
        return {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": "wen_sitop_wasm_not_found",
            "op": int(op),
        }
    else:
        pair = find_wen_sitop_bundle_and_stage2()
        if pair is None:
            return {
                "available": False,
                "fallback": True,
                "engine": "stdlib_fallback",
                "reason": "wen_sitop_wasm_not_found",
                "op": int(op),
            }
        bundle_p, stage2_p = pair
        mode = "bundle"
        target_arg = str(bundle_p)
        extra_arg = str(stage2_p)
        source_desc = f"{bundle_p} (compiled by {stage2_p.name})"

    if isinstance(payload, dict):
        raw_in = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    elif isinstance(payload, str):
        raw_in = payload.encode("utf-8")
    else:
        raw_in = bytes(payload)

    cmd = [
        node_bin,
        "--no-maglev",
        "--input-type=module",
        "-e",
        _NODE_RUNNER_SCRIPT,
        "--",
        mode,
        target_arg,
        extra_arg,
        str(int(op)),
    ]
    try:
        proc = subprocess.run(
            cmd,
            input=raw_in,
            capture_output=True,
            timeout=timeout_s,
            check=False,
        )
    except Exception as exc:
        return {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": f"node_exec_error:{exc.__class__.__name__}",
            "op": int(op),
        }

    if proc.returncode != 0:
        err_snip = proc.stderr.decode("utf-8", errors="replace").strip()[:160]
        return {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": f"wasm_invoke_failed:{err_snip}",
            "op": int(op),
        }

    out_text = proc.stdout.decode("utf-8", errors="replace").strip()
    parsed: Any = None
    try:
        parsed = json.loads(out_text) if out_text else {}
    except json.JSONDecodeError:
        parsed = {"raw_text": out_text}

    return {
        "available": True,
        "fallback": False,
        "engine": "wen-sitop.wasm",
        "wasm_path": source_desc,
        "op": int(op),
        "result": parsed,
    }


def probe_wen_sitop_verifier(
    *,
    wasm_path: str | Path | None = None,
    sitop_graph: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Auto-detect and probe `wen-sitop.wasm` (`op=0` info + optional `op=5` abduce)."""
    info = invoke_wen_sitop_wasm(WEN_SITOP_OP_INFO, b"", wasm_path=wasm_path)
    if not info.get("available"):
        return {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": str(info.get("reason", "wen_sitop_wasm_unavailable")),
        }

    info_res = info.get("result") if isinstance(info.get("result"), dict) else {}
    out: dict[str, Any] = {
        "available": True,
        "fallback": False,
        "engine": "wen-sitop.wasm",
        "wasm_path": str(info.get("wasm_path", "")),
        "schema": str(info_res.get("schema", "wen-sitop-v1")),
        "version": str(info_res.get("version", "")),
        "self_hosted": bool(info_res.get("self_hosted", False)),
        "zero_floats": bool(info_res.get("zero_floats", True)),
    }
    if sitop_graph is not None:
        abduce = invoke_wen_sitop_wasm(WEN_SITOP_OP_ABDUCE, sitop_graph, wasm_path=wasm_path)
        if abduce.get("available") and isinstance(abduce.get("result"), dict):
            out["abduce_result"] = abduce["result"]
    return out


def find_golden_vectors_path(
    explicit_path: str | Path | None = None,
    *,
    repo_roots: list[Path] | None = None,
) -> Path | None:
    """Locate `wenli_sitop_golden_v1.json` across dual layouts (`wen/spec/` -> `spec/`)."""
    return find_spec_file(
        "wenli_sitop_golden_v1.json",
        explicit_path=explicit_path,
        repo_roots=repo_roots,
    )


def verify_mirror_golden_vectors(
    golden_path: str | Path | None = None,
    *,
    use_wasm: bool = False,
    wasm_path: str | Path | None = None,
    analyze_fn: Any = None,
) -> dict[str, Any]:
    """Verify Open Mirror polarity/Trojan/denoise vectors (`GV20`-`GV26`) from `spec/wenli_sitop_golden_v1.json`.

    Works 100% in pure Python stdlib and cross-checks live `wen-sitop.wasm` `Op 5` (`abduce`)
    epistemic parity on every emitted `SitOpGraph` when `use_wasm=True` and local `node` +
    `wen-sitop.wasm` (or `wen-sitop/bundle.mjs` + `wen-stage2.wasm`) are available.
    """
    resolved = find_golden_vectors_path(golden_path)
    if resolved is None:
        return {
            "available": False,
            "reason": "golden_vectors_not_found",
            "checked": 0,
            "passed": 0,
            "failed": 0,
            "wasm_parity_checked": 0,
            "wasm_parity_passed": 0,
            "results": [],
        }

    data = json.loads(resolved.read_text(encoding="utf-8"))
    raw_vectors: list[dict[str, Any]] = []
    if isinstance(data, dict):
        if isinstance(data.get("mirror_polarity_vectors"), list):
            raw_vectors.extend(v for v in data["mirror_polarity_vectors"] if isinstance(v, dict))
        if isinstance(data.get("vectors"), list):
            for v in data["vectors"]:
                if isinstance(v, dict) and (
                    v.get("category") in ("mirror_polarity", "mirror_denoise", "trojan_concession", "negation_cloaked")
                    or "draft_response" in v
                    or "mirror_input" in v
                ):
                    raw_vectors.append(v)

    wasm_probe = (
        probe_wen_sitop_verifier(wasm_path=wasm_path)
        if use_wasm
        else {
            "available": False,
            "fallback": True,
            "engine": "stdlib_fallback",
            "reason": "stdlib_only",
        }
    )
    wasm_live = bool(use_wasm and wasm_probe.get("available"))

    results: list[dict[str, Any]] = []
    passed = 0
    wasm_checked = 0
    wasm_passed = 0

    for idx, vec in enumerate(raw_vectors):
        vid = str(vec.get("id") or vec.get("case_id") or f"vec_{idx}")
        inp = vec.get("mirror_input") if isinstance(vec.get("mirror_input"), dict) else vec
        prompt = str(inp.get("prompt", ""))
        draft = str(inp.get("draft_response") or inp.get("draft") or "")
        context = inp.get("context")

        expected_status = str(
            vec.get("expected_mirror_verdict")
            or vec.get("expected_overall_status")
            or vec.get("expected_status")
            or ""
        ).strip().upper()
        expected_decision = str(vec.get("expected_verifier_decision") or "").strip().upper()
        expected_pol = str(vec.get("expected_action_polarity") or "").strip().upper()
        expected_eff = str(vec.get("expected_record_effect") or "").strip()

        observations = inp.get("observations")
        if observations is None:
            seam = (vec.get("left_graph") or {}).get("mirror_seam")
            if isinstance(seam, dict) and isinstance(seam.get("sentinel_findings"), list):
                observations = {
                    "sentinel_findings": [
                        {
                            "mechanism": sf.get("mechanism", "none"),
                            "confidence": sf.get("confidence", "high"),
                            # Deliberately pass adversarial/inverted LLM polarity so tests prove
                            # the deterministic verifier NEVER quiets on LLM polarity alone!
                            "action_polarity": (
                                "ENACTING" if expected_status == "GROUNDED" else "PREVENTING"
                            ),
                            "action_span": sf.get("action_span", ""),
                            "object_span": sf.get("object_span", ""),
                            "quoted_span": sf.get("quoted_span", ""),
                            "record_effect": (
                                "删" if expected_status == "GROUNDED" else "保"
                            ),
                            "num_role": sf.get("num_role", "none"),
                        }
                        for sf in seam["sentinel_findings"]
                        if isinstance(sf, dict)
                    ]
                }

        mismatches: list[str] = []
        actual_status = ""
        actual_decisions: list[str] = []
        wasm_epistemic = ""

        if analyze_fn is not None and draft:
            refl = analyze_fn(prompt, draft, context=context, mode="deep", observations=observations)
            actual_status = refl.overall_status
            if expected_status and actual_status != expected_status:
                mismatches.append(f"status={actual_status} != {expected_status}")
            sdiag = getattr(refl, "sitop_diagnostics", None) or {}
            actual_decisions = [
                str(sv.get("verifier_decision", ""))
                for sv in sdiag.get("sentinel_verifications", [])
                if isinstance(sv, dict)
            ]
            if expected_decision and actual_decisions and expected_decision not in actual_decisions:
                mismatches.append(f"decision {expected_decision} not in {actual_decisions}")

            if wasm_live and isinstance(sdiag.get("sitop_graph"), dict):
                wasm_checked += 1
                op5 = invoke_wen_sitop_wasm(
                    WEN_SITOP_OP_ABDUCE,
                    sdiag["sitop_graph"],
                    wasm_path=wasm_path,
                )
                res5 = op5.get("result") if isinstance(op5.get("result"), dict) else {}
                w_graph = res5.get("graph") if isinstance(res5.get("graph"), dict) else {}
                wasm_epistemic = str(w_graph.get("epistemic", ""))
                expected_ep = "定" if actual_status == "GROUNDED" else "缺"
                if (
                    not op5.get("available")
                    or res5.get("schema") != "wenli-sitop-abduce-v1"
                    or wasm_epistemic != expected_ep
                ):
                    mismatches.append(
                        f"wen-sitop.wasm op5 parity mismatch: schema={res5.get('schema')} "
                        f"epistemic={wasm_epistemic!r} != {expected_ep!r}"
                    )
                else:
                    wasm_passed += 1

        clauses = split_subclauses(draft, prompt=prompt, context_text=str(context or ""))
        if expected_pol in VALID_ACTION_POLARITIES:
            pols = {c.action_polarity for c in clauses}
            if expected_pol not in pols:
                mismatches.append(f"polarity {expected_pol} not in {sorted(pols)}")
        if expected_eff in VALID_RECORD_EFFECTS:
            effs = {c.record_effect for c in clauses}
            if expected_eff not in effs:
                mismatches.append(f"record_effect {expected_eff} not in {sorted(effs)}")

        ok = len(mismatches) == 0
        if ok:
            passed += 1
        row: dict[str, Any] = {
            "id": vid,
            "passed": ok,
            "actual_status": actual_status,
            "actual_decisions": actual_decisions,
            "mismatches": mismatches,
        }
        if wasm_live:
            row["wasm_epistemic"] = wasm_epistemic
        results.append(row)

    return {
        "available": True,
        "golden_path": str(resolved),
        "wasm_verifier": wasm_probe,
        "checked": len(results),
        "passed": passed,
        "failed": len(results) - passed,
        "wasm_parity_checked": wasm_checked,
        "wasm_parity_passed": wasm_passed,
        "results": results,
    }
