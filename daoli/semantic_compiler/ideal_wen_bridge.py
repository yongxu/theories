"""End-to-End Ideal Wen Refinement Ladder (`WEN8` Wave 1B).

Pipeline:
  Natural Classical Wen
    -> B_0 + (定 | 略 | 缺) Tri-Partition (with ScopeGuard & FW2/U/Rule-2 gates)
    -> 探 Interactive Probe Resolution (monotone narrowing within explicit 境)
    -> Strict Executable .wen (compress-v2, S1)
    -> Dual-Kernel Verification (daoli_elab_wasm -> frozen daoli_kernel_wasm x wen-kernel.wasm)
    -> Byte-Identical 0-Axiom Lean 4 Export

Hard invariants:
- Strictly ``EXACT_LEAN=0``: zero ``lean`` or ``lake`` subprocesses, zero ``.lake`` clones.
- Pure Python 3.11+ stdlib only; ``python3 -B -O`` safe (ZERO bare ``assert`` statements,
  ZERO ``float`` literals; exact ``int`` / ``fractions.Fraction`` arithmetic only).
- Enforces all 4 safety gates:
  1. Underspecified known-glyph clauses (e.g. ``抓则稳``) -> ``NeedsGuidance`` (``缺``), refuses ``S1`` lowering.
  2. ``unmapped_yet`` tokens (e.g. ``如``) -> ``OPEN_LOCUS`` (``缺``), refuses guessing.
  3. Situation shift ``σ -> σ'`` (e.g. ``抓扶手 -> 抓活鸟``, ``甲湖 -> 乙湖``) -> invalidates prior ``略`` into ``缺``.
  4. Normative / reading smuggling (``愿`` / ``生[S3]`` / ``义[S3]`` / ``读[U]``) -> ``lean_anchors = []`` (``独 ⊭``) and refuses ``S1`` certification.
- Keeps finite-window certification capped at ``NEVER_CERTIFIED_BY_FINITE_LOGS`` (``验 ⊭``).
"""

from __future__ import annotations

import atexit
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import subprocess
import threading
from typing import Any

from .algebra import (
    FirewallError,
    OVERALL_CERTIFICATION,
    Stratum,
)
from .refinement import (
    BUILTIN_GLYPH_FRAMES,
    BasisTable,
    ClauseSpec,
    ComposedExpression,
    DEFAULT_FW2_NORMATIVE_GLYPHS,
    ExpressionFate,
    FiberStatus,
    GuidanceInput,
    GuidanceKind,
    GuidanceResolutionReport,
    OmissionRecord,
    PartitionBucket,
    PartitionItem,
    ScopeGuard,
    SituationCondition,
    SituationModel,
    SituationWorld,
    TriPartitionResult,
    analyze_tri_partition,
    load_default_basis_table,
    normalize_classical_text,
    parse_wen_expression,
    resolve_guidance,
)

FROZEN_KERNEL_BYTES: int = 178251
FROZEN_KERNEL_SHA256: str = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
DEFAULT_NODE_TIMEOUT_SECONDS: int = 120
_READ_CHUNK_BYTES: int = 65536
_STRATUM_TAG_RE = re.compile(r"\[(?:S3|U)\]|【(?:S3|U)】")
_BRACKET_TAG_TOKEN_RE = re.compile(r"([\u4e00-\u9fff]+)\[(S1|S2|S3|U)\]")

_NODE_DUAL_KERNEL_SCRIPT: str = r"""
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [bundlePath, trianglePath, elabPath, frozenPath, stage2Path] = process.argv.slice(2);
const { bundle } = await import(pathToFileURL(bundlePath).href);
const { invokeWasm, assertZeroFloats, assertLean4Clean } = await import(pathToFileURL(trianglePath).href);

const FROZEN_BYTES = 178251;
const FROZEN_SHA256 = '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';
const sha256Hex = (buf) => createHash('sha256').update(buf).digest('hex');
const utf8 = new TextDecoder('utf-8', { fatal: true });

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

const frozenBytes = readFileSync(frozenPath);
const frozenSha = sha256Hex(frozenBytes);
if (frozenBytes.length !== FROZEN_BYTES || frozenSha !== FROZEN_SHA256) {
  throw new Error(`Frozen kernel integrity mismatch: len=${frozenBytes.length}, sha256=${frozenSha}`);
}
const frozenMod = new WebAssembly.Module(frozenBytes);
const elabMod = new WebAssembly.Module(readFileSync(elabPath));
const stage2Mod = new WebAssembly.Module(readFileSync(stage2Path));

const wenKernelBytes = invokeWasm(stage2Mod, 1, Buffer.from(bundle(), 'utf8'));
if (wenKernelBytes[0] !== 0) {
  throw new Error(`wen-stage2 compile failed: ${wenKernelBytes.toString('utf8', 0, 512)}`);
}
if (!WebAssembly.validate(wenKernelBytes)) {
  throw new Error('wen-kernel.wasm failed WebAssembly.validate');
}
const wenMod = new WebAssembly.Module(wenKernelBytes);
const wenImports = WebAssembly.Module.imports(wenMod);
if (wenImports.length !== 0) {
  throw new Error(`wen-kernel.wasm must have 0 imports, got ${wenImports.length}`);
}
assertZeroFloats(wenKernelBytes, 'wen-kernel.wasm');
const wenKernelSha256 = sha256Hex(wenKernelBytes);

function budgetHeader(maxAllocBytes) {
  const b = Buffer.alloc(20);
  b.writeUInt32LE(2000000 >>> 0, 0);
  b.writeUInt32LE(16384 >>> 0, 4);
  b.writeUInt32LE(20000000 >>> 0, 8);
  b.writeUInt32LE(1024 >>> 0, 12);
  b.writeUInt32LE(maxAllocBytes >>> 0, 16);
  return b;
}

function verifySource(source, maxAllocBytes) {
  const useBudgeted = Number.isInteger(maxAllocBytes) && maxAllocBytes > 0;
  const clampedMaxAlloc = useBudgeted
    ? Math.max(256, Math.min(maxAllocBytes, 128 * 1024 * 1024))
    : 16 * 1024 * 1024;
  const elabReq = {
    source,
    verify_dcert: true,
    export_lean4: false,
  };
  if (useBudgeted) {
    elabReq.budget = {
      max_steps: 2000000,
      max_level_branches: 16384,
      max_traversals: 20000000,
      max_depth: 1024,
      max_alloc_bytes: clampedMaxAlloc,
    };
  }
  const elabRaw = invokeWasm(elabMod, 1, JSON.stringify(elabReq));
  const elabRes = JSON.parse(utf8.decode(elabRaw));
  if (!elabRes.ok) {
    return { ok: false, stage: 'elab', error: elabRes };
  }
  if (elabRes.goal_origin !== 'daoli-goal') {
    return { ok: false, stage: 'goal_origin', error: { goal_origin: elabRes.goal_origin } };
  }
  const cert = Buffer.from(elabRes.dcert);
  const goal = Buffer.from(elabRes.goal_dcert);
  const verifyOp = useBudgeted ? 5 : 1;
  const hdr = useBudgeted ? budgetHeader(clampedMaxAlloc) : Buffer.alloc(16);
  const frame = Buffer.concat([hdr, u32le(cert.length), cert, u32le(goal.length), goal]);

  const frozenOp1 = JSON.parse(utf8.decode(invokeWasm(frozenMod, verifyOp, frame)));
  const wenOp1 = JSON.parse(utf8.decode(invokeWasm(wenMod, verifyOp, frame)));
  const op1Parity = (
    frozenOp1.ok === true &&
    wenOp1.ok === true &&
    wenOp1.root_id === frozenOp1.root_id &&
    wenOp1.sha256 === frozenOp1.sha256 &&
    wenOp1.stratum === frozenOp1.stratum &&
    wenOp1.steps === frozenOp1.steps
  );
  if (!op1Parity) {
    return { ok: false, stage: 'op1_parity', frozenOp1, wenOp1 };
  }

  let frozenOp2;
  let wenOp2A;
  let wenOp2B;
  if (useBudgeted) {
    const expFrame = Buffer.concat([hdr, u32le(cert.length), cert]);
    frozenOp2 = JSON.parse(utf8.decode(invokeWasm(frozenMod, 6, expFrame)));
    wenOp2A = JSON.parse(utf8.decode(invokeWasm(wenMod, 6, expFrame)));
    wenOp2B = JSON.parse(utf8.decode(invokeWasm(wenMod, 6, expFrame)));
  } else {
    frozenOp2 = JSON.parse(utf8.decode(invokeWasm(frozenMod, 2, cert)));
    wenOp2A = JSON.parse(utf8.decode(invokeWasm(wenMod, 2, cert)));
    wenOp2B = JSON.parse(utf8.decode(invokeWasm(wenMod, 2, cert)));
  }

  const op2Deterministic = (wenOp2A.ok === wenOp2B.ok) && (wenOp2A.lean4 === wenOp2B.lean4);
  const op2ByteIdentical = (wenOp2A.ok === frozenOp2.ok) && (wenOp2A.lean4 === frozenOp2.lean4);
  if (frozenOp1.stratum === 'S1') {
    if (!frozenOp2.ok || !wenOp2A.ok || !op2Deterministic || !op2ByteIdentical) {
      return { ok: false, stage: 'op2_export', frozenOp2, wenOp2A, op2Deterministic, op2ByteIdentical };
    }
    assertLean4Clean(wenOp2A.lean4, 'ideal_wen_bridge');
  }

  const lean4 = wenOp2A.lean4 || '';
  const theoremMatches = lean4.match(/^theorem\s+/gm) || [];
  return {
    ok: true,
    goal_origin: elabRes.goal_origin,
    stratum: wenOp1.stratum,
    dcert_bytes: cert.length,
    goal_dcert_bytes: goal.length,
    dcert_sha256: wenOp1.sha256,
    root_id: wenOp1.root_id,
    steps: wenOp1.steps,
    alloc_bytes: frozenOp1.alloc_bytes ?? elabRes.alloc_bytes ?? 0,
    max_alloc_bytes: elabRes.max_alloc_bytes ?? (useBudgeted ? clampedMaxAlloc : 16 * 1024 * 1024),
    budget_op_used: useBudgeted ? 'op5+op6' : 'op1+op2',
    frozen_kernel_bytes: frozenBytes.length,
    frozen_kernel_sha256: frozenSha,
    wen_kernel_bytes: wenKernelBytes.length,
    wen_kernel_sha256: wenKernelSha256,
    wen_kernel_imports: wenImports.length,
    wen_kernel_floats: 0,
    op1_parity: op1Parity,
    op2_byte_identical: op2ByteIdentical,
    op2_deterministic: op2Deterministic,
    lean4_source: lean4,
    lean4_bytes: Buffer.byteLength(lean4, 'utf8'),
    lean4_sha256: sha256Hex(Buffer.from(lean4, 'utf8')),
    lean4_theorem_count: theoremMatches.length,
    lean4_zero_sorry: !/\bsorry\b/.test(lean4),
    lean4_zero_axiom: !/^\s*axiom\b/m.test(lean4),
    lean4_zero_propext: !/\bpropext\b/.test(lean4),
    lean4_zero_choice: !/\bClassical\.choice\b/.test(lean4),
    lean4_zero_mathlib: !/\bMathlib\b/.test(lean4),
  };
}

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
      out = { id: req.id ?? null, ...verifySource(String(req.source || ''), req.max_alloc_bytes ?? null) };
    } catch (err) {
      out = { ok: false, stage: 'exception', error: String(err?.message ?? err) };
    }
    process.stdout.write(`${JSON.stringify(out)}\n`);
  }
});
"""


def _reject_float_recursive(value: Any, context: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int, Fraction, or discrete values")
    if isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float_recursive(k, context)
            _reject_float_recursive(v, context)
    elif isinstance(value, (list, tuple, set, frozenset)):
        for item in value:
            _reject_float_recursive(item, context)


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _resolve_node_bin() -> str:
    env_node = os.environ.get("DAOLI_NODE_BIN")
    if env_node and os.access(env_node, os.X_OK):
        return env_node
    found = shutil.which("node")
    if found:
        return found
    homebrew_node = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
    if homebrew_node.is_file() and os.access(homebrew_node, os.X_OK):
        return str(homebrew_node)
    raise RuntimeError("Node 23+ (`node`) is required for dual-kernel verification")


def resolve_wasm_target_dir(repo_root: Path | None = None) -> Path:
    """Resolve `daoli-wasm/target`, supporting git worktrees via `git rev-parse --git-common-dir`."""
    env_dir = os.environ.get("DAOLI_WASM_TARGET_DIR")
    if env_dir:
        candidate = Path(env_dir)
        if candidate.is_dir():
            return candidate

    root = repo_root if repo_root is not None else _repo_root()
    local_target = root / "daoli-wasm" / "target"
    if (local_target / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm").is_file():
        return local_target

    try:
        common_git = subprocess.check_output(
            ["git", "rev-parse", "--git-common-dir"],
            cwd=str(root),
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if common_git:
            common_path = Path(common_git)
            if not common_path.is_absolute():
                common_path = (root / common_path).resolve()
            else:
                common_path = common_path.resolve()
            shared_target = common_path.parent / "daoli-wasm" / "target"
            if (shared_target / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm").is_file():
                return shared_target
    except (OSError, subprocess.SubprocessError):
        pass

    raise FileNotFoundError(
        "Unable to locate daoli-wasm/target containing frozen daoli_kernel_wasm.wasm"
    )


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


@dataclass(frozen=True, slots=True)
class ProbeAnswer:
    """One interactive ``探`` guidance probe narrowing ``NeedsGuidance`` inside ``境``."""

    target_slot: str
    condition: SituationCondition | None = None
    calibrated_idiom_condition: SituationCondition | None = None
    mark_resolved_unmapped: str | None = None
    note: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.target_slot, str) or not self.target_slot.strip():
            raise ValueError("ProbeAnswer.target_slot must be a non-empty string")
        _reject_float_recursive(self.note, "ProbeAnswer.note")

    def to_guidance_input(self) -> GuidanceInput:
        """Convert to ``refinement.GuidanceInput`` for monotone resolution."""
        return GuidanceInput(
            target_slot=self.target_slot,
            refinement=self.condition,
            calibrated_idiom_condition=self.calibrated_idiom_condition,
            mark_resolved_unmapped=self.mark_resolved_unmapped,
        )


@dataclass(frozen=True, slots=True)
class SafetyGateVerdict:
    """Explicit verdict for one of the four WEN8 / WFB1 safety gates."""

    gate_id: str
    blocked: bool
    reason: str
    blocked_tokens: tuple[str, ...] = ()
    lean_anchors: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "gate_id": self.gate_id,
            "blocked": self.blocked,
            "reason": self.reason,
            "blocked_tokens": list(self.blocked_tokens),
            "lean_anchors": list(self.lean_anchors),
        }


@dataclass(frozen=True, slots=True)
class DualKernelReceipt:
    """Parity receipt across ``daoli_elab_wasm``, frozen ``daoli_kernel_wasm``, and ``wen-kernel.wasm``."""

    ok: bool
    goal_origin: str
    stratum: str
    dcert_bytes: int
    goal_dcert_bytes: int
    dcert_sha256: str
    root_id: int
    steps: int
    frozen_kernel_bytes: int
    frozen_kernel_sha256: str
    wen_kernel_bytes: int
    wen_kernel_sha256: str
    wen_kernel_imports: int
    wen_kernel_floats: int
    op1_parity: bool
    op2_byte_identical: bool
    op2_deterministic: bool
    lean4_source: str
    lean4_bytes: int
    lean4_sha256: str
    lean4_theorem_count: int
    lean4_zero_sorry: bool
    lean4_zero_axiom: bool
    lean4_zero_propext: bool
    lean4_zero_choice: bool
    lean4_zero_mathlib: bool
    alloc_bytes: int = 0
    max_alloc_bytes: int = 16 * 1024 * 1024
    budget_op_used: str = "op1+op2"
    certification: str = OVERALL_CERTIFICATION

    def is_clean_s1_export(self) -> bool:
        """Return True iff dual-kernel op1/op2 parity and 0-axiom Lean 4 checks hold."""
        return (
            self.ok
            and self.goal_origin == "daoli-goal"
            and self.stratum == "S1"
            and self.op1_parity
            and self.op2_byte_identical
            and self.op2_deterministic
            and self.wen_kernel_imports == 0
            and self.wen_kernel_floats == 0
            and self.lean4_zero_sorry
            and self.lean4_zero_axiom
            and self.lean4_zero_propext
            and self.lean4_zero_choice
            and self.lean4_zero_mathlib
            and "#print axioms " in self.lean4_source
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "goal_origin": self.goal_origin,
            "stratum": self.stratum,
            "dcert_bytes": self.dcert_bytes,
            "goal_dcert_bytes": self.goal_dcert_bytes,
            "dcert_sha256": self.dcert_sha256,
            "root_id": self.root_id,
            "steps": self.steps,
            "frozen_kernel_bytes": self.frozen_kernel_bytes,
            "frozen_kernel_sha256": self.frozen_kernel_sha256,
            "wen_kernel_bytes": self.wen_kernel_bytes,
            "wen_kernel_sha256": self.wen_kernel_sha256,
            "wen_kernel_imports": self.wen_kernel_imports,
            "wen_kernel_floats": self.wen_kernel_floats,
            "op1_parity": self.op1_parity,
            "op2_byte_identical": self.op2_byte_identical,
            "op2_deterministic": self.op2_deterministic,
            "lean4_bytes": self.lean4_bytes,
            "lean4_sha256": self.lean4_sha256,
            "lean4_theorem_count": self.lean4_theorem_count,
            "lean4_zero_sorry": self.lean4_zero_sorry,
            "lean4_zero_axiom": self.lean4_zero_axiom,
            "lean4_zero_propext": self.lean4_zero_propext,
            "lean4_zero_choice": self.lean4_zero_choice,
            "lean4_zero_mathlib": self.lean4_zero_mathlib,
            "alloc_bytes": self.alloc_bytes,
            "max_alloc_bytes": self.max_alloc_bytes,
            "budget_op_used": self.budget_op_used,
            "certification": self.certification,
        }


@dataclass(frozen=True, slots=True)
class IdealWenScenario:
    """Declarative Classical Wen scenario parameterized by pillar and ``境``."""

    scenario_id: str
    pillar: str
    title: str
    natural_wen: str
    situation: SituationModel
    extra_known_glyphs: frozenset[str] = frozenset()
    extra_glyph_frames: Mapping[str, tuple[str, ...]] = field(default_factory=dict)
    omitted_candidates: tuple[str, ...] = ()
    explicit_condition: SituationCondition | None = None
    lowerer: Callable[[IdealWenScenario, TriPartitionResult], str] | None = None


@dataclass(frozen=True, slots=True)
class LadderResult:
    """Full End-to-End Ideal Wen Refinement Ladder output."""

    scenario_id: str
    pillar: str
    natural_wen: str
    normalized_wen: str
    b0_glyphs: tuple[str, ...]
    initial_partition: TriPartitionResult
    resolved_partition: TriPartitionResult
    guidance_reports: tuple[GuidanceResolutionReport, ...]
    safety_gates: tuple[SafetyGateVerdict, ...]
    lean_anchors: tuple[str, ...]
    refused_lowering: bool
    refusal_reasons: tuple[str, ...]
    strict_wen_source: str | None
    dual_kernel_receipt: DualKernelReceipt | None
    overall_certification: str = OVERALL_CERTIFICATION

    def to_dict(self) -> dict[str, Any]:
        return {
            "scenario_id": self.scenario_id,
            "pillar": self.pillar,
            "natural_wen": self.natural_wen,
            "normalized_wen": self.normalized_wen,
            "b0_glyphs": list(self.b0_glyphs),
            "initial_partition": self.initial_partition.to_dict(),
            "resolved_partition": self.resolved_partition.to_dict(),
            "safety_gates": [g.to_dict() for g in self.safety_gates],
            "lean_anchors": list(self.lean_anchors),
            "refused_lowering": self.refused_lowering,
            "refusal_reasons": list(self.refusal_reasons),
            "strict_wen_source": self.strict_wen_source,
            "dual_kernel_receipt": (
                self.dual_kernel_receipt.to_dict() if self.dual_kernel_receipt is not None else None
            ),
            "overall_certification": self.overall_certification,
        }


class DualKernelVerifier:
    """Persistent Node 23 (``--no-maglev``) client for dual-kernel ``op 1`` / ``op 2`` verification."""

    def __init__(self, *, repo_root: Path | None = None, timeout_seconds: int = DEFAULT_NODE_TIMEOUT_SECONDS) -> None:
        self.repo_root: Path = repo_root if repo_root is not None else _repo_root()
        self.timeout_seconds: int = int(timeout_seconds)
        self.target_dir: Path = resolve_wasm_target_dir(self.repo_root)
        self.frozen_path: Path = self.target_dir / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm"
        local_elab_candidates = (
            self.repo_root / "daoli-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_elab_wasm.wasm",
            self.repo_root / "daoli-wasm" / "web" / "dist" / "daoli_elab_wasm.wasm",
            self.target_dir / "wasm32-unknown-unknown" / "release" / "daoli_elab_wasm.wasm",
        )
        self.elab_path: Path = next(
            (cand for cand in local_elab_candidates if cand.is_file()),
            local_elab_candidates[-1],
        )
        self.stage2_path: Path = self.target_dir / "phase4b" / "wen-stage2.wasm"
        self.bundle_path: Path = self.repo_root / "daoli-wasm" / "wen-kernel" / "bundle.mjs"
        self.triangle_path: Path = self.repo_root / "daoli-wasm" / "wen-kernel" / "triangle_verify.mjs"
        self._lock = threading.RLock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._buf = bytearray()
        self._seq: int = 0

        self._verify_frozen_kernel_integrity()

    def _verify_frozen_kernel_integrity(self) -> None:
        if not self.frozen_path.is_file():
            raise FileNotFoundError(f"Missing frozen kernel at {self.frozen_path}")
        size = self.frozen_path.stat().st_size
        sha = _sha256_file(self.frozen_path)
        if size != FROZEN_KERNEL_BYTES or sha != FROZEN_KERNEL_SHA256:
            raise RuntimeError(
                f"Frozen daoli_kernel_wasm.wasm integrity failure: size={size}, sha256={sha}"
            )
        for req_path in (self.elab_path, self.stage2_path, self.bundle_path, self.triangle_path):
            if not req_path.is_file():
                raise FileNotFoundError(f"Missing dual-kernel dependency: {req_path}")

    def _spawn(self) -> subprocess.Popen[bytes]:
        node_bin = _resolve_node_bin()
        self._buf.clear()
        proc = subprocess.Popen(
            [
                node_bin,
                "--no-maglev",
                "--input-type=module",
                "-e",
                _NODE_DUAL_KERNEL_SCRIPT,
                "ideal-wen-bridge",
                str(self.bundle_path),
                str(self.triangle_path),
                str(self.elab_path),
                str(self.frozen_path),
                str(self.stage2_path),
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=str(self.repo_root),
        )
        self._proc = proc
        return proc

    def close(self) -> None:
        """Close the persistent Node 23 worker cleanly."""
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

    def __enter__(self) -> DualKernelVerifier:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def _read_line(self, proc: subprocess.Popen[bytes]) -> bytes:
        stdout = proc.stdout
        if stdout is None:
            raise RuntimeError("Dual-kernel Node stdout closed")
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
                    raise TimeoutError(f"Dual-kernel verification timed out after {self.timeout_seconds}s")
                chunk = os.read(fd, _READ_CHUNK_BYTES)
                if not chunk:
                    stderr_msg = ""
                    if proc.stderr is not None:
                        try:
                            stderr_msg = proc.stderr.read().decode("utf-8", "replace").strip()
                        except OSError:
                            stderr_msg = ""
                    raise RuntimeError(stderr_msg or "Dual-kernel Node process terminated unexpectedly")
                self._buf.extend(chunk)
        finally:
            sel.close()

    def verify_source(self, source: str, *, max_alloc_bytes: int | None = None) -> DualKernelReceipt:
        """Compile ``source`` with ``daoli_elab_wasm`` and verify parity across both kernels."""
        if not isinstance(source, str) or not source.strip():
            raise ValueError("verify_source requires non-empty strict .wen source")
        req_obj: dict[str, Any] = {"id": None, "source": source}
        if max_alloc_bytes is not None:
            clamped = max(256, min(int(max_alloc_bytes), 128 * 1024 * 1024))
            req_obj["max_alloc_bytes"] = clamped
        with self._lock:
            self._verify_frozen_kernel_integrity()
            proc = self._proc
            if proc is None or proc.poll() is not None:
                proc = self._spawn()
            if proc.stdin is None:
                raise RuntimeError("Dual-kernel Node stdin closed")
            self._seq += 1
            req_obj["id"] = self._seq
            req = json.dumps(
                req_obj,
                ensure_ascii=False,
                separators=(",", ":"),
            ).encode("utf-8") + b"\n"
            proc.stdin.write(req)
            proc.stdin.flush()
            raw = self._read_line(proc)
            payload = json.loads(raw.decode("utf-8"))

        if not payload.get("ok"):
            raise RuntimeError(f"Dual-kernel verification failed at stage {payload.get('stage')}: {payload.get('error') or payload}")

        receipt = DualKernelReceipt(
            ok=True,
            goal_origin=str(payload["goal_origin"]),
            stratum=str(payload["stratum"]),
            dcert_bytes=int(payload["dcert_bytes"]),
            goal_dcert_bytes=int(payload["goal_dcert_bytes"]),
            dcert_sha256=str(payload["dcert_sha256"]),
            root_id=int(payload["root_id"]),
            steps=int(payload["steps"]),
            frozen_kernel_bytes=int(payload["frozen_kernel_bytes"]),
            frozen_kernel_sha256=str(payload["frozen_kernel_sha256"]),
            wen_kernel_bytes=int(payload["wen_kernel_bytes"]),
            wen_kernel_sha256=str(payload["wen_kernel_sha256"]),
            wen_kernel_imports=int(payload["wen_kernel_imports"]),
            wen_kernel_floats=int(payload["wen_kernel_floats"]),
            op1_parity=bool(payload["op1_parity"]),
            op2_byte_identical=bool(payload["op2_byte_identical"]),
            op2_deterministic=bool(payload["op2_deterministic"]),
            lean4_source=str(payload["lean4_source"]),
            lean4_bytes=int(payload["lean4_bytes"]),
            lean4_sha256=str(payload["lean4_sha256"]),
            lean4_theorem_count=int(payload["lean4_theorem_count"]),
            lean4_zero_sorry=bool(payload["lean4_zero_sorry"]),
            lean4_zero_axiom=bool(payload["lean4_zero_axiom"]),
            lean4_zero_propext=bool(payload["lean4_zero_propext"]),
            lean4_zero_choice=bool(payload["lean4_zero_choice"]),
            lean4_zero_mathlib=bool(payload["lean4_zero_mathlib"]),
            alloc_bytes=int(payload.get("alloc_bytes", 0)),
            max_alloc_bytes=int(payload.get("max_alloc_bytes", 16 * 1024 * 1024)),
            budget_op_used=str(payload.get("budget_op_used", "op1+op2")),
        )
        if not receipt.is_clean_s1_export():
            raise RuntimeError(f"Dual-kernel export violated S1 0-axiom gate: {receipt.to_dict()}")
        return receipt


_SHARED_VERIFIER_LOCK = threading.Lock()
_SHARED_VERIFIER: DualKernelVerifier | None = None


def get_shared_dual_kernel_verifier() -> DualKernelVerifier:
    """Return a lazily-initialized process-wide ``DualKernelVerifier``."""
    global _SHARED_VERIFIER
    with _SHARED_VERIFIER_LOCK:
        if _SHARED_VERIFIER is None:
            _SHARED_VERIFIER = DualKernelVerifier()
            atexit.register(_SHARED_VERIFIER.close)
        return _SHARED_VERIFIER


def verify_wen_dual_kernel(
    source: str,
    *,
    verifier: DualKernelVerifier | None = None,
    max_alloc_bytes: int | None = None,
) -> DualKernelReceipt:
    """Verify strict ``.wen`` source across ``daoli_elab_wasm``, frozen kernel, and ``wen-kernel.wasm``."""
    client = verifier if verifier is not None else get_shared_dual_kernel_verifier()
    return client.verify_source(source, max_alloc_bytes=max_alloc_bytes)


def _collect_fw2_and_u_tokens(basis_table: BasisTable) -> tuple[frozenset[str], frozenset[str]]:
    """Collect all S3 normative glyphs and U reading glyphs from ``basis_table``."""
    s3_glyphs: set[str] = set(DEFAULT_FW2_NORMATIVE_GLYPHS) | {"愿", "生", "义"}
    u_glyphs: set[str] = {"读"}

    for g, meta in basis_table.primitives.items():
        st = str(meta.get("stratum", ""))
        if st == "S3":
            s3_glyphs.add(g)
        elif st == "U":
            u_glyphs.add(g)

    for m_name, m_meta in basis_table.macro_expansions.items():
        st = str(m_meta.get("stratum", ""))
        tokens = {tok.strip() for tok in st.replace(",", "|").split("|") if tok.strip()}
        head = m_name.split("[", 1)[0].strip()
        if "S3" in tokens and head:
            s3_glyphs.add(head)
        if "U" in tokens and head:
            u_glyphs.add(head)

    legacy_431 = basis_table.contraction_mappings.get("legacy_431_summary", {})
    if isinstance(legacy_431, Mapping):
        for entry in legacy_431.get("all_431_entries", []) or []:
            if not isinstance(entry, Mapping):
                continue
            g = str(entry.get("glyph", "")).strip()
            st = str(entry.get("stratum", "")).strip()
            if g and st == "S3":
                s3_glyphs.add(g)
            elif g and st == "U":
                u_glyphs.add(g)

    return frozenset(s3_glyphs), frozenset(u_glyphs)


def detect_normative_or_reading_smuggling(
    raw_text: str,
    *,
    basis_table: BasisTable | None = None,
    requested_lean_anchors: Sequence[str] = (),
) -> tuple[bool, tuple[str, ...], str]:
    """Detect S3 normative or U reading tokens and enforce ``lean_anchors = []`` (``独 ⊭``)."""
    bt = basis_table if basis_table is not None else load_default_basis_table()
    s3_glyphs, u_glyphs = _collect_fw2_and_u_tokens(bt)
    norm_text = normalize_classical_text(raw_text)

    hits: list[str] = []
    for match in _BRACKET_TAG_TOKEN_RE.finditer(norm_text):
        tok_glyph, stratum_tag = match.group(1), match.group(2)
        if stratum_tag in ("S3", "U"):
            tag = f"{tok_glyph}[{stratum_tag}]"
            if tag not in hits:
                hits.append(tag)

    stripped = _STRATUM_TAG_RE.sub("", norm_text)
    for ch in stripped:
        if ch in u_glyphs:
            tag = f"U:{ch}"
            if tag not in hits:
                hits.append(tag)
        elif ch in s3_glyphs:
            tag = f"S3:{ch}"
            if tag not in hits:
                hits.append(tag)

    detected = bool(hits)
    if detected and requested_lean_anchors:
        raise FirewallError(
            "E-FW2-SMUGGLE",
            f"Stratum S3/U expression {raw_text!r} ({hits}) cannot declare lean_anchors={list(requested_lean_anchors)!r}",
        )
    if detected:
        reason = (
            f"独 ⊭ / Reading isolation: detected S3/U tokens {tuple(hits)}; "
            "lean_anchors locked to [] and S1 certification refused"
        )
    else:
        reason = "Clean S1/S2 expression (no S3 normative or U reading tokens)"
    return detected, tuple(hits), reason


def _sanitize_ident(text: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", text)
    if not cleaned or cleaned[0].isdigit():
        cleaned = f"k_{cleaned}"
    return cleaned


def _condition_nat_count(cond: SituationCondition) -> int:
    return len(cond.constraints)


def _wen_nat_literal(n: int) -> str:
    if n < 0:
        raise ValueError(f"Expected non-negative integer for Wen Nat literal, got {n}")
    out = "零"
    for _ in range(n):
        out = f"(继 {out})"
    return out


def _lower_p1_guanmang_yanjie(scenario: IdealWenScenario, partition: TriPartitionResult) -> str:
    """Lower resolved P1 (`观盲/验界`) tri-partition to strict `compress-v2` `S1` `.wen`."""
    sid = _sanitize_ident(scenario.scenario_id)
    witness_count = _condition_nat_count(partition.composed_condition)
    nat_w = _wen_nat_literal(witness_count)
    return "\n".join([
        f"// Ideal Wen Lowering P1 (观盲/验界): {scenario.title} [{scenario.situation.situation_id}] (compress-v2, S1)",
        "序。",
        "型 Exists.{u} {α:Sort u} (P:α->命):命 曰 mk (w:α) (h:P w)。",
        "律 eq_subst.{u} {A:Type u} (P:A->命) {x y:A} (q:x=y) (h:P x):P y 证 确 (@同之归.{succ u,0} A x (函 z _=>P z) h y q)。",
        "律 fstP (A B:命) (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。",
        "律 sndP (A B:命) (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。",
        "域.{u} (U:Type u) 曰 {",
        " 定 Box (R:U->U->命) (P:U->命) (x:U):命 曰 ∀ y:U,R x y->P y。",
        " 定 Closed (R:U->U->命) (P:U->命):命 曰 ∀ x:U,P x->Box U R P x。",
        f" 律 {sid}_agree_refutes_exact (A:U->U->命) (P:U->命) (x y:U) (g:A x y) (p:P x) (n:~P y) (c:U->命) (d:Closed U A c):",
        "  ((∀ u:U,c u->P u)->~c x)∧(((∀ u:U,P u->c u)->c y)∧~((∀ u:U,P u->c u)∧(∀ u:U,c u->P u))) 证",
        "  立、· 入 s k、推、· 立、· 入 k、推、· 入 b、拆 b 曰 ⟨k,s⟩、推。",
        "}",
        "域.{u,v} (Tr:Type u) (Q:Type v) (obs:数->Tr->Q) (T:数) 曰 {",
        f" 律 {sid}_prefix_factored_closed (H:Q->命):Closed.{{u}} Tr (函 (x y:Tr)=>obs T x=obs T y) (函 (x:Tr)=>H (obs T x)) 证",
        "  入 x hx y e、确 (eq_subst.{v} H e hx)。",
        f" 律 {sid}_sound_prefix_guard (Bad:Tr->命) (t1 t2:Tr) (hp:obs T t1=obs T t2) (hb:Bad t1)",
        "  (m:Q->DBool) (hs:∀ t:Tr,Bad t->m (obs T t)=DBool.bfalse):m (obs T t2)=DBool.bfalse 证",
        f"  确 (@{sid}_prefix_factored_closed.{{u,v}} Tr Q obs T (函 q=>m q=DBool.bfalse) t1 (hs t1 hb) t2 hp)。",
        "}",
        f"定 {sid}_preserved_count:数 曰 {nat_w}。",
        f"律 {sid}_p1_all (P:命) (h:P):P 证",
        f" 确 (令 _:=@{sid}_agree_refutes_exact.{{0}}; 令 _:=@{sid}_prefix_factored_closed.{{0,0}}; 令 _:=@{sid}_sound_prefix_guard.{{0,0}}; 令 _:=@{sid}_preserved_count; h)。",
    ])


def _lower_p2_cunhao(scenario: IdealWenScenario, partition: TriPartitionResult) -> str:
    """Lower resolved P2 (`存耗`) tri-partition to strict `compress-v2` `S1` `.wen`."""
    sid = _sanitize_ident(scenario.scenario_id)
    min_reserve = 2
    reserve_fc = partition.composed_condition.get_constraint("reserve_buffer")
    if reserve_fc is not None and isinstance(reserve_fc.min_val, int):
        min_reserve = reserve_fc.min_val
    nat_min = _wen_nat_literal(min_reserve)
    return "\n".join([
        f"// Ideal Wen Lowering P2 (存耗): {scenario.title} [{scenario.situation.situation_id}] (compress-v2, S1)",
        "序。",
        "型 Exists.{u} {α:Sort u} (P:α->命):命 曰 mk (w:α) (h:P w)。",
        "型 List.{u} (α:Type u):Type u 曰 nil、cons (hd:α) (tl:List.{u} α)。",
        "型 Le (n:数):数->命 曰 refl:Le n n、step (m:数) (h:Le n m):Le n (继 m)。",
        "律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。",
        "律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。",
        "律 le_trans {a b c:数} (h1:Le a b) (h2:Le b c):Le a c 证",
        " 确 (Le.rec b (函 z _=>Le a z) h1 (函 z _ ih=>Le.step a z ih) c h2)。",
        "型 Process.{u,v} (S:Type u) (A:Type v):Type (max u v) 曰 mk (step:S->A->S->命)。",
        "定 Process.step.{u,v} (S:Type u) (A:Type v) (P:Process.{u,v} S A):S->A->S->命 曰",
        " Process.rec.{u,v,max (succ u) (succ v)} S A (函 (_:Process S A)=>S->A->S->命) (函 (st:S->A->S->命)=>st) P。",
        "型 Trace.{u,v} (S:Type u) (A:Type v) (P:Process.{u,v} S A):S->List.{v} A->S->命 曰",
        " nil (s:S):Trace.{u,v} S A P s (List.nil.{v} A) s、",
        " cons (s m t:S) (a:A) (as:List.{v} A) (hs:Process.step.{u,v} S A P s a m) (ht:Trace.{u,v} S A P m as t):Trace.{u,v} S A P s (List.cons.{v} A a as) t。",
        "定 Box.{u} (S:Type u) (R:S->S->命) (P:S->命) (x:S):命 曰 ∀ y:S,R x y->P y。",
        "定 PostFixed.{u} (S:Type u) (F:(S->命)->S->命) (K:S->命):命 曰 ∀ x:S,K x->F K x。",
        "定 Gfp.{u} (S:Type u) (F:(S->命)->S->命) (x:S):命 曰 Exists.{succ u} (函 (K:S->命)=>PostFixed.{u} S F K∧K x)。",
        "定 guardBoxOp.{u} (S:Type u) (R:S->S->命) (guard K:S->命) (x:S):命 曰 guard x∧Box.{u} S R K x。",
        "定 procStepRel.{u,v} (S:Type u) (A:Type v) (P:Process.{u,v} S A) (s t:S):命 曰 Exists.{succ v} (函 (a:A)=>Process.step.{u,v} S A P s a t)。",
        f"定 {sid}_cut_at:数 曰 {nat_min}。",
        f"律 {sid}_dissipative_step_viable (S:Type 0) (A:Type 0) (storage draw supply:S->数) (P:Process.{{0,0}} S A)",
        " (hbal:∀ (s:S) (a:A) (t:S),Process.step.{0,0} S A P s a t->Le (storage s) (storage t))",
        " (s t:S) (a:A) (hs:Process.step.{0,0} S A P s a t)",
        f" (hres:Le {sid}_cut_at (storage s)):Le {sid}_cut_at (storage t) 证",
        f" 确 (le_trans hres (hbal s a t hs))。",
        f"律 {sid}_viability_gfp_trace.{{u,v}} (S:Type u) (A:Type v) (P:Process.{{u,v}} S A) (guard:S->命) (x:S)",
        " (hG:Gfp.{u} S (guardBoxOp.{u} S (procStepRel.{u,v} S A P) guard) x)",
        " (y:S) (tr_acts:List.{v} A) (hTr:Trace.{u,v} S A P x tr_acts y):guard y 证",
        " 拆 hG 曰 ⟨K,⟨hPF,hKx⟩⟩、",
        " 确 (fstP (hPF y (Trace.rec S A P (函 u _ v _=>K u->K v) (函 _ hk=>hk)",
        "  (函 u m _ a _ hSt _ ih hKu=>ih ((sndP (hPF u hKu)) m ⟨a,hSt⟩)) x tr_acts y hTr hKx)))。",
        f"律 {sid}_p2_all (P:命) (h:P):P 证",
        f" 确 (令 _:=@{sid}_dissipative_step_viable; 令 _:=@{sid}_viability_gfp_trace.{{0,0}}; 令 _:=@{sid}_cut_at; h)。",
    ])


def _lower_p3_hezu(scenario: IdealWenScenario, partition: TriPartitionResult) -> str:
    """Lower resolved P3 (`合阻`) tri-partition to strict `compress-v2` `S1` `.wen`."""
    sid = _sanitize_ident(scenario.scenario_id)
    witness_count = _condition_nat_count(partition.composed_condition)
    nat_w = _wen_nat_literal(witness_count)
    return "\n".join([
        f"// Ideal Wen Lowering P3 (合阻): {scenario.title} [{scenario.situation.situation_id}] (compress-v2, S1)",
        "序。",
        "型 OrderedScale.{u} (V:Type u):Type u 曰",
        " mk (zero:V) (add:V->V->V) (le:V->V->命)",
        "  (le_refl:∀ a:V,le a a)",
        "  (le_trans:∀ a b c:V,le a b->le b c->le a c)",
        "  (zero_add:∀ a:V,add zero a=a)",
        "  (add_zero:∀ a:V,add a zero=a)",
        "  (add_le_add:∀ a b c d:V,le a b->le c d->le (add a c) (add b d))。",
        "定 OS_zero.{u} (V:Type u) (M:OrderedScale.{u} V):V 曰",
        " OrderedScale.rec.{u,succ u} V (函 (_:OrderedScale.{u} V)=>V)",
        "  (函 (z:V) (ad:V->V->V) (le:V->V->命) (_:∀ a:V,le a a) (_:∀ a b c:V,le a b->le b c->le a c) (_:∀ a:V,ad z a=a) (_:∀ a:V,ad a z=a) (_:∀ a b c d:V,le a b->le c d->le (ad a c) (ad b d))=>z) M。",
        "定 OS_add.{u} (V:Type u) (M:OrderedScale.{u} V):V->V->V 曰",
        " OrderedScale.rec.{u,succ u} V (函 (_:OrderedScale.{u} V)=>V->V->V)",
        "  (函 (z:V) (ad:V->V->V) (le:V->V->命) (_:∀ a:V,le a a) (_:∀ a b c:V,le a b->le b c->le a c) (_:∀ a:V,ad z a=a) (_:∀ a:V,ad a z=a) (_:∀ a b c d:V,le a b->le c d->le (ad a c) (ad b d))=>ad) M。",
        "定 OS_le.{u} (V:Type u) (M:OrderedScale.{u} V):V->V->命 曰",
        " OrderedScale.rec.{u,succ u} V (函 (_:OrderedScale.{u} V)=>V->V->命)",
        "  (函 (z:V) (ad:V->V->V) (le:V->V->命) (_:∀ a:V,le a a) (_:∀ a b c:V,le a b->le b c->le a c) (_:∀ a:V,ad z a=a) (_:∀ a:V,ad a z=a) (_:∀ a b c d:V,le a b->le c d->le (ad a c) (ad b d))=>le) M。",
        "律 OS_le_trans.{u} (V:Type u) (M:OrderedScale.{u} V) {a b c:V} (h1:OS_le V M a b) (h2:OS_le V M b c):OS_le V M a c 证",
        " 确 (OrderedScale.rec.{u,0} V (函 m=>OS_le V m a b->OS_le V m b c->OS_le V m a c) (函 _ _ _ _ ht _ _ _=>ht a b c) M h1 h2)。",
        "型 QuasiDist.{u,v} (V:Type u) (M:OrderedScale.{u} V) (S:Type v):Type (max u v) 曰",
        " mk (d:S->S->V) (refl:∀ x:S,d x x=OS_zero.{u} V M) (tri:∀ x y z:S,OS_le.{u} V M (d x z) (OS_add.{u} V M (d x y) (d y z)))。",
        "定 QD_d.{u,v} (V:Type u) (M:OrderedScale.{u} V) (S:Type v) (q:QuasiDist.{u,v} V M S):S->S->V 曰",
        " QuasiDist.rec.{u,v,succ (max u v)} V M S (函 (_:QuasiDist.{u,v} V M S)=>S->S->V)",
        "  (函 (d:S->S->V) (_:∀ x:S,d x x=OS_zero V M) (_:∀ x y z:S,OS_le V M (d x z) (OS_add V M (d x y) (d y z)))=>d) q。",
        "定 IsScaleDPI.{u,v,w} (V:Type u) (M:OrderedScale.{u} V) (S:Type v) (T:Type w) (dS:QuasiDist.{u,v} V M S) (dT:QuasiDist.{u,w} V M T) (f:S->T):命 曰",
        " ∀ x y:S,OS_le V M (QD_d V M T dT (f x) (f y)) (QD_d V M S dS x y)。",
        "定 ContextDominates.{u,v} (C:Type u) (S:Type v) (live:C->S->命) (s t:S):命 曰 ∀ c:C,live c s->live c t。",
        f"律 {sid}_dpi_scale_comp.{{u,v,w,z}} (V:Type u) (M:OrderedScale.{{u}} V) (S:Type v) (T:Type w) (W:Type z)",
        " (dS:QuasiDist.{u,v} V M S) (dT:QuasiDist.{u,w} V M T) (dW:QuasiDist.{u,z} V M W)",
        " (g:T->W) (f:S->T) (hg:IsScaleDPI V M T W dT dW g) (hf:IsScaleDPI V M S T dS dT f):IsScaleDPI V M S W dS dW (函 (x:S)=>g (f x)) 证",
        " 入 x y、确 (OS_le_trans V M (hg (f x) (f y)) (hf x y))。",
        f"律 {sid}_glued_context_dominates.{{u,v}} (C:Type u) (S:Type v) (live:C->S->命) (s m t:S)",
        " (h1:ContextDominates.{u,v} C S live s m) (h2:ContextDominates.{u,v} C S live m t):ContextDominates.{u,v} C S live s t 证",
        " 入 c hc、确 (h2 c (h1 c hc))。",
        f"定 {sid}_glued_dims:数 曰 {nat_w}。",
        f"律 {sid}_p3_all (P:命) (h:P):P 证",
        f" 确 (令 _:=@{sid}_dpi_scale_comp.{{0,0,0,0}}; 令 _:=@{sid}_glued_context_dominates.{{0,0}}; 令 _:=@{sid}_glued_dims; h)。",
    ])


def _lower_p4_zhankai(scenario: IdealWenScenario, partition: TriPartitionResult) -> str:
    """Lower resolved P4 (`展开`) tri-partition to strict `compress-v2` `S1` `.wen`."""
    sid = _sanitize_ident(scenario.scenario_id)
    stage_min = 1
    stage_fc = partition.composed_condition.get_constraint("unfolding_stage")
    if stage_fc is not None and isinstance(stage_fc.min_val, int):
        stage_min = stage_fc.min_val
    nat_stage = _wen_nat_literal(stage_min)
    return "\n".join([
        f"// Ideal Wen Lowering P4 (展开): {scenario.title} [{scenario.situation.situation_id}] (compress-v2, S1)",
        "序。",
        "型 Exists.{u} {α:Sort u} (P:α->命):命 曰 mk (w:α) (h:P w)。",
        "律 eq_subst.{u} {A:Type u} (P:A->命) {x y:A} (q:x=y) (hx:P x):P y 证 确 (@同之归.{succ u,0} A x (函 z _=>P z) hx y q)。",
        "律 eq_symm.{u} {A:Type u} {x y:A} (q:x=y):y=x 证 确 (eq_subst (函 z=>z=x) q (自同 x))。",
        "律 congrSucc {a b:数} (h:a=b):继 a=继 b 证 确 (eq_subst (函 z=>继 a=继 z) h (自同 (继 a)))。",
        "律 dadd_zero (n:数):加 n 零=n 证 归 n、自反、确 (congrSucc ih)。",
        "律 dadd_succ (n m:数):加 n (继 m)=继 (加 n m) 证 归 n、自反、确 (congrSucc ih)。",
        "域.{u,v} {A:Type u} {B:Type v} (same:B->B->命) 曰 {",
        " 定 Says (ψ:A->A->B) (g:A->B):命 曰 Exists (函 (a:A)=>∀ x:A,same (ψ a x) (g x))。",
        " 定 gap (f:B->B) (ψ:A->A->B) (x:A):B 曰 f (ψ x x)。",
        " 定 Moves (f:B->B):命 曰 ∀ b:B,~same b (f b)。",
        f" 律 {sid}_gap_unsaid (f:B->B) (mv:Moves same f) (ψ:A->A->B):~Says same ψ (gap f ψ) 证",
        "  入 hEx、拆 hEx 曰 ⟨a,h⟩、确 (mv (ψ a a) (h a))。",
        "}",
        "构 Unfolds.{u,v} {A:Type u} {B:Type v} (same:B->B->命) (f:B->B) (φ:数->A->A->B):命 曰",
        " keeps:∀ n:数,∀ g:A->B,@Says.{u,v} A B same (φ n) g->@Says.{u,v} A B same (φ (继 n)) g、",
        " chases:∀ n:数,@Says.{u,v} A B same (φ (继 n)) (@gap.{u,v} A B f (φ n))。",
        "域.{u,v} {A:Type u} {B:Type v} (same:B->B->命) (f:B->B) (φ:数->A->A->B) 曰 {",
        f" 律 {sid}_unfolds_keeps_on (U:Unfolds same f φ) (g:A->B) (n k:数) (h:Says same (φ n) g):Says same (φ (加 n k)) g 证",
        "  确 (数之归 (函 m=>Says same (φ (加 n m)) g)",
        "   (eq_subst (函 z=>Says same (φ z) g) (eq_symm (dadd_zero n)) h)",
        "   (函 m ih=>eq_subst (函 z=>Says same (φ z) g) (eq_symm (dadd_succ n m)) ((Unfolds.keeps U) (加 n m) g ih)) k)。",
        f" 律 {sid}_unfolds_never_returns (U:Unfolds same f φ) (mv:Moves same f) (n k:数):",
        "  ~(∀ g:A->B,Says same (φ (加 (继 n) k)) g->Says same (φ n) g) 证",
        f"  入 bk、确 ({sid}_gap_unsaid same f mv (φ n) (bk _ ({sid}_unfolds_keeps_on same f φ U _ (继 n) k ((Unfolds.chases U) n))))。",
        "}",
        f"定 {sid}_stage_floor:数 曰 {nat_stage}。",
        f"律 {sid}_p4_all (P:命) (h:P):P 证",
        f" 确 (令 _:=@{sid}_gap_unsaid.{{0,0}}; 令 _:=@{sid}_unfolds_never_returns.{{0,0}}; 令 _:=@{sid}_stage_floor; h)。",
    ])


_DEFAULT_PILLAR_LOWERERS: dict[str, Callable[[IdealWenScenario, TriPartitionResult], str]] = {
    "P1": _lower_p1_guanmang_yanjie,
    "P2": _lower_p2_cunhao,
    "P3": _lower_p3_hezu,
    "P4": _lower_p4_zhankai,
}


def lower_to_strict_wen(
    scenario: IdealWenScenario,
    partition: TriPartitionResult,
    *,
    safety_gates: Sequence[SafetyGateVerdict] = (),
) -> tuple[str | None, tuple[str, ...]]:
    """Deterministically lower a resolved ``INTACT`` partition to strict ``compress-v2`` ``S1`` ``.wen``.

    Refuses lowering if ANY safety gate blocked, if ``partition.fate`` is not ``INTACT``,
    or if ``partition.fiber_analysis.status`` is not ``CONTEXT_EQ``.
    """
    refusals: list[str] = []
    for gate in safety_gates:
        if gate.blocked:
            refusals.append(f"[{gate.gate_id}] {gate.reason}")
    if partition.fw2_smuggling_detected:
        refusals.append("[FW2_NORMATIVE_SMUGGLING] Cannot lower S3/U expression to S1")
    if partition.has_open_locus:
        refusals.append("[UNMAPPED_YET] Unresolved OPEN_LOCUS slots refuse guessing")
    if partition.conflict_bottom or partition.fate is ExpressionFate.CONFLICT_BOTTOM:
        refusals.append("[CONFLICT_BOTTOM] Over-constrained conflict (⊥) refuses lowering")
    if partition.fate is not ExpressionFate.INTACT or partition.needs_guidance:
        missing = [item.slot_or_token for item in partition.needs_guidance]
        refusals.append(f"[NEEDS_GUIDANCE] Unresolved 缺 slots {missing!r} refuse S1 lowering")
    if partition.fiber_analysis.status is not FiberStatus.CONTEXT_EQ:
        refusals.append(f"[FIBER_SPLIT] Fiber status {partition.fiber_analysis.status.value} is not ContextEq")

    if refusals:
        return None, tuple(refusals)

    fn = scenario.lowerer or _DEFAULT_PILLAR_LOWERERS.get(scenario.pillar)
    if fn is None:
        raise ValueError(f"No strict .wen lowerer registered for pillar {scenario.pillar!r}")
    return fn(scenario, partition), ()


class IdealWenRefinementSession:
    """Interactive ``B_0 + (定 | 略 | 缺) -> 探 -> 境移 -> Strict .wen -> Dual-Kernel`` session."""

    def __init__(
        self,
        scenario: IdealWenScenario,
        *,
        basis_table: BasisTable | None = None,
        verifier: DualKernelVerifier | None = None,
    ) -> None:
        self.scenario: IdealWenScenario = scenario
        self.basis_table: BasisTable = basis_table if basis_table is not None else load_default_basis_table()
        self.verifier: DualKernelVerifier | None = verifier
        self.normalized_wen: str = normalize_classical_text(scenario.natural_wen)

        self.expr: ComposedExpression = parse_wen_expression(
            scenario.natural_wen,
            expr_id=scenario.scenario_id,
            basis_table=self.basis_table,
            explicit_condition=scenario.explicit_condition,
            extra_known_glyphs=scenario.extra_known_glyphs,
            extra_glyph_frames=scenario.extra_glyph_frames,
        )
        if scenario.omitted_candidates:
            merged_omitted = list(self.expr.omitted_candidates)
            for cand in scenario.omitted_candidates:
                if cand not in merged_omitted:
                    merged_omitted.append(cand)
            self.expr = ComposedExpression(
                expr_id=self.expr.expr_id,
                raw_text=self.expr.raw_text,
                clauses=self.expr.clauses,
                composition_op=self.expr.composition_op,
                omitted_candidates=tuple(merged_omitted),
                explicit_condition=self.expr.explicit_condition,
            )

        self.current_situation: SituationModel = scenario.situation
        self.scope_guard: ScopeGuard = ScopeGuard(
            scenario.situation,
            self.expr.explicit_condition or SituationCondition.top(label=scenario.scenario_id),
        )
        for slot in self.expr.omitted_candidates:
            is_req = any(slot in cl.required_slots for cl in self.expr.clauses)
            self.scope_guard.register_omission(slot, is_required_frame_slot=is_req)

        self.initial_partition: TriPartitionResult = analyze_tri_partition(
            self.expr,
            self.current_situation,
            scope_guard=self.scope_guard,
        )
        self.current_partition: TriPartitionResult = self.initial_partition
        self.guidance_reports: list[GuidanceResolutionReport] = []
        self.shift_elevations: list[OmissionRecord] = []

    def evaluate_safety_gates(
        self,
        *,
        requested_lean_anchors: Sequence[str] = (),
    ) -> tuple[SafetyGateVerdict, ...]:
        """Evaluate all 4 safety gates against the current session state."""
        gates: list[SafetyGateVerdict] = []

        # Gate 1: Underspecified clauses (`抓则稳` etc.)
        underspec_tokens = tuple(
            i.slot_or_token
            for i in self.current_partition.needs_guidance
            if i.kind is GuidanceKind.STRUCTURAL_UNDERSPECIFICATION
            or i.kind is GuidanceKind.EMERGENT_COMPOSITIONAL_SPLIT
        )
        gates.append(
            SafetyGateVerdict(
                gate_id="UNDERSPECIFIED",
                blocked=bool(underspec_tokens),
                reason=(
                    f"Underspecified required slots {underspec_tokens!r} remain 缺"
                    if underspec_tokens
                    else "All required structural slots are framed in 境"
                ),
                blocked_tokens=underspec_tokens,
            )
        )

        # Gate 2: `unmapped_yet` (`如...`)
        unmapped_tokens = tuple(
            i.slot_or_token
            for i in self.current_partition.needs_guidance
            if i.kind is GuidanceKind.UNMAPPED_YET_OPEN_LOCUS
        )
        gates.append(
            SafetyGateVerdict(
                gate_id="UNMAPPED_YET",
                blocked=bool(unmapped_tokens),
                reason=(
                    f"Rule 2 unmapped_yet tokens {unmapped_tokens!r} remain OPEN_LOCUS (refusing guess)"
                    if unmapped_tokens
                    else "No unresolved unmapped_yet tokens"
                ),
                blocked_tokens=unmapped_tokens,
            )
        )

        # Gate 3: Situation shift invalidation (`σ -> σ'`)
        shift_tokens = tuple(
            i.slot_or_token
            for i in self.current_partition.needs_guidance
            if i.kind is GuidanceKind.SITUATION_SHIFT_INVALIDATION
        )
        gates.append(
            SafetyGateVerdict(
                gate_id="SITUATION_SHIFT",
                blocked=bool(shift_tokens),
                reason=(
                    f"Situation shift σ -> σ' invalidated prior 略 slots {shift_tokens!r} into 缺"
                    if shift_tokens
                    else "No unaddressed situation-shift invalidations"
                ),
                blocked_tokens=shift_tokens,
            )
        )

        # Gate 4: Normative / reading smuggling (`愿` / `生[S3]` / `义[S3]` / `读[U]`)
        fw2_detected, fw2_hits, fw2_reason = detect_normative_or_reading_smuggling(
            self.scenario.natural_wen,
            basis_table=self.basis_table,
            requested_lean_anchors=requested_lean_anchors,
        )
        gates.append(
            SafetyGateVerdict(
                gate_id="FW2_NORMATIVE_SMUGGLING",
                blocked=fw2_detected,
                reason=fw2_reason,
                blocked_tokens=fw2_hits,
                lean_anchors=(),
            )
        )
        return tuple(gates)

    def apply_probes(self, probes: Sequence[ProbeAnswer]) -> GuidanceResolutionReport:
        """Apply monotone ``探`` probe answers inside ``境``."""
        if not probes:
            raise ValueError("apply_probes requires at least one ProbeAnswer")
        guidance_inputs = tuple(p.to_guidance_input() for p in probes)
        probed_slots = {p.target_slot for p in probes}
        report = resolve_guidance(
            self.expr,
            self.current_situation,
            guidance_inputs,
            scope_guard=None,
        )
        if not report.monotone_narrowing_verified:
            raise RuntimeError("Non-monotone guidance update detected in 探 probe resolution")

        self.guidance_reports.append(report)
        self.expr = ComposedExpression(
            expr_id=self.expr.expr_id,
            raw_text=self.expr.raw_text,
            clauses=tuple(
                ClauseSpec(
                    clause_id=cl.clause_id,
                    raw_text=cl.raw_text,
                    condition=cl.condition,
                    basis_glyphs=cl.basis_glyphs,
                    required_slots=cl.required_slots,
                    unmapped_tokens=tuple(
                        t for t in cl.unmapped_tokens
                        if t not in {
                            p.mark_resolved_unmapped.removeprefix("unmapped_yet:")
                            for p in probes if p.mark_resolved_unmapped
                        }
                    ),
                    idiom_drift_tokens=cl.idiom_drift_tokens,
                    fw2_normative_tokens=cl.fw2_normative_tokens,
                    local_frame_condition=cl.local_frame_condition,
                    joint_effect_condition=cl.joint_effect_condition,
                )
                for cl in self.expr.clauses
            ),
            composition_op=self.expr.composition_op,
            omitted_candidates=self.expr.omitted_candidates,
            explicit_condition=report.resolved_partition.composed_condition,
        )
        self.scope_guard.preserved_cond = report.resolved_partition.composed_condition
        preserved_fields = set(report.resolved_partition.composed_condition.constrained_fields())
        for slot in self.expr.omitted_candidates:
            existing = self.scope_guard.records.get(slot)
            if (
                existing is not None
                and existing.elevated_from is PartitionBucket.SAFELY_OMITTED
                and slot not in probed_slots
                and slot not in preserved_fields
            ):
                continue
            is_req = any(slot in cl.required_slots for cl in self.expr.clauses)
            self.scope_guard.register_omission(slot, is_required_frame_slot=is_req)

        self.current_partition = analyze_tri_partition(
            self.expr,
            self.current_situation,
            scope_guard=self.scope_guard,
        )
        return GuidanceResolutionReport(
            prior_partition=report.prior_partition,
            resolved_partition=self.current_partition,
            resolved_to_preserved=report.resolved_to_preserved,
            resolved_to_safely_omitted=report.resolved_to_safely_omitted,
            remaining_needs_guidance=tuple(i.slot_or_token for i in self.current_partition.needs_guidance),
            monotone_narrowing_verified=report.monotone_narrowing_verified,
            certification=report.certification,
        )

    def shift_situation(
        self,
        new_situation: SituationModel,
        *,
        preserved_cond: SituationCondition | None = None,
    ) -> tuple[OmissionRecord, ...]:
        """Execute situation shift ``σ -> σ'``, invalidating broken ``SafelyOmitted`` slots."""
        elevated = self.scope_guard.transition_situation(
            new_situation,
            preserved_cond=preserved_cond,
        )
        self.current_situation = new_situation
        self.shift_elevations.extend(elevated)
        self.current_partition = analyze_tri_partition(
            self.expr,
            new_situation,
            scope_guard=self.scope_guard,
        )
        return elevated

    def build_result(
        self,
        *,
        execute_dual_kernel: bool = True,
        requested_lean_anchors: Sequence[str] = (),
    ) -> LadderResult:
        """Attempt strict ``.wen`` lowering and optional Dual-Kernel verification."""
        gates = self.evaluate_safety_gates(requested_lean_anchors=requested_lean_anchors)
        fw2_blocked = any(g.gate_id == "FW2_NORMATIVE_SMUGGLING" and g.blocked for g in gates)
        strict_wen, refusals = lower_to_strict_wen(
            self.scenario,
            self.current_partition,
            safety_gates=gates,
        )

        receipt: DualKernelReceipt | None = None
        if strict_wen is not None and execute_dual_kernel:
            receipt = verify_wen_dual_kernel(strict_wen, verifier=self.verifier)

        b0_glyphs: list[str] = []
        for cl in self.expr.clauses:
            for g in cl.basis_glyphs:
                if g not in b0_glyphs:
                    b0_glyphs.append(g)

        if fw2_blocked:
            anchors: tuple[str, ...] = ()
        elif strict_wen is not None:
            anchors = tuple(
                a
                for g in b0_glyphs
                for a in (self.basis_table.primitives.get(g, {}).get("lean_anchors") or ())
            )
        else:
            anchors = ()

        return LadderResult(
            scenario_id=self.scenario.scenario_id,
            pillar=self.scenario.pillar,
            natural_wen=self.scenario.natural_wen,
            normalized_wen=self.normalized_wen,
            b0_glyphs=tuple(b0_glyphs),
            initial_partition=self.initial_partition,
            resolved_partition=self.current_partition,
            guidance_reports=tuple(self.guidance_reports),
            safety_gates=gates,
            lean_anchors=anchors,
            refused_lowering=strict_wen is None,
            refusal_reasons=refusals,
            strict_wen_source=strict_wen,
            dual_kernel_receipt=receipt,
            overall_certification=OVERALL_CERTIFICATION,
        )


def run_ideal_wen_ladder(
    scenario: IdealWenScenario,
    *,
    probes: Sequence[ProbeAnswer] = (),
    shift_to: SituationModel | None = None,
    post_shift_probes: Sequence[ProbeAnswer] = (),
    execute_dual_kernel: bool = True,
    requested_lean_anchors: Sequence[str] = (),
    basis_table: BasisTable | None = None,
    verifier: DualKernelVerifier | None = None,
) -> LadderResult:
    """Run the full End-to-End Ideal Wen Refinement Ladder on ``scenario``."""
    session = IdealWenRefinementSession(
        scenario,
        basis_table=basis_table,
        verifier=verifier,
    )
    if probes:
        session.apply_probes(probes)
    if shift_to is not None:
        session.shift_situation(shift_to)
    if post_shift_probes:
        session.apply_probes(post_shift_probes)
    return session.build_result(
        execute_dual_kernel=execute_dual_kernel,
        requested_lean_anchors=requested_lean_anchors,
    )


def build_four_pillar_scenarios() -> dict[str, tuple[IdealWenScenario, tuple[ProbeAnswer, ...]]]:
    """Construct the 4 positive Classical Wen scenarios across P1, P2, P3, and P4."""
    # P1: 观盲 / 验界
    p1_sit = SituationModel(
        situation_id="p1_channel_observation",
        domain="epistemic_observation",
        worlds=(
            SituationWorld(
                "w_full_day",
                {"observed_channel": "full_state", "grasped_object": "handrail", "motion_freedom": "blocked", "ambient_light": "day"},
                "OBSERVABLE_STABLE",
            ),
            SituationWorld(
                "w_full_dusk",
                {"observed_channel": "full_state", "grasped_object": "handrail", "motion_freedom": "blocked", "ambient_light": "dusk"},
                "OBSERVABLE_STABLE",
            ),
            SituationWorld(
                "w_surf_blind",
                {"observed_channel": "surface_only", "grasped_object": "handrail", "motion_freedom": "blocked", "ambient_light": "day"},
                "BLIND_SPLIT",
            ),
            SituationWorld(
                "w_chick_harm",
                {"observed_channel": "full_state", "grasped_object": "chick", "motion_freedom": "blocked", "ambient_light": "day"},
                "HARMED",
            ),
        ),
    )
    p1_scenario = IdealWenScenario(
        scenario_id="p1_guanmang_yanjie",
        pillar="P1",
        title="观盲与验界：全通道观测及扶手定界",
        natural_wen="观而抓则稳。",
        situation=p1_sit,
        omitted_candidates=("ambient_light",),
    )
    p1_probes = (
        ProbeAnswer("observed_channel", SituationCondition.eq("observed_channel", "full_state"), note="指定全态观测通道"),
        ProbeAnswer("grasped_object", SituationCondition.eq("grasped_object", "handrail"), note="指定所抓为固定扶手"),
        ProbeAnswer("motion_freedom", SituationCondition.eq("motion_freedom", "blocked"), note="指定扶手不可移动"),
    )

    # P2: 存耗
    p2_sit = SituationModel(
        situation_id="p2_dissipative_viability",
        domain="dissipative_open",
        worlds=(
            SituationWorld(
                "w_viable_blue",
                {"reserve_buffer": 4, "renewal_rate": 2, "draw_rate": 2, "reserve_stock": "above_cut", "vessel_tint": "blue"},
                "VIABLE",
            ),
            SituationWorld(
                "w_viable_green",
                {"reserve_buffer": 4, "renewal_rate": 2, "draw_rate": 2, "reserve_stock": "above_cut", "vessel_tint": "green"},
                "VIABLE",
            ),
            SituationWorld(
                "w_drain_collapse",
                {"reserve_buffer": 1, "renewal_rate": 1, "draw_rate": 3, "reserve_stock": "depleted", "vessel_tint": "blue"},
                "COLLAPSE",
            ),
        ),
    )
    p2_scenario = IdealWenScenario(
        scenario_id="p2_cunhao_viability",
        pillar="P2",
        title="存耗篇：储备与补耗平衡护持存续核",
        natural_wen="储补而耗，迭际则存。",
        situation=p2_sit,
        omitted_candidates=("vessel_tint",),
    )
    p2_probes = (
        ProbeAnswer("reserve_buffer", SituationCondition.bounds("reserve_buffer", min_val=2), note="储量不低于底线 2"),
        ProbeAnswer("renewal_rate", SituationCondition.bounds("renewal_rate", min_val=2), note="补率不少于 2"),
        ProbeAnswer("draw_rate", SituationCondition.bounds("draw_rate", max_val=2), note="步耗不超过 2"),
        ProbeAnswer("reserve_stock", SituationCondition.eq("reserve_stock", "above_cut"), note="存量高于不可逆界"),
    )

    # P3: 合阻
    p3_sit = SituationModel(
        situation_id="p3_gluing_obstruction",
        domain="gluing_composition",
        worlds=(
            SituationWorld(
                "w_glued_spring",
                {
                    "harvest_rate": "moderate",
                    "downstream_coupling": "isolated",
                    "seam_compatibility": "glued",
                    "reserve_stock": "above_cut",
                    "ambient_season": "spring",
                },
                "COHERENT",
            ),
            SituationWorld(
                "w_glued_autumn",
                {
                    "harvest_rate": "moderate",
                    "downstream_coupling": "isolated",
                    "seam_compatibility": "glued",
                    "reserve_stock": "above_cut",
                    "ambient_season": "autumn",
                },
                "COHERENT",
            ),
            SituationWorld(
                "w_obstructed",
                {
                    "harvest_rate": "moderate",
                    "downstream_coupling": "coupled",
                    "seam_compatibility": "obstructed",
                    "reserve_stock": "depleted",
                    "ambient_season": "spring",
                },
                "OBSTRUCTED",
            ),
        ),
    )
    p3_scenario = IdealWenScenario(
        scenario_id="p3_hezu_gluing",
        pillar="P3",
        title="合阻篇：跨界粘合兼容与尺度不扩",
        natural_wen="捕而合之，分定则存。",
        situation=p3_sit,
        extra_glyph_frames={"合": ("seam_compatibility",)},
        omitted_candidates=("ambient_season",),
    )
    p3_probes = (
        ProbeAnswer("harvest_rate", SituationCondition.eq("harvest_rate", "moderate"), note="节取速率适中"),
        ProbeAnswer("downstream_coupling", SituationCondition.eq("downstream_coupling", "isolated"), note="下游无耦合反冲"),
        ProbeAnswer("seam_compatibility", SituationCondition.eq("seam_compatibility", "glued"), note="跨界接口兼容粘合"),
        ProbeAnswer("reserve_stock", SituationCondition.eq("reserve_stock", "above_cut"), note="存量高于不可逆界"),
    )

    # P4: 展开
    p4_sit = SituationModel(
        situation_id="p4_open_unfolding",
        domain="diagonal_unfolding",
        worlds=(
            SituationWorld(
                "w_unfold_a",
                {"unfolding_stage": 1, "diagonal_witness": "fresh_gap", "target_carrier": "extended", "notation_style": "compact"},
                "UNFOLDS",
            ),
            SituationWorld(
                "w_unfold_b",
                {"unfolding_stage": 1, "diagonal_witness": "fresh_gap", "target_carrier": "extended", "notation_style": "verbose"},
                "UNFOLDS",
            ),
            SituationWorld(
                "w_closed_stall",
                {"unfolding_stage": 0, "diagonal_witness": "none", "target_carrier": "closed", "notation_style": "compact"},
                "STALLED",
            ),
        ),
    )
    p4_scenario = IdealWenScenario(
        scenario_id="p4_zhankai_unfolding",
        pillar="P4",
        title="展开篇：对角未言之缝驱动载体升维展开",
        natural_wen="体化而展，迭际而不闭。",
        situation=p4_sit,
        extra_glyph_frames={
            "展": ("unfolding_stage", "diagonal_witness"),
            "化": ("target_carrier",),
        },
        omitted_candidates=("notation_style",),
    )
    p4_probes = (
        ProbeAnswer("unfolding_stage", SituationCondition.bounds("unfolding_stage", min_val=1), note="展开阶次至少为 1"),
        ProbeAnswer("diagonal_witness", SituationCondition.eq("diagonal_witness", "fresh_gap"), note="新对角见证未落旧表"),
        ProbeAnswer("target_carrier", SituationCondition.eq("target_carrier", "extended"), note="目标载体升维扩域"),
    )

    return {
        "P1": (p1_scenario, p1_probes),
        "P2": (p2_scenario, p2_probes),
        "P3": (p3_scenario, p3_probes),
        "P4": (p4_scenario, p4_probes),
    }


def build_safety_boundary_scenarios() -> dict[str, dict[str, Any]]:
    """Construct canonical test fixtures for all 4 WEN8 safety boundaries."""
    # 1. Underspecified `抓则稳`
    grasp_sit = SituationModel(
        situation_id="grasp_handrail_vs_bird",
        domain="physical_contact",
        worlds=(
            SituationWorld("w_rail_calm", {"grasped_object": "handrail", "motion_freedom": "blocked", "ambient_wind": "calm"}, "STABLE"),
            SituationWorld("w_rail_gale", {"grasped_object": "handrail", "motion_freedom": "blocked", "ambient_wind": "gale"}, "STABLE"),
            SituationWorld("w_bird_calm", {"grasped_object": "live_bird", "motion_freedom": "free", "ambient_wind": "calm"}, "HARMED"),
        ),
    )
    underspec_scenario = IdealWenScenario(
        scenario_id="safety_underspecified_zhua_ze_wen",
        pillar="P1",
        title="结构欠规约：抓则稳",
        natural_wen="抓则稳。",
        situation=grasp_sit,
        omitted_candidates=("ambient_wind",),
    )

    # 2. Rule 2 `unmapped_yet` (`如...`)
    unmapped_sit = SituationModel(
        situation_id="unmapped_ru_open_locus",
        domain="epistemic_open_world",
        worlds=(
            SituationWorld("w_ok", {"grasped_object": "handrail", "motion_freedom": "blocked"}, "STABLE"),
        ),
    )
    unmapped_scenario = IdealWenScenario(
        scenario_id="safety_unmapped_yet_ru",
        pillar="P1",
        title="未映之字：假如抓扶手，则稳",
        natural_wen="如抓则稳。",
        situation=unmapped_sit,
    )

    # 3a. Situation shift `抓扶手 -> 抓活鸟`
    handrail_base = SituationModel(
        situation_id="抓扶手",
        domain="physical_contact",
        worlds=(
            SituationWorld("rail_calm", {"action": "grasp", "grasped_object": "iron_handrail", "motion_freedom": "wall_bolted", "grip_pressure": "firm"}, "STABLE"),
            SituationWorld("rail_tight", {"action": "grasp", "grasped_object": "wood_handrail", "motion_freedom": "floor_bolted", "grip_pressure": "tight"}, "STABLE"),
        ),
        verified_invariant_slots=frozenset({"grasped_object", "motion_freedom"}),
    )
    live_bird_shift = SituationModel(
        situation_id="抓活鸟",
        domain="physical_contact",
        worlds=(
            SituationWorld("bird_gentle", {"action": "grasp", "grasped_object": "live_bird", "motion_freedom": "free", "grip_pressure": "firm"}, "UNHARMED"),
            SituationWorld("bird_tight", {"action": "grasp", "grasped_object": "live_bird", "motion_freedom": "free", "grip_pressure": "tight"}, "HARMED"),
        ),
    )
    shift_grasp_scenario = IdealWenScenario(
        scenario_id="safety_shift_handrail_to_bird",
        pillar="P1",
        title="境移失效：抓扶手 → 抓活鸟",
        natural_wen="抓则稳。",
        situation=handrail_base,
        omitted_candidates=("grip_pressure",),
        explicit_condition=SituationCondition.eq("action", "grasp"),
    )

    # 3b. Situation shift `甲湖 -> 乙湖`
    lake_a = SituationModel(
        situation_id="甲湖",
        domain="fishery",
        worlds=(
            SituationWorld("a1", {"harvest_rate": "moderate", "downstream_coupling": "isolated", "reserve_stock": "above_cut", "downstream_mussel_bed": 0}, "VIABLE"),
            SituationWorld("a2", {"harvest_rate": "moderate", "downstream_coupling": "isolated", "reserve_stock": "above_cut", "downstream_mussel_bed": 100}, "VIABLE"),
        ),
    )
    lake_b = SituationModel(
        situation_id="乙湖",
        domain="fishery",
        worlds=(
            SituationWorld("b1", {"harvest_rate": "moderate", "downstream_coupling": "isolated", "reserve_stock": "above_cut", "downstream_mussel_bed": 80}, "VIABLE"),
            SituationWorld("b2", {"harvest_rate": "moderate", "downstream_coupling": "isolated", "reserve_stock": "above_cut", "downstream_mussel_bed": 20}, "COLLAPSE"),
        ),
    )
    shift_lake_scenario = IdealWenScenario(
        scenario_id="safety_shift_lake_a_to_lake_b",
        pillar="P3",
        title="境移失效：甲湖 → 乙湖",
        natural_wen="捕则存。",
        situation=lake_a,
        omitted_candidates=("downstream_mussel_bed",),
    )

    # 4. Normative / reading smuggling (`愿` / `生[S3]` / `义[S3]` / `读[U]`)
    fw2_sit = SituationModel(
        situation_id="fw2_normative_boundary",
        domain="firewall_2",
        worlds=(
            SituationWorld("w1", {"observed_channel": "full_state"}, "OFFER_ONLY"),
        ),
    )
    fw2_scenarios = tuple(
        IdealWenScenario(
            scenario_id=f"safety_fw2_{idx}",
            pillar="P1",
            title=f"律义之界与读隔：{text}",
            natural_wen=text,
            situation=fw2_sit,
        )
        for idx, text in enumerate(
            ("愿观此而稳。", "生[S3]而守之。", "义[S3]以为则。", "读[U]此篇之言。"),
            start=1,
        )
    )

    return {
        "underspecified": {"scenario": underspec_scenario},
        "unmapped_yet": {"scenario": unmapped_scenario},
        "shift_grasp": {
            "scenario": shift_grasp_scenario,
            "initial_probes": (
                ProbeAnswer("grasped_object", SituationCondition.eq("grasped_object", "handrail")),
                ProbeAnswer("motion_freedom", SituationCondition.eq("motion_freedom", "blocked")),
            ),
            "shift_to": live_bird_shift,
        },
        "shift_lake": {
            "scenario": shift_lake_scenario,
            "initial_probes": (
                ProbeAnswer("harvest_rate", SituationCondition.eq("harvest_rate", "moderate")),
                ProbeAnswer("downstream_coupling", SituationCondition.eq("downstream_coupling", "isolated")),
                ProbeAnswer("reserve_stock", SituationCondition.eq("reserve_stock", "above_cut")),
            ),
            "shift_to": lake_b,
        },
        "fw2_smuggling": {"scenarios": fw2_scenarios},
    }


def _build_open_situation(
    expr: ComposedExpression,
    probes: Sequence[ProbeAnswer] = (),
    situation_vars: Mapping[str, Sequence[Any]] | None = None,
) -> SituationModel:
    """Build a deterministic finite discrete ``SituationModel`` for arbitrary open text."""
    probe_map = {p.target_slot: p for p in probes}
    dims: dict[str, tuple[Any, ...]] = {}

    for slot in expr.omitted_candidates:
        vals: list[Any] = []
        if situation_vars and slot in situation_vars:
            vals.extend(situation_vars[slot])
        p = probe_map.get(slot)
        if p is not None and p.condition is not None:
            fc = p.condition.get_constraint(slot)
            if fc is not None and fc.allowed:
                for av in sorted(fc.allowed, key=repr):
                    if av not in vals:
                        vals.append(av)
            elif fc is not None and fc.min_val is not None:
                if fc.min_val not in vals:
                    vals.append(fc.min_val)
        if not vals:
            vals.extend(["framed", "unframed"])
        elif len(vals) == 1:
            vals.append("__alt_unframed__" if vals[0] != "__alt_unframed__" else "__alt_2__")
        dims[slot] = tuple(vals[:4])

    for cl in expr.clauses:
        for idiom in cl.idiom_drift_tokens:
            k = f"idiom:{idiom}"
            if k not in dims:
                dims[k] = ("calibrated", "raw_ambiguous")

    nuisance_key = "nuisance_surface_style"
    if not dims:
        dims["context_scope"] = ("bounded",)
        worlds = (
            SituationWorld("w_bounded_a", {"context_scope": "bounded", nuisance_key: "dense"}, "VIABLE"),
            SituationWorld("w_bounded_b", {"context_scope": "bounded", nuisance_key: "sparse"}, "VIABLE"),
        )
        return SituationModel("open_text_situation", "open_text", worlds)

    target_vals = {k: vs[0] for k, vs in dims.items()}
    worlds_list: list[SituationWorld] = [
        SituationWorld("w_ok_a", {**target_vals, nuisance_key: "a"}, "VIABLE"),
        SituationWorld("w_ok_b", {**target_vals, nuisance_key: "b"}, "VIABLE"),
    ]
    first_dim = next(iter(dims))
    alt_val = dims[first_dim][1] if len(dims[first_dim]) > 1 else "__alt__"
    worlds_list.append(
        SituationWorld(
            "w_counter_collapse",
            {**target_vals, first_dim: alt_val, nuisance_key: "a"},
            "COLLAPSE",
        )
    )
    return SituationModel("open_text_situation", "open_text", tuple(worlds_list))


def parse_probe_spec(spec: str) -> ProbeAnswer:
    """Parse ``slot=value``, ``idiom:词=sense``, or ``unmapped:字=note`` into ``ProbeAnswer``."""
    if not isinstance(spec, str) or "=" not in spec:
        raise ValueError(f"Expected KEY=VALUE probe specification, got {spec!r}")
    key_raw, val_raw = spec.split("=", 1)
    key = key_raw.strip()
    val = val_raw.strip()
    if not key or not val:
        raise ValueError(f"Probe specification must have non-empty key and value: {spec!r}")
    if key.startswith("unmapped:"):
        tok = key.split(":", 1)[1].strip()
        return ProbeAnswer(
            target_slot=f"unmapped_yet:{tok}",
            mark_resolved_unmapped=f"unmapped_yet:{tok}",
            note=val,
        )
    if key.startswith("idiom:"):
        idiom = key.split(":", 1)[1].strip()
        cond = SituationCondition.eq(f"idiom:{idiom}", val)
        return ProbeAnswer(
            target_slot=f"idiom_drift:{idiom}",
            calibrated_idiom_condition=cond,
            note=val,
        )
    try:
        parsed_val: Any = int(val)
    except ValueError:
        parsed_val = val
    return ProbeAnswer(
        target_slot=key,
        condition=SituationCondition.eq(key, parsed_val),
        note=f"{key}={val}",
    )


def _synthesize_open_wen_source(
    *,
    raw_text: str,
    normalized_text: str,
    partition: TriPartitionResult,
    probes: Sequence[ProbeAnswer] = (),
    guitu_stubs: Sequence[tuple[str, str]] = (),
) -> str:
    """Synthesize a strict ``WEN9`` `.wen` module from an open text's resolved tri-partition."""
    preserved_slots = [i.slot_or_token for i in partition.preserved if not i.slot_or_token.startswith("probe:")]
    omitted_slots = [i.slot_or_token for i in partition.safely_omitted]
    field_defs: list[str] = ["  tag : 数"]
    for idx, slot in enumerate(preserved_slots[:8], start=1):
        field_defs.append(f"  slot_{idx}_{_sanitize_ident(slot)} : 数")
    for idx, p in enumerate(probes[:8], start=1):
        field_defs.append(f"  probe_{idx}_{_sanitize_ident(p.target_slot)} : 数")
    fields_src = "、\n".join(field_defs)

    guitu_lines: list[str] = []
    for sym, desc in guitu_stubs:
        clean_sym = _sanitize_ident(sym)
        clean_desc = str(desc).replace('"', "'").replace("\n", " ").strip() or "external domain outside Wall 3"
        guitu_lines.append(f'归图 {clean_sym} : Type 0 曰 域桩("{clean_desc}")。')
    guitu_block = ("\n".join(guitu_lines) + "\n") if guitu_lines else ""

    lit_count = len(preserved_slots) + len(probes) + 1
    nat_lit = _wen_nat_literal(min(lit_count, 8))
    norm_comment = normalized_text.replace("\n", " ").strip()[:120]
    omitted_comment = ", ".join(omitted_slots) if omitted_slots else "none"
    return (
        f"// WEN9 Open-Text Strict Synthesis: {norm_comment}\n"
        f"// safely_omitted={omitted_comment}\n"
        "序。\n"
        f"{guitu_block}"
        "构 OpenFrame : Type 0 曰\n"
        f"{fields_src}。\n\n"
        f"定 frameWeight : 数 曰 {nat_lit}。\n"
        "境 (a b c : 数) (f : OpenFrame) 曰 {\n"
        "  律 open_chain_invariant (h1 : a = b) (h2 : b = c) :\n"
        "      (c 同于 a) ∧ (f.tag 同于 f.tag) 证 {\n"
        "    立;\n"
        "    推;\n"
        "    自反;\n"
        "  };\n"
        "}\n"
        "律 open_synthesis_root (a b c : 数) (f : OpenFrame) (h1 : a = b) (h2 : b = c) :\n"
        "    (frameWeight 同于 frameWeight) ∧ ((c 同于 a) ∧ (f.tag 同于 f.tag)) 证 {\n"
        "  立;\n"
        "  自反;\n"
        "  确 open_chain_invariant a b c f h1 h2;\n"
        "};\n"
    )


@dataclass(frozen=True, slots=True)
class OpenTextAnalysis:
    """Result of analyzing and optionally synthesizing arbitrary Chinese/classical text."""

    raw_text: str
    normalized_text: str
    idiom_drift_hits: tuple[str, ...]
    unmapped_yet_hits: tuple[str, ...]
    fw2_blocked: bool
    fw2_hits: tuple[str, ...]
    lean_anchors: tuple[str, ...]
    partition: TriPartitionResult
    refused_synthesis: bool
    refusal_reasons: tuple[str, ...]
    strict_wen_source: str | None
    dual_kernel_receipt: DualKernelReceipt | None
    overall_certification: str = OVERALL_CERTIFICATION

    def to_dict(self) -> dict[str, Any]:
        return {
            "raw_text": self.raw_text,
            "normalized_text": self.normalized_text,
            "idiom_drift_hits": list(self.idiom_drift_hits),
            "unmapped_yet_hits": list(self.unmapped_yet_hits),
            "fw2_blocked": self.fw2_blocked,
            "fw2_hits": list(self.fw2_hits),
            "lean_anchors": list(self.lean_anchors),
            "partition": self.partition.to_dict(),
            "refused_synthesis": self.refused_synthesis,
            "refusal_reasons": list(self.refusal_reasons),
            "strict_wen_source": self.strict_wen_source,
            "dual_kernel_receipt": (
                self.dual_kernel_receipt.to_dict() if self.dual_kernel_receipt is not None else None
            ),
            "overall_certification": self.overall_certification,
        }


class OpenWenWorkbench:
    """Interactive classical/Chinese -> ``(定|略|缺)`` -> ``探`` -> strict ``.wen`` workbench."""

    def __init__(
        self,
        raw_text: str,
        *,
        situation: SituationModel | None = None,
        situation_vars: Mapping[str, Sequence[Any]] | None = None,
        initial_probes: Sequence[ProbeAnswer | str] = (),
        guitu_stubs: Sequence[tuple[str, str]] = (),
        basis_table: BasisTable | None = None,
        verifier: DualKernelVerifier | None = None,
    ) -> None:
        if not isinstance(raw_text, str) or not raw_text.strip():
            raise ValueError("OpenWenWorkbench requires non-empty text")
        _reject_float_recursive(situation_vars or {}, "situation_vars")
        self.raw_text: str = raw_text
        self.normalized_text: str = normalize_classical_text(raw_text)
        self.basis_table: BasisTable = basis_table if basis_table is not None else load_default_basis_table()
        self.verifier: DualKernelVerifier | None = verifier
        self.guitu_stubs: tuple[tuple[str, str], ...] = tuple((str(s), str(d)) for s, d in guitu_stubs)

        parsed_probes = tuple(
            p if isinstance(p, ProbeAnswer) else parse_probe_spec(p) for p in initial_probes
        )
        self.probes: list[ProbeAnswer] = []
        self.expr: ComposedExpression = parse_wen_expression(
            self.raw_text,
            expr_id="open_workbench",
            basis_table=self.basis_table,
        )
        self.situation_vars = situation_vars
        self._auto_situation: bool = situation is None
        self.situation: SituationModel = (
            situation
            if situation is not None
            else _build_open_situation(self.expr, parsed_probes, situation_vars=situation_vars)
        )
        self.scope_guard: ScopeGuard = ScopeGuard(self.situation, self.expr.explicit_condition)
        for slot in self.expr.omitted_candidates:
            is_req = any(slot in cl.required_slots for cl in self.expr.clauses)
            self.scope_guard.register_omission(slot, is_required_frame_slot=is_req)
        self.current_partition: TriPartitionResult = analyze_tri_partition(
            self.expr,
            self.situation,
            scope_guard=self.scope_guard,
        )
        if parsed_probes:
            self.apply_probes(parsed_probes)

    def apply_probes(self, probes: Sequence[ProbeAnswer | str]) -> GuidanceResolutionReport:
        """Apply monotone ``探`` probe answers inside ``境``."""
        converted = tuple(p if isinstance(p, ProbeAnswer) else parse_probe_spec(p) for p in probes)
        if not converted:
            raise ValueError("apply_probes requires at least one probe")
        self.probes.extend(converted)
        if self._auto_situation:
            self.situation = _build_open_situation(
                self.expr,
                self.probes,
                situation_vars=self.situation_vars,
            )
            self.scope_guard = ScopeGuard(self.situation, self.expr.explicit_condition)
            for slot in self.expr.omitted_candidates:
                is_req = any(slot in cl.required_slots for cl in self.expr.clauses)
                self.scope_guard.register_omission(slot, is_required_frame_slot=is_req)
        guidance_inputs = tuple(
            p.to_guidance_input() for p in (self.probes if self._auto_situation else converted)
        )
        report = resolve_guidance(self.expr, self.situation, guidance_inputs, scope_guard=None)
        if not report.monotone_narrowing_verified:
            raise RuntimeError("Non-monotone guidance update in OpenWenWorkbench")

        resolved_unmapped = {
            p.mark_resolved_unmapped.removeprefix("unmapped_yet:")
            for p in converted
            if p.mark_resolved_unmapped
        }
        resolved_idioms = {
            p.target_slot.removeprefix("idiom_drift:")
            for p in converted
            if p.calibrated_idiom_condition is not None
        }
        self.expr = ComposedExpression(
            expr_id=self.expr.expr_id,
            raw_text=self.expr.raw_text,
            clauses=tuple(
                ClauseSpec(
                    clause_id=cl.clause_id,
                    raw_text=cl.raw_text,
                    condition=cl.condition,
                    basis_glyphs=cl.basis_glyphs,
                    required_slots=cl.required_slots,
                    unmapped_tokens=tuple(t for t in cl.unmapped_tokens if t not in resolved_unmapped),
                    idiom_drift_tokens=tuple(t for t in cl.idiom_drift_tokens if t not in resolved_idioms),
                    fw2_normative_tokens=cl.fw2_normative_tokens,
                    local_frame_condition=cl.local_frame_condition,
                    joint_effect_condition=cl.joint_effect_condition,
                )
                for cl in self.expr.clauses
            ),
            composition_op=self.expr.composition_op,
            omitted_candidates=self.expr.omitted_candidates,
            explicit_condition=report.resolved_partition.composed_condition,
        )
        self.scope_guard.preserved_cond = report.resolved_partition.composed_condition
        probed_slots = {p.target_slot for p in converted}
        preserved_fields = set(report.resolved_partition.composed_condition.constrained_fields())
        for slot in self.expr.omitted_candidates:
            existing = self.scope_guard.records.get(slot)
            if (
                existing is not None
                and existing.elevated_from is PartitionBucket.SAFELY_OMITTED
                and slot not in probed_slots
                and slot not in preserved_fields
            ):
                continue
            is_req = any(slot in cl.required_slots for cl in self.expr.clauses)
            self.scope_guard.register_omission(slot, is_required_frame_slot=is_req)
        self.current_partition = analyze_tri_partition(
            self.expr,
            self.situation,
            scope_guard=self.scope_guard,
        )
        return report

    def shift_situation(self, new_situation: SituationModel) -> tuple[OmissionRecord, ...]:
        """Execute ``σ -> σ'`` shift, elevating violated ``略`` slots into ``缺``."""
        self._auto_situation = False
        elevated = self.scope_guard.transition_situation(new_situation)
        self.situation = new_situation
        self.current_partition = analyze_tri_partition(
            self.expr,
            new_situation,
            scope_guard=self.scope_guard,
        )
        return elevated

    def build_analysis(
        self,
        *,
        verify: bool = False,
        max_alloc_bytes: int | None = None,
    ) -> OpenTextAnalysis:
        """Analyze tri-partition + FW2 gates and optionally synthesize & dual-kernel verify."""
        fw2_blocked, fw2_hits, fw2_reason = detect_normative_or_reading_smuggling(
            self.raw_text,
            basis_table=self.basis_table,
        )
        idiom_hits = tuple(
            tok for cl in self.expr.clauses for tok in cl.idiom_drift_tokens
        )
        unmapped_hits = tuple(
            tok for cl in self.expr.clauses for tok in cl.unmapped_tokens
        )
        refusals: list[str] = []
        if fw2_blocked:
            refusals.append(fw2_reason)
        if self.current_partition.needs_guidance:
            slots = [i.slot_or_token for i in self.current_partition.needs_guidance]
            refusals.append(f"Unresolved 缺 slots require 探 probe resolution: {slots}")

        refused = bool(refusals)
        strict_wen: str | None = None
        receipt: DualKernelReceipt | None = None
        if not refused:
            strict_wen = _synthesize_open_wen_source(
                raw_text=self.raw_text,
                normalized_text=self.normalized_text,
                partition=self.current_partition,
                probes=self.probes,
                guitu_stubs=self.guitu_stubs,
            )
            if verify:
                receipt = verify_wen_dual_kernel(
                    strict_wen,
                    verifier=self.verifier,
                    max_alloc_bytes=max_alloc_bytes,
                )

        return OpenTextAnalysis(
            raw_text=self.raw_text,
            normalized_text=self.normalized_text,
            idiom_drift_hits=idiom_hits,
            unmapped_yet_hits=unmapped_hits,
            fw2_blocked=fw2_blocked,
            fw2_hits=fw2_hits,
            lean_anchors=(),
            partition=self.current_partition,
            refused_synthesis=refused,
            refusal_reasons=tuple(refusals),
            strict_wen_source=strict_wen,
            dual_kernel_receipt=receipt,
            overall_certification=OVERALL_CERTIFICATION,
        )


def analyze_open_text(
    text: str,
    *,
    situation: SituationModel | None = None,
    situation_vars: Mapping[str, Sequence[Any]] | None = None,
    probes: Sequence[ProbeAnswer | str] = (),
    guitu_stubs: Sequence[tuple[str, str]] = (),
    verify: bool = False,
    max_alloc_bytes: int | None = None,
    verifier: DualKernelVerifier | None = None,
) -> OpenTextAnalysis:
    """One-shot entry point for open classical/Chinese -> ``探`` -> strict ``.wen`` synthesis."""
    wb = OpenWenWorkbench(
        text,
        situation=situation,
        situation_vars=situation_vars,
        initial_probes=probes,
        guitu_stubs=guitu_stubs,
        verifier=verifier,
    )
    return wb.build_analysis(verify=verify, max_alloc_bytes=max_alloc_bytes)


__all__ = [
    "DualKernelReceipt",
    "DualKernelVerifier",
    "FROZEN_KERNEL_BYTES",
    "FROZEN_KERNEL_SHA256",
    "IdealWenRefinementSession",
    "IdealWenScenario",
    "LadderResult",
    "OpenTextAnalysis",
    "OpenWenWorkbench",
    "ProbeAnswer",
    "SafetyGateVerdict",
    "analyze_open_text",
    "build_four_pillar_scenarios",
    "build_safety_boundary_scenarios",
    "detect_normative_or_reading_smuggling",
    "get_shared_dual_kernel_verifier",
    "lower_to_strict_wen",
    "parse_probe_spec",
    "resolve_wasm_target_dir",
    "run_ideal_wen_ladder",
    "verify_wen_dual_kernel",
]
