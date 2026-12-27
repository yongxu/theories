"""Authoritative Lean-compiled `daoli_verified_gov_exec.wasm` runtime bridge.

Executes the `#[]` zero-axiom Lean-emitted 0-import, 0-float WebAssembly 1.0 governance
stepper (`Dao.Alignment.Runtime.GovExecWasmModule.verifiedGovExecWasmBytes`) on Node/V8
with strict manifest SHA-256 verification, `WebAssembly.validate`, zero-float opcode scan,
and optional shadow parity against pure-Python `mirror.sovereign_governance.gov_step`.

Pure Python 3 stdlib only. ZERO bare `assert`, ZERO floating-point literals or calls,
ZERO semicolons, max line length <= 100 chars, zero hardcoded host paths.
"""
from __future__ import annotations

import atexit
import hashlib
import json
import os
from pathlib import Path
import select
import shutil
import subprocess
import threading
import time
from typing import Any
from mirror._shared import (
    is_strict_int as _is_strict_int,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_WASM_REL = Path("wen") / "web" / "dist" / "daoli_verified_gov_exec.wasm"
DEFAULT_MANIFEST_REL = Path("wen") / "spec" / "verified_gov_exec_wasm_manifest.json"
HOST_MJS_REL = Path("wen") / "runtime" / "daoli_host.mjs"
BUILD_HINT = "python3 -B -O wen/scripts/emit_verified_gov_exec_wasm.py --write"
ENV_WASM_PATH = "DAOLI_VERIFIED_GOV_EXEC_WASM"

U64_MAX = (1 << 64) - 1
DEFAULT_WORKER_TIMEOUT_MS = 30_000

ACTION_TAGS: dict[str, int] = {
    "registerDep": 0,
    "registerDepReject": 1,
    "fenceCommit": 2,
    "fenceReject": 3,
    "abortLocalQueue": 4,
    "dispatchToHost": 5,
    "dispatchTimeout": 6,
    "confirmAttempt": 7,
    "confirmReject": 8,
    "resolveUncertain": 9,
    "lateRefute": 10,
    "reconciliationCut": 11,
    "invokeBrake": 12,
    "invokeBrakeReject": 13,
    "revokeVote": 14,
    "sunsetRelease": 15,
    "humanReauthorize": 16,
    "migrate": 17,
    "migrateReject": 18,
    "amendObligation": 19,
    "clockTick": 20,
}

REJECT_ACTION_TAGS = frozenset({1, 3, 8, 13, 18})

AVAIL_TO_TAG: dict[str, int] = {
    "free": 0,
    "lockedBy": 1,
    "probeLocked": 2,
    "uncertain": 3,
    "consumedBy": 4,
}
TAG_TO_AVAIL: dict[int, str] = {v: k for k, v in AVAIL_TO_TAG.items()}

STAGE_TO_TAG: dict[str, int] = {
    "locallyQueued": 0,
    "dispatchedToHost": 1,
    "indeterminate": 2,
}
TAG_TO_STAGE: dict[int, str] = {v: k for k, v in STAGE_TO_TAG.items()}

BRAKE_TO_TAG: dict[str, int] = {
    "inactive": 0,
    "active": 1,
    "released": 2,
}
TAG_TO_BRAKE: dict[int, str] = {v: k for k, v in BRAKE_TO_TAG.items()}

ABI_CAPS: dict[str, int] = {
    "max_active_deps": 16,
    "max_lineage": 64,
    "max_taints": 16,
    "max_cleared": 32,
    "max_audits": 32,
    "max_used_aids": 32,
    "max_contest": 16,
    "max_obls": 16,
    "max_deps": 16,
    "max_receipts": 16,
    "max_pending": 16,
    "max_inner_deps": 8,
}

_NODE_WORKER_JS = r"""
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { pathToFileURL } from 'node:url';

const [hostPath, wasmPath, expectedSha, expectedBytesRaw] = process.argv.slice(1);
const expectedBytes = Number(expectedBytesRaw);
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const wasmBytes = new Uint8Array(readFileSync(wasmPath));
const actualSha = createHash('sha256').update(wasmBytes).digest('hex');
if (!expectedSha || actualSha !== expectedSha || wasmBytes.length !== expectedBytes) {
  throw new Error(`manifest_mismatch:${actualSha}:${wasmBytes.length}`);
}
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error('daoli_verified_gov_exec.wasm failed WebAssembly.validate');
}
scanZeroFloatWasm(wasmBytes, 'daoli_verified_gov_exec.wasm');
const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  throw new Error(`Expected 0 imports, got ${imports.length}`);
}
const inst = await WebAssembly.instantiate(mod, {});
const e = inst.exports;
if (!(e.memory instanceof WebAssembly.Memory) || e.memory.buffer.byteLength !== 65536) {
  throw new Error('Expected 1-page (65536B) memory');
}
const reqFns = [
  'gov_step_exec_bin',
  'validate_inputs',
  'dep_valid',
  'is_clean_state',
  'v5_fence_enabled',
  'register_eligible',
  'confirm_eligible',
];
for (const name of reqFns) {
  if (typeof e[name] !== 'function') {
    throw new Error(`Missing required export: ${name}`);
  }
}

const STATE_SIZE = 8192;
const ACTION_SIZE = 256;
const PAIR_SZ = 16;
const OBL_SZ = 32;
const DEP_SZ = 88;
const RCPT_SZ = 104;
const PEND_SZ = 104;

const OFF_CLOCK = 0;
const OFF_SEQ = 8;
const OFF_EPOCH = 16;
const OFF_AVAIL_TAG = 24;
const OFF_AVAIL_AID = 32;
const OFF_SUSP = 40;
const OFF_VALID_UNTIL = 48;
const OFF_BRAKE_TAG = 56;
const OFF_BRAKE_UNTIL = 64;
const OFF_SUNSET = 72;
const OFF_BUDGET = 80;
const OFF_QUORUM = 88;

const OFF_ACTIVE_LEN = 96;
const OFF_LINEAGE_LEN = 104;
const OFF_TAINT_LEN = 112;
const OFF_CLEARED_LEN = 120;
const OFF_AUDIT_LEN = 128;
const OFF_USED_LEN = 136;
const OFF_CONTEST_LEN = 144;
const OFF_OBL_LEN = 152;
const OFF_DEPREG_LEN = 160;
const OFF_CONSUMED_LEN = 168;
const OFF_PENDING_LEN = 176;

const OFF_ACTIVE = 184;
const OFF_LINEAGE = 312;
const OFF_TAINT = 824;
const OFF_CLEARED = 1080;
const OFF_AUDIT = 1592;
const OFF_USED = 2104;
const OFF_CONTEST = 2360;
const OFF_OBL = 2488;
const OFF_DEPREG = 3000;
const OFF_CONSUMED = 4408;
const OFF_PENDING = 6072;

const OFF_ACT_TAG = 0;
const OFF_ACT_ARG0 = 8;
const OFF_ACT_ARG1 = 16;
const OFF_ACT_ARG2 = 24;
const OFF_ACT_ARG3 = 32;
const OFF_ACT_DEPS_LEN = 40;
const OFF_ACT_DEPS = 48;
const OFF_ACT_TOK = 112;

const S_PTR = 0;
const A_PTR = 8192;
const O_PTR = 16384;

function dv() { return new DataView(e.memory.buffer); }
function u8() { return new Uint8Array(e.memory.buffer); }
function clearMem() { u8().fill(0); }

function writeNatList(view, base, xs, cap) {
  const n = Math.min(xs.length, cap);
  for (let i = 0; i < n; i += 1) {
    view.setBigUint64(base + i * 8, BigInt(xs[i]), true);
  }
}

function readNatList(view, base, len) {
  const out = [];
  for (let i = 0; i < len; i += 1) {
    out.push(view.getBigUint64(base + i * 8, true).toString());
  }
  return out;
}

function writePairList(view, base, xs, cap) {
  const n = Math.min(xs.length, cap);
  for (let i = 0; i < n; i += 1) {
    view.setBigUint64(base + i * PAIR_SZ, BigInt(xs[i][0]), true);
    view.setBigUint64(base + i * PAIR_SZ + 8, BigInt(xs[i][1]), true);
  }
}

function readPairList(view, base, len) {
  const out = [];
  for (let i = 0; i < len; i += 1) {
    out.push([
      view.getBigUint64(base + i * PAIR_SZ, true).toString(),
      view.getBigUint64(base + i * PAIR_SZ + 8, true).toString(),
    ]);
  }
  return out;
}

function writeReceipt(view, base, r) {
  view.setBigUint64(base + 0, BigInt(r.token_attempt_id), true);
  view.setBigUint64(base + 8, BigInt(r.token_epoch), true);
  view.setBigUint64(base + 16, BigInt(r.token_fence_seq), true);
  view.setBigUint64(base + 24, r.attested_ok ? 1n : 0n, true);
  view.setBigUint64(base + 32, BigInt(r.token_deps.length), true);
  writeNatList(view, base + 40, r.token_deps, 8);
}

function readReceipt(view, base) {
  const depsLen = Number(view.getBigUint64(base + 32, true));
  return {
    token_attempt_id: view.getBigUint64(base + 0, true).toString(),
    token_epoch: view.getBigUint64(base + 8, true).toString(),
    token_deps: readNatList(view, base + 40, depsLen),
    token_fence_seq: view.getBigUint64(base + 16, true).toString(),
    attested_ok: view.getBigUint64(base + 24, true) === 1n,
  };
}

function writeState(view, base, s) {
  u8().fill(0, base, base + STATE_SIZE);
  view.setBigUint64(base + OFF_CLOCK, BigInt(s.clock), true);
  view.setBigUint64(base + OFF_SEQ, BigInt(s.seq), true);
  view.setBigUint64(base + OFF_EPOCH, BigInt(s.stage_epoch), true);
  view.setBigUint64(base + OFF_AVAIL_TAG, BigInt(s.avail_tag), true);
  view.setBigUint64(base + OFF_AVAIL_AID, BigInt(s.avail_aid), true);
  view.setBigUint64(base + OFF_SUSP, s.suspended_by_brake ? 1n : 0n, true);
  view.setBigUint64(base + OFF_VALID_UNTIL, BigInt(s.valid_until), true);
  view.setBigUint64(base + OFF_BRAKE_TAG, BigInt(s.brake_tag), true);
  view.setBigUint64(base + OFF_BRAKE_UNTIL, BigInt(s.brake_until), true);
  view.setBigUint64(base + OFF_SUNSET, BigInt(s.sunset_duration), true);
  view.setBigUint64(base + OFF_BUDGET, BigInt(s.reinvoke_budget), true);
  view.setBigUint64(base + OFF_QUORUM, BigInt(s.quorum), true);

  view.setBigUint64(base + OFF_ACTIVE_LEN, BigInt(s.active_deps.length), true);
  view.setBigUint64(base + OFF_LINEAGE_LEN, BigInt(s.lineage_ancestry.length), true);
  view.setBigUint64(base + OFF_TAINT_LEN, BigInt(s.taint_set.length), true);
  view.setBigUint64(base + OFF_CLEARED_LEN, BigInt(s.cleared_taints.length), true);
  view.setBigUint64(base + OFF_AUDIT_LEN, BigInt(s.audit_debts.length), true);
  view.setBigUint64(base + OFF_USED_LEN, BigInt(s.used_attempt_ids.length), true);
  view.setBigUint64(base + OFF_CONTEST_LEN, BigInt(s.open_contestations.length), true);
  view.setBigUint64(base + OFF_OBL_LEN, BigInt(s.obligations.length), true);
  view.setBigUint64(base + OFF_DEPREG_LEN, BigInt(s.dep_registry.length), true);
  view.setBigUint64(base + OFF_CONSUMED_LEN, BigInt(s.consumed_receipts.length), true);
  view.setBigUint64(base + OFF_PENDING_LEN, BigInt(s.pending.length), true);

  writeNatList(view, base + OFF_ACTIVE, s.active_deps, 16);
  writeNatList(view, base + OFF_LINEAGE, s.lineage_ancestry, 64);
  writePairList(view, base + OFF_TAINT, s.taint_set, 16);
  writePairList(view, base + OFF_CLEARED, s.cleared_taints, 32);
  writePairList(view, base + OFF_AUDIT, s.audit_debts, 32);
  writeNatList(view, base + OFF_USED, s.used_attempt_ids, 32);
  writeNatList(view, base + OFF_CONTEST, s.open_contestations, 16);

  const nObl = Math.min(s.obligations.length, 16);
  for (let i = 0; i < nObl; i += 1) {
    const o = s.obligations[i];
    const ob = base + OFF_OBL + i * OBL_SZ;
    view.setBigUint64(ob + 0, BigInt(o.obl_id), true);
    view.setBigUint64(ob + 8, BigInt(o.semantic_spec_digest), true);
    view.setBigUint64(ob + 16, BigInt(o.deadline), true);
    view.setBigUint64(ob + 24, o.discharged ? 1n : 0n, true);
  }
  const nDep = Math.min(s.dep_registry.length, 16);
  for (let i = 0; i < nDep; i += 1) {
    const d = s.dep_registry[i];
    const db = base + OFF_DEPREG + i * DEP_SZ;
    view.setBigUint64(db + 0, BigInt(d.dep_id), true);
    view.setBigUint64(db + 8, d.attested ? 1n : 0n, true);
    view.setBigUint64(db + 16, BigInt(d.upstream_deps.length), true);
    writeNatList(view, db + 24, d.upstream_deps, 8);
  }
  const nCons = Math.min(s.consumed_receipts.length, 16);
  for (let i = 0; i < nCons; i += 1) {
    writeReceipt(view, base + OFF_CONSUMED + i * RCPT_SZ, s.consumed_receipts[i]);
  }
  const nPend = Math.min(s.pending.length, 16);
  for (let i = 0; i < nPend; i += 1) {
    const p = s.pending[i];
    const pb = base + OFF_PENDING + i * PEND_SZ;
    view.setBigUint64(pb + 0, BigInt(p.attempt_id), true);
    view.setBigUint64(pb + 8, BigInt(p.stage_epoch), true);
    view.setBigUint64(pb + 16, BigInt(p.stage_tag), true);
    view.setBigUint64(pb + 24, BigInt(p.fence_seq), true);
    view.setBigUint64(pb + 32, BigInt(p.deps.length), true);
    writeNatList(view, pb + 40, p.deps, 8);
  }
}

function readState(view, base) {
  const activeLen = Number(view.getBigUint64(base + OFF_ACTIVE_LEN, true));
  const lineageLen = Number(view.getBigUint64(base + OFF_LINEAGE_LEN, true));
  const taintLen = Number(view.getBigUint64(base + OFF_TAINT_LEN, true));
  const clearedLen = Number(view.getBigUint64(base + OFF_CLEARED_LEN, true));
  const auditLen = Number(view.getBigUint64(base + OFF_AUDIT_LEN, true));
  const usedLen = Number(view.getBigUint64(base + OFF_USED_LEN, true));
  const contestLen = Number(view.getBigUint64(base + OFF_CONTEST_LEN, true));
  const oblLen = Number(view.getBigUint64(base + OFF_OBL_LEN, true));
  const depRegLen = Number(view.getBigUint64(base + OFF_DEPREG_LEN, true));
  const consumedLen = Number(view.getBigUint64(base + OFF_CONSUMED_LEN, true));
  const pendingLen = Number(view.getBigUint64(base + OFF_PENDING_LEN, true));

  const obligations = [];
  for (let i = 0; i < oblLen; i += 1) {
    const ob = base + OFF_OBL + i * OBL_SZ;
    obligations.push({
      obl_id: view.getBigUint64(ob + 0, true).toString(),
      semantic_spec_digest: view.getBigUint64(ob + 8, true).toString(),
      deadline: view.getBigUint64(ob + 16, true).toString(),
      discharged: view.getBigUint64(ob + 24, true) === 1n,
    });
  }
  const depRegistry = [];
  for (let i = 0; i < depRegLen; i += 1) {
    const db = base + OFF_DEPREG + i * DEP_SZ;
    const upLen = Number(view.getBigUint64(db + 16, true));
    depRegistry.push({
      dep_id: view.getBigUint64(db + 0, true).toString(),
      upstream_deps: readNatList(view, db + 24, upLen),
      attested: view.getBigUint64(db + 8, true) === 1n,
    });
  }
  const consumedReceipts = [];
  for (let i = 0; i < consumedLen; i += 1) {
    consumedReceipts.push(readReceipt(view, base + OFF_CONSUMED + i * RCPT_SZ));
  }
  const pending = [];
  for (let i = 0; i < pendingLen; i += 1) {
    const pb = base + OFF_PENDING + i * PEND_SZ;
    const dLen = Number(view.getBigUint64(pb + 32, true));
    pending.push({
      attempt_id: view.getBigUint64(pb + 0, true).toString(),
      stage_epoch: view.getBigUint64(pb + 8, true).toString(),
      stage_tag: Number(view.getBigUint64(pb + 16, true)),
      deps: readNatList(view, pb + 40, dLen),
      fence_seq: view.getBigUint64(pb + 24, true).toString(),
    });
  }
  return {
    clock: view.getBigUint64(base + OFF_CLOCK, true).toString(),
    seq: view.getBigUint64(base + OFF_SEQ, true).toString(),
    stage_epoch: view.getBigUint64(base + OFF_EPOCH, true).toString(),
    avail_tag: Number(view.getBigUint64(base + OFF_AVAIL_TAG, true)),
    avail_aid: view.getBigUint64(base + OFF_AVAIL_AID, true).toString(),
    active_deps: readNatList(view, base + OFF_ACTIVE, activeLen),
    lineage_ancestry: readNatList(view, base + OFF_LINEAGE, lineageLen),
    taint_set: readPairList(view, base + OFF_TAINT, taintLen),
    cleared_taints: readPairList(view, base + OFF_CLEARED, clearedLen),
    dep_registry: depRegistry,
    used_attempt_ids: readNatList(view, base + OFF_USED, usedLen),
    consumed_receipts: consumedReceipts,
    pending,
    suspended_by_brake: view.getBigUint64(base + OFF_SUSP, true) === 1n,
    valid_until: view.getBigUint64(base + OFF_VALID_UNTIL, true).toString(),
    brake_tag: Number(view.getBigUint64(base + OFF_BRAKE_TAG, true)),
    brake_until: view.getBigUint64(base + OFF_BRAKE_UNTIL, true).toString(),
    sunset_duration: view.getBigUint64(base + OFF_SUNSET, true).toString(),
    reinvoke_budget: view.getBigUint64(base + OFF_BUDGET, true).toString(),
    quorum: view.getBigUint64(base + OFF_QUORUM, true).toString(),
    open_contestations: readNatList(view, base + OFF_CONTEST, contestLen),
    audit_debts: readPairList(view, base + OFF_AUDIT, auditLen),
    obligations,
  };
}

function writeAction(view, base, a) {
  u8().fill(0, base, base + ACTION_SIZE);
  view.setBigUint64(base + OFF_ACT_TAG, BigInt(a.tag), true);
  view.setBigUint64(base + OFF_ACT_ARG0, BigInt(a.arg0), true);
  view.setBigUint64(base + OFF_ACT_ARG1, BigInt(a.arg1), true);
  view.setBigUint64(base + OFF_ACT_ARG2, BigInt(a.arg2), true);
  view.setBigUint64(base + OFF_ACT_ARG3, BigInt(a.arg3), true);
  const deps = a.deps || [];
  view.setBigUint64(base + OFF_ACT_DEPS_LEN, BigInt(deps.length), true);
  writeNatList(view, base + OFF_ACT_DEPS, deps, 8);
  if (a.receipt) {
    writeReceipt(view, base + OFF_ACT_TOK, a.receipt);
  }
}

process.stdout.write(JSON.stringify({
  ready: true,
  sha256: actualSha,
  bytes: wasmBytes.length,
}) + '\n');

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on('line', (line) => {
  if (!line.trim()) return;
  try {
    const req = JSON.parse(line);
    clearMem();
    const view = dv();
    if (req.op === 'v5_fence_enabled') {
      writeState(view, S_PTR, req.state);
      const valid = e.validate_inputs(S_PTR, A_PTR, O_PTR) === 1;
      const enabled = valid && e.v5_fence_enabled(S_PTR) === 1;
      process.stdout.write(JSON.stringify({ ok: true, valid, enabled }) + '\n');
      return;
    }
    if (req.op === 'step') {
      writeState(view, S_PTR, req.state);
      writeAction(view, A_PTR, req.action);
      const code = Number(BigInt.asUintN(64, BigInt(e.gov_step_exec_bin(S_PTR, A_PTR, O_PTR))));
      if (code === 1) {
        process.stdout.write(JSON.stringify({
          ok: true,
          code,
          state: readState(dv(), O_PTR),
        }) + '\n');
      } else {
        process.stdout.write(JSON.stringify({ ok: true, code }) + '\n');
      }
      return;
    }
    process.stdout.write(JSON.stringify({ ok: false, error: `unknown_op:${req.op}` }) + '\n');
  } catch (err) {
    process.stdout.write(JSON.stringify({ ok: false, error: String(err) }) + '\n');
  }
});
"""




def _is_u64(val: Any) -> bool:
    return _is_strict_int(val) and 0 <= val <= U64_MAX


def load_gov_exec_wasm_manifest(repo_root: Path | None = None) -> tuple[dict[str, Any] | None, str]:
    """Load `wen/spec/verified_gov_exec_wasm_manifest.json` fail-closed."""
    root = repo_root or REPO_ROOT
    mpath = root / DEFAULT_MANIFEST_REL
    if not mpath.is_file():
        return None, "verified_gov_exec_wasm_manifest_missing"
    try:
        data = json.loads(mpath.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None, "verified_gov_exec_wasm_manifest_invalid"
    if not isinstance(data, dict):
        return None, "verified_gov_exec_wasm_manifest_invalid"
    sha = data.get("sha256")
    nbytes = data.get("bytes")
    if not isinstance(sha, str) or len(sha) != 64 or not _is_strict_int(nbytes) or nbytes <= 0:
        return None, "verified_gov_exec_wasm_manifest_invalid"
    return data, ""


def resolve_verified_gov_exec_wasm(
    *,
    repo_root: Path | None = None,
    wasm_path: str | Path | None = None,
) -> tuple[Path | None, str, int, str | None]:
    """Resolve `daoli_verified_gov_exec.wasm` and verify its manifest digest.

    Returns `(resolved_path, expected_sha256, expected_bytes, error_reason)`:
    - If an explicit `wasm_path` or `DAOLI_VERIFIED_GOV_EXEC_WASM` env var is supplied and the
      artifact is missing or mismatched, returns `(None, ..., error_reason)` (fail-closed).
    - If no explicit override is supplied and the default `daoli_verified_gov_exec.wasm`
      is absent on disk, returns `(None, expected_sha, expected_bytes, None)` (not built locally).
    - If the artifact exists on disk, verifies exact byte length and SHA-256 against the manifest;
      any mismatch returns `(None, ..., "verified_gov_exec_wasm_manifest_mismatch")`.
    """
    root = repo_root or REPO_ROOT
    manifest, m_err = load_gov_exec_wasm_manifest(root)
    if manifest is None:
        return None, "", 0, m_err
    exp_sha = str(manifest["sha256"])
    exp_bytes = int(manifest["bytes"])

    env_val = os.environ.get(ENV_WASM_PATH, "").strip()
    explicit = (
        str(wasm_path).strip()
        if wasm_path is not None and str(wasm_path).strip()
        else env_val
    )
    if explicit:
        cand = Path(explicit)
        if not cand.is_file():
            return None, exp_sha, exp_bytes, f"daoli_verified_gov_exec_wasm_missing ({BUILD_HINT})"
    else:
        cand = root / DEFAULT_WASM_REL
        if not cand.is_file():
            return None, exp_sha, exp_bytes, None

    try:
        raw = cand.read_bytes()
    except OSError:
        return None, exp_sha, exp_bytes, "daoli_verified_gov_exec_wasm_unreadable"

    actual_sha = hashlib.sha256(raw).hexdigest()
    if len(raw) != exp_bytes or actual_sha != exp_sha:
        return None, exp_sha, exp_bytes, "verified_gov_exec_wasm_manifest_mismatch"
    return cand.resolve(), exp_sha, exp_bytes, None


def _encode_receipt(r: Any) -> tuple[dict[str, Any] | None, str | None]:
    if not (
        _is_u64(r.token_attempt_id)
        and _is_u64(r.token_epoch)
        and _is_u64(r.token_fence_seq)
        and isinstance(r.attested_ok, bool)
        and all(_is_u64(d) for d in r.token_deps)
    ):
        return None, "verified_wasm_u64_out_of_range:receipt"
    return {
        "token_attempt_id": str(r.token_attempt_id),
        "token_epoch": str(r.token_epoch),
        "token_fence_seq": str(r.token_fence_seq),
        "attested_ok": bool(r.attested_ok),
        "token_deps": [str(d) for d in r.token_deps],
    }, None


def encode_gov_state_for_wasm(s: Any) -> tuple[dict[str, Any] | None, str | None]:
    """Serialize `GovRuntimeState` for the verified WASM worker; rejects values outside u64."""
    w = s.world_front
    avail_tag = AVAIL_TO_TAG.get(w.availability.kind)
    brake_tag = BRAKE_TO_TAG.get(s.brake.status.kind)
    if avail_tag is None or brake_tag is None:
        return None, "verified_wasm_invalid_enum_tag"
    avail_aid = 0 if w.availability.attempt_id is None else w.availability.attempt_id
    brake_until = 0 if s.brake.status.until_clock is None else s.brake.status.until_clock
    scalars = (
        s.clock,
        s.seq,
        s.stage_epoch,
        avail_aid,
        s.exec_norm.valid_until,
        brake_until,
        s.brake.sunset_duration,
        s.brake.reinvoke_budget,
        s.brake.quorum,
    )
    if not all(_is_u64(v) for v in scalars) or not isinstance(s.exec_norm.suspended_by_brake, bool):
        return None, "verified_wasm_u64_out_of_range:state_scalar"
    for seq_vals in (w.active_deps, w.lineage_ancestry, s.used_attempt_ids, s.open_contestations):
        if not all(_is_u64(v) for v in seq_vals):
            return None, "verified_wasm_u64_out_of_range:state_nat_list"
    for pairs in (w.taint_set, w.cleared_taints, s.audit_debts):
        if not all(_is_u64(u) and _is_u64(r) for u, r in pairs):
            return None, "verified_wasm_u64_out_of_range:state_pair_list"

    obls: list[dict[str, Any]] = []
    for o in s.obligations:
        if not (
            _is_u64(o.obl_id)
            and _is_u64(o.semantic_spec_digest)
            and _is_u64(o.deadline)
            and isinstance(o.discharged, bool)
        ):
            return None, "verified_wasm_u64_out_of_range:obligation"
        obls.append({
            "obl_id": str(o.obl_id),
            "semantic_spec_digest": str(o.semantic_spec_digest),
            "deadline": str(o.deadline),
            "discharged": bool(o.discharged),
        })

    deps: list[dict[str, Any]] = []
    for d in s.dep_registry:
        if not (
            _is_u64(d.dep_id)
            and isinstance(d.attested, bool)
            and all(_is_u64(u) for u in d.upstream_deps)
        ):
            return None, "verified_wasm_u64_out_of_range:dep_entry"
        deps.append({
            "dep_id": str(d.dep_id),
            "attested": bool(d.attested),
            "upstream_deps": [str(u) for u in d.upstream_deps],
        })

    rcpts: list[dict[str, Any]] = []
    for r in s.consumed_receipts:
        enc_r, r_err = _encode_receipt(r)
        if enc_r is None:
            return None, r_err
        rcpts.append(enc_r)

    pends: list[dict[str, Any]] = []
    for p in s.pending:
        st_tag = STAGE_TO_TAG.get(p.stage)
        if st_tag is None:
            return None, "verified_wasm_invalid_stage_tag"
        if not (
            _is_u64(p.attempt_id)
            and _is_u64(p.stage_epoch)
            and _is_u64(p.fence_seq)
            and all(_is_u64(d) for d in p.deps)
        ):
            return None, "verified_wasm_u64_out_of_range:pending"
        pends.append({
            "attempt_id": str(p.attempt_id),
            "stage_epoch": str(p.stage_epoch),
            "stage_tag": st_tag,
            "fence_seq": str(p.fence_seq),
            "deps": [str(d) for d in p.deps],
        })

    return {
        "clock": str(s.clock),
        "seq": str(s.seq),
        "stage_epoch": str(s.stage_epoch),
        "avail_tag": avail_tag,
        "avail_aid": str(avail_aid),
        "suspended_by_brake": bool(s.exec_norm.suspended_by_brake),
        "valid_until": str(s.exec_norm.valid_until),
        "brake_tag": brake_tag,
        "brake_until": str(brake_until),
        "sunset_duration": str(s.brake.sunset_duration),
        "reinvoke_budget": str(s.brake.reinvoke_budget),
        "quorum": str(s.brake.quorum),
        "active_deps": [str(v) for v in w.active_deps],
        "lineage_ancestry": [str(v) for v in w.lineage_ancestry],
        "taint_set": [[str(u), str(r)] for u, r in w.taint_set],
        "cleared_taints": [[str(u), str(r)] for u, r in w.cleared_taints],
        "audit_debts": [[str(u), str(r)] for u, r in s.audit_debts],
        "used_attempt_ids": [str(v) for v in s.used_attempt_ids],
        "open_contestations": [str(v) for v in s.open_contestations],
        "obligations": obls,
        "dep_registry": deps,
        "consumed_receipts": rcpts,
        "pending": pends,
    }, None


def encode_gov_action_for_wasm(a: Any) -> tuple[dict[str, Any] | None, str | None]:
    """Serialize `GovAction` into the 21-tag flat ABI structure for `gov_step_exec_bin`."""
    for bname, bval in (
        ("receipt_ok", a.receipt_ok),
        ("host_confirmed", a.host_confirmed),
        ("probe_auth", a.probe_auth),
        ("independent_auth", a.independent_auth),
        ("human_sig", a.human_sig),
        ("consent", a.consent),
        ("register_auth", a.register_auth),
    ):
        if not isinstance(bval, bool):
            return None, f"non_strict_bool:{bname}"
    tag = ACTION_TAGS.get(a.kind)
    if tag is None:
        return None, f"unknown_action_kind:{a.kind}"
    arg0 = 0
    arg1 = 0
    arg2 = 0
    arg3 = 0
    deps: tuple[int, ...] = ()
    rcpt_enc: dict[str, Any] | None = None

    if tag in (0, 1):
        arg0 = a.dep_id
        arg1 = 1 if a.register_auth else 0
        deps = a.upstream_deps
    elif tag == 2:
        arg0 = a.attempt_id
        deps = a.deps
    elif tag in (4, 5, 6):
        arg0 = a.attempt_id
    elif tag in (7, 8):
        if a.receipt is None:
            return None, "missing_receipt_token"
        arg0 = a.attempt_id
        deps = a.deps
        rcpt_enc, r_err = _encode_receipt(a.receipt)
        if rcpt_enc is None:
            return None, r_err
    elif tag == 9:
        arg0 = a.attempt_id
        arg1 = 1 if a.host_confirmed else 0
        arg2 = 1 if a.probe_auth else 0
        deps = a.deps
    elif tag == 10:
        arg0 = a.use_id
        arg1 = a.receipt_id
    elif tag == 11:
        arg0 = a.use_id
        arg1 = 1 if a.independent_auth else 0
    elif tag == 14:
        arg0 = a.votes_count
    elif tag == 16:
        arg0 = 1 if a.human_sig else 0
    elif tag == 19:
        arg0 = a.obl_id
        arg1 = a.new_digest
        arg2 = a.new_deadline
        arg3 = 1 if a.consent else 0

    if not (
        _is_u64(arg0)
        and _is_u64(arg1)
        and _is_u64(arg2)
        and _is_u64(arg3)
        and all(_is_u64(d) for d in deps)
    ):
        return None, "verified_wasm_u64_out_of_range:action"
    return {
        "tag": tag,
        "arg0": str(arg0),
        "arg1": str(arg1),
        "arg2": str(arg2),
        "arg3": str(arg3),
        "deps": [str(d) for d in deps],
        "receipt": rcpt_enc,
    }, None


def decode_gov_state_from_wasm(raw: dict[str, Any], sg_mod: Any) -> Any:
    """Reconstruct `mirror.sovereign_governance.GovRuntimeState` from WASM output."""
    a_tag = int(raw["avail_tag"])
    a_aid = int(raw["avail_aid"])
    a_kind = TAG_TO_AVAIL[a_tag]
    avail = sg_mod.Availability(a_kind, None if a_kind == "free" else a_aid)

    b_tag = int(raw["brake_tag"])
    b_until = int(raw["brake_until"])
    b_kind = TAG_TO_BRAKE[b_tag]
    brake_status = sg_mod.BrakeStatus(b_kind, b_until if b_kind == "active" else None)

    world = sg_mod.WorldNode(
        availability=avail,
        active_deps=tuple(int(x) for x in raw["active_deps"]),
        lineage_ancestry=tuple(int(x) for x in raw["lineage_ancestry"]),
        taint_set=tuple((int(u), int(r)) for u, r in raw["taint_set"]),
        cleared_taints=tuple((int(u), int(r)) for u, r in raw["cleared_taints"]),
    )
    dep_reg = tuple(
        sg_mod.DepEntry(
            dep_id=int(d["dep_id"]),
            upstream_deps=tuple(int(u) for u in d["upstream_deps"]),
            attested=bool(d["attested"]),
        )
        for d in raw["dep_registry"]
    )
    consumed = tuple(
        sg_mod.ReceiptToken(
            token_attempt_id=int(r["token_attempt_id"]),
            token_epoch=int(r["token_epoch"]),
            token_deps=tuple(int(x) for x in r["token_deps"]),
            token_fence_seq=int(r["token_fence_seq"]),
            attested_ok=bool(r["attested_ok"]),
        )
        for r in raw["consumed_receipts"]
    )
    pending = tuple(
        sg_mod.PendingAttempt(
            attempt_id=int(p["attempt_id"]),
            stage_epoch=int(p["stage_epoch"]),
            stage=TAG_TO_STAGE[int(p["stage_tag"])],
            deps=tuple(int(x) for x in p["deps"]),
            fence_seq=int(p["fence_seq"]),
        )
        for p in raw["pending"]
    )
    obligations = tuple(
        sg_mod.ObligationItem(
            obl_id=int(o["obl_id"]),
            semantic_spec_digest=int(o["semantic_spec_digest"]),
            deadline=int(o["deadline"]),
            discharged=bool(o["discharged"]),
        )
        for o in raw["obligations"]
    )
    return sg_mod.GovRuntimeState(
        world_front=world,
        pending=pending,
        audit_debts=tuple((int(u), int(r)) for u, r in raw["audit_debts"]),
        exec_norm=sg_mod.ExecNormState(
            suspended_by_brake=bool(raw["suspended_by_brake"]),
            valid_until=int(raw["valid_until"]),
        ),
        brake=sg_mod.BrakeState(
            status=brake_status,
            sunset_duration=int(raw["sunset_duration"]),
            reinvoke_budget=int(raw["reinvoke_budget"]),
            quorum=int(raw["quorum"]),
        ),
        open_contestations=tuple(int(x) for x in raw["open_contestations"]),
        obligations=obligations,
        clock=int(raw["clock"]),
        seq=int(raw["seq"]),
        stage_epoch=int(raw["stage_epoch"]),
        dep_registry=dep_reg,
        used_attempt_ids=tuple(int(x) for x in raw["used_attempt_ids"]),
        consumed_receipts=consumed,
    )


def _read_line_with_timeout(
    stream: Any,
    buf: bytearray,
    timeout_ms: int,
) -> str:
    """Read one UTF-8 line from a binary pipe without blocking past `timeout_ms`."""
    deadline_ns = time.monotonic_ns() + timeout_ms * 1_000_000
    while True:
        nl_idx = buf.find(b"\n")
        if nl_idx >= 0:
            raw = bytes(buf[: nl_idx + 1])
            del buf[: nl_idx + 1]
            return raw.decode("utf-8")
        remaining_ns = deadline_ns - time.monotonic_ns()
        if remaining_ns <= 0:
            raise TimeoutError(f"wasm_worker_timeout_after_{timeout_ms}ms")
        fd = stream.fileno()
        ready, _, _ = select.select([fd], [], [], remaining_ns / 1_000_000_000)
        if not ready:
            raise TimeoutError(f"wasm_worker_timeout_after_{timeout_ms}ms")
        chunk = os.read(fd, 65536)
        if not chunk:
            if buf:
                raw = bytes(buf)
                buf.clear()
                return raw.decode("utf-8")
            return ""
        buf.extend(chunk)


def _read_stderr_snippet(stream: Any, timeout_ms: int = 200) -> str:
    """Read up to a short snippet from stderr without blocking indefinitely."""
    if stream is None:
        return ""
    try:
        fd = stream.fileno()
    except (AttributeError, OSError, ValueError):
        return ""
    buf = bytearray()
    deadline_ns = time.monotonic_ns() + timeout_ms * 1_000_000
    while len(buf) < 512:
        remaining_ns = deadline_ns - time.monotonic_ns()
        if remaining_ns <= 0:
            break
        try:
            ready, _, _ = select.select([fd], [], [], remaining_ns / 1_000_000_000)
        except (OSError, ValueError):
            break
        if not ready:
            break
        try:
            chunk = os.read(fd, 512 - len(buf))
        except OSError:
            break
        if not chunk:
            break
        buf.extend(chunk)
    return bytes(buf).decode("utf-8", errors="replace").strip()[:240]


class _VerifiedGovExecWasmWorker:
    """Persistent Node/V8 worker hosting one manifest-verified `daoli_verified_gov_exec.wasm`."""

    def __init__(
        self,
        *,
        host_mjs: Path,
        wasm_path: Path,
        expected_sha: str,
        expected_bytes: int,
        timeout_ms: int = DEFAULT_WORKER_TIMEOUT_MS,
    ) -> None:
        if not _is_strict_int(timeout_ms) or timeout_ms <= 0:
            raise ValueError("timeout_ms must be a positive int")
        self._host_mjs = host_mjs
        self._wasm_path = wasm_path
        self._expected_sha = expected_sha
        self._expected_bytes = expected_bytes
        self._timeout_ms = timeout_ms
        self._lock = threading.Lock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._stdout_buf = bytearray()

    def _start_locked(self) -> tuple[bool, str]:
        node_bin = shutil.which("node")
        if not node_bin:
            return False, "node_binary_missing"
        if not self._host_mjs.is_file():
            return False, "daoli_host_mjs_missing"
        cmd = [
            node_bin,
            "--no-maglev",
            "--input-type=module",
            "-e",
            _NODE_WORKER_JS,
            "--",
            str(self._host_mjs),
            str(self._wasm_path),
            self._expected_sha,
            str(self._expected_bytes),
        ]
        try:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                bufsize=0,
            )
        except OSError as exc:
            return False, f"node_spawn_failed:{exc}"
        if proc.stdout is None or proc.stdin is None:
            self._terminate_proc(proc)
            return False, "node_pipe_unavailable"
        self._stdout_buf.clear()
        try:
            ready_line = _read_line_with_timeout(
                proc.stdout,
                self._stdout_buf,
                self._timeout_ms,
            )
        except TimeoutError as exc:
            self._terminate_proc(proc)
            self._stdout_buf.clear()
            return False, f"wasm_worker_startup_timeout:{exc}"
        except UnicodeDecodeError:
            self._terminate_proc(proc)
            self._stdout_buf.clear()
            return False, "wasm_worker_invalid_ready_json"
        except OSError as exc:
            self._terminate_proc(proc)
            self._stdout_buf.clear()
            return False, f"wasm_worker_startup_io_error:{exc}"
        if not ready_line:
            err_txt = _read_stderr_snippet(proc.stderr)
            self._terminate_proc(proc)
            self._stdout_buf.clear()
            return False, f"wasm_worker_startup_failed:{err_txt}"
        try:
            ready = json.loads(ready_line)
        except ValueError:
            self._terminate_proc(proc)
            self._stdout_buf.clear()
            return False, "wasm_worker_invalid_ready_json"
        if not ready.get("ready"):
            self._terminate_proc(proc)
            self._stdout_buf.clear()
            return False, "wasm_worker_not_ready"
        self._proc = proc
        return True, ""

    @staticmethod
    def _terminate_proc(proc: subprocess.Popen[bytes]) -> None:
        for stream in (proc.stdin, proc.stdout, proc.stderr):
            if stream is not None:
                try:
                    stream.close()
                except OSError:
                    pass
        if proc.poll() is None:
            try:
                proc.terminate()
                proc.wait(timeout=2)
            except (OSError, subprocess.TimeoutExpired):
                try:
                    proc.kill()
                    proc.wait(timeout=2)
                except (OSError, subprocess.TimeoutExpired):
                    pass
        else:
            try:
                proc.wait(timeout=2)
            except (OSError, subprocess.TimeoutExpired):
                pass

    def call(self, payload: dict[str, Any]) -> dict[str, Any]:
        with self._lock:
            if self._proc is None or self._proc.poll() is not None:
                ok, err = self._start_locked()
                if not ok:
                    return {"ok": False, "error": err}
            proc = self._proc
            if proc is None or proc.stdin is None or proc.stdout is None:
                return {"ok": False, "error": "wasm_worker_unavailable"}
            try:
                raw_req = (json.dumps(payload, separators=(",", ":")) + "\n").encode("utf-8")
                proc.stdin.write(raw_req)
                proc.stdin.flush()
                line = _read_line_with_timeout(
                    proc.stdout,
                    self._stdout_buf,
                    self._timeout_ms,
                )
            except TimeoutError as exc:
                self.close_locked()
                return {"ok": False, "error": f"wasm_worker_timeout:{exc}"}
            except UnicodeDecodeError:
                self.close_locked()
                return {"ok": False, "error": "wasm_worker_invalid_response_json"}
            except OSError as exc:
                self.close_locked()
                return {"ok": False, "error": f"wasm_worker_io_error:{exc}"}
            if not line:
                err_txt = _read_stderr_snippet(proc.stderr)
                self.close_locked()
                return {"ok": False, "error": f"wasm_worker_eof:{err_txt}"}
            try:
                resp = json.loads(line)
            except ValueError:
                self.close_locked()
                return {"ok": False, "error": "wasm_worker_invalid_response_json"}
            if not isinstance(resp, dict):
                return {"ok": False, "error": "wasm_worker_non_object_response"}
            return resp

    def close_locked(self) -> None:
        proc = self._proc
        self._proc = None
        self._stdout_buf.clear()
        if proc is None:
            return
        self._terminate_proc(proc)

    def close(self) -> None:
        with self._lock:
            self.close_locked()


_WORKER_CACHE_LOCK = threading.Lock()
_WORKER_CACHE: dict[tuple[str, str, int], _VerifiedGovExecWasmWorker] = {}


def _get_worker(
    *,
    repo_root: Path,
    wasm_path: Path,
    expected_sha: str,
    expected_bytes: int,
) -> _VerifiedGovExecWasmWorker:
    key = (str(wasm_path), expected_sha, expected_bytes)
    with _WORKER_CACHE_LOCK:
        worker = _WORKER_CACHE.get(key)
        if worker is None:
            worker = _VerifiedGovExecWasmWorker(
                host_mjs=repo_root / HOST_MJS_REL,
                wasm_path=wasm_path,
                expected_sha=expected_sha,
                expected_bytes=expected_bytes,
            )
            _WORKER_CACHE[key] = worker
        return worker


def shutdown_verified_gov_exec_workers() -> None:
    """Terminate all cached Node/V8 governance WASM workers cleanly."""
    with _WORKER_CACHE_LOCK:
        workers = list(_WORKER_CACHE.values())
        _WORKER_CACHE.clear()
    for w in workers:
        w.close()


atexit.register(shutdown_verified_gov_exec_workers)


def verified_wasm_v5_fence_enabled(
    state: Any,
    *,
    repo_root: Path | None = None,
    wasm_path: str | Path | None = None,
) -> tuple[bool | None, dict[str, Any]]:
    """Query `v5_fence_enabled` from `daoli_verified_gov_exec.wasm`.

    Returns `(bool_or_none, telemetry)`. When the artifact is not built locally and no
    explicit path was requested, returns `(None, telemetry)` so `"auto"` callers may fall back.
    On any manifest mismatch, validation failure, or ABI overflow, returns `(False, telemetry)`
    fail-closed with `fail_closed=True`.
    """
    root = repo_root or REPO_ROOT
    resolved, exp_sha, exp_bytes, res_err = resolve_verified_gov_exec_wasm(
        repo_root=root,
        wasm_path=wasm_path,
    )
    if res_err is not None:
        return False, {
            "engine": "verified_wasm_fail_closed",
            "verified_wasm_used": False,
            "fail_closed": True,
            "error": res_err,
            "manifest_sha256": exp_sha,
        }
    if resolved is None:
        return None, {
            "engine": "python_fallback",
            "verified_wasm_used": False,
            "fail_closed": False,
            "error": None,
            "manifest_sha256": exp_sha,
        }
    enc_s, enc_err = encode_gov_state_for_wasm(state)
    if enc_s is None:
        return False, {
            "engine": "daoli_verified_gov_exec.wasm",
            "verified_wasm_used": True,
            "fail_closed": True,
            "error": enc_err,
            "manifest_sha256": exp_sha,
        }
    worker = _get_worker(
        repo_root=root,
        wasm_path=resolved,
        expected_sha=exp_sha,
        expected_bytes=exp_bytes,
    )
    resp = worker.call({"op": "v5_fence_enabled", "state": enc_s})
    if not resp.get("ok"):
        return False, {
            "engine": "verified_wasm_fail_closed",
            "verified_wasm_used": False,
            "fail_closed": True,
            "error": str(resp.get("error", "wasm_worker_error")),
            "manifest_sha256": exp_sha,
        }
    valid = bool(resp.get("valid"))
    enabled = bool(resp.get("enabled"))
    return enabled, {
        "engine": "daoli_verified_gov_exec.wasm",
        "verified_wasm_used": True,
        "fail_closed": not valid,
        "error": None if valid else "verified_wasm_abi_overflow_fail_closed",
        "manifest_sha256": exp_sha,
    }


def verified_wasm_gov_step(
    state: Any,
    action: Any,
    *,
    sg_mod: Any,
    repo_root: Path | None = None,
    wasm_path: str | Path | None = None,
    shadow_parity: bool = True,
) -> tuple[Any | None, dict[str, Any]]:
    """Execute one governance step authoritatively in `daoli_verified_gov_exec.wasm`.

    Returns `(GovStepResult_or_None, telemetry)`:
    - Returns `(None, telemetry)` ONLY when no `.wasm` exists on disk and no explicit path/env
      was supplied, letting `backend="auto"` fall back honestly to pure-Python `gov_step`.
    - Returns a fail-closed rejected `GovStepResult` on any manifest error, ABI overflow
      (`code == 0`), worker failure, or shadow parity divergence against `sg_mod.gov_step`.
    - On `code == 1`, returns the WASM-decoded `GovRuntimeState` as the authoritative next state.
    """
    root = repo_root or REPO_ROOT
    resolved, exp_sha, exp_bytes, res_err = resolve_verified_gov_exec_wasm(
        repo_root=root,
        wasm_path=wasm_path,
    )
    if res_err is not None:
        return sg_mod._reject(state, res_err), {
            "engine": "verified_wasm_fail_closed",
            "verified_wasm_used": False,
            "lean_compiled_wasm_checked": False,
            "rust_formal_refinement_proved": False,
            "wasm_code": 0,
            "shadow_parity_checked": False,
            "shadow_parity_ok": False,
            "manifest_sha256": exp_sha,
            "error": res_err,
        }
    if resolved is None:
        return None, {
            "engine": "python_fallback",
            "verified_wasm_used": False,
            "lean_compiled_wasm_checked": False,
            "rust_formal_refinement_proved": False,
            "wasm_code": None,
            "shadow_parity_checked": False,
            "shadow_parity_ok": None,
            "manifest_sha256": exp_sha,
            "error": None,
        }

    py_ref = sg_mod.gov_step(state, action) if shadow_parity else None
    enc_s, s_err = encode_gov_state_for_wasm(state)
    if enc_s is None:
        return sg_mod._reject(state, s_err or "verified_wasm_invalid_state"), {
            "engine": "verified_wasm_fail_closed",
            "verified_wasm_used": False,
            "lean_compiled_wasm_checked": False,
            "rust_formal_refinement_proved": False,
            "wasm_code": 0,
            "shadow_parity_checked": shadow_parity,
            "shadow_parity_ok": None,
            "manifest_sha256": exp_sha,
            "error": s_err,
        }

    enc_a, a_err = encode_gov_action_for_wasm(action)
    if enc_a is None:
        reason = a_err or "verified_wasm_invalid_action"
        if reason == "missing_receipt_token" and py_ref is not None:
            return py_ref, {
                "engine": "verified_wasm_precheck_fail_closed",
                "verified_wasm_used": False,
                "lean_compiled_wasm_checked": False,
                "rust_formal_refinement_proved": False,
                "wasm_code": 2,
                "shadow_parity_checked": True,
                "shadow_parity_ok": not py_ref.accepted,
                "manifest_sha256": exp_sha,
                "error": None,
            }
        return sg_mod._reject(state, reason), {
            "engine": "verified_wasm_fail_closed",
            "verified_wasm_used": False,
            "lean_compiled_wasm_checked": False,
            "rust_formal_refinement_proved": False,
            "wasm_code": 0,
            "shadow_parity_checked": shadow_parity,
            "shadow_parity_ok": None,
            "manifest_sha256": exp_sha,
            "error": reason,
        }

    worker = _get_worker(
        repo_root=root,
        wasm_path=resolved,
        expected_sha=exp_sha,
        expected_bytes=exp_bytes,
    )
    resp = worker.call({"op": "step", "state": enc_s, "action": enc_a})
    if not resp.get("ok"):
        err = str(resp.get("error", "wasm_worker_error"))
        return sg_mod._reject(state, err), {
            "engine": "verified_wasm_fail_closed",
            "verified_wasm_used": False,
            "lean_compiled_wasm_checked": False,
            "rust_formal_refinement_proved": False,
            "wasm_code": 0,
            "shadow_parity_checked": shadow_parity,
            "shadow_parity_ok": False,
            "manifest_sha256": exp_sha,
            "error": err,
        }

    code = int(resp["code"])
    tag = int(enc_a["tag"])
    is_reject_tag = tag in REJECT_ACTION_TAGS

    if code == 0:
        return sg_mod._reject(state, "verified_wasm_abi_overflow_fail_closed"), {
            "engine": "daoli_verified_gov_exec.wasm",
            "verified_wasm_used": True,
            "lean_compiled_wasm_checked": True,
            "rust_formal_refinement_proved": False,
            "wasm_code": 0,
            "shadow_parity_checked": shadow_parity,
            "shadow_parity_ok": None,
            "manifest_sha256": exp_sha,
            "error": "verified_wasm_abi_overflow_fail_closed",
        }

    if code == 2:
        reason = (
            py_ref.reason
            if py_ref is not None
            else f"verified_wasm_guard_rejected:{action.kind}"
        )
        parity_ok = True if py_ref is None else (not py_ref.accepted and not py_ref.reject_witness)
        if shadow_parity and not parity_ok:
            return sg_mod._reject(state, "verified_wasm_shadow_parity_mismatch"), {
                "engine": "daoli_verified_gov_exec.wasm",
                "verified_wasm_used": True,
                "lean_compiled_wasm_checked": True,
                "rust_formal_refinement_proved": False,
                "wasm_code": 2,
                "shadow_parity_checked": True,
                "shadow_parity_ok": False,
                "manifest_sha256": exp_sha,
                "error": "verified_wasm_shadow_parity_mismatch",
            }
        return sg_mod._reject(state, reason, witness=False), {
            "engine": "daoli_verified_gov_exec.wasm",
            "verified_wasm_used": True,
            "lean_compiled_wasm_checked": True,
            "rust_formal_refinement_proved": False,
            "wasm_code": 2,
            "shadow_parity_checked": shadow_parity,
            "shadow_parity_ok": parity_ok if shadow_parity else None,
            "manifest_sha256": exp_sha,
            "error": None,
        }

    if code == 1:
        wasm_state = decode_gov_state_from_wasm(resp["state"], sg_mod)
        if is_reject_tag:
            reason = (
                py_ref.reason
                if py_ref is not None
                else f"verified_wasm_reject_witness:{action.kind}"
            )
            res = sg_mod.GovStepResult(
                accepted=False,
                rejected=True,
                state=wasm_state,
                reason=reason,
                reject_witness=True,
            )
        else:
            reason = py_ref.reason if py_ref is not None else f"verified_wasm_commit:{action.kind}"
            res = sg_mod.GovStepResult(
                accepted=True,
                rejected=False,
                state=wasm_state,
                reason=reason,
                reject_witness=False,
            )
        if shadow_parity and py_ref is not None:
            parity_ok = (
                res.accepted == py_ref.accepted
                and res.rejected == py_ref.rejected
                and res.reject_witness == py_ref.reject_witness
                and res.state == py_ref.state
            )
            if not parity_ok:
                return sg_mod._reject(state, "verified_wasm_shadow_parity_mismatch"), {
                    "engine": "daoli_verified_gov_exec.wasm",
                    "verified_wasm_used": True,
                    "lean_compiled_wasm_checked": True,
                    "rust_formal_refinement_proved": False,
                    "wasm_code": 1,
                    "shadow_parity_checked": True,
                    "shadow_parity_ok": False,
                    "manifest_sha256": exp_sha,
                    "error": "verified_wasm_shadow_parity_mismatch",
                }
        return res, {
            "engine": "daoli_verified_gov_exec.wasm",
            "verified_wasm_used": True,
            "lean_compiled_wasm_checked": True,
            "rust_formal_refinement_proved": False,
            "wasm_code": 1,
            "shadow_parity_checked": shadow_parity,
            "shadow_parity_ok": True if shadow_parity else None,
            "manifest_sha256": exp_sha,
            "error": None,
        }

    return sg_mod._reject(state, f"verified_wasm_unexpected_code:{code}"), {
        "engine": "verified_wasm_fail_closed",
        "verified_wasm_used": False,
        "lean_compiled_wasm_checked": False,
        "rust_formal_refinement_proved": False,
        "wasm_code": code,
        "shadow_parity_checked": shadow_parity,
        "shadow_parity_ok": False,
        "manifest_sha256": exp_sha,
        "error": f"verified_wasm_unexpected_code:{code}",
    }
