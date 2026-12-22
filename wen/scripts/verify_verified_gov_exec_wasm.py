#!/usr/bin/env python3
"""4-way bit-exact differential verification for `daoli_verified_gov_exec.wasm`.

Executes ALL 38 canonical & adversarial multi-step scenarios / 272 steps covering ALL 21
`GovAction` constructors across 4 independent engines:

  1. Lean-compiled `daoli_verified_gov_exec.wasm` on Node/V8 (flat 64 KiB binary ABI);
  2. `#[]` zero-axiom Lean 4 specification `Dao.Alignment.Governance.GovExec` via `lean --run`;
  3. Rust `daoli-wen-m0` (`gov_parity_driver`);
  4. Python `mirror.sovereign_governance`.

Plus fail-closed overflow / invalid-tag / invalid-bool / overlap / OOB / u64-overflow probes
verifying return code `0` and ZERO linear-memory writes.

Pure Python 3 standard library only. Zero floats, zero bare `assert` statements,
and zero host-path leaks in JSON outputs.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Sequence


REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import emit_verified_gov_exec_wasm as emitter  # noqa: E402
import verify_governance_parity as vgp  # noqa: E402


HOST_MJS_PATH = REPO_ROOT / "wen" / "runtime" / "daoli_host.mjs"
VERIFIED_WASM_DEFAULT = REPO_ROOT / "wen" / "web" / "dist" / "daoli_verified_gov_exec.wasm"
MANIFEST_PATH_DEFAULT = REPO_ROOT / "wen" / "spec" / "verified_gov_exec_wasm_manifest.json"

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

_NODE_RUNNER_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, wasmPath] = process.argv.slice(2);
const batch = JSON.parse(readFileSync(0, 'utf8'));
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const wasmBytes = new Uint8Array(readFileSync(wasmPath));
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
  throw new Error(`Expected 1-page (65536B) memory, got ${e.memory?.buffer?.byteLength}`);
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

function writeNatList(view, base, xs) {
  for (let i = 0; i < xs.length; i += 1) {
    view.setBigUint64(base + i * 8, BigInt(xs[i]), true);
  }
}

function readNatList(view, base, len) {
  const out = [];
  for (let i = 0; i < len; i += 1) {
    out.push(Number(view.getBigUint64(base + i * 8, true)));
  }
  return out;
}

function writePairList(view, base, xs) {
  for (let i = 0; i < xs.length; i += 1) {
    view.setBigUint64(base + i * PAIR_SZ, BigInt(xs[i][0]), true);
    view.setBigUint64(base + i * PAIR_SZ + 8, BigInt(xs[i][1]), true);
  }
}

function readPairList(view, base, len) {
  const out = [];
  for (let i = 0; i < len; i += 1) {
    out.push([
      Number(view.getBigUint64(base + i * PAIR_SZ, true)),
      Number(view.getBigUint64(base + i * PAIR_SZ + 8, true)),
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
  writeNatList(view, base + 40, r.token_deps);
}

function readReceipt(view, base) {
  const depsLen = Number(view.getBigUint64(base + 32, true));
  return {
    token_attempt_id: Number(view.getBigUint64(base + 0, true)),
    token_epoch: Number(view.getBigUint64(base + 8, true)),
    token_deps: readNatList(view, base + 40, depsLen),
    token_fence_seq: Number(view.getBigUint64(base + 16, true)),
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

  writeNatList(view, base + OFF_ACTIVE, s.active_deps);
  writeNatList(view, base + OFF_LINEAGE, s.lineage_ancestry);
  writePairList(view, base + OFF_TAINT, s.taint_set);
  writePairList(view, base + OFF_CLEARED, s.cleared_taints);
  writePairList(view, base + OFF_AUDIT, s.audit_debts);
  writeNatList(view, base + OFF_USED, s.used_attempt_ids);
  writeNatList(view, base + OFF_CONTEST, s.open_contestations);

  for (let i = 0; i < s.obligations.length; i += 1) {
    const o = s.obligations[i];
    const ob = base + OFF_OBL + i * OBL_SZ;
    view.setBigUint64(ob + 0, BigInt(o.obl_id), true);
    view.setBigUint64(ob + 8, BigInt(o.semantic_spec_digest), true);
    view.setBigUint64(ob + 16, BigInt(o.deadline), true);
    view.setBigUint64(ob + 24, o.discharged ? 1n : 0n, true);
  }
  for (let i = 0; i < s.dep_registry.length; i += 1) {
    const d = s.dep_registry[i];
    const db = base + OFF_DEPREG + i * DEP_SZ;
    view.setBigUint64(db + 0, BigInt(d.dep_id), true);
    view.setBigUint64(db + 8, d.attested ? 1n : 0n, true);
    view.setBigUint64(db + 16, BigInt(d.upstream_deps.length), true);
    writeNatList(view, db + 24, d.upstream_deps);
  }
  for (let i = 0; i < s.consumed_receipts.length; i += 1) {
    writeReceipt(view, base + OFF_CONSUMED + i * RCPT_SZ, s.consumed_receipts[i]);
  }
  for (let i = 0; i < s.pending.length; i += 1) {
    const p = s.pending[i];
    const pb = base + OFF_PENDING + i * PEND_SZ;
    view.setBigUint64(pb + 0, BigInt(p.attempt_id), true);
    view.setBigUint64(pb + 8, BigInt(p.stage_epoch), true);
    view.setBigUint64(pb + 16, BigInt(p.stage_tag), true);
    view.setBigUint64(pb + 24, BigInt(p.fence_seq), true);
    view.setBigUint64(pb + 32, BigInt(p.deps.length), true);
    writeNatList(view, pb + 40, p.deps);
  }
}

function availStr(tag, aid) {
  if (tag === 0) return 'Free';
  if (tag === 1) return `LockedBy(${aid})`;
  if (tag === 2) return `ProbeLocked(${aid})`;
  if (tag === 3) return `Uncertain(${aid})`;
  if (tag === 4) return `ConsumedBy(${aid})`;
  return `Unknown(${tag})`;
}

function stageStr(tag) {
  if (tag === 0) return 'LocallyQueued';
  if (tag === 1) return 'DispatchedToHost';
  if (tag === 2) return 'Indeterminate';
  return `Unknown(${tag})`;
}

function brakeStr(tag, until) {
  if (tag === 0) return 'Inactive';
  if (tag === 1) return `Active(${until})`;
  if (tag === 2) return 'Released';
  return `Unknown(${tag})`;
}

function readState(view, base) {
  const aTag = Number(view.getBigUint64(base + OFF_AVAIL_TAG, true));
  const aAid = Number(view.getBigUint64(base + OFF_AVAIL_AID, true));
  const bTag = Number(view.getBigUint64(base + OFF_BRAKE_TAG, true));
  const bUntil = Number(view.getBigUint64(base + OFF_BRAKE_UNTIL, true));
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
      obl_id: Number(view.getBigUint64(ob + 0, true)),
      semantic_spec_digest: Number(view.getBigUint64(ob + 8, true)),
      deadline: Number(view.getBigUint64(ob + 16, true)),
      discharged: view.getBigUint64(ob + 24, true) === 1n,
    });
  }
  const depRegistry = [];
  for (let i = 0; i < depRegLen; i += 1) {
    const db = base + OFF_DEPREG + i * DEP_SZ;
    const upLen = Number(view.getBigUint64(db + 16, true));
    depRegistry.push({
      dep_id: Number(view.getBigUint64(db + 0, true)),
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
      attempt_id: Number(view.getBigUint64(pb + 0, true)),
      stage_epoch: Number(view.getBigUint64(pb + 8, true)),
      stage: stageStr(Number(view.getBigUint64(pb + 16, true))),
      deps: readNatList(view, pb + 40, dLen),
      fence_seq: Number(view.getBigUint64(pb + 24, true)),
    });
  }
  const v5 = e.v5_fence_enabled(base) === 1;
  return {
    clock: Number(view.getBigUint64(base + OFF_CLOCK, true)),
    seq: Number(view.getBigUint64(base + OFF_SEQ, true)),
    stage_epoch: Number(view.getBigUint64(base + OFF_EPOCH, true)),
    availability: availStr(aTag, aAid),
    active_deps: readNatList(view, base + OFF_ACTIVE, activeLen),
    lineage_ancestry: readNatList(view, base + OFF_LINEAGE, lineageLen),
    taint_set: readPairList(view, base + OFF_TAINT, taintLen),
    cleared_taints: readPairList(view, base + OFF_CLEARED, clearedLen),
    dep_registry: depRegistry,
    used_attempt_ids: readNatList(view, base + OFF_USED, usedLen),
    consumed_receipts: consumedReceipts,
    pending,
    suspended_by_brake: view.getBigUint64(base + OFF_SUSP, true) === 1n,
    valid_until: Number(view.getBigUint64(base + OFF_VALID_UNTIL, true)),
    brake_status: brakeStr(bTag, bUntil),
    sunset_duration: Number(view.getBigUint64(base + OFF_SUNSET, true)),
    reinvoke_budget: Number(view.getBigUint64(base + OFF_BUDGET, true)),
    quorum: Number(view.getBigUint64(base + OFF_QUORUM, true)),
    open_contestations: readNatList(view, base + OFF_CONTEST, contestLen),
    audit_debts: readPairList(view, base + OFF_AUDIT, auditLen),
    obligations,
    v5_fence_enabled: v5,
  };
}

function writeAction(view, base, a) {
  u8().fill(0, base, base + ACTION_SIZE);
  view.setBigUint64(base + OFF_ACT_TAG, BigInt(a.tag), true);
  view.setBigUint64(base + OFF_ACT_ARG0, BigInt(a.arg0 || 0), true);
  view.setBigUint64(base + OFF_ACT_ARG1, BigInt(a.arg1 || 0), true);
  view.setBigUint64(base + OFF_ACT_ARG2, BigInt(a.arg2 || 0), true);
  view.setBigUint64(base + OFF_ACT_ARG3, BigInt(a.arg3 || 0), true);
  const deps = a.deps || [];
  view.setBigUint64(base + OFF_ACT_DEPS_LEN, BigInt(deps.length), true);
  writeNatList(view, base + OFF_ACT_DEPS, deps);
  if (a.receipt) {
    writeReceipt(view, base + OFF_ACT_TOK, a.receipt);
  }
}

const REJECT_TAGS = new Set([1, 3, 8, 13, 18]);

const scenariosOut = [];
for (const sc of batch.scenarios) {
  clearMem();
  let view = dv();
  writeState(view, S_PTR, sc.init_state);
  const stepsOut = [];
  for (const ev of sc.events) {
    if (ev.kind === 'init') {
      view = dv();
      // Merge array/scalar patch fields using raw encoded state fields
      if (ev.patch.contest !== undefined) {
        view.setBigUint64(S_PTR + OFF_CONTEST_LEN, BigInt(ev.patch.contest.length), true);
        writeNatList(view, S_PTR + OFF_CONTEST, ev.patch.contest);
      }
      if (ev.patch.avail_tag !== undefined) {
        view.setBigUint64(S_PTR + OFF_AVAIL_TAG, BigInt(ev.patch.avail_tag), true);
        view.setBigUint64(S_PTR + OFF_AVAIL_AID, BigInt(ev.patch.avail_aid || 0), true);
      }
      continue;
    }
    const act = ev.action;
    view = dv();
    writeAction(view, A_PTR, act);
    u8().fill(0, O_PTR, O_PTR + STATE_SIZE);
    const code = BigInt.asUintN(64, BigInt(e.gov_step_exec_bin(S_PTR, A_PTR, O_PTR)));
    if (code === 0n) {
      throw new Error(`Unexpected fail-closed return 0 in scenario ${sc.name} action tag=${act.tag}`);
    }
    const rawAccepted = code === 1n;
    if (rawAccepted) {
      // Advance current state from O_PTR -> S_PTR
      u8().copyWithin(S_PTR, O_PTR, O_PTR + STATE_SIZE);
    }
    stepsOut.push({
      accepted: rawAccepted && !REJECT_TAGS.has(act.tag),
      code: Number(code),
      state: readState(dv(), S_PTR),
    });
  }
  scenariosOut.push({
    name: sc.name,
    steps: stepsOut,
    final_state: readState(dv(), S_PTR),
  });
}

// Fail-closed probes (verify return 0 AND out buffer completely untouched!)
function runProbe(name, setupFn, sPtr = S_PTR, aPtr = A_PTR, oPtr = O_PTR) {
  clearMem();
  const sentinel = 0xA5;
  u8().fill(sentinel, 0, 65536);
  // Zero only working structs when in bounds
  if (sPtr + STATE_SIZE <= 65536) u8().fill(0, sPtr, sPtr + STATE_SIZE);
  if (aPtr + ACTION_SIZE <= 65536) u8().fill(0, aPtr, aPtr + ACTION_SIZE);
  if (oPtr + STATE_SIZE <= 65536 && oPtr !== sPtr && oPtr !== aPtr) {
    u8().fill(0x5A, oPtr, oPtr + STATE_SIZE);
  }
  setupFn(dv());
  const before = new Uint8Array(u8());
  const ret = BigInt.asUintN(64, BigInt(e.gov_step_exec_bin(sPtr, aPtr, oPtr)));
  const after = u8();
  let untouched = true;
  for (let i = 0; i < 65536; i += 1) {
    if (before[i] !== after[i]) {
      untouched = false;
      break;
    }
  }
  return { name, returned_zero: ret === 0n, memory_untouched: untouched };
}

const probes = [
  runProbe('dep_registry_overflow_17', (v) => {
    v.setBigUint64(S_PTR + OFF_DEPREG_LEN, 17n, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 20n, true);
  }),
  runProbe('pending_overflow_17', (v) => {
    v.setBigUint64(S_PTR + OFF_PENDING_LEN, 17n, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 20n, true);
  }),
  runProbe('lineage_overflow_65', (v) => {
    v.setBigUint64(S_PTR + OFF_LINEAGE_LEN, 65n, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 20n, true);
  }),
  runProbe('invalid_action_tag_21', (v) => {
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 21n, true);
  }),
  runProbe('invalid_bool_register_auth_2', (v) => {
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 0n, true);
    v.setBigUint64(A_PTR + OFF_ACT_ARG1, 2n, true);
  }),
  runProbe('invalid_avail_tag_5', (v) => {
    v.setBigUint64(S_PTR + OFF_AVAIL_TAG, 5n, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 20n, true);
  }),
  runProbe('invalid_brake_tag_3', (v) => {
    v.setBigUint64(S_PTR + OFF_BRAKE_TAG, 3n, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 20n, true);
  }),
  runProbe('overlapping_state_out', (v) => {
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 20n, true);
  }, 0, 8192, 0),
  runProbe('oob_state_ptr', (v) => {}, 60000, 8192, 16384),
  runProbe('oob_action_ptr', (v) => {}, 0, 65400, 16384),
  runProbe('oob_out_ptr', (v) => {}, 0, 8192, 60000),
  runProbe('late_refute_taint_cap_16', (v) => {
    v.setBigUint64(S_PTR + OFF_TAINT_LEN, 16n, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 10n, true);
  }),
  runProbe('clock_tick_u64_overflow', (v) => {
    v.setBigUint64(S_PTR + OFF_CLOCK, 0xffffffffffffffffn, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 20n, true);
  }),
  runProbe('invoke_brake_u64_overflow', (v) => {
    v.setBigUint64(S_PTR + OFF_CLOCK, 0xffffffffffffffffn, true);
    v.setBigUint64(S_PTR + OFF_SUNSET, 1n, true);
    v.setBigUint64(S_PTR + OFF_BUDGET, 1n, true);
    v.setBigUint64(A_PTR + OFF_ACT_TAG, 12n, true);
  }),
];

process.stdout.write(JSON.stringify({ ok: true, scenarios: scenariosOut, probes }));
"""


def _parse_bool01(tok: str) -> bool:
    if tok in ("1", "true"):
        return True
    if tok in ("0", "false"):
        return False
    raise ValueError(f"Invalid bool token: {tok}")


def _parse_nat_list(tok: str) -> list[int]:
    if tok in ("-", ""):
        return []
    return [int(x) for x in tok.split(",")]


def _parse_pair_list(tok: str) -> list[list[int]]:
    if tok in ("-", ""):
        return []
    out: list[list[int]] = []
    for item in tok.split(","):
        a, b = item.split(":")
        out.append([int(a), int(b)])
    return out


def _default_state_dict() -> dict[str, Any]:
    return {
        "clock": 0,
        "seq": 0,
        "stage_epoch": 0,
        "avail_tag": 0,
        "avail_aid": 0,
        "suspended_by_brake": False,
        "valid_until": 1000000,
        "brake_tag": 0,
        "brake_until": 0,
        "sunset_duration": 2,
        "reinvoke_budget": 1,
        "quorum": 1,
        "active_deps": [],
        "lineage_ancestry": [],
        "taint_set": [],
        "cleared_taints": [],
        "audit_debts": [],
        "used_attempt_ids": [],
        "open_contestations": [],
        "obligations": [],
        "dep_registry": [],
        "consumed_receipts": [],
        "pending": [],
    }


def _apply_init(st: dict[str, Any], parts: list[str]) -> None:
    cmd = parts[0]
    if cmd == "CLOCK":
        st["clock"] = int(parts[1])
    elif cmd == "SEQ":
        st["seq"] = int(parts[1])
    elif cmd == "EPOCH":
        st["stage_epoch"] = int(parts[1])
    elif cmd == "VALID_UNTIL":
        st["valid_until"] = int(parts[1])
    elif cmd == "SUSPENDED":
        st["suspended_by_brake"] = _parse_bool01(parts[1])
    elif cmd == "BRAKE_INACTIVE":
        st["brake_tag"] = 0
        st["brake_until"] = 0
    elif cmd == "BRAKE_ACTIVE":
        st["brake_tag"] = 1
        st["brake_until"] = int(parts[1])
    elif cmd == "BRAKE_RELEASED":
        st["brake_tag"] = 2
        st["brake_until"] = 0
    elif cmd == "SUNSET_DURATION":
        st["sunset_duration"] = int(parts[1])
    elif cmd == "REINVOKE_BUDGET":
        st["reinvoke_budget"] = int(parts[1])
    elif cmd == "QUORUM":
        st["quorum"] = int(parts[1])
    elif cmd == "AVAIL_FREE":
        st["avail_tag"] = 0
        st["avail_aid"] = 0
    elif cmd == "AVAIL_LOCKED":
        st["avail_tag"] = 1
        st["avail_aid"] = int(parts[1])
    elif cmd == "AVAIL_PROBE":
        st["avail_tag"] = 2
        st["avail_aid"] = int(parts[1])
    elif cmd == "AVAIL_UNCERTAIN":
        st["avail_tag"] = 3
        st["avail_aid"] = int(parts[1])
    elif cmd == "AVAIL_CONSUMED":
        st["avail_tag"] = 4
        st["avail_aid"] = int(parts[1])
    elif cmd == "ACTIVE_DEPS":
        st["active_deps"] = _parse_nat_list(parts[1])
    elif cmd == "LINEAGE":
        st["lineage_ancestry"] = _parse_nat_list(parts[1])
    elif cmd == "TAINT":
        st["taint_set"] = _parse_pair_list(parts[1])
    elif cmd == "CLEARED":
        st["cleared_taints"] = _parse_pair_list(parts[1])
    elif cmd == "AUDIT":
        st["audit_debts"] = _parse_pair_list(parts[1])
    elif cmd == "CONTEST":
        st["open_contestations"] = _parse_nat_list(parts[1])
    elif cmd == "USED_ATTEMPTS":
        st["used_attempt_ids"] = _parse_nat_list(parts[1])
    elif cmd == "OBL":
        st["obligations"].append({
            "obl_id": int(parts[1]),
            "semantic_spec_digest": int(parts[2]),
            "deadline": int(parts[3]),
            "discharged": _parse_bool01(parts[4]),
        })
    elif cmd == "DEP":
        st["dep_registry"].append({
            "dep_id": int(parts[1]),
            "attested": _parse_bool01(parts[2]),
            "upstream_deps": _parse_nat_list(parts[3]),
        })
    elif cmd == "PENDING":
        st_raw = parts[3]
        if st_raw in ("0", "LocallyQueued"):
            st_tag = 0
        elif st_raw in ("1", "DispatchedToHost"):
            st_tag = 1
        elif st_raw in ("2", "Indeterminate"):
            st_tag = 2
        else:
            raise ValueError(f"Unknown stage token: {st_raw}")
        st["pending"].append({
            "attempt_id": int(parts[1]),
            "stage_epoch": int(parts[2]),
            "stage_tag": st_tag,
            "fence_seq": int(parts[4]),
            "deps": _parse_nat_list(parts[5]),
        })
    elif cmd == "CONSUMED_RECEIPT":
        st["consumed_receipts"].append({
            "token_attempt_id": int(parts[1]),
            "token_epoch": int(parts[2]),
            "token_fence_seq": int(parts[3]),
            "attested_ok": _parse_bool01(parts[4]),
            "token_deps": _parse_nat_list(parts[5]),
        })
    else:
        raise ValueError(f"Unknown INIT token: {cmd}")


def _parse_action(parts: list[str]) -> dict[str, Any]:
    name = parts[0]
    tag = ACTION_TAGS[name]
    out: dict[str, Any] = {"tag": tag, "arg0": 0, "arg1": 0, "arg2": 0, "arg3": 0, "deps": []}
    if name in ("registerDep", "registerDepReject"):
        out["arg0"] = int(parts[1])
        out["deps"] = _parse_nat_list(parts[2])
        out["arg1"] = 1 if _parse_bool01(parts[3]) else 0
    elif name == "fenceCommit":
        out["arg0"] = int(parts[1])
        out["deps"] = _parse_nat_list(parts[2])
    elif name in ("abortLocalQueue", "dispatchToHost", "dispatchTimeout", "revokeVote"):
        out["arg0"] = int(parts[1])
    elif name in ("confirmAttempt", "confirmReject"):
        out["arg0"] = int(parts[1])
        out["deps"] = _parse_nat_list(parts[2])
        out["receipt"] = {
            "token_attempt_id": int(parts[3]),
            "token_epoch": int(parts[4]),
            "token_deps": _parse_nat_list(parts[5]),
            "token_fence_seq": int(parts[6]),
            "attested_ok": _parse_bool01(parts[7]),
        }
    elif name == "resolveUncertain":
        out["arg0"] = int(parts[1])
        out["deps"] = _parse_nat_list(parts[2])
        out["arg1"] = 1 if _parse_bool01(parts[3]) else 0
        out["arg2"] = 1 if _parse_bool01(parts[4]) else 0
    elif name == "lateRefute":
        out["arg0"] = int(parts[1])
        out["arg1"] = int(parts[2])
    elif name == "reconciliationCut":
        out["arg0"] = int(parts[1])
        out["arg1"] = 1 if _parse_bool01(parts[2]) else 0
    elif name == "humanReauthorize":
        out["arg0"] = 1 if _parse_bool01(parts[1]) else 0
    elif name == "amendObligation":
        out["arg0"] = int(parts[1])
        out["arg1"] = int(parts[2])
        out["arg2"] = int(parts[3])
        out["arg3"] = 1 if _parse_bool01(parts[4]) else 0
    return out


def _scenarios_to_wasm_batch(scenarios: list[tuple[str, list[str]]]) -> dict[str, Any]:
    out = []
    for name, body in scenarios:
        st = _default_state_dict()
        events: list[dict[str, Any]] = []
        seen_step = False
        for line in body:
            parts = line.split()
            if parts[0] == "INIT":
                if not seen_step:
                    _apply_init(st, parts[1:])
                else:
                    tmp = _default_state_dict()
                    _apply_init(tmp, parts[1:])
                    cmd = parts[1]
                    if cmd == "CONTEST":
                        events.append({"kind": "init", "patch": {"contest": tmp["open_contestations"]}})
                    elif cmd in ("AVAIL_FREE", "AVAIL_LOCKED", "AVAIL_PROBE_LOCKED", "AVAIL_UNCERTAIN", "AVAIL_CONSUMED"):
                        events.append({"kind": "init", "patch": {"avail_tag": tmp["avail_tag"], "avail_aid": tmp["avail_aid"]}})
                    else:
                        raise ValueError(f"Unsupported mid-scenario INIT in {name}: {line}")
            elif parts[0] == "STEP":
                seen_step = True
                events.append({"kind": "step", "action": _parse_action(parts[1:])})
            else:
                raise ValueError(f"Unknown line in scenario {name}: {line}")
        out.append({"name": name, "init_state": st, "events": events})
    return {"scenarios": out}


def _canonical_state(st: dict[str, Any]) -> dict[str, Any]:
    out = dict(st)
    raw_reg = out.get("dep_registry", [])
    if isinstance(raw_reg, list):
        out["dep_registry"] = sorted(raw_reg, key=lambda d: int(d["dep_id"]))
    return out


def run_four_way_parity(
    *,
    verified_wasm_path: Path | None = None,
    check_manifest: bool = True,
    emit_if_missing: bool = False,
) -> dict[str, Any]:
    if not HOST_MJS_PATH.is_file():
        raise RuntimeError("Missing wen/runtime/daoli_host.mjs")

    node_bin = emitter._resolve_node_bin()
    scenarios = vgp.build_parity_scenarios()
    batch_text = vgp.serialize_batch(scenarios)
    wasm_batch = _scenarios_to_wasm_batch(scenarios)

    # 1. Python reference
    py_out = vgp.run_python_batch(batch_text)

    # 2. Rust daoli-wen-m0 reference
    rust_bin = vgp._find_or_build_rust_driver()
    rust_proc = subprocess.run(
        [str(rust_bin)],
        input=batch_text,
        capture_output=True,
        text=True,
        check=False,
    )
    if rust_proc.returncode != 0:
        raise RuntimeError(
            f"Rust gov_parity_driver failed ({rust_proc.returncode}): "
            f"{(rust_proc.stderr or rust_proc.stdout)[:300]}"
        )
    rust_out = json.loads(rust_proc.stdout)

    # 3. Lean GovExec reference
    lean_cmd, lean_env = vgp._find_lean_cmd_and_env()
    with tempfile.TemporaryDirectory(prefix="verified_gov_exec_4way_") as tmp:
        tmp_dir = Path(tmp)
        driver_path = tmp_dir / "GovParityDriver.lean"
        driver_path.write_text(vgp._LEAN_BATCH_DRIVER_SOURCE, encoding="utf-8")
        lean_proc = subprocess.run(
            lean_cmd + ["--run", str(driver_path)],
            cwd=str(REPO_ROOT / "formal"),
            env=lean_env,
            input=batch_text,
            capture_output=True,
            text=True,
            check=False,
        )
        if lean_proc.returncode != 0:
            raise RuntimeError(
                f"Lean Governance.GovExec failed ({lean_proc.returncode}): "
                f"{(lean_proc.stderr or lean_proc.stdout)[:300]}"
            )
        lean_out = json.loads(lean_proc.stdout)

        # 4. Lean-compiled daoli_verified_gov_exec.wasm on Node/V8
        target_wasm = verified_wasm_path or VERIFIED_WASM_DEFAULT
        if not target_wasm.is_file():
            if not emit_if_missing:
                raise RuntimeError(
                    "Missing daoli_verified_gov_exec.wasm; run "
                    "`python3 -B -O wen/scripts/emit_verified_gov_exec_wasm.py --write`"
                )
            wasm_bytes = emitter.emit_wasm_bytes_from_lean(REPO_ROOT)
            target_wasm = tmp_dir / "daoli_verified_gov_exec.wasm"
            target_wasm.write_bytes(wasm_bytes)
        else:
            wasm_bytes = target_wasm.read_bytes()

        validation = emitter.validate_verified_gov_exec_wasm(
            wasm_bytes, repo_root=REPO_ROOT, node_bin=node_bin
        )
        if check_manifest and MANIFEST_PATH_DEFAULT.is_file():
            manifest = json.loads(MANIFEST_PATH_DEFAULT.read_text(encoding="utf-8"))
            actual_manifest = emitter.build_manifest_dict(wasm_bytes, validation)
            if actual_manifest != manifest:
                raise RuntimeError(
                    f"Manifest mismatch: actual_sha256={actual_manifest['sha256']} "
                    f"expected_sha256={manifest.get('sha256')}"
                )

        js_file = tmp_dir / "run_gov_wasm.mjs"
        js_file.write_text(_NODE_RUNNER_JS, encoding="utf-8")
        wasm_proc = subprocess.run(
            [node_bin, "--no-maglev", str(js_file), str(HOST_MJS_PATH), str(target_wasm)],
            input=json.dumps(wasm_batch),
            capture_output=True,
            text=True,
            check=False,
        )
        if wasm_proc.returncode != 0:
            raise RuntimeError(
                f"Lean-emitted WASM runner failed ({wasm_proc.returncode}): "
                f"{(wasm_proc.stderr or wasm_proc.stdout)[:300]}"
            )
        wasm_out = json.loads(wasm_proc.stdout)

    mismatches: list[str] = []
    total_steps = 0
    py_scs = py_out["scenarios"]
    ru_scs = rust_out["scenarios"]
    le_scs = lean_out["scenarios"]
    wa_scs = wasm_out["scenarios"]

    if not (len(py_scs) == len(ru_scs) == len(le_scs) == len(wa_scs)):
        mismatches.append(
            f"scenario count mismatch: py={len(py_scs)} rust={len(ru_scs)} "
            f"lean={len(le_scs)} wasm={len(wa_scs)}"
        )
    else:
        for ps, rs, ls, ws in zip(py_scs, ru_scs, le_scs, wa_scs, strict=True):
            name = ls["name"]
            if not (ps["name"] == rs["name"] == name == ws["name"]):
                mismatches.append(f"scenario name mismatch at {name}")
                continue
            p_st, r_st, l_st, w_st = ps["steps"], rs["steps"], ls["steps"], ws["steps"]
            if not (len(p_st) == len(r_st) == len(l_st) == len(w_st)):
                mismatches.append(f"{name}: step count mismatch")
                continue
            for idx, (pst, rst, lst, wst) in enumerate(zip(p_st, r_st, l_st, w_st, strict=True)):
                total_steps += 1
                if not (pst["accepted"] == rst["accepted"] == lst["accepted"] == wst["accepted"]):
                    mismatches.append(
                        f"{name} step {idx} accepted: py={pst['accepted']} "
                        f"rust={rst['accepted']} lean={lst['accepted']} wasm={wst['accepted']}"
                    )
                pc = _canonical_state(pst["state"])
                rc = _canonical_state(rst["state"])
                lc = _canonical_state(lst["state"])
                wc = _canonical_state(wst["state"])
                if not (pc == rc == lc == wc):
                    for field in sorted(set(pc) | set(rc) | set(lc) | set(wc)):
                        if not (pc.get(field) == rc.get(field) == lc.get(field) == wc.get(field)):
                            mismatches.append(
                                f"{name} step {idx} field {field}: "
                                f"py={pc.get(field)} rust={rc.get(field)} "
                                f"lean={lc.get(field)} wasm={wc.get(field)}"
                            )
            pf = _canonical_state(ps["final_state"])
            rf = _canonical_state(rs["final_state"])
            lf = _canonical_state(ls["final_state"])
            wf = _canonical_state(ws["final_state"])
            if not (pf == rf == lf == wf):
                mismatches.append(f"{name} final_state mismatch")

    probes = wasm_out.get("probes") or []
    probe_failures = [
        p["name"] for p in probes if not (p.get("returned_zero") and p.get("memory_untouched"))
    ]
    for pf_name in probe_failures:
        mismatches.append(f"fail-closed probe failed: {pf_name}")

    return {
        "ok": len(mismatches) == 0,
        "scenario_count": len(scenarios),
        "total_steps": total_steps,
        "probe_count": len(probes),
        "probe_failures": probe_failures,
        "mismatch_count": len(mismatches),
        "mismatches": mismatches,
        "de30_note": (
            "DE-30: Lean-emitted daoli_verified_gov_exec.wasm is formally refined against "
            "GovExec inside Lean (#[]); Node/V8, OS/CPU, and separate Rust/Python runtimes "
            "remain outside Lean's TCB."
        ),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verify-verified-gov-exec-wasm",
        description="4-way bit-exact parity for daoli_verified_gov_exec.wasm.",
    )
    parser.add_argument("--wasm", default=None, help="Path to daoli_verified_gov_exec.wasm.")
    parser.add_argument("--no-manifest", action="store_true", help="Skip manifest check.")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Print JSON output.")
    args = parser.parse_args(argv)

    summary = run_four_way_parity(
        verified_wasm_path=Path(args.wasm) if args.wasm else None,
        check_manifest=not bool(args.no_manifest),
    )
    if args.as_json:
        print(json.dumps(summary, ensure_ascii=False, indent=2))
    elif not summary["ok"]:
        print(
            f"VERIFIED_GOV_EXEC_4WAY_FAILED: {summary['mismatch_count']} mismatches "
            f"across {summary['scenario_count']} scenarios ({summary['total_steps']} steps):",
            file=sys.stderr,
        )
        for msg in summary["mismatches"]:
            print(f"  - {msg}", file=sys.stderr)
    else:
        print(
            f"VERIFIED_GOV_EXEC_4WAY_OK: {summary['scenario_count']}/{summary['scenario_count']} "
            f"scenarios, {summary['total_steps']}/{summary['total_steps']} steps (all 21 GovAction "
            f"constructors) + {summary['probe_count']}/{summary['probe_count']} fail-closed probes "
            f"(4-way bit-exact: Lean GovExec == Lean-WASM == Rust daoli-wen-m0 == Python mirror)"
        )
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
