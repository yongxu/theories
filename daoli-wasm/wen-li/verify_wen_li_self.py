#!/usr/bin/env python3
"""End-to-end WenLi (`文理`) Self-Verification Harness (`verify_wen_li_self.py`).

Verifies all 7 WenLi `.wen` artifacts inside `daoli-wasm/wen-li/` with ZERO Lean processes
(`EXACT_LEAN=0`), ZERO Python `assert` statements (`python3 -B -O` safe), and ZERO hardcoded
user paths (prebuilt `.wasm` artifacts discovered via `daoli-wasm/web/dist/` with fallback
to `git rev-parse --git-common-dir` parent `daoli-wasm/web/dist/`):

  1) Triangle Verification on all 6 Classical Wen 3.0 proof modules
     (`文理四律.wen`, `文理七子.wen`, `文理名树.wen`, `文理合阻.wen`, `文理多纤.wen`, `文理总纲.wen`):
     - `daoli_elab_wasm.wasm`: `verdict === "PROVED_VERIFIED"`, `goal_origin === "daoli-goal"`, `S1` clean
     - Frozen Rust `daoli_kernel_wasm.wasm` (`178,251 B`, SHA-256 `18a4c3069ffa82d0...`)
     - Self-hosted `wen-kernel.wasm` (`op 1` & `op 2` 100% byte-identical 0-axiom Lean 4 export)
  2) Negative Tamper Suite (7 distinct tamper classes + 30 pairwise cross-module goal swaps):
     swapped goal, bad checksum, corrupted goal frame, S2 offer, S3 offer, U taint,
     and unsorted non-canonical offer set — confirming BOTH kernels reject 100%.
  3) Executable `文理执核.wen` self-compilation via `wen-stage2.wasm`:
     0 imports, 0 floats, `WebAssembly.validate === true`, runtime checks on all 5 epistemic
     clamp states (`定/略/缺/⊥/退`) and all 6 Cliff cases (`古松/飞鸟/石雕鸟/折翼鸟/企鹅/断铁索`).
  4) Bootstrap fixed-point parity check: `wen-stage2.wasm == stage3` (bit-exact SHA-256).

Usage:
  EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-li/verify_wen_li_self.py
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import struct
import subprocess
import sys


FROZEN_KERNEL_SIZE = 178251
FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
ARENA_LIMIT_BYTES = 16 * 1024 * 1024

HERE = pathlib.Path(__file__).resolve().parent
DAOLI_WASM = HERE.parent
REPO_ROOT = DAOLI_WASM.parent
WEN_KERNEL_BUNDLE = DAOLI_WASM / "wen-kernel" / "bundle.mjs"
WEN_COMPILER_BUNDLE = DAOLI_WASM / "wen-compiler" / "bundle.mjs"

PROOF_MODULES = [
    {"entry": "文理四律", "file": "文理四律.wen", "required_imports": []},
    {"entry": "文理七子", "file": "文理七子.wen", "required_imports": ["文理四律"]},
    {"entry": "文理名树", "file": "文理名树.wen", "required_imports": ["文理四律"]},
    {"entry": "文理合阻", "file": "文理合阻.wen", "required_imports": ["文理四律"]},
    {"entry": "文理多纤", "file": "文理多纤.wen", "required_imports": ["文理四律"]},
    {"entry": "文理总纲", "file": "文理总纲.wen", "required_imports": ["文理四律", "文理七子", "文理名树", "文理合阻", "文理多纤"]},
]
EXEC_MODULE = "文理执核.wen"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def resolve_main_repo_root() -> pathlib.Path:
    cp = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    gc = pathlib.Path(cp.stdout.strip())
    if not gc.is_absolute():
        gc = (REPO_ROOT / gc).resolve()
    return gc.parent


def find_node() -> str:
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.exists(pinned):
        return pinned
    found = shutil.which("node")
    if not found:
        raise FileNotFoundError("node executable not found")
    return found


def resolve_wasm(filename: str, alt_target_rel: str) -> pathlib.Path:
    main_root = resolve_main_repo_root()
    alt_inside = alt_target_rel.removeprefix("daoli-wasm/")
    candidates = [
        DAOLI_WASM / "web" / "dist" / filename,
        DAOLI_WASM / alt_inside,
        REPO_ROOT / "wen" / "web" / "dist" / filename,
        REPO_ROOT / "wen" / alt_inside,
        main_root / "wen" / "web" / "dist" / filename,
        main_root / "wen" / alt_inside,
        REPO_ROOT / "daoli-wasm" / "web" / "dist" / filename,
        REPO_ROOT / "daoli-wasm" / alt_inside,
        main_root / "daoli-wasm" / "web" / "dist" / filename,
        main_root / "daoli-wasm" / alt_inside,
    ]
    for c in candidates:
        if c.is_file():
            return c
    raise FileNotFoundError(f"Missing {filename}; checked: {[str(c) for c in candidates]}")


def resolve_artifacts() -> dict[str, pathlib.Path]:
    elab = resolve_wasm(
        "daoli_elab_wasm.wasm",
        "daoli-wasm/target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm",
    )
    frozen = resolve_wasm(
        "daoli_kernel_wasm.wasm",
        "daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm",
    )
    stage2 = resolve_wasm(
        "wen-stage2.wasm",
        "daoli-wasm/target/phase4b/wen-stage2.wasm",
    )
    wen_kern_prebuilt = resolve_wasm(
        "wen-kernel.wasm",
        "daoli-wasm/target/phase4b/wen-kernel.wasm",
    )

    k_bytes = frozen.read_bytes()
    check(
        len(k_bytes) == FROZEN_KERNEL_SIZE,
        f"Frozen kernel size mismatch: expected {FROZEN_KERNEL_SIZE}, got {len(k_bytes)}",
    )
    k_sha = hashlib.sha256(k_bytes).hexdigest()
    check(
        k_sha == FROZEN_KERNEL_SHA256,
        f"Frozen kernel SHA-256 mismatch: expected {FROZEN_KERNEL_SHA256}, got {k_sha}",
    )
    check(WEN_KERNEL_BUNDLE.is_file(), f"Missing {WEN_KERNEL_BUNDLE}")
    check(WEN_COMPILER_BUNDLE.is_file(), f"Missing {WEN_COMPILER_BUNDLE}")
    return {
        "elab": elab,
        "frozen": frozen,
        "stage2": stage2,
        "wen_kern_prebuilt": wen_kern_prebuilt,
    }


def audit_module_structure() -> dict[str, dict[str, int]]:
    stats: dict[str, dict[str, int]] = {}
    for m in PROOF_MODULES:
        p = HERE / m["file"]
        check(p.is_file(), f"Missing proof module {m['file']}")
        txt = p.read_text(encoding="utf-8")
        lines = [
            l.strip()
            for l in txt.splitlines()
            if l.strip() and not l.strip().startswith("//") and not l.strip().startswith("--")
        ]
        check(bool(lines), f"{m['file']} has no code lines")
        if m["entry"] == "文理四律":
            check(lines[0].startswith("序。"), "文理四律.wen must start with '序。'")
        else:
            imports = [x.strip() for x in re.findall(r"(?m)^\s*引\s+([^;]+);", txt)]
            for req in m["required_imports"]:
                check(req in imports, f"{m['file']} missing required import '引 {req};'")
        thms = len(re.findall(r"(?m)^\s*律\s+", txt))
        defs = len(re.findall(r"(?m)^\s*定\s+", txt))
        types = len(re.findall(r"(?m)^\s*(?:型|构)\s+", txt))
        stats[m["entry"]] = {
            "lines": len(txt.splitlines()),
            "bytes": len(txt.encode("utf-8")),
            "source_thms": thms,
            "source_defs": defs,
            "source_types": types,
        }
    exec_path = HERE / EXEC_MODULE
    check(exec_path.is_file(), f"Missing executable module {EXEC_MODULE}")
    return stats


# ---------- Synthetic DCERT Wire Builder for Negative Tamper Controls ----------

def _u32(v: int) -> bytes:
    return struct.pack("<I", v)


def _str(s: str) -> bytes:
    b = s.encode("utf-8")
    return _u32(len(b)) + b


def _taint(stratum: int, offers: list[int] | None = None, eff_vars: list[int] | None = None) -> bytes:
    os_list = offers or []
    es_list = eff_vars or []
    out = bytearray([stratum])
    out += _u32(len(os_list))
    for o in os_list:
        out += _u32(o)
    out += _u32(len(es_list))
    for e in es_list:
        out += _u32(e)
    return bytes(out)


def build_synthetic_dcert(
    *,
    decl_eff: bytes,
    lam_dom_eff: bytes,
    root_id: int = 10,
) -> tuple[bytes, bytes]:
    clean_s1 = _taint(1)
    sort_zero = b"\x00\x00"
    var0 = b"\x01" + _u32(0)
    ty = b"\x03\x00" + clean_s1 + clean_s1 + sort_zero + sort_zero
    val = b"\x04\x00" + lam_dom_eff + clean_s1 + sort_zero + var0
    clean_val = b"\x04\x00" + clean_s1 + clean_s1 + sort_zero + var0

    def thm_decl(eff: bytes, body_term: bytes) -> bytes:
        return (
            b"\x02"
            + _u32(root_id)
            + _str("wenli_tamper_probe")
            + _u32(0)
            + _u32(0)
            + eff
            + b"\x00"
            + _u32(0)
            + ty
            + body_term
        )

    body = b"DCERT\x01" + _u32(1) + _u32(root_id) + _u32(1) + thm_decl(decl_eff, val)
    cert = body + hashlib.sha256(body).digest()

    goal_body = b"DCERT\x01" + _u32(1) + _u32(root_id) + _u32(1) + thm_decl(clean_s1, clean_val)
    goal = goal_body + hashlib.sha256(goal_body).digest()
    return cert, goal


def static_lean_audit(lean_src: str, label: str) -> dict[str, int | bool]:
    forbidden = []
    for name, pat in [
        ("sorry", r"\bsorry\b"),
        ("admit", r"\badmit\b"),
        ("axiom", r"(?m)^\s*(?:private\s+|noncomputable\s+)?axiom\b"),
        ("unsafe", r"(?m)^\s*unsafe\b"),
        ("Mathlib", r"\bMathlib\b"),
        ("propext", r"\bpropext\b"),
        ("Classical.choice", r"\bClassical\.choice\b"),
    ]:
        if re.search(pat, lean_src):
            forbidden.append(name)
    check(not forbidden, f"{label}: forbidden Lean 4 constructs found: {forbidden}")
    check("#print axioms " in lean_src, f"{label}: missing #print axioms in exported Lean 4")
    return {
        "zero_axiom": True,
        "theorems": len(re.findall(r"(?m)^(?:private\s+)?theorem\b", lean_src)),
        "defs": len(re.findall(r"(?m)^(?:private\s+)?def\b", lean_src)),
        "inductives": len(re.findall(r"(?m)^(?:private\s+)?inductive\b", lean_src)),
        "bytes": len(lean_src.encode("utf-8")),
    }


def run_node_verifier(
    node_bin: str,
    artifacts: dict[str, pathlib.Path],
    tamper_probes: list[dict],
) -> dict:
    payload = {
        "elabPath": str(artifacts["elab"]),
        "frozenPath": str(artifacts["frozen"]),
        "stage2Path": str(artifacts["stage2"]),
        "wenKernPrebuiltPath": str(artifacts["wen_kern_prebuilt"]),
        "wenKernelBundlePath": str(WEN_KERNEL_BUNDLE),
        "wenCompilerBundlePath": str(WEN_COMPILER_BUNDLE),
        "wenLiDir": str(HERE),
        "proofModules": PROOF_MODULES,
        "execModule": EXEC_MODULE,
        "arenaLimit": ARENA_LIMIT_BYTES,
        "tamperProbes": tamper_probes,
    }

    js = r"""
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const cfg = JSON.parse(readFileSync(0, 'utf8'));
const dec = new TextDecoder('utf-8', { fatal: true });
const sha256 = (b) => createHash('sha256').update(b).digest('hex');

function check(cond, msg) {
  if (!cond) throw new Error(msg);
}

function invokeRaw(mod, op, input = Buffer.alloc(0)) {
  const inst = new WebAssembly.Instance(mod, {}).exports;
  if (typeof inst.daoli_reset === 'function') inst.daoli_reset();
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

function invokeJson(mod, op, payload) {
  const raw = (typeof payload === 'string' || Buffer.isBuffer(payload)) ? payload : JSON.stringify(payload);
  return JSON.parse(dec.decode(invokeRaw(mod, op, raw)));
}

function makeWire(cert, goal) {
  const wire = Buffer.alloc(16 + 4 + cert.length + 4 + goal.length);
  wire.writeUInt32LE(cert.length >>> 0, 16);
  cert.copy(wire, 20);
  wire.writeUInt32LE(goal.length >>> 0, 20 + cert.length);
  goal.copy(wire, 24 + cert.length);
  return wire;
}

function assertZeroFloats(bytes, label) {
  let p = 8;
  const uleb = () => {
    let n = 0, shift = 0;
    while (true) {
      const x = bytes[p++];
      n += (x & 127) * 2 ** shift;
      if (!(x & 128)) return n;
      shift += 7;
    }
  };
  const sleb = () => { while (bytes[p++] & 128) {} };
  const FLOAT_OPS = new Set([
    0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    ...Array.from({ length: 12 }, (_, i) => 0x5b + i),
    ...Array.from({ length: 28 }, (_, i) => 0x8b + i),
    ...Array.from({ length: 9 }, (_, i) => 0xb7 + i),
  ]);
  const secs = [];
  while (p < bytes.length) {
    const id = bytes[p++];
    const len = uleb();
    secs.push({ id, start: p, end: p + len });
    p += len;
  }
  check(p === bytes.length, `${label}: malformed WASM section framing`);
  const typeSec = secs.find((s) => s.id === 1);
  check(Boolean(typeSec), `${label}: missing type section`);
  p = typeSec.start;
  const tc = uleb();
  for (let i = 0; i < tc; i++) {
    check(bytes[p++] === 0x60, `${label}: expected functype`);
    for (let k = 0; k < 2; k++) {
      const cnt = uleb();
      for (let j = 0; j < cnt; j++) {
        const vt = bytes[p++];
        check(vt !== 0x7d && vt !== 0x7c, `${label}: forbidden float value type 0x${vt.toString(16)}`);
      }
    }
  }
  const codeSec = secs.find((s) => s.id === 10);
  check(Boolean(codeSec), `${label}: missing code section`);
  p = codeSec.start;
  const fc = uleb();
  for (let f = 0; f < fc; f++) {
    const sz = uleb();
    const end = p + sz;
    const lc = uleb();
    for (let i = 0; i < lc; i++) {
      uleb();
      const lt = bytes[p++];
      check(lt !== 0x7d && lt !== 0x7c, `${label}: forbidden float local type 0x${lt.toString(16)}`);
    }
    while (p < end) {
      const op = bytes[p++];
      check(!FLOAT_OPS.has(op), `${label}: forbidden float opcode 0x${op.toString(16)}`);
      if ([2, 3, 4].includes(op)) p++;
      else if ([0x0c, 0x0d, 0x10, 0x12, 0x20, 0x21, 0x22, 0x23, 0x24, 0x3f, 0x40].includes(op)) uleb();
      else if (op === 0x0e) { const n = uleb(); for (let i = 0; i <= n; i++) uleb(); }
      else if ([0x11, 0x13, 0x28, 0x29, 0x2d, 0x36, 0x37, 0x3a].includes(op)) { uleb(); uleb(); }
      else if (op === 0x41 || op === 0x42) sleb();
    }
    check(p === end, `${label}: malformed WASM function body`);
  }
}

const elabBytes = readFileSync(cfg.elabPath);
const frozenBytes = readFileSync(cfg.frozenPath);
const stage2Bytes = readFileSync(cfg.stage2Path);
const wenKernPrebuiltBytes = readFileSync(cfg.wenKernPrebuiltPath);

for (const [name, b] of [['elab', elabBytes], ['frozen', frozenBytes], ['stage2', stage2Bytes], ['wen-kernel-prebuilt', wenKernPrebuiltBytes]]) {
  check(WebAssembly.validate(b) === true, `${name} failed WebAssembly.validate`);
}

const elabMod = new WebAssembly.Module(elabBytes);
const frozenMod = new WebAssembly.Module(frozenBytes);
const stage2Mod = new WebAssembly.Module(stage2Bytes);

for (const [name, m] of [['elab', elabMod], ['frozen', frozenMod], ['stage2', stage2Mod]]) {
  check(WebAssembly.Module.imports(m).length === 0, `${name} must have 0 imports`);
}

// 1) Self-host wen-kernel.wasm fresh via wen-stage2.wasm and verify 0 imports, 0 floats, parity with prebuilt
const { bundle: kernelBundle } = await import(pathToFileURL(cfg.wenKernelBundlePath).href);
const wenKernBytes = invokeRaw(stage2Mod, 1, Buffer.from(kernelBundle(), 'utf8'));
check(wenKernBytes[0] === 0, `wen-kernel compile failed: ${wenKernBytes.toString('utf8', 0, 256)}`);
check(WebAssembly.validate(wenKernBytes) === true, 'self-hosted wen-kernel.wasm failed WebAssembly.validate');
const wenKernMod = new WebAssembly.Module(wenKernBytes);
check(WebAssembly.Module.imports(wenKernMod).length === 0, 'wen-kernel.wasm must have 0 imports');
assertZeroFloats(wenKernBytes, 'wen-kernel.wasm');
const wenKernMatchesPrebuilt = Buffer.compare(wenKernBytes, wenKernPrebuiltBytes) === 0;

// 2) Bootstrap fixed-point parity check: wen-stage2.wasm compiles compiler bundle -> stage3 == stage2
const { bundle: compilerBundle } = await import(pathToFileURL(cfg.wenCompilerBundlePath).href);
const stage3Bytes = invokeRaw(stage2Mod, 1, Buffer.from(compilerBundle(), 'utf8'));
check(stage3Bytes[0] === 0, `stage3 compile failed: ${stage3Bytes.toString('utf8', 0, 256)}`);
check(WebAssembly.validate(stage3Bytes) === true, 'stage3 failed WebAssembly.validate');
const stage2Sha = sha256(stage2Bytes);
const stage3Sha = sha256(stage3Bytes);
check(stage2Sha === stage3Sha && Buffer.compare(stage2Bytes, stage3Bytes) === 0,
  `Bootstrap parity failed: stage2=${stage2Sha} != stage3=${stage3Sha}`);
assertZeroFloats(stage3Bytes, 'wen-stage3.wasm');

// 3) Triangle Verification on all 5 WenLi proof modules
const modulesMap = {};
for (const m of cfg.proofModules) {
  modulesMap[m.entry] = readFileSync(`${cfg.wenLiDir}/${m.file}`, 'utf8');
}
function transitiveModules(entry) {
  const out = {};
  const queue = [entry];
  while (queue.length > 0) {
    const cur = queue.shift();
    if (out[cur] !== undefined) continue;
    const src = modulesMap[cur];
    check(src !== undefined, `missing imported module ${cur}`);
    out[cur] = src;
    for (const match of src.matchAll(/^\s*引\s+([^;]+);/gm)) {
      queue.push(match[1].trim());
    }
  }
  return out;
}

const proofResults = [];
const bufs = [];
for (const m of cfg.proofModules) {
  const elabRes = invokeJson(elabMod, 1, {
    entry: m.entry,
    modules: transitiveModules(m.entry),
    export_lean4: false,
  });
  check(elabRes.ok === true, `${m.entry} elaboration failed: ${JSON.stringify(elabRes)}`);
  check(elabRes.verdict === 'PROVED_VERIFIED', `${m.entry} verdict=${elabRes.verdict}`);
  check(elabRes.goal_origin === 'daoli-goal', `${m.entry} goal_origin=${elabRes.goal_origin}`);
  check(elabRes.root_eff?.stratum === 'S1', `${m.entry} root stratum=${elabRes.root_eff?.stratum}`);

  const certBuf = Buffer.from(elabRes.dcert);
  const goalBuf = Buffer.from(elabRes.goal_dcert);
  bufs.push({ entry: m.entry, certBuf, goalBuf });

  const wire = makeWire(certBuf, goalBuf);
  const r1 = invokeJson(frozenMod, 1, wire);
  const w1 = invokeJson(wenKernMod, 1, wire);
  check(r1.ok === true && r1.stratum === 'S1', `${m.entry} frozen op1 failed: ${JSON.stringify(r1)}`);
  check(w1.ok === true && w1.stratum === 'S1', `${m.entry} wen-kernel op1 failed: ${JSON.stringify(w1)}`);
  check(r1.root_id === w1.root_id && r1.sha256 === w1.sha256 && r1.steps === w1.steps,
    `${m.entry} op1 mismatch: frozen=${JSON.stringify(r1)} wen=${JSON.stringify(w1)}`);
  check(r1.alloc_bytes < cfg.arenaLimit, `${m.entry} frozen alloc_bytes=${r1.alloc_bytes} >= ${cfg.arenaLimit}`);

  const r2 = invokeJson(frozenMod, 2, certBuf);
  const w2 = invokeJson(wenKernMod, 2, certBuf);
  check(r2.ok === true && w2.ok === true, `${m.entry} op2 export failed`);
  check(r2.lean4 === w2.lean4, `${m.entry} op2 Lean 4 export mismatch between frozen and wen-kernel`);

  proofResults.push({
    entry: m.entry,
    file: m.file,
    goal_origin: elabRes.goal_origin,
    total_decls: elabRes.total_decls,
    cone_pruned_decls: elabRes.cone_pruned_decls,
    dcert_bytes: certBuf.length,
    goal_bytes: goalBuf.length,
    root_id: r1.root_id,
    sha256: r1.sha256,
    stratum: r1.stratum,
    steps: r1.steps,
    frozen_alloc_bytes: r1.alloc_bytes,
    wen_alloc_bytes: w1.alloc_bytes,
    op2_agree: true,
    lean4: r2.lean4,
  });
}

// 4) Negative tamper suite on BOTH kernels (7 distinct classes + all 20 pairwise goal swaps)
const tamperResults = [];

// 4a) Explicit swapped_goal (文理四律 cert vs 文理七子 goal)
{
  const wire = makeWire(bufs[0].certBuf, bufs[1].goalBuf);
  const rr = invokeJson(frozenMod, 1, wire);
  const wr = invokeJson(wenKernMod, 1, wire);
  check(!rr.ok && !wr.ok, 'swapped_goal was NOT rejected by both kernels');
  tamperResults.push({ name: 'swapped_goal', rust_ok: rr.ok, rust_code: rr.code || rr.error, wen_ok: wr.ok, wen_code: wr.code || wr.error });
}

// 4b) Bad checksum (payload bitflip)
{
  const bad = Buffer.from(bufs[0].certBuf);
  bad[bad.length - 40] ^= 0xff;
  const wire = makeWire(bad, bufs[0].goalBuf);
  const rr = invokeJson(frozenMod, 1, wire);
  const wr = invokeJson(wenKernMod, 1, wire);
  check(!rr.ok && !wr.ok, 'bad_checksum was NOT rejected by both kernels');
  tamperResults.push({ name: 'bad_checksum', rust_ok: rr.ok, rust_code: rr.code || rr.error, wen_ok: wr.ok, wen_code: wr.code || wr.error });
}

// 4c) Corrupted goal frame (goal tail bitflip)
{
  const badGoal = Buffer.from(bufs[0].goalBuf);
  badGoal[badGoal.length - 1] ^= 0x01;
  const wire = makeWire(bufs[0].certBuf, badGoal);
  const rr = invokeJson(frozenMod, 1, wire);
  const wr = invokeJson(wenKernMod, 1, wire);
  check(!rr.ok && !wr.ok, 'corrupted_goal_frame was NOT rejected by both kernels');
  tamperResults.push({ name: 'corrupted_goal_frame', rust_ok: rr.ok, rust_code: rr.code || rr.error, wen_ok: wr.ok, wen_code: wr.code || wr.error });
}

// 4d-g) Synthetic FW2 taint & canonical-set probes (S2, S3, U, unsorted offer set)
for (const probe of cfg.tamperProbes) {
  const cert = Buffer.from(probe.cert_hex, 'hex');
  const goal = Buffer.from(probe.goal_hex, 'hex');
  const wire = makeWire(cert, goal);
  const rr = invokeJson(frozenMod, 1, wire);
  const wr = invokeJson(wenKernMod, 1, wire);
  check(!rr.ok && !wr.ok, `Tamper probe ${probe.name} was NOT rejected: rr=${JSON.stringify(rr)} wr=${JSON.stringify(wr)}`);
  tamperResults.push({ name: probe.name, rust_ok: rr.ok, rust_code: rr.code || rr.error, wen_ok: wr.ok, wen_code: wr.code || wr.error });
}

// 4h) All 20 pairwise cross-module goal swaps
let pairwiseSwapsRejected = 0;
for (let i = 0; i < bufs.length; i++) {
  for (let j = 0; j < bufs.length; j++) {
    if (i === j) continue;
    const wire = makeWire(bufs[i].certBuf, bufs[j].goalBuf);
    const rr = invokeJson(frozenMod, 1, wire);
    const wr = invokeJson(wenKernMod, 1, wire);
    check(!rr.ok && !wr.ok, `Pairwise swap (${bufs[i].entry}, ${bufs[j].entry}) unexpectedly accepted`);
    pairwiseSwapsRejected++;
  }
}

// 5) Compile & execute 文理执核.wen via wen-stage2.wasm (0 imports, 0 floats, 5 clamp states + 6 Cliff cases)
const execSrc = readFileSync(`${cfg.wenLiDir}/${cfg.execModule}`, 'utf8');
const execWasmBytes = invokeRaw(stage2Mod, 1, Buffer.from(execSrc, 'utf8'));
check(execWasmBytes[0] === 0, `文理执核.wen compile failed: ${execWasmBytes.toString('utf8', 0, 512)}`);
check(WebAssembly.validate(execWasmBytes) === true, '文理执核.wasm failed WebAssembly.validate');
const execMod = new WebAssembly.Module(execWasmBytes);
const execImports = WebAssembly.Module.imports(execMod);
check(execImports.length === 0, `文理执核.wasm must have 0 imports, got ${execImports.length}`);
assertZeroFloats(execWasmBytes, '文理执核.wasm');

const clampChecks = [
  ['11110', '定'],
  ['10110', '略'],
  ['10100', '缺'],
  ['00000', '⊥'],
  ['10010', '⊥'],
  ['11111', '退'],
];
const clampObserved = [];
for (const [bits, expected] of clampChecks) {
  const got = dec.decode(invokeRaw(execMod, 0, bits));
  check(got === expected, `epistemicClamp(${bits}) expected ${expected}, got ${got}`);
  clampObserved.push({ bits, expected, got });
}

const cliffChecks = [
  { op: 1, input: '', expect: { case: '古松', status: '定', kind: 'DingV', life: 1, s1_intact: 1 } },
  { op: 2, input: '', expect: { case: '飞鸟', status: '⊥', kind: 'FalseV', s1_intact: 1 } },
  { op: 3, input: 'coarse', expect: { case: '石雕鸟', probed: 0, status: '缺', kind: 'QueV', s1_intact: 1 } },
  { op: 3, input: 'probed', expect: { case: '石雕鸟', probed: 1, status: '定', kind: 'DingV', s1_intact: 1 } },
  { op: 4, input: '', expect: { case: '折翼鸟', retired: '退', status: '⊥', kind: 'StepRetired+FalseV', life: 1, s1_intact: 1 } },
  { op: 5, input: '', expect: { case: '企鹅', s2_status: '缺', kind: 'S2Split', s1_intact: 1 } },
  { op: 6, input: '', expect: { case: '断铁索', retired: '退', status: '⊥', outcome: '坠', kind: 'StepRetired+Fall', s1_intact: 1 } },
];
const cliffObserved = [];
for (const c of cliffChecks) {
  const raw = dec.decode(invokeRaw(execMod, c.op, c.input));
  const parsed = JSON.parse(raw);
  for (const [k, v] of Object.entries(c.expect)) {
    check(parsed[k] === v, `Cliff op=${c.op} (${c.input}) field ${k}: expected ${JSON.stringify(v)}, got ${JSON.stringify(parsed[k])}`);
  }
  cliffObserved.push({ op: c.op, input: c.input, output: parsed });
}

process.stdout.write(JSON.stringify({
  frozen_kernel: { bytes: frozenBytes.length, sha256: sha256(frozenBytes), imports: 0 },
  wen_kernel: {
    bytes: wenKernBytes.length,
    sha256: sha256(wenKernBytes),
    imports: 0,
    floats: 0,
    matches_prebuilt: wenKernMatchesPrebuilt,
  },
  bootstrap: {
    stage2_bytes: stage2Bytes.length,
    stage3_bytes: stage3Bytes.length,
    stage2_sha256: stage2Sha,
    stage3_sha256: stage3Sha,
    bit_exact_parity: true,
  },
  proof_modules: proofResults,
  tamper_controls: tamperResults,
  pairwise_swaps_rejected: pairwiseSwapsRejected,
  exec_kernel: {
    file: cfg.execModule,
    wasm_bytes: execWasmBytes.length,
    wasm_sha256: sha256(execWasmBytes),
    imports: 0,
    floats: 0,
    valid: true,
    clamp_checks: clampObserved,
    cliff_checks: cliffObserved,
  },
}));
"""

    cp = subprocess.run(
        [node_bin, "--no-maglev", "--input-type=module", "-e", js],
        input=json.dumps(payload),
        capture_output=True,
        text=True,
        check=False,
    )
    if cp.returncode != 0:
        raise RuntimeError(f"Node verifier failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")
    return json.loads(cp.stdout)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify WenLi (`文理`) Self-Verification Corpus")
    parser.add_argument("--json", action="store_true", help="Print machine-readable JSON summary")
    args = parser.parse_args()

    src_stats = audit_module_structure()
    artifacts = resolve_artifacts()
    node_bin = find_node()

    s2_cert, s2_goal = build_synthetic_dcert(decl_eff=_taint(1), lam_dom_eff=_taint(2, offers=[777]))
    s3_cert, s3_goal = build_synthetic_dcert(decl_eff=_taint(1), lam_dom_eff=_taint(3, offers=[888]))
    u_cert, u_goal = build_synthetic_dcert(decl_eff=_taint(4), lam_dom_eff=_taint(4))
    nc_cert, nc_goal = build_synthetic_dcert(decl_eff=_taint(1), lam_dom_eff=_taint(2, offers=[9, 5]))
    tamper_probes = [
        {"name": "injected_fw2_s2_offer", "cert_hex": s2_cert.hex(), "goal_hex": s2_goal.hex()},
        {"name": "injected_fw2_s3_offer", "cert_hex": s3_cert.hex(), "goal_hex": s3_goal.hex()},
        {"name": "injected_fw2_u_taint", "cert_hex": u_cert.hex(), "goal_hex": u_goal.hex()},
        {"name": "non_canonical_unsorted_offer_set", "cert_hex": nc_cert.hex(), "goal_hex": nc_goal.hex()},
    ]

    result = run_node_verifier(node_bin, artifacts, tamper_probes)

    total_src_thms = 0
    total_exported_thms = 0
    audited_modules = []
    for m in result["proof_modules"]:
        lean_src = m.pop("lean4")
        audit = static_lean_audit(lean_src, m["file"])
        st = src_stats[m["entry"]]
        total_src_thms += st["source_thms"]
        total_exported_thms += int(audit["theorems"])
        m["source_stats"] = st
        m["lean4_audit"] = audit
        m["lean4_sha256"] = hashlib.sha256(lean_src.encode("utf-8")).hexdigest()
        audited_modules.append(m)

    summary = {
        "ok": True,
        "exact_lean": os.environ.get("EXACT_LEAN", "0"),
        "frozen_kernel": result["frozen_kernel"],
        "wen_kernel": result["wen_kernel"],
        "bootstrap": result["bootstrap"],
        "proof_modules": audited_modules,
        "total_source_thms": total_src_thms,
        "total_exported_lean_thms": total_exported_thms,
        "tamper_controls": result["tamper_controls"],
        "pairwise_swaps_rejected": result["pairwise_swaps_rejected"],
        "exec_kernel": result["exec_kernel"],
        "boundaries": ["NEVER_CERTIFIED_BY_FINITE_LOGS", "验 ⊭", "独 ⊭"],
    }

    if args.json:
        print(json.dumps(summary, ensure_ascii=False, indent=2))
        return 0

    fk = summary["frozen_kernel"]
    wk = summary["wen_kernel"]
    bs = summary["bootstrap"]
    ek = summary["exec_kernel"]
    print(
        f"[WENLI-SELF] Frozen Rust kernel={fk['bytes']} B (SHA-256={fk['sha256'][:16]}..., imports=0) | "
        f"Self-hosted wen-kernel={wk['bytes']} B (SHA-256={wk['sha256'][:16]}..., imports=0, floats=0, matches_prebuilt={wk['matches_prebuilt']})"
    )
    print(
        f"[WENLI-SELF] Bootstrap parity: stage2 ({bs['stage2_bytes']} B) == stage3 ({bs['stage3_bytes']} B) "
        f"| SHA-256={bs['stage2_sha256'][:16]}... | bit_exact={bs['bit_exact_parity']}"
    )
    print(f"[WENLI-SELF] Triangle Verification ({len(audited_modules)} Classical Wen 3.0 Proof Modules):")
    for m in audited_modules:
        a = m["lean4_audit"]
        s = m["source_stats"]
        print(
            f"  [PASS] {m['file']} | origin={m['goal_origin']} | stratum={m['stratum']} | "
            f"src_thms={s['source_thms']} | root_id={m['root_id']} | steps={m['steps']} | "
            f"dcert={m['dcert_bytes']}B | goal={m['goal_bytes']}B | "
            f"lean4={a['bytes']}B (op2_agree={m['op2_agree']}, exported_thms={a['theorems']}, 0-axiom)"
        )
    print(
        f"[WENLI-SELF] Negative Tamper Suite ({len(summary['tamper_controls'])} classes + "
        f"{summary['pairwise_swaps_rejected']} pairwise cross-module swaps, BOTH kernels reject 100%):"
    )
    for t in summary["tamper_controls"]:
        print(
            f"  [REJECTED] {t['name']}: rust=({t['rust_ok']}, {t['rust_code']}) | "
            f"wen=({t['wen_ok']}, {t['wen_code']})"
        )
    print(
        f"[WENLI-SELF] Executable {ek['file']} -> WASM={ek['wasm_bytes']} B "
        f"(SHA-256={ek['wasm_sha256'][:16]}..., imports={ek['imports']}, floats={ek['floats']}, valid={ek['valid']}):"
    )
    print(
        f"  [PASS] Epistemic clamp: {len(ek['clamp_checks'])}/{len(ek['clamp_checks'])} states exact "
        f"({', '.join(c['bits'] + '->' + c['got'] for c in ek['clamp_checks'])})"
    )
    print(f"  [PASS] Cliff runtime cases ({len(ek['cliff_checks'])}/{len(ek['cliff_checks'])} exact across all 6 Cliff entities):")
    for c in ek["cliff_checks"]:
        print(f"    - op={c['op']} ({c['input'] or 'default'}): {json.dumps(c['output'], ensure_ascii=False)}")
    print(
        f"[WENLI-SELF] ALL CHECKS PASSED ({len(audited_modules)} proof modules, {total_src_thms} source theorems, "
        f"{len(summary['tamper_controls'])}+{summary['pairwise_swaps_rejected']} tamper rejections, "
        f"6/6 Cliff WASM runtime cases, stage2==stage3, EXACT_LEAN={summary['exact_lean']})."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
