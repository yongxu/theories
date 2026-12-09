#!/usr/bin/env python3
"""End-to-end Milestone M4 verification: Wall-4 Stratified Self-Verification (`文` proves `文`).

Triangle verification across 3 independent artifacts/engines:
  1) Elaborate each `daoli-wasm/wen-meta/*.wen` via `daoli_elab_wasm.wasm` with independent `daoli-goal`
     (`goal_origin === "daoli-goal"`).
  2) Verify `"DCERT\\x01"` + `goal_dcert` on BOTH:
       - self-hosted `wen-kernel.wasm` (`op 1`, compiled fresh from `daoli-wasm/wen-kernel/bundle.mjs` via `wen-stage2.wasm`)
       - frozen Rust `daoli_kernel_wasm.wasm` (`op 1`, SHA-256 pinned)
  3) Export 0-axiom Lean 4 via `op 2` from BOTH kernels, assert 100% byte-identical agreement,
     and write into `WenMetaExport/`.
  4) Run negative tamper controls (swapped goal, bad checksum, injected FW2 S2 offer, S3 offer, U taint,
     and non-canonical unsorted/duplicate taint offer-set) confirming BOTH kernels reject every tamper.

Usage:
  EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-meta/verify_m4.py --no-lean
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

HERE = pathlib.Path(__file__).resolve().parent
DAOLI_WASM = HERE.parent
REPO_ROOT = DAOLI_WASM.parent
WEN_KERNEL_BUNDLE = DAOLI_WASM / "wen-kernel" / "bundle.mjs"
LEAN_EQ_DIR = DAOLI_WASM / "wen-equivalence"
EXPORT_DIR = LEAN_EQ_DIR / "WenMetaExport"

MODULES: list[tuple[str, str]] = [
    ("层次代数.wen", "LevelAlgebraExport.lean"),
    ("污点不干涉.wen", "TaintNonInterferenceExport.lean"),
    ("受限可靠.wen", "BoundedSoundnessExport.lean"),
    ("擦除保义.wen", "ErasurePreservationExport.lean"),
    ("文核规约.wen", "WenKernelSpecExport.lean"),
    ("解码归约规约.wen", "CodecReductionSpecExport.lean"),
]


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


def resolve_first(candidates: list[pathlib.Path], label: str) -> pathlib.Path:
    for p in candidates:
        if p.is_file():
            return p
    raise FileNotFoundError(f"Missing {label}: tried {[str(c) for c in candidates]}")


def resolve_artifacts() -> tuple[pathlib.Path, pathlib.Path, pathlib.Path]:
    main_root = resolve_main_repo_root()
    elab_rel = pathlib.Path("target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm")
    kern_rel = pathlib.Path("target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm")
    elab_alt = pathlib.Path("web/dist/daoli_elab_wasm.wasm")
    kern_alt = pathlib.Path("web/dist/daoli_kernel_wasm.wasm")
    s2_rel = pathlib.Path("target/phase4b/wen-stage2.wasm")
    s2_alt = pathlib.Path("web/dist/wen-stage2.wasm")

    elab = resolve_first(
        [
            DAOLI_WASM / elab_rel,
            DAOLI_WASM / elab_alt,
            REPO_ROOT / "wen" / elab_rel,
            main_root / "wen" / elab_rel,
            REPO_ROOT / "wen" / elab_alt,
            main_root / "wen" / elab_alt,
            REPO_ROOT / "daoli-wasm" / elab_rel,
            main_root / "daoli-wasm" / elab_rel,
            REPO_ROOT / "daoli-wasm" / elab_alt,
            main_root / "daoli-wasm" / elab_alt,
        ],
        "daoli_elab_wasm.wasm",
    )
    rust_kern = resolve_first(
        [
            DAOLI_WASM / kern_rel,
            DAOLI_WASM / kern_alt,
            REPO_ROOT / "wen" / kern_rel,
            main_root / "wen" / kern_rel,
            REPO_ROOT / "wen" / kern_alt,
            main_root / "wen" / kern_alt,
            REPO_ROOT / "daoli-wasm" / kern_rel,
            main_root / "daoli-wasm" / kern_rel,
            REPO_ROOT / "daoli-wasm" / kern_alt,
            main_root / "daoli-wasm" / kern_alt,
        ],
        "daoli_kernel_wasm.wasm",
    )
    stage2 = resolve_first(
        [
            DAOLI_WASM / s2_rel,
            DAOLI_WASM / s2_alt,
            REPO_ROOT / "wen" / s2_rel,
            main_root / "wen" / s2_rel,
            REPO_ROOT / "wen" / s2_alt,
            main_root / "wen" / s2_alt,
            REPO_ROOT / "daoli-wasm" / s2_rel,
            main_root / "daoli-wasm" / s2_rel,
            REPO_ROOT / "daoli-wasm" / s2_alt,
            main_root / "daoli-wasm" / s2_alt,
        ],
        "wen-stage2.wasm",
    )

    kern_bytes = rust_kern.read_bytes()
    if len(kern_bytes) != FROZEN_KERNEL_SIZE:
        raise AssertionError(f"Frozen kernel size mismatch: expected {FROZEN_KERNEL_SIZE}, got {len(kern_bytes)}")
    kern_sha = hashlib.sha256(kern_bytes).hexdigest()
    if kern_sha != FROZEN_KERNEL_SHA256:
        raise AssertionError(
            f"Frozen kernel SHA-256 mismatch: expected {FROZEN_KERNEL_SHA256}, got {kern_sha}"
        )
    if not WEN_KERNEL_BUNDLE.is_file():
        raise FileNotFoundError(f"Missing wen-kernel bundle.mjs at {WEN_KERNEL_BUNDLE}")
    return elab, rust_kern, stage2


# ---------- Minimal DCERT Wire Builder for Negative Tamper Controls ----------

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


def _sort_zero() -> bytes:
    # Term::Sort(Level::Zero)
    return b"\x00\x00"


def _sort_one() -> bytes:
    # Term::Sort(Level::Succ(Level::Zero))
    return b"\x00\x01\x00"


def _var0() -> bytes:
    return b"\x01" + _u32(0)


def _pi_prop(dom_eff: bytes, latent_eff: bytes) -> bytes:
    # Term::Pi { role: Value(0), dom_eff, latent_eff, dom: Sort(0), cod: Sort(0) }
    return b"\x03\x00" + dom_eff + latent_eff + _sort_zero() + _sort_zero()


def _lam_prop(dom_eff: bytes, capture_eff: bytes) -> bytes:
    # Term::Lam { role: Value(0), dom_eff, capture_eff, dom: Sort(0), body: Var(0) }
    return b"\x04\x00" + dom_eff + capture_eff + _sort_zero() + _var0()


def build_synthetic_dcert(
    *,
    decl_eff: bytes,
    lam_dom_eff: bytes,
    root_id: int = 10,
) -> tuple[bytes, bytes]:
    """Construct a checksum-valid DCERT + matching GoalDCERT with a controllable FW2 taint leak."""
    clean_s1 = _taint(1)
    ty = _pi_prop(clean_s1, clean_s1)
    val = _lam_prop(lam_dom_eff, clean_s1)
    clean_val = _lam_prop(clean_s1, clean_s1)

    def thm_decl(eff: bytes, body_term: bytes) -> bytes:
        # DeclInput::Thm (tag 2): no transparent flag
        return (
            b"\x02"
            + _u32(root_id)
            + _str("tamper_probe")
            + _u32(0)  # level_params
            + _u32(0)  # eff_params
            + eff
            + b"\x00"  # Totality::Total
            + _u32(0)  # level_constraints
            + ty
            + body_term
        )

    body = b"DCERT\x01" + _u32(1) + _u32(root_id) + _u32(1) + thm_decl(decl_eff, val)
    cert = body + hashlib.sha256(body).digest()

    goal_body = b"DCERT\x01" + _u32(1) + _u32(root_id) + _u32(1) + thm_decl(clean_s1, clean_val)
    goal = goal_body + hashlib.sha256(goal_body).digest()
    return cert, goal


def static_lean_audit(lean_src: str, filename: str) -> dict[str, int | bool]:
    """Check 0 axioms, 0 sorry, 0 admit, 0 unsafe in exported Lean 4."""
    forbidden = []
    for pat_name, pat in [
        ("sorry", r"\bsorry\b"),
        ("admit", r"\badmit\b"),
        ("axiom", r"(?m)^\s*(?:private\s+|noncomputable\s+)?axiom\b"),
        ("unsafe", r"(?m)^\s*unsafe\b"),
    ]:
        if re.search(pat, lean_src):
            forbidden.append(pat_name)
    if forbidden:
        raise AssertionError(f"{filename}: forbidden Lean 4 constructs found: {forbidden}")
    thms = len(re.findall(r"(?m)^(?:private\s+)?theorem\b", lean_src))
    defs = len(re.findall(r"(?m)^(?:private\s+)?def\b", lean_src))
    inds = len(re.findall(r"(?m)^(?:private\s+)?inductive\b", lean_src))
    return {
        "zero_axiom": True,
        "theorems": thms,
        "defs": defs,
        "inductives": inds,
        "bytes": len(lean_src.encode("utf-8")),
    }


def run_node_triangle_and_tamper(
    node_bin: str,
    elab_wasm: pathlib.Path,
    rust_kern: pathlib.Path,
    stage2_wasm: pathlib.Path,
    tamper_probes: list[dict],
) -> dict:
    payload = {
        "elabPath": str(elab_wasm),
        "rustKernelPath": str(rust_kern),
        "stage2Path": str(stage2_wasm),
        "bundlePath": str(WEN_KERNEL_BUNDLE),
        "modules": [
            {"wen": src, "lean": dst, "path": str(HERE / src)} for src, dst in MODULES
        ],
        "tamperProbes": tamper_probes,
    }

    js = r"""
const fs = require("fs");
const cfg = JSON.parse(fs.readFileSync(0, "utf8"));
const { bundle } = require(cfg.bundlePath);
const dec = new TextDecoder("utf-8", { fatal: true });

function invoke(mod, op, buf) {
  const inst = new WebAssembly.Instance(mod, {});
  const e = inst.exports;
  if (e.daoli_reset) e.daoli_reset();
  const ptr = e.daoli_alloc(buf.length) >>> 0;
  new Uint8Array(e.memory.buffer, ptr, buf.length).set(buf);
  const res = BigInt.asUintN(64, e.daoli_invoke(op, ptr, buf.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(e.memory.buffer, outPtr, outLen);
}

function makeWire(cert, goal) {
  const wire = Buffer.alloc(16 + 4 + cert.length + 4 + goal.length);
  wire.writeUInt32LE(cert.length >>> 0, 16);
  cert.copy(wire, 20);
  wire.writeUInt32LE(goal.length >>> 0, 20 + cert.length);
  goal.copy(wire, 24 + cert.length);
  return wire;
}

const elabMod = new WebAssembly.Module(fs.readFileSync(cfg.elabPath));
const rustMod = new WebAssembly.Module(fs.readFileSync(cfg.rustKernelPath));
const stage2Mod = new WebAssembly.Module(fs.readFileSync(cfg.stage2Path));

// Self-host wen-kernel.wasm via wen-stage2.wasm
const wenBytes = invoke(stage2Mod, 1, Buffer.from(bundle(), "utf8"));
if (!WebAssembly.validate(wenBytes)) {
  throw new Error("Self-hosted wen-kernel.wasm failed WebAssembly.validate");
}
const wenMod = new WebAssembly.Module(wenBytes);
const wenImports = WebAssembly.Module.imports(wenMod);
if (wenImports.length !== 0) {
  throw new Error("wen-kernel.wasm must have 0 WASM imports, got " + wenImports.length);
}

const moduleResults = [];
const artifacts = {};

for (const m of cfg.modules) {
  const src = fs.readFileSync(m.path, "utf8");
  const elabOut = JSON.parse(dec.decode(invoke(elabMod, 1, Buffer.from(JSON.stringify({ source: src }), "utf8"))));
  if (!elabOut.ok) {
    throw new Error(`Elaboration failed for ${m.wen}: ${elabOut.error || elabOut.detail}`);
  }
  if (elabOut.goal_origin !== "daoli-goal") {
    throw new Error(`${m.wen}: expected goal_origin === "daoli-goal", got ${elabOut.goal_origin}`);
  }
  const cert = Buffer.from(elabOut.dcert);
  const goal = Buffer.from(elabOut.goal_dcert);
  const wire = makeWire(cert, goal);

  const r1 = JSON.parse(dec.decode(invoke(rustMod, 1, wire)));
  const w1 = JSON.parse(dec.decode(invoke(wenMod, 1, wire)));
  if (!r1.ok || r1.stratum !== "S1") {
    throw new Error(`${m.wen}: Rust kernel op1 failed or non-S1: ${JSON.stringify(r1)}`);
  }
  if (!w1.ok || w1.stratum !== "S1") {
    throw new Error(`${m.wen}: Wen kernel op1 failed or non-S1: ${JSON.stringify(w1)}`);
  }
  if (r1.steps !== w1.steps || r1.sha256 !== w1.sha256 || r1.root_id !== w1.root_id) {
    throw new Error(`${m.wen}: Rust vs Wen op1 mismatch: r1=${JSON.stringify(r1)} w1=${JSON.stringify(w1)}`);
  }

  const r2 = JSON.parse(dec.decode(invoke(rustMod, 2, cert)));
  const w2 = JSON.parse(dec.decode(invoke(wenMod, 2, cert)));
  if (!r2.ok || !w2.ok || r2.lean4 !== w2.lean4) {
    throw new Error(`${m.wen}: op2 Lean 4 export mismatch or failure`);
  }

  artifacts[m.wen] = { cert, goal };
  moduleResults.push({
    wen: m.wen,
    lean: m.lean,
    root_name: elabOut.root_name,
    goal_origin: elabOut.goal_origin,
    dcert_bytes: cert.length,
    goal_bytes: goal.length,
    sha256: r1.sha256,
    stratum: r1.stratum,
    steps: r1.steps,
    lean4: r2.lean4,
    op2_agree: true,
  });
}

// Negative tamper controls on BOTH kernels
const tamperResults = [];

// 1) Swapped goal: 层次代数 cert against 污点不干涉 goal
{
  const wire = makeWire(artifacts["层次代数.wen"].cert, artifacts["污点不干涉.wen"].goal);
  const rr = JSON.parse(dec.decode(invoke(rustMod, 1, wire)));
  const wr = JSON.parse(dec.decode(invoke(wenMod, 1, wire)));
  if (rr.ok || wr.ok) throw new Error("Swapped goal tamper was NOT rejected!");
  tamperResults.push({
    name: "swapped_goal",
    rust_ok: rr.ok, rust_code: rr.code || rr.error,
    wen_ok: wr.ok, wen_code: wr.code || wr.error,
  });
}

// 2) Bad checksum: flip byte near tail of DCERT
{
  const badCert = Buffer.from(artifacts["层次代数.wen"].cert);
  badCert[badCert.length - 40] ^= 0xff;
  const wire = makeWire(badCert, artifacts["层次代数.wen"].goal);
  const rr = JSON.parse(dec.decode(invoke(rustMod, 1, wire)));
  const wr = JSON.parse(dec.decode(invoke(wenMod, 1, wire)));
  if (rr.ok || wr.ok) throw new Error("Bad checksum tamper was NOT rejected!");
  tamperResults.push({
    name: "bad_checksum",
    rust_ok: rr.ok, rust_code: rr.code || rr.error,
    wen_ok: wr.ok, wen_code: wr.code || wr.error,
  });
}

// 3-5) Synthetic FW2 taint-injection probes (S2 offer, S3 offer, U taint)
for (const probe of cfg.tamperProbes) {
  const cert = Buffer.from(probe.cert_hex, "hex");
  const goal = Buffer.from(probe.goal_hex, "hex");
  const wire = makeWire(cert, goal);
  const rr = JSON.parse(dec.decode(invoke(rustMod, 1, wire)));
  const wr = JSON.parse(dec.decode(invoke(wenMod, 1, wire)));
  if (rr.ok || wr.ok) {
    throw new Error(`Tamper probe ${probe.name} was NOT rejected! rr=${JSON.stringify(rr)} wr=${JSON.stringify(wr)}`);
  }
  tamperResults.push({
    name: probe.name,
    rust_ok: rr.ok, rust_code: rr.code || rr.error,
    wen_ok: wr.ok, wen_code: wr.code || wr.error,
  });
}

process.stdout.write(JSON.stringify({
  wen_kernel_bytes: wenBytes.length,
  wen_kernel_sha256: require("crypto").createHash("sha256").update(wenBytes).digest("hex"),
  wen_imports: wenImports.length,
  modules: moduleResults,
  tamper_controls: tamperResults,
}));
"""

    cp = subprocess.run(
        [node_bin, "--no-maglev", "-e", js],
        input=json.dumps(payload),
        capture_output=True,
        text=True,
        check=False,
    )
    if cp.returncode != 0:
        raise RuntimeError(f"Node triangle runner failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")
    return json.loads(cp.stdout)


def run_live_lean_replay(exported_files: list[tuple[pathlib.Path, str]]) -> None:
    """Replay all exported WenMetaExport/*.lean files via live `lean -DwarningAsError=true` (BO10 slot)."""
    pinned = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    lean_bin = str(pinned) if pinned.is_file() else shutil.which("lean")
    if not lean_bin:
        raise FileNotFoundError("Live Lean mode requested, but `lean` binary not found in PATH")
    for path, _root_name in exported_files:
        cp = subprocess.run(
            [lean_bin, "-DwarningAsError=true", str(path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if cp.returncode != 0:
            raise RuntimeError(f"Lean replay failed for {path.name}:\n{cp.stdout}\n{cp.stderr}")
        if "depends on axioms:" in cp.stdout or "sorryAx" in cp.stdout:
            raise AssertionError(f"Unexpected axiom in {path.name}: {cp.stdout}")
        print(f"  [lean] {path.name}: 0 axioms, 0 warnings")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Milestone M4 (Wall-4 Stratified Self-Verification)")
    parser.add_argument("--no-lean", action="store_true", help="Skip live `lean` replay (EXACT_LEAN=0 mode)")
    args = parser.parse_args()

    elab_wasm, rust_kern, stage2_wasm = resolve_artifacts()
    node_bin = find_node()

    # Build FW2 taint-injection & non-canonical codec tamper probes (checksum-valid DCERTs)
    s2_cert, s2_goal = build_synthetic_dcert(decl_eff=_taint(1), lam_dom_eff=_taint(2, offers=[777]))
    s3_cert, s3_goal = build_synthetic_dcert(decl_eff=_taint(1), lam_dom_eff=_taint(3, offers=[888]))
    u_cert, u_goal = build_synthetic_dcert(decl_eff=_taint(4), lam_dom_eff=_taint(4))
    nc_cert, nc_goal = build_synthetic_dcert(decl_eff=_taint(1), lam_dom_eff=_taint(2, offers=[9, 5]))
    tamper_probes = [
        {"name": "injected_fw2_s2_offer", "cert_hex": s2_cert.hex(), "goal_hex": s2_goal.hex()},
        {"name": "injected_fw2_s3_offer", "cert_hex": s3_cert.hex(), "goal_hex": s3_goal.hex()},
        {"name": "injected_fw2_u_taint", "cert_hex": u_cert.hex(), "goal_hex": u_goal.hex()},
        {"name": "non_canonical_taint_set", "cert_hex": nc_cert.hex(), "goal_hex": nc_goal.hex()},
    ]

    result = run_node_triangle_and_tamper(node_bin, elab_wasm, rust_kern, stage2_wasm, tamper_probes)

    EXPORT_DIR.mkdir(parents=True, exist_ok=True)
    exported_for_lean: list[tuple[pathlib.Path, str]] = []

    print(
        f"[M4] Frozen Rust kernel SHA-256={FROZEN_KERNEL_SHA256[:16]}... ({FROZEN_KERNEL_SIZE} B) | "
        f"Self-hosted wen-kernel.wasm={result['wen_kernel_sha256'][:16]}... "
        f"({result['wen_kernel_bytes']} B, imports={result['wen_imports']})"
    )

    total_theorems = 0
    for mod in result["modules"]:
        lean_path = EXPORT_DIR / mod["lean"]
        lean_src = mod["lean4"]
        lean_path.write_text(lean_src, encoding="utf-8")
        audit = static_lean_audit(lean_src, mod["lean"])
        total_theorems += int(audit["theorems"])
        exported_for_lean.append((lean_path, mod["root_name"]))
        print(
            f"  [PASS] {mod['wen']} -> {mod['lean']} | origin={mod['goal_origin']} | "
            f"root={mod['root_name']} | stratum={mod['stratum']} | steps={mod['steps']} | "
            f"dcert={mod['dcert_bytes']}B | goal={mod['goal_bytes']}B | "
            f"lean4={audit['bytes']}B (op2_agree={mod['op2_agree']}, thms={audit['theorems']}, 0-axiom)"
        )

    print("[M4] Negative Tamper Controls (BOTH kernels reject):")
    for t in result["tamper_controls"]:
        print(
            f"  [REJECTED] {t['name']}: rust=({t['rust_ok']}, {t['rust_code']}) | "
            f"wen=({t['wen_ok']}, {t['wen_code']})"
        )

    skip_lean = args.no_lean or os.environ.get("EXACT_LEAN") == "0"
    if skip_lean:
        print(f"[M4] --no-lean / EXACT_LEAN=0 active: static 0-axiom/0-sorry audit passed across {len(exported_for_lean)} exports (total exported Lean theorems={total_theorems}).")
    else:
        run_live_lean_replay(exported_for_lean)

    print("[M4] ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
