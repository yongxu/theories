#!/usr/bin/env python3
"""WEN8 Wave 1C verifier for P4 Open-Growth (SeamLoop) + B0 surface mapping.

Supports `--no-lean` or `EXACT_LEAN=0` (dual-kernel WASM parity + static zero-axiom
equivalence audit + B0 lexer/parser zero-collision audit) and live Lean mode.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

FROZEN_KERNEL_SIZE = 178251
FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
MAX_BUDGET_ALLOC_BYTES = 16777216

SPINE_THEOREMS = [
    "agree_refutes_factorizing_cert",
    "fiberSplit_via_agree_bus",
    "premiseMonitor_via_agree_bus",
    "no_green_light_from_agreement",
    "steps_append_last",
    "list_map_append",
    "tracePrefix_succ",
    "stepViolationMonitor_sound",
    "monitorControlledOrbit_before_refute",
    "monitorControlledOrbit_post_safe",
    "monitorControlledOrbit_switched_persists",
    "recognition_backedge_early_saves_vs_late_collapses",
    "facade_collapse_witness",
]

DAOLI_WASM = Path(__file__).resolve().parents[1]

OWNED_FILES = [
    "wen-ideal/IDEAL-WEN-ARCHITECTURE.zh.md",
    "wen-ideal/b0_surface_mapping.json",
    "wen-ideal/open_growth_probe.wen",
    "wen-ideal/verify_open_growth.py",
    "wen-equivalence/WenIdealExport/OpenGrowthSeamLoopExport.lean",
    "wen-equivalence/WenIdealEquiv/OpenGrowthSeamLoopEquiv.lean",
]


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def resolve_roots() -> tuple[Path, Path]:
    work_root = Path(__file__).resolve().parents[2]
    common_raw = subprocess.check_output(
        ["git", "rev-parse", "--git-common-dir"], cwd=work_root, text=True
    ).strip()
    common_path = Path(common_raw)
    if not common_path.is_absolute():
        common_path = (work_root / common_path).resolve()
    else:
        common_path = common_path.resolve()
    common_root = common_path.parent
    return work_root, common_root


def find_wasm(work_root: Path, common_root: Path, rel: str, dist_name: str | None = None) -> Path:
    rel_inside = rel.removeprefix("daoli-wasm/")
    cands = [DAOLI_WASM / rel_inside]
    if dist_name:
        cands.append(DAOLI_WASM / "web/dist" / dist_name)
    for base in (work_root, common_root):
        for root_dir in ("wen", "daoli-wasm"):
            cands.append(base / root_dir / rel_inside)
            if dist_name:
                cands.append(base / root_dir / "web/dist" / dist_name)
    for cand in cands:
        if cand.is_file():
            return cand
    fail(f"missing wasm artifact: {rel}")
    return DAOLI_WASM / rel_inside


def verify_dual_kernels(work_root: Path, common_root: Path) -> dict:
    elab_wasm = find_wasm(
        work_root,
        common_root,
        "target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm",
        "daoli_elab_wasm.wasm",
    )
    frozen_wasm = find_wasm(
        work_root,
        common_root,
        "target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm",
        "daoli_kernel_wasm.wasm",
    )
    stage2_wasm = find_wasm(work_root, common_root, "target/phase4b/wen-stage2.wasm", "wen-stage2.wasm")

    frozen_bytes = frozen_wasm.read_bytes()
    frozen_sha = hashlib.sha256(frozen_bytes).hexdigest()
    if len(frozen_bytes) != FROZEN_KERNEL_SIZE:
        fail(f"frozen kernel size mismatch: {len(frozen_bytes)} != {FROZEN_KERNEL_SIZE}")
    if frozen_sha != FROZEN_KERNEL_SHA256:
        fail(f"frozen kernel sha256 mismatch: {frozen_sha} != {FROZEN_KERNEL_SHA256}")

    node_script = r"""
const fs = require("fs");
const crypto = require("crypto");
const [elabPath, frozenPath, stage2Path, bundlePath, probePath, exportPath] = process.argv.slice(1);

function instantiate(bytes) {
  const mod = new WebAssembly.Module(bytes);
  const inst = new WebAssembly.Instance(mod, {});
  return { mod, inst, mem: inst.exports.memory };
}

function invokeUtf8(w, op, buf) {
  const ptr = w.inst.exports.daoli_alloc(buf.length);
  new Uint8Array(w.mem.buffer, ptr, buf.length).set(buf);
  const res = w.inst.exports.daoli_invoke(op, ptr, buf.length);
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(w.mem.buffer, outPtr, outLen)).toString("utf8");
}

const elabW = instantiate(fs.readFileSync(elabPath));
const src = fs.readFileSync(probePath);
const elab = JSON.parse(invokeUtf8(elabW, 1, src));
if (!elab.ok) {
  console.error("ELAB FAILED:", elab);
  process.exit(2);
}

const { bundle } = require(bundlePath);
const stage2W = instantiate(fs.readFileSync(stage2Path));
const bundled = Buffer.from(bundle(), "utf8");
const compPtr = stage2W.inst.exports.daoli_alloc(bundled.length);
new Uint8Array(stage2W.mem.buffer, compPtr, bundled.length).set(bundled);
const compRes = stage2W.inst.exports.daoli_invoke(1, compPtr, bundled.length);
const kPtr = Number(compRes >> 32n);
const kLen = Number(compRes & 0xffffffffn);
const selfBytes = Buffer.from(new Uint8Array(stage2W.mem.buffer, kPtr, kLen));
const selfSha = crypto.createHash("sha256").update(selfBytes).digest("hex");
const selfW = instantiate(selfBytes);
const selfImports = WebAssembly.Module.imports(selfW.mod).length;

const dcert = Buffer.from(elab.dcert);
const goal = Buffer.from(elab.goal_dcert);
const payload = Buffer.alloc(16 + 4 + dcert.length + 4 + goal.length);
payload.writeUInt32LE(200000, 0);
payload.writeUInt32LE(4096, 4);
payload.writeUInt32LE(2000000, 8);
payload.writeUInt32LE(1024, 12);
payload.writeUInt32LE(dcert.length, 16);
dcert.copy(payload, 20);
payload.writeUInt32LE(goal.length, 20 + dcert.length);
goal.copy(payload, 24 + dcert.length);

const frozenW = instantiate(fs.readFileSync(frozenPath));
const fOp1 = JSON.parse(invokeUtf8(frozenW, 1, payload));
const sOp1 = JSON.parse(invokeUtf8(selfW, 1, payload));
const fOp2 = JSON.parse(invokeUtf8(frozenW, 2, dcert));
const sOp2 = JSON.parse(invokeUtf8(selfW, 2, dcert));

const bMaxAlloc = 32 * 1024 * 1024;
const payload5 = Buffer.alloc(20 + 4 + dcert.length + 4 + goal.length);
payload5.writeUInt32LE(500000, 0);
payload5.writeUInt32LE(8192, 4);
payload5.writeUInt32LE(5000000, 8);
payload5.writeUInt32LE(256, 12);
payload5.writeUInt32LE(bMaxAlloc, 16);
payload5.writeUInt32LE(dcert.length, 20);
dcert.copy(payload5, 24);
payload5.writeUInt32LE(goal.length, 24 + dcert.length);
goal.copy(payload5, 28 + dcert.length);

const payload6 = Buffer.alloc(20 + 4 + dcert.length);
payload6.writeUInt32LE(500000, 0);
payload6.writeUInt32LE(8192, 4);
payload6.writeUInt32LE(5000000, 8);
payload6.writeUInt32LE(256, 12);
payload6.writeUInt32LE(bMaxAlloc, 16);
payload6.writeUInt32LE(dcert.length, 20);
dcert.copy(payload6, 24);

frozenW.inst.exports.daoli_reset();
selfW.inst.exports.daoli_reset();
const fOp5 = JSON.parse(invokeUtf8(frozenW, 5, payload5));
const sOp5 = JSON.parse(invokeUtf8(selfW, 5, payload5));
frozenW.inst.exports.daoli_reset();
selfW.inst.exports.daoli_reset();
const fOp6 = JSON.parse(invokeUtf8(frozenW, 6, payload6));
const sOp6 = JSON.parse(invokeUtf8(selfW, 6, payload6));
const savedExport = fs.readFileSync(exportPath, "utf8");

console.log(JSON.stringify({
  elab: {
    ok: elab.ok,
    goal_origin: elab.goal_origin,
    steps: elab.steps,
    root_id: elab.root_id,
    root_name: elab.root_name,
    dcert_bytes: dcert.length,
    goal_bytes: goal.length,
  },
  selfhost: {
    bytes: selfBytes.length,
    sha256: selfSha,
    imports: selfImports,
  },
  frozen_op1: fOp1,
  selfhost_op1: sOp1,
  op5_frozen_ok: Boolean(fOp5.ok),
  op5_selfhost_ok: Boolean(sOp5.ok),
  op5_root_sha_match: fOp5.ok && sOp5.ok && fOp5.root_id === fOp1.root_id && fOp5.sha256 === sOp5.sha256,
  op2_frozen_ok: Boolean(fOp2.ok),
  op2_selfhost_ok: Boolean(sOp2.ok),
  op2_byte_identical: fOp2.lean4 === sOp2.lean4,
  op6_byte_identical: Boolean(fOp6.ok) && Boolean(sOp6.ok) && fOp6.lean4 === sOp6.lean4 && fOp6.lean4 === fOp2.lean4,
  op2_matches_saved: fOp2.lean4 === savedExport,
  op2_bytes: fOp2.lean4 ? fOp2.lean4.length : 0,
  op2_sha256_match: fOp2.sha256 === sOp2.sha256,
}));
"""
    bundle_js = DAOLI_WASM / "wen-kernel/bundle.mjs"
    probe_wen = DAOLI_WASM / "wen-ideal/open_growth_probe.wen"
    export_lean = DAOLI_WASM / "wen-equivalence/WenIdealExport/OpenGrowthSeamLoopExport.lean"

    out = subprocess.check_output(
        [
            "node",
            "-e",
            node_script,
            str(elab_wasm),
            str(frozen_wasm),
            str(stage2_wasm),
            str(bundle_js),
            str(probe_wen),
            str(export_lean),
        ],
        cwd=work_root,
        text=True,
    )
    info = json.loads(out)

    if info["elab"]["goal_origin"] != "daoli-goal":
        fail(f"goal_origin mismatch: {info['elab']['goal_origin']}")
    if info["elab"]["root_name"] != "SeamLoop_spine_all":
        fail(f"unexpected root_name: {info['elab']['root_name']}")
    if info["selfhost"]["imports"] != 0:
        fail(f"self-hosted wen-kernel has imports: {info['selfhost']['imports']}")

    f1 = info["frozen_op1"]
    s1 = info["selfhost_op1"]
    if not f1.get("ok") or not s1.get("ok"):
        fail(f"op 1 failed: frozen={f1}, selfhost={s1}")
    if f1.get("stratum") != "S1" or s1.get("stratum") != "S1":
        fail(f"stratum mismatch: {f1.get('stratum')} vs {s1.get('stratum')}")
    if f1.get("root_id") != s1.get("root_id") or f1.get("sha256") != s1.get("sha256"):
        fail(f"root/sha mismatch between kernels: {f1} vs {s1}")
    if f1.get("steps") != s1.get("steps"):
        fail(f"step count mismatch: {f1.get('steps')} vs {s1.get('steps')}")
    if int(f1.get("alloc_bytes", 0)) > MAX_BUDGET_ALLOC_BYTES:
        fail(f"frozen alloc_bytes exceeded 16 MiB budget: {f1.get('alloc_bytes')}")
    if not (info["op2_frozen_ok"] and info["op2_selfhost_ok"] and info["op2_byte_identical"]):
        fail(f"op 2 export mismatch: {info}")
    if not (info["op5_frozen_ok"] and info["op5_selfhost_ok"] and info["op5_root_sha_match"]):
        fail(f"op 5 budgeted parity failed: {info}")
    if not info["op6_byte_identical"]:
        fail(f"op 6 budgeted export mismatch: {info}")
    if not info["op2_matches_saved"]:
        fail("OpenGrowthSeamLoopExport.lean is out of sync with live op 2 export")

    return info


def audit_equiv_static(work_root: Path) -> None:
    equiv_path = DAOLI_WASM / "wen-equivalence/WenIdealEquiv/OpenGrowthSeamLoopEquiv.lean"
    export_path = DAOLI_WASM / "wen-equivalence/WenIdealExport/OpenGrowthSeamLoopExport.lean"
    text = equiv_path.read_text(encoding="utf-8")
    export_text = export_path.read_text(encoding="utf-8")

    if "set_option autoImplicit false" not in text:
        fail("OpenGrowthSeamLoopEquiv.lean missing `set_option autoImplicit false`")

    forbidden_tokens = [
        "axiom ",
        "sorry",
        "propext",
        "funext",
        "Classical.choice",
        "Quot.sound",
        "Mathlib",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
    ]
    for tok in forbidden_tokens:
        if re.search(r"\b" + re.escape(tok.strip()) + r"\b", text):
            fail(f"forbidden axiom/tactic token `{tok.strip()}` in OpenGrowthSeamLoopEquiv.lean")

    if re.search(r"\b(simp|simpa|omega|aesop|decide)\b", text):
        fail("forbidden automation tactic (`simp`/`simpa`/`omega`/`aesop`/`decide`) in OpenGrowthSeamLoopEquiv.lean")

    for name in SPINE_THEOREMS:
        if f"theorem {name}" not in export_text:
            fail(f"exported theorem missing in OpenGrowthSeamLoopExport.lean: {name}")
        for suffix in ("_wen_stmt", "_becoming_stmt", "_wen_witness", "_becoming_witness", "_equiv"):
            sym = f"{name}{suffix}"
            if sym not in text:
                fail(f"missing equivalence symbol `{sym}` in OpenGrowthSeamLoopEquiv.lean")
        for kind in ("_wen_witness", "_becoming_witness", "_equiv"):
            pa = f"#print axioms {name}{kind}"
            if pa not in text:
                fail(f"missing `{pa}` in OpenGrowthSeamLoopEquiv.lean")

        # Extract `_equiv` block and enforce zero cross-citations to witnesses or raw exported/source theorems
        m = re.search(
            rf"theorem {re.escape(name)}_equiv\s*:.*?(?=\n(?:-- =+|def |theorem |#print axioms|end ))",
            text,
            flags=re.DOTALL,
        )
        if not m:
            fail(f"could not locate `{name}_equiv` body")
        body = m.group(0)
        if "_wen_witness" in body or "_becoming_witness" in body:
            fail(f"cross-citation to witness inside `{name}_equiv`")
        if re.search(rf"DaoliKernelExport\.{re.escape(name)}\b", body):
            fail(f"cross-citation to `DaoliKernelExport.{name}` inside `{name}_equiv`")
        if re.search(rf"Becoming\.[A-Za-z0-9_]+\.{re.escape(name)}\b", body):
            fail(f"cross-citation to `Becoming.*.{name}` inside `{name}_equiv`")


def audit_b0_mapping(work_root: Path) -> dict:
    daoli_wasm_root = Path(__file__).resolve().parents[1]
    basis_path = next(
        (p for p in (
            work_root / "docs/drafts/2026-12-08-wen-finite-basis/basis_table.json",
            work_root / "drafts/2026-12-08-wen-finite-basis/basis_table.json",
        ) if p.is_file()),
        work_root / "drafts/2026-12-08-wen-finite-basis/basis_table.json",
    )
    mapping_path = daoli_wasm_root / "wen-ideal/b0_surface_mapping.json"
    surf_path = next(
        (p for p in (
            daoli_wasm_root / "spec/surface_keywords.json",
            work_root / "wen/spec/surface_keywords.json",
            work_root / "spec/surface_keywords.json",
        ) if p.is_file()),
        work_root / "spec/surface_keywords.json",
    )
    lex_path = daoli_wasm_root / "crates/daoli-goal/src/lex.rs"

    basis = json.loads(basis_path.read_text(encoding="utf-8"))
    mapping = json.loads(mapping_path.read_text(encoding="utf-8"))
    surf = json.loads(surf_path.read_text(encoding="utf-8"))
    lex_src = lex_path.read_text(encoding="utf-8")

    basis_prims = {p["id"]: p for p in basis["primitives"]}
    map_prims = {p["id"]: p for p in mapping["primitives"]}
    if len(basis_prims) != 34 or len(map_prims) != 34:
        fail(f"expected 34 primitives, got basis={len(basis_prims)} mapping={len(map_prims)}")
    if set(basis_prims.keys()) != set(map_prims.keys()):
        fail("B0 primitive ID mismatch between basis_table.json and b0_surface_mapping.json")

    reserved_tactics = {"入", "施", "拆", "立", "推", "反", "引", "用", "证", "改写", "重写", "自反", "得", "链", "算"}
    elab_kw_spellings: dict[str, list[str]] = {}
    for entry in surf["elab_keywords"]:
        for sp in entry["spellings"]:
            elab_kw_spellings.setdefault(sp, []).append(entry["kw"])

    for pid, bp in basis_prims.items():
        mp = map_prims[pid]
        if mp["glyph"] != bp["glyph"] or mp["cluster_id"] != bp["cluster_id"]:
            fail(f"metadata mismatch for {pid}")
        g = mp["glyph"]
        if g in reserved_tactics:
            fail(f"B0 glyph {pid} (`{g}`) collides with reserved tactic keyword")
        if re.search(r"(?<![当且仅])当(?![且仅])", mp["daoli_goal_surface"]):
            fail(f"bare `当` found in daoli_goal_surface for {pid}")
        if g in elab_kw_spellings and "role_disjoint" not in mp["reserved_collision_check"] and mp["lexer_class"] not in ("elab_keyword", "split_kw"):
            fail(f"unacknowledged elab keyword overlap for {pid} (`{g}`): {elab_kw_spellings[g]}")

    # Confirm `当且仅当` -> `Sym::Iff` in daoli-goal/src/lex.rs, no bare `当` lexical ban remains, and `之` is not a single-char splitter
    if '("当且仅当", Some(Sym::Iff))' not in lex_src:
        fail("expected `当且仅当` -> Sym::Iff in daoli-goal/src/lex.rs")
    if "unsplit `当` forbidden" in lex_src:
        fail("unexpected legacy lexical ban on `当` in daoli-goal/src/lex.rs")

    states = mapping.get("omission_tri_partition_and_probe", {}).get("states", {})
    for req in ("定", "略", "缺"):
        if req not in states:
            fail(f"missing tri-partition tag `{req}` in b0_surface_mapping.json")
    if mapping.get("omission_tri_partition_and_probe", {}).get("probe", {}).get("glyph") != "探":
        fail("missing `探` probe specification in b0_surface_mapping.json")

    return {"primitives_checked": len(map_prims), "tri_partition_checked": 4}


def audit_no_users_leak(work_root: Path) -> None:
    needle = "/" + "Users/"
    for rel in OWNED_FILES:
        p = DAOLI_WASM / rel
        if not p.is_file():
            fail(f"missing owned file: {rel}")
        raw = p.read_text(encoding="utf-8")
        if needle in raw:
            fail(f"`{needle}` path leak detected in {rel}")


def find_lean() -> str:
    pinned = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if pinned.is_file():
        return str(pinned)
    found = shutil.which("lean")
    if not found:
        fail("lean executable not found")
    return str(found)


def resolve_becoming_olean_dir(work_root: Path, common_root: Path) -> Path:
    rels = [
        Path("formal/becoming/.lake/build/lib/lean"),
        Path("formal/.lake/build/lib/lean"),
        Path("experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"),
    ]
    for rel in rels:
        for base in (work_root, common_root):
            cand = base / rel
            if cand.is_dir():
                return cand
    fail(f"Prebuilt Becoming .olean directory missing under {work_root} or {common_root}")
    return common_root / rels[-1]


def run_live_lean(work_root: Path, common_root: Path) -> None:
    lean_bin = find_lean()
    olean_dir = resolve_becoming_olean_dir(work_root, common_root)
    wen_equiv_dir = Path(__file__).resolve().parents[1] / "wen-equivalence"
    exp_file = wen_equiv_dir / "WenIdealExport/OpenGrowthSeamLoopExport.lean"
    equiv_file = wen_equiv_dir / "WenIdealEquiv/OpenGrowthSeamLoopEquiv.lean"

    with tempfile.TemporaryDirectory(prefix="wen8_open_growth_lean_") as tmp:
        tmp_path = Path(tmp)
        (tmp_path / "WenIdealExport").mkdir(parents=True, exist_ok=True)
        exp_olean = tmp_path / "WenIdealExport/OpenGrowthSeamLoopExport.olean"

        env = dict(os.environ)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_THREADS"] = "1"
        env["LEAN_PATH"] = f"{olean_dir}{os.pathsep}{tmp_path}"

        for cmd, check_axioms in (
            ([lean_bin, "-DwarningAsError=true", "-o", str(exp_olean), str(exp_file)], False),
            ([lean_bin, "-DwarningAsError=true", str(equiv_file)], True),
        ):
            res = subprocess.run(
                cmd,
                cwd=wen_equiv_dir,
                env=env,
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                fail(f"live Lean check failed ({' '.join(cmd)}):\n{res.stdout}\n{res.stderr}")
            for line in res.stdout.splitlines():
                if ("depends on axioms:" in line or "uses axioms:" in line) and "does not depend on any axioms" not in line:
                    fail(f"non-zero axiom dependency reported by Lean: {line}")
            if check_axioms and "does not depend on any axioms" not in res.stdout:
                fail(f"expected 'does not depend on any axioms' in Lean output:\n{res.stdout}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify WEN8 Wave 1C P4 Open-Growth & B0 mapping")
    parser.add_argument("--no-lean", action="store_true", help="Skip live lean/lake invocation (EXACT_LEAN=0)")
    args = parser.parse_args()

    no_lean = args.no_lean or (os.environ.get("EXACT_LEAN", "") == "0")
    work_root, common_root = resolve_roots()

    audit_no_users_leak(work_root)
    b0_info = audit_b0_mapping(work_root)
    audit_equiv_static(work_root)
    kernel_info = verify_dual_kernels(work_root, common_root)

    lean_status = "skipped (EXACT_LEAN=0 / --no-lean)"
    if not no_lean:
        run_live_lean(work_root, common_root)
        lean_status = "passed (0 axioms)"

    summary = {
        "ok": True,
        "lean_mode": lean_status,
        "spine_theorems": len(SPINE_THEOREMS),
        "b0_audit": b0_info,
        "elab": kernel_info["elab"],
        "selfhost": kernel_info["selfhost"],
        "frozen_op1": kernel_info["frozen_op1"],
        "selfhost_op1": kernel_info["selfhost_op1"],
        "op2_byte_identical": kernel_info["op2_byte_identical"],
        "op2_bytes": kernel_info["op2_bytes"],
    }
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
