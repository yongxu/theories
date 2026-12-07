#!/usr/bin/env python3
"""End-to-end verification for Milestone M2a (Wen reproduction + frozen DCERT + Lean iff bridge).

Usage:
  LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2a.py [--no-lean]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys


FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
LEAN_EQ_DIR = REPO_ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean" / "wen-equivalence"
BECOMING_DIR = REPO_ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean" / "becoming" / "Becoming"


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


def find_node23() -> str:
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.exists(pinned):
        return pinned
    found = shutil.which("node")
    if not found:
        raise FileNotFoundError("node executable not found")
    return found


def resolve_wasm_paths() -> tuple[pathlib.Path, pathlib.Path]:
    main_root = resolve_main_repo_root()
    elab_rel = pathlib.Path("daoli-wasm/target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm")
    kern_rel = pathlib.Path("daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm")

    elab = REPO_ROOT / elab_rel
    if not elab.is_file():
        elab = main_root / elab_rel
    kern = main_root / kern_rel
    if not kern.is_file():
        kern = REPO_ROOT / kern_rel

    if not elab.is_file():
        raise FileNotFoundError(f"Missing daoli_elab_wasm.wasm at {elab}")
    if not kern.is_file():
        raise FileNotFoundError(f"Missing daoli_kernel_wasm.wasm at {kern}")

    sha = hashlib.sha256(kern.read_bytes()).hexdigest()
    if sha != FROZEN_KERNEL_SHA256:
        raise AssertionError(
            f"Frozen daoli_kernel_wasm.wasm SHA-256 mismatch! expected {FROZEN_KERNEL_SHA256}, got {sha}"
        )
    return elab, kern


def text_metrics(path: pathlib.Path, *, is_lean: bool) -> dict[str, int]:
    txt = path.read_text(encoding="utf-8")
    lines = txt.splitlines()
    code = re.sub(r"/-.*?-/", "", txt, flags=re.S) if is_lean else re.sub(r"/\*.*?\*/", "", txt, flags=re.S)
    code_lines: list[str] = []
    for line in code.splitlines():
        s = line.strip()
        if not s:
            continue
        if is_lean and s.startswith("--"):
            continue
        if (not is_lean) and s.startswith("//"):
            continue
        code_lines.append(s)
    code_txt = "\n".join(code_lines)
    tok_re = re.compile(r"[\w\u4e00-\u9fff]+|[^\s\w\u4e00-\u9fff]")
    return {
        "total_loc": len(lines),
        "code_loc": len(code_lines),
        "total_bytes": len(txt.encode("utf-8")),
        "code_bytes": len(code_txt.encode("utf-8")),
        "total_tokens": len(tok_re.findall(txt)),
        "code_tokens": len(tok_re.findall(code_txt)),
    }


def run_wasm_pipeline(
    node_bin: str,
    elab_wasm: pathlib.Path,
    kernel_wasm: pathlib.Path,
    wen_path: pathlib.Path,
    export_path: pathlib.Path,
    *,
    write_export: bool,
) -> dict:
    js = r"""
const fs = require("fs");
const [elabPath, kernelPath, wenPath] = process.argv.slice(1);
const dec = new TextDecoder("utf-8", { fatal: true });
function invokeRaw(inst, op, input) {
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, "utf8");
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n), outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}
function u32le(n) { const b = Buffer.alloc(4); b.writeUInt32LE(n >>> 0); return b; }
const elab = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(elabPath))).exports;
const kernel = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(kernelPath))).exports;
const src = fs.readFileSync(wenPath, "utf8");
const er = JSON.parse(dec.decode(invokeRaw(elab, 1, JSON.stringify({
  source: src, verify_dcert: true, export_lean4: false
}))));
if (!er.ok) { console.log(JSON.stringify({ ok: false, stage: "elab", error: er })); process.exit(1); }
const cert = Buffer.from(er.dcert), goal = Buffer.from(er.goal_dcert);
const frame = Buffer.concat([Buffer.alloc(16), u32le(cert.length), cert, u32le(goal.length), goal]);
const k1 = JSON.parse(dec.decode(invokeRaw(kernel, 1, frame)));
const k2 = JSON.parse(dec.decode(invokeRaw(kernel, 2, cert)));
console.log(JSON.stringify({
  ok: true,
  goal_origin: er.goal_origin,
  dcert_bytes: cert.length,
  goal_dcert_bytes: goal.length,
  kernel_op1: k1,
  kernel_op2_ok: k2.ok,
  lean4: k2.lean4,
}));
"""
    cp = subprocess.run(
        [node_bin, "--no-maglev", "-e", js, str(elab_wasm), str(kernel_wasm), str(wen_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    res = json.loads(cp.stdout)
    assert res["ok"], f"{wen_path.name}: elab failed"
    assert res["goal_origin"] == "daoli-goal", f"{wen_path.name}: bad goal_origin={res['goal_origin']}"
    assert res["kernel_op1"]["ok"] is True, f"{wen_path.name}: frozen op 1 failed: {res['kernel_op1']}"
    assert res["kernel_op1"]["stratum"] == "S1", f"{wen_path.name}: expected S1 stratum"
    assert res["kernel_op2_ok"] is True, f"{wen_path.name}: frozen op 2 failed"

    lean4 = res.pop("lean4")
    assert "#print axioms " in lean4, f"{wen_path.name}: exported Lean missing #print axioms"
    assert not re.search(r"\bsorry\b", lean4), f"{wen_path.name}: exported Lean contains sorry"
    assert not re.search(r"(?m)^\s*axiom\b", lean4), f"{wen_path.name}: exported Lean contains axiom"

    if write_export:
        export_path.parent.mkdir(parents=True, exist_ok=True)
        export_path.write_text(lean4, encoding="utf-8")
    else:
        assert export_path.is_file(), f"Missing exported Lean file: {export_path}"
        on_disk = export_path.read_text(encoding="utf-8")
        assert on_disk == lean4, f"{export_path} does not match deterministic frozen op 2 output"

    res["lean_export_bytes"] = len(lean4.encode("utf-8"))
    res["lean_exported_theorems"] = len(re.findall(r"(?m)^theorem\s+", lean4))
    return res


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Milestone M2a end-to-end")
    parser.add_argument("--no-lean", action="store_true", help="Skip lean compiler invocation (EXACT_LEAN=0 hold)")
    parser.add_argument("--write-exports", action="store_true", help="Write WenExport/*.lean from frozen op 2")
    args = parser.parse_args()
    skip_lean = args.no_lean or os.environ.get("EXACT_LEAN") == "0"

    node_bin = find_node23()
    elab_wasm, kernel_wasm = resolve_wasm_paths()
    print(f"[KERNEL FROZEN SHA-256 OK] {FROZEN_KERNEL_SHA256}")

    specs = [
        (
            "FinitePrefixFirewall",
            BECOMING_DIR / "FinitePrefixFirewall.lean",
            HERE / "验界.wen",
            LEAN_EQ_DIR / "WenExport" / "FirewallExport.lean",
            6,
            6,
        ),
        (
            "Becoming.Kernel.Modal",
            BECOMING_DIR / "Kernel" / "Modal.lean",
            HERE / "观盲.wen",
            LEAN_EQ_DIR / "WenExport" / "ModalExport.lean",
            48,
            67,
        ),
    ]

    for label, lean_src, wen_src, export_lean, thm_wen, thm_lean in specs:
        wres = run_wasm_pipeline(node_bin, elab_wasm, kernel_wasm, wen_src, export_lean, write_export=args.write_exports)
        lm = text_metrics(lean_src, is_lean=True)
        wm = text_metrics(wen_src, is_lean=False)
        print(f"\n=== {label} ({wen_src.name}) ===")
        print(f"  theorems: {thm_wen}/{thm_lean} (exported incl. bundle: {wres['lean_exported_theorems']})")
        print(f"  goal_origin: {wres['goal_origin']} | dcert: {wres['dcert_bytes']} B | goal_dcert: {wres['goal_dcert_bytes']} B")
        print(f"  frozen op1: steps={wres['kernel_op1']['steps']} arena={wres['kernel_op1']['arena_used']} B sha256={wres['kernel_op1']['sha256']}")
        print(f"  Lean export: {wres['lean_export_bytes']} B -> {export_lean.relative_to(REPO_ROOT)}")
        print(
            f"  LOC: total {lm['total_loc']} -> {wm['total_loc']} ({lm['total_loc']/wm['total_loc']:.2f}x) | "
            f"code {lm['code_loc']} -> {wm['code_loc']} ({lm['code_loc']/wm['code_loc']:.2f}x)"
        )
        print(
            f"  UTF-8 bytes: total {lm['total_bytes']} -> {wm['total_bytes']} ({lm['total_bytes']/wm['total_bytes']:.2f}x) | "
            f"code {lm['code_bytes']} -> {wm['code_bytes']} ({lm['code_bytes']/wm['code_bytes']:.2f}x)"
        )
        print(
            f"  Tokens: total {lm['total_tokens']} -> {wm['total_tokens']} ({lm['total_tokens']/wm['total_tokens']:.2f}x) | "
            f"code {lm['code_tokens']} -> {wm['code_tokens']} ({lm['code_tokens']/wm['code_tokens']:.2f}x)"
        )

    eq_cmd = [sys.executable, "-B", "-O", str(LEAN_EQ_DIR / "check_wen_equivalence.py")]
    if skip_lean:
        eq_cmd.append("--no-lean")
    print()
    subprocess.run(eq_cmd, cwd=REPO_ROOT, check=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
