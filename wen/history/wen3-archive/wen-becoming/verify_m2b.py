#!/usr/bin/env python3
"""End-to-end verification for Milestone M2b (Five-Pillar L0 Kernel Reproduction, Wave 3).

Reproduces (156/156 target theorems, 100% coverage in compress-v2 syntax):
  - Becoming.Kernel.Diagonal (对角.wen, 18/18)
  - Becoming.Kernel.PredicateIteration (迭核.wen, 26/26)
  - Becoming.Kernel.Enriched (合阻.wen, 31/31)
  - Becoming.Kernel.DissipativeOpen (耗散.wen + 耗散下.wen, 32/32 + 1 compat)
  - Becoming.Viability (存核.wen + 存核下.wen, 49/49)

Verifies:
  1. Frozen daoli_kernel_wasm.wasm SHA-256 == 18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9
  2. Self-hosted wen-kernel.wasm compiled from ./daoli-wasm/wen-kernel/bundle.mjs via wen-stage2.wasm (op 1),
     validates with WebAssembly.validate (0 imports).
  3. All .wen modules (including split Part 2 files) elaborate via daoli_elab_wasm.wasm with
     goal_origin === "daoli-goal" and DCERT\x01 header.
  4. Both frozen kernel and self-hosted wen-kernel verify op 1 (identical root_id + sha256, stratum === "S1")
     and export byte-identical Lean 4 (op 2) matching WenExport/*Export.lean.
  5. Pure Init-only static non-vacuity audit on WenEquivalence/*Equiv.lean (0 axioms, 0 sorry, 0 Mathlib,
     0 propext, 0 funext, 0 simp, bad_refs == 0, matching _wen_witness/_becoming_witness/_equiv/#print axioms).
  6. Live Lean compilation (-DwarningAsError=true, 0 axioms) when neither --no-lean nor EXACT_LEAN=0 is set.

Usage:
  EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2b.py --no-lean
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
import tempfile


FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
HERE = pathlib.Path(__file__).resolve().parent
DAOLI_WASM = HERE.parent
REPO_ROOT = DAOLI_WASM.parent
LEAN_EQ_DIR = DAOLI_WASM / "wen-equivalence"
BECOMING_DIR = next(
    (
        p
        for p in (
            REPO_ROOT / "formal" / "becoming" / "Becoming",
            REPO_ROOT / "formal" / "Becoming",
            REPO_ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean" / "becoming" / "Becoming",
        )
        if p.is_dir()
    ),
    REPO_ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean" / "becoming" / "Becoming",
)

SPECS = [
    (
        "Becoming.Kernel.Diagonal",
        BECOMING_DIR / "Kernel" / "Diagonal.lean",
        [HERE / "对角.wen"],
        LEAN_EQ_DIR / "WenExport" / "DiagonalExport.lean",
        LEAN_EQ_DIR / "WenEquivalence" / "DiagonalEquiv.lean",
        18,
        18,
        18,
        ["Becoming.Kernel.Diagonal", "Becoming.Kernel.Modal"],
    ),
    (
        "Becoming.Kernel.PredicateIteration",
        BECOMING_DIR / "Kernel" / "PredicateIteration.lean",
        [HERE / "迭核.wen"],
        LEAN_EQ_DIR / "WenExport" / "PredicateIterationExport.lean",
        LEAN_EQ_DIR / "WenEquivalence" / "PredicateIterationEquiv.lean",
        26,
        26,
        26,
        ["Becoming.Kernel.PredicateIteration"],
    ),
    (
        "Becoming.Kernel.Enriched",
        BECOMING_DIR / "Kernel" / "Enriched.lean",
        [HERE / "合阻.wen"],
        LEAN_EQ_DIR / "WenExport" / "EnrichedExport.lean",
        LEAN_EQ_DIR / "WenEquivalence" / "EnrichedEquiv.lean",
        31,
        31,
        31,
        ["Becoming.Kernel.Enriched"],
    ),
    (
        "Becoming.Kernel.DissipativeOpen",
        BECOMING_DIR / "Kernel" / "DissipativeOpen.lean",
        [HERE / "耗散.wen", HERE / "耗散下.wen"],
        LEAN_EQ_DIR / "WenExport" / "DissipativeOpenExport.lean",
        LEAN_EQ_DIR / "WenEquivalence" / "DissipativeOpenEquiv.lean",
        32,
        33,
        32,
        ["Becoming.Kernel.DissipativeOpen"],
    ),
    (
        "Becoming.Viability",
        BECOMING_DIR / "Viability.lean",
        [HERE / "存核.wen", HERE / "存核下.wen"],
        LEAN_EQ_DIR / "WenExport" / "ViabilityExport.lean",
        LEAN_EQ_DIR / "WenEquivalence" / "ViabilityEquiv.lean",
        49,
        49,
        49,
        ["Becoming.Viability", "Becoming.Viability.Leaves"],
    ),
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


def resolve_wasm_paths() -> tuple[pathlib.Path, pathlib.Path, pathlib.Path]:
    main_root = resolve_main_repo_root()
    specs = [
        (pathlib.Path("target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm"), "daoli_elab_wasm.wasm"),
        (pathlib.Path("target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm"), "daoli_kernel_wasm.wasm"),
        (pathlib.Path("target/phase4b/wen-stage2.wasm"), "wen-stage2.wasm"),
    ]
    resolved: list[pathlib.Path] = []
    for rel, dist_name in specs:
        cands = [DAOLI_WASM / rel, DAOLI_WASM / "web" / "dist" / dist_name]
        for base in (REPO_ROOT, main_root):
            for root_dir in ("wen", "daoli-wasm"):
                cands.append(base / root_dir / rel)
                cands.append(base / root_dir / "web" / "dist" / dist_name)
        cand = next((p for p in cands if p.is_file()), None)
        if cand is None:
            raise FileNotFoundError(f"Missing WASM artifact: {rel}")
        resolved.append(cand)
    sha = hashlib.sha256(resolved[1].read_bytes()).hexdigest()
    if sha != FROZEN_KERNEL_SHA256:
        raise AssertionError(
            f"Frozen kernel SHA-256 mismatch: expected {FROZEN_KERNEL_SHA256}, got {sha}"
        )
    return resolved[0], resolved[1], resolved[2]


def strip_comments(text: str, is_lean: bool) -> str:
    if is_lean:
        text = re.sub(r"/-[\s\S]*?-/", "", text)
        text = re.sub(r"--[^\n]*", "", text)
    else:
        text = re.sub(r"/\*[\s\S]*?\*/", "", text)
        text = re.sub(r"//[^\n]*", "", text)
    return text


def tokenize_count(text: str) -> int:
    # Split identifiers/numbers/CJK characters/punctuation runs cleanly
    tokens = re.findall(r"[A-Za-z0-9_'.]+|[\u4e00-\u9fff]|[(){}\[\].,:;:=<>+\-*/→↔∀∃∧∨¬⊢⊭]+|\S", text)
    return len(tokens)


def text_metrics(paths: pathlib.Path | list[pathlib.Path], is_lean: bool) -> dict[str, int]:
    path_list = paths if isinstance(paths, list) else [paths]
    totals = {
        "total_loc": 0,
        "code_loc": 0,
        "total_bytes": 0,
        "code_bytes": 0,
        "total_tokens": 0,
        "code_tokens": 0,
    }
    for path in path_list:
        raw = path.read_text(encoding="utf-8")
        stripped = strip_comments(raw, is_lean=is_lean)
        code_lines = [ln for ln in stripped.splitlines() if ln.strip()]
        code_text = "\n".join(code_lines)
        totals["total_loc"] += len(raw.splitlines())
        totals["code_loc"] += len(code_lines)
        totals["total_bytes"] += len(raw.encode("utf-8"))
        totals["code_bytes"] += len(code_text.encode("utf-8"))
        totals["total_tokens"] += tokenize_count(raw)
        totals["code_tokens"] += tokenize_count(code_text)
    return totals


def run_dual_kernel_batch(
    node_bin: str,
    elab_wasm: pathlib.Path,
    kernel_wasm: pathlib.Path,
    stage2_wasm: pathlib.Path,
    bundle_mjs: pathlib.Path,
    write_exports: bool,
) -> dict:
    script = r"""
const fs = require("fs");
const crypto = require("crypto");
const { bundle } = require(process.argv[1]);

const elabBytes = fs.readFileSync(process.argv[2]);
const frozenBytes = fs.readFileSync(process.argv[3]);
const stage2Bytes = fs.readFileSync(process.argv[4]);
const specs = JSON.parse(process.argv[5]);
const writeExports = process.argv[6] === "1";

function loadMod(bytes) {
  return new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
}
function invoke(inst, op, payload) {
  const ex = inst.exports;
  if (ex.daoli_reset) ex.daoli_reset();
  const ptr = ex.daoli_alloc(payload.length);
  new Uint8Array(ex.memory.buffer, ptr, payload.length).set(payload);
  const packed = ex.daoli_invoke(op, ptr, payload.length);
  const resPtr = Number(packed >> 32n);
  const resLen = Number(packed & 0xffffffffn);
  return Buffer.from(ex.memory.buffer, resPtr, resLen);
}

const elab = loadMod(elabBytes);
const frozen = loadMod(frozenBytes);
const stage2 = loadMod(stage2Bytes);

const wenKernBytes = invoke(stage2, 1, Buffer.from(bundle(), "utf8"));
if (!WebAssembly.validate(wenKernBytes)) {
  throw new Error("wen-kernel.wasm failed WebAssembly.validate");
}
const wenMod = new WebAssembly.Module(wenKernBytes);
const wenImports = WebAssembly.Module.imports(wenMod);
if (wenImports.length !== 0) {
  throw new Error("wen-kernel.wasm must have 0 imports, got " + wenImports.length);
}
const wenKern = new WebAssembly.Instance(wenMod, {});
const wenSha256 = crypto.createHash("sha256").update(wenKernBytes).digest("hex");

const results = [];
for (const sp of specs) {
  const parts = [];
  const leanParts = [];
  for (let i = 0; i < sp.wen_srcs.length; i++) {
    const wenPath = sp.wen_srcs[i];
    const partLabel = sp.wen_srcs.length > 1 ? `${sp.label}[${i + 1}]` : sp.label;
    const src = fs.readFileSync(wenPath, "utf8");
    const req = Buffer.from(JSON.stringify({ source: src, verify_dcert: true, export_lean4: false }), "utf8");
    const out = JSON.parse(invoke(elab, 1, req).toString("utf8"));
    if (!out.ok) {
      throw new Error(`${partLabel}: elab failed: ${out.code || ""} ${out.detail || ""}`);
    }
    if (out.goal_origin !== "daoli-goal") {
      throw new Error(`${partLabel}: expected goal_origin === 'daoli-goal', got '${out.goal_origin}'`);
    }
    const cert = Buffer.from(out.dcert);
    const goal = Buffer.from(out.goal_dcert);
    if (cert.subarray(0, 6).toString("latin1") !== "DCERT\x01") {
      throw new Error(`${partLabel}: missing DCERT\\x01 magic header`);
    }
    const pl = Buffer.alloc(16 + 4 + cert.length + 4 + goal.length);
    pl.writeUInt32LE(cert.length, 16);
    cert.copy(pl, 20);
    pl.writeUInt32LE(goal.length, 20 + cert.length);
    goal.copy(pl, 24 + cert.length);

    const r1 = JSON.parse(invoke(frozen, 1, pl).toString("utf8"));
    const r2 = JSON.parse(invoke(wenKern, 1, pl).toString("utf8"));
    if (!r1.ok || !r2.ok) {
      throw new Error(`${partLabel}: op1 failed: frozen=${JSON.stringify(r1)} wen=${JSON.stringify(r2)}`);
    }
    if (r1.stratum !== "S1" || r2.stratum !== "S1") {
      throw new Error(`${partLabel}: stratum mismatch: frozen=${r1.stratum} wen=${r2.stratum}`);
    }
    if (r1.sha256 !== r2.sha256 || r1.root_id !== r2.root_id) {
      throw new Error(`${partLabel}: dual-kernel op1 mismatch: frozen=(${r1.root_id}, ${r1.sha256}) wen=(${r2.root_id}, ${r2.sha256})`);
    }

    const e1 = JSON.parse(invoke(frozen, 2, cert).toString("utf8"));
    const e2 = JSON.parse(invoke(wenKern, 2, cert).toString("utf8"));
    if (!e1.ok || !e2.ok || typeof e1.lean4 !== "string" || e1.lean4 !== e2.lean4) {
      throw new Error(`${partLabel}: dual-kernel op2 Lean4 export mismatch`);
    }
    leanParts.push(e1.lean4);
    parts.push({
      goal_origin: out.goal_origin,
      dcert_bytes: cert.length,
      goal_dcert_bytes: goal.length,
      op1: r1,
      wen_op1: { steps: r2.steps, arena_used: r2.arena_used, root_id: r2.root_id, sha256: r2.sha256 },
      lean_export_bytes: Buffer.byteLength(e1.lean4, "utf8"),
      lean_exported_theorems: (e1.lean4.match(/^theorem\s+/gm) || []).length,
    });
  }

  const combinedLean = leanParts.length === 1
    ? leanParts[0]
    : leanParts[0] + "\nnamespace Part2\n" + leanParts[1] + "\nend Part2\n";

  if (writeExports) {
    fs.writeFileSync(sp.export_lean, combinedLean, "utf8");
  } else {
    const onDisk = fs.readFileSync(sp.export_lean, "utf8");
    if (onDisk !== combinedLean) {
      throw new Error(`${sp.label}: ${sp.export_lean} differs from deterministic dual-kernel op2 output (run with --write-exports)`);
    }
  }

  results.push({
    label: sp.label,
    goal_origin: parts.every((p) => p.goal_origin === "daoli-goal") ? "daoli-goal" : "mismatch",
    dcert_bytes: parts.reduce((a, p) => a + p.dcert_bytes, 0),
    goal_dcert_bytes: parts.reduce((a, p) => a + p.goal_dcert_bytes, 0),
    parts,
    lean_export_bytes: Buffer.byteLength(combinedLean, "utf8"),
    lean_exported_theorems: (combinedLean.match(/^theorem\s+/gm) || []).length,
  });
}

process.stdout.write(JSON.stringify({
  frozen_bytes: frozenBytes.length,
  wen_kernel_bytes: wenKernBytes.length,
  wen_kernel_sha256: wenSha256,
  wen_kernel_imports: wenImports.length,
  modules: results,
}));
"""
    payload_specs = [
        {"label": lbl, "wen_srcs": [str(p) for p in ws], "export_lean": str(el)}
        for lbl, _, ws, el, _, _, _, _, _ in SPECS
    ]
    cp = subprocess.run(
        [
            node_bin,
            "--no-maglev",
            "-e",
            script,
            str(bundle_mjs),
            str(elab_wasm),
            str(kernel_wasm),
            str(stage2_wasm),
            json.dumps(payload_specs),
            "1" if write_exports else "0",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(cp.stdout)


def dotted_variants(prefix: str) -> list[str]:
    out = [prefix]
    for cls in [
        "Closed",
        "ParamIndep",
        "SoundFor",
        "BoundedRankChain",
        "OrderedScale",
        "DiscreteDissipative",
        "Certificate",
        "Kernel",
        "ScaleTube",
        "AdditiveBudget",
        "MonotoneWindow",
        "FiniteSupport",
    ]:
        if prefix.startswith(cls + "_"):
            out.append(cls + "." + prefix[len(cls) + 1 :])
    return out


def static_audit(
    export_path: pathlib.Path,
    equiv_path: pathlib.Path,
    expected_equivs: int,
    namespaces: list[str],
) -> dict[str, int]:
    exp_txt = export_path.read_text(encoding="utf-8")
    eqv_txt = equiv_path.read_text(encoding="utf-8")

    for path, txt in [(export_path, exp_txt), (equiv_path, eqv_txt)]:
        if re.search(r"\bsorry\b", txt):
            raise AssertionError(f"{path.name}: contains 'sorry'")
        if re.search(r"(?m)^\s*axiom\b", txt):
            raise AssertionError(f"{path.name}: declares an 'axiom'")
        if re.search(r"\bMathlib\b", txt):
            raise AssertionError(f"{path.name}: references Mathlib")

    for forbidden_tactic in [r"\bpropext\b", r"\bfunext\b", r"\bsimp\b", r"\bsimpa\b"]:
        if re.search(forbidden_tactic, eqv_txt):
            raise AssertionError(f"{equiv_path.name}: contains forbidden token {forbidden_tactic}")

    if "set_option autoImplicit false" not in eqv_txt:
        raise AssertionError(f"{equiv_path.name}: missing 'set_option autoImplicit false'")

    wen_witnesses = re.findall(r"(?m)^theorem\s+(\S+_wen_witness)\b", eqv_txt)
    bec_witnesses = re.findall(r"(?m)^theorem\s+(\S+_becoming_witness)\b", eqv_txt)
    equiv_thms = re.findall(r"(?m)^theorem\s+(\S+_equiv)\b", eqv_txt)
    print_axioms = re.findall(r"(?m)^#print axioms\s+(\S+)", eqv_txt)

    if len(wen_witnesses) != expected_equivs:
        raise AssertionError(
            f"{equiv_path.name}: expected {expected_equivs} _wen_witness, got {len(wen_witnesses)}"
        )
    if len(bec_witnesses) != expected_equivs:
        raise AssertionError(
            f"{equiv_path.name}: expected {expected_equivs} _becoming_witness, got {len(bec_witnesses)}"
        )
    if len(equiv_thms) != expected_equivs:
        raise AssertionError(
            f"{equiv_path.name}: expected {expected_equivs} _equiv, got {len(equiv_thms)}"
        )
    if len(print_axioms) < expected_equivs:
        raise AssertionError(
            f"{equiv_path.name}: expected >= {expected_equivs} #print axioms, got {len(print_axioms)}"
        )

    bad_refs = 0
    blocks = re.split(r"(?m)^(?=theorem\s+\S+_equiv\b)", eqv_txt)
    for blk in blocks:
        if not blk.startswith("theorem "):
            continue
        m = re.match(r"theorem\s+(\S+)_equiv\b", blk)
        if not m:
            continue
        thm_prefix = m.group(1)
        body = blk.split(":=", 1)[1].split("\n\n", 1)[0]
        forbidden = [f"{thm_prefix}_wen_witness", f"{thm_prefix}_becoming_witness"]
        for dv in dotted_variants(thm_prefix):
            forbidden.append(f"DaoliKernelExport.{dv}")
            forbidden.append(f"Part2.DaoliKernelExport.{dv}")
            for ns in namespaces:
                forbidden.append(f"{ns}.{dv}")
        for tok in forbidden:
            if re.search(rf"(?<![A-Za-z0-9_.]){re.escape(tok)}(?![A-Za-z0-9_])", body):
                bad_refs += 1
                raise AssertionError(
                    f"{equiv_path.name}: {thm_prefix}_equiv body directly cites '{tok}'"
                )

    return {
        "wen_witnesses": len(wen_witnesses),
        "becoming_witnesses": len(bec_witnesses),
        "equivs": len(equiv_thms),
        "print_axioms": len(print_axioms),
        "bad_refs": bad_refs,
    }


def resolve_becoming_olean_dir() -> pathlib.Path:
    main_root = resolve_main_repo_root()
    rels = (
        pathlib.Path("formal/becoming/.lake/build/lib/lean"),
        pathlib.Path("formal/.lake/build/lib/lean"),
        pathlib.Path("experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"),
    )
    for rel in rels:
        for base in (REPO_ROOT, main_root):
            cand = base / rel
            if cand.is_dir():
                return cand
    return main_root / rels[-1]


def find_lean() -> str:
    pinned = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if pinned.is_file():
        return str(pinned)
    found = shutil.which("lean")
    if not found:
        raise FileNotFoundError("lean executable not found")
    return found


def run_live_lean_checks() -> None:
    lean_bin = find_lean()
    olean_dir = resolve_becoming_olean_dir()
    if not olean_dir.is_dir():
        raise FileNotFoundError(f"Prebuilt Becoming .olean directory missing: {olean_dir}")
    with tempfile.TemporaryDirectory(prefix="wen_m2b_lean_") as tmp:
        tmp_path = pathlib.Path(tmp)
        (tmp_path / "WenExport").mkdir(parents=True, exist_ok=True)
        (tmp_path / "WenEquivalence").mkdir(parents=True, exist_ok=True)

        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        env["LEAN_PATH"] = f"{olean_dir}{os.pathsep}{tmp_path}"

        for _, _, _, exp_src, eqv_src, _, _, _, _ in SPECS:
            exp_olean = tmp_path / "WenExport" / exp_src.with_suffix(".olean").name
            for cmd in [
                [lean_bin, "-DwarningAsError=true", "-o", str(exp_olean), str(exp_src)],
                [lean_bin, "-DwarningAsError=true", str(eqv_src)],
            ]:
                res = subprocess.run(cmd, cwd=LEAN_EQ_DIR, env=env, capture_output=True, text=True)
                if res.returncode != 0:
                    raise RuntimeError(
                        f"Lean check failed ({' '.join(cmd)}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
                    )
                for line in res.stdout.splitlines():
                    if "depends on axioms:" in line or "uses axioms:" in line:
                        raise AssertionError(f"Non-zero axioms detected in {eqv_src.name}: {line}")
                if cmd[-1] == str(eqv_src) and "does not depend on any axioms" not in res.stdout:
                    raise AssertionError(
                        f"Expected 'does not depend on any axioms' for {eqv_src.name}:\n{res.stdout}"
                    )
            print(f"[LEAN PASS] {exp_src.name} + {eqv_src.name}: 0 axioms, 0 sorry, -DwarningAsError=true")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Milestone M2b end-to-end")
    parser.add_argument("--no-lean", action="store_true", help="Skip lean compiler invocation (EXACT_LEAN=0)")
    parser.add_argument("--write-exports", action="store_true", help="Write WenExport/*Export.lean from dual-kernel op 2")
    args = parser.parse_args()
    skip_lean = args.no_lean or os.environ.get("EXACT_LEAN") == "0"

    node_bin = find_node()
    elab_wasm, kernel_wasm, stage2_wasm = resolve_wasm_paths()
    bundle_mjs = DAOLI_WASM / "wen-kernel" / "bundle.mjs"

    batch = run_dual_kernel_batch(
        node_bin, elab_wasm, kernel_wasm, stage2_wasm, bundle_mjs, write_exports=args.write_exports
    )

    print(f"[KERNEL FROZEN SHA-256 OK] {FROZEN_KERNEL_SHA256} ({batch['frozen_bytes']} B)")
    print(
        f"[WEN-KERNEL SELF-HOSTED OK] {batch['wen_kernel_sha256']} "
        f"({batch['wen_kernel_bytes']} B, imports={batch['wen_kernel_imports']}, WebAssembly.validate=true)"
    )

    total_target = 0
    total_lean_target = 0
    for (label, lean_src, wen_srcs, exp_lean, eqv_lean, thm_wen, expected_equivs, thm_lean, namespaces), mod in zip(
        SPECS, batch["modules"]
    ):
        total_target += thm_wen
        total_lean_target += thm_lean
        lm = text_metrics(lean_src, is_lean=True)
        wm = text_metrics(wen_srcs, is_lean=False)
        audit = static_audit(exp_lean, eqv_lean, expected_equivs, namespaces)
        wen_names = " + ".join(p.name for p in wen_srcs)
        print(f"\n=== {label} ({wen_names}) ===")
        print(
            f"  theorems: {thm_wen}/{thm_lean} (exported incl. helpers: {mod['lean_exported_theorems']}, "
            f"equivs={audit['equivs']})"
        )
        print(
            f"  goal_origin: {mod['goal_origin']} | DCERT\\x01: {mod['dcert_bytes']} B | "
            f"goal_dcert: {mod['goal_dcert_bytes']} B"
        )
        for idx, pt in enumerate(mod["parts"], start=1):
            pt_tag = f"part{idx} " if len(mod["parts"]) > 1 else ""
            print(
                f"  dual-kernel {pt_tag}op1 MATCH: root_id={pt['op1']['root_id']} stratum={pt['op1']['stratum']} "
                f"steps={pt['op1']['steps']} arena={pt['op1']['arena_used']} B sha256={pt['op1']['sha256']}"
            )
        print(
            f"  dual-kernel op2 MATCH: {mod['lean_export_bytes']} B == {exp_lean.name}"
        )
        print(
            f"  static audit PASS: {eqv_lean.name} bad_refs={audit['bad_refs']} "
            f"print_axioms={audit['print_axioms']} 0-propext/funext/simp/sorry/Mathlib"
        )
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

    print(f"\n[TOTAL COVERAGE] {total_target}/{total_lean_target} target theorems across 5 pillars")

    if skip_lean:
        print("\n[SKIPPED LEAN] EXACT_LEAN=0 / --no-lean active; live Lean compilation deferred to BO10.")
        return 0

    print()
    run_live_lean_checks()
    return 0


if __name__ == "__main__":
    sys.exit(main())
