#!/usr/bin/env python3
"""
verify_ideal_essays.py — WEN8 Zero-Noise Showcase Essays Verifier
==================================================================
Verifies all 6 WEN8/WEN9 showcase essays under `daoli-wasm/wen-ideal/篇章/`:
  1. `验界简篇.wen`  -> `WenIdealExport/FirewallIdealExport.lean`    & `WenIdealEquiv/FirewallIdealEquiv.lean`
  2. `观盲简篇.wen`  -> `WenIdealExport/ModalIdealExport.lean`       & `WenIdealEquiv/ModalIdealEquiv.lean`
  3. `存耗简篇.wen`  -> `WenIdealExport/PersistenceIdealExport.lean` & `WenIdealEquiv/PersistenceIdealEquiv.lean`
  4. `合阻简篇.wen`  -> `WenIdealExport/GluingIdealExport.lean`     & `WenIdealEquiv/GluingIdealEquiv.lean`
  5. `展开简篇.wen`  -> `WenIdealExport/DiagonalIdealExport.lean`    & `WenIdealEquiv/DiagonalIdealEquiv.lean`
  6. `缝环简篇.wen`  -> `WenIdealExport/SeamLoopIdealExport.lean`    & `WenIdealEquiv/SeamLoopIdealEquiv.lean`

Checks:
  * Zero explicit `.{...}` universe subscripts in all 5 showcase essays.
  * Zero duplicated prelude definitions (`Exists`/`Prod`/`List`/`Le`/`eq_subst`), importing `引 素序;`.
  * Multi-module compilation via local worktree `daoli_elab_wasm.wasm` (`op 1` + `op 2`)
    with `goal_origin == "daoli-goal"`, `stratum == "S1"`, `omission_report.safely_omitted_count > 0`,
    and `needs_guidance == []`.
  * Dual-kernel `op 1` verification on frozen `daoli_kernel_wasm.wasm` (`178,251 B`, frozen SHA-256)
    AND self-hosted `wen-kernel.wasm`, plus byte-identical `op 2` Lean 4 export matching `WenIdealExport/*IdealExport.lean`.
  * Static audit of `WenIdealEquiv/*IdealEquiv.lean` (`set_option autoImplicit false`, zero
    `sorry`/`admit`/`axiom`/`propext`/`funext`/`Classical`/`Lean`/`Mathlib`/`simp`, `_wen_witness`/`_becoming_witness`/`_equiv`
    pairs, `#print axioms`, zero `/Users/` leaks).
  * Optional live Lean 4 typecheck when `--no-lean` is absent and `EXACT_LEAN != 0`.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

WEN_IDEAL_DIR = Path(__file__).resolve().parent
DAOLI_WASM_DIR = WEN_IDEAL_DIR.parent
REPO_ROOT = DAOLI_WASM_DIR.parent
CHAPTER_DIR = WEN_IDEAL_DIR / "篇章"
SUXU_PATH = DAOLI_WASM_DIR / "wen-core" / "素序.wen"
EXPORT_DIR = DAOLI_WASM_DIR / "wen-equivalence" / "WenIdealExport"
EQUIV_DIR = DAOLI_WASM_DIR / "wen-equivalence" / "WenIdealEquiv"
FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
FROZEN_KERNEL_SIZE = 178251

ESSAYS = [
    ("验界简篇", "FirewallIdealExport", "FirewallIdealEquiv", "FinitePrefixFirewall_ideal_all"),
    ("观盲简篇", "ModalIdealExport", "ModalIdealEquiv", "Modal_ideal_all"),
    ("存耗简篇", "PersistenceIdealExport", "PersistenceIdealEquiv", "Persistence_ideal_all"),
    ("合阻简篇", "GluingIdealExport", "GluingIdealEquiv", "Gluing_ideal_all"),
    ("展开简篇", "DiagonalIdealExport", "DiagonalIdealEquiv", "Diagonal_ideal_all"),
    ("缝环简篇", "SeamLoopIdealExport", "SeamLoopIdealEquiv", "SeamLoop_ideal_all"),
]
DEFAULT_KERNEL_MAX_ALLOC = 16 * 1024 * 1024
CEILING_KERNEL_MAX_ALLOC = 128 * 1024 * 1024

FORBIDDEN_PRELUDE_REDEFS = (
    "Exists",
    "Prod",
    "List",
    "Mem",
    "Dec",
    "Perm",
    "Le",
    "Process",
    "Trace",
    "eq_subst",
)

FORBIDDEN_EQUIV_RE = re.compile(
    r"\b(?:sorry|admit|axiom|propext|funext|Classical|Mathlib|Lean|simp)\b"
)


def main_repo_root() -> Path | None:
    try:
        res = subprocess.run(
            ["git", "rev-parse", "--git-common-dir"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        common = Path(res.stdout.strip())
        if not common.is_absolute():
            common = (REPO_ROOT / common).resolve()
        root = common.parent
        return root if root != REPO_ROOT else None
    except Exception:
        return None


def find_wasm(rel_candidates: list[str]) -> Path:
    # Prefer local worktree build first before falling back to main_root.
    for rel in rel_candidates:
        p = DAOLI_WASM_DIR / rel
        if p.exists():
            return p
    mroot = main_repo_root()
    if mroot is not None:
        for root_dir in ("wen", "daoli-wasm"):
            m_dw = mroot / root_dir
            for rel in rel_candidates:
                p = m_dw / rel
                if p.exists():
                    return p
    raise FileNotFoundError(f"Could not locate wasm among {rel_candidates}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def strip_lean_comments(src: str) -> str:
    # Strip `-- ...` line comments and nested `/- ... -/` block comments.
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        elif src[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def audit_essay_source(name: str, src: str) -> None:
    check(re.search(r"^\s*引\s+素序\s*[;；]", src, re.M) is not None, f"{name}.wen must start with `引 素序;`")
    check(".{" not in src, f"{name}.wen must contain ZERO explicit `.{{u,v}}` universe subscripts")
    check(not re.search(r"(?<![当且仅])当(?![且仅])", src), f"{name}.wen contains forbidden bare `当`")
    for sym in FORBIDDEN_PRELUDE_REDEFS:
        pat = rf"(?:型|构|定|律|inductive|structure|def|theorem)\s+{re.escape(sym)}\b"
        check(not re.search(pat, src), f"{name}.wen redefines prelude symbol `{sym}`")


def run_wasm_pipeline(
    elab_wasm: Path,
    kernel_wasm: Path,
    wen_kernel_wasm: Path,
    *,
    max_alloc_bytes: int | None = None,
) -> list[dict]:
    node_bin = os.environ.get("NODE_BIN", "node")
    payload = []
    suxu = SUXU_PATH.read_text(encoding="utf-8")
    for name, exp_stem, _, root_expected in ESSAYS:
        src = (CHAPTER_DIR / f"{name}.wen").read_text(encoding="utf-8")
        audit_essay_source(name, src)
        exp_path = EXPORT_DIR / f"{exp_stem}.lean"
        check(exp_path.exists(), f"Missing exported Lean file: {exp_path}")
        payload.append(
            {
                "name": name,
                "src": src,
                "root_expected": root_expected,
                "export_path": str(exp_path),
            }
        )

    js = r"""
const fs = require("fs");
const crypto = require("crypto");
const td = new TextDecoder();
const cfg = JSON.parse(fs.readFileSync(0, "utf8"));

function sha256(buf) {
  return crypto.createHash("sha256").update(buf).digest("hex");
}

const elabBytes = fs.readFileSync(cfg.elab_wasm);
const dkBytes = fs.readFileSync(cfg.kernel_wasm);
const wkBytes = fs.readFileSync(cfg.wen_kernel_wasm);

if (dkBytes.length !== cfg.frozen_size || sha256(dkBytes) !== cfg.frozen_sha256) {
  throw new Error(`Frozen daoli_kernel_wasm mismatch: len=${dkBytes.length}, sha=${sha256(dkBytes)}`);
}

const elabMod = new WebAssembly.Module(elabBytes);
const dkMod = new WebAssembly.Module(dkBytes);
const wkMod = new WebAssembly.Module(wkBytes);
for (const [label, m] of [["elab", elabMod], ["daoli_kernel", dkMod], ["wen_kernel", wkMod]]) {
  if (WebAssembly.Module.imports(m).length !== 0) {
    throw new Error(`${label} has non-zero WASM imports`);
  }
}

function invokeRaw(mod, op, buf) {
  const inst = new WebAssembly.Instance(mod).exports;
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(buf.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, buf.length).set(buf);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, buf.length));
  return Buffer.from(new Uint8Array(inst.memory.buffer, Number(res >> 32n), Number(res & 0xffffffffn)));
}
function u32le(n) { const b = Buffer.alloc(4); b.writeUInt32LE(n >>> 0); return b; }
function budgetHeader(maxAlloc) {
  const b = Buffer.alloc(20);
  b.writeUInt32LE(500000 >>> 0, 0);
  b.writeUInt32LE(8192 >>> 0, 4);
  b.writeUInt32LE(5000000 >>> 0, 8);
  b.writeUInt32LE(256 >>> 0, 12);
  b.writeUInt32LE((maxAlloc >>> 0), 16);
  return b;
}
function verifyKernel(mod, cert, goal, maxAlloc) {
  if (maxAlloc && maxAlloc !== 16 * 1024 * 1024) {
    const frame = Buffer.concat([budgetHeader(maxAlloc), u32le(cert.length), cert, u32le(goal.length), goal]);
    return JSON.parse(td.decode(invokeRaw(mod, 5, frame)));
  }
  const frame = Buffer.concat([Buffer.alloc(16), u32le(cert.length), cert, u32le(goal.length), goal]);
  return JSON.parse(td.decode(invokeRaw(mod, 1, frame)));
}
function exportKernel(mod, cert, maxAlloc) {
  let j;
  if (maxAlloc && maxAlloc !== 16 * 1024 * 1024) {
    const frame = Buffer.concat([budgetHeader(maxAlloc), u32le(cert.length), cert]);
    j = JSON.parse(td.decode(invokeRaw(mod, 6, frame)));
  } else {
    j = JSON.parse(td.decode(invokeRaw(mod, 2, cert)));
  }
  if (!j.ok) throw new Error(`kernel export failed: ${JSON.stringify(j)}`);
  return j.lean4;
}

const results = [];
for (const item of cfg.essays) {
  const reqObj = {
    entry: item.name,
    modules: { "素序": cfg.suxu, [item.name]: item.src },
    export_lean4: false,
  };
  if (cfg.max_alloc_bytes !== null && cfg.max_alloc_bytes !== undefined) {
    reqObj.budget = { max_alloc_bytes: cfg.max_alloc_bytes };
  }
  const req = Buffer.from(JSON.stringify(reqObj), "utf8");
  const j = JSON.parse(td.decode(invokeRaw(elabMod, 1, req)));
  if (!j.ok) throw new Error(`${item.name} op1 failed: ${j.code} ${j.detail}`);
  if (j.goal_origin !== "daoli-goal") throw new Error(`${item.name} goal_origin=${j.goal_origin}`);
  if (!j.root_eff || j.root_eff.stratum !== "S1") throw new Error(`${item.name} stratum=${j.root_eff && j.root_eff.stratum}`);
  if (!j.omission_report || !(j.omission_report.safely_omitted_count > 0)) {
    throw new Error(`${item.name} missing omission_report safely_omitted_count`);
  }
  if (j.omission_report.needs_guidance.length !== 0) {
    throw new Error(`${item.name} unexpected needs_guidance`);
  }
  if (j.root_name !== item.root_expected) {
    throw new Error(`${item.name} root_name=${j.root_name}, expected=${item.root_expected}`);
  }
  const cert = Buffer.from(j.dcert);
  const cert2 = invokeRaw(elabMod, 2, req);
  if (!cert.equals(cert2)) throw new Error(`${item.name} op1/op2 dcert mismatch`);
  const goal = Buffer.from(j.goal_dcert);
  const dk1 = verifyKernel(dkMod, cert, goal, cfg.max_alloc_bytes);
  const wk1 = verifyKernel(wkMod, cert, goal, cfg.max_alloc_bytes);
  if (!dk1.ok || !wk1.ok) throw new Error(`${item.name} kernel failure: dk=${JSON.stringify(dk1)} wk=${JSON.stringify(wk1)}`);
  const leanDk = exportKernel(dkMod, cert, cfg.max_alloc_bytes);
  const leanWk = exportKernel(wkMod, cert, cfg.max_alloc_bytes);
  if (leanDk !== leanWk) throw new Error(`${item.name} dual-kernel export divergence`);
  const onDisk = fs.readFileSync(item.export_path, "utf8");
  if (onDisk !== leanDk) throw new Error(`${item.name} disk export stale at ${item.export_path}`);
  results.push({
    name: item.name,
    goal_origin: j.goal_origin,
    stratum: j.root_eff.stratum,
    decls: `${j.cone_pruned_decls}/${j.total_decls}`,
    cert_bytes: cert.length,
    goal_bytes: goal.length,
    alloc_bytes: dk1.alloc_bytes ?? j.alloc_bytes ?? 0,
    max_alloc_bytes: j.max_alloc_bytes ?? cfg.max_alloc_bytes ?? (16 * 1024 * 1024),
    safely_omitted: j.omission_report.safely_omitted_count,
    omitted_u: j.omission_report.omitted_universe_params,
    scope_binders: j.omission_report.scope_binders,
  });
}
console.log(JSON.stringify(results));
"""
    proc = subprocess.run(
        [node_bin, "--no-maglev", "-e", js],
        input=json.dumps(
            {
                "elab_wasm": str(elab_wasm),
                "kernel_wasm": str(kernel_wasm),
                "wen_kernel_wasm": str(wen_kernel_wasm),
                "frozen_sha256": FROZEN_KERNEL_SHA256,
                "frozen_size": FROZEN_KERNEL_SIZE,
                "max_alloc_bytes": max_alloc_bytes,
                "suxu": suxu,
                "essays": payload,
            }
        ),
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout.strip())


def audit_equiv_file(equiv_stem: str, export_stem: str, root_thm: str) -> None:
    p = EQUIV_DIR / f"{equiv_stem}.lean"
    check(p.exists(), f"Missing Equiv file: {p}")
    txt = p.read_text(encoding="utf-8")
    check("/Users/" not in txt, f"{equiv_stem}.lean leaks /Users/ path")
    code = strip_lean_comments(txt)
    check("set_option autoImplicit false" in code, f"{equiv_stem}.lean missing autoImplicit false")
    check(f"import WenIdealExport.{export_stem}" in code, f"{equiv_stem}.lean missing export import")
    bad = FORBIDDEN_EQUIV_RE.findall(code)
    check(not bad, f"{equiv_stem}.lean uses forbidden tokens: {bad}")
    check(re.search(r"theorem\s+\w+_wen_witness\b", code) is not None, f"{equiv_stem}.lean missing _wen_witness")
    check(re.search(r"theorem\s+\w+_becoming_witness\b", code) is not None, f"{equiv_stem}.lean missing _becoming_witness")
    check(re.search(r"theorem\s+\w+_equiv\b", code) is not None, f"{equiv_stem}.lean missing _equiv")
    check(f"#print axioms {root_thm}" in code, f"{equiv_stem}.lean missing `#print axioms {root_thm}`")


def find_lean() -> str:
    pinned = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if pinned.is_file():
        return str(pinned)
    found = shutil.which("lean")
    if not found:
        raise FileNotFoundError("lean executable not found")
    return str(found)


def resolve_becoming_olean_dir() -> Path:
    rels = (
        Path("formal/becoming/.lake/build/lib/lean"),
        Path("formal/.lake/build/lib/lean"),
        Path("experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"),
    )
    bases = [REPO_ROOT]
    mroot = main_repo_root()
    if mroot is not None:
        bases.append(mroot)
    candidates = [base / rel for rel in rels for base in bases]
    for cand in candidates:
        if cand.is_dir():
            return cand
    raise FileNotFoundError(f"Prebuilt Becoming .olean directory missing among {candidates}")


def run_live_lean() -> None:
    lean_bin = find_lean()
    olean_dir = resolve_becoming_olean_dir()
    wen_equiv_dir = DAOLI_WASM_DIR / "wen-equivalence"

    with tempfile.TemporaryDirectory(prefix="wen8_ideal_essays_lean_") as tmp:
        tmp_path = Path(tmp)
        (tmp_path / "WenIdealExport").mkdir(parents=True, exist_ok=True)
        env = dict(os.environ)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_THREADS"] = "1"
        env["LEAN_PATH"] = f"{olean_dir}{os.pathsep}{tmp_path}"

        for _, exp_stem, eq_stem, _ in ESSAYS:
            exp_src = EXPORT_DIR / f"{exp_stem}.lean"
            exp_olean = tmp_path / "WenIdealExport" / f"{exp_stem}.olean"
            eq_src = EQUIV_DIR / f"{eq_stem}.lean"
            for cmd, check_axioms in (
                ([lean_bin, "-DwarningAsError=true", "-o", str(exp_olean), str(exp_src)], False),
                ([lean_bin, "-DwarningAsError=true", str(eq_src)], True),
            ):
                res = subprocess.run(
                    cmd,
                    cwd=wen_equiv_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                check(res.returncode == 0, f"Lean check failed ({' '.join(cmd)}):\n{res.stdout}\n{res.stderr}")
                for line in res.stdout.splitlines():
                    check(
                        ("depends on axioms:" not in line and "uses axioms:" not in line)
                        or "does not depend on any axioms" in line,
                        f"{eq_stem} non-zero axiom dependency: {line}",
                    )
                if check_axioms:
                    check(
                        "does not depend on any axioms" in res.stdout,
                        f"{eq_stem} missing 'does not depend on any axioms' witness:\n{res.stdout}",
                    )


def main() -> int:
    no_lean = "--no-lean" in sys.argv or os.environ.get("EXACT_LEAN") == "0"
    max_alloc_bytes: int | None = None
    if "--max-alloc-bytes" in sys.argv:
        idx = sys.argv.index("--max-alloc-bytes")
        raw_val = int(sys.argv[idx + 1])
        max_alloc_bytes = max(256, min(raw_val, CEILING_KERNEL_MAX_ALLOC))
    elif "--budgeted" in sys.argv:
        max_alloc_bytes = 32 * 1024 * 1024

    elab_wasm = find_wasm(
        [
            "target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm",
            "web/dist/daoli_elab_wasm.wasm",
        ]
    )
    kernel_wasm = find_wasm(
        [
            "web/dist/daoli_kernel_wasm.wasm",
            "target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm",
        ]
    )
    wen_kernel_wasm = find_wasm(["web/dist/wen-kernel.wasm"])

    results = run_wasm_pipeline(elab_wasm, kernel_wasm, wen_kernel_wasm, max_alloc_bytes=max_alloc_bytes)
    for _, exp_stem, eq_stem, root_thm in ESSAYS:
        audit_equiv_file(eq_stem, exp_stem, root_thm)

    if not no_lean:
        run_live_lean()

    print(
        f"PASS verify_ideal_essays ({'no-lean' if no_lean else 'live-lean'}): "
        f"{len(results)}/{len(ESSAYS)} essays verified via {elab_wasm.relative_to(REPO_ROOT) if elab_wasm.is_relative_to(REPO_ROOT) else elab_wasm}"
    )
    for row in results:
        print(" ", json.dumps(row, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
