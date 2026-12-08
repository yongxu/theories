#!/usr/bin/env python3
"""WEN7 Stage 2A (w7-p1p4-core) standalone verification & static audit script.
Strictly EXACT_LEAN=0 (no lean/lake calls). Runs dual-kernel WASM verification via
node --no-maglev, checks byte-identical Lean 4 exports in WenCoreExport/, audits all
5 .wen files for zero prelude duplication, and runs full static + symbol audits
on all 5 WenCoreEquiv/*Equiv.lean bridges.
"""

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
DAOLI_WASM = HERE.parent
REPO_ROOT = DAOLI_WASM.parent
WEN_CORE = HERE
WEN_BECOMING = DAOLI_WASM / "wen-becoming"
WEN_EXPORT = DAOLI_WASM / "wen-equivalence" / "WenCoreExport"
WEN_EQUIV = DAOLI_WASM / "wen-equivalence" / "WenCoreEquiv"
BECOMING_LEAN = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
    / "Becoming"
)

FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
FROZEN_KERNEL_BYTES = 178251
WEN_KERNEL_BYTES = 194449
ARENA_LIMIT = 16 * 1024 * 1024

MODULES = [
    {
        "entry": "一观盲",
        "path": "一观盲.wen",
        "export": "P1ModalExport.lean",
        "equiv": "P1ModalEquiv.lean",
        "expected_thms": 16,
        "namespaces": ["Becoming.Kernel.Modal"],
        "becoming_files": ["Kernel/Modal.lean"],
        "required_imports": ["素序"],
        "baseline_wen": "观盲.wen",
        "baseline_lean": "Kernel/Modal.lean",
    },
    {
        "entry": "四展开",
        "path": "四展开.wen",
        "export": "P4DiagonalExport.lean",
        "equiv": "P4DiagonalEquiv.lean",
        "expected_thms": 6,
        "namespaces": ["Becoming.Kernel.Diagonal"],
        "becoming_files": ["Kernel/Diagonal.lean"],
        "required_imports": ["素序"],
        "baseline_wen": None,
        "baseline_lean": "Kernel/Diagonal.lean",
    },
    {
        "entry": "导/验界导",
        "path": "导/验界导.wen",
        "export": "DeriveFirewallExport.lean",
        "equiv": "DeriveFirewallEquiv.lean",
        "expected_thms": 6,
        "namespaces": ["Becoming.FinitePrefixFirewall", "Becoming.Kernel.Modal"],
        "becoming_files": ["FinitePrefixFirewall.lean", "Kernel/Modal.lean"],
        "required_imports": ["素序", "一观盲"],
        "baseline_wen": "验界.wen",
        "baseline_lean": "FinitePrefixFirewall.lean",
    },
    {
        "entry": "导/对角导",
        "path": "导/对角导.wen",
        "export": "DeriveDiagonalExport.lean",
        "equiv": "DeriveDiagonalEquiv.lean",
        "expected_thms": 18,
        "namespaces": ["Becoming.Kernel.Diagonal"],
        "becoming_files": ["Kernel/Diagonal.lean"],
        "required_imports": ["素序", "四展开"],
        "baseline_wen": "对角.wen",
        "baseline_lean": "Kernel/Diagonal.lean",
    },
    {
        "entry": "导/独界导",
        "path": "导/独界导.wen",
        "export": "DeriveEvalIndepExport.lean",
        "equiv": "DeriveEvalIndepEquiv.lean",
        "expected_thms": 36,
        "namespaces": ["Becoming.EvaluativeIndependence", "Becoming.Kernel.Modal"],
        "becoming_files": ["EvaluativeIndependence.lean", "Kernel/Modal.lean"],
        "required_imports": ["素序", "一观盲"],
        "baseline_wen": None,
        "baseline_lean": "EvaluativeIndependence.lean",
    },
]

FORBIDDEN_PRELUDE_SYMBOLS = [
    "Exists",
    "Prod",
    "List",
    "Mem",
    "Dec",
    "Perm",
    "Le",
    "Process",
    "Trace",
    "exfalso_thm",
    "fstP",
    "sndP",
    "ex_elim",
    "iff_symm",
    "eq_subst",
    "eq_symm",
    "eq_trans",
    "eq_congr",
    "le_of_succ_le",
    "le_trans",
    "da_zero",
    "da_succ",
    "total",
    "listMap",
    "mem_nil_absurd",
    "mem_cons_cases",
    "DBool",
    "DNat",
    "DEq",
    "DFalse",
    "DTrue",
    "DAnd",
    "DOr",
    "DUnit",
]


def count_lines(path: pathlib.Path) -> tuple[int, int]:
    raw = path.read_text(encoding="utf-8").splitlines()
    code = 0
    in_block = False
    for line in raw:
        s = line.strip()
        if not s:
            continue
        if s.startswith("/-"):
            if "-/" not in s:
                in_block = True
            continue
        if in_block:
            if "-/" in s:
                in_block = False
            continue
        if s.startswith("--") or s.startswith("注"):
            continue
        code += 1
    return len(raw), code


def count_wen_thms(path: pathlib.Path) -> int:
    txt = path.read_text(encoding="utf-8")
    return len(re.findall(r"(?m)^\s*律\s+", txt))


def audit_wen_prelude_duplication() -> None:
    for m in MODULES:
        p = WEN_CORE / m["path"]
        txt = p.read_text(encoding="utf-8")
        lines = [l.strip() for l in txt.splitlines() if l.strip() and not l.strip().startswith("--") and not l.strip().startswith("注")]
        assert lines and lines[0].startswith("引 素序;"), f"{m['path']} must start with '引 素序;'"
        imports = re.findall(r"(?m)^\s*引\s+([^;]+);", txt)
        for req in m["required_imports"]:
            assert req in imports, f"{m['path']} missing required import '引 {req};'"
        for sym in FORBIDDEN_PRELUDE_SYMBOLS:
            pat = rf"(?m)^\s*(?:定|律|型|构|序)\s+{re.escape(sym)}\b"
            assert not re.search(pat, txt), f"{m['path']} re-declares forbidden prelude symbol '{sym}'"
        # Also forbid da_* and mem_* wildcards
        assert not re.search(r"(?m)^\s*(?:定|律|型|构)\s+da_\w+", txt), f"{m['path']} declares da_*"
        assert not re.search(r"(?m)^\s*(?:定|律|型|构)\s+mem_\w+", txt), f"{m['path']} declares mem_*"
    print("PASS: zero prelude duplication across all 5 .wen modules")


def dotted_variants(name: str) -> list[str]:
    out = [name]
    prefixes = [
        "Closed", "ParamIndep", "Independent", "Unfolds", "Says",
        "SoundFor", "CoupledValueSystem", "ScopeContinuationModel",
    ]
    for p in prefixes:
        if name.startswith(p + "_"):
            out.append(p + "." + name[len(p) + 1:])
    return out


def audit_equiv_file(m: dict) -> dict:
    exp_path = WEN_EXPORT / m["export"]
    eqv_path = WEN_EQUIV / m["equiv"]
    exp_txt = exp_path.read_text(encoding="utf-8")
    eqv_txt = eqv_path.read_text(encoding="utf-8")

    for label, txt in [(m["export"], exp_txt), (m["equiv"], eqv_txt)]:
        assert not re.search(r"\bsorry\b", txt), f"{label} contains sorry"
        assert not re.search(r"(?m)^\s*axiom\b", txt), f"{label} declares axiom"
        assert not re.search(r"\bMathlib\b", txt), f"{label} references Mathlib"

    for tok in (r"\bpropext\b", r"\bfunext\b", r"\bsimp\b", r"\bsimpa\b"):
        assert not re.search(tok, eqv_txt), f"{m['equiv']} contains forbidden token {tok}"

    assert "set_option autoImplicit false" in eqv_txt, f"{m['equiv']} missing set_option autoImplicit false"

    wen_w = re.findall(r"(?m)^theorem\s+(\S+_wen_witness)\b", eqv_txt)
    bec_w = re.findall(r"(?m)^theorem\s+(\S+_becoming_witness)\b", eqv_txt)
    eqv_t = re.findall(r"(?m)^theorem\s+(\S+_equiv)\b", eqv_txt)
    p_ax = re.findall(r"(?m)^#print axioms\s+(\S+)", eqv_txt)

    exp_n = m["expected_thms"]
    assert len(wen_w) == exp_n, f"{m['equiv']}: expected {exp_n} _wen_witness, got {len(wen_w)}"
    assert len(bec_w) == exp_n, f"{m['equiv']}: expected {exp_n} _becoming_witness, got {len(bec_w)}"
    assert len(eqv_t) == exp_n, f"{m['equiv']}: expected {exp_n} _equiv, got {len(eqv_t)}"
    assert len(p_ax) >= exp_n, f"{m['equiv']}: too few #print axioms ({len(p_ax)})"

    # bad_refs == 0 across entire _equiv blocks
    blocks = re.split(r"(?m)^(?=theorem\s+\S+_equiv\b)", eqv_txt)
    for blk in blocks:
        if not blk.startswith("theorem "):
            continue
        mm = re.match(r"theorem\s+(\S+)_equiv\b", blk)
        if not mm:
            continue
        pfx = mm.group(1)
        body = blk.split(":=", 1)[1]
        # Stop at #print axioms or end
        body = re.split(r"(?m)^(?:#print axioms|end\s)", body)[0]
        forbidden = [f"{pfx}_wen_witness", f"{pfx}_becoming_witness"]
        for dv in dotted_variants(pfx):
            forbidden.append(f"DaoliKernelExport.{dv}")
            for ns in m["namespaces"]:
                forbidden.append(f"{ns}.{dv}")
        for tok in forbidden:
            assert not re.search(rf"(?<![A-Za-z0-9_.]){re.escape(tok)}(?![A-Za-z0-9_])", body), (
                f"{m['equiv']}: {pfx}_equiv cites forbidden '{tok}'"
            )
        # triv == 0 check: ensure _equiv does not have bare trivial or sorry
        assert not re.search(r":=\s*(?:by\s+)?trivial\b", body), f"{m['equiv']}: {pfx}_equiv is trivial"

    # Symbol existence check (sanity check without invoking Lean)
    exported_syms = set(re.findall(r"(?m)^(?:theorem|def|inductive|structure)\s+([^.:\s]+(?:\.[^.:\s]+)?)", exp_txt))
    bec_syms = set()
    for bf in m["becoming_files"]:
        btxt = (BECOMING_LEAN / bf).read_text(encoding="utf-8")
        bec_syms |= set(re.findall(r"(?m)^(?:theorem|def|abbrev|inductive|structure)\s+([^\s:({]+)", btxt))

    for ref in re.findall(r"@?DaoliKernelExport\.([A-Za-z0-9_.]+)", eqv_txt):
        # Match theorem references used inside *_wen_witness
        if ref.endswith(".rec") or ref.endswith(".mk") or ref.endswith(".conj") or ref.endswith(".inl") or ref.endswith(".inr") or ref.endswith(".refl") or ref.endswith(".step") or ref.endswith(".head") or ref.endswith(".tail") or ref.endswith(".nil") or ref.endswith(".cons") or ref.endswith(".zero") or ref.endswith(".succ") or ref.endswith(".btrue") or ref.endswith(".bfalse") or ref.endswith(".isTrue") or ref.endswith(".isFalse") or ref.endswith(".unit") or ref.endswith(".v0") or ref.endswith(".v1") or ref.endswith(".v2") or ref.endswith(".c01") or ref.endswith(".c12") or ref.endswith(".c20") or ref.endswith(".worldA") or ref.endswith(".worldB") or ref.endswith(".actor") or ref.endswith(".sustainer") or ref.endswith(".downstream") or ref.endswith(".bystander") or ref.endswith(".fst") or ref.endswith(".snd"):
            base = ref.rsplit(".", 1)[0]
            assert base in exported_syms, f"{m['equiv']}: missing base export symbol {base} for {ref}"
        else:
            assert ref in exported_syms, f"{m['equiv']}: missing export symbol DaoliKernelExport.{ref} in {m['export']}"

    for ns in m["namespaces"]:
        for ref in re.findall(rf"@?{re.escape(ns)}\.([A-Za-z0-9_.]+)", eqv_txt):
            assert ref in bec_syms, f"{m['equiv']}: missing Becoming symbol {ns}.{ref}"

    return {"wen": len(wen_w), "bec": len(bec_w), "equiv": len(eqv_t), "axioms": len(p_ax)}


def run_dual_kernel_wasm() -> list[dict]:
    kernel_path = DAOLI_WASM / "web" / "dist" / "daoli_kernel_wasm.wasm"
    elab_path = DAOLI_WASM / "target" / "wasm32-unknown-unknown" / "release" / "daoli_elab_wasm.wasm"
    wen_kernel_path = DAOLI_WASM / "web" / "dist" / "wen-kernel.wasm"

    k_bytes = kernel_path.read_bytes()
    assert len(k_bytes) == FROZEN_KERNEL_BYTES, f"frozen kernel size {len(k_bytes)} != {FROZEN_KERNEL_BYTES}"
    k_sha = hashlib.sha256(k_bytes).hexdigest()
    assert k_sha == FROZEN_KERNEL_SHA256, f"frozen kernel sha {k_sha} != {FROZEN_KERNEL_SHA256}"
    wk_bytes = wen_kernel_path.read_bytes()
    assert len(wk_bytes) == WEN_KERNEL_BYTES, f"wen-kernel size {len(wk_bytes)} != {WEN_KERNEL_BYTES}"
    assert elab_path.is_file(), f"missing {elab_path}"

    js = r"""
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const [elabPath, kPath, wkPath, coreDir, expDir, modsJson] = process.argv.slice(1);
const modsSpec = JSON.parse(modsJson);
const dec = new TextDecoder('utf-8', { fatal: true });

const elabMod = new WebAssembly.Module(readFileSync(elabPath));
const kMod = new WebAssembly.Module(readFileSync(kPath));
const wkMod = new WebAssembly.Module(readFileSync(wkPath));
for (const [n, m] of [['elab', elabMod], ['kernel', kMod], ['wen-kernel', wkMod]]) {
  assert.equal(WebAssembly.Module.imports(m).length, 0, `${n} must have 0 imports`);
}

function invokeRaw(mod, op, input) {
  const inst = new WebAssembly.Instance(mod).exports;
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  inst.daoli_reset();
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

function u32le(n) { const b = Buffer.alloc(4); b.writeUInt32LE(n >>> 0); return b; }
function verifyOp1(mod, certBuf, goalBuf) {
  const frame = Buffer.concat([Buffer.alloc(16), u32le(certBuf.length), certBuf, u32le(goalBuf.length), goalBuf]);
  return invokeJson(mod, 1, frame);
}

const modulesMap = {
  '素序': readFileSync(`${coreDir}/素序.wen`, 'utf8'),
  '一观盲': readFileSync(`${coreDir}/一观盲.wen`, 'utf8'),
  '四展开': readFileSync(`${coreDir}/四展开.wen`, 'utf8'),
  '导/验界导': readFileSync(`${coreDir}/导/验界导.wen`, 'utf8'),
  '导/对角导': readFileSync(`${coreDir}/导/对角导.wen`, 'utf8'),
  '导/独界导': readFileSync(`${coreDir}/导/独界导.wen`, 'utf8'),
};

const results = [];
for (const m of modsSpec) {
  const res = invokeJson(elabMod, 1, {
    entry: m.entry,
    modules: modulesMap,
    export_lean4: true,
  });
  assert.equal(res.ok, true, `${m.entry} elab failed: ${JSON.stringify(res)}`);
  assert.equal(res.verdict, 'PROVED_VERIFIED');
  assert.equal(res.goal_origin, 'daoli-goal');
  assert.equal(res.root_eff?.stratum, 'S1');

  const certBuf = Buffer.from(res.dcert);
  const goalBuf = Buffer.from(res.goal_dcert);
  const k1 = verifyOp1(kMod, certBuf, goalBuf);
  const w1 = verifyOp1(wkMod, certBuf, goalBuf);
  assert.equal(k1.ok, true, `${m.entry} frozen op1 failed: ${JSON.stringify(k1)}`);
  assert.equal(w1.ok, true, `${m.entry} wen-kernel op1 failed: ${JSON.stringify(w1)}`);
  assert.equal(k1.stratum, 'S1');
  assert.equal(w1.stratum, 'S1');
  assert.equal(k1.root_id, w1.root_id);
  assert.equal(k1.sha256, w1.sha256);
  assert.ok(k1.alloc_bytes < 16 * 1024 * 1024, `${m.entry} frozen alloc_bytes=${k1.alloc_bytes} >= 16MiB`);

  const k2 = invokeJson(kMod, 2, certBuf);
  const w2 = invokeJson(wkMod, 2, certBuf);
  assert.equal(k2.ok, true, `${m.entry} frozen op2 failed`);
  assert.equal(w2.ok, true, `${m.entry} wen-kernel op2 failed`);
  assert.equal(k2.lean4, w2.lean4, `${m.entry} op2 export mismatch across kernels`);
  const diskExport = readFileSync(`${expDir}/${m.export}`, 'utf8');
  assert.equal(k2.lean4, diskExport, `${m.entry} disk export ${m.export} differs from op2 output`);

  results.push({
    entry: m.entry,
    total_decls: res.total_decls,
    cone_pruned_decls: res.cone_pruned_decls,
    dcert_bytes: certBuf.length,
    goal_bytes: goalBuf.length,
    root_id: k1.root_id,
    sha256: k1.sha256,
    k1_alloc: k1.alloc_bytes,
    k1_arena: k1.arena_used,
    k1_steps: k1.steps,
    w1_alloc: w1.alloc_bytes,
    w1_arena: w1.arena_used,
    w1_steps: w1.steps,
    lean4_bytes: k2.lean4.length,
  });
}
console.log(JSON.stringify(results));
"""
    cmd = [
        "node",
        "--no-maglev",
        "--input-type=module",
        "-e",
        js,
        str(elab_path),
        str(kernel_path),
        str(wen_kernel_path),
        str(WEN_CORE),
        str(WEN_EXPORT),
        json.dumps(MODULES),
    ]
    env = dict(os.environ, EXACT_LEAN="0")
    proc = subprocess.run(cmd, cwd=str(REPO_ROOT), env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        sys.stdout.write(proc.stdout)
        raise SystemExit(proc.returncode)
    return json.loads(proc.stdout.strip())


def main() -> int:
    audit_wen_prelude_duplication()
    equiv_stats = {}
    for m in MODULES:
        st = audit_equiv_file(m)
        equiv_stats[m["equiv"]] = st
    print(f"PASS: static+symbol audit on all 5 WenCoreEquiv files ({sum(s['equiv'] for s in equiv_stats.values())} theorems total)")

    wasm_stats = run_dual_kernel_wasm()
    print("\n=== Dual-Kernel WASM Verification & Cone-Pruning Summary ===")
    for m, w in zip(MODULES, wasm_stats):
        raw_loc, code_loc = count_lines(WEN_CORE / m["path"])
        thms = count_wen_thms(WEN_CORE / m["path"])
        base_str = ""
        if m["baseline_wen"]:
            b_raw, b_code = count_lines(WEN_BECOMING / m["baseline_wen"])
            b_thms = count_wen_thms(WEN_BECOMING / m["baseline_wen"])
            base_str = f" | vs {m['baseline_wen']}: {b_raw}({b_code}) LOC, {b_thms} thms -> {raw_loc - b_raw:+d} LOC"
        print(
            f"- {m['entry']}: decls {w['total_decls']}->{w['cone_pruned_decls']}, "
            f"dcert={w['dcert_bytes']}B, goal={w['goal_bytes']}B, root={w['root_id']}, "
            f"sha256={w['sha256'][:12]}, k1_alloc={w['k1_alloc']}B (arena={w['k1_arena']}B), "
            f"w1_alloc={w['w1_alloc']}B, LOC={raw_loc}({code_loc}), thms={thms}{base_str}"
        )

    # Also run Stage 1 test_wen7_module_graph_goal.mjs
    subprocess.run(
        ["node", "--no-maglev", "daoli-wasm/tests/test_wen7_module_graph_goal.mjs"],
        cwd=str(REPO_ROOT),
        env=dict(os.environ, EXACT_LEAN="0"),
        check=True,
    )
    print("\nPASS: ALL WEN7 Stage 2A (w7-p1p4-core) checks passed (EXACT_LEAN=0)!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
