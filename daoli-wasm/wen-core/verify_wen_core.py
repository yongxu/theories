#!/usr/bin/env python3
"""WEN7 unified verification & static/live Lean audit runner (`verify_wen_core.py`).

Supports `--no-lean` (or `EXACT_LEAN=0`) to skip invoking `lean` while running all
dual-kernel WASM, cone-pruning, cross-module tamper, zero-duplication, and static
Lean equivalence checks. Note: uses explicit `if not ...: raise AssertionError(...)`
instead of Python `assert` so `-O` (`python3 -B -O`) never skips any gate.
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

HERE = pathlib.Path(__file__).resolve().parent
DAOLI_WASM = HERE.parent
REPO_ROOT = DAOLI_WASM.parent
WEN_CORE = HERE
WEN_BECOMING = DAOLI_WASM / "wen-becoming"
WEN_EXPORT = DAOLI_WASM / "wen-equivalence" / "WenCoreExport"
WEN_EQUIV = DAOLI_WASM / "wen-equivalence" / "WenCoreEquiv"
BECOMING_LEAN = next(
    (
        p
        for p in (
            REPO_ROOT / "formal" / "becoming" / "Becoming",
            REPO_ROOT / "formal" / "Becoming",
            REPO_ROOT
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / "becoming"
            / "Becoming",
        )
        if p.is_dir()
    ),
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
    / "Becoming",
)

FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
FROZEN_KERNEL_BYTES = 178251
WEN_KERNEL_BYTES = 194449
ARENA_LIMIT = 16 * 1024 * 1024
SPINE_ARENA_LIMIT = 12 * 1024 * 1024

MODULES = [
    {
        "entry": "素序",
        "path": "素序.wen",
        "export": None,
        "equiv": None,
        "expected_thms": 0,
        "namespaces": [],
        "becoming_files": [],
        "required_imports": [],
        "baseline_wen": None,
        "baseline_lean": "Prelude.lean",
        "arena_limit": ARENA_LIMIT,
    },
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
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "二存耗",
        "path": "二存耗.wen",
        "export": "P2PersistenceExport.lean",
        "equiv": "P2PersistenceEquiv.lean",
        "expected_thms": 27,
        "namespaces": [
            "Becoming.Kernel.Modal",
            "Becoming.Iteration",
            "Becoming.Kernel.DissipativeOpen",
            "Becoming.Kernel.Enriched",
            "Becoming.Kernel.FiniteCounting",
            "Becoming",
        ],
        "becoming_files": [
            "Kernel/Modal.lean",
            "Kernel/PredicateIteration.lean",
            "Kernel/DissipativeOpen.lean",
            "Kernel/Enriched.lean",
            "Kernel/FiniteCounting.lean",
            "Prelude.lean",
        ],
        "required_imports": ["素序", "一观盲"],
        "baseline_wen": None,
        "baseline_lean": "Kernel/PredicateIteration.lean",
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "三合阻",
        "path": "三合阻.wen",
        "export": "P3GluingExport.lean",
        "equiv": "P3GluingEquiv.lean",
        "expected_thms": 6,
        "namespaces": [
            "Becoming.Kernel.Enriched",
            "Becoming.Kernel.FiniteCounting",
            "Becoming",
        ],
        "becoming_files": [
            "Kernel/Enriched.lean",
            "Kernel/FiniteCounting.lean",
            "Prelude.lean",
        ],
        "required_imports": ["素序"],
        "baseline_wen": None,
        "baseline_lean": "Kernel/Enriched.lean",
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "三合阻下",
        "path": "三合阻下.wen",
        "export": "P3GluingCrtExport.lean",
        "equiv": "P3GluingCrtEquiv.lean",
        "expected_thms": 2,
        "namespaces": ["Becoming.Kernel.FiniteCounting", "Becoming.CoreHelpers", "Becoming"],
        "becoming_files": ["Kernel/FiniteCounting.lean", "CoreHelpers.lean", "Prelude.lean"],
        "required_imports": ["素序", "三合阻"],
        "baseline_wen": None,
        "baseline_lean": "Kernel/FiniteCounting.lean",
        "arena_limit": ARENA_LIMIT,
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
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "素核总纲",
        "path": "素核总纲.wen",
        "export": "CoreSpineExport.lean",
        "equiv": None,
        "expected_thms": 0,
        "namespaces": [],
        "becoming_files": [],
        "required_imports": ["素序", "一观盲", "二存耗", "三合阻", "四展开"],
        "baseline_wen": None,
        "baseline_lean": None,
        "arena_limit": SPINE_ARENA_LIMIT,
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
        "arena_limit": ARENA_LIMIT,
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
        "arena_limit": ARENA_LIMIT,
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
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "导/迭核导",
        "path": "导/迭核导.wen",
        "export": "DerivePredIterExport.lean",
        "equiv": "DerivePredIterEquiv.lean",
        "expected_thms": 26,
        "namespaces": ["Becoming.Iteration", "Becoming.Kernel.Modal", "Becoming"],
        "becoming_files": [
            "Kernel/PredicateIteration.lean",
            "Kernel/Modal.lean",
            "Prelude.lean",
            "CoreHelpers.lean",
        ],
        "required_imports": ["素序", "一观盲", "二存耗"],
        "baseline_wen": "迭核.wen",
        "baseline_lean": "Kernel/PredicateIteration.lean",
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "导/存核导",
        "path": "导/存核导.wen",
        "export": "DeriveViabilityExport.lean",
        "equiv": "DeriveViabilityEquiv.lean",
        "expected_thms": 14,
        "namespaces": [
            "Becoming.Viability",
            "Becoming.Iteration",
            "Becoming.Kernel.Modal",
            "Becoming",
        ],
        "becoming_files": [
            "Viability.lean",
            "Frame.lean",
            "CommonResponse.lean",
            "Kernel/PredicateIteration.lean",
            "Kernel/Modal.lean",
            "Prelude.lean",
        ],
        "required_imports": ["素序", "一观盲", "二存耗"],
        "baseline_wen": "存核.wen",
        "baseline_lean": "Viability.lean",
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "导/耗散导",
        "path": "导/耗散导.wen",
        "export": "DeriveDissipativeExport.lean",
        "equiv": "DeriveDissipativeEquiv.lean",
        "expected_thms": 23,
        "namespaces": [
            "Becoming.Kernel.DissipativeOpen",
            "Becoming.Kernel.Modal",
            "Becoming",
        ],
        "becoming_files": [
            "Kernel/DissipativeOpen.lean",
            "Kernel/Modal.lean",
            "Prelude.lean",
        ],
        "required_imports": ["素序", "一观盲", "二存耗"],
        "baseline_wen": "耗散.wen",
        "baseline_lean": "Kernel/DissipativeOpen.lean",
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "导/合阻导",
        "path": "导/合阻导.wen",
        "export": "DeriveEnrichedExport.lean",
        "equiv": "DeriveEnrichedEquiv.lean",
        "expected_thms": 14,
        "namespaces": ["Becoming.Kernel.Enriched", "Becoming"],
        "becoming_files": ["Kernel/Enriched.lean", "Prelude.lean"],
        "required_imports": ["素序", "三合阻"],
        "baseline_wen": "合阻.wen",
        "baseline_lean": "Kernel/Enriched.lean",
        "arena_limit": ARENA_LIMIT,
    },
    {
        "entry": "导/限计导",
        "path": "导/限计导.wen",
        "export": "DeriveCountingExport.lean",
        "equiv": "DeriveCountingEquiv.lean",
        "expected_thms": 26,
        "namespaces": ["Becoming.Kernel.FiniteCounting", "Becoming.CoreHelpers", "Becoming"],
        "becoming_files": ["Kernel/FiniteCounting.lean", "CoreHelpers.lean", "Prelude.lean"],
        "required_imports": ["素序", "三合阻"],
        "baseline_wen": "限计.wen",
        "baseline_lean": "Kernel/FiniteCounting.lean",
        "arena_limit": ARENA_LIMIT,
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
    "da_assoc",
    "da_comm",
    "da_congr",
    "da_le_add",
    "pred_le_of_succ_le",
    "le_of_add_le_add_left",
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
]

FORBIDDEN_P1_SYMBOLS = [
    "Box",
    "Closed",
    "Respecting",
    "StepRel",
    "FiberDecode",
    "ContextEq",
    "ExactSummary",
    "QuotRel",
    "ParamIndep",
    "FiberSplit",
    "BestSound",
]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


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
        if s.startswith("--") or s.startswith("//") or s.startswith("注"):
            continue
        code += 1
    return len(raw), code


def count_wen_thms(path: pathlib.Path) -> int:
    txt = path.read_text(encoding="utf-8")
    return len(re.findall(r"(?m)^\s*律\s+", txt))


def audit_wen_duplication() -> None:
    for m in MODULES:
        p = WEN_CORE / m["path"]
        check(p.is_file(), f"missing {m['path']}")
        txt = p.read_text(encoding="utf-8")
        lines = [
            l.strip()
            for l in txt.splitlines()
            if l.strip()
            and not l.strip().startswith("--")
            and not l.strip().startswith("//")
            and not l.strip().startswith("注")
        ]
        if m["entry"] == "素序":
            check(bool(lines) and lines[0].startswith("序。"), "素序.wen must start with '序。'")
            continue

        check(bool(lines) and lines[0].startswith("引 素序;"), f"{m['path']} must start with '引 素序;'")
        imports = re.findall(r"(?m)^\s*引\s+([^;]+);", txt)
        for req in m["required_imports"]:
            check(req in imports, f"{m['path']} missing required import '引 {req};'")

        for sym in FORBIDDEN_PRELUDE_SYMBOLS:
            pat = rf"(?m)^\s*(?:定|律|型|构|序)\s+{re.escape(sym)}\b"
            check(not re.search(pat, txt), f"{m['path']} re-declares prelude symbol '{sym}'")

        if m["entry"] != "一观盲":
            for sym in FORBIDDEN_P1_SYMBOLS:
                pat = rf"(?m)^\s*(?:定|律|型|构)\s+{re.escape(sym)}\b"
                check(not re.search(pat, txt), f"{m['path']} re-declares P1 symbol '{sym}'")

    print(f"PASS: mechanical ZERO prelude/P1 duplication across all {len(MODULES)} wen-core modules")


def dotted_variants(name: str) -> list[str]:
    out = [name]
    prefixes = [
        "OrderedScale",
        "DiscreteDissipative",
        "Network",
        "ScaleTube",
        "VSimulation",
        "CutAt",
        "NoReturnAt",
        "Recoverable",
        "Reach",
        "BoundedRankChain",
        "TotalPreorder",
        "Viability",
        "Kernel",
        "Certificate",
        "Closed",
        "ParamIndep",
        "Independent",
        "Unfolds",
        "Says",
        "fc",
    ]
    for p in prefixes:
        if name.startswith(p + "_"):
            out.append(p + "." + name[len(p) + 1 :])
    if name.startswith("fc_"):
        sub = name[3:]
        for p in ("CutAt", "NoReturnAt", "Recoverable"):
            if sub.startswith(p + "_"):
                out.append(p + "." + sub[len(p) + 1 :])
        out.append(sub)
    return out


def collect_becoming_syms(becoming_files: list[str]) -> set[str]:
    syms = set()
    for bf in becoming_files:
        btxt = (BECOMING_LEAN / bf).read_text(encoding="utf-8")
        syms |= set(re.findall(r"(?m)^\s*(?:theorem|def|abbrev|inductive|structure)\s+([^\s:({]+)", btxt))
        syms |= set(re.findall(r"(?m)^\s*\|\s*([A-Za-z0-9_']+)", btxt))
        syms |= set(re.findall(r"(?m)^\s+([A-Za-z0-9_']+)\s*:", btxt))
    return syms


def strip_lean_comments(txt: str) -> str:
    no_block = re.sub(r"/-[\s\S]*?-/", "", txt)
    return re.sub(r"--[^\n]*", "", no_block)


def audit_export_static(export_name: str) -> None:
    exp_path = WEN_EXPORT / export_name
    check(exp_path.is_file(), f"missing export {export_name}")
    txt = strip_lean_comments(exp_path.read_text(encoding="utf-8"))
    check(not re.search(r"\bsorry\b", txt), f"{export_name} contains sorry")
    check(not re.search(r"(?m)^\s*axiom\b", txt), f"{export_name} declares axiom")
    check(not re.search(r"\bMathlib\b", txt), f"{export_name} references Mathlib")


def audit_equiv_file(m: dict) -> dict:
    audit_export_static(m["export"])
    exp_path = WEN_EXPORT / m["export"]
    eqv_path = WEN_EQUIV / m["equiv"]
    check(eqv_path.is_file(), f"missing equiv {m['equiv']}")
    exp_txt = strip_lean_comments(exp_path.read_text(encoding="utf-8"))
    eqv_txt = strip_lean_comments(eqv_path.read_text(encoding="utf-8"))

    check(not re.search(r"\bsorry\b", eqv_txt), f"{m['equiv']} contains sorry")
    check(not re.search(r"(?m)^\s*axiom\b", eqv_txt), f"{m['equiv']} declares axiom")
    check(not re.search(r"\bMathlib\b", eqv_txt), f"{m['equiv']} references Mathlib")

    for tok in (r"\bpropext\b", r"\bfunext\b", r"\bsimp\b", r"\bsimpa\b"):
        check(not re.search(tok, eqv_txt), f"{m['equiv']} contains forbidden token {tok}")

    check("set_option autoImplicit false" in eqv_txt, f"{m['equiv']} missing set_option autoImplicit false")

    wen_w = re.findall(r"(?m)^theorem\s+(\S+_wen_witness)\b", eqv_txt)
    bec_w = re.findall(r"(?m)^theorem\s+(\S+_becoming_witness)\b", eqv_txt)
    eqv_t = re.findall(r"(?m)^theorem\s+(\S+_equiv)\b", eqv_txt)
    p_ax = re.findall(r"(?m)^#print axioms\s+(\S+)", eqv_txt)

    exp_n = m["expected_thms"]
    check(len(wen_w) == exp_n, f"{m['equiv']}: expected {exp_n} _wen_witness, got {len(wen_w)}")
    check(len(bec_w) == exp_n, f"{m['equiv']}: expected {exp_n} _becoming_witness, got {len(bec_w)}")
    check(len(eqv_t) == exp_n, f"{m['equiv']}: expected {exp_n} _equiv, got {len(eqv_t)}")
    check(len(p_ax) >= exp_n, f"{m['equiv']}: too few #print axioms ({len(p_ax)} < {exp_n})")

    blocks = re.split(r"(?m)^(?=theorem\s+\S+_equiv\b)", eqv_txt)
    for blk in blocks:
        if not blk.startswith("theorem "):
            continue
        mm = re.match(r"theorem\s+(\S+)_equiv\b", blk)
        if not mm:
            continue
        pfx = mm.group(1)
        body = blk.split(":=", 1)[1]
        body = re.split(r"(?m)^(?:#print axioms|end\s)", body)[0]
        forbidden = [f"{pfx}_wen_witness", f"{pfx}_becoming_witness"]
        for dv in dotted_variants(pfx):
            forbidden.append(f"DaoliKernelExport.{dv}")
            for ns in m["namespaces"]:
                forbidden.append(f"{ns}.{dv}")
        for tok in forbidden:
            check(
                not re.search(rf"(?<![A-Za-z0-9_.]){re.escape(tok)}(?![A-Za-z0-9_])", body),
                f"{m['equiv']}: {pfx}_equiv cites forbidden '{tok}'",
            )
        check(not re.search(r":=\s*(?:by\s+)?trivial\b", body), f"{m['equiv']}: {pfx}_equiv is trivial")

    exported_syms: set[str] = set()
    cur_ind: str | None = None
    for line in exp_txt.splitlines():
        dm = re.match(r"^(?:theorem|def|inductive|structure)\s+([A-Za-z0-9_'\u4e00-\u9fff]+(?:\.[A-Za-z0-9_'\u4e00-\u9fff]+)?)", line)
        if dm:
            sym = dm.group(1)
            exported_syms.add(sym)
            if line.startswith("inductive ") or line.startswith("structure "):
                cur_ind = sym
                exported_syms.add(f"{sym}.rec")
                exported_syms.add(f"{sym}.noConfusion")
                exported_syms.add(f"{sym}.casesOn")
            else:
                cur_ind = None
            continue
        if cur_ind is not None:
            cm = re.match(r"^\s*\|\s*([A-Za-z0-9_']+)", line)
            if cm:
                exported_syms.add(f"{cur_ind}.{cm.group(1)}")

    bec_syms = collect_becoming_syms(m["becoming_files"])

    for ref in re.findall(r"@?DaoliKernelExport\.([A-Za-z0-9_.]+)", eqv_txt):
        ref = ref.rstrip(".")
        if not ref:
            continue
        check(ref in exported_syms, f"{m['equiv']}: missing export symbol DaoliKernelExport.{ref} in {m['export']}")

    ns_sorted = sorted(m["namespaces"], key=len, reverse=True)
    for line in eqv_txt.splitlines():
        if line.lstrip().startswith(("import ", "open ")):
            continue
        for match in re.finditer(r"@?(Becoming(?:\.[A-Za-z0-9_]+)+)", line):
            full = match.group(1)
            if full in m["namespaces"]:
                continue
            matched_ns = None
            for ns in ns_sorted:
                if full.startswith(ns + "."):
                    matched_ns = ns
                    break
            if not matched_ns:
                if line.lstrip().startswith("import "):
                    continue
                raise AssertionError(f"{m['equiv']}: uncategorized Becoming ref '{full}'")
            rel = full[len(matched_ns) + 1 :]
            candidates = [rel]
            if "." in rel:
                candidates.append(rel.split(".", 1)[1])
                candidates.append(rel.rsplit(".", 1)[0])
                candidates.append(rel.rsplit(".", 1)[1])
            check(
                any(c in bec_syms for c in candidates),
                f"{m['equiv']}: missing Becoming symbol '{full}' (rel={rel}) in {m['becoming_files']}",
            )

    return {"wen": len(wen_w), "bec": len(bec_w), "equiv": len(eqv_t), "axioms": len(p_ax)}


def _resolve_main_root() -> pathlib.Path:
    cp = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=HERE,
        capture_output=True,
        text=True,
        check=True,
    )
    git_common = pathlib.Path(cp.stdout.strip())
    if not git_common.is_absolute():
        git_common = (HERE / git_common).resolve()
    return git_common.parent


def _resolve_wen_artifact(rel_inside: str, dist_name: str | None = None) -> pathlib.Path:
    main_root = _resolve_main_root()
    cands = [DAOLI_WASM / rel_inside]
    if dist_name:
        cands.append(DAOLI_WASM / "web" / "dist" / dist_name)
    for base in (REPO_ROOT, main_root):
        for root_dir in ("wen", "daoli-wasm"):
            cands.append(base / root_dir / rel_inside)
            if dist_name:
                cands.append(base / root_dir / "web" / "dist" / dist_name)
    for cand in cands:
        if cand.is_file():
            return cand
    check(False, f"missing {rel_inside}")
    return DAOLI_WASM / rel_inside


def run_dual_kernel_wasm() -> dict:
    kernel_path = _resolve_wen_artifact("target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm", "daoli_kernel_wasm.wasm")
    elab_path = _resolve_wen_artifact("target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm", "daoli_elab_wasm.wasm")
    wen_kernel_path = _resolve_wen_artifact("web/dist/wen-kernel.wasm", "wen-kernel.wasm")

    k_bytes = kernel_path.read_bytes()
    check(len(k_bytes) == FROZEN_KERNEL_BYTES, f"frozen kernel size {len(k_bytes)} != {FROZEN_KERNEL_BYTES}")
    k_sha = hashlib.sha256(k_bytes).hexdigest()
    check(k_sha == FROZEN_KERNEL_SHA256, f"frozen kernel sha {k_sha} != {FROZEN_KERNEL_SHA256}")

    wk_bytes = wen_kernel_path.read_bytes()
    check(len(wk_bytes) == WEN_KERNEL_BYTES, f"wen-kernel size {len(wk_bytes)} != {WEN_KERNEL_BYTES}")

    js = r"""
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const [elabPath, kPath, wkPath, coreDir, expDir, modsJson] = process.argv.slice(1);
const modsSpec = JSON.parse(modsJson);
const dec = new TextDecoder('utf-8', { fatal: true });

const elabBytes = readFileSync(elabPath);
const kBytes = readFileSync(kPath);
const wkBytes = readFileSync(wkPath);
for (const [n, b] of [['elab', elabBytes], ['kernel', kBytes], ['wen-kernel', wkBytes]]) {
  assert.equal(WebAssembly.validate(b), true, `${n} failed WebAssembly.validate`);
}
const elabMod = new WebAssembly.Module(elabBytes);
const kMod = new WebAssembly.Module(kBytes);
const wkMod = new WebAssembly.Module(wkBytes);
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

const modulesMap = {};
for (const m of modsSpec) {
  modulesMap[m.entry] = readFileSync(`${coreDir}/${m.path}`, 'utf8');
}

function transitiveModules(entry) {
  const out = {};
  const queue = [entry];
  while (queue.length > 0) {
    const cur = queue.shift();
    if (out[cur] !== undefined) continue;
    const src = modulesMap[cur];
    if (src === undefined) throw new Error(`missing module ${cur}`);
    out[cur] = src;
    for (const m of src.matchAll(/^\s*引\s+([^;]+);/gm)) {
      queue.push(m[1].trim());
    }
  }
  return out;
}

const results = [];
const bufs = [];
for (const m of modsSpec) {
  const res = invokeJson(elabMod, 1, {
    entry: m.entry,
    modules: transitiveModules(m.entry),
    export_lean4: false,
  });
  assert.equal(res.ok, true, `${m.entry} elab failed: ${JSON.stringify(res)}`);
  assert.equal(res.verdict, 'PROVED_VERIFIED');
  assert.equal(res.goal_origin, 'daoli-goal');
  assert.equal(res.root_eff?.stratum, 'S1');

  const certBuf = Buffer.from(res.dcert);
  const goalBuf = Buffer.from(res.goal_dcert);
  bufs.push({ entry: m.entry, certBuf, goalBuf });

  const k1 = verifyOp1(kMod, certBuf, goalBuf);
  const w1 = verifyOp1(wkMod, certBuf, goalBuf);
  assert.equal(k1.ok, true, `${m.entry} frozen op1 failed: ${JSON.stringify(k1)}`);
  assert.equal(w1.ok, true, `${m.entry} wen-kernel op1 failed: ${JSON.stringify(w1)}`);
  assert.equal(k1.stratum, 'S1');
  assert.equal(w1.stratum, 'S1');
  assert.equal(k1.root_id, w1.root_id);
  assert.equal(k1.sha256, w1.sha256);
  assert.ok(k1.alloc_bytes < m.arena_limit, `${m.entry} frozen alloc_bytes=${k1.alloc_bytes} >= ${m.arena_limit}`);

  const k2 = invokeJson(kMod, 2, certBuf);
  const w2 = invokeJson(wkMod, 2, certBuf);
  assert.equal(k2.ok, true, `${m.entry} frozen op2 failed`);
  assert.equal(w2.ok, true, `${m.entry} wen-kernel op2 failed`);
  assert.equal(k2.lean4, w2.lean4, `${m.entry} op2 export mismatch across kernels`);
  if (m.export) {
    const diskExport = readFileSync(`${expDir}/${m.export}`, 'utf8');
    assert.equal(k2.lean4, diskExport, `${m.entry} disk export ${m.export} differs from op2 output`);
  }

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

let swap_rejected = 0;
for (let i = 0; i < bufs.length; i++) {
  for (let j = 0; j < bufs.length; j++) {
    if (i === j) continue;
    const kr = verifyOp1(kMod, bufs[i].certBuf, bufs[j].goalBuf);
    const wr = verifyOp1(wkMod, bufs[i].certBuf, bufs[j].goalBuf);
    assert.equal(kr.ok, false, `frozen swap (${bufs[i].entry}, ${bufs[j].entry}) unexpectedly accepted`);
    assert.equal(wr.ok, false, `wen-kernel swap (${bufs[i].entry}, ${bufs[j].entry}) unexpectedly accepted`);
    swap_rejected++;
  }
}

console.log(JSON.stringify({ results, swap_rejected }));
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


def resolve_becoming_olean_dir() -> pathlib.Path:
    cp = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=HERE,
        capture_output=True,
        text=True,
        check=True,
    )
    git_common = pathlib.Path(cp.stdout.strip())
    if not git_common.is_absolute():
        git_common = (HERE / git_common).resolve()
    main_root = git_common.parent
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


def run_live_lean() -> None:
    lean_bin = find_lean()
    olean_dir = resolve_becoming_olean_dir()
    if not olean_dir.is_dir():
        raise FileNotFoundError(f"Prebuilt Becoming .olean directory missing: {olean_dir}")

    with tempfile.TemporaryDirectory(prefix="wen_core_lean_") as tmp:
        tmp_path = pathlib.Path(tmp)
        (tmp_path / "WenCoreExport").mkdir(parents=True, exist_ok=True)
        (tmp_path / "WenCoreEquiv").mkdir(parents=True, exist_ok=True)

        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_THREADS"] = "1"
        env["LEAN_PATH"] = f"{olean_dir}{os.pathsep}{tmp_path}"

        # 1. Standalone CoreSpineExport.lean (Init-only, 0 axioms, 0 sorry)
        spine_src = WEN_EXPORT / "CoreSpineExport.lean"
        spine_olean = tmp_path / "WenCoreExport" / "CoreSpineExport.olean"
        res = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-o", str(spine_olean), str(spine_src)],
            cwd=DAOLI_WASM / "wen-equivalence",
            env=env,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Lean check failed on CoreSpineExport.lean:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
        for line in res.stdout.splitlines():
            check("depends on axioms:" not in line and "uses axioms:" not in line, f"CoreSpineExport axioms: {line}")
        check("does not depend on any axioms" in res.stdout, f"CoreSpineExport missing zero-axiom witness:\n{res.stdout}")
        print("[LEAN PASS] WenCoreExport/CoreSpineExport.lean: 0 axioms, 0 sorry, -DwarningAsError=true")

        # 2. All 13 WenCoreExport + WenCoreEquiv pairs
        for m in MODULES:
            if not m["equiv"]:
                continue
            exp_src = WEN_EXPORT / m["export"]
            exp_olean = tmp_path / "WenCoreExport" / m["export"].replace(".lean", ".olean")
            eqv_src = WEN_EQUIV / m["equiv"]
            for cmd in [
                [lean_bin, "-DwarningAsError=true", "-o", str(exp_olean), str(exp_src)],
                [lean_bin, "-DwarningAsError=true", str(eqv_src)],
            ]:
                r = subprocess.run(
                    cmd,
                    cwd=DAOLI_WASM / "wen-equivalence",
                    env=env,
                    capture_output=True,
                    text=True,
                )
                if r.returncode != 0:
                    raise RuntimeError(f"Lean check failed ({' '.join(cmd)}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
                for line in r.stdout.splitlines():
                    check("depends on axioms:" not in line and "uses axioms:" not in line, f"{m['equiv']} axioms: {line}")
                if cmd[-1] == str(eqv_src):
                    check(
                        "does not depend on any axioms" in r.stdout,
                        f"Expected 'does not depend on any axioms' for {m['equiv']}:\n{r.stdout}",
                    )
            print(f"[LEAN PASS] WenCoreExport/{m['export']} + WenCoreEquiv/{m['equiv']}: 0 axioms, 0 sorry, -DwarningAsError=true")


def main() -> int:
    parser = argparse.ArgumentParser(description="Unified WEN7 verification runner")
    parser.add_argument("--no-lean", action="store_true", help="Skip live Lean 4 compilation")
    args = parser.parse_args()
    skip_lean = args.no_lean or os.environ.get("EXACT_LEAN") == "0"

    audit_wen_duplication()
    audit_export_static("CoreSpineExport.lean")
    equiv_stats = {}
    for m in MODULES:
        if m["equiv"]:
            equiv_stats[m["equiv"]] = audit_equiv_file(m)
    total_equiv = sum(s["equiv"] for s in equiv_stats.values())
    check(total_equiv == 220, f"expected 220 equiv bridges total, got {total_equiv}")
    print(f"PASS: static+symbol audit on CoreSpineExport + 13 WenCoreEquiv files ({total_equiv} theorems total)")

    wasm_out = run_dual_kernel_wasm()
    wasm_stats = wasm_out["results"]
    expected_swaps = len(MODULES) * (len(MODULES) - 1)
    check(
        wasm_out["swap_rejected"] == expected_swaps,
        f"expected {expected_swaps} swap rejections, got {wasm_out['swap_rejected']}",
    )
    print(f"PASS: cross-module goal_dcert swap rejection ({wasm_out['swap_rejected']}/{expected_swaps} pairs rejected on BOTH kernels)")

    print("\n=== Dual-Kernel WASM Verification & Cone-Pruning Summary (All 15 Modules) ===")
    for m, w in zip(MODULES, wasm_stats):
        raw_loc, code_loc = count_lines(WEN_CORE / m["path"])
        thms = count_wen_thms(WEN_CORE / m["path"])
        base_str = ""
        if m["baseline_wen"]:
            b_raw, b_code = count_lines(WEN_BECOMING / m["baseline_wen"])
            b_thms = count_wen_thms(WEN_BECOMING / m["baseline_wen"])
            base_str = f" | vs {m['baseline_wen']}: {b_raw}({b_code}) LOC, {b_thms} thms -> {raw_loc - b_raw:+d} LOC"
        eq_str = f", equiv={equiv_stats[m['equiv']]['equiv']}" if m["equiv"] else ""
        print(
            f"- {m['entry']}: decls {w['total_decls']}->{w['cone_pruned_decls']}, "
            f"dcert={w['dcert_bytes']}B, goal={w['goal_bytes']}B, root={w['root_id']}, "
            f"sha256={w['sha256'][:12]}, k1_alloc={w['k1_alloc']/1024/1024:.2f}MiB ({w['k1_alloc']}B), "
            f"w1_alloc={w['w1_alloc']/1024/1024:.2f}MiB, LOC={raw_loc}({code_loc}), thms={thms}{eq_str}{base_str}"
        )

    subprocess.run(
        ["node", "--no-maglev", str(DAOLI_WASM / "tests" / "test_wen7_module_graph_goal.mjs")],
        cwd=str(REPO_ROOT),
        env=dict(os.environ, EXACT_LEAN="0"),
        check=True,
    )

    if skip_lean:
        print(f"\nPASS: ALL WEN7 checks passed (EXACT_LEAN=0 / --no-lean, 15 modules, {total_equiv} equiv bridges)!")
        return 0

    run_live_lean()
    print(f"\nPASS: ALL WEN7 checks + live Lean 4.30 passed (15 modules, CoreSpine + {total_equiv} equiv bridges, 0 axioms)!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
