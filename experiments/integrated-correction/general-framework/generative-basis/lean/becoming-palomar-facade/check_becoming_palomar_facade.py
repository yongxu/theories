#!/usr/bin/env python3
"""AFP1 verifier for BecomingPalomarFacade: static hygiene, -j1 Lean 4.30.0-rc2 build, 0-axiom audit, Challenge alignment, and tamper suite."""
from __future__ import annotations

import argparse
import ast
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
PACKAGE = "BecomingPalomarFacade"
RECEIPT_FILE = HERE / "becoming-palomar-facade-verification.json"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"

SCOPE = (
    "BecomingPalomarFacade (Row AFP1, 0-axiom Init-only L1-discrete transverse-bridge): "
    "Palomar-format Challenge/Solution contract facade (attributed to PalomarRegistry/PalomarTemplate, "
    "Apache-2.0) exposing 14 headline theorems directly from Becoming.Kernel.{Modal, DissipativeOpen, "
    "Enriched, Diagonal} and Becoming.FinitePrefixFirewall across P1 (quotient blindness, window "
    "coarsening, exact contextual summaries), P2 (Modal.Gfp step viability, carrier-polymorphic cyclic "
    "dissipative invariance, VSimulation absorbing radius transfer), P3 (crossed-context anti-ranking, "
    "monotone scalar collapse), P4 (Lawvere diagonal unsaid, open unfolding non-return), and Dual "
    "Non-Entailment firewalls (FinitePrefixFirewall and ParamIndep.cannot_entail). "
    "Not proved and outside this package (Rule 2 limitations): empirical premise satisfaction on real "
    "systems; eternal certification from finite logs (NEVER_CERTIFIED_BY_FINITE_LOGS); or normative "
    "entailment from pure dynamics."
)

MODULES = [
    ("BecomingPalomarFacade", "becoming-palomar-facade/BecomingPalomarFacade.lean"),
]

ALLOWED_ROOT_IMPORTS = {
    "Becoming",
    "GenerativeCore",
    "BecomingPalomarFacade",
}

MARKET_WORDS = {
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "revenue", "tax", "taxes", "money",
    "dollar", "dollars", "pay", "pays", "paid", "paying", "payment",
}

FORBIDDEN_ENV_TOKENS = ("sorry", "admit", "native_decide")
AXIOM_DECL_RE = re.compile(r"^\s*(?:private\s+)?axiom\s+", re.M)
HEADER_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure)\s+([^\s:(\[{⦃]+)"
)
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*([A-Za-z0-9_.«»]*)")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.«»]+))?\s*$")
AXIOMS_OUT_RE = re.compile(r"^'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain_bin = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if toolchain_bin.is_file():
        return str(toolchain_bin)
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run([elan, "which", "lean"], capture_output=True, text=True, check=False)
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    lean = shutil.which("lean")
    if lean:
        return lean
    raise RuntimeError("Could not locate Lean binary")


def find_becoming_olean_dir() -> Path:
    candidates: list[Path] = []
    local_lake = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    candidates.append(local_lake)
    res = subprocess.run(
        ["git", "-C", str(LEAN_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0 and res.stdout.strip():
        common = Path(res.stdout.strip())
        if not common.is_absolute():
            common = (LEAN_ROOT / common).resolve()
        repo_main = common.parent
        candidates.append(
            repo_main
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / ".lake"
            / "build"
            / "lib"
            / "lean"
        )
    for cand in candidates:
        if (
            (cand / "Becoming" / "Kernel" / "Modal.olean").is_file()
            and (cand / "Becoming" / "Kernel" / "Enriched.olean").is_file()
            and (cand / "Becoming" / "FinitePrefixFirewall.olean").is_file()
        ):
            return cand
    raise RuntimeError("Could not locate precompiled Becoming .olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    bin_path = Path(lean_bin).resolve()
    cand = bin_path.parent.parent / "lib" / "lean"
    if cand.is_dir():
        return cand
    return None


def _strip_comments_lexical(text: str) -> str:
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def _discover_core_sources() -> dict[str, Path]:
    src_map: dict[str, Path] = {}
    src_roots = [
        LEAN_ROOT / "becoming",
        LEAN_ROOT / "deeper",
        LEAN_ROOT / "inquiry-root",
        LEAN_ROOT / "inquiry-root" / "sufficiency",
        LEAN_ROOT / "conditional",
        LEAN_ROOT,
    ]
    for root_dir in src_roots:
        if not root_dir.is_dir():
            continue
        for p in sorted(root_dir.rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            if root_dir == LEAN_ROOT and p.parent != LEAN_ROOT:
                continue
            rel = p.relative_to(root_dir)
            mod = ".".join(rel.with_suffix("").parts)
            src_map.setdefault(mod, p)
    return src_map


def prepare_becoming_deps(
    pkg_dir: Path,
    out_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    stdlib_dir: Path | None,
) -> list[str]:
    repo_main_lean = becoming_oleans.parents[3]
    src_map = _discover_core_sources()
    own_mods = {m for m, _ in MODULES}
    deps: dict[str, list[str]] = {}

    def parse_deps(mod: str, src_override: Path | None = None) -> None:
        if mod in deps or mod.startswith(("Init", "Std", "Lean", "Mathlib")):
            return
        src = src_override or src_map.get(mod)
        if src is None or not src.is_file():
            deps[mod] = []
            return
        txt = _strip_comments_lexical(src.read_text(encoding="utf-8"))
        imps = [
            i.replace("«", "").replace("»", "")
            for i in re.findall(r"\bimport\s+(?:all\s+)?([\w.«»]+)", txt)
        ]
        deps[mod] = [i for i in imps if not i.startswith(("Init", "Std", "Lean", "Mathlib"))]
        for i in deps[mod]:
            parse_deps(i)

    for mod_name, rel_from_lean_root in MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        parse_deps(mod_name, pkg_dir / rel_in_pkg)

    modal_ol = becoming_oleans / "Becoming" / "Kernel" / "Modal.olean"
    cutoff = (modal_ol.stat().st_mtime - 600.0) if modal_ol.is_file() else 0.0
    need: dict[str, bool] = {}
    build_order: list[tuple[str, Path]] = []

    def compute_need(mod: str) -> bool:
        if mod in need:
            return need[mod]
        child_flags = [compute_need(d) for d in deps.get(mod, [])]
        if mod in own_mods:
            need[mod] = False
            return False
        ol = becoming_oleans / (mod.replace(".", "/") + ".olean")
        stale = not ol.is_file()
        if not stale and cutoff:
            if ol.stat().st_mtime < cutoff:
                stale = True
            elif mod in src_map:
                rel_path = src_map[mod].relative_to(LEAN_ROOT)
                main_src = repo_main_lean / rel_path
                if main_src.is_file() and ol.stat().st_mtime < main_src.stat().st_mtime:
                    stale = True
        need[mod] = stale or any(child_flags)
        if need[mod] and mod in src_map:
            build_order.append((mod, src_map[mod]))
        return need[mod]

    for m in own_mods:
        compute_need(m)

    shutil.copytree(becoming_oleans, out_dir, dirs_exist_ok=True)
    if not build_order:
        return []

    path_parts = [str(out_dir)]
    if stdlib_dir is not None:
        path_parts.append(str(stdlib_dir))
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(path_parts)
    env["LEAN_NUM_THREADS"] = "1"
    errors: list[str] = []
    seen: set[str] = set()
    for mod, src in build_order:
        if mod in seen:
            continue
        seen.add(mod)
        olean_out = out_dir / (mod.replace(".", "/") + ".olean")
        olean_out.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-o", str(olean_out), str(src)],
            cwd=str(LEAN_ROOT),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            errors.append(f"Dep compile failed for {mod}: {proc.stderr.strip() or proc.stdout.strip()}")
            break
    return errors


def extract_theorem_signatures(text: str) -> dict[str, str]:
    """Extract normalized theorem signatures (up to `:=`) by short name, stripping comments."""
    cleaned = _strip_comments_lexical(text)
    lines = cleaned.splitlines()
    sigs: dict[str, str] = {}
    i = 0
    while i < len(lines):
        m = re.match(r"^\s*theorem\s+([^\s:(\[{⦃]+)(.*)$", lines[i])
        if m:
            name = m.group(1)
            parts = [m.group(2)]
            j = i + 1
            while j < len(lines) and ":=" not in parts[-1]:
                parts.append(lines[j])
                if ":=" in lines[j]:
                    break
                j += 1
            joined = " ".join(parts)
            sig = joined.split(":=", 1)[0]
            sig = re.sub(r"\s+", " ", sig).strip()
            sigs[name] = sig
            i = j + 1
        else:
            i += 1
    return sigs


def scan_module(rel_path: str, text: str) -> dict:
    errors: list[str] = []
    if PATH_LEAK in text:
        errors.append(f"{rel_path}: absolute home path leak")
    if AXIOM_DECL_RE.search(text):
        errors.append(f"{rel_path}: axiom declaration found")
    for tok in FORBIDDEN_ENV_TOKENS:
        if re.search(rf"\b{tok}\b", text):
            errors.append(f"{rel_path}: forbidden token `{tok}`")
    for word in re.findall(r"[A-Za-z]+", text):
        if word.lower() in MARKET_WORDS:
            errors.append(f"{rel_path}: forbidden market word `{word}`")

    imports: list[str] = []
    for line in text.splitlines():
        im = HEADER_IMPORT_RE.match(line)
        if im:
            mod = im.group(1)
            imports.append(mod)
            top = mod.split(".")[0]
            if top not in ALLOWED_ROOT_IMPORTS:
                errors.append(f"{rel_path}: disallowed import `{mod}`")

    scope_stack: list[tuple[str, str]] = []
    authored: dict[str, str] = {}
    thm_count = 0
    def_count = 0
    type_count = 0
    for line in text.splitlines():
        sm = SCOPE_OPEN_RE.match(line)
        if sm:
            scope_stack.append((sm.group(1), sm.group(2)))
            continue
        em = SCOPE_END_RE.match(line)
        if em:
            if scope_stack:
                scope_stack.pop()
            continue
        dm = DECL_RE.match(line)
        if dm:
            kind, short = dm.group(1), dm.group(2)
            ns_parts = [name for typ, name in scope_stack if typ == "namespace" and name]
            qual = ".".join(ns_parts + [short]) if ns_parts else short
            authored[qual] = kind
            if kind in ("theorem", "lemma"):
                thm_count += 1
            elif kind in ("def", "abbrev"):
                def_count += 1
            else:
                type_count += 1

    return {
        "errors": errors,
        "header_imports": imports,
        "authored": authored,
        "theorem_count": thm_count,
        "def_count": def_count,
        "type_count": type_count,
    }


def compile_and_audit(
    pkg_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    prepped_deps_dir: Path | None = None,
) -> dict:
    errors: list[str] = []
    module_records: dict[str, dict] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0

    # Check Challenge.lean.template vs BecomingPalomarFacade.lean alignment
    tmpl_path = pkg_dir / "Challenge.lean.template"
    sol_path = pkg_dir / "BecomingPalomarFacade.lean"
    if not tmpl_path.is_file():
        errors.append("Missing Challenge.lean.template")
    elif not sol_path.is_file():
        errors.append("Missing BecomingPalomarFacade.lean")
    else:
        tmpl_sigs = extract_theorem_signatures(tmpl_path.read_text(encoding="utf-8"))
        sol_sigs = extract_theorem_signatures(sol_path.read_text(encoding="utf-8"))
        if set(tmpl_sigs) != set(sol_sigs):
            errors.append(
                f"Challenge/Solution theorem set mismatch: {sorted(set(tmpl_sigs) ^ set(sol_sigs))}"
            )
        else:
            for k in sorted(tmpl_sigs):
                if tmpl_sigs[k] != sol_sigs[k]:
                    errors.append(f"Signature mismatch on {k}:\n  challenge={tmpl_sigs[k]}\n  solution ={sol_sigs[k]}")

    stdlib_dir = find_lean_stdlib_dir(lean_bin)
    with tempfile.TemporaryDirectory(prefix="afp1_palomar_build_") as tmp:
        out_dir = Path(tmp)
        if prepped_deps_dir is not None and prepped_deps_dir.is_dir():
            shutil.copytree(prepped_deps_dir, out_dir, dirs_exist_ok=True)
            dep_errors = []
        else:
            dep_errors = prepare_becoming_deps(pkg_dir, out_dir, lean_bin, becoming_oleans, stdlib_dir)
        errors.extend(dep_errors)

        path_parts = [str(out_dir)]
        if stdlib_dir is not None:
            path_parts.append(str(stdlib_dir))
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(path_parts)
        env["LEAN_NUM_THREADS"] = "1"

        all_authored: list[tuple[str, str, str]] = []
        for mod_name, rel_from_lean_root in MODULES:
            rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
            src_path = pkg_dir / rel_in_pkg
            if not src_path.is_file():
                errors.append(f"Missing source file: {rel_from_lean_root}")
                continue
            text = src_path.read_text(encoding="utf-8")
            scan = scan_module(rel_from_lean_root, text)
            errors.extend(scan["errors"])
            digest = sha256(src_path)
            source_paths[mod_name] = rel_from_lean_root
            source_sha256[mod_name] = digest

            if not dep_errors:
                olean_out = out_dir / (mod_name.replace(".", "/") + ".olean")
                olean_out.parent.mkdir(parents=True, exist_ok=True)
                proc = subprocess.run(
                    [lean_bin, "-DwarningAsError=true", "-o", str(olean_out), str(src_path)],
                    cwd=str(pkg_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc.returncode != 0:
                    errors.append(
                        f"Lean compile failed for {mod_name}: {proc.stderr.strip() or proc.stdout.strip()}"
                    )
            for decl_name, kind in scan["authored"].items():
                all_authored.append((mod_name, decl_name, kind))

            module_records[mod_name] = {
                "file": rel_from_lean_root,
                "sha256": digest,
                "header_imports": scan["header_imports"],
                "authored": {},
                "authored_def_count": scan["def_count"],
                "authored_theorem_count": scan["theorem_count"],
                "authored_type_count": scan["type_count"],
                "union_axioms": [],
            }
            total_thms += scan["theorem_count"]
            total_defs += scan["def_count"]
            total_types += scan["type_count"]

        if not errors and all_authored:
            audit_file = out_dir / "_AxiomAudit.lean"
            audit_lines = ["import BecomingPalomarFacade", ""]
            for _, decl_name, _ in all_authored:
                audit_lines.append(f"#print axioms {decl_name}")
            audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
            proc = subprocess.run(
                [lean_bin, "-DwarningAsError=false", str(audit_file)],
                cwd=str(pkg_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                errors.append(f"Axiom audit failed: {proc.stderr.strip() or proc.stdout.strip()}")
            else:
                parsed: dict[str, list[str]] = {}
                for line in (proc.stdout + "\n" + proc.stderr).splitlines():
                    m = AXIOMS_OUT_RE.match(line.strip())
                    if m:
                        name = m.group(1)
                        if m.group(2) == "does not depend on any axioms":
                            parsed[name] = []
                        else:
                            axs = [a.strip() for a in m.group(3).split(",") if a.strip()]
                            parsed[name] = axs
                for mod_name, decl_name, kind in all_authored:
                    if decl_name not in parsed:
                        errors.append(f"Missing #print axioms entry for {decl_name}")
                        continue
                    axs = parsed[decl_name]
                    if axs:
                        errors.append(f"{decl_name} depends on non-empty axioms {axs}")
                    module_records[mod_name]["authored"][decl_name] = {
                        "axioms": axs,
                        "kind": kind,
                    }

    return {
        "errors": errors,
        "modules": module_records,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "counts": {
            "theorem": total_thms,
            "def": total_defs,
            "type": total_types,
            "total": total_thms + total_defs + total_types,
        },
    }


def scan_owned_deliverables(pkg_dir: Path) -> list[str]:
    """Verify zero assert statements in Python, zero PATH_LEAK, zero MARKET_WORDS, and explicit boundaries."""
    errors: list[str] = []
    py_files = [
        "check_becoming_palomar_facade.py",
        "test_becoming_palomar_facade_tampers.py",
        "extract_olean_skeleton.py",
        "external_kernel_replay.py",
    ]
    for fname in py_files:
        p = pkg_dir / fname
        if not p.is_file():
            errors.append(f"Missing Python script: {fname}")
            continue
        txt = p.read_text(encoding="utf-8")
        if PATH_LEAK in txt:
            errors.append(f"{fname}: absolute home path leak")
        tree = ast.parse(txt, filename=fname)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                errors.append(f"{fname}: forbidden Python assert at line {node.lineno}")
        if fname in ("extract_olean_skeleton.py", "external_kernel_replay.py"):
            for word in re.findall(r"[A-Za-z]+", txt):
                if word.lower() in MARKET_WORDS:
                    errors.append(f"{fname}: forbidden market word `{word}`")

    doc_and_data = [
        "README.md",
        "MINIMAL-SKELETON.md",
        "olean-skeleton.json",
        "external-kernel-replay.json",
        "comparator.json",
        "formalization.yaml",
    ]
    for fname in doc_and_data:
        p = pkg_dir / fname
        if not p.is_file():
            errors.append(f"Missing deliverable file: {fname}")
            continue
        txt = p.read_text(encoding="utf-8")
        if PATH_LEAK in txt:
            errors.append(f"{fname}: absolute home path leak")
        for word in re.findall(r"[A-Za-z]+", txt):
            if word.lower() in MARKET_WORDS:
                errors.append(f"{fname}: forbidden market word `{word}`")

    for req_file in ("README.md", "MINIMAL-SKELETON.md", "olean-skeleton.json", "external-kernel-replay.json"):
        p = pkg_dir / req_file
        if p.is_file():
            txt = p.read_text(encoding="utf-8")
            if "NEVER_CERTIFIED_BY_FINITE_LOGS" not in txt or "验 ⊭" not in txt:
                errors.append(f"{req_file}: missing explicit 验 ⊭ (NEVER_CERTIFIED_BY_FINITE_LOGS) boundary")
            if "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS" not in txt or "独 ⊭" not in txt:
                errors.append(f"{req_file}: missing explicit 独 ⊭ (NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS) boundary")
    return errors


def _load_sibling_module(name: str, filename: str):
    path = HERE / filename
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load {filename}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run_tamper_suite(
    pkg_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    prepped_deps_dir: Path | None = None,
) -> dict[str, str]:
    tamper_mod_path = pkg_dir / "test_becoming_palomar_facade_tampers.py"
    if not tamper_mod_path.is_file():
        return {"tamper_suite_present": "failed: missing test_becoming_palomar_facade_tampers.py"}
    mod = _load_sibling_module("afp1_palomar_tampers", "test_becoming_palomar_facade_tampers.py")
    return mod.run_all_controls(
        pkg_dir=pkg_dir,
        lean_bin=lean_bin,
        becoming_oleans=becoming_oleans,
        prepped_deps_dir=prepped_deps_dir,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify BecomingPalomarFacade Lean package.")
    parser.add_argument("--with-tampers", action="store_true", help="Run negative tamper controls.")
    parser.add_argument("--check-only", action="store_true", help="Check existing receipt against disk hashes.")
    args = parser.parse_args()

    if args.check_only:
        if not RECEIPT_FILE.is_file():
            print("FAIL: missing verification receipt", file=sys.stderr)
            return 1
        data = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        for mod_name, rel in data.get("source_paths", {}).items():
            f = LEAN_ROOT / rel
            if not f.is_file() or sha256(f) != data.get("source_sha256", {}).get(mod_name):
                print(f"FAIL: stale or missing source {rel}", file=sys.stderr)
                return 1
        for fname, digest in data.get("checker_files", {}).items():
            f = HERE / fname
            if not f.is_file() or sha256(f) != digest:
                print(f"FAIL: stale or missing checker file {fname}", file=sys.stderr)
                return 1
        for fname, digest in data.get("generated_artifacts", {}).items():
            f = HERE / fname
            if not f.is_file() or sha256(f) != digest:
                print(f"FAIL: stale or missing artifact {fname}", file=sys.stderr)
                return 1
        print(json.dumps({"status": data.get("status"), "counts": data.get("counts")}, indent=2))
        return 0 if data.get("status") == "passed" else 1

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    stdlib_dir = find_lean_stdlib_dir(lean_bin)

    with tempfile.TemporaryDirectory(prefix="afp1_shared_deps_") as deps_tmp:
        prepped_deps_dir = Path(deps_tmp)
        dep_errors = prepare_becoming_deps(HERE, prepped_deps_dir, lean_bin, becoming_oleans, stdlib_dir)
        if dep_errors:
            print(json.dumps({"status": "failed", "errors": dep_errors}, indent=2), file=sys.stderr)
            return 1

        audit = compile_and_audit(HERE, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir)
        if audit["errors"]:
            print(json.dumps({"status": "failed", "errors": audit["errors"]}, indent=2), file=sys.stderr)
            return 1

        skeleton_mod = _load_sibling_module("afp1_extract_skeleton", "extract_olean_skeleton.py")
        skeleton_res = skeleton_mod.run_skeleton_extraction(
            pkg_dir=HERE,
            lean_bin=lean_bin,
            becoming_oleans=becoming_oleans,
            prepped_deps_dir=prepped_deps_dir,
            write_outputs=True,
        )
        if skeleton_res["status"] != "passed":
            print(json.dumps({"status": "failed", "skeleton_errors": skeleton_res["errors"]}, indent=2), file=sys.stderr)
            return 1

        replay_mod = _load_sibling_module("afp1_external_replay", "external_kernel_replay.py")
        replay_res = replay_mod.run_external_replay(
            pkg_dir=HERE,
            lean_bin=lean_bin,
            becoming_oleans=becoming_oleans,
            prepped_deps_dir=prepped_deps_dir,
            write_receipt=True,
        )
        if replay_res["status"] != "passed":
            print(json.dumps({"status": "failed", "replay_errors": replay_res["errors"]}, indent=2), file=sys.stderr)
            return 1

        hygiene_errors = scan_owned_deliverables(HERE)
        if hygiene_errors:
            print(json.dumps({"status": "failed", "hygiene_errors": hygiene_errors}, indent=2), file=sys.stderr)
            return 1

        tests_map: dict[str, str] = {
            "zero_axiom_audit": "passed",
            "compile_warning_as_error": "passed",
            "challenge_solution_signature_alignment": "passed",
            "gate3b_gate3c_static": "passed",
            "olean_skeleton_extraction": "passed",
            "external_or_fresh_kernel_replay": "passed",
            "deliverable_hygiene_no_assert_no_market_no_path_leak": "passed",
        }
        tampers_checked = False
        if args.with_tampers:
            tampers_checked = True
            tamper_results = run_tamper_suite(
                HERE, lean_bin, becoming_oleans, prepped_deps_dir=prepped_deps_dir
            )
            tests_map.update(tamper_results)
            bad = {k: v for k, v in tamper_results.items() if v != "passed"}
            if bad:
                print(json.dumps({"status": "failed", "tamper_failures": bad}, indent=2), file=sys.stderr)
                return 1

    checker_hashes = {
        "check_becoming_palomar_facade.py": sha256(HERE / "check_becoming_palomar_facade.py"),
    }
    for extra_py in (
        "test_becoming_palomar_facade_tampers.py",
        "extract_olean_skeleton.py",
        "external_kernel_replay.py",
    ):
        p = HERE / extra_py
        if p.is_file():
            checker_hashes[extra_py] = sha256(p)

    artifact_hashes = {}
    for art in ("olean-skeleton.json", "MINIMAL-SKELETON.md", "external-kernel-replay.json"):
        p = HERE / art
        if p.is_file():
            artifact_hashes[art] = sha256(p)

    skel_payload = skeleton_res["payload"]
    rep_payload = replay_res["payload"]

    receipt = {
        "schema_version": 4,
        "package": PACKAGE,
        "row": "AFP1",
        "status": "passed",
        "toolchain": TOOLCHAIN,
        "allowed_axioms": [],
        "zero_axiom_modules": [m for m, _ in MODULES],
        "scope": SCOPE,
        "epistemic_boundaries": {
            "verify_non_entailment": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "ought_non_entailment": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        },
        "tampers_checked": tampers_checked,
        "counts": audit["counts"],
        "skeleton_summary": {
            "total_closure_constant_count": skel_payload["closure_summary"]["total_closure_constant_count"],
            "minimal_core_constant_count": skel_payload["closure_summary"]["minimal_core_constant_count"],
            "minimal_core_module_count": skel_payload["core_comparison"]["minimal_core_module_count"],
            "minimal_core_modules": skel_payload["core_comparison"]["minimal_core_modules"],
            "full_core_module_count": skel_payload["core_comparison"]["full_core_module_count"],
            "full_core_declaration_count": skel_payload["core_comparison"]["full_core_declaration_count"],
            "module_ratio_vs_full_core": skel_payload["core_comparison"]["module_ratio_vs_full_core"],
            "constant_ratio_vs_full_core_decls": skel_payload["core_comparison"]["constant_ratio_vs_full_core_decls"],
            "shared_spine_count": skel_payload["dominator_tree"]["shared_spine_count"],
        },
        "external_binaries_status": rep_payload["external_binaries_status"],
        "external_replay_executed": rep_payload["external_replay_executed"],
        "replay_mode": rep_payload["replay_mode"],
        "modules": audit["modules"],
        "source_paths": audit["source_paths"],
        "source_sha256": audit["source_sha256"],
        "checker_files": checker_hashes,
        "generated_artifacts": artifact_hashes,
        "tests": tests_map,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
    }
    RECEIPT_FILE.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({
        "status": "passed",
        "counts": audit["counts"],
        "skeleton_summary": receipt["skeleton_summary"],
        "external_binaries_status": receipt["external_binaries_status"],
        "external_replay_executed": receipt["external_replay_executed"],
        "replay_mode": receipt["replay_mode"],
        "tampers_checked": tampers_checked,
        "tests": tests_map,
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
        "receipt_sha256": sha256(RECEIPT_FILE),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
