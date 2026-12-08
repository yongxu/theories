#!/usr/bin/env python3
"""AFP2 verifier for NativeStructuralBridges: static hygiene, -j1 Lean 4.30.0-rc2 build, 0-axiom audit, Challenge contract alignment, and tamper suite."""
from __future__ import annotations

import argparse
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
PACKAGE = "NativeStructuralBridges"
RECEIPT_FILE = HERE / "native-structural-bridges-verification.json"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"

SCOPE = (
    "NativeStructuralBridges (Row AFP2, 0-axiom Init-only L1-discrete native bridges): "
    "Native first-principles Lean 4 formalization and 0-axiom proofs inside Becoming of the core "
    "logical structures, quantitative bounds, and constructive witnesses distilled from 2026 external "
    "AI formal proofs across 6 submodules: "
    "(1) MemorySampleFunnel (bounded intake horizon lower bound via nat_stretch_balance + noiseless "
    "memory-quotient FiberSplit + nat_pigeonhole_bounded, Family 140); "
    "(2) CyclicPermanence (WeaklyReversible symmetric reachability + PositiveBarrierBox Modal.Gfp "
    "permanence + coupled cyclic positive-slack permanence, Family 149); "
    "(3) SwitchingAndNonuniqueness (conjugacy invariance of past-future switching + coupled parity "
    "cocycle refutation + conserved dissipative branching nonuniqueness, Families 152 & 363); "
    "(4) ConeCompositionObstruction (outer-cone self-squaring split vs entanglement breaking + "
    "zero-slack overloaded binary threshold unsatisfiability, Families 272 & 222); "
    "(5) LocalityAndComplexityFirewalls (incomplete light-cone xorParity blindness + 4 ParamIndep "
    "complexity separation firewalls, Family 274 + Anthropic VP!=VNP / not-ETH); "
    "(6) LimitSubspaceAndTruncation (finite-stage invariant collapse in bilateral Int limit + "
    "finite-moment truncation shadow gap, Anthropic ISP + Family 298); and root bundle + dual "
    "firewalls (FinitePrefixFirewall + ParamIndep). "
    "Not proved and outside this package (Rule 2 limitations): continuous L2-continuous Mathlib PDE, "
    "measure-theoretic spherical Gaussian integrals, Hilbert-space l^2 closure, and unitary QAC0 "
    "bounds; empirical premise satisfaction; eternal safety from finite logs; or normative entailment."
)

MODULES = [
    ("NativeStructuralBridges.MemorySampleFunnel", "native-structural-bridges/NativeStructuralBridges/MemorySampleFunnel.lean"),
    ("NativeStructuralBridges.CyclicPermanence", "native-structural-bridges/NativeStructuralBridges/CyclicPermanence.lean"),
    ("NativeStructuralBridges.SwitchingAndNonuniqueness", "native-structural-bridges/NativeStructuralBridges/SwitchingAndNonuniqueness.lean"),
    ("NativeStructuralBridges.ConeCompositionObstruction", "native-structural-bridges/NativeStructuralBridges/ConeCompositionObstruction.lean"),
    ("NativeStructuralBridges.LocalityAndComplexityFirewalls", "native-structural-bridges/NativeStructuralBridges/LocalityAndComplexityFirewalls.lean"),
    ("NativeStructuralBridges.LimitSubspaceAndTruncation", "native-structural-bridges/NativeStructuralBridges/LimitSubspaceAndTruncation.lean"),
    ("NativeStructuralBridges", "native-structural-bridges/NativeStructuralBridges.lean"),
]

ALLOWED_ROOT_IMPORTS = {
    "Becoming",
    "GenerativeCore",
    "NativeStructuralBridges",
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
            and (cand / "Becoming" / "Kernel" / "DissipativeOpen.olean").is_file()
            and (cand / "Becoming" / "FinitePrefixFirewall.olean").is_file()
        ):
            return cand
    raise RuntimeError("Could not locate precompiled Becoming .olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    cand = Path(lean_bin).resolve().parent.parent / "lib" / "lean"
    return cand if cand.is_dir() else None


def _strip_comments_lexical(text: str) -> str:
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def extract_theorem_signatures(text: str) -> dict[str, str]:
    """Extract normalized theorem signatures (up to top-level `:=` or `|`) by short name."""
    cleaned = _strip_comments_lexical(text)
    lines = cleaned.splitlines()
    sigs: dict[str, str] = {}
    i = 0
    while i < len(lines):
        m = re.match(r"^\s*theorem\s+([^\s:(\[{⦃]+)(.*)$", lines[i])
        if m:
            name = m.group(1)
            parts: list[str] = []
            rest = m.group(2)
            j = i
            while True:
                if ":=" in rest:
                    parts.append(rest.split(":=", 1)[0])
                    break
                if re.match(r"^\s*\|", rest):
                    break
                parts.append(rest)
                j += 1
                if j >= len(lines):
                    break
                rest = lines[j]
            sig = re.sub(r"\s+", " ", " ".join(parts)).strip()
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
            is_private = bool(re.match(r"^\s*(?:@\[[^\]]*\]\s*)*private\s+", line))
            kind, short = dm.group(1), dm.group(2)
            ns_parts = [name for typ, name in scope_stack if typ == "namespace" and name]
            qual = ".".join(ns_parts + [short]) if ns_parts else short
            if not is_private:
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


def check_static(pkg_dir: Path) -> dict:
    errors: list[str] = []
    module_records: dict[str, dict] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    all_sol_sigs: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0

    for mod_name, rel_from_lean_root in MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        src_path = pkg_dir / rel_in_pkg
        if not src_path.is_file():
            errors.append(f"Missing source file: {rel_from_lean_root}")
            continue
        text = src_path.read_text(encoding="utf-8")
        scan = scan_module(rel_from_lean_root, text)
        errors.extend(scan["errors"])
        sigs = extract_theorem_signatures(text)
        all_sol_sigs.update(sigs)
        digest = sha256(src_path)
        source_paths[mod_name] = rel_from_lean_root
        source_sha256[mod_name] = digest
        module_records[mod_name] = {
            "file": rel_from_lean_root,
            "sha256": digest,
            "header_imports": scan["header_imports"],
            "authored": scan["authored"],
            "authored_def_count": scan["def_count"],
            "authored_theorem_count": scan["theorem_count"],
            "authored_type_count": scan["type_count"],
            "union_axioms": [],
        }
        total_thms += scan["theorem_count"]
        total_defs += scan["def_count"]
        total_types += scan["type_count"]

    tmpl_path = pkg_dir / "Challenge.lean.template"
    if not tmpl_path.is_file():
        errors.append("Missing Challenge.lean.template")
    else:
        tmpl_sigs = extract_theorem_signatures(tmpl_path.read_text(encoding="utf-8"))
        if not tmpl_sigs:
            errors.append("Challenge.lean.template defines zero theorems")
        for k, expected_sig in sorted(tmpl_sigs.items()):
            if k not in all_sol_sigs:
                errors.append(f"Missing contract theorem in package: {k}")
            elif all_sol_sigs[k] != expected_sig:
                errors.append(
                    f"Signature mismatch on {k}:\n  challenge={expected_sig}\n  solution ={all_sol_sigs[k]}"
                )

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
        "contract_count": len(tmpl_sigs) if tmpl_path.is_file() else 0,
    }


def compile_and_audit(pkg_dir: Path, lean_bin: str, becoming_oleans: Path) -> dict:
    static = check_static(pkg_dir)
    errors = list(static["errors"])
    module_records = static["modules"]

    stdlib_dir = find_lean_stdlib_dir(lean_bin)
    with tempfile.TemporaryDirectory(prefix="afp2_nsb_build_") as tmp:
        out_dir = Path(tmp)
        shutil.copytree(becoming_oleans, out_dir, dirs_exist_ok=True)
        path_parts = [str(out_dir)]
        if stdlib_dir is not None:
            path_parts.append(str(stdlib_dir))
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(path_parts)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_THREADS"] = "1"

        all_authored: list[tuple[str, str, str]] = []
        for mod_name, rel_from_lean_root in MODULES:
            rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
            src_path = pkg_dir / rel_in_pkg
            if not src_path.is_file():
                continue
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
            for decl_name, kind in module_records[mod_name]["authored"].items():
                all_authored.append((mod_name, decl_name, kind))
            module_records[mod_name]["authored"] = {}

        if not errors and all_authored:
            audit_file = out_dir / "_AxiomAudit.lean"
            audit_lines = ["import NativeStructuralBridges", ""]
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
                for raw in (proc.stdout or "").splitlines():
                    m = AXIOMS_OUT_RE.match(raw.strip())
                    if m:
                        dname, status, raw_ax = m.group(1), m.group(2), m.group(3)
                        if status == "does not depend on any axioms":
                            parsed[dname] = []
                        else:
                            parsed[dname] = [a.strip() for a in raw_ax.split(",") if a.strip()]
                for mod_name, decl_name, kind in all_authored:
                    if decl_name not in parsed:
                        errors.append(f"Missing axiom report for `{decl_name}`")
                        continue
                    axs = parsed[decl_name]
                    if axs:
                        errors.append(f"Non-zero axioms on `{decl_name}`: {axs}")
                    module_records[mod_name]["authored"][decl_name] = {
                        "axioms": axs,
                        "kind": kind,
                    }

    return {
        "errors": errors,
        "modules": module_records,
        "source_paths": static["source_paths"],
        "source_sha256": static["source_sha256"],
        "counts": static["counts"],
        "contract_count": static["contract_count"],
    }


def run_tamper_suite(pkg_dir: Path, lean_bin: str, becoming_oleans: Path) -> dict[str, str]:
    tamper_mod_path = pkg_dir / "test_native_structural_bridges_tampers.py"
    if not tamper_mod_path.is_file():
        return {"tamper_suite_present": "failed: missing test_native_structural_bridges_tampers.py"}
    spec = importlib.util.spec_from_file_location("afp2_nsb_tampers", tamper_mod_path)
    if spec is None or spec.loader is None:
        return {"tamper_suite_load": "failed"}
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run_all_controls(pkg_dir=pkg_dir, lean_bin=lean_bin, becoming_oleans=becoming_oleans)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify NativeStructuralBridges Lean package.")
    parser.add_argument("--with-tampers", action="store_true", help="Run negative tamper controls.")
    parser.add_argument("--static-only", action="store_true", help="Run static hygiene & contract check without Lean.")
    parser.add_argument("--check-only", action="store_true", help="Check existing receipt against disk hashes.")
    args = parser.parse_args()

    if args.static_only:
        static = check_static(HERE)
        if static["errors"]:
            print(json.dumps({"status": "failed", "errors": static["errors"]}, indent=2), file=sys.stderr)
            return 1
        print(json.dumps({
            "status": "static_passed",
            "counts": static["counts"],
            "contract_count": static["contract_count"],
        }, indent=2))
        return 0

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
        print(json.dumps({"status": data.get("status"), "counts": data.get("counts")}, indent=2))
        return 0 if data.get("status") == "passed" else 1

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    audit = compile_and_audit(HERE, lean_bin, becoming_oleans)
    if audit["errors"]:
        print(json.dumps({"status": "failed", "errors": audit["errors"]}, indent=2), file=sys.stderr)
        return 1

    tests_map: dict[str, str] = {
        "zero_axiom_audit": "passed",
        "compile_warning_as_error": "passed",
        "challenge_solution_signature_alignment": "passed",
        "gate3b_gate3c_static": "passed",
    }
    tampers_checked = False
    if args.with_tampers:
        tampers_checked = True
        tamper_results = run_tamper_suite(HERE, lean_bin, becoming_oleans)
        tests_map.update(tamper_results)
        bad = {k: v for k, v in tamper_results.items() if v != "passed"}
        if bad:
            print(json.dumps({"status": "failed", "tamper_failures": bad}, indent=2), file=sys.stderr)
            return 1

    checker_hashes = {
        "check_native_structural_bridges.py": sha256(HERE / "check_native_structural_bridges.py"),
    }
    tamper_script = HERE / "test_native_structural_bridges_tampers.py"
    if tamper_script.is_file():
        checker_hashes["test_native_structural_bridges_tampers.py"] = sha256(tamper_script)

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "row": "AFP2",
        "status": "passed",
        "toolchain": TOOLCHAIN,
        "allowed_axioms": [],
        "zero_axiom_modules": [m for m, _ in MODULES],
        "scope": SCOPE,
        "tampers_checked": tampers_checked,
        "contract_count": audit["contract_count"],
        "counts": audit["counts"],
        "modules": audit["modules"],
        "source_paths": audit["source_paths"],
        "source_sha256": audit["source_sha256"],
        "checker_files": checker_hashes,
        "tests": tests_map,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
    }
    RECEIPT_FILE.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": "passed",
        "counts": audit["counts"],
        "contract_count": audit["contract_count"],
        "tampers_checked": tampers_checked,
        "tests": tests_map,
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
        "receipt_sha256": sha256(RECEIPT_FILE),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
