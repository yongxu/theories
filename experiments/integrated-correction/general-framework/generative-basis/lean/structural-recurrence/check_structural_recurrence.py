#!/usr/bin/env python3
"""Row SR1 verifier: static hygiene, single-threaded (-j1) Lean 4.30.0-rc2 build, 0-axiom audit, and tamper suite."""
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
PACKAGE = "StructuralRecurrence"
RECEIPT_FILE = HERE / "structural-recurrence-verification.json"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"

SCOPE = (
    "StructuralRecurrence (Row SR1, 0-axiom Init-only L1 constructive package): formalizes "
    "cross-carrier structural recurrence (DiverseReinstantiation), Becoming.Grammar bridges "
    "(shengsheng_yields_recurring_arising, seat_core_preserves_arising_and_ceasing, different_lives_via_yi), "
    "external-feeding and coupled-drawdown necessity via Becoming.Arising and Becoming.Continuation "
    "(fed_from_beyond, below_of_deficit_within, family_stays_below_at, family_ends_below_at), "
    "Model-World Firewall 1 (finite_prefix_cannot_certify_classUnceasing), Evaluative Independence Firewall 2 "
    "(dynamics_not_entails_stewardship + conditional_stewardship_bridge), the strictly separated 5-rung "
    "VitalitySpectrum (MeetsL0-MeetsL4) with L3 summary blindness vs L4 refined readout, and finite Type 0 "
    "countermodels W1/W2/W4/W5. Not proved and outside this package (Rule 2 limitations): empirical premise "
    "satisfaction on real ecosystems, biological lineages, or AI weights; eternal recurrence certification from "
    "finite logs; or normative ethical obligations derived from dynamics."
)

MODULES = [
    ("StructuralRecurrence.Core", "structural-recurrence/StructuralRecurrence/Core.lean"),
    ("StructuralRecurrence.VitalitySpectrum", "structural-recurrence/StructuralRecurrence/VitalitySpectrum.lean"),
    ("StructuralRecurrence.Witnesses", "structural-recurrence/StructuralRecurrence/Witnesses.lean"),
    ("StructuralRecurrence", "structural-recurrence/StructuralRecurrence.lean"),
]

MARKET_WORDS = {
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "revenue", "tax", "taxes", "money",
    "dollar", "dollars", "pay", "pays", "paid", "paying", "payment",
}

FORBIDDEN_ENV_TOKENS = ("sorry", "admit")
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
        if (cand / "Becoming" / "Grammar.olean").is_file() and (cand / "Becoming" / "Continuation.olean").is_file():
            return cand
    raise RuntimeError("Could not locate precompiled Becoming .olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    bin_path = Path(lean_bin).resolve()
    cand = bin_path.parent.parent / "lib" / "lean"
    if cand.is_dir():
        return cand
    return None


def scan_module(rel_path: str, text: str) -> dict:
    errors: list[str] = []
    if "AI-written" not in text[:1500]:
        errors.append(f"{rel_path}: missing AI-written provenance header")
    if PATH_LEAK in text:
        errors.append(f"{rel_path}: absolute home-directory path leak")
    for tok in FORBIDDEN_ENV_TOKENS:
        if re.search(rf"\b{tok}\b", text):
            errors.append(f"{rel_path}: forbidden token {tok!r}")
    if AXIOM_DECL_RE.search(text):
        errors.append(f"{rel_path}: forbidden axiom declaration")
    if re.search(r"@\[\s*implemented_by\b|\bextern\b", text):
        errors.append(f"{rel_path}: forbidden runtime attribute")

    header_imports: list[str] = []
    scope_stack: list[tuple[str, str]] = []
    authored: dict[str, str] = {}
    theorem_count = 0
    def_count = 0
    type_count = 0

    for line in text.splitlines():
        im = HEADER_IMPORT_RE.match(line)
        if im:
            header_imports.append(im.group(1))
            continue
        ns_m = SCOPE_OPEN_RE.match(line)
        if ns_m:
            scope_stack.append((ns_m.group(1), ns_m.group(2)))
            continue
        end_m = SCOPE_END_RE.match(line)
        if end_m and scope_stack:
            scope_stack.pop()
            continue
        dm = DECL_RE.match(line)
        if dm:
            kind, short = dm.group(1), dm.group(2)
            ns_parts = [name for skind, name in scope_stack if skind == "namespace" and name]
            full = ".".join([*ns_parts, short]) if ns_parts else short
            authored[full] = kind
            if kind in ("theorem", "lemma"):
                theorem_count += 1
            elif kind in ("def", "abbrev"):
                def_count += 1
            else:
                type_count += 1
            words = {w.lower() for w in re.findall(r"[A-Za-z]+", short)}
            bad_words = sorted(words & MARKET_WORDS)
            if bad_words:
                errors.append(f"{rel_path}: forbidden market words in {short}: {bad_words}")

    return {
        "errors": errors,
        "header_imports": header_imports,
        "authored": authored,
        "theorem_count": theorem_count,
        "def_count": def_count,
        "type_count": type_count,
    }


def compile_and_audit(pkg_dir: Path, lean_bin: str, becoming_oleans: Path, lean_path_extra: list[Path] | None = None) -> dict:
    errors: list[str] = []
    module_records: dict[str, dict] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0

    stdlib_dir = find_lean_stdlib_dir(lean_bin)
    with tempfile.TemporaryDirectory(prefix="sr1_lean_build_") as tmp:
        out_dir = Path(tmp)
        path_parts = [str(out_dir), str(becoming_oleans)]
        if lean_path_extra:
            path_parts.extend(str(p) for p in lean_path_extra)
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
            audit_lines = ["import StructuralRecurrence", ""]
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
        },
    }


def run_tamper_suite(pkg_dir: Path, lean_bin: str, becoming_oleans: Path) -> dict[str, str]:
    tamper_mod_path = pkg_dir / "test_structural_recurrence_tampers.py"
    if not tamper_mod_path.is_file():
        return {"tamper_suite_present": "failed: missing test_structural_recurrence_tampers.py"}
    spec = importlib.util.spec_from_file_location("sr1_tampers", tamper_mod_path)
    if spec is None or spec.loader is None:
        return {"tamper_suite_load": "failed"}
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run_all_controls(pkg_dir=pkg_dir, lean_bin=lean_bin, becoming_oleans=becoming_oleans)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify StructuralRecurrence Lean package.")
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
        print(json.dumps({"status": data.get("status"), "counts": data.get("counts")}, indent=2))
        return 0 if data.get("status") == "passed" else 1

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    audit = compile_and_audit(HERE, lean_bin, becoming_oleans)
    if audit["errors"]:
        print(json.dumps({"status": "failed", "errors": audit["errors"]}, indent=2), file=sys.stderr)
        return 1

    tests_map: dict[str, str] = {"zero_axiom_audit": "passed", "compile_warning_as_error": "passed"}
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
        "check_structural_recurrence.py": sha256(HERE / "check_structural_recurrence.py"),
    }
    tamper_script = HERE / "test_structural_recurrence_tampers.py"
    if tamper_script.is_file():
        checker_hashes["test_structural_recurrence_tampers.py"] = sha256(tamper_script)

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "row": "SR1",
        "status": "passed",
        "toolchain": TOOLCHAIN,
        "allowed_axioms": [],
        "zero_axiom_modules": [m for m, _ in MODULES],
        "scope": SCOPE,
        "tampers_checked": tampers_checked,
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
        "tampers_checked": tampers_checked,
        "tests": tests_map,
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
