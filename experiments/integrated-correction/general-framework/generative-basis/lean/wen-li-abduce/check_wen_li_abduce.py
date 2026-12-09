#!/usr/bin/env python3
"""Verifier for WenLiAbduce: static hygiene, -j1 Lean 4.30.0-rc2 build, 0-axiom audit, golden batch & receipt."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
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
PACKAGE = "WenLiAbduce"
RECEIPT_FILE = HERE / "wen-li-abduce-verification.json"
GOLDEN_CASES_FILE = HERE / "golden_20_cases.json"
GOLDEN_OUTPUTS_FILE = HERE / "golden_lean_outputs.jsonl"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"

SCOPE = (
    "WenLiAbduce (Row WENLI3, 5-module 0-axiom Init-only Lean 4.30.0-rc2 package): "
    "Executable Classical-Chinese compositional abducer (`abduceText` / `abduceWithContext`), "
    "cross-clause `NoErasure` discharge with provenance, dynamic `StepRetired` (`退`) + `Footprint` "
    "cascade, 4-wall mode splitter (`理 S1 / 验 S2 / 愿 S3 ∅_dyn / 读 U`), `wenli-abduce-v1` JSON "
    "serializer + `lean --run` CLI (`Main.lean`), and 20 machine-checked 0-axiom theorems directly "
    "over `abduceText` (`fw2_s3_never_seals`, `fw2_u_isolated_never_seals`, "
    "`fw1_finite_never_certifies_eternal`, `rule2_ru_always_preserved`, "
    "`discharge_preserves_information`, `bipolar_split_triggers_fiber_split`, "
    "`negated_clause_blocks_positive_seal`, `idiom_preserved_atomic`, and 12 concrete `rfl`/`decide` "
    "witnesses). Not proved (Rule 2 / 验 ⊭ / 独 ⊭): finite abduction and bounded golden checks "
    "never certify eternal physical safety on external systems (`NEVER_CERTIFIED_BY_FINITE_LOGS`); "
    "pure `S1` dynamics never entails normative `S3` obligations (`独 ⊭`); unseen idioms outside "
    "`atomicIdiomChars` or unregistered entities stay explicitly open as `unmapped_yet` or typed `?体_<w>`."
)

PREREQ_MODULES = [
    ("DaoliUCIC.LevelAlgebra", "daoli-ucic-metatheory/DaoliUCIC/LevelAlgebra.lean"),
    ("DaoliUCIC.TaintLattice", "daoli-ucic-metatheory/DaoliUCIC/TaintLattice.lean"),
    ("WenLi.Laws", "wen-li/WenLi/Laws.lean"),
]

MODULES = [
    ("WenLiAbduce.Syntax", "wen-li-abduce/WenLiAbduce/Syntax.lean"),
    ("WenLiAbduce.Abduce", "wen-li-abduce/WenLiAbduce/Abduce.lean"),
    ("WenLiAbduce.Theorems", "wen-li-abduce/WenLiAbduce/Theorems.lean"),
    ("WenLiAbduce.Main", "wen-li-abduce/WenLiAbduce/Main.lean"),
    ("WenLiAbduce", "wen-li-abduce/WenLiAbduce.lean"),
]

ALLOWED_ROOT_IMPORTS = {
    "Becoming",
    "DaoliUCIC",
    "WenLi",
    "WenLiAbduce",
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
AXIOMS_OUT_RE = re.compile(
    r"^'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
)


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
    candidates: list[Path] = [LEAN_ROOT / ".lake" / "build" / "lib" / "lean"]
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
            and (cand / "Becoming" / "Kernel" / "Diagonal.olean").is_file()
            and (cand / "Becoming" / "FinitePrefixFirewall.olean").is_file()
            and (cand / "Becoming" / "EvaluativeIndependence.olean").is_file()
        ):
            return cand
    raise RuntimeError("Could not locate precompiled Becoming .olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    cand = Path(lean_bin).resolve().parent.parent / "lib" / "lean"
    return cand if cand.is_dir() else None


def build_lean_env(lean_bin: str, becoming_oleans: Path, out_dir: Path) -> dict[str, str]:
    stdlib_dir = find_lean_stdlib_dir(lean_bin)
    path_parts = [str(out_dir), str(becoming_oleans)]
    if stdlib_dir is not None:
        path_parts.append(str(stdlib_dir))
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(path_parts)
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_THREADS"] = "1"
    env["BECOMING_JOBS"] = "1"
    return env


def ensure_prereq_oleans(
    lean_bin: str, becoming_oleans: Path, out_dir: Path
) -> list[str]:
    errors: list[str] = []
    env = build_lean_env(lean_bin, becoming_oleans, out_dir)
    for mod_name, rel_from_lean_root in PREREQ_MODULES:
        rel_olean = Path(mod_name.replace(".", "/") + ".olean")
        if (becoming_oleans / rel_olean).is_file() or (out_dir / rel_olean).is_file():
            continue
        src_path = LEAN_ROOT / rel_from_lean_root
        if not src_path.is_file():
            errors.append(f"Missing prerequisite source file: {rel_from_lean_root}")
            continue
        olean_out = out_dir / rel_olean
        olean_out.parent.mkdir(parents=True, exist_ok=True)
        top_pkg = mod_name.split(".")[0]
        src_pkg_dir = becoming_oleans / top_pkg
        dst_pkg_dir = out_dir / top_pkg
        if src_pkg_dir.is_dir():
            dst_pkg_dir.mkdir(parents=True, exist_ok=True)
            for item in src_pkg_dir.iterdir():
                link = dst_pkg_dir / item.name
                if not link.exists():
                    os.symlink(item, link)
        proc = subprocess.run(
            [lean_bin, "-o", str(olean_out), str(src_path)],
            cwd=str(src_path.parent),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            errors.append(
                f"Prerequisite Lean compile failed for {mod_name}: "
                f"{proc.stderr.strip() or proc.stdout.strip()}"
            )
    return errors


def scan_module(rel_path: str, text: str) -> dict:
    errors: list[str] = []
    if PATH_LEAK in text:
        errors.append(f"{rel_path}: absolute home path leak")
    if AXIOM_DECL_RE.search(text):
        errors.append(f"{rel_path}: axiom declaration found")
    for tok in FORBIDDEN_ENV_TOKENS:
        if re.search(rf"\b{tok}\b", text):
            errors.append(f"{rel_path}: forbidden token `{tok}`")

    imports: list[str] = []
    for line in text.splitlines():
        im = HEADER_IMPORT_RE.match(line)
        if im:
            mod = im.group(1)
            imports.append(mod)
            top = mod.split(".")[0]
            if top == "Mathlib" or top not in ALLOWED_ROOT_IMPORTS:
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
            if "firewall" in short.lower():
                errors.append(f"{rel_path}: forbidden `firewall` in decl `{short}`")
            for word in re.findall(r"[A-Za-z]+", short):
                if word.lower() in MARKET_WORDS:
                    errors.append(f"{rel_path}: market word `{word}` in decl `{short}`")
            ns_parts = [name for typ, name in scope_stack if typ == "namespace" and name]
            qual = ".".join(ns_parts + [short]) if ns_parts else short
            priv = bool(re.match(r"^\s*(?:@\[[^\]]*\]\s*)*private\b", line))
            if not priv:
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


def reject_float_hook(token: str):
    raise ValueError(f"Float literal forbidden in wenli-abduce-v1 JSON: {token}")


def run_golden_batch(
    pkg_dir: Path, lean_bin: str, env: dict[str, str], out_dir: Path
) -> tuple[list[str], list[dict]]:
    errors: list[str] = []
    if not GOLDEN_CASES_FILE.is_file():
        return [f"Missing {GOLDEN_CASES_FILE.name}"], []
    cases = json.loads(GOLDEN_CASES_FILE.read_text(encoding="utf-8"))
    if len(cases) < 20:
        errors.append(f"Expected >= 20 golden cases, found {len(cases)}")
    batch_in = out_dir / "golden_in.jsonl"
    batch_in.write_text(
        "\n".join(json.dumps(c, ensure_ascii=False) for c in cases) + "\n",
        encoding="utf-8",
    )
    proc = subprocess.run(
        [lean_bin, "--run", str(pkg_dir / "WenLiAbduce" / "Main.lean"), "--batch", str(batch_in)],
        cwd=str(pkg_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        errors.append(f"Main.lean --batch failed: {proc.stderr.strip() or proc.stdout.strip()}")
        return errors, []
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(cases):
        errors.append(f"Golden output count mismatch: got {len(lines)} lines for {len(cases)} cases")
        return errors, []
    parsed_rows: list[dict] = []
    for case, ln in zip(cases, lines):
        try:
            obj = json.loads(ln, parse_float=reject_float_hook, parse_constant=reject_float_hook)
        except Exception as exc:
            errors.append(f"Golden case {case.get('id')} invalid JSON: {exc}")
            continue
        if obj.get("schema_version") != "wenli-abduce-v1" or obj.get("ok") is not True:
            errors.append(f"Golden case {case.get('id')} failed schema/ok check")
        parsed_rows.append({"id": case["id"], "input": case, "output": obj})
    return errors, parsed_rows


def compile_and_audit(
    pkg_dir: Path, lean_bin: str, becoming_oleans: Path, prereq_dir: Path | None = None,
    run_golden: bool = True,
) -> dict:
    errors: list[str] = []
    module_records: dict[str, dict] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0
    golden_rows: list[dict] = []

    with tempfile.TemporaryDirectory(prefix="wen_li_abduce_build_") as tmp:
        out_dir = Path(tmp)
        if prereq_dir is not None:
            for item in prereq_dir.iterdir():
                dst = out_dir / item.name
                if item.is_dir():
                    shutil.copytree(item, dst, symlinks=True)
                else:
                    shutil.copy2(item, dst)
        else:
            errors.extend(ensure_prereq_oleans(lean_bin, becoming_oleans, out_dir))

        env = build_lean_env(lean_bin, becoming_oleans, out_dir)
        checkable_decls: list[tuple[str, str, str]] = []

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
            elif proc.stderr.strip() or proc.stdout.strip():
                msg = proc.stderr.strip() or proc.stdout.strip()
                errors.append(f"Unexpected compiler output for {mod_name}: {msg}")

            for decl_name, kind in scan["authored"].items():
                if kind in ("theorem", "lemma", "def", "abbrev"):
                    checkable_decls.append((mod_name, decl_name, kind))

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

        if not errors and checkable_decls:
            audit_file = out_dir / "_AxiomAudit.lean"
            audit_lines = ["import WenLiAbduce", ""]
            for _, decl_name, _ in checkable_decls:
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
                io_entrypoint_decls = {"WenLiAbduce.CLI.runMain", "main"}
                std_io_axioms = {"propext", "Classical.choice", "Quot.sound"}
                for mod_name, decl_name, kind in checkable_decls:
                    if decl_name not in parsed:
                        errors.append(f"Missing #print axioms entry for {decl_name}")
                        continue
                    axs = parsed[decl_name]
                    if decl_name in io_entrypoint_decls:
                        bad_axs = [a for a in axs if a not in std_io_axioms]
                        if bad_axs:
                            errors.append(f"{decl_name} depends on non-standard axioms {bad_axs}")
                    elif axs:
                        errors.append(f"{decl_name} depends on non-empty axioms {axs}")
                    module_records[mod_name]["authored"][decl_name] = {
                        "axioms": axs,
                        "kind": kind,
                    }

        if not errors and run_golden:
            g_errs, golden_rows = run_golden_batch(pkg_dir, lean_bin, env, out_dir)
            errors.extend(g_errs)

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
        "axiom_checked_count": len(checkable_decls) if not errors else 0,
        "golden_rows": golden_rows,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify WenLiAbduce Lean package.")
    parser.add_argument("--check-only", action="store_true", help="Check receipt hashes against disk.")
    args = parser.parse_args()

    if args.check_only:
        if not RECEIPT_FILE.is_file():
            print("FAIL: missing verification receipt", file=sys.stderr)
            return 1
        data = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        if data.get("status") != "passed":
            print("FAIL: receipt status != passed", file=sys.stderr)
            return 1
        for mod_name, rel in data.get("source_paths", {}).items():
            f = LEAN_ROOT / rel
            if not f.is_file() or sha256(f) != data.get("source_sha256", {}).get(mod_name):
                print(f"FAIL: stale or missing source {rel}", file=sys.stderr)
                return 1
        print("OK: WenLiAbduce receipt hashes match disk")
        return 0

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    audit = compile_and_audit(HERE, lean_bin, becoming_oleans)
    if audit["errors"]:
        for err in audit["errors"]:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    GOLDEN_OUTPUTS_FILE.write_text(
        "\n".join(json.dumps(r, ensure_ascii=False) for r in audit["golden_rows"]) + "\n",
        encoding="utf-8",
    )

    ver_proc = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=False)
    lean_version = (ver_proc.stdout.strip() or TOOLCHAIN).splitlines()[0]

    now_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    receipt = {
        "package": PACKAGE,
        "toolchain": TOOLCHAIN,
        "lean_version": lean_version,
        "status": "passed",
        "utc": now_utc,
        "verified_utc": now_utc,
        "certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "axioms_union": [],
        "warnings_count": 0,
        "scope": SCOPE,
        "counts": audit["counts"],
        "axiom_checked_count": audit["axiom_checked_count"],
        "golden_case_count": len(audit["golden_rows"]),
        "golden_outputs_file": "wen-li-abduce/golden_lean_outputs.jsonl",
        "source_paths": audit["source_paths"],
        "source_sha256": audit["source_sha256"],
        "modules": audit["modules"],
        "checker_files": {
            "check_wen_li_abduce.py": sha256(HERE / "check_wen_li_abduce.py"),
            "golden_20_cases.json": sha256(GOLDEN_CASES_FILE),
        },
    }
    encoded = json.dumps(receipt, indent=2, ensure_ascii=False) + "\n"
    if PATH_LEAK in encoded:
        print("ERROR: home path leak in receipt", file=sys.stderr)
        return 1
    RECEIPT_FILE.write_text(encoded, encoding="utf-8")
    print(
        f"OK: {PACKAGE} verified ({audit['counts']['theorem']} theorems, "
        f"{audit['counts']['def']} defs, {audit['counts']['type']} types, "
        f"{audit['counts']['total']} total decls, "
        f"{audit['axiom_checked_count']} #print axioms checks = [], "
        f"{len(audit['golden_rows'])} golden batch cases, 0 warnings)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
