#!/usr/bin/env python3
"""Zero-axiom, Init-only verification checker and receipt generator for CorpusCoevolution."""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from typing import Any


PKG_DIR = pathlib.Path(__file__).resolve().parent
LEAN_DIR = PKG_DIR.parent
REPO_ROOT = LEAN_DIR.parent.parent.parent.parent
RECEIPT_PATH = PKG_DIR / "corpus-coevolution-verification.json"

SCOPE = (
    "CorpusCoevolution (Row WM4/WM7, 0-axiom Init-only L1-L3 constructive package): "
    "formalizes multi-generation Corpus <-> Model co-evolution across four modules: "
    "(1) CorpusCoevolution.Threshold (integer-rational non-stationary bandwidth criterion "
    "tracking_cone_preserved vs subcritical_drift_breaches_cone, static_archive_stagnates_under_drift, "
    "and passive_mixing_unsolvable_wall); "
    "(2) CorpusCoevolution.RenewalAndCollapse (pure synthetic support monotonicity and multi-generation "
    "FiberSplit persistence, untagged_pool_provenance_split vs grounded_residual_births_concept, "
    "unverified_surprise_amplifies_noise_wall, and babel_overcoinage_breaches_reserve); "
    "(3) CorpusCoevolution.Boundaries (OPEN_LOCUS stratum isolation via "
    "unverified_candidate_stays_isolated, norm_offer_never_gains_anchor, "
    "receipt_verified_promotion_preserves_consistency, finite_gen_prefix_undecided, and "
    "coevolution_dynamics_eval_indep); "
    "(4) CorpusCoevolution.KernelBridge (0-axiom proof-term bridges to Becoming.Kernel.Modal, "
    "Becoming.Kernel.DissipativeOpen, Becoming.Kernel.FiniteCounting, and "
    "WorldModelLanguage.LanguageToLearning). "
    "Not proved and outside this package (Rule 2 limitations): continuous measure-space convergence "
    "rates, non-convex neural multi-generation fine-tuning dynamics, oracle-free semantic checking, "
    "real natural-language diachronic drift corpora, eternal certification from finite logs, and "
    "derivation of normative commitments from dynamical laws."
)

MODULE_SPECS: list[tuple[str, pathlib.Path]] = [
    ("CorpusCoevolution.Threshold", PKG_DIR / "CorpusCoevolution" / "Threshold.lean"),
    ("CorpusCoevolution.RenewalAndCollapse", PKG_DIR / "CorpusCoevolution" / "RenewalAndCollapse.lean"),
    ("CorpusCoevolution.Boundaries", PKG_DIR / "CorpusCoevolution" / "Boundaries.lean"),
    ("CorpusCoevolution.KernelBridge", PKG_DIR / "CorpusCoevolution" / "KernelBridge.lean"),
    ("CorpusCoevolution", PKG_DIR / "CorpusCoevolution.lean"),
]

ALLOWED_IMPORTS = {
    "Init",
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.FiniteCounting",
    "WorldModelLanguage.MetaPolarity",
    "WorldModelLanguage.LanguageToLearning",
    "CorpusCoevolution.Threshold",
    "CorpusCoevolution.RenewalAndCollapse",
    "CorpusCoevolution.Boundaries",
    "CorpusCoevolution.KernelBridge",
}

WML_DEP_MODULES: list[tuple[str, pathlib.Path]] = [
    ("WorldModelLanguage.MetaPolarity", LEAN_DIR / "world-model-language" / "WorldModelLanguage" / "MetaPolarity.lean"),
    ("WorldModelLanguage.NeuralToLanguage", LEAN_DIR / "world-model-language" / "WorldModelLanguage" / "NeuralToLanguage.lean"),
    ("WorldModelLanguage.LanguageToLearning", LEAN_DIR / "world-model-language" / "WorldModelLanguage" / "LanguageToLearning.lean"),
]

MARKET_WORDS = (
    "budget",
    "charge",
    "cost",
    "costing",
    "costly",
    "costs",
    "dollar",
    "market",
    "money",
    "pay",
    "price",
    "profit",
    "revenue",
    "tax",
)


def read_toolchain() -> str:
    tc_path = LEAN_DIR / "lean-toolchain"
    if tc_path.exists():
        return tc_path.read_text(encoding="utf-8").strip()
    return "leanprover/lean4:v4.30.0-rc2"


def find_lean_bin(toolchain: str) -> pathlib.Path:
    slug = toolchain.replace("/", "--").replace(":", "---")
    candidate = pathlib.Path.home() / ".elan" / "toolchains" / slug / "bin" / "lean"
    if candidate.exists():
        return candidate
    which = shutil.which("lean")
    if which:
        return pathlib.Path(which)
    raise RuntimeError(f"Could not locate Lean binary for toolchain {toolchain!r}")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_and_strings(text: str) -> str:
    """Strip Lean comments and string literals for static hygiene scanning."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i : i + 2]
        if block_depth > 0:
            if nxt == "/-":
                block_depth += 1
                i += 2
            elif nxt == "-/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if nxt == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif nxt == "/-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def parse_header_imports(text: str) -> list[str]:
    imports: list[str] = []
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("import "):
            imports.append(s[len("import ") :].strip())
    return imports


def parse_authored_decls(text: str) -> tuple[list[tuple[str, str]], int]:
    """Return list of (full_name, kind) and count of inductive/structure types."""
    stripped = strip_comments_and_strings(text)
    decls: list[tuple[str, str]] = []
    type_count = 0
    ns_stack: list[str] = []
    decl_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(def|theorem|abbrev|structure|inductive)\s+([^\s:(\[{]+)")
    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)")
    end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")

    for line in stripped.splitlines():
        m_ns = ns_re.match(line)
        if m_ns:
            ns_stack = m_ns.group(1).split(".")
            continue
        m_end = end_re.match(line)
        if m_end:
            end_name = m_end.group(1)
            if end_name is None:
                if ns_stack:
                    ns_stack.pop()
            else:
                parts = end_name.split(".")
                if len(parts) <= len(ns_stack) and ns_stack[-len(parts) :] == parts:
                    del ns_stack[-len(parts) :]
                else:
                    ns_stack = []
            continue
        m_decl = decl_re.match(line)
        if m_decl:
            kind, name = m_decl.group(1), m_decl.group(2)
            full_name = ".".join(ns_stack + [name]) if ns_stack else name
            if kind in ("structure", "inductive"):
                type_count += 1
            else:
                decls.append((full_name, kind))
    return decls, type_count


def static_hygiene_scan(mod_name: str, text: str) -> None:
    path_leak_prefix = "/" + "Users/"
    if path_leak_prefix in text:
        raise AssertionError(f"{mod_name}: contains literal user path leak")
    stripped = strip_comments_and_strings(text)
    for forbidden in ("sorry", "admit", "unsafe", "native_decide"):
        if re.search(rf"\b{forbidden}\b", stripped):
            raise AssertionError(f"{mod_name}: contains forbidden token {forbidden!r}")
    if re.search(r"(?m)^\s*axiom\b", stripped):
        raise AssertionError(f"{mod_name}: contains custom axiom declaration")
    if re.search(r"@\[\s*(?:implemented_by|extern)\b", stripped):
        raise AssertionError(f"{mod_name}: contains @[implemented_by] or @[extern]")
    if re.search(r"(?m)^\s*private\s+", stripped):
        raise AssertionError(f"{mod_name}: contains forbidden 'private' modifier")
    if re.search(r"(?m)^\s*lemma\s+", stripped):
        raise AssertionError(f"{mod_name}: contains forbidden 'lemma' keyword (use 'theorem')")
    if re.search(r"(?m)^\s*instance\s*:", stripped):
        raise AssertionError(f"{mod_name}: contains unnamed instance")

    decls, _ = parse_authored_decls(text)
    for full_name, _ in decls:
        lower = full_name.lower()
        if "firewall" in lower:
            raise AssertionError(f"{mod_name}: forbidden 'firewall' in decl {full_name}")
        short = full_name.rsplit(".", 1)[-1].lower()
        tokens = set(re.split(r"[^a-z0-9]+", short))
        for mw in MARKET_WORDS:
            if mw in tokens:
                raise AssertionError(f"{mod_name}: forbidden market token {mw!r} in decl {full_name}")


def resolve_becoming_olean_dir() -> pathlib.Path:
    """Locate prebuilt `Becoming` `.olean` directory via local build or git-common-dir."""
    local_dir = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
    if (local_dir / "Becoming" / "Kernel" / "Modal.olean").exists():
        return local_dir
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        git_common = pathlib.Path(proc.stdout.strip())
        if not git_common.is_absolute():
            git_common = (REPO_ROOT / git_common).resolve()
        main_root = git_common.parent
        main_dir = (
            main_root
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
        if (main_dir / "Becoming" / "Kernel" / "Modal.olean").exists():
            return main_dir
    raise AssertionError(
        "Missing prebuilt Becoming.Kernel .olean files; run `lake build Becoming.Kernel.Modal` first."
    )


def compile_wml_deps(
    lean_bin: pathlib.Path,
    tmp_path: pathlib.Path,
    env: dict[str, str],
) -> None:
    """Precompile read-only WorldModelLanguage dependencies into `tmp_path` without counting them."""
    for mod_name, src_orig in WML_DEP_MODULES:
        text = src_orig.read_text(encoding="utf-8")
        rel_parts = mod_name.split(".")
        src_path = tmp_path.joinpath(*rel_parts[:-1], rel_parts[-1] + ".lean")
        olean_path = tmp_path.joinpath(*rel_parts[:-1], rel_parts[-1] + ".olean")
        src_path.parent.mkdir(parents=True, exist_ok=True)
        src_path.write_text(text, encoding="utf-8")
        res = subprocess.run(
            [str(lean_bin), "-DwarningAsError=true", "-o", str(olean_path), str(src_path)],
            cwd=str(tmp_path),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            raise AssertionError(
                f"{mod_name}: dependency compilation failed (rc={res.returncode}):\n"
                f"{res.stdout}\n{res.stderr}"
            )


def compile_and_audit(
    lean_bin: pathlib.Path,
    module_texts: dict[str, str],
) -> tuple[dict[str, dict[str, Any]], dict[str, int]]:
    """Compile all modules into a temporary directory and run zero-axiom audits."""
    becoming_olean_dir = resolve_becoming_olean_dir()
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = pathlib.Path(tmp)
        env = {
            "LEAN_PATH": os.pathsep.join([str(tmp_path), str(becoming_olean_dir)]),
            "LEAN_NUM_THREADS": "1",
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        }
        compile_wml_deps(lean_bin, tmp_path, env)
        mod_reports: dict[str, dict[str, Any]] = {}
        total_counts = {"def": 0, "theorem": 0, "type": 0}

        for mod_name, _orig_path in MODULE_SPECS:
            text = module_texts[mod_name]
            static_hygiene_scan(mod_name, text)
            imports = parse_header_imports(text)
            for imp in imports:
                if imp not in ALLOWED_IMPORTS:
                    raise AssertionError(f"{mod_name}: forbidden import {imp!r}")

            rel_parts = mod_name.split(".")
            src_path = tmp_path.joinpath(*rel_parts[:-1], rel_parts[-1] + ".lean")
            olean_path = tmp_path.joinpath(*rel_parts[:-1], rel_parts[-1] + ".olean")
            src_path.parent.mkdir(parents=True, exist_ok=True)
            src_path.write_text(text, encoding="utf-8")

            res = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", "-o", str(olean_path), str(src_path)],
                cwd=str(tmp_path),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if res.returncode != 0:
                raise AssertionError(
                    f"{mod_name}: Lean compilation failed (rc={res.returncode}):\n"
                    f"{res.stdout}\n{res.stderr}"
                )

            decls, type_count = parse_authored_decls(text)
            authored: dict[str, dict[str, Any]] = {}
            def_count = 0
            thm_count = 0

            if decls:
                audit_lines = [f"import {mod_name}"] + [
                    f"#print axioms {full_name}" for full_name, _ in decls
                ]
                audit_path = tmp_path / f"_audit_{mod_name.replace('.', '_')}.lean"
                audit_path.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
                ares = subprocess.run(
                    [str(lean_bin), str(audit_path)],
                    cwd=str(tmp_path),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if ares.returncode != 0:
                    raise AssertionError(
                        f"{mod_name}: #print axioms failed:\n{ares.stdout}\n{ares.stderr}"
                    )
                axiom_map: dict[str, list[str]] = {}
                for line in ares.stdout.splitlines():
                    m_zero = re.match(
                        r"^'([^']+)' does not depend on any axioms\s*$", line.strip()
                    )
                    if m_zero:
                        axiom_map[m_zero.group(1)] = []
                        continue
                    m_dep = re.match(
                        r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$", line.strip()
                    )
                    if m_dep:
                        raw = m_dep.group(2).strip()
                        ax_list = [a.strip() for a in raw.split(",") if a.strip()] if raw else []
                        axiom_map[m_dep.group(1)] = ax_list

                for full_name, kind in decls:
                    if full_name not in axiom_map:
                        raise AssertionError(f"{mod_name}: missing #print axioms output for {full_name}")
                    ax_list = axiom_map[full_name]
                    if ax_list:
                        raise AssertionError(
                            f"{mod_name}: declaration {full_name} depends on axioms {ax_list} (expected [])"
                        )
                    authored[full_name] = {"kind": kind, "axioms": ax_list}
                    if kind == "theorem":
                        thm_count += 1
                    else:
                        def_count += 1

            total_counts["def"] += def_count
            total_counts["theorem"] += thm_count
            total_counts["type"] += type_count
            mod_reports[mod_name] = {
                "file": mod_name.replace(".", "/") + ".lean",
                "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                "imports": imports,
                "counts": {"def": def_count, "theorem": thm_count, "type": type_count},
                "union_axioms": [],
                "authored": authored,
            }

        return mod_reports, total_counts


def load_module_texts() -> dict[str, str]:
    texts: dict[str, str] = {}
    for mod_name, path in MODULE_SPECS:
        texts[mod_name] = path.read_text(encoding="utf-8")
    return texts


def expected_hashes() -> dict[str, str]:
    out: dict[str, str] = {}
    for _mod_name, path in MODULE_SPECS:
        rel = path.relative_to(PKG_DIR).as_posix()
        out[rel] = sha256_file(path)
    out[pathlib.Path(__file__).name] = sha256_file(pathlib.Path(__file__))
    return out


def verify_receipt(receipt_path: pathlib.Path) -> dict[str, Any]:
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    if data.get("status") != "passed":
        raise AssertionError("receipt status != passed")
    if data.get("tampers_checked") is not True:
        raise AssertionError("receipt tampers_checked != true")
    if data.get("zero_axiom_core") is not True:
        raise AssertionError("receipt zero_axiom_core != true")
    if data.get("axioms") != []:
        raise AssertionError("receipt axioms != []")
    exp = expected_hashes()
    if data.get("file_sha256") != exp:
        raise AssertionError(f"receipt file_sha256 mismatch:\nactual={data.get('file_sha256')}\nexpected={exp}")
    return data


def run_tamper_tests() -> None:
    test_file = PKG_DIR / "test_corpus_coevolution_tampers.py"
    res = subprocess.run(
        ["python3", "-B", "-O", "-W", "error", "-m", "unittest", str(test_file), "-v"],
        cwd=str(PKG_DIR),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise AssertionError(f"Tamper suite failed:\n{res.stdout}\n{res.stderr}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify CorpusCoevolution Lean package.")
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Verify receipt hashes and static hygiene without recompiling Lean.",
    )
    args = parser.parse_args()

    texts = load_module_texts()
    for mod_name, text in texts.items():
        static_hygiene_scan(mod_name, text)
        for imp in parse_header_imports(text):
            if imp not in ALLOWED_IMPORTS:
                raise AssertionError(f"{mod_name}: forbidden import {imp!r}")

    if args.check_only:
        receipt = verify_receipt(RECEIPT_PATH)
        print(
            json.dumps(
                {
                    "package": "CorpusCoevolution",
                    "status": "passed",
                    "mode": "check-only",
                    "counts": receipt["counts"],
                    "axioms": receipt["axioms"],
                },
                indent=2,
            )
        )
        return 0

    toolchain = read_toolchain()
    lean_bin = find_lean_bin(toolchain)
    mod_reports, total_counts = compile_and_audit(lean_bin, texts)
    run_tamper_tests()

    receipt = {
        "package": "CorpusCoevolution",
        "row": "WM4",
        "status": "passed",
        "toolchain": toolchain,
        "mathlib": False,
        "zero_axiom_core": True,
        "axioms": [],
        "tampers_checked": True,
        "scope": SCOPE,
        "counts": total_counts,
        "modules": mod_reports,
        "file_sha256": expected_hashes(),
        "utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    verify_receipt(RECEIPT_PATH)
    print(
        json.dumps(
            {
                "package": "CorpusCoevolution",
                "status": "passed",
                "mode": "full",
                "counts": total_counts,
                "axioms": [],
                "tampers_checked": True,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
