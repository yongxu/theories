#!/usr/bin/env python3
"""Independent local Lean 4.30.0-rc2 comparator, axiom-free, and tamper verifier for `palomar/`."""
from __future__ import annotations

import argparse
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

PALOMAR_DIR = Path(__file__).resolve().parent
REPO_ROOT = PALOMAR_DIR.parent
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
BECOMING_ROOT = LEAN_ROOT / "becoming"
TOOLCHAIN_FILE = LEAN_ROOT / "lean-toolchain"
DEFAULT_TOOLCHAIN = (
    TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    if TOOLCHAIN_FILE.is_file()
    else "leanprover/lean4:v4.30.0-rc2"
)

TRUST_PATTERNS = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "axiom": re.compile(r"(?:^|\s)axiom\s+", re.M),
    "unsafe": re.compile(r"(?:^|\s)unsafe\s+", re.M),
    "implemented_by": re.compile(r"@\[[^\]]*implemented_by"),
    "extern": re.compile(r"@\[[^\]]*extern\b"),
    "csimp": re.compile(r"@\[[^\]]*csimp\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "ofReduceBool": re.compile(r"\bofReduceBool\b"),
    "trustCompiler": re.compile(r"\btrustCompiler\b"),
}


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i, n, depth, in_line, in_str = 0, len(text), 0, False, False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
        elif ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def resolve_lean_bin() -> list[str]:
    env_lean = os.environ.get("LEAN")
    if env_lean:
        return [env_lean]
    tc_dir = DEFAULT_TOOLCHAIN.replace("/", "--").replace(":", "---")
    candidate = Path.home() / ".elan/toolchains" / tc_dir / "bin/lean"
    if candidate.is_file():
        return [str(candidate)]
    elan = shutil.which("elan")
    if elan:
        return [elan, "run", DEFAULT_TOOLCHAIN, "lean"]
    lean = shutil.which("lean")
    if lean:
        return [lean]
    raise RuntimeError("Could not locate Lean binary for toolchain " + DEFAULT_TOOLCHAIN)


def parse_imports(src: str) -> list[str]:
    stripped = strip_lean_comments(src)
    return re.findall(r"^\s*(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)", stripped, re.M)


CORE_SEARCH_DIRS = (
    BECOMING_ROOT,
    LEAN_ROOT,
    LEAN_ROOT / "deeper",
    LEAN_ROOT / "inquiry-root" / "sufficiency",
    LEAN_ROOT / "inquiry-root",
    LEAN_ROOT / "conditional",
)


def resolve_local_module(mod: str) -> Path:
    rel = Path(mod.replace(".", "/") + ".lean")
    for base in CORE_SEARCH_DIRS:
        cand = base / rel
        if cand.is_file():
            return cand
    raise RuntimeError(f"Non-Init / missing local module {mod!r} (only Init and Becoming core allowed)")


def topological_core_deps(entry_src: str) -> list[tuple[str, Path]]:
    visited: set[str] = set()
    order: list[tuple[str, Path]] = []

    def dfs(mod: str) -> None:
        if mod in visited or mod == "Init" or mod.startswith("Init."):
            return
        if mod == "Mathlib" or mod.startswith("Mathlib."):
            raise RuntimeError(f"Forbidden Mathlib import in 0-axiom Palomar slice: {mod!r}")
        src_path = resolve_local_module(mod)
        visited.add(mod)
        for imp in parse_imports(src_path.read_text(encoding="utf-8")):
            dfs(imp)
        order.append((mod, src_path))

    for imp in parse_imports(entry_src):
        dfs(imp)
    return order


def compile_lean(
    lean_cmd: list[str],
    src: Path,
    olean: Path,
    workdir: Path,
    warn_as_error: bool = True,
) -> subprocess.CompletedProcess[str]:
    olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = [*lean_cmd]
    if warn_as_error:
        cmd.append("-DwarningAsError=true")
    cmd.extend(["-o", str(olean), str(src)])
    return subprocess.run(
        cmd,
        cwd=str(workdir),
        env={**os.environ, "LEAN_PATH": str(workdir)},
        capture_output=True,
        text=True,
    )


def verify_pair_in_workdir(
    lean_cmd: list[str],
    tmp: Path,
    challenge_src: str,
    solution_src: str,
    theorems: list[str],
) -> tuple[int, list[str]]:
    challenge_lines = challenge_src.splitlines()
    if len(challenge_lines) > 100:
        raise AssertionError(f"Challenge.lean exceeds 100 lines ({len(challenge_lines)})")
    challenge_imports = parse_imports(challenge_src)
    if challenge_imports:
        raise AssertionError(f"Challenge.lean must have 0 imports, got {challenge_imports}")

    sol_stripped = strip_lean_comments(solution_src)
    for pat_name, pat in TRUST_PATTERNS.items():
        m = pat.search(sol_stripped)
        if m:
            raise AssertionError(f"Forbidden trust marker {pat_name!r} in Solution.lean: {m.group(0)!r}")

    sol_path = tmp / "Solution.lean"
    sol_path.write_text(solution_src, encoding="utf-8")
    sol_res = compile_lean(lean_cmd, sol_path, tmp / "Solution.olean", tmp, warn_as_error=True)
    if sol_res.returncode != 0:
        raise RuntimeError(f"Solution.lean failed:\n{sol_res.stdout}\n{sol_res.stderr}")

    ch_path = tmp / "Challenge.lean"
    ch_path.write_text(challenge_src, encoding="utf-8")
    ch_res = compile_lean(lean_cmd, ch_path, tmp / "Challenge.olean", tmp, warn_as_error=False)
    if ch_res.returncode != 0:
        raise RuntimeError(f"Challenge.lean failed:\n{ch_res.stdout}\n{ch_res.stderr}")

    ch_rewritten = challenge_src.replace("namespace BecomingPalomar", "namespace BecomingPalomarChallenge")
    ch_rewritten = ch_rewritten.replace("end BecomingPalomar", "end BecomingPalomarChallenge")
    ch_ren_path = tmp / "ChallengeRenamed.lean"
    ch_ren_path.write_text(ch_rewritten, encoding="utf-8")
    ch_ren_res = compile_lean(lean_cmd, ch_ren_path, tmp / "ChallengeRenamed.olean", tmp, warn_as_error=False)
    if ch_ren_res.returncode != 0:
        raise RuntimeError(f"ChallengeRenamed.lean failed:\n{ch_ren_res.stdout}\n{ch_ren_res.stderr}")

    thm_pat = re.compile(r"theorem\s+([A-Za-z0-9_']+)([\s\S]*?):=\s*by\s+sorry\b")
    seen_names: list[str] = []
    check_blocks: list[str] = []
    for m in thm_pat.finditer(challenge_src):
        tname = m.group(1)
        sig = m.group(2)
        seen_names.append(f"BecomingPalomar.{tname}")
        used_univs: list[str] = []
        for um in re.finditer(r"\bType\s+(u|v|w|x)\b", sig):
            u_name = um.group(1)
            if u_name not in used_univs:
                used_univs.append(u_name)
        u_suffix = f".{{{', '.join(used_univs)}}}" if used_univs else ""
        check_blocks.append(
            f"theorem check_{tname} :\n"
            f"    (fun {{P : Prop}} (_ : P) => P) (@BecomingPalomarChallenge.{tname}{u_suffix}) :=\n"
            f"  @BecomingPalomar.{tname}{u_suffix}\n"
            f"#print axioms BecomingPalomar.{tname}\n"
        )

    if len(seen_names) != len(theorems) or set(seen_names) != set(theorems):
        raise RuntimeError(
            f"Theorem mismatch between Challenge.lean ({seen_names}) and comparator.json ({theorems})"
        )

    cmp_src = "import ChallengeRenamed\nimport Solution\n\nuniverse u v w x\n\n" + "\n".join(check_blocks)
    cmp_path = tmp / "ComparatorCheck.lean"
    cmp_path.write_text(cmp_src, encoding="utf-8")
    cmp_res = compile_lean(lean_cmd, cmp_path, tmp / "ComparatorCheck.olean", tmp, warn_as_error=False)
    if cmp_res.returncode != 0:
        raise RuntimeError(
            f"Comparator type-equality / axiom check FAILED:\n{cmp_res.stdout}\n{cmp_res.stderr}"
        )

    axiom_lines = [l.strip() for l in cmp_res.stdout.splitlines() if l.strip()]
    for banned in ("sorryAx", "propext", "Classical.choice", "Quot.sound", "ofReduceBool", "trustCompiler"):
        if any(banned in l for l in axiom_lines):
            raise AssertionError(f"Banned axiom {banned!r} found in #print axioms output:\n{cmp_res.stdout}")
    expected_no_ax = {f"'{thm}' does not depend on any axioms" for thm in theorems}
    if not expected_no_ax.issubset(set(axiom_lines)):
        raise AssertionError(f"Unexpected axiom output:\n{cmp_res.stdout}")
    return len(challenge_lines), challenge_imports


def run_all(challenge_src: str, solution_src: str, comparator_cfg: dict, skip_tampers: bool = False) -> dict:
    lean_cmd = resolve_lean_bin()
    ver_proc = subprocess.run([*lean_cmd, "--version"], capture_output=True, text=True)
    if ver_proc.returncode != 0:
        raise RuntimeError(f"lean --version failed: {ver_proc.stderr}")
    lean_version = ver_proc.stdout.strip().splitlines()[0]

    deps = topological_core_deps(solution_src)
    theorems: list[str] = comparator_cfg["theorem_names"]

    with tempfile.TemporaryDirectory(prefix="palomar-verify-") as td:
        tmp = Path(td)
        for mod, src_path in deps:
            rel = Path(mod.replace(".", "/") + ".lean")
            dst_src = tmp / rel
            dst_src.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src_path, dst_src)
            dst_olean = tmp / (mod.replace(".", "/") + ".olean")
            res = compile_lean(lean_cmd, dst_src, dst_olean, tmp, warn_as_error=False)
            if res.returncode != 0:
                raise RuntimeError(f"Failed compiling {mod}:\n{res.stdout}\n{res.stderr}")

        ch_lines, ch_imports = verify_pair_in_workdir(lean_cmd, tmp, challenge_src, solution_src, theorems)

        tampers: list[dict] = []
        if not skip_tampers:
            tampered_challenge = challenge_src.replace(
                "¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)",
                "(∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)",
            )
            assert tampered_challenge != challenge_src
            try:
                verify_pair_in_workdir(lean_cmd, tmp, tampered_challenge, solution_src, theorems)
                raise AssertionError("Tamper 1 (flipped Challenge conclusion) unexpectedly passed!")
            except Exception as exc:
                tampers.append({"tamper": "challenge_flipped_conclusion", "rejected": True, "reason": str(exc).splitlines()[0]})

            tampered_solution = solution_src.replace(
                "Becoming.Kernel.Enriched.total_refutes_crossed_relations live le hTotal hCA hCnB hDB hDnA",
                "sorry",
            )
            assert tampered_solution != solution_src
            try:
                verify_pair_in_workdir(lean_cmd, tmp, challenge_src, tampered_solution, theorems)
                raise AssertionError("Tamper 2 (Solution sorry injection) unexpectedly passed!")
            except Exception as exc:
                tampers.append({"tamper": "solution_sorry_injection", "rejected": True, "reason": str(exc).splitlines()[0]})

    return {
        "lean_version": lean_version,
        "challenge_lines": ch_lines,
        "challenge_imports": ch_imports,
        "becoming_closure_modules": len(deps),
        "theorems_verified": len(theorems),
        "theorem_names": theorems,
        "axioms": [],
        "comparator_status": "PASSED",
        "tamper_checks": tampers,
    }


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", help="Write palomar-verification.json receipt")
    ap.add_argument("--skip-tampers", action="store_true", help="Skip negative tamper checks")
    args = ap.parse_args()

    ch_path = PALOMAR_DIR / "Challenge.lean"
    sol_path = PALOMAR_DIR / "Solution.lean"
    cmp_path = PALOMAR_DIR / "comparator.json"
    yaml_path = PALOMAR_DIR / "formalization.yaml"

    ch_src = ch_path.read_text(encoding="utf-8")
    sol_src = sol_path.read_text(encoding="utf-8")
    cmp_cfg = json.loads(cmp_path.read_text(encoding="utf-8"))

    info = run_all(ch_src, sol_src, cmp_cfg, skip_tampers=args.skip_tampers)
    receipt = {
        "status": "passed",
        "toolchain": DEFAULT_TOOLCHAIN,
        **info,
        "file_sha256": {
            "Challenge.lean": sha256_file(ch_path),
            "Solution.lean": sha256_file(sol_path),
            "comparator.json": sha256_file(cmp_path),
            "formalization.yaml": sha256_file(yaml_path),
        },
    }

    if args.write:
        (PALOMAR_DIR / "palomar-verification.json").write_text(
            json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
        )

    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
