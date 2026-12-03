#!/usr/bin/env python3
"""Hardened verifier for `ImmanentChainCore.lean` (0-axiom) and `ImmanentChainDynamics.lean` (L2 Mathlib).

Strictly `-O`-safe (zero bare `assert` statements; every check uses `require(...)`).
Remediated after Codex (`gpt-6.2-astra/high`) and Pro Cold-Read adversarial reviews:
1. Proper stateful lexical comment stripper (handles nested `/- /- ... -/ -/` and `-- ...` line
   comments in true lexical order so `-- /-` cannot mask code).
2. Expanded forbidden-token scanner (`sorry`, `admit`, `axiom` anywhere including `private axiom` /
   `@[simp] axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `skipKernelTC`,
   `opaque`, `partial`) and full import-modifier parser (`import`, `import all`, `public import`,
   `meta import`, `private import`).
3. Full Lean `Environment` constant axiom audit via `Lean.collectAxioms` over EVERY constant
   declared in the file's namespace (`«通链».*` / `«通链定量».*`) — NOT just a hardcoded list!
   Explicitly distinguishes authored declarations (strictly `[]` in Core, `⊆ STANDARD_AXIOMS` in
   Dynamics) from compiler-generated `.mk.injEq` / `.noConfusion` / `.rec` helpers (reported
   transparently in the receipt, never hidden).
4. Verifies frozen files (`Becoming/Kernel/*`, `OperationalSpace/*`, `QuantumOperatorLayer/*`,
   `lakefile.toml`) are untouched in git working tree / diff against `main`.
5. Actually executes `test_immanent_chain_tampers.py` before setting `tampers_checked: True`
   (unless `--skip-tampers` is explicitly passed, which sets `tampers_checked: False`).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[3]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
)
FORBIDDEN_IMPORTS = ("QuantumOperatorLayer", "UniversalKernel")
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper respecting nested `/- ... -/` and `--` order."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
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
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    return "".join(out)


def scan_source(path: Path) -> None:
    text = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    # Cross-line token-level import scan (catches `import\n  BadMod`, `public\nimport all\nBadMod`, etc.)
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.]+)", code):
        mod = m.group(1)
        for bad in FORBIDDEN_IMPORTS:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if extra_lean_path is not None:
        # Ask lake for the base LEAN_PATH once via shell env expansion so extra_lean_path prepends cleanly
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if not has_decl_range:
        return True
    if kind in ("ctor", "recursor"):
        return True
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    expected_theorems: set[str],
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` once, then inspect EVERY constant
    and header import belonging to that module (`env.getModuleIdxFor? n == some idx`) via Lean kernel."""
    with tempfile.TemporaryDirectory(prefix="_jd2_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        olean_path = tmp_dir / f"{mod_name}.olean"
        # 1. Compile the unmodified source file itself (zero errors, zero warnings, no injected imports)
        comp = run_lean_cmd(["-o", str(olean_path), str(source_path)])
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        # 2. Run Lean kernel audit over ALL imports & constants registered to `mod_name` in env.constants.map₁
        audit_driver = tmp_dir / f"{mod_name}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      let axs ← liftCoreM <| Lean.collectAxioms name
      let dr ← liftCoreM <| findDeclarationRanges? name
      let parentIsInduct : Bool :=
        match env.find? name.getPrefix with
        | some (.inductInfo _) => true
        | _ =>
          match env.find? name.getPrefix.getPrefix with
          | some (.inductInfo _) => true
          | _ => false
      let isExt := Lean.isExtern env name
      let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
      let isUns := cinfo.isUnsafe
      let axStr := String.intercalate "," (axs.toList.map Name.toString)
      let kind := match cinfo with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
      IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=tmp_dir)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp_mod = line.split("\t", 1)[1].strip()
                for bad in FORBIDDEN_IMPORTS:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if not line.startswith("AUDIT_CONST\t"):
                continue
            parts = line.split("\t")
            require(len(parts) == 9, f"Malformed AUDIT_CONST line: {line!r}")
            _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
            total_env_constants += 1
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
            require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
            axs = sorted([a for a in ax_str.split(",") if a])
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
            if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                extra = set(axs) - set(allowed_compiler)
                require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                compiler_helpers[name] = axs
            else:
                extra = set(axs) - set(allowed_authored)
                require(
                    not extra,
                    f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                )
                if kind == "theorem":
                    authored_theorems[name] = axs
                else:
                    authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

        return {
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def check_frozen_untouched() -> list[str]:
    proc = subprocess.run(
        ["git", "diff", "--name-only", "main...HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git diff failed: {proc.stderr}")
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed = set(line.strip() for line in proc.stdout.splitlines() if line.strip())
    for line in proc_wt.stdout.splitlines():
        if len(line) >= 4:
            changed.add(line[3:].strip())
    violations = [p for p in sorted(changed) if any(p.startswith(pref) for pref in FROZEN_PREFIXES)]
    require(not violations, f"Frozen paths modified: {violations}")
    return sorted(changed)


def run_tampers() -> bool:
    tamper_script = HERE / "test_immanent_chain_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution (marks tampers_checked=false)")
    args = ap.parse_args()

    core_path = HERE / "ImmanentChainCore.lean"
    dyn_path = HERE / "ImmanentChainDynamics.lean"
    require(core_path.exists(), f"Missing {core_path}")
    require(dyn_path.exists(), f"Missing {dyn_path}")

    check_frozen_untouched()
    scan_source(core_path)
    scan_source(dyn_path)

    expected_core = {
        "«通链».«保道单调»", "«通链».«道不动»", "«通链».«道自闭»", "«通链».«道必齐活»", "«通链».«道贯文法»",
        "«通链».«生灵不可一维排序»", "«通链».«互补共群不可单标量判定»", "«通链».«有感无言与满言无感之分离»",
        "«通链».«智高仍陷自蔽与择盲»", "«通链».«三态道判»", "«通链».«三态活域互达»", "«通链».«三态迹保道»",
        "«通链».«三态和态可达皆在道»", "«通链».«三态交接投影可达»", "«通链».«三态过程保投影升迁»",
        "«通链».«共流同道联结定理»", "«通链».«单向不对称与无彼我关切之源»", "«通链».«内在因果通链总定理»",
    }
    expected_dyn = {
        "«通链定量».«短视不可共济»", "«通链定量».«长视共济与分岔并存»", "«通链定量».«高阶对称收敛与分岔律»",
        "«通链定量».«深层透传与退化崩塌二分»", "«通链定量».«语境切换与主动私探定量分离»",
        "«通链定量».«定量内在因果通链总纲»",
    }

    core_audit = compile_and_audit_module(
        core_path,
        "ImmanentChainCore",
        allowed_authored=frozenset(),
        allowed_compiler=frozenset({"propext"}),
        expected_theorems=expected_core,
    )
    dyn_audit = compile_and_audit_module(
        dyn_path,
        "ImmanentChainDynamics",
        allowed_authored=STANDARD_AXIOMS,
        allowed_compiler=STANDARD_AXIOMS,
        expected_theorems=expected_dyn,
    )

    tampers_ok = False if args.skip_tampers else run_tampers()

    core_sha = sha256_file(core_path)
    dyn_sha = sha256_file(dyn_path)
    receipt = {
        "schema_version": 2,
        "package": "ImmanentChain",
        "bridge_module": "ImmanentChain",
        "row": "JD2",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "source_paths": {
            "ImmanentChain": "immanent-chain/ImmanentChainCore.lean",
            "ImmanentChainCore": "immanent-chain/ImmanentChainCore.lean",
            "ImmanentChainDynamics": "immanent-chain/ImmanentChainDynamics.lean",
        },
        "source_sha256": {
            "ImmanentChain": core_sha,
            "ImmanentChainCore": core_sha,
            "ImmanentChainDynamics": dyn_sha,
        },
        "modules": {
            "ImmanentChainCore": {
                "file": "immanent-chain/ImmanentChainCore.lean",
                "sha256": core_sha,
                "axiom_policy": "zero-axiom-authored (Std transitive import via GenerativeCore; compiler .mk.injEq reported transparently)",
                **core_audit,
            },
            "ImmanentChainDynamics": {
                "file": "immanent-chain/ImmanentChainDynamics.lean",
                "sha256": dyn_sha,
                "axiom_policy": "standard-mathlib",
                **dyn_audit,
            },
        },
        "total_authored_theorems": core_audit["authored_theorem_count"] + dyn_audit["authored_theorem_count"],
    }
    out_path = HERE / "immanent-chain-verification.json"
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "frozen_paths_checked_untouched": receipt["frozen_paths_checked_untouched"],
        "tampers_checked": receipt["tampers_checked"],
        "core_authored_theorems": core_audit["authored_theorem_count"],
        "core_authored_axioms": core_audit["authored_union_axioms"],
        "core_compiler_helpers_with_axioms": core_audit["compiler_helpers_with_axioms"],
        "dynamics_authored_theorems": dyn_audit["authored_theorem_count"],
        "dynamics_authored_axioms": dyn_audit["authored_union_axioms"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
