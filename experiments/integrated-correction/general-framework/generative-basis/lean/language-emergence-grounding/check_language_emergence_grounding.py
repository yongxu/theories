#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `LanguageEmergenceGrounding` (Row `WM3`, 5 L1 0-axiom submodules + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner for L1 `0`-axiom `Init`-only modules:
   forbids `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`,
   `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `#eval`, `#reduce`,
   `#exit`, `funext`, `by_cases`, `Classical.*`, and `Mathlib` / `OperationalSpace` /
   `UniversalKernel` / `QuantumOperatorLayer` / `UmegakiDPI` / `QuantumMultiBody` /
   `ConstructiveSynthesis` / `Lean` imports.
3. Unmodified `.olean` compilation in dependency order into an isolated temp staging directory under
   `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`, 0 errors, 0 warnings) using strict
   single-threaded env (`LEAN_NUM_THREADS=1`, `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`) and
   dynamically locating prebuilt `Becoming` `.olean`s via `git rev-parse --git-common-dir` (with
   local `.lake/build/lib/lean` fallback; zero hardcoded home paths).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal, `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and non-source-ranged compiler-helper checks
   (`allowed_authored = []`, `allowed_compiler = {"propext"}`).
5. Anti-drift Gate 2/3a/3b/3c/4 compliance (`tools.research.tests.test_anti_drift_gates`), frozen
   and global hotspot untouched check against `main`, Python `-B -O` hygiene (no bare `assert`, no
   literal home paths), `--with-tampers` (default on unless `--skip-tampers`), `--static-only`
   (`EXACT_LEAN=0`), and `--check-only` without overwriting `utc`.

Limitations & Failure Walls: formal static scans and kernel-axiom checks verify formal L1/kernel
compliance only and never establish empirical correspondence to neural networks, multi-generation
human/AI corpora, or deployed LLM tool pipelines (Rule 2), eternal safety or zero-aliasing from
finite passing logs (`验 ⊭`), or normative oughts from dynamical laws (`独 ⊭`).
"""
from __future__ import annotations

import argparse
import ast
import contextlib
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
REPO_ROOT = LEAN_ROOT.parents[4]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
HOME_PATH_NEEDLE = "/" + "Users" + "/"

L1_FORBIDDEN_TOKENS = (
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
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"#eval\b",
    r"#reduce\b",
    r"#exit\b",
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
)
CORE_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "OperationalSpace",
    "UniversalKernel",
    "QuantumOperatorLayer",
    "UmegakiDPI",
    "QuantumMultiBody",
    "ConstructiveSynthesis",
    "Lean",
)

FROZEN_HOTSPOT_EXACT = frozenset({
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "_process/FOUNDATION-FREEZE-v1.json",
    "theories/becoming/results/KERNEL-INDEX.md",
    "MAP.md",
    "theories/becoming/topics/CANONICAL-MAP.md",
    "theories/becoming/topics/CANONICAL-MAP.zh.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
    "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md",
    "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
    "README.md",
    "README.zh.md",
    "papers/CATALOG.json",
    "sources/README.md",
    "_process/DIRECTIVE-INDEX.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/Becoming.lean",
})
FROZEN_HOTSPOT_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/Becoming/",
    "daoli/",
    "daoli-wasm/",
)

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of `LanguageEmergenceGrounding` (`Row WM3` / `WM7`) "
    "across five zero-axiom Init-only L1 submodules (`CompositionalBottleneck`, "
    "`MultiGenCorpusRenewal`, `DeterministicGroundingBridge`, `KernelBridge`, "
    "`CanonicalizationDichotomy`) plus unified root "
    "barrel (`LanguageEmergenceGrounding.lean`). "
    "Formalizes: (A) discrete factorized bottleneck emergence `X → X元` separating wide holistic "
    "memorization failure (`holistic_memorization_fails_novel_pair`) and narrow `FiberSplit` aliasing "
    "(`narrow_channel_forces_fiber_split`, `narrow_channel_refutes_decoder`) from factorized "
    "compositional zero-shot generalization (`compositional_bottleneck_zero_shot_generalization`), "
    "heterogeneous alignment, misaligned split failure, and finite-cover undecidability (`验 ⊭`); "
    "(B) multi-generation `World ↔ Model ↔ Corpus` co-evolution proving irreversible synthetic "
    "extinction (`pure_synthetic_extinction_irreversible`), diachronic `idiom_drift` hollowing, sharp "
    "`delta <= gamma` grounded `贯` renewal vs `gamma < delta` collapse, overlapping-generations "
    "archive advantage, and evaluation independence (`独 ⊭`); (C) deterministic contract grounding "
    "separating same-channel self-audit blindness from typed numeric poison closure (`EX8_H2` fixable "
    "gap) while proving the paraphrase scope boundary and the `EX8_H3` unverifiable oracle wall; and "
    "(D) `KernelBridge` folding these results directly onto `Becoming.Kernel.{Modal, Diagonal, "
    "FiniteCounting}` (`ExactSummary`, `agree_refutes_closed_cert`, `no_injective_into_shorter_list`, "
    "`gap_unsaid`, `ParamIndep.not_entails`) and `WorldModelLanguage.{MetaPolarity, LanguageToLearning}` "
    "(`Process`/`Viable`, `FiberSplit`/`corpus_cert_refutes_soundness`, `grounded_tape_succeeds_all`). "
    "Limitations & failure walls: all theorems hold strictly inside discrete `Init`-only models and "
    "never establish empirical correspondence to real neural networks, multi-generation LLM corpora, or "
    "tool pipelines (Rule 2); finite passing logs never certify eternal safety (`验 ⊭`), typed parsers "
    "leave unparsed free-text paraphrases outside their contract, and dynamical laws never entail "
    "normative orientation (`独 ⊭`)."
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
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

MODULE_SPECS = [
    {
        "mod": "LanguageEmergenceGrounding.CompositionalBottleneck",
        "rel": "language-emergence-grounding/LanguageEmergenceGrounding/CompositionalBottleneck.lean",
        "layer": "L1",
        "expected": frozenset({
            "holistic_memorization_fails_novel_pair",
            "narrow_channel_forces_fiber_split",
            "narrow_channel_refutes_decoder",
            "compositional_bottleneck_zero_shot_generalization",
            "heterogeneous_compositional_alignment",
            "misaligned_factor_split_fails",
            "finite_cover_undecided_outside_premise",
        }),
    },
    {
        "mod": "LanguageEmergenceGrounding.MultiGenCorpusRenewal",
        "rel": "language-emergence-grounding/LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean",
        "layer": "L1",
        "expected": frozenset({
            "pure_synthetic_extinction_irreversible",
            "pure_synthetic_collapses_within_bound",
            "synthetic_idiom_drift_hollows_meaning",
            "grounded_renewal_preserves_support_forever",
            "grounded_renewal_absorbs_shift",
            "subthreshold_grounding_collapses_within_bound",
            "anchored_archive_lowers_renewal_floor",
            "multigen_dynamics_eval_indep",
        }),
    },
    {
        "mod": "LanguageEmergenceGrounding.DeterministicGroundingBridge",
        "rel": "language-emergence-grounding/LanguageEmergenceGrounding/DeterministicGroundingBridge.lean",
        "layer": "L1",
        "expected": frozenset({
            "same_channel_self_audit_blind",
            "deterministic_contract_catches_verifiable_poison",
            "deterministic_contract_preserves_benign_utility",
            "typed_verifier_blind_to_unparsed_paraphrase",
            "unverifiable_oracle_refutes_every_hybrid_guard",
        }),
    },
    {
        "mod": "LanguageEmergenceGrounding.KernelBridge",
        "rel": "language-emergence-grounding/LanguageEmergenceGrounding/KernelBridge.lean",
        "layer": "L1",
        "expected": frozenset({
            "leg_kernel_modal_exact_fold",
            "leg_kernel_aliasing_fold",
            "leg_kernel_pigeonhole_fold",
            "leg_kernel_diagonal_self_audit_fold",
            "leg_oracle_kernel_modal_fold",
            "leg_wml_grounded_renewal_viable_fold",
            "leg_wml_corpus_split_fold",
            "leg_wml_grounded_tape_fold",
            "leg_kernel_eval_indep_fold",
            "leg_wml_eval_indep_fold",
        }),
    },
    {
        "mod": "LanguageEmergenceGrounding.CanonicalizationDichotomy",
        "rel": "language-emergence-grounding/LanguageEmergenceGrounding/CanonicalizationDichotomy.lean",
        "layer": "L1",
        "expected": frozenset({
            "paraphrase_class_soundness_transfer",
            "canonicalAmount_fiber_preserving",
            "guard12k_sound",
            "concrete_bilingual_split_transfer_witness",
            "binary_guard_impossible_on_collision",
            "tri_guard_avoids_unsafe_pass",
            "oracle_collision_dichotomy_witness",
            "single_channel_blind_to_xor_parity",
            "cross_channel_xor_witness_separates",
        }),
    },
    {
        "mod": "LanguageEmergenceGrounding",
        "rel": "language-emergence-grounding/LanguageEmergenceGrounding.lean",
        "layer": "L1",
        "expected": frozenset({
            "language_emergence_grounding_unified_witness",
        }),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_becoming_olean_dir() -> Path:
    """Locate prebuilt `Becoming` `.olean` directory dynamically via git-common-dir or local fallback."""
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        git_common = Path(proc.stdout.strip())
        if not git_common.is_absolute():
            git_common = (REPO_ROOT / git_common).resolve()
        else:
            git_common = git_common.resolve()
        common_repo = git_common.parent
        candidate = (
            common_repo
            / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"
        )
        if (candidate / "Becoming.olean").is_file() or candidate.is_dir():
            return candidate
    local_candidate = LEAN_ROOT / ".lake/build/lib/lean"
    if (local_candidate / "Becoming.olean").is_file() or local_candidate.is_dir():
        return local_candidate
    raise RuntimeError(
        "VERIFICATION FAILURE: Could not locate prebuilt Becoming .olean directory via git-common-dir or local .lake"
    )


def ensure_wml_oleans(staging_dir: Path, becoming_olean_dir: Path) -> None:
    """Compile Init-only `WorldModelLanguage` dependencies into `staging_dir` if absent from `becoming_olean_dir`."""
    if (becoming_olean_dir / "WorldModelLanguage" / "LanguageToLearning.olean").is_file():
        return
    wml_mods = (
        ("WorldModelLanguage.MetaPolarity", LEAN_ROOT / "world-model-language/WorldModelLanguage/MetaPolarity.lean"),
        ("WorldModelLanguage.NeuralToLanguage", LEAN_ROOT / "world-model-language/WorldModelLanguage/NeuralToLanguage.lean"),
        ("WorldModelLanguage.LanguageToLearning", LEAN_ROOT / "world-model-language/WorldModelLanguage/LanguageToLearning.lean"),
    )
    for mod_name, src_path in wml_mods:
        require(src_path.is_file(), f"Missing WorldModelLanguage dependency {src_path}")
        olean_path = staging_dir.joinpath(*mod_name.split(".")).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        comp = run_lean_cmd(
            ["-o", str(olean_path), str(src_path)],
            extra_lean_paths=[staging_dir, becoming_olean_dir],
        )
        require(
            comp.returncode == 0,
            f"Dependency compile failed for {mod_name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )


def find_elan_bin() -> str:
    found = shutil.which("elan")
    if found:
        return found
    home_elan = Path.home() / ".elan/bin/elan"
    if home_elan.is_file():
        return str(home_elan)
    raise RuntimeError("VERIFICATION FAILURE: Could not locate `elan` binary on PATH or under ~/.elan/bin")


def check_frozen_hotspots_untouched() -> None:
    touched: set[str] = set()
    diff_proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "diff", "--name-only", "main...HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    if diff_proc.returncode == 0:
        for line in diff_proc.stdout.splitlines():
            p = line.strip()
            if p:
                touched.add(p)

    status_proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "status", "--porcelain"],
        capture_output=True,
        text=True,
        check=False,
    )
    if status_proc.returncode == 0:
        for line in status_proc.stdout.splitlines():
            if len(line) > 3:
                entry = line[3:].strip()
                if " -> " in entry:
                    entry = entry.split(" -> ", 1)[1].strip()
                if entry:
                    touched.add(entry)

    violations: list[str] = []
    for p in sorted(touched):
        if p in FROZEN_HOTSPOT_EXACT or any(p.startswith(pfx) for pfx in FROZEN_HOTSPOT_PREFIXES):
            violations.append(p)
    require(not violations, f"Frozen/global hotspot files modified relative to main: {violations}")


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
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
                if ch == "\n":
                    out.append("\n")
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
    require(not in_string, "Unclosed string literal in Lean source")
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in L1_FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def matches_expected(expected_name: str, observed_names: set[str]) -> bool:
    if expected_name in observed_names:
        return True
    suffix = "." + expected_name
    return any(obs.endswith(suffix) for obs in observed_names)


def check_anti_drift_on_package(lean_files: list[tuple[str, str]], enforce_expected: bool = True) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)

    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")

    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty Firewall-2 signatures: {fw2_hits}")

    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")

    root_path = HERE / "LanguageEmergenceGrounding.lean"
    root_text = root_path.read_text(encoding="utf-8") if root_path.is_file() else ""
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    if enforce_expected:
        thm_names = {t.full_name for t in theorems}
        for spec in MODULE_SPECS:
            missing = [e for e in sorted(spec["expected"]) if not matches_expected(e, thm_names)]
            require(not missing, f"Expected theorems missing from {spec['mod']}: {missing}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def run_lean_cmd(args: list[str], extra_lean_paths: list[Path] | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    if extra_lean_paths:
        existing = env.get("LEAN_PATH", "")
        parts = [str(p) for p in extra_lean_paths]
        if existing:
            parts.append(existing)
        env["LEAN_PATH"] = ":".join(parts)
    elan_bin = find_elan_bin()
    cmd = [elan_bin, "run", TOOLCHAIN, "lean", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports)
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_wm3_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lean_paths = [tmp_dir] + list(extra_lean_paths or [])
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            extra_lean_paths=lean_paths,
        )
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        safe_tag = "_".join(parts)
        audit_driver = tmp_dir / f"{safe_tag}EnvAudit.lean"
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
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_paths=lean_paths)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        header_imports: list[str] = []
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                header_imports.append(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Kernel header import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Transitive kernel import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_CONST\t"):
                total_env_constants += 1
                parts_c = line.split("\t")
                require(len(parts_c) == 9, f"Malformed AUDIT_CONST line: {line}")
                _, kind, name, dr_str, pind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_c
                has_dr = dr_str == "true"
                parent_is_induct = pind_str == "true"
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

        observed_thms = set(authored_theorems.keys())
        missing = [e for e in sorted(expected_theorems) if not matches_expected(e, observed_thms)]
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {missing}")

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "declarations": (
                [{"name": k, "kind": "theorem", "axioms": v} for k, v in sorted(authored_theorems.items())]
                + [{"name": k, "kind": "definition", "axioms": v} for k, v in sorted(authored_defs.items())]
            ),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def run_tampers(force_static_only: bool = False) -> bool:
    tamper_script = HERE / "test_language_emergence_grounding_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_SLOTS"] = "1"
        env["BECOMING_JOBS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def run_static_only(skip_tampers: bool = False) -> int:
    check_python_hygiene()
    check_frozen_hotspots_untouched()
    lean_files: list[tuple[str, str]] = []
    sha_map: dict[str, str] = {}
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
        sha_map[spec["mod"]] = sha256_file(src_path)
        scanned.append(spec["mod"])

    counts = check_anti_drift_on_package(lean_files)
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "phase": "phase-1-EXACT_LEAN=0",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "theorem_count": counts["theorems"],
        "declaration_count": counts["declarations"],
        "source_sha256": sha_map,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean",
    )
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(skip_tampers=args.skip_tampers)

    check_python_hygiene()
    check_frozen_hotspots_untouched()
    becoming_olean_dir = resolve_becoming_olean_dir()
    out_path = HERE / "language-emergence-grounding-verification.json"

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_wm3_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        ensure_wml_oleans(shared_dir, becoming_olean_dir)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset(),
                allowed_compiler=frozenset({"propext"}),
                forbidden_imports=CORE_FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                extra_lean_paths=[becoming_olean_dir],
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core",
                "axiom_policy": "zero-axiom-authored (Init-only; zero Mathlib)",
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    check_anti_drift_on_package(lean_files)
    tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=False)

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        require(HOME_PATH_NEEDLE not in json.dumps(committed), "Absolute home path found in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "LanguageEmergenceGrounding",
        "bridge_module": "LanguageEmergenceGrounding",
        "row": "WM3",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    receipt_text = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    require(HOME_PATH_NEEDLE not in receipt_text, "Absolute home path found in generated receipt")
    out_path.write_text(receipt_text, encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt_rel": "language-emergence-grounding/language-emergence-grounding-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
