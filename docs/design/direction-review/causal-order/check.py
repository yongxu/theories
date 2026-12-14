"""Compile and audit pure causal-order Lean modules (and optional labeled bridges)."""
from collections.abc import Mapping
from pathlib import Path
import argparse
import os
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REVIEW_DIR = HERE.parent
FORMAL_DIR = HERE.parents[3] / "formal"
PROOF_AUDIT = REVIEW_DIR / "ProofAudit.lean"
REVISABLE_DIR = REVIEW_DIR / "revisable-learning"
LABELED_DIR = HERE / "labeled"

CORE_BASE = ("Dao.Core.CausalPosetAndFeedback",)
CORE_LABELS = ("Dao.Core.Unfolding",)
BASE = (
    "OrderBasis", "Presentation", "Reconstruction", "Exchange", "Identity",
    "Availability", "Reachable", "SquareEvents", "Paths", "HistoryTree", "EventMap",
    "Linearization",
)
PROCESS = ("ProcessOrder", "ProcessLanguage")
LABELED = ("Occurrences", "Comparison")


def check_dir_exact(directory: Path, expected: tuple[str, ...]) -> list[tuple[str, Path]]:
    if not directory.is_dir():
        raise FileNotFoundError(f"Missing directory: {directory}")
    found = {p.stem for p in directory.glob("*.lean") if p.is_file()}
    wanted = set(expected)
    if found != wanted:
        missing = sorted(wanted - found)
        extra = sorted(found - wanted)
        raise ValueError(f"{directory}: missing={missing}, extra={extra}")
    return [(name, directory / f"{name}.lean") for name in expected]


def plan_build(base_dir: Path = HERE, revisable_dir: Path = REVISABLE_DIR,
               labeled_dir: Path = LABELED_DIR, labels: bool = False):
    plan = check_dir_exact(base_dir, BASE)
    layers = [(BASE, ("Init", *CORE_BASE, *BASE))]
    if not labels:
        return list(CORE_BASE), plan, layers

    core = [*CORE_BASE, *CORE_LABELS]
    for name in PROCESS:
        path = revisable_dir / f"{name}.lean"
        if not path.is_file():
            raise FileNotFoundError(f"Missing general process module: {path}")
        plan.append((name, path))
    plan.extend(check_dir_exact(labeled_dir, LABELED))
    layers.append((PROCESS, ("Init", *core, *PROCESS)))
    layers.append((LABELED, ("Init", *core, *BASE, *PROCESS, *LABELED)))
    return core, plan, layers


def make_env(out: Path, formal_dir: Path = FORMAL_DIR, base_env: Mapping[str, str] | None = None):
    toolchain = (formal_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    if not toolchain:
        raise ValueError(f"Empty toolchain file: {formal_dir / 'lean-toolchain'}")
    src_env = os.environ if base_env is None else base_env
    lake_env = {k: v for k, v in src_env.items() if k != "LEAN_PATH"}
    lake_env["ELAN_TOOLCHAIN"] = toolchain
    lean_env = dict(
        lake_env,
        LEAN_PATH=os.pathsep.join((str(out), str(formal_dir / ".lake/build/lib/lean"))),
        LEAN_NUM_THREADS="1",
    )
    return lake_env, lean_env


def _lean_names(names) -> str:
    return "[" + ", ".join(f"`{name}" for name in names) + "]"


def make_driver(modules, layers) -> str:
    imports = "\n".join(["import ProofAudit", *(f"import {m}" for m in modules)])
    layer_items = ",\n    ".join(
        f"({_lean_names(mods)}, {_lean_names(allowed)})" for mods, allowed in layers
    )
    return (
        f"{imports}\n\n"
        "open Lean\n\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        "  let layers : List (List Name × List Name) := [\n"
        f"    {layer_items}\n"
        "  ]\n"
        "  for (modules, allowed) in layers do\n"
        "    for m in modules do\n"
        '      let some idx := env.header.moduleNames.idxOf? m | throwError "Missing {m}"\n'
        "      for imp in env.header.moduleData[idx]!.imports do\n"
        "        unless allowed.contains imp.module do\n"
        '          throwError "Disallowed import {imp.module} in {m}"\n\n'
        f"run_cmd Audit.auditModules {_lean_names(modules)}\n"
    )


def build(out: Path, labels: bool = False) -> None:
    if not PROOF_AUDIT.is_file():
        raise FileNotFoundError(f"Missing ProofAudit module: {PROOF_AUDIT}")
    core, plan, layers = plan_build(labels=labels)
    lake_env, lean_env = make_env(out)

    subprocess.run(["./lakew", "build", *core], cwd=FORMAL_DIR, env=lake_env, check=True)
    lean = ["lean", "-j1", "-DwarningAsError=true"]
    subprocess.run(
        [*lean, "-R", PROOF_AUDIT.parent, "-o", out / "ProofAudit.olean", PROOF_AUDIT],
        cwd=out, env=lean_env, check=True,
    )
    for name, src in plan:
        subprocess.run(
            [*lean, "-R", src.parent, "-o", out / f"{name}.olean", src],
            cwd=out, env=lean_env, check=True,
        )

    driver = out / "_audit_driver.lean"
    driver.write_text(make_driver([name for name, _ in plan], layers), encoding="utf-8")
    subprocess.run([*lean, driver], cwd=out, env=lean_env, check=True)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Compile and audit causal-order Lean modules.")
    parser.add_argument("--labels", action="store_true",
                        help="Also build Dao.Core.Unfolding, ProcessOrder/ProcessLanguage, and labeled/*.lean.")
    args = parser.parse_args(argv)
    with TemporaryDirectory(prefix="causal-order-") as tmp:
        build(Path(tmp), labels=args.labels)


if __name__ == "__main__":
    main()
