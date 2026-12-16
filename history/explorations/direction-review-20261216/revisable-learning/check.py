"""Replay the historical dependencies privately, compile core, upstream, and local modules in order, and run Audit."""
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "proof-recovery"))

import replay

CORE = ("Release", "History", "CausalGrid")
PROOF_AUDIT = HERE.parent / "ProofAudit.lean"
UPSTREAMS = (
    HERE.parent / "LastSafeLanding.lean",
    HERE.parent / "after-landing" / "AfterLanding.lean",
)
IMPORT_RE = re.compile(r"^(?:public )?import +([\w.]+) *(?:--.*)?$", re.M)


def ordered_local(directory: Path = HERE) -> list[str]:
    names = {p.stem for p in directory.glob("*.lean") if p.stem != "Audit"}
    if not set(CORE) <= names:
        raise ValueError(f"Missing baseline modules: {sorted(set(CORE) - names)}")
    sorter: TopologicalSorter[str] = TopologicalSorter()
    for name in [*CORE, *sorted(names - set(CORE))]:
        deps = [d for d in IMPORT_RE.findall((directory / f"{name}.lean").read_text()) if d in names]
        sorter.add(name, *deps)
    return list(sorter.static_order())


def build(out: Path) -> None:
    formal = HERE.parents[3] / "formal"
    print(replay.run(["./lakew", "build", "Dao.Core.CausalPosetAndFeedback",
                      "Dao.Core.LandedCatch", "Dao.Core.Handoff"], formal), end="")
    # Use the pinned archive and the original dependency resolver. Limit the
    # roots to imports needed by this comparison. Never patch archive sources.
    tree = dict(replay.tree(replay.ARCHIVE))
    sufficiency = replay.I + "sufficiency/"
    if sufficiency not in replay.ROOTS:
        replay.ROOTS.append(sufficiency)
    replay.MODULES["origins"] = ["Becoming.Boundaries", "NondualCore"]
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1",
               ELAN_TOOLCHAIN="leanprover/lean4:v" + replay.VERSION)
    with replay.objects() as get:
        files = replay.ordered(["origins"], lambda p: get(tree[p]))
        for rel, path in files.items():
            file = out / rel
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(get(tree[path]))
            cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", file.with_suffix(".olean"), rel]
            replay.run(cmd, out, env)
    print(f"Rebuilt {len(files)} historical modules from {replay.ARCHIVE}.", flush=True)
    env["LEAN_PATH"] = os.pathsep.join((str(out), str(formal / ".lake/build/lib/lean")))
    lean = ["lean", "-j1", "-DwarningAsError=true"]
    for src in UPSTREAMS:
        print(replay.run([*lean, "-R", src.parent, "-o", out / f"{src.stem}.olean", src], out, env), end="")
    modules = ordered_local()
    for name in modules:
        print(replay.run([*lean, "-R", HERE, "-o", out / f"{name}.olean", HERE / f"{name}.lean"], out, env), end="")
    print(replay.run([*lean, "-R", PROOF_AUDIT.parent, "-o", out / "ProofAudit.olean", PROOF_AUDIT], out, env), end="")
    print(replay.run([*lean, "-R", HERE, "-o", out / "Audit.olean", HERE / "Audit.lean"], out, env), end="")
    extra = [m for m in modules if m not in CORE]
    if extra:
        driver = out / "_audit_extra.lean"
        imports = "\n".join(["import ProofAudit", *(f"import {m}" for m in extra)])
        names = ", ".join(f"`{m}" for m in extra)
        driver.write_text(f"{imports}\nrun_cmd Audit.auditModules [{names}]\n")
        print(replay.run([*lean, driver], out, env), end="")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="release-line-") as tmp:
        build(Path(tmp))
