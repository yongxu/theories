"""Replay the historical dependencies privately and check the line against the current event net."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "proof-recovery"))

import replay


def build(out: Path) -> None:
    formal = HERE.parents[3] / "formal"
    print(replay.run(["./lakew", "build", "Dao.Core.CausalPosetAndFeedback"], formal), end="")
    # Use the pinned archive and the original dependency resolver. Limit the
    # roots to imports needed by this comparison. Never patch archive sources.
    tree = dict(replay.tree(replay.ARCHIVE))
    replay.ROOTS.append(replay.I + "sufficiency/")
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
    for name in ("Release", "History", "CausalGrid", "Audit"):
        src = HERE / (name + ".lean")
        cmd = ["lean", "-j1", "-DwarningAsError=true", "-R", HERE,
               "-o", out / (name + ".olean"), src]
        print(replay.run(cmd, out, env), end="")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="release-line-") as tmp:
        build(Path(tmp))
