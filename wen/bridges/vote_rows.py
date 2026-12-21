"""Run only the two-seat replay against a fresh, already built Dao import."""

from contextlib import redirect_stdout
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import verify_bridges as bridges  # sibling, invoked by replay_vote.mjs


def main() -> None:
    src = bridges.REPO / "wen/proofs/VoteReplay.lean"
    formal = bridges.find_formal(None)
    target = "Dao.Alignment.Governance.VoteHandoff"
    if bridges.DAO_IMPORT.findall(src.read_text(encoding="utf-8")) != [target]:
        bridges.fail("unexpected VoteReplay imports")
    bridges.check_lake_packages(formal)
    if formal.resolve() != (bridges.REPO / "formal").resolve():
        bridges.check_dao_fresh(formal, bridges.dao_closure(formal, [target]))
    toolchain = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
    cmd = ["lake", "+" + toolchain, "--no-build", "--no-cache", "--rehash", "build", target]
    if subprocess.run(cmd, cwd=formal, stdout=sys.stderr).returncode:
        bridges.fail(f"in formal/ run ./lakew build {target}")
    with TemporaryDirectory(prefix="wen-votes-") as tmp:
        root = Path(tmp)
        shutil.copyfile(src, root / src.name)
        dest = root / "rows.json"
        with redirect_stdout(sys.stderr):
            log = bridges.lean(formal, toolchain, root, src.stem, root, run_args=(dest,))
        if "VoteReplay.survives" not in bridges.check_axiom_lines(src.stem, log):
            bridges.fail("missing audit of VoteReplay.survives")
        print(dest.read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
