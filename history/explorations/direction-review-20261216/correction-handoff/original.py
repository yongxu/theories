"""Read only the pinned source and two historical ledgers; no simulator rerun."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REV = "23146ddb4f33ec7efa6e0901bfe9c8cfe26c1ada"
BASE = "empirical/synthetic/inquiry-inheritance"
ROOT = Path(__file__).resolve().parents[4]
FILES = ("source.py", "heir.py", "lab.py", "learn.py", "room/run.py", "room/field.py",
         "room/choice.py", "renewal/listen.py", "renewal/panel.py", "feedback/lives.py",
         "feedback/work.py", "renewal/ledger.jsonl.gz", "feedback/ledger.jsonl.gz")
FOUR = (1268346, 1268361, 1268378, 1268420)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def snapshot(folder):
    folder = Path(folder)
    for name in FILES:
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(subprocess.check_output(["git", "show", f"{REV}:{BASE}/{name}"], cwd=ROOT))
    return folder


def rows(path):
    with gzip.open(path, "rt", encoding="utf8") as src:
        for line in src:
            yield json.loads(line)


def cases(folder):
    old = iter(rows(folder / "renewal/ledger.jsonl.gz"))
    later = iter(rows(folder / "feedback/ledger.jsonl.gz"))
    for seed in range(1268301, 1268429):
        src = next(old)
        require(src["seed"] == seed, "wrong start")
        for rep in range(32 if seed in FOUR else 1):
            ext = next(later)
            require((ext["seed"], ext["rep"]) == (seed, rep), "mismatched future")
            yield src, ext
    require(next(old, None) is None and next(later, None) is None, "extra records")


def using_original(main):
    with TemporaryDirectory() as temp:
        folder = snapshot(temp)
        sys.path.insert(0, str(folder / "feedback"))
        import lives
        require(lives.FOUR == FOUR and lives.work.DUE == 48*1024 and
                lives.work.FEES["live"] == 49, "different prices")
        main(lives, cases(folder))
