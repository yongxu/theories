"""Verify line-marked archived declarations against a pinned commit in the local repository."""
import re
import subprocess
from functools import lru_cache
from pathlib import Path

BASE = "51a1415c6735e7d335ae750331a5ea5ef3d6c4eb"
HERE = Path(__file__).resolve().parent


def git(*args):
    return subprocess.check_output(["git", "-c", "core.fsmonitor=false", *args], cwd=HERE).decode()


@lru_cache(maxsize=None)
def source(name):
    return git("show", BASE + ":" + name).splitlines()


def check():
    if git("rev-parse", "archive/v1-final^{commit}").strip() != BASE:
        raise ValueError("archive tag mismatch")
    for name, expected in [("ArchiveScope.lean", 19), ("OrbitAudit.lean", 5)]:
        rows = (HERE / name).read_text().splitlines()
        count = 0
        for i, header in enumerate(rows):
            part = re.fullmatch(r"-- (.+\.lean) L(\d+)-(\d+)", header)
            if part:
                path, left, right = part.groups()
                a, b = int(left) - 1, int(right)
                original = source(path)[a:b]
                if b <= a or len(original) != b-a or rows[i+1:i+1+b-a] != original:
                    raise ValueError("mismatch " + header)
                count += 1
        if count != expected:
            raise ValueError(f"unexpected excerpt count in {name}: {count}")
        print(f"{name}: {count} excerpts line-identical at {BASE}")


if __name__ == "__main__":
    check()
