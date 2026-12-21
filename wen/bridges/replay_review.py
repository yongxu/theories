"""Replay fixed PRW-04 snapshots without opening a timing ledger. Use --emit for JSON."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from mirror import prw_phi as prw  # noqa: E402
from mirror.second_checker import extract_lean_declaration_statement_sha256, sha256_file  # noqa: E402

KIT = "docs/design/nature-of-wen/prw_phi_intake"
UNIT = "PRW-04"
SOURCE, TARGET = prw.REVIEW_TARGETS[UNIT]
OUTPUT = ROOT / "wen/web/revision-prw.json"


def show(rev, path):
    try:
        return subprocess.check_output(["git", "show", f"{rev}:{path}"], cwd=ROOT,
                                       stderr=subprocess.PIPE,
                                       env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
    except (FileNotFoundError, subprocess.CalledProcessError) as exc:
        raise ValueError(f"无法读取 {rev}:{path}。复核需本地 Git 和含该版本的仓库历史。") from exc


def row(root, key, rev, version, *, digest_only=False):
    source = root / SOURCE
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_bytes(show(rev, SOURCE))
    spec = json.loads(show(rev, f"{KIT}/cases/{UNIT}_spec.json"))
    saved = json.loads(show(rev, f"{KIT}/out/{UNIT}_intake.json"))
    entry = saved["intake_entry_skeleton"]
    digest = sha256_file(source)
    if digest_only:
        # Change exactly the same field on both sides. Keep the original line.
        entry["artifact_sha256"] = spec["artifact_sha256"] = digest
    replay = prw.run_prw_phi_intake_from_dict(spec)
    matches = json.dumps(replay, sort_keys=True) == json.dumps(saved, sort_keys=True)
    line = int(entry["verdict_anchor"].rsplit(":", 1)[1])
    text = source.read_text(encoding="utf-8").splitlines()[line - 1]
    header = extract_lean_declaration_statement_sha256(source, TARGET)
    values = {"match": matches, "digest": digest == entry["artifact_sha256"],
              "name": TARGET.split(".")[-1] in text}
    answer = line == header["start_line"]
    # The production check also requires the digest. Run it on this frozen tree.
    with patch.object(prw, "REPO_ROOT", root):
        try:
            prw.check_review_anchor(entry, UNIT)
        except ValueError:
            accepted = False
        else:
            accepted = True
    if accepted != (values["digest"] and answer):
        raise ValueError(f"{rev} 的原件核验与复算不符。")
    label = f"{version} · {rev} 第 {line} 行 · {' '.join(text.split()[:2])}"
    return {"id": key, "label": label, "values": values, "answer": answer}


def replay_claim(root):
    context = {
        "question": "PRW-04 引用的行号能定位到声明开头吗？",
        "observer": "复查引文的人",
        "scope": f"固定版本的 {SOURCE}，核对 {TARGET.split('.')[-1]}。回执指按规格复算的整份输出。"
                 "反事实只替换规格和回执中的文件摘要。这里只问行号，不代表已完成人审或可以入账。"
                 "表内成立也不保证对其他文件成立。",
    }
    table = {**context, "columns": [{"id": "match", "label": "规格与回执吻合"},
                                     {"id": "digest", "label": "文件摘要仍吻合"},
                                     {"id": "name", "label": "所引行含定理名"}],
             "visible": ["match"]}
    before = [row(root, "before", "471e7da7b2^", "移位前")]
    current = [row(root, "old", "2c0b3cb232^", "移位后"),
               row(root, "digest_only", "2c0b3cb232^", "反事实，仅换摘要", digest_only=True),
               row(root, "fixed", "2c0b3cb232", "修正后")]
    return {"schema": "wen-claim-v1", "sentence": "只要「规格与回执吻合」，就「能定位到声明开头」。",
            "meaning": "能定位到声明开头",
            "bundle": {"schema": "dao-reading-v1", "before": {**table, "rows": before},
                       "current": {**table, "rows": current}},
            "binding": {**context, "columns": ["match"], "action": None}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="将复算的交接文件写到标准输出")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory() as tmp:
            wire = json.dumps(replay_claim(Path(tmp)), ensure_ascii=False, indent=2) + "\n"
        if args.emit:
            sys.stdout.write(wire)
        elif OUTPUT.read_bytes() != wire.encode("utf-8"):
            raise ValueError(f"{OUTPUT.name} 和复算结果不一致，请用 --emit 查看差异。")
        else:
            print("PRW-04 固定版本与反事实均已复算，交接文件一致。")
    except (ValueError, OSError) as error:
        parser.error(str(error))
