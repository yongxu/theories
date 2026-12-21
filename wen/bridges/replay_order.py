#!/usr/bin/env python3
"""Compare four questions about one dao-response-v1 table with FiniteResponse.ask."""

from __future__ import annotations

import argparse
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mirror.response import Object, evaluate, load_bundle  # noqa: E402
from wen.bridges import verify_bridges as bridges  # noqa: E402
from wen.bridges.replay_reading import same_json  # noqa: E402
from wen.bridges.replay_response import LOCAL, check_table, project, run_lean  # noqa: E402


def replay(bundle: Object, formal: Path, *, build: bool = False) -> Object:
    """Keep the cases and menu fixed. A row ID never enters the reader's input."""
    mirror = evaluate(bundle)
    late, early = bundle["before"], bundle["current"]
    visible = early["visible"]
    if not same_json({**late, "visible": visible}, early):
        raise ValueError("两版除 visible 外必须相同，请核对问题、观察者、范围、列、动作及每一行。")
    if not visible or visible[:-1] != late["visible"]:
        raise ValueError("现表 visible 必须在原有列的末尾追加一项。")

    # Separate one-row questions establish existence for each case without
    # assuming that the decision maker knows which case will occur.
    common = {**late, "visible": []}
    singles = [{**common, "rows": [row]} for row in late["rows"]]
    jobs = [project(late, "before"), project(early, "current"), project(common, "common")]
    jobs.extend(project(t, "each") for t in singles)
    results = run_lean(jobs, formal, build=build)
    if not isinstance(results, list) or len(results) != len(jobs):
        raise ValueError("expected one Lean result per projected table")

    def isolated(table: Object, result: Object) -> Object:
        audit = evaluate({"schema": bundle["schema"], "before": table, "current": table})
        return check_table(table, result, audit["current"])

    views = {
        "late": check_table(late, results[0], mirror["before"]),
        "early": check_table(early, results[1], mirror["current"]),
        "common": isolated(common, results[2]),
    }
    each = [isolated(t, r) for t, r in zip(singles, results[3:], strict=True)]
    return {
        "each": "rule" if all(t["kind"] == "rule" for t in each) else "blocked",
        **{k: t["kind"] for k, t in views.items()},
        "signal": visible[-1],
        "visible": {"late": late["visible"], "early": visible},
        "evidence": {"each": [t["cells"][0] for t in each], **{k: t["cells"] for k, t in views.items()}},
        "scope": "只核对给定情形与动作。each 逐行单问，行号只标记证据。common 要求一个动作通用。"
                 "late 只看原有读数，early 在决定前多看一项。消息能否及时取得、等候是否改变选项，均未核验。",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-json", required=True, type=Path)
    parser.add_argument("--formal-dir")
    parser.add_argument("--build", action="store_true", help="build FiniteResponse in this worktree")
    args = parser.parse_args()
    formal = LOCAL if args.build and not args.formal_dir else bridges.find_formal(args.formal_dir)
    os.environ["LEAN_NUM_THREADS"] = "1"
    try:
        with redirect_stdout(sys.stderr):
            result = replay(load_bundle(args.input_json), formal, build=args.build)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
