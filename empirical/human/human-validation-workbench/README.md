# External Human-Validation Workbench (`HVW1` · 外部真人验证工作台)

> **Status / 状态:** `awaiting_human_run` — `0` real human validation runs recorded yet (`frozen: 2026-12-09`; strictly local on `127.0.0.1` until external sharing is authorized per [`AGENTS.md`](../../AGENTS.md) Rule 7).  
> **Model–World Boundary (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS` — finite participant logs can falsify usability or blind spots, never certify eternal safety.  
> **Is–Ought Boundary (`独 ⊭`):** `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` — `lean_anchors == []` on all participant/normative records ([`THEWAY.md`](../../THEWAY.md)).

Pure Python 3.11+ standard-library local workbench (`PYTHONDONTWRITEBYTECODE=1 python3 -B -O`) with zero external network calls, zero paid compute, strict `127.0.0.1` loopback web UI, `actor_type == "human"` enforcement, SHA-256 payload locks, and 7-day kill-criterion scoring (`retention >= 70%`, `compact_flags <= 6.0`, `too_verbose <= 50%`).

## Files / 文件清单

- [`PROTOCOL.md`](PROTOCOL.md): Bilingual ZH/EN pre-registered protocol, `actor_type == "human"` guard, 7-day kill criteria, SHA-256 lock, and `验 ⊭` / `独 ⊭` firewalls.
- [`PARTICIPANT-GUIDE.md`](PARTICIPANT-GUIDE.md): Bilingual ZH/EN step-by-step participant onboarding and daily session instructions.
- [`schema/session_record.schema.json`](schema/session_record.schema.json): JSON schema enforcing `actor_type == "human"`, `lean_anchors == []`, `NEVER_CERTIFIED_BY_FINITE_LOGS`, and `unmapped_edge` capture.
- [`workbench.py`](workbench.py): Pure-stdlib CLI (`init`, `session`, `serve`, `validate`, `report`, `dry-run`) and `127.0.0.1` loopback HTTP UI.
- [`test_workbench.py`](test_workbench.py): End-to-end loopback HTTP, CLI, schema, actor-type guard, SHA-256 lock, and zero-external-socket test suite.

## Quickstart / 快速开始

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py dry-run
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/human-validation-workbench/test_workbench.py -v

# Local human workspace (explicit opt-in; never backfilled by AI):
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py init --workspace /tmp/hvw1_local --participant p01
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-validation-workbench/workbench.py serve --workspace /tmp/hvw1_local --host 127.0.0.1 --port 8791
```

Companion cold-read bench: [`human-coldread-confrontation`](../human-coldread-confrontation/README.md) · [`HUMAN-COLD-READ-GUIDE.md`](../../theories/becoming/review/HUMAN-COLD-READ-GUIDE.md).
