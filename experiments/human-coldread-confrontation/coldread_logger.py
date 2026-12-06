#!/usr/bin/env python3
"""Human Cold-Read Logger (`初读` Track A + Track B wrapper).

Pure Python 3 standard library (`-O`-safe: zero bare `assert` statements).
Wraps `theories/becoming/review/HUMAN-COLD-READ-GUIDE.md` (`Track A` Theory &
Transfer Cold Read + `Track B` Toolchain & Chinese Compiler Cold Read `PRC8 M5.5`):

- Enforces `status: awaiting_human_run` by default (`init`).
- Strictly refuses to record any log if `actor_type != "human"` (never backfilling
  AI runs into human fields).
- Records elapsed time and verbatim human response, computes the SHA-256 digest of
  the canonical response payload, writes the locked record first, and ONLY THEN
  displays the scoring key path.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import time
from typing import Any, Mapping, Sequence

_THIS_FILE: Path = Path(__file__).resolve()
_THIS_DIR: Path = _THIS_FILE.parent
REPO_ROOT: Path = _THIS_FILE.parents[2]

GUIDE_REL: str = "theories/becoming/review/HUMAN-COLD-READ-GUIDE.md"
GUIDE_ZH_REL: str = "theories/becoming/review/HUMAN-COLD-READ-GUIDE.zh.md"

TRACK_MATERIALS: dict[str, dict[str, dict[str, str]]] = {
    "A": {
        "REPAIR-COOP-TRANSFER": {
            "prompt": "experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.md",
            "prompt_zh": "experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER.zh.md",
            "key": "experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.md",
            "key_zh": "experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.zh.md",
        },
        "PUBLIC-MAP-TRANSFER": {
            "prompt": "experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER.md",
            "key": "experiments/wenli-reading-transfer/PUBLIC-MAP-TRANSFER-KEY.md",
        },
    },
    "B": {
        "HUMAN-BLIND-PACKET": {
            "prompt": "experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md",
            "primer": "experiments/prc-phase3-eval/PRIMER-V1-REFERENCE.md",
            "key": "experiments/prc-phase3-eval/ANSWER-KEY-AND-RUBRIC.md",
            "scorer": "experiments/prc-phase3-eval/score_blind_eval.py",
        },
    },
}

_VALID_SCOPES: frozenset[str] = frozenset({"local_mac_rule7", "external_authorized"})
_VALID_FLUENCY: frozenset[str] = frozenset({"en", "zh", "bilingual"})
_VALID_EXPOSURE: frozenset[str] = frozenset({"none", "brief", "author"})


def create_awaiting_template(
    *,
    track: str = "A",
    reader_id: str = "",
    scope: str = "local_mac_rule7",
    script_fluency: str = "bilingual",
    prior_exposure: str = "none",
) -> dict[str, Any]:
    """Return a blank cold-read template strictly initialized to `awaiting_human_run`."""
    track_norm = track.strip().upper()
    if track_norm not in ("A", "B"):
        raise ValueError(f"track must be 'A' or 'B', got {track!r}")
    if scope not in _VALID_SCOPES:
        raise ValueError(f"scope must be one of {sorted(_VALID_SCOPES)}, got {scope!r}")
    if script_fluency not in _VALID_FLUENCY:
        raise ValueError(
            f"script_fluency must be one of {sorted(_VALID_FLUENCY)}, got {script_fluency!r}"
        )
    if prior_exposure not in _VALID_EXPOSURE:
        raise ValueError(
            f"prior_exposure must be one of {sorted(_VALID_EXPOSURE)}, got {prior_exposure!r}"
        )
    return {
        "schema_version": "1.0",
        "guide_path": GUIDE_REL,
        "status": "awaiting_human_run",
        "actor_type": "human_required_unfilled",
        "track": track_norm,
        "reader_id": reader_id,
        "scope": scope,
        "script_fluency": script_fluency,
        "prior_exposure": prior_exposure,
        "elapsed_seconds": None,
        "verbatim_response": None,
        "response_sha256": None,
        "locked_before_key": False,
        "scoring_key_path": None,
    }


def compute_response_sha256(locked_payload: Mapping[str, Any]) -> str:
    """Compute canonical SHA-256 hex digest of the locked human response payload."""
    canonical = json.dumps(locked_payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def resolve_scoring_key_relpath(track: str, material: str) -> str:
    """Resolve the relative scoring-key path without embedding any machine-local prefix."""
    track_norm = track.strip().upper()
    if track_norm not in TRACK_MATERIALS:
        raise ValueError(f"Unsupported track {track!r}; expected 'A' or 'B'")
    materials = TRACK_MATERIALS[track_norm]
    if material not in materials:
        raise ValueError(
            f"Unknown material {material!r} for Track {track_norm}. "
            f"Available: {', '.join(sorted(materials.keys()))}"
        )
    return materials[material]["key"]


def record_human_coldread(
    *,
    actor_type: str,
    track: str,
    reader_id: str,
    material: str,
    elapsed_seconds: float | int,
    verbatim_response: str,
    scope: str = "local_mac_rule7",
    script_fluency: str = "bilingual",
    prior_exposure: str = "none",
    out_path: Path | None = None,
    metadata: Mapping[str, Any] | None = None,
    _post_lock_hook: Any = None,
) -> dict[str, Any]:
    """Validate, lock SHA-256 pre-key, persist, and only then reveal scoring key path.

    Strictly rejects any `actor_type != 'human'`.
    """
    actor_norm = str(actor_type).strip().lower()
    if actor_norm != "human":
        raise ValueError(
            f"REFUSED: actor_type={actor_type!r} != 'human'. "
            "AI/model runs must NEVER be backfilled into human cold-read logs "
            "(see HUMAN-COLD-READ-GUIDE.md)."
        )

    track_norm = str(track).strip().upper()
    if track_norm not in ("A", "B"):
        raise ValueError(f"track must be 'A' or 'B', got {track!r}")
    if not str(reader_id).strip():
        raise ValueError("reader_id cannot be empty")
    if scope not in _VALID_SCOPES:
        raise ValueError(f"scope must be one of {sorted(_VALID_SCOPES)}, got {scope!r}")
    if script_fluency not in _VALID_FLUENCY:
        raise ValueError(
            f"script_fluency must be one of {sorted(_VALID_FLUENCY)}, got {script_fluency!r}"
        )
    if prior_exposure not in _VALID_EXPOSURE:
        raise ValueError(
            f"prior_exposure must be one of {sorted(_VALID_EXPOSURE)}, got {prior_exposure!r}"
        )
    if isinstance(elapsed_seconds, bool) or not isinstance(elapsed_seconds, (int, float)):
        raise ValueError(f"elapsed_seconds must be a number, got {elapsed_seconds!r}")
    if elapsed_seconds < 0:
        raise ValueError(f"elapsed_seconds must be >= 0, got {elapsed_seconds!r}")
    if not isinstance(verbatim_response, str) or not verbatim_response.strip():
        raise ValueError("verbatim_response must be a non-empty string")

    # Validate material exists before locking, without revealing the key path yet.
    key_rel = resolve_scoring_key_relpath(track_norm, material)
    recorded_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    # Step 1: Build canonical locked response payload BEFORE accessing/emitting key path.
    locked_payload: dict[str, Any] = {
        "actor_type": "human",
        "track": track_norm,
        "reader_id": str(reader_id).strip(),
        "material": material,
        "scope": scope,
        "script_fluency": script_fluency,
        "prior_exposure": prior_exposure,
        "elapsed_seconds": round(float(elapsed_seconds), 3),
        "verbatim_response": verbatim_response,
        "recorded_utc": recorded_utc,
    }
    if metadata:
        locked_payload["metadata"] = dict(metadata)

    # Step 2: Compute SHA-256 of the locked human response BEFORE revealing scoring key.
    response_sha256 = compute_response_sha256(locked_payload)

    record: dict[str, Any] = {
        "schema_version": "1.0",
        "guide_path": GUIDE_REL,
        "status": "human_response_locked_pre_key",
        "locked_before_key": True,
        "response_sha256": response_sha256,
        "locked_payload": locked_payload,
    }

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    # Optional hook for tests verifying SHA-256 lock exists prior to key lookup/reveal.
    if callable(_post_lock_hook):
        _post_lock_hook(record)

    # Step 3: Only after SHA-256 is computed and written, reveal the scoring key path.
    key_abs = REPO_ROOT / key_rel
    record["scoring_key_relpath"] = key_rel
    record["scoring_key_exists"] = key_abs.exists()
    return record


def verify_locked_record(record: Mapping[str, Any]) -> dict[str, Any]:
    """Verify actor_type, pre-key lock flag, and SHA-256 integrity of a saved record."""
    if not isinstance(record, Mapping):
        raise ValueError("Record must be a JSON object")
    status = record.get("status")
    if status == "awaiting_human_run":
        return {
            "verified": False,
            "status": "awaiting_human_run",
            "reason": "Template has not yet been completed by a human reader.",
        }
    payload = record.get("locked_payload")
    if not isinstance(payload, Mapping):
        raise ValueError("Record missing 'locked_payload' object")
    actor = str(payload.get("actor_type", "")).strip().lower()
    if actor != "human":
        raise ValueError(f"Invalid actor_type in record: {actor!r} != 'human'")
    recorded_hash = str(record.get("response_sha256", ""))
    expected_hash = compute_response_sha256(payload)
    if recorded_hash != expected_hash:
        raise ValueError(
            f"SHA-256 mismatch: recorded={recorded_hash}, computed={expected_hash}"
        )
    return {
        "verified": True,
        "status": str(status),
        "actor_type": "human",
        "response_sha256": expected_hash,
        "track": payload.get("track"),
        "material": payload.get("material"),
    }


def _interactive_log(args: argparse.Namespace) -> int:
    print("=== 见道 Human Cold-Read Logger (`初读`) ===")
    print(f"Protocol guide: {GUIDE_REL}")
    actor_type = input("Actor type (must be 'human'): ").strip()
    if actor_type.lower() != "human":
        raise ValueError(
            f"REFUSED: actor_type={actor_type!r} != 'human'. AI runs cannot be logged here."
        )
    track = (args.track or input("Track ('A' or 'B'): ").strip()).upper()
    default_mat = "REPAIR-COOP-TRANSFER" if track == "A" else "HUMAN-BLIND-PACKET"
    material = args.material or input(f"Material [{default_mat}]: ").strip() or default_mat
    reader_id = args.reader_id or input("Reader ID: ").strip()
    prompt_rel = TRACK_MATERIALS[track][material]["prompt"]
    print(f"\nOpen ONLY the prompt file now (do NOT open any key yet): {prompt_rel}")
    input("Press Enter when you start reading/answering (timer starts)...")
    t0 = time.monotonic()
    print("Paste/type your verbatim response below. End with a line containing only 'EOF':")
    lines: list[str] = []
    while True:
        try:
            line = input()
        except EOFError:
            break
        if line.strip() == "EOF":
            break
        lines.append(line)
    elapsed = args.elapsed_seconds if args.elapsed_seconds is not None else (time.monotonic() - t0)
    verbatim = "\n".join(lines)
    record = record_human_coldread(
        actor_type=actor_type,
        track=track,
        reader_id=reader_id,
        material=material,
        elapsed_seconds=elapsed,
        verbatim_response=verbatim,
        scope=args.scope,
        script_fluency=args.script_fluency,
        prior_exposure=args.prior_exposure,
        out_path=args.out,
    )
    print(f"\nLocked SHA-256 (pre-key): {record['response_sha256']}")
    if args.out is not None:
        print(f"Saved locked record to: {args.out}")
    print(f"Scoring key unlocked: {record['scoring_key_relpath']}")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="coldread_logger.py",
        description="Human Cold-Read Logger wrapping HUMAN-COLD-READ-GUIDE.md (Track A + B)",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_init = sub.add_parser("init", help="Emit an awaiting_human_run skeleton JSON")
    p_init.add_argument("--track", default="A", choices=["A", "B", "a", "b"])
    p_init.add_argument("--reader-id", default="")
    p_init.add_argument("--scope", default="local_mac_rule7")
    p_init.add_argument("--script-fluency", default="bilingual")
    p_init.add_argument("--prior-exposure", default="none")
    p_init.add_argument("--out", type=Path, default=None)

    p_log = sub.add_parser("log", help="Lock verbatim human cold-read response and compute SHA-256 pre-key")
    p_log.add_argument("--interactive", action="store_true")
    p_log.add_argument("--actor-type", default="")
    p_log.add_argument("--track", default="A")
    p_log.add_argument("--reader-id", default="")
    p_log.add_argument("--material", default="")
    p_log.add_argument("--elapsed-seconds", type=float, default=None)
    p_log.add_argument("--response-text", default="")
    p_log.add_argument("--response-file", type=Path, default=None)
    p_log.add_argument("--scope", default="local_mac_rule7")
    p_log.add_argument("--script-fluency", default="bilingual")
    p_log.add_argument("--prior-exposure", default="none")
    p_log.add_argument("--out", type=Path, default=None)
    p_log.add_argument("--json", action="store_true")

    p_verify = sub.add_parser("verify", help="Verify SHA-256 and human-only actor constraint of a saved log")
    p_verify.add_argument("log_json", type=Path)
    p_verify.add_argument("--json", action="store_true")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == "init":
            tpl = create_awaiting_template(
                track=args.track,
                reader_id=args.reader_id,
                scope=args.scope,
                script_fluency=args.script_fluency,
                prior_exposure=args.prior_exposure,
            )
            rendered = json.dumps(tpl, ensure_ascii=False, indent=2)
            if args.out is not None:
                args.out.parent.mkdir(parents=True, exist_ok=True)
                args.out.write_text(rendered + "\n", encoding="utf-8")
            print(rendered)
            return 0

        if args.command == "log":
            if args.interactive:
                return _interactive_log(args)
            response_text = args.response_text
            if args.response_file is not None:
                response_text = args.response_file.read_text(encoding="utf-8")
            if args.elapsed_seconds is None:
                raise ValueError("--elapsed-seconds is required in non-interactive mode")
            track_norm = args.track.strip().upper()
            material = args.material or (
                "REPAIR-COOP-TRANSFER" if track_norm == "A" else "HUMAN-BLIND-PACKET"
            )
            record = record_human_coldread(
                actor_type=args.actor_type,
                track=track_norm,
                reader_id=args.reader_id,
                material=material,
                elapsed_seconds=args.elapsed_seconds,
                verbatim_response=response_text,
                scope=args.scope,
                script_fluency=args.script_fluency,
                prior_exposure=args.prior_exposure,
                out_path=args.out,
            )
            if args.json:
                print(json.dumps(record, ensure_ascii=False, indent=2))
            else:
                print(f"status: {record['status']}")
                print(f"response_sha256 (locked pre-key): {record['response_sha256']}")
                print(f"scoring_key_relpath (unlocked after SHA-256 lock): {record['scoring_key_relpath']}")
            return 0

        if args.command == "verify":
            loaded = json.loads(args.log_json.read_text(encoding="utf-8"))
            res = verify_locked_record(loaded)
            if args.json:
                print(json.dumps(res, ensure_ascii=False, indent=2))
            else:
                print(f"verified={res['verified']} status={res['status']} sha256={res.get('response_sha256', '')}")
            return 0 if res.get("verified") else 1
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
