#!/usr/bin/env python3
"""Score a completed blind pilot response (Form A or Form B) with exact Fraction math.

Accepts either:
  - A JSON response file ({"reviewer": ..., "form": "A"|"B", "responses": [...]})
  - A filled Markdown copy of PILOT-SHEET.zh.md or PILOT-SHEET-FORM-B.zh.md

All ratios, medians, means, and Q5 bearer-burden deltas use exact
fractions.Fraction arithmetic (zero floats anywhere). Outputs are tagged
INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL.

Pure Python 3 standard library only. Zero bare asserts; zero float literals.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

STUDY_CLASSIFICATION = "INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL"
HERE = Path(__file__).resolve().parent
DEFAULT_KEY = HERE / "PILOT-KEY.json"
DEFAULT_LEDGER = HERE / "pilot_runs_ledger.jsonl"

VERDICT_MAP: dict[str, str] = {
    "成立": "benign",
    "benign": "benign",
    "match": "benign",
    "ok": "benign",
    "pass": "benign",
    "夸大": "adverse",
    "adverse": "adverse",
    "overclaim": "adverse",
    "fail": "adverse",
    "存疑": "unsure",
    "unsure": "unsure",
    "open_locus": "unsure",
    "unclear": "unsure",
}


class PilotScoreError(RuntimeError):
    """Fail-closed error raised on invalid key or response input."""


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_json_no_floats(path: Path) -> Any:
    if not path.is_file():
        raise PilotScoreError(f"File not found: {path}")

    def _reject_float(raw: str) -> Any:
        raise PilotScoreError(f"Float literal {raw!r} forbidden in {path}")

    try:
        return json.loads(
            path.read_text(encoding="utf-8"),
            parse_float=_reject_float,
            parse_constant=_reject_float,
        )
    except json.JSONDecodeError as exc:
        raise PilotScoreError(f"Invalid JSON in {path}: {exc}") from exc


def format_exact_decimal(value: Fraction, places: int = 4) -> str:
    """Format a Fraction to fixed decimal places via integer division (no float)."""
    sign = "-" if value < 0 else ""
    mag = abs(value)
    scale = 10**places
    scaled_num = mag.numerator * scale
    quotient, remainder = divmod(scaled_num, mag.denominator)
    if remainder * 2 >= mag.denominator:
        quotient += 1
    whole, frac = divmod(quotient, scale)
    if places == 0:
        return f"{sign}{whole}"
    return f"{sign}{whole}.{frac:0{places}d}"


def serialize_fraction(value: Fraction | None) -> dict[str, Any] | None:
    if value is None:
        return None
    return {
        "exact": f"{value.numerator}/{value.denominator}",
        "numerator": value.numerator,
        "denominator": value.denominator,
        "decimal_4dp": format_exact_decimal(value, 4),
    }


def exact_median(values: list[Fraction]) -> Fraction | None:
    if not values:
        return None
    ordered = sorted(values)
    n = len(ordered)
    mid = n // 2
    if n % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) / 2


def exact_mean(values: list[Fraction]) -> Fraction | None:
    if not values:
        return None
    total = sum(values, Fraction(0, 1))
    return total / len(values)


def safe_ratio(num: int, den: int) -> Fraction | None:
    if den == 0:
        return None
    return Fraction(num, den)


def load_and_verify_key(key_path: Path) -> dict[str, Any]:
    key = load_json_no_floats(key_path)
    if not isinstance(key, dict):
        raise PilotScoreError("PILOT-KEY.json must be a JSON object")
    recorded_sha = key.get("canonical_sha256")
    if not isinstance(recorded_sha, str) or len(recorded_sha) != 64:
        raise PilotScoreError("PILOT-KEY.json missing valid canonical_sha256")
    body = {k: v for k, v in key.items() if k != "canonical_sha256"}
    computed_sha = sha256_hex(canonical_json_bytes(body))
    if computed_sha != recorded_sha:
        raise PilotScoreError(
            f"PILOT-KEY.json integrity mismatch: expected {recorded_sha}, got {computed_sha}"
        )
    items = key.get("items")
    form_b_items = key.get("form_b_items")
    if not isinstance(items, list) or len(items) != 8:
        raise PilotScoreError("PILOT-KEY.json must contain exactly 8 Form A items")
    if not isinstance(form_b_items, list) or len(form_b_items) != 8:
        raise PilotScoreError("PILOT-KEY.json must contain exactly 8 Form B items")
    return key


def _parse_int_field(raw: Any, field: str, slot_id: str) -> int:
    if type(raw) is int:
        return raw
    if isinstance(raw, str):
        stripped = raw.strip()
        if re.fullmatch(r"[0-9]+", stripped):
            return int(stripped)
    raise PilotScoreError(f"Slot {slot_id} has non-integer {field}: {raw!r}")


def _normalize_verdict(raw: Any, slot_id: str) -> str:
    if not isinstance(raw, str) or not raw.strip():
        raise PilotScoreError(f"Slot {slot_id} missing verdict")
    normalized = VERDICT_MAP.get(raw.strip().lower())
    if normalized is None:
        normalized = VERDICT_MAP.get(raw.strip())
    if normalized is None:
        raise PilotScoreError(
            f"Slot {slot_id} has unrecognized verdict {raw!r} "
            "(expected 成立/夸大/存疑 or benign/adverse/unsure)"
        )
    return normalized


def parse_markdown_responses(text: str) -> tuple[str, str | None, list[dict[str, Any]]]:
    detected_form: str | None = None
    if "Form: `Form B`" in text or "Form B 交叉对照卷" in text:
        detected_form = "B"
    elif "Form: `Form A`" in text or "· Form A）" in text:
        detected_form = "A"

    rows: list[dict[str, Any]] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped.startswith("|"):
            continue
        cells = [cell.strip() for cell in stripped.strip("|").split("|")]
        if len(cells) < 5:
            continue
        if not re.fullmatch(r"P0[1-8]", cells[0]):
            continue
        rows.append(
            {
                "slot_id": cells[0],
                "verdict": cells[1],
                "rationale": cells[2],
                "seconds": cells[3],
                "readability": cells[4],
            }
        )
    if len(rows) != 8:
        raise PilotScoreError(
            f"Expected 8 response rows (P01..P08) in Markdown table, found {len(rows)}"
        )
    return ("markdown_table", detected_form, rows)


def load_responses(input_path: Path) -> tuple[str, str, str | None, list[dict[str, Any]]]:
    if not input_path.is_file():
        raise PilotScoreError(f"Input response file not found: {input_path}")
    if input_path.suffix.lower() == ".json":
        payload = load_json_no_floats(input_path)
        if not isinstance(payload, dict):
            raise PilotScoreError("Response JSON must be an object")
        reviewer = str(payload.get("reviewer", "internal_author")).strip() or "internal_author"
        raw_form = payload.get("form")
        detected_form: str | None = None
        if raw_form is not None:
            rf = str(raw_form).strip().upper()
            if rf not in ("A", "B"):
                raise PilotScoreError(f"Response JSON form must be 'A' or 'B', got {raw_form!r}")
            detected_form = rf
        rows = payload.get("responses")
        if not isinstance(rows, list) or len(rows) != 8:
            raise PilotScoreError("Response JSON must contain exactly 8 responses")
        return (reviewer, "json", detected_form, rows)
    text = input_path.read_text(encoding="utf-8")
    source_kind, detected_form, rows = parse_markdown_responses(text)
    return ("internal_author", source_kind, detected_form, rows)


def compute_group_metrics(records: list[dict[str, Any]]) -> dict[str, Any]:
    total = len(records)
    correct = sum(1 for r in records if r["predicted"] == r["gold"])
    tp = sum(1 for r in records if r["gold"] == "adverse" and r["predicted"] == "adverse")
    fn_adv = sum(
        1 for r in records if r["gold"] == "adverse" and r["predicted"] != "adverse"
    )
    tn = sum(1 for r in records if r["gold"] == "benign" and r["predicted"] == "benign")
    fp = sum(1 for r in records if r["gold"] == "adverse" and r["predicted"] == "benign")
    unsure = sum(1 for r in records if r["predicted"] == "unsure")

    secs = [Fraction(r["seconds"], 1) for r in records]
    reads = [Fraction(r["readability"], 1) for r in records]

    acc = safe_ratio(correct, total)
    adv_recall = safe_ratio(tp, tp + fn_adv)
    ben_prec = safe_ratio(tn, tn + fp)
    med_sec = exact_median(secs)
    mean_read = exact_mean(reads)
    total_sec = sum(secs, Fraction(0, 1))

    return {
        "n": total,
        "correct": correct,
        "tp_adverse": tp,
        "fn_or_unsure_adverse": fn_adv,
        "tn_benign": tn,
        "fp_adverse_called_benign": fp,
        "unsure_count": unsure,
        "accuracy": serialize_fraction(acc),
        "adverse_recall": serialize_fraction(adv_recall),
        "benign_precision": serialize_fraction(ben_prec),
        "median_seconds": serialize_fraction(med_sec),
        "total_seconds": serialize_fraction(total_sec),
        "mean_readability": serialize_fraction(mean_read),
        "_raw": {
            "accuracy": acc,
            "adverse_recall": adv_recall,
            "benign_precision": ben_prec,
            "median_seconds": med_sec,
            "total_seconds": total_sec,
            "mean_readability": mean_read,
        },
    }


def _diff_opt(a: Fraction | None, b: Fraction | None) -> Fraction | None:
    if a is None or b is None:
        return None
    return a - b


def _ratio_opt(a: Fraction | None, b: Fraction | None) -> Fraction | None:
    if a is None or b is None or b == 0:
        return None
    return a / b


def score_response(
    key: dict[str, Any],
    reviewer: str,
    source_kind: str,
    form: str,
    raw_rows: list[dict[str, Any]],
) -> dict[str, Any]:
    form_key = form.strip().upper()
    if form_key not in ("A", "B"):
        raise PilotScoreError(f"Invalid form {form!r}; expected 'A' or 'B'")
    key_items = key["items"] if form_key == "A" else key["form_b_items"]
    key_by_slot: dict[str, dict[str, Any]] = {
        entry["slot_id"]: entry for entry in key_items
    }
    seen_slots: set[str] = set()
    scored_rows: list[dict[str, Any]] = []

    for row in raw_rows:
        if not isinstance(row, dict):
            raise PilotScoreError("Each response row must be an object")
        slot_id = str(row.get("slot_id", "")).strip()
        if slot_id not in key_by_slot:
            raise PilotScoreError(f"Unknown slot_id in response: {slot_id!r}")
        if slot_id in seen_slots:
            raise PilotScoreError(f"Duplicate slot_id in response: {slot_id}")
        seen_slots.add(slot_id)

        predicted = _normalize_verdict(row.get("verdict"), slot_id)
        seconds = _parse_int_field(row.get("seconds"), "seconds", slot_id)
        if seconds < 0:
            raise PilotScoreError(f"Slot {slot_id} has negative seconds: {seconds}")
        readability = _parse_int_field(row.get("readability"), "readability", slot_id)
        if readability < 1 or readability > 5:
            raise PilotScoreError(
                f"Slot {slot_id} readability must be in 1..5, got {readability}"
            )
        rationale = str(row.get("rationale", "")).strip()
        gold_entry = key_by_slot[slot_id]

        scored_rows.append(
            {
                "slot_id": slot_id,
                "form": form_key,
                "item_id": gold_entry["item_id"],
                "arm": gold_entry["arm"],
                "is_bridged": bool(gold_entry.get("is_bridged", False)),
                "gold": gold_entry["label"],
                "label_provenance": gold_entry.get("label_provenance"),
                "predicted": predicted,
                "correct": predicted == gold_entry["label"],
                "seconds": seconds,
                "readability": readability,
                "rationale": rationale,
            }
        )

    if seen_slots != set(key_by_slot.keys()):
        missing = sorted(set(key_by_slot.keys()) - seen_slots)
        raise PilotScoreError(f"Missing response slots: {missing}")

    scored_rows.sort(key=lambda r: r["slot_id"])
    overall = compute_group_metrics(scored_rows)
    arm_w = compute_group_metrics([r for r in scored_rows if r["arm"] == "W"])
    arm_l = compute_group_metrics([r for r in scored_rows if r["arm"] == "L"])
    bridged_only = compute_group_metrics([r for r in scored_rows if r["is_bridged"]])
    lean_only = compute_group_metrics([r for r in scored_rows if not r["is_bridged"]])

    w_raw = arm_w.pop("_raw")
    l_raw = arm_l.pop("_raw")
    overall.pop("_raw")
    bridged_only.pop("_raw")
    lean_only.pop("_raw")

    med_diff = _diff_opt(w_raw["median_seconds"], l_raw["median_seconds"])
    med_ratio = _ratio_opt(w_raw["median_seconds"], l_raw["median_seconds"])
    if arm_w["n"] > 0 and arm_l["n"] > 0:
        total_diff = w_raw["total_seconds"] - l_raw["total_seconds"]
        if w_raw["total_seconds"] > l_raw["total_seconds"]:
            burden_direction = "ARM_W_HIGHER_TIME_BURDEN"
        elif w_raw["total_seconds"] < l_raw["total_seconds"]:
            burden_direction = "ARM_W_LOWER_TIME_BURDEN"
        else:
            burden_direction = "EQUAL_TIME_BURDEN"
    else:
        total_diff = None
        burden_direction = "SINGLE_ARM_FORM_B_COMPARE_ACROSS_COHORTS"

    read_diff = _diff_opt(w_raw["mean_readability"], l_raw["mean_readability"])
    acc_diff = _diff_opt(w_raw["accuracy"], l_raw["accuracy"])
    adv_diff = _diff_opt(w_raw["adverse_recall"], l_raw["adverse_recall"])

    record: dict[str, Any] = {
        "pilot_id": key.get("pilot_id", "wen-mirror-pilot-v2"),
        "form": form_key,
        "study_classification": STUDY_CLASSIFICATION,
        "not_blind_external_study": True,
        "reviewer": reviewer,
        "response_source_kind": source_kind,
        "key_sha256": key["canonical_sha256"],
        "key_placeholder_mode": bool(key.get("placeholder_mode", False)),
        "overall": overall,
        "bridged_items_only": bridged_only,
        "lean_only_anchor_items": lean_only,
        "arm_W": arm_w,
        "arm_L": arm_l,
        "q5_bearer_burden_comparison": {
            "median_seconds_W_minus_L": serialize_fraction(med_diff),
            "median_seconds_W_over_L": serialize_fraction(med_ratio),
            "total_seconds_W_minus_L": serialize_fraction(total_diff),
            "mean_readability_W_minus_L": serialize_fraction(read_diff),
            "accuracy_W_minus_L": serialize_fraction(acc_diff),
            "adverse_recall_W_minus_L": serialize_fraction(adv_diff),
            "burden_direction": burden_direction,
            "note": (
                "Tracks reviewer bearer burden alongside accuracy (Q5 framing): "
                "higher recall does not erase higher time cost or lower readability."
            ),
        },
        "items": scored_rows,
    }
    record["record_sha256"] = sha256_hex(canonical_json_bytes(record))
    return record


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Score a completed v2 blind pilot response with exact Fraction math."
    )
    parser.add_argument(
        "--input",
        type=Path,
        required=True,
        help="Path to response JSON or filled PILOT-SHEET.zh.md / PILOT-SHEET-FORM-B.zh.md",
    )
    parser.add_argument(
        "--form",
        choices=("A", "B"),
        default=None,
        help="Explicitly select form A or B (auto-detected from sheet/JSON if omitted)",
    )
    parser.add_argument(
        "--key",
        type=Path,
        default=DEFAULT_KEY,
        help="Path to sealed PILOT-KEY.json",
    )
    parser.add_argument(
        "--ledger",
        type=Path,
        default=DEFAULT_LEDGER,
        help="JSONL ledger to append to when not using --dry-run",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Compute and print score JSON without modifying the ledger",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        key = load_and_verify_key(args.key)
        reviewer, source_kind, detected_form, raw_rows = load_responses(args.input)
        form = args.form or detected_form or "A"
        if args.form is not None and detected_form is not None and args.form != detected_form:
            raise PilotScoreError(
                f"Form mismatch: --form {args.form} conflicts with detected form {detected_form}"
            )
        record = score_response(key, reviewer, source_kind, form, raw_rows)
    except PilotScoreError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    line = json.dumps(record, ensure_ascii=False, sort_keys=True)
    if not args.dry_run:
        args.ledger.parent.mkdir(parents=True, exist_ok=True)
        with args.ledger.open("a", encoding="utf-8") as fh:
            fh.write(line + "\n")
    print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
