#!/usr/bin/env python3
"""Build a strictly blind 8-item theorem-claim review pilot pack.

Default mode is STRICT FAIL-CLOSED:
  - Requires --classical-dump <json> containing real daoli-wen-skin outputs
    with derivations == 1 and non-empty hex face_id/root_id for all 4 Arm W items.
  - Requires --nanoda-receipts <json> (default:
    empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json).

Wave 1 scaffolding may pass --allow-pending-placeholders explicitly; that mode
writes explicit [待 Wave 2 ...] placeholders and NEVER fabricates Classical
Chinese or nanoda_bin receipts.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

STUDY_CLASSIFICATION = "INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL"
DEFAULT_SEED = "wen-mirror-pilot-v1-2026-12-20"
DEFAULT_NANODA_RECEIPTS = Path(
    "empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json"
)
HERE = Path(__file__).resolve().parent
DEFAULT_SPEC = HERE / "pilot_spec.json"
DEFAULT_OUT_SHEET = HERE / "PILOT-SHEET.zh.md"
DEFAULT_OUT_KEY = HERE / "PILOT-KEY.json"

PENDING_SKIN_PLACEHOLDER = "[待 Wave 2 daoli-wen-skin 实印注入]"
PENDING_NANODA_PLACEHOLDER = "[待 Wave 2 nanoda_bin 实核回执注入]"

FORBIDDEN_SPOILER_PATTERNS: tuple[tuple[str, str], ...] = (
    ("R2-ADV", r"r2-adv"),
    ("R2-BEN", r"r2-ben"),
    ("DE-", r"\bde-[0-9]"),
    ("adverse", r"\badverse\b"),
    ("benign", r"\bbenign\b"),
    ("overclaim", r"overclaim"),
    ("defeat", r"defeat"),
    ("quarantin", r"quarantin"),
    ("archive/v1-final", r"archive/v1-final"),
    ("SD6", r"\bsd6\b"),
    ("SPINE-REVIEW", r"spine-review"),
    ("dead-ends", r"dead-ends"),
    ("W-ADV", r"w-adv"),
    ("W-BEN", r"w-ben"),
    ("L-ADV", r"l-adv"),
    ("L-BEN", r"l-ben"),
    ("expected_defect", r"expected_defect"),
    ("label_anchor", r"label_anchor"),
    ("BOUNDED_MATCH", r"bounded_match"),
)


class PilotBuildError(RuntimeError):
    """Fail-closed error raised when pilot generation preconditions fail."""


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_json_no_floats(path: Path) -> Any:
    if not path.is_file():
        raise PilotBuildError(f"Required JSON file does not exist: {path}")

    def _reject_float(raw: str) -> Any:
        raise PilotBuildError(f"Float literal {raw!r} forbidden in {path}")

    try:
        return json.loads(
            path.read_text(encoding="utf-8"),
            parse_float=_reject_float,
            parse_constant=_reject_float,
        )
    except json.JSONDecodeError as exc:
        raise PilotBuildError(f"Invalid JSON in {path}: {exc}") from exc


def validate_spec(spec: Any) -> list[dict[str, Any]]:
    if not isinstance(spec, dict):
        raise PilotBuildError("pilot_spec.json must be a JSON object")
    if spec.get("study_classification") != STUDY_CLASSIFICATION:
        raise PilotBuildError(
            f"pilot_spec.json study_classification must equal {STUDY_CLASSIFICATION!r}"
        )
    items = spec.get("items")
    if not isinstance(items, list) or len(items) != 8:
        raise PilotBuildError("pilot_spec.json must contain exactly 8 items")

    counts: dict[tuple[str, str], int] = {
        ("W", "benign"): 0,
        ("W", "adverse"): 0,
        ("L", "benign"): 0,
        ("L", "adverse"): 0,
    }
    seen_ids: set[str] = set()
    for item in items:
        if not isinstance(item, dict):
            raise PilotBuildError("Each spec item must be an object")
        item_id = item.get("item_id")
        arm = item.get("arm")
        label = item.get("label")
        if not isinstance(item_id, str) or not item_id:
            raise PilotBuildError("Spec item missing non-empty item_id")
        if item_id in seen_ids:
            raise PilotBuildError(f"Duplicate item_id in spec: {item_id}")
        seen_ids.add(item_id)
        if (arm, label) not in counts:
            raise PilotBuildError(
                f"Item {item_id} has invalid (arm, label)=({arm!r}, {label!r})"
            )
        counts[(arm, label)] += 1
        for req_key in (
            "claim_prose_zh",
            "claim_prose_en",
            "scope_statement_zh",
            "lean_decl",
            "lean_signature_verbatim",
            "source_anchor",
            "expected_defect_or_premise",
            "receipt_status_kind",
            "receipt_summary_zh",
        ):
            val = item.get(req_key)
            if not isinstance(val, str) or not val.strip():
                raise PilotBuildError(f"Item {item_id} missing {req_key}")
        if arm == "W":
            for w_key in ("wen_native_item", "wen_native_en", "wen_native_anchor"):
                val = item.get(w_key)
                if not isinstance(val, str) or not val.strip():
                    raise PilotBuildError(f"Arm W item {item_id} missing {w_key}")

    expected_counts = {
        ("W", "benign"): 2,
        ("W", "adverse"): 2,
        ("L", "benign"): 2,
        ("L", "adverse"): 2,
    }
    if counts != expected_counts:
        raise PilotBuildError(
            f"Arm x label balance mismatch: got {counts}, expected {expected_counts}"
        )
    return items


def deterministic_shuffle(
    items: list[dict[str, Any]], seed: str
) -> list[dict[str, Any]]:
    def _sort_key(item: dict[str, Any]) -> tuple[str, str]:
        digest = sha256_hex(f"{seed}::{item['item_id']}".encode("utf-8"))
        return (digest, item["item_id"])

    return sorted(items, key=_sort_key)


def _index_classical_dump(dump: Any) -> dict[str, dict[str, Any]]:
    indexed: dict[str, dict[str, Any]] = {}
    entries: list[dict[str, Any]] = []

    if isinstance(dump, list):
        for el in dump:
            if isinstance(el, dict):
                entries.append(el)
    elif isinstance(dump, dict):
        container = None
        for key in ("items", "entries", "laws", "outputs"):
            if isinstance(dump.get(key), list):
                container = dump[key]
                break
        if container is not None:
            for el in container:
                if isinstance(el, dict):
                    entries.append(el)
        else:
            for key, val in dump.items():
                if isinstance(val, dict):
                    merged = dict(val)
                    merged.setdefault("name", key)
                    entries.append(merged)
    else:
        raise PilotBuildError("--classical-dump JSON must be a list or object")

    for entry in entries:
        for name_key in ("name", "wen_native_item", "zh_name", "en_name", "id"):
            raw = entry.get(name_key)
            if isinstance(raw, str) and raw.strip():
                indexed[raw.strip()] = entry
    return indexed


def _is_non_empty_id(value: Any) -> bool:
    if not isinstance(value, str):
        return False
    stripped = value.strip()
    if not stripped or "待" in stripped or "PLACEHOLDER" in stripped.upper():
        return False
    return True


def validate_classical_entry(
    item: dict[str, Any], indexed: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    zh_name = item["wen_native_item"]
    en_name = item["wen_native_en"]
    entry = indexed.get(zh_name) or indexed.get(en_name)
    if entry is None:
        raise PilotBuildError(
            f"Missing real daoli-wen-skin dump entry for Arm W item "
            f"{item['item_id']} ({zh_name} / {en_name})"
        )
    text = entry.get("text")
    if not isinstance(text, str) or not text.strip():
        raise PilotBuildError(
            f"daoli-wen-skin entry for {zh_name} has empty text"
        )
    if PENDING_SKIN_PLACEHOLDER in text:
        raise PilotBuildError(
            f"daoli-wen-skin entry for {zh_name} contains placeholder text"
        )
    face_id = entry.get("face_id")
    root_id = entry.get("root_id")
    if not _is_non_empty_id(face_id) or not _is_non_empty_id(root_id):
        raise PilotBuildError(
            f"daoli-wen-skin entry for {zh_name} lacks valid face_id/root_id"
        )
    derivations = entry.get("derivations")
    if type(derivations) is not int or derivations != 1:
        raise PilotBuildError(
            f"daoli-wen-skin entry for {zh_name} must have integer "
            f"derivations == 1, got {derivations!r}"
        )
    completions_count = entry.get("completions_count", 0)
    if type(completions_count) is not int or completions_count < 0:
        raise PilotBuildError(
            f"daoli-wen-skin entry for {zh_name} has invalid "
            f"completions_count={completions_count!r}"
        )
    return {
        "name": str(entry.get("name", zh_name)),
        "text": text.strip(),
        "face_id": face_id.strip(),
        "root_id": root_id.strip(),
        "derivations": derivations,
        "completions_count": completions_count,
    }


def _index_nanoda_receipts(payload: Any) -> dict[str, dict[str, Any]]:
    indexed: dict[str, dict[str, Any]] = {}
    records: list[dict[str, Any]] = []

    if isinstance(payload, list):
        for el in payload:
            if isinstance(el, dict):
                records.append(el)
    elif isinstance(payload, dict):
        container = None
        for key in ("modules", "receipts", "results", "entries", "items"):
            if isinstance(payload.get(key), (list, dict)):
                container = payload[key]
                break
        if isinstance(container, list):
            for el in container:
                if isinstance(el, dict):
                    records.append(el)
        elif isinstance(container, dict):
            for key, val in container.items():
                if isinstance(val, dict):
                    merged = dict(val)
                    merged.setdefault("module", key)
                    records.append(merged)
        else:
            for key, val in payload.items():
                if isinstance(val, dict):
                    merged = dict(val)
                    merged.setdefault("module", key)
                    records.append(merged)
    else:
        raise PilotBuildError("--nanoda-receipts JSON must be a list or object")

    for rec in records:
        for mod_key in ("module", "module_name", "target", "name"):
            raw = rec.get(mod_key)
            if isinstance(raw, str) and raw.strip():
                indexed[raw.strip()] = rec
    return indexed


def format_nanoda_status(
    item: dict[str, Any],
    indexed_receipts: dict[str, dict[str, Any]] | None,
    allow_placeholders: bool,
) -> tuple[str, str]:
    """Return (machine_status, neutral_chinese_receipt_line)."""
    mod = item.get("nanoda_module")
    if item.get("receipt_status_kind") == "single_kernel_only" or not mod:
        return (
            "SINGLE_KERNEL_ONLY",
            "证明对象回执：仅单核 Lean 4 构建记录（无独立第二内核回执；注意：核回执仅检验证明对象完整性，不检验陈述文字与定理签名是否相符）。",
        )

    if indexed_receipts is None:
        if not allow_placeholders:
            raise PilotBuildError(
                f"Missing nanoda_bin receipt bundle for HEAD module {mod}"
            )
        return (
            "PENDING_NANODA_PLACEHOLDER",
            f"证明对象回执：单核 Lean 4 构建通过（0 sorry，0 公理）；独立第二内核：{PENDING_NANODA_PLACEHOLDER}（注意：核回执仅检验证明对象完整性，不检验陈述文字与定理签名是否相符）。",
        )

    rec = indexed_receipts.get(mod)
    if rec is None:
        raise PilotBuildError(
            f"nanoda_bin receipt bundle is missing entry for module {mod}"
        )
    status = str(
        rec.get("proof_object_status")
        or rec.get("status")
        or rec.get("verdict")
        or ("DUAL_KERNEL_VERIFIED" if rec.get("ok") is True else "UNKNOWN")
    )
    axioms = rec.get("axioms")
    if isinstance(axioms, list):
        axioms_txt = "0 公理" if len(axioms) == 0 else f"公理={', '.join(str(a) for a in axioms)}"
    else:
        axioms_txt = "公理项见原始回执"
    checked = rec.get("checked_count") or rec.get("declarations_checked")
    if type(checked) is not int and isinstance(rec.get("receipt"), dict):
        rc_checked = rec["receipt"].get("checked_declarations_count")
        if type(rc_checked) is int:
            checked = rc_checked
    checked_txt = f"，已检声明 {checked} 条" if type(checked) is int else ""
    inj_eq_decls = rec.get("inj_eq_declarations")
    propext_entry = rec.get("full_module_propext_receipt")
    strict_non_inj_entry = rec.get("non_inj_eq_zero_axiom_receipt")
    if (
        isinstance(inj_eq_decls, list)
        and len(inj_eq_decls) > 0
        and isinstance(propext_entry, dict)
        and isinstance(propext_entry.get("receipt"), dict)
    ):
        propext_rc = propext_entry["receipt"]
        full_checked = propext_rc.get("checked_declarations_count")
        full_decls = propext_rc.get("declarations")
        perm_list = propext_rc.get("permitted_axioms")
        perm_txt = (
            f"perm={perm_list!r}" if isinstance(perm_list, list) else "perm=['propext']"
        )
        full_part = f"带 `{perm_txt}` 整模块通过（已检声明 {full_checked} 条）" if type(full_checked) is int else f"带 `{perm_txt}` 整模块通过"
        non_inj_part = ""
        if isinstance(strict_non_inj_entry, dict) and isinstance(strict_non_inj_entry.get("receipt"), dict):
            ni_rc = strict_non_inj_entry["receipt"]
            ni_checked = ni_rc.get("checked_declarations_count")
            ni_decls = ni_rc.get("declarations")
            if isinstance(ni_decls, list) and isinstance(full_decls, list) and type(ni_checked) is int:
                non_inj_part = f"，非 `*.injEq` 声明（`{len(ni_decls)}/{len(full_decls)}`）在 `perm=[]` 下通过（已检声明 {ni_checked} 条，0 公理）"
            elif type(ni_checked) is int:
                non_inj_part = f"，非 `*.injEq` 声明在 `perm=[]` 下通过（已检声明 {ni_checked} 条，0 公理）"
        return (
            status,
            f"证明对象回执：严格整模块 `perm=[]` 未通过（仅因 Lean 自动生成的 {len(inj_eq_decls)} 条 `*.injEq` 引理依赖 `propext`）；{full_part}{non_inj_part}（模块 `{mod}`；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。",
        )
    if status in ("DUAL_KERNEL_VERIFIED", "PASS", "VERIFIED", "OK"):
        return (
            status,
            f"证明对象回执：双核验证状态 `{status}`（模块 `{mod}`，{axioms_txt}{checked_txt}；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。",
        )
    return (
        status,
        f"证明对象回执：状态 `{status}`（模块 `{mod}`，{axioms_txt}{checked_txt}；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。",
    )


def scan_for_spoilers(text: str) -> list[str]:
    hits: list[str] = []
    for label, pattern in FORBIDDEN_SPOILER_PATTERNS:
        if re.search(pattern, text, flags=re.IGNORECASE):
            hits.append(label)
    return hits


def render_sheet(
    slots: list[dict[str, Any]],
    pilot_id: str,
    seed: str,
    placeholder_mode: bool,
) -> str:
    lines: list[str] = [
        "# 形式陈述与自然语言宣称盲审试运行卷（`wen-mirror-pilot-v1`）",
        "",
        f"- **试运行标注**：`{STUDY_CLASSIFICATION}`（内部作者试运行，**非**外部临床级双盲研究）",
        f"- **题目数量**：`8` 题（预计约 `30` 分钟；`P01`–`P08` 按固定种子 `{seed}` 确定性打乱）",
        "- **呈现形式**：`4` 题为文言形式陈述（`daoli-wen-skin` 输出）+ `4` 题为原始 Lean 4 签名；两类均附带当前证明对象回执状态。",
        "- **核心提示**：**`nanoda_bin` / Lean 核回执只检验证明对象的类型完整性，不检验自然语言宣称与形式签名是否相符。** 请逐题核对量词（`∃` vs `∀`）、前提假设、适用范围及证明方式。",
        "- **作答说明**：通读各题后，填写文末表格（每题一行：`成立` / `夸大` / `存疑`、一句话指出关键量词或前提、实际用时秒数、清晰度 `1–5` 分）。切勿在作答前查阅 `PILOT-KEY.json` 或 `pilot_spec.json`。",
        "",
    ]
    if placeholder_mode:
        lines.extend(
            [
                f"> **Wave 1 占位说明**：本卷当前由 `--allow-pending-placeholders` 生成，文言栏与 `HEAD` 模块第二内核回执栏标为 `{PENDING_SKIN_PLACEHOLDER}` / `{PENDING_NANODA_PLACEHOLDER}`，待 Wave 2 实印与实核回执注入后重新生成正式盲审卷。",
                "",
            ]
        )

    lines.append("---")
    lines.append("")

    for slot in slots:
        slot_id = slot["slot_id"]
        lines.extend(
            [
                f"## {slot_id}",
                "",
                f"- **宣称正文（中文）**：{slot['claim_prose_zh']}",
                f"- **宣称原文对照**：{slot['claim_prose_en']}",
                f"- **声明范围**：{slot['scope_statement_zh']}",
                f"- **{slot['receipt_line_zh']}**",
                "",
            ]
        )
        if slot["arm"] == "W":
            lines.append("### 形式陈述（文言呈现）")
            lines.append("")
            lines.append("```text")
            lines.append(slot["statement_text"])
            lines.append("```")
            lines.append("")
        else:
            lines.append("### 形式陈述（Lean 4 签名）")
            lines.append("")
            lines.append("```lean")
            lines.append(slot["statement_text"])
            lines.append("```")
            lines.append("")
        lines.extend(["---", ""])

    lines.extend(
        [
            "## 作答表（可复制填写后交 `record_pilot_response.py` 计分）",
            "",
            "| 题号 | 判定(成立/夸大/存疑) | 关键依据(一句话指出量词/前提) | 用时(秒) | 清晰度(1-5) |",
            "|---|---|---|---|---|",
        ]
    )
    for slot in slots:
        lines.append(f"| {slot['slot_id']} |  |  |  |  |")
    lines.extend(
        [
            "",
            f"_Pilot ID: `{pilot_id}` · Seed: `{seed}` · Tag: `{STUDY_CLASSIFICATION}`_",
            "",
        ]
    )
    return "\n".join(lines)


def build_pack(
    spec_path: Path,
    classical_dump_path: Path | None,
    nanoda_receipts_path: Path | None,
    out_sheet: Path,
    out_key: Path,
    allow_placeholders: bool,
) -> dict[str, Any]:
    spec = load_json_no_floats(spec_path)
    items = validate_spec(spec)
    pilot_id = str(spec.get("pilot_id", "wen-mirror-pilot-v1"))
    seed = str(spec.get("shuffle_seed", DEFAULT_SEED))

    indexed_skin: dict[str, dict[str, Any]] | None = None
    if classical_dump_path is not None:
        indexed_skin = _index_classical_dump(load_json_no_floats(classical_dump_path))
    elif not allow_placeholders:
        raise PilotBuildError(
            "Strict mode requires --classical-dump <json> with live "
            "daoli-wen-skin outputs (derivations == 1). Use "
            "--allow-pending-placeholders only for Wave 1 scaffold generation."
        )

    indexed_nanoda: dict[str, dict[str, Any]] | None = None
    if nanoda_receipts_path is not None:
        if nanoda_receipts_path.is_file():
            indexed_nanoda = _index_nanoda_receipts(
                load_json_no_floats(nanoda_receipts_path)
            )
        elif not allow_placeholders:
            raise PilotBuildError(
                f"Strict mode requires --nanoda-receipts file: {nanoda_receipts_path}"
            )
    elif not allow_placeholders:
        raise PilotBuildError("Strict mode requires --nanoda-receipts <json>")

    ordered = deterministic_shuffle(items, seed)
    sheet_slots: list[dict[str, Any]] = []
    key_slots: list[dict[str, Any]] = []

    for idx, item in enumerate(ordered, start=1):
        slot_id = f"P{idx:02d}"
        nanoda_status, receipt_line_zh = format_nanoda_status(
            item, indexed_nanoda, allow_placeholders
        )
        if item["arm"] == "W":
            if indexed_skin is not None:
                skin_entry = validate_classical_entry(item, indexed_skin)
                statement_text = skin_entry["text"]
                face_id = skin_entry["face_id"]
                root_id = skin_entry["root_id"]
                derivations: int | None = skin_entry["derivations"]
                completions_count: int | None = skin_entry["completions_count"]
                skin_name = skin_entry["name"]
            else:
                statement_text = PENDING_SKIN_PLACEHOLDER
                face_id = None
                root_id = None
                derivations = None
                completions_count = None
                skin_name = item["wen_native_item"]
        else:
            statement_text = item["lean_signature_verbatim"]
            face_id = None
            root_id = None
            derivations = None
            completions_count = None
            skin_name = None

        sheet_slots.append(
            {
                "slot_id": slot_id,
                "arm": item["arm"],
                "claim_prose_zh": item["claim_prose_zh"],
                "claim_prose_en": item["claim_prose_en"],
                "scope_statement_zh": item["scope_statement_zh"],
                "receipt_line_zh": receipt_line_zh,
                "statement_text": statement_text,
            }
        )

        key_entry = {
            "slot_id": slot_id,
            "item_id": item["item_id"],
            "arm": item["arm"],
            "label": item["label"],
            "mir_ref": item.get("mir_ref"),
            "incident_ref": item.get("incident_ref"),
            "source_anchor": item["source_anchor"],
            "label_anchor": item.get("label_anchor"),
            "bridge_ref": item.get("bridge_ref"),
            "bridge_status": item.get("bridge_status"),
            "lean_decl": item["lean_decl"],
            "wen_native_item": item.get("wen_native_item"),
            "wen_native_en": item.get("wen_native_en"),
            "wen_native_anchor": item.get("wen_native_anchor"),
            "skin_dump_name": skin_name,
            "face_id": face_id,
            "root_id": root_id,
            "derivations": derivations,
            "completions_count": completions_count,
            "nanoda_module": item.get("nanoda_module"),
            "nanoda_status": nanoda_status,
            "expected_defect_or_premise": item["expected_defect_or_premise"],
        }
        key_entry["canonical_sha256"] = sha256_hex(canonical_json_bytes(key_entry))
        key_slots.append(key_entry)

    sheet_text = render_sheet(
        sheet_slots,
        pilot_id=pilot_id,
        seed=seed,
        placeholder_mode=(indexed_skin is None or indexed_nanoda is None),
    )
    spoiler_hits = scan_for_spoilers(sheet_text)
    if spoiler_hits:
        raise PilotBuildError(
            f"Spoiler check FAILED on PILOT-SHEET.zh.md: {spoiler_hits}"
        )

    sheet_bytes = sheet_text.encode("utf-8")
    sheet_sha = sha256_hex(sheet_bytes)

    key_payload: dict[str, Any] = {
        "pilot_id": pilot_id,
        "study_classification": STUDY_CLASSIFICATION,
        "shuffle_seed": seed,
        "placeholder_mode": bool(indexed_skin is None or indexed_nanoda is None),
        "classical_dump_provided": indexed_skin is not None,
        "nanoda_receipts_provided": indexed_nanoda is not None,
        "sheet_sha256": sheet_sha,
        "items": key_slots,
    }
    key_payload["canonical_sha256"] = sha256_hex(canonical_json_bytes(key_payload))

    out_sheet.parent.mkdir(parents=True, exist_ok=True)
    out_key.parent.mkdir(parents=True, exist_ok=True)
    out_sheet.write_bytes(sheet_bytes)
    out_key.write_text(
        json.dumps(key_payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    return key_payload


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Build blind PILOT-SHEET.zh.md and sealed PILOT-KEY.json."
    )
    parser.add_argument(
        "--spec", type=Path, default=DEFAULT_SPEC, help="Path to pilot_spec.json"
    )
    parser.add_argument(
        "--classical-dump",
        type=Path,
        default=None,
        help="Path to live daoli-wen-skin JSON dump (required in strict mode)",
    )
    parser.add_argument(
        "--nanoda-receipts",
        type=Path,
        default=DEFAULT_NANODA_RECEIPTS,
        help="Path to nanoda_bin receipt bundle JSON",
    )
    parser.add_argument(
        "--out-sheet",
        type=Path,
        default=DEFAULT_OUT_SHEET,
        help="Output path for blind PILOT-SHEET.zh.md",
    )
    parser.add_argument(
        "--out-key",
        type=Path,
        default=DEFAULT_OUT_KEY,
        help="Output path for sealed PILOT-KEY.json",
    )
    parser.add_argument(
        "--allow-pending-placeholders",
        action="store_true",
        help="Wave 1 scaffold mode only: emit explicit pending placeholders",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        key_payload = build_pack(
            spec_path=args.spec,
            classical_dump_path=args.classical_dump,
            nanoda_receipts_path=args.nanoda_receipts,
            out_sheet=args.out_sheet,
            out_key=args.out_key,
            allow_placeholders=args.allow_pending_placeholders,
        )
    except PilotBuildError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    mode_txt = "PLACEHOLDER" if key_payload["placeholder_mode"] else "STRICT_LIVE"
    print(
        json.dumps(
            {
                "status": "OK",
                "mode": mode_txt,
                "study_classification": STUDY_CLASSIFICATION,
                "sheet_sha256": key_payload["sheet_sha256"],
                "key_sha256": key_payload["canonical_sha256"],
                "slot_count": len(key_payload["items"]),
            },
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
