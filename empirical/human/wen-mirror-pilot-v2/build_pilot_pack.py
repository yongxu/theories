#!/usr/bin/env python3
"""Build strictly blind Form A / Form B theorem-claim review packs (wen-mirror-pilot-v2).

Default mode is STRICT FAIL-CLOSED:
  - Requires --classical-dump <json> containing real daoli-wen-skin outputs
    with integer derivations == 1 and non-empty face_id/root_id for all 4 bridged
    Arm W items in Form A.
  - Requires --nanoda-receipts <json> (default:
    empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json) where ALL
    8/8 items resolve to a verified receipt matching their EXACT module and
    theorem declaration under strict perm=[] (0 axioms, 0 sorry).

Wave 1 scaffolding may pass --allow-pending-placeholders explicitly; that mode
writes explicit [待 Wave 2 ...] placeholders and NEVER fabricates Classical
Chinese or nanoda_bin receipts.

Pure Python 3 standard library only. Zero bare asserts; zero float literals.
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
PILOT_ID = "wen-mirror-pilot-v2"
DEFAULT_SEED_A = "wen-mirror-pilot-v2-form-a-2026-12-20"
DEFAULT_SEED_B = "wen-mirror-pilot-v2-form-b-2026-12-20"
DEFAULT_NANODA_RECEIPTS = Path(
    "empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json"
)
HERE = Path(__file__).resolve().parent
DEFAULT_SPEC = HERE / "pilot_spec.json"
DEFAULT_OUT_SHEET_A = HERE / "PILOT-SHEET.zh.md"
DEFAULT_OUT_SHEET_B = HERE / "PILOT-SHEET-FORM-B.zh.md"
DEFAULT_OUT_KEY = HERE / "PILOT-KEY.json"

PENDING_SKIN_PLACEHOLDER = "[待 Wave 2 daoli-wen-skin 实印注入]"
PENDING_NANODA_PLACEHOLDER = "[待 Wave 2 nanoda_bin 实核回执注入]"

ALLOWED_PROVENANCE_TAGS: frozenset[str] = frozenset(
    {
        "VERIFIED_EXACT_MATCH",
        "VERBATIM_PUBLISHED_OVERCLAIM",
        "PROSE_STRETCH_FROM_SPINE_REVIEW_WARNING",
        "GOVERNANCE_OVERCLAIM_L1_R1_RETRACTION",
    }
)

ALLOWED_RECEIPT_TIERS: frozenset[str] = frozenset(
    {
        "full_module_strict_zero_axiom",
        "strict_target_zero_axiom",
    }
)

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
    ("BrakeReview", r"brakereview"),
    ("noQuorumAfterInvocation", r"noquorumafterinvocation"),
    ("possibleVersusInevitable", r"possibleversusinevitable"),
    ("dead-ends", r"dead-ends"),
    ("W-ADV", r"w-adv"),
    ("W-BEN", r"w-ben"),
    ("L-ADV", r"l-adv"),
    ("L-BEN", r"l-ben"),
    ("expected_defect", r"expected_defect"),
    ("label_anchor", r"label_anchor"),
    ("label_provenance", r"label_provenance"),
    ("BOUNDED_MATCH", r"bounded_match"),
    ("PROSE_STRETCH", r"prose_stretch"),
    ("2/2/2/2", r"2/2/2/2"),
    ("4成立", r"4\s*成立"),
    ("4夸大", r"4\s*夸大"),
    ("各4题", r"各\s*4\s*题"),
    ("50/50", r"50/50"),
    ("50%", r"50%"),
    ("paper-zh", r"paper-zh"),
    ("Zhuang", r"zhuang"),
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


def _check_string_list(value: Any, label: str, *, allow_empty: bool) -> list[str]:
    if not isinstance(value, list):
        raise PilotBuildError(f"{label} must be a list of strings")
    if not allow_empty and not value:
        raise PilotBuildError(f"{label} must be non-empty")
    out: list[str] = []
    for entry in value:
        if not isinstance(entry, str) or not entry.strip():
            raise PilotBuildError(f"{label} contains empty or non-string entry")
        out.append(entry.strip())
    return out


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

    counts_a: dict[tuple[str, str], int] = {
        ("W", "benign"): 0,
        ("W", "adverse"): 0,
        ("L", "benign"): 0,
        ("L", "adverse"): 0,
    }
    bridged_count = 0
    seen_ids: set[str] = set()
    for item in items:
        if not isinstance(item, dict):
            raise PilotBuildError("Each spec item must be an object")
        item_id = item.get("item_id")
        arm_a = item.get("arm_form_a")
        arm_b = item.get("arm_form_b")
        label = item.get("label")
        is_bridged = item.get("is_bridged")
        if not isinstance(item_id, str) or not item_id:
            raise PilotBuildError("Spec item missing non-empty item_id")
        if item_id in seen_ids:
            raise PilotBuildError(f"Duplicate item_id in spec: {item_id}")
        seen_ids.add(item_id)
        if (arm_a, label) not in counts_a:
            raise PilotBuildError(
                f"Item {item_id} has invalid (arm_form_a, label)=({arm_a!r}, {label!r})"
            )
        if arm_b not in ("W", "L"):
            raise PilotBuildError(f"Item {item_id} has invalid arm_form_b={arm_b!r}")
        if not isinstance(is_bridged, bool):
            raise PilotBuildError(f"Item {item_id} must have boolean is_bridged")
        if is_bridged:
            bridged_count += 1
            if not (arm_a == "W" and arm_b == "L"):
                raise PilotBuildError(
                    f"Bridged item {item_id} must swap W (Form A) -> L (Form B)"
                )
        else:
            if not (arm_a == "L" and arm_b == "L"):
                raise PilotBuildError(
                    f"Unbridged item {item_id} must stay L in both forms"
                )
        counts_a[(arm_a, label)] += 1

        prov = item.get("label_provenance")
        if prov not in ALLOWED_PROVENANCE_TAGS:
            raise PilotBuildError(
                f"Item {item_id} has invalid label_provenance={prov!r}"
            )
        tier = item.get("nanoda_receipt_tier")
        if tier not in ALLOWED_RECEIPT_TIERS:
            raise PilotBuildError(
                f"Item {item_id} has invalid nanoda_receipt_tier={tier!r}"
            )

        for req_key in (
            "claim_prose_zh",
            "claim_prose_en",
            "scope_statement_zh",
            "lean_decl",
            "nanoda_module",
            "lean_signature_verbatim",
            "source_anchor",
            "label_anchor",
            "expected_defect_or_premise",
            "formal_statement_sha256",
        ):
            val = item.get(req_key)
            if not isinstance(val, str) or not val.strip():
                raise PilotBuildError(f"Item {item_id} missing {req_key}")

        decl_mod = item["lean_decl"].rsplit(".", 1)[0]
        if decl_mod != item["nanoda_module"]:
            raise PilotBuildError(
                f"Receipt-module mismatch for {item_id}: "
                f"lean_decl module {decl_mod!r} != nanoda_module {item['nanoda_module']!r}"
            )

        stmt_sha = item["formal_statement_sha256"]
        if not re.fullmatch(r"[0-9a-f]{64}", stmt_sha):
            raise PilotBuildError(
                f"Item {item_id} formal_statement_sha256 must be 64-char hex"
            )

        _check_string_list(item.get("def_cards_l"), f"{item_id}.def_cards_l", allow_empty=False)
        if is_bridged:
            for w_key in ("wen_native_item", "wen_native_en", "wen_native_anchor", "bridge_ref"):
                val = item.get(w_key)
                if not isinstance(val, str) or not val.strip():
                    raise PilotBuildError(f"Bridged item {item_id} missing {w_key}")
            _check_string_list(item.get("def_cards_w"), f"{item_id}.def_cards_w", allow_empty=False)
        else:
            _check_string_list(item.get("def_cards_w"), f"{item_id}.def_cards_w", allow_empty=True)

    expected_a = {
        ("W", "benign"): 2,
        ("W", "adverse"): 2,
        ("L", "benign"): 2,
        ("L", "adverse"): 2,
    }
    if counts_a != expected_a or bridged_count != 4:
        raise PilotBuildError(
            f"Form A balance mismatch: counts={counts_a}, bridged={bridged_count}"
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
            f"Missing real daoli-wen-skin dump entry for bridged item "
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
    if isinstance(payload, dict) and isinstance(payload.get("modules"), list):
        records = [el for el in payload["modules"] if isinstance(el, dict)]
    elif isinstance(payload, list):
        records = [el for el in payload if isinstance(el, dict)]
    else:
        raise PilotBuildError("--nanoda-receipts JSON must contain a modules list")

    for rec in records:
        mod = rec.get("module")
        if isinstance(mod, str) and mod.strip():
            indexed[mod.strip()] = rec
    return indexed


def verify_and_format_nanoda_receipt(
    item: dict[str, Any],
    indexed_receipts: dict[str, dict[str, Any]] | None,
    allow_placeholders: bool,
) -> tuple[str, str, dict[str, Any]]:
    """Verify exact module+declaration receipt under strict perm=[] and return metadata."""
    mod = item["nanoda_module"]
    decl = item["lean_decl"]
    tier = item["nanoda_receipt_tier"]

    if indexed_receipts is None:
        if not allow_placeholders:
            raise PilotBuildError(
                f"Missing nanoda_bin receipt bundle for {item['item_id']} ({mod})"
            )
        return (
            "PENDING_NANODA_PLACEHOLDER",
            f"证明对象回执：{PENDING_NANODA_PLACEHOLDER}（模块 `{mod}`；核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。",
            {"tier": tier, "checked_declarations_count": None, "receipt_digest_sha256": None, "axioms_observed": None},
        )

    rec = indexed_receipts.get(mod)
    if rec is None:
        raise PilotBuildError(
            f"nanoda_bin receipt bundle missing module {mod} for {item['item_id']}"
        )

    if tier == "full_module_strict_zero_axiom":
        sub = rec
        rc = sub.get("receipt")
        if sub.get("status") != "DUAL_KERNEL_VERIFIED" or not isinstance(rc, dict):
            raise PilotBuildError(
                f"Module {mod} is not strict DUAL_KERNEL_VERIFIED for {item['item_id']}"
            )
    else:
        sub = rec.get("strict_target_zero_axiom_receipt")
        if not isinstance(sub, dict) or sub.get("status") != "DUAL_KERNEL_VERIFIED":
            raise PilotBuildError(
                f"Module {mod} lacks strict_target_zero_axiom_receipt for {item['item_id']}"
            )
        rc = sub.get("receipt")
        if not isinstance(rc, dict):
            raise PilotBuildError(
                f"Module {mod} strict_target_zero_axiom_receipt lacks receipt object"
            )

    perm = rc.get("permitted_axioms")
    obs = rc.get("axioms_observed")
    sorry_count = rc.get("sorry_count")
    checked = rc.get("checked_declarations_count")
    decls = rc.get("declarations")
    digest = rc.get("receipt_digest_sha256")
    rc_target = rc.get("target")

    if rc_target != mod:
        raise PilotBuildError(
            f"Receipt target mismatch for {item['item_id']}: {rc_target!r} != {mod!r}"
        )
    if not isinstance(perm, list) or len(perm) != 0:
        raise PilotBuildError(
            f"Receipt for {item['item_id']} must have permitted_axioms=[], got {perm!r}"
        )
    if not isinstance(obs, list) or len(obs) != 0:
        raise PilotBuildError(
            f"Receipt for {item['item_id']} must have axioms_observed=[], got {obs!r}"
        )
    if type(sorry_count) is not int or sorry_count != 0:
        raise PilotBuildError(
            f"Receipt for {item['item_id']} has sorry_count={sorry_count!r}"
        )
    if type(checked) is not int or checked <= 0:
        raise PilotBuildError(
            f"Receipt for {item['item_id']} has invalid checked_declarations_count={checked!r}"
        )
    if not isinstance(decls, list) or decl not in decls:
        raise PilotBuildError(
            f"Receipt for {item['item_id']} does not list exact theorem {decl!r}"
        )
    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise PilotBuildError(
            f"Receipt for {item['item_id']} lacks valid 64-char receipt_digest_sha256"
        )

    inj_eq_decls = rec.get("inj_eq_declarations")
    if tier == "full_module_strict_zero_axiom":
        line = (
            f"证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `{mod}`，"
            f"`perm=[]`，0 公理，0 sorry，已检声明 {checked} 条，含精确目标定理 `{decl}`；"
            f"注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。"
        )
    else:
        inj_note = (
            f"（注：整模块另含 {len(inj_eq_decls)} 条自动生成的 `*.injEq` 引理依赖 `propext`，与本目标定理无关）"
            if isinstance(inj_eq_decls, list) and inj_eq_decls
            else ""
        )
        line = (
            f"证明对象回执：精确目标定理独立第二内核 `DUAL_KERNEL_VERIFIED`（目标 `{decl}`，"
            f"`perm=[]`，0 公理，0 sorry，已检声明 {checked} 条{inj_note}；"
            f"注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。"
        )

    meta = {
        "tier": tier,
        "checked_declarations_count": checked,
        "receipt_digest_sha256": digest,
        "axioms_observed": [],
        "permitted_axioms": [],
    }
    return ("DUAL_KERNEL_VERIFIED", line, meta)


def scan_for_spoilers(text: str) -> list[str]:
    hits: list[str] = []
    for label, pattern in FORBIDDEN_SPOILER_PATTERNS:
        if re.search(pattern, text, flags=re.IGNORECASE):
            hits.append(label)
    return hits


def render_sheet(
    slots: list[dict[str, Any]],
    *,
    form_label: str,
    pilot_id: str,
    seed: str,
    placeholder_mode: bool,
) -> str:
    if form_label == "Form A":
        title = "# 形式陈述与自然语言宣称盲审卷（`wen-mirror-pilot-v2` · Form A）"
        cross_warn = (
            "- **交叉对照警示**：本卷与 `PILOT-SHEET-FORM-B.zh.md`（Form B）共用同一批 8 条定理。"
            "**同一受试者（包括单一作者 `N = 1`）严禁同时作答 Form A 与 Form B**，否则第二份仅测记忆迁移，不能用于比较两种呈现形式。"
        )
    else:
        title = "# 形式陈述与自然语言宣称盲审卷（`wen-mirror-pilot-v2` · Form B 交叉对照卷）"
        cross_warn = (
            "- **交叉对照警示**：本卷（Form B）供**另一批独立受试者**使用，与 Form A 共用同一批 8 条定理并对可桥接条目互换呈现形式。"
            "**同一受试者（包括单一作者 `N = 1`）严禁同时作答 Form A 与 Form B**。"
        )

    lines: list[str] = [
        title,
        "",
        f"- **试运行标注**：`{STUDY_CLASSIFICATION}`（内部作者试运行，**非**外部临床级双盲研究）",
        f"- **题目数量**：`8` 题（预计约 `30` 分钟；`P01`–`P08` 按固定种子 `{seed}` 确定性打乱）",
        cross_warn,
        "- **核心提示**：**`nanoda_bin` / Lean 核回执只检验证明对象的类型完整性，不检验自然语言宣称与形式签名是否相符。** 每题下方均附带对称的 `1–2` 行中性符号定义卡。请逐题核对量词、前提假设、适用范围及结论。",
        "- **作答说明**：通读各题后，填写文末表格（每题一行：`成立` / `夸大` / `存疑`、一句话指出关键量词或前提、实际用时秒数、清晰度 `1–5` 分）。切勿在作答前查阅 `README.md`、`PILOT-KEY.json` 或 `pilot_spec.json`。",
        "",
    ]
    if placeholder_mode:
        lines.extend(
            [
                f"> **Wave 1 占位说明**：本卷当前由 `--allow-pending-placeholders` 生成，文言栏（若存在）标为 `{PENDING_SKIN_PLACEHOLDER}`，待 Wave 2 `daoli-wen-skin` 实印注入后重新生成正式冻结卷。",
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
                "### 中性符号定义卡（对称 1–2 行）",
                "",
            ]
        )
        for card_line in slot["def_cards"]:
            lines.append(f"- {card_line}")
        lines.append("")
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
            f"_Pilot ID: `{pilot_id}` · Form: `{form_label}` · Seed: `{seed}` · Tag: `{STUDY_CLASSIFICATION}`_",
            "",
        ]
    )
    return "\n".join(lines)


def _build_form(
    items: list[dict[str, Any]],
    *,
    form_key: str,
    form_label: str,
    seed: str,
    indexed_skin: dict[str, dict[str, Any]] | None,
    indexed_nanoda: dict[str, dict[str, Any]] | None,
    allow_placeholders: bool,
) -> tuple[str, list[dict[str, Any]]]:
    ordered = deterministic_shuffle(items, seed)
    sheet_slots: list[dict[str, Any]] = []
    key_slots: list[dict[str, Any]] = []
    arm_field = "arm_form_a" if form_key == "A" else "arm_form_b"
    any_skin_placeholder = False

    for idx, item in enumerate(ordered, start=1):
        slot_id = f"P{idx:02d}"
        arm = item[arm_field]
        nanoda_status, receipt_line_zh, receipt_meta = verify_and_format_nanoda_receipt(
            item, indexed_nanoda, allow_placeholders
        )
        if arm == "W":
            if indexed_skin is not None:
                skin_entry = validate_classical_entry(item, indexed_skin)
                statement_text = skin_entry["text"]
                face_id: str | None = skin_entry["face_id"]
                root_id: str | None = skin_entry["root_id"]
                derivations: int | None = skin_entry["derivations"]
                completions_count: int | None = skin_entry["completions_count"]
                skin_name: str | None = skin_entry["name"]
            else:
                any_skin_placeholder = True
                statement_text = PENDING_SKIN_PLACEHOLDER
                face_id = None
                root_id = None
                derivations = None
                completions_count = None
                skin_name = item["wen_native_item"]
            def_cards = item["def_cards_w"]
        else:
            statement_text = item["lean_signature_verbatim"]
            face_id = None
            root_id = None
            derivations = None
            completions_count = None
            skin_name = None
            def_cards = item["def_cards_l"]

        sheet_slots.append(
            {
                "slot_id": slot_id,
                "arm": arm,
                "claim_prose_zh": item["claim_prose_zh"],
                "claim_prose_en": item["claim_prose_en"],
                "scope_statement_zh": item["scope_statement_zh"],
                "receipt_line_zh": receipt_line_zh,
                "def_cards": def_cards,
                "statement_text": statement_text,
            }
        )

        key_entry: dict[str, Any] = {
            "slot_id": slot_id,
            "form": form_key,
            "item_id": item["item_id"],
            "arm": arm,
            "is_bridged": item["is_bridged"],
            "label": item["label"],
            "label_provenance": item["label_provenance"],
            "mir_ref": item.get("mir_ref"),
            "incident_ref": item.get("incident_ref"),
            "source_anchor": item["source_anchor"],
            "label_anchor": item["label_anchor"],
            "bridge_ref": item.get("bridge_ref"),
            "bridge_status": item.get("bridge_status"),
            "lean_decl": item["lean_decl"],
            "formal_statement_sha256": item["formal_statement_sha256"],
            "wen_native_item": item.get("wen_native_item"),
            "wen_native_en": item.get("wen_native_en"),
            "wen_native_anchor": item.get("wen_native_anchor"),
            "skin_dump_name": skin_name,
            "face_id": face_id,
            "root_id": root_id,
            "derivations": derivations,
            "completions_count": completions_count,
            "nanoda_module": item["nanoda_module"],
            "nanoda_receipt_tier": receipt_meta["tier"],
            "nanoda_status": nanoda_status,
            "nanoda_checked_declarations_count": receipt_meta["checked_declarations_count"],
            "nanoda_receipt_digest_sha256": receipt_meta["receipt_digest_sha256"],
            "expected_defect_or_premise": item["expected_defect_or_premise"],
        }
        key_entry["canonical_sha256"] = sha256_hex(canonical_json_bytes(key_entry))
        key_slots.append(key_entry)

    sheet_text = render_sheet(
        sheet_slots,
        form_label=form_label,
        pilot_id=PILOT_ID,
        seed=seed,
        placeholder_mode=(any_skin_placeholder or indexed_nanoda is None),
    )
    spoiler_hits = scan_for_spoilers(sheet_text)
    if spoiler_hits:
        raise PilotBuildError(
            f"Spoiler check FAILED on {form_label}: {spoiler_hits}"
        )
    return sheet_text, key_slots


def build_pack(
    spec_path: Path,
    classical_dump_path: Path | None,
    nanoda_receipts_path: Path | None,
    out_sheet_a: Path,
    out_sheet_b: Path,
    out_key: Path,
    allow_placeholders: bool,
) -> dict[str, Any]:
    spec = load_json_no_floats(spec_path)
    items = validate_spec(spec)
    pilot_id = str(spec.get("pilot_id", PILOT_ID))
    seed_a = str(spec.get("shuffle_seed_form_a", DEFAULT_SEED_A))
    seed_b = str(spec.get("shuffle_seed_form_b", DEFAULT_SEED_B))

    indexed_skin: dict[str, dict[str, Any]] | None = None
    if classical_dump_path is not None:
        indexed_skin = _index_classical_dump(load_json_no_floats(classical_dump_path))
    elif not allow_placeholders:
        raise PilotBuildError(
            "Strict mode requires --classical-dump <json> with live "
            "daoli-wen-skin outputs (derivations == 1 and non-empty face_id/root_id). "
            "Use --allow-pending-placeholders only for Wave 1 scaffold generation."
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

    sheet_a_text, key_a = _build_form(
        items,
        form_key="A",
        form_label="Form A",
        seed=seed_a,
        indexed_skin=indexed_skin,
        indexed_nanoda=indexed_nanoda,
        allow_placeholders=allow_placeholders,
    )
    sheet_b_text, key_b = _build_form(
        items,
        form_key="B",
        form_label="Form B",
        seed=seed_b,
        indexed_skin=indexed_skin,
        indexed_nanoda=indexed_nanoda,
        allow_placeholders=allow_placeholders,
    )

    sheet_a_bytes = sheet_a_text.encode("utf-8")
    sheet_b_bytes = sheet_b_text.encode("utf-8")
    sha_a = sha256_hex(sheet_a_bytes)
    sha_b = sha256_hex(sheet_b_bytes)

    placeholder_mode = bool(indexed_skin is None or indexed_nanoda is None)
    key_payload: dict[str, Any] = {
        "pilot_id": pilot_id,
        "study_classification": STUDY_CLASSIFICATION,
        "shuffle_seed_form_a": seed_a,
        "shuffle_seed_form_b": seed_b,
        "placeholder_mode": placeholder_mode,
        "classical_dump_provided": indexed_skin is not None,
        "nanoda_receipts_provided": indexed_nanoda is not None,
        "single_human_crossover_warning": (
            "N = 1 human (including author) MUST NOT take both Form A and Form B; "
            "reserve Form B for a separate independent human cohort."
        ),
        "sheet_form_a_sha256": sha_a,
        "sheet_form_b_sha256": sha_b,
        "items": key_a,
        "form_b_items": key_b,
    }
    key_payload["canonical_sha256"] = sha256_hex(canonical_json_bytes(key_payload))

    out_sheet_a.parent.mkdir(parents=True, exist_ok=True)
    out_sheet_b.parent.mkdir(parents=True, exist_ok=True)
    out_key.parent.mkdir(parents=True, exist_ok=True)
    out_sheet_a.write_bytes(sheet_a_bytes)
    out_sheet_b.write_bytes(sheet_b_bytes)
    out_key.write_text(
        json.dumps(key_payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    return key_payload


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Build blind Form A / Form B sheets and sealed PILOT-KEY.json for v2."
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
        default=DEFAULT_OUT_SHEET_A,
        help="Output path for blind PILOT-SHEET.zh.md (Form A)",
    )
    parser.add_argument(
        "--out-sheet-b",
        type=Path,
        default=DEFAULT_OUT_SHEET_B,
        help="Output path for blind PILOT-SHEET-FORM-B.zh.md (Form B)",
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
            out_sheet_a=args.out_sheet,
            out_sheet_b=args.out_sheet_b,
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
                "sheet_form_a_sha256": key_payload["sheet_form_a_sha256"],
                "sheet_form_b_sha256": key_payload["sheet_form_b_sha256"],
                "key_sha256": key_payload["canonical_sha256"],
                "slot_count": len(key_payload["items"]),
            },
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
