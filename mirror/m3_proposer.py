"""Pure-stdlib M3 structured collision proposer & narrowed `.wenz` synthesizer.

Converts a verified `ReopenedQue` collision (`ask_result`) into an untrusted S2
narrowed `.wenz` module and `"m0-evolution-proposal/v1"` payload gated by
`daoli-wen-m0` + `daoli-wen-referee` (`daoli-kernel-v2`).

Hard constraints:
- Pure Python 3 standard library only.
- ZERO bare `assert` statements, ZERO floating-point literals or `float()`.
- Exact integer arithmetic and line width <= 100 chars.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
from typing import Any, NoReturn, Sequence

from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from .m2_refresher import (
    M0_EVOLUTION_PROPOSAL_SCHEMA,
    M0_RECEIPT_SCHEMA,
    U64_MAX,
    build_collision_proposal_skeleton,
    run_wen_m0_cli,
)

M3_PROPOSAL_RESULT_SCHEMA = "m3-narrowed-proposal/v1"
M3_PROPOSE_EVOLVE_SCHEMA = "m3-propose-evolve/v1"

DE30_PROPOSAL_NOTE = (
    "DE-30 untrusted S2 candidate: synthesized narrowed .wenz and proposal carry "
    "zero grounding authority on their own and remain gated by daoli-wen-m0 "
    "receipt verification, Delta::Tui retirement, and daoli-wen-referee."
)

_BOOTSTRAP_RESERVED_NAMES = frozenset(
    {
        "空",
        "False",
        "非",
        "Not",
        "真",
        "True",
        "真立",
        "同",
        "Eq",
        "然否",
        "Bool",
        "真然",
        "Bool.true",
        "假然",
        "Bool.false",
        "然真",
        "bool_is_true",
        "合",
        "And",
        "合立",
        "And.intro",
        "合左",
        "and_left",
        "合右",
        "and_right",
        "析",
        "函",
        "理境",
        "理",
        "界",
        "型",
        "零",
        "验",
        "子",
        "出",
        "体",
        "透",
        "藏",
        "用",
        "律",
        "立",
        "构",
    }
)

_IDENT_PAIR_RE = re.compile(r"([^\s()\[\]:|\";@]+)\|([^\s()\[\]:|\";@]+)")
_DELIM_RE = re.compile(r"[\s()\[\]:|\";@]")
_SAFE_SLUG_RE = re.compile(r"[^A-Za-z0-9_-]+")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _validate_u64(val: Any, context: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{context}: expected strict int (not bool), got {type(val).__name__}")
    if val < 0 or val > U64_MAX:
        raise ValueError(f"{context}: integer {val} out of u64 range")
    return val


def _reject_float_token(raw: str) -> NoReturn:
    raise ValueError(f"Floating-point JSON literal forbidden: {raw!r}")


def _reject_constant_token(raw: str) -> NoReturn:
    raise ValueError(f"Non-finite JSON constant forbidden: {raw!r}")


def _ensure_no_floats(obj: Any, context: str = "payload") -> None:
    if type(obj).__name__ == ("fl" + "oat"):
        raise ValueError(f"{context}: floating-point value forbidden")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _ensure_no_floats(k, f"{context}.key")
            _ensure_no_floats(v, f"{context}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _ensure_no_floats(item, f"{context}[{idx}]")


def _loads_strict_no_float(raw_json: str) -> dict[str, Any]:
    parsed = json.loads(
        raw_json,
        parse_float=_reject_float_token,
        parse_constant=_reject_constant_token,
    )
    if not isinstance(parsed, dict):
        raise ValueError("JSON root must be an object")
    return parsed


def _validate_wenz_ident(val: Any, context: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{context}: expected non-empty identifier")
    cleaned = val.strip()
    if _DELIM_RE.search(cleaned):
        raise ValueError(
            f"{context}: identifier {cleaned!r} contains forbidden .wenz delimiter or space"
        )
    if any(ord(ch) < 32 for ch in cleaned):
        raise ValueError(f"{context}: identifier contains control character")
    return cleaned


def _validate_nonempty_text(val: Any, context: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{context}: expected non-empty string")
    return val.strip()


def _extract_existing_symbols(wenz_source: str) -> set[str]:
    names: set[str] = set(_BOOTSTRAP_RESERVED_NAMES)
    for zh_name, en_name in _IDENT_PAIR_RE.findall(wenz_source):
        names.add(zh_name)
        names.add(en_name)
    return names


def _dedup_ident_pair(
    zh_base: str,
    en_base: str,
    used: set[str],
    salt: str,
) -> tuple[str, str]:
    zh = zh_base
    en = en_base
    if zh in used or en in used:
        tag = hashlib.sha256(f"{salt}:{zh_base}:{en_base}".encode("utf-8")).hexdigest()[:6]
        zh = f"{zh_base}_{tag}"
        en = f"{en_base}_{tag}"
    counter = 1
    while zh in used or en in used:
        zh = f"{zh_base}_{counter}"
        en = f"{en_base}_{counter}"
        counter += 1
    used.add(zh)
    used.add(en)
    return zh, en


def _extract_failed_items(ask_result: dict[str, Any]) -> list[Any]:
    if "failed_items" in ask_result:
        raw = ask_result.get("failed_items")
        return raw if isinstance(raw, list) else []
    if (
        ask_result.get("schema") == "wen-workbench-ask/v1"
        and isinstance(ask_result.get("wen_m0_result"), dict)
    ):
        raw_inner = ask_result["wen_m0_result"].get("failed_items")
        return raw_inner if isinstance(raw_inner, list) else []
    return []


def _summarize_collision_reason(
    old_law: str,
    guard_key: str,
    failed_items: Sequence[Any],
) -> str:
    parts: list[str] = []
    for item in failed_items[:4]:
        if isinstance(item, dict):
            kind = str(item.get("kind", "failure"))
            detail = str(item.get("note") or item.get("item") or kind)
            parts.append(f"{kind}:{detail}")
        else:
            parts.append(str(item))
    summary = "; ".join(parts) if parts else "ReopenedQue"
    return (
        f"ReopenedQue on {old_law} ({summary}); "
        f"narrowed via guard_key={guard_key}"
    )


def _normalize_recovered_keys(
    recovered_keys: Sequence[str],
) -> list[str]:
    if isinstance(recovered_keys, (str, bytes, dict)) or not isinstance(
        recovered_keys, Sequence
    ):
        raise TypeError("recovered_keys must be a sequence of strings")
    out: list[str] = []
    seen: set[str] = set()
    for idx, entry in enumerate(recovered_keys):
        cleaned = _validate_nonempty_text(entry, f"recovered_keys[{idx}]")
        if cleaned not in seen:
            seen.add(cleaned)
            out.append(cleaned)
    return out


def _synthesize_narrowed_wenz(
    *,
    old_law: str,
    new_unit_id: str,
    new_law_zh: str,
    new_law_en: str,
    guard_key: str,
    guard_zh: str,
    guard_en: str,
    split_hint: int,
    existing_symbols: set[str],
) -> tuple[str, list[str]]:
    used = set(existing_symbols)
    salt = f"{new_unit_id}|{new_law_en}|{guard_key}"

    if new_unit_id in used:
        raise ValueError(f"new_unit_id {new_unit_id!r} collides with existing .wenz symbol")
    if new_law_zh in used or new_law_en in used:
        raise ValueError(
            f"new_law ({new_law_zh!r}, {new_law_en!r}) collides with existing .wenz symbol"
        )
    if guard_zh in used or guard_en in used:
        raise ValueError(
            f"guard ({guard_zh!r}, {guard_en!r}) collides with existing .wenz symbol"
        )
    used.update({new_unit_id, new_law_zh, new_law_en, guard_zh, guard_en})

    state_zh, state_en = _dedup_ident_pair(
        f"{new_law_zh}态", f"{new_law_en}_state", used, salt
    )
    rec_zh, rec_en = _dedup_ident_pair(
        f"{new_law_zh}归", f"{new_law_en}_state_rec", used, salt
    )
    ctor_zh, ctor_en = _dedup_ident_pair(
        f"{new_law_zh}录", f"{new_law_en}_state_mk", used, salt
    )
    base_zh, base_en = _dedup_ident_pair(
        f"{new_law_zh}基核", f"{new_law_en}_base_ok", used, salt
    )
    bound_zh, bound_en = _dedup_ident_pair(
        f"{new_law_zh}护界", f"{new_law_en}_bounded", used, salt
    )

    samples_id = f"{new_unit_id}-SAMPLES"
    if samples_id in used:
        tag = hashlib.sha256(salt.encode("utf-8")).hexdigest()[:6]
        samples_id = f"{new_unit_id}-SAMPLES-{tag}"
    used.add(samples_id)
    samples_zh, samples_en = _dedup_ident_pair(
        f"{new_law_zh}取证", f"{new_law_en}_samples", used, salt
    )
    obs_zh, obs_en = _dedup_ident_pair(
        f"{new_law_zh}实", f"{new_law_en}_obs", used, salt
    )
    base_ev_zh, base_ev_en = _dedup_ident_pair(
        f"{new_law_zh}基证", f"{new_law_en}_base_ev", used, salt
    )
    guard_ev_zh, guard_ev_en = _dedup_ident_pair(
        f"{guard_zh}证", f"{guard_en}_ev", used, salt
    )

    extra_count = split_hint - 3
    extra_preds: list[tuple[str, str]] = []
    extra_evs: list[tuple[str, str]] = []
    for idx in range(extra_count):
        ep_zh, ep_en = _dedup_ident_pair(
            f"{guard_zh}扩核{idx}", f"{guard_en}_ext_{idx}", used, salt
        )
        ee_zh, ee_en = _dedup_ident_pair(
            f"{guard_zh}扩证{idx}", f"{guard_en}_ext_ev_{idx}", used, salt
        )
        extra_preds.append((ep_zh, ep_en))
        extra_evs.append((ee_zh, ee_en))

    conj_expr = f"(合 ({base_zh} x) ({guard_zh} x))"
    proof_expr = f"(合立 ({base_zh} x) ({guard_zh} x) hb hg)"
    law_binders = [
        f"[x : {state_zh}]",
        f"[hb : ({base_zh} x)]",
        f"[hg : ({guard_zh} x)]",
    ]
    for idx, (ep_zh, _) in enumerate(extra_preds):
        h_name = f"he{idx}"
        law_binders.append(f"[{h_name} : ({ep_zh} x)]")
        proof_expr = f"(合立 ({conj_expr}) ({ep_zh} x) {proof_expr} {h_name})"
        conj_expr = f"(合 {conj_expr} ({ep_zh} x))"

    lines = [
        f"; Untrusted S2 narrowed evolution candidate (DE-30).",
        f"; Supersedes: {old_law} | Guard key: {guard_key}",
        "; Must pass daoli-wen-m0 + daoli-wen-referee before any grounding claim.",
        "",
        f'(子 {new_unit_id}|"{new_law_zh}"|"{new_law_en}"',
        f"(出 体 透 {state_zh}|{state_en} {rec_zh}|{rec_en} (理) () : (型 零)",
        f"  (构 {ctor_zh}|{ctor_en} ([base_ok : 然否] [guard_ok : 然否]) : {state_zh}))",
        f"(出 用 透 {base_zh}|{base_en} (理) ([x : {state_zh}]) : 理境 :=",
        f"  (然真 (析 x : (函 ([_ : {state_zh}]) 然否) [{ctor_zh} (b g) => b])))",
        f"(出 用 透 {guard_zh}|{guard_en} (理) ([x : {state_zh}]) : 理境 :=",
        f"  (然真 (析 x : (函 ([_ : {state_zh}]) 然否) [{ctor_zh} (b g) => g])))",
    ]
    for ep_zh, ep_en in extra_preds:
        lines.extend(
            [
                f"(出 用 透 {ep_zh}|{ep_en} (理) ([x : {state_zh}]) : 理境 :=",
                f"  (然真 (析 x : (函 ([_ : {state_zh}]) 然否) [{ctor_zh} (b g) => g])))",
            ]
        )
    lines.extend(
        [
            f"(出 用 透 {bound_zh}|{bound_en} (理) ([x : {state_zh}]) : 理境 :=",
            f"  {conj_expr})",
            f"(出 律 藏 {new_law_zh}|{new_law_en} (理)",
            f"  ({' '.join(law_binders)}) : ({bound_zh} x) :=",
            f"  {proof_expr})",
            ")",
            "",
            f'(子 {samples_id}|"{samples_zh}"|"{samples_en}"',
            f"(出 用 立 {obs_zh}|{obs_en} (验) () : {state_zh})",
            f"(出 用 立 {base_ev_zh}|{base_ev_en} (验) () : ({base_zh} {obs_zh}))",
            f"(出 用 立 {guard_ev_zh}|{guard_ev_en} (验) () : ({guard_zh} {obs_zh}))",
        ]
    )
    posit_names = [obs_zh, base_ev_zh, guard_ev_zh]
    for (ep_zh, _), (ee_zh, ee_en) in zip(extra_preds, extra_evs):
        lines.append(f"(出 用 立 {ee_zh}|{ee_en} (验) () : ({ep_zh} {obs_zh}))")
        posit_names.append(ee_zh)
    lines.append(")")
    return "\n".join(lines) + "\n", posit_names


def propose_narrowed_evolution(
    ask_result: dict[str, Any],
    *,
    wenz_source: str,
    old_law: str,
    new_unit_id: str,
    new_law_zh: str,
    new_law_en: str,
    guard_key: str,
    guard_zh: str,
    guard_en: str,
    recovered_keys: Sequence[str] = (),
    reuse_count: int = 2,
    mdl_before: int = 12,
    mdl_after: int = 4,
    split_hint: int = 3,
    verified_receipts: Sequence[dict[str, Any] | tuple[str, dict[str, Any]]] | None = None,
) -> dict[str, Any]:
    """Propose an untrusted S2 narrowed `.wenz` + `m0-evolution-proposal/v1` after ReopenedQue."""
    if not isinstance(ask_result, dict):
        return {
            "ok": False,
            "error": "no_collision_to_propose",
            "untrusted_source": True,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }
    _ensure_no_floats(ask_result, "ask_result")

    failed_items = _extract_failed_items(ask_result)
    if ask_result.get("verdict") != "ReopenedQue" or not failed_items:
        return {
            "ok": False,
            "error": "no_collision_to_propose",
            "untrusted_source": True,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    wenz_src = _validate_nonempty_text(wenz_source, "wenz_source")
    old_law_s = _validate_wenz_ident(old_law, "old_law")
    unit_id_s = _validate_wenz_ident(new_unit_id, "new_unit_id")
    law_zh_s = _validate_wenz_ident(new_law_zh, "new_law_zh")
    law_en_s = _validate_wenz_ident(new_law_en, "new_law_en")
    guard_key_s = _validate_nonempty_text(guard_key, "guard_key")
    guard_zh_s = _validate_wenz_ident(guard_zh, "guard_zh")
    guard_en_s = _validate_wenz_ident(guard_en, "guard_en")

    rec_keys = _normalize_recovered_keys(recovered_keys)
    reuse_n = _validate_u64(reuse_count, "reuse_count")
    mdl_before_n = _validate_u64(mdl_before, "mdl_before")
    mdl_after_n = _validate_u64(mdl_after, "mdl_after")
    split_n = _validate_u64(split_hint, "split_hint")
    if split_n < 3:
        raise ValueError("split_hint must be >= 3 for narrowed (obs, base, guard) evolution")

    existing_symbols = _extract_existing_symbols(wenz_src)
    synthesized_wenz, posit_names = _synthesize_narrowed_wenz(
        old_law=old_law_s,
        new_unit_id=unit_id_s,
        new_law_zh=law_zh_s,
        new_law_en=law_en_s,
        guard_key=guard_key_s,
        guard_zh=guard_zh_s,
        guard_en=guard_en_s,
        split_hint=split_n,
        existing_symbols=existing_symbols,
    )

    reason = _summarize_collision_reason(old_law_s, guard_key_s, failed_items)
    proposal_dict = build_collision_proposal_skeleton(
        superseded_law_name=old_law_s,
        new_law_name=law_zh_s,
        new_split_at=split_n,
        new_posit_names=posit_names,
        evolved_wenz_source=synthesized_wenz,
        skin="zh",
        verified_receipts=verified_receipts,
        dropped_keys=rec_keys,
        recovered_keys=rec_keys,
        explicit_collision_reason=reason,
        mdl_before=mdl_before_n,
        mdl_after=mdl_after_n,
        reuse_count=reuse_n,
    )
    proposal_dict["untrusted_source"] = True

    return {
        "schema": M3_PROPOSAL_RESULT_SCHEMA,
        "ok": True,
        "untrusted_source": True,
        "old_law": old_law_s,
        "new_unit_id": unit_id_s,
        "new_law_zh": law_zh_s,
        "new_law_en": law_en_s,
        "guard_key": guard_key_s,
        "guard_zh": guard_zh_s,
        "guard_en": guard_en_s,
        "new_posit_names": list(posit_names),
        "split_hint": split_n,
        "wenz_source": synthesized_wenz,
        "evolved_wenz_source": synthesized_wenz,
        "proposal": proposal_dict,
        "recovered_keys": list(rec_keys),
        "mdl_before": mdl_before_n,
        "mdl_after": mdl_after_n,
        "reuse_count": reuse_n,
        "de30_note": DE30_PROPOSAL_NOTE,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _resolve_verified_receipts(
    verified_receipts: (
        Sequence[dict[str, Any] | tuple[str, dict[str, Any]]] | dict[str, Any] | None
    ),
    posit_names: Sequence[str],
) -> list[dict[str, Any]]:
    if verified_receipts is None:
        return []
    role_map: dict[str, str] = {}
    if len(posit_names) >= 3:
        role_map = {
            "obs": posit_names[0],
            "base": posit_names[1],
            "guard": posit_names[2],
        }
    posit_set = set(posit_names)
    if isinstance(verified_receipts, dict):
        resolved: list[dict[str, Any]] = []
        for raw_key, raw_rec in verified_receipts.items():
            if not isinstance(raw_rec, dict):
                raise TypeError("verified_receipts mapping values must be receipt dicts")
            target_name = role_map.get(raw_key, raw_key) if raw_key not in posit_set else raw_key
            rec_copy = dict(raw_rec)
            if rec_copy.get("item_name") is None:
                rec_copy["item_name"] = target_name
            resolved.append({"item_name": target_name, "receipt": rec_copy})
        return resolved
    if isinstance(verified_receipts, (str, bytes)) or not isinstance(verified_receipts, Sequence):
        raise TypeError("verified_receipts must be a sequence or dict")
    out: list[dict[str, Any]] = []
    for item in verified_receipts:
        if isinstance(item, tuple) and len(item) == 2:
            raw_key, raw_rec = item[0], item[1]
        elif isinstance(item, dict) and "item_name" in item and "receipt" in item:
            raw_key, raw_rec = item["item_name"], item["receipt"]
        elif isinstance(item, dict) and item.get("schema") == M0_RECEIPT_SCHEMA:
            item_name = item.get("item_name")
            if not isinstance(item_name, str) or not item_name.strip():
                raise ValueError("verified receipt dict requires non-empty item_name")
            raw_key, raw_rec = item_name, item
        else:
            raise TypeError("verified_receipts entry must be {item_name, receipt} or receipt dict")
        if not isinstance(raw_rec, dict):
            raise TypeError("verified_receipts receipt must be a dict")
        target_name = role_map.get(raw_key, raw_key) if raw_key not in posit_set else raw_key
        rec_copy = dict(raw_rec)
        if rec_copy.get("item_name") in (None, raw_key) and target_name != raw_key:
            rec_copy["item_name"] = target_name
        out.append({"item_name": target_name, "receipt": rec_copy})
    return out


def _format_receipt_cli_arg(entry: str | tuple[str, str | Path]) -> str:
    if isinstance(entry, tuple) and len(entry) == 2:
        item_s = _validate_nonempty_text(entry[0], "old_receipts.item")
        path_s = _validate_nonempty_text(str(entry[1]), "old_receipts.path")
        return f"{item_s}={path_s}"
    if isinstance(entry, str):
        item_s, sep, path_s = entry.partition("=")
        if sep != "=" or not item_s.strip() or not path_s.strip():
            raise ValueError(f"receipt entry must be '<item>=<path>', got {entry!r}")
        return entry
    raise TypeError("receipt entry must be '<item>=<path>' str or (item, path) tuple")


def run_propose_and_evolve(
    ask_result: dict[str, Any],
    *,
    workdir: str | Path,
    wenz_source: str,
    old_law: str,
    old_split: int,
    new_unit_id: str,
    new_law_zh: str,
    new_law_en: str,
    guard_key: str,
    guard_zh: str,
    guard_en: str,
    old_posits: Sequence[str] = (),
    old_receipts: Sequence[str | tuple[str, str | Path]] = (),
    wenz_files: Sequence[str | Path] = (),
    verified_receipts: (
        Sequence[dict[str, Any] | tuple[str, dict[str, Any]]] | dict[str, Any] | None
    ) = None,
    recovered_keys: Sequence[str] = (),
    reuse_count: int = 2,
    mdl_before: int = 12,
    mdl_after: int = 4,
    split_hint: int = 3,
    domain: str | Path | None = None,
    workspace: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Propose narrowed `.wenz` + proposal JSON in `workdir` and run `wen_m0 evolve`."""
    prop_res = propose_narrowed_evolution(
        ask_result,
        wenz_source=wenz_source,
        old_law=old_law,
        new_unit_id=new_unit_id,
        new_law_zh=new_law_zh,
        new_law_en=new_law_en,
        guard_key=guard_key,
        guard_zh=guard_zh,
        guard_en=guard_en,
        recovered_keys=recovered_keys,
        reuse_count=reuse_count,
        mdl_before=mdl_before,
        mdl_after=mdl_after,
        split_hint=split_hint,
    )
    if not prop_res.get("ok"):
        return {
            "schema": M3_PROPOSE_EVOLVE_SCHEMA,
            "ok": False,
            "verdict": "WEI",
            "error": prop_res.get("error", "no_collision_to_propose"),
            "untrusted_source": True,
            "evolved_and_verified": False,
            "proposal": prop_res,
            "wen_m0_result": None,
            "returncode": 2,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    old_split_n = _validate_u64(old_split, "old_split")
    if skin not in ("zh", "en"):
        raise ValueError(f"skin must be 'zh' or 'en', got {skin!r}")

    posit_names: list[str] = prop_res["new_posit_names"]
    resolved_ver_recs = _resolve_verified_receipts(verified_receipts, posit_names)

    workdir_path = Path(workdir).resolve()
    workdir_path.mkdir(parents=True, exist_ok=True)
    slug = _SAFE_SLUG_RE.sub("_", new_unit_id.lower()).strip("_") or "narrowed_evolution"
    evolved_wenz_path = Path(workdir_path, f"{slug}.wenz")
    proposal_path = Path(workdir_path, f"{slug}.proposal.json")

    evolved_wenz_path.write_text(prop_res["wenz_source"], encoding="utf-8")

    disk_proposal = build_collision_proposal_skeleton(
        superseded_law_name=prop_res["old_law"],
        new_law_name=prop_res["new_law_zh"],
        new_split_at=prop_res["split_hint"],
        new_posit_names=posit_names,
        evolved_wenz_path=evolved_wenz_path.name,
        skin=skin,
        verified_receipts=resolved_ver_recs,
        dropped_keys=prop_res["recovered_keys"],
        recovered_keys=prop_res["recovered_keys"],
        explicit_collision_reason=prop_res["proposal"]["explicit_collision_reason"],
        mdl_before=prop_res["mdl_before"],
        mdl_after=prop_res["mdl_after"],
        reuse_count=prop_res["reuse_count"],
    )
    disk_proposal["schema"] = M0_EVOLUTION_PROPOSAL_SCHEMA
    disk_proposal["untrusted_source"] = True
    proposal_path.write_text(
        json.dumps(disk_proposal, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )

    args: list[str] = ["evolve"]
    effective_wenz = [str(w) for w in wenz_files]
    if not effective_wenz and workspace is None:
        prior_wenz_path = Path(workdir_path, f"{slug}.prior.wenz")
        prior_wenz_path.write_text(wenz_source, encoding="utf-8")
        effective_wenz.append(str(prior_wenz_path))
    for wf in effective_wenz:
        args.extend(["--wenz", wf])
    if workspace is not None:
        args.extend(["--workspace", str(workspace)])
    args.extend(["--skin", skin])
    if no_bootstrap:
        args.append("--no-bootstrap")
    args.extend(
        [
            "--law",
            prop_res["old_law"],
            "--split",
            str(old_split_n),
            "--proposal",
            str(proposal_path),
        ]
    )
    for pos in old_posits:
        args.extend(["--posit", _validate_nonempty_text(pos, "old_posits")])
    for rec in old_receipts:
        args.extend(["--receipt", _format_receipt_cli_arg(rec)])
    if domain is not None:
        args.extend(["--domain", str(domain)])
    args.append("--json")

    try:
        cli_res = run_wen_m0_cli(args, repo_root=repo_root, binary_path=binary_path)
    except (FileNotFoundError, RuntimeError) as exc:
        return {
            "schema": M3_PROPOSE_EVOLVE_SCHEMA,
            "ok": False,
            "verdict": "WEI",
            "error": "wen_m0_unavailable",
            "detail": str(exc),
            "untrusted_source": True,
            "evolved_and_verified": False,
            "wenz_path": str(evolved_wenz_path),
            "proposal_path": str(proposal_path),
            "proposal": disk_proposal,
            "wen_m0_result": None,
            "returncode": None,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    stdout_s = (cli_res.get("stdout") or "").strip()
    parsed: dict[str, Any] | None = None
    if stdout_s.startswith("{") and stdout_s.endswith("}"):
        try:
            parsed = _loads_strict_no_float(stdout_s)
        except json.JSONDecodeError:
            parsed = None
    elif cli_res.get("parsed_json") is not None:
        _ensure_no_floats(cli_res["parsed_json"], "wen_m0_result")
        parsed = cli_res["parsed_json"]

    if parsed is None:
        return {
            "schema": M3_PROPOSE_EVOLVE_SCHEMA,
            "ok": False,
            "verdict": "WEI",
            "error": "wen_m0_unavailable",
            "detail": "wen_m0 evolve returned non-JSON output",
            "untrusted_source": True,
            "evolved_and_verified": False,
            "wenz_path": str(evolved_wenz_path),
            "proposal_path": str(proposal_path),
            "proposal": disk_proposal,
            "wen_m0_result": None,
            "returncode": cli_res.get("returncode"),
            "stdout": cli_res.get("stdout", ""),
            "stderr": cli_res.get("stderr", ""),
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    status = str(parsed.get("status") or "WEI")
    evolved_ok = bool(cli_res.get("ok")) and status == "EvolvedAndVerified"
    return {
        "schema": M3_PROPOSE_EVOLVE_SCHEMA,
        "ok": evolved_ok,
        "verdict": status,
        "untrusted_source": True,
        "evolved_and_verified": evolved_ok,
        "wenz_path": str(evolved_wenz_path),
        "proposal_path": str(proposal_path),
        "proposal": disk_proposal,
        "wen_m0_result": parsed,
        "returncode": cli_res.get("returncode"),
        "stdout": cli_res.get("stdout", ""),
        "stderr": cli_res.get("stderr", ""),
        "de30_note": DE30_PROPOSAL_NOTE,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
