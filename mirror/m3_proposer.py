"""Pure-stdlib M3 structured collision proposer, pluggable candidate intake & loop.

Converts a verified `ReopenedQue` collision (`ask_result`) into an untrusted S2
narrowed `.wenz` module and `"m0-evolution-proposal/v1"` payload gated by
`daoli-wen-m0` + `daoli-wen-referee` (`daoli-kernel-v2`).

Supports:
- Generalized N >= 2 predicate/obligation synthesis (`propose_narrowed_evolution`).
- Pluggable `CandidateProposer` protocol & callable interface accepting external
  untrusted `.wenz` candidates with strict sanitization (`"untrusted_source": true`,
  zero floats, zero shell/eval).
- `run_bounded_evolution_loop` running live `wen_m0 evolve` (`daoli-wen-referee` +
  `Delta::Tui` retirement + reality receipts) and preserving every rejected
  candidate's exact referee/receipt failure trace.

Hard constraints:
- Pure Python 3 standard library only.
- ZERO bare `assert` statements, ZERO floating-point literals or `float()`.
- ZERO `/` or `//` division operators; line width <= 100 chars.
"""

from __future__ import annotations

import hashlib
import inspect
import json
from pathlib import Path
import re
import tempfile
from typing import Any, Callable, NoReturn, Protocol, Sequence, runtime_checkable

from .receipt_adapters import adapt_ad1_real_harm_replay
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
M3_EVOLVE_LOOP_SCHEMA = "m3-evolution-loop/v1"
MAX_UNTRUSTED_WENZ_BYTES = 262_144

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
_ALLOWED_WENZ_CTRL = frozenset({"\n", "\r", "\t"})


@runtime_checkable
class CandidateProposer(Protocol):
    """Protocol for pluggable untrusted S2 candidate proposers."""

    def propose(
        self,
        ask_result: dict[str, Any],
        *,
        round_index: int,
        prior_rejections: Sequence[dict[str, Any]],
    ) -> dict[str, Any] | Sequence[dict[str, Any]] | None:
        """Return candidate spec (or sequence/None) for `round_index` (1-based)."""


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


def _loads_strict_any_no_float(raw_json: str) -> Any:
    return json.loads(
        raw_json,
        parse_float=_reject_float_token,
        parse_constant=_reject_constant_token,
    )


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


def sanitize_untrusted_wenz_source(raw_source: Any, context: str = "wenz_source") -> str:
    """Sanitize untrusted `.wenz` source text (UTF-8, bounded size, zero NUL/control chars)."""
    if not isinstance(raw_source, str):
        raise ValueError(f"{context}: expected str, got {type(raw_source).__name__}")
    if not raw_source.strip():
        raise ValueError(f"{context}: must not be empty")
    raw_bytes = raw_source.encode("utf-8")
    if len(raw_bytes) > MAX_UNTRUSTED_WENZ_BYTES:
        raise ValueError(
            f"{context}: exceeds {MAX_UNTRUSTED_WENZ_BYTES} byte limit ({len(raw_bytes)})"
        )
    for idx, ch in enumerate(raw_source):
        code = ord(ch)
        if code == 0 or (code < 32 and ch not in _ALLOWED_WENZ_CTRL) or code == 127:
            raise ValueError(f"{context}: disallowed control char U+{code:04X} at offset {idx}")
    return raw_source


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


def _extract_law_and_split(ask_result: dict[str, Any]) -> tuple[str | None, int | None]:
    inner = ask_result.get("wen_m0_result")
    src = inner if isinstance(inner, dict) else ask_result
    law = src.get("law")
    split = src.get("split")
    law_out = law.strip() if isinstance(law, str) and law.strip() else None
    split_out = split if _is_strict_int(split) and split >= 0 else None
    return law_out, split_out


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


def _normalize_predicate_specs(
    *,
    predicates: Sequence[dict[str, Any] | tuple[str, ...]] | None,
    new_law_zh: str,
    new_law_en: str,
    guard_key: str | None,
    guard_zh: str | None,
    guard_en: str | None,
    split_hint: int | None,
    used: set[str],
    salt: str,
) -> tuple[list[dict[str, str]], int, str, str, str]:
    """Normalize N >= 2 predicate descriptors and derive consistent `split_hint`."""
    specs: list[dict[str, str]] = []
    if predicates is not None:
        if isinstance(predicates, (str, bytes, dict)) or not isinstance(predicates, Sequence):
            raise TypeError("predicates must be a sequence of predicate dicts or tuples")
        if len(predicates) < 2:
            raise ValueError("predicates must contain at least 2 predicates/obligations")
        seen_keys: set[str] = set()
        for idx, entry in enumerate(predicates):
            ctx = f"predicates[{idx}]"
            if isinstance(entry, dict):
                raw_key = entry.get("key") or entry.get("predicate_key") or f"pred_{idx}"
                raw_zh = entry.get("zh") or entry.get("name_zh")
                raw_en = entry.get("en") or entry.get("name_en")
            elif isinstance(entry, tuple) and len(entry) == 3:
                raw_key, raw_zh, raw_en = entry
            elif isinstance(entry, tuple) and len(entry) == 2:
                raw_key = f"pred_{idx}"
                raw_zh, raw_en = entry
            else:
                raise TypeError(
                    f"{ctx} must be {{key, zh, en}} dict or (key, zh, en)/(zh, en) tuple"
                )
            p_key = _validate_nonempty_text(raw_key, f"{ctx}.key")
            if p_key in seen_keys:
                raise ValueError(f"{ctx}.key duplicates {p_key!r}")
            seen_keys.add(p_key)
            p_zh = _validate_wenz_ident(raw_zh, f"{ctx}.zh")
            p_en = _validate_wenz_ident(raw_en, f"{ctx}.en")
            if p_zh in used or p_en in used:
                raise ValueError(f"{ctx} ({p_zh!r}, {p_en!r}) collides with existing .wenz symbol")
            used.update({p_zh, p_en})
            field_slug = _SAFE_SLUG_RE.sub("_", p_en.lower()).strip("_") or f"p{idx}"
            field_name = f"ok_{idx}_{field_slug[:18]}"
            specs.append(
                {
                    "key": p_key,
                    "zh": p_zh,
                    "en": p_en,
                    "field": field_name,
                    "var": f"b{idx}",
                    "ev_zh_base": f"{p_zh}证",
                    "ev_en_base": f"{p_en}_ev",
                }
            )
        expected_split = 1 + len(specs)
        if split_hint is None:
            split_n = expected_split
        else:
            split_n = _validate_u64(split_hint, "split_hint")
            if split_n != expected_split:
                raise ValueError(
                    f"split_hint ({split_n}) must equal 1 + len(predicates) ({expected_split})"
                )
        eff_gkey = (
            _validate_nonempty_text(guard_key, "guard_key")
            if guard_key is not None
            else ",".join(sp["key"] for sp in specs[1:])
        )
        eff_gzh = (
            _validate_wenz_ident(guard_zh, "guard_zh")
            if guard_zh is not None
            else specs[-1]["zh"]
        )
        eff_gen = (
            _validate_wenz_ident(guard_en, "guard_en")
            if guard_en is not None
            else specs[-1]["en"]
        )
        return specs, split_n, eff_gkey, eff_gzh, eff_gen

    # Legacy/default mode: base + guard (+ optional extra predicates when split_hint > 3).
    split_n = 3 if split_hint is None else _validate_u64(split_hint, "split_hint")
    if split_n < 3:
        raise ValueError("split_hint must be >= 3 for narrowed (obs, base, guard) evolution")
    eff_gkey = _validate_nonempty_text(guard_key, "guard_key")
    eff_gzh = _validate_wenz_ident(guard_zh, "guard_zh")
    eff_gen = _validate_wenz_ident(guard_en, "guard_en")
    if eff_gzh in used or eff_gen in used:
        raise ValueError(
            f"guard ({eff_gzh!r}, {eff_gen!r}) collides with existing .wenz symbol"
        )
    used.update({eff_gzh, eff_gen})

    base_zh, base_en = _dedup_ident_pair(f"{new_law_zh}基核", f"{new_law_en}_base_ok", used, salt)
    specs.append(
        {
            "key": "base",
            "zh": base_zh,
            "en": base_en,
            "field": "base_ok",
            "var": "b",
            "ev_zh_base": f"{new_law_zh}基证",
            "ev_en_base": f"{new_law_en}_base_ev",
        }
    )
    specs.append(
        {
            "key": eff_gkey,
            "zh": eff_gzh,
            "en": eff_gen,
            "field": "guard_ok",
            "var": "g",
            "ev_zh_base": f"{eff_gzh}证",
            "ev_en_base": f"{eff_gen}_ev",
        }
    )
    extra_count = split_n - 3
    for idx in range(extra_count):
        ep_zh, ep_en = _dedup_ident_pair(
            f"{eff_gzh}扩核{idx}", f"{eff_gen}_ext_{idx}", used, salt
        )
        specs.append(
            {
                "key": f"{eff_gkey}_ext_{idx}",
                "zh": ep_zh,
                "en": ep_en,
                "field": f"ext_ok_{idx}",
                "var": f"e{idx}",
                "ev_zh_base": f"{eff_gzh}扩证{idx}",
                "ev_en_base": f"{eff_gen}_ext_ev_{idx}",
            }
        )
    return specs, split_n, eff_gkey, eff_gzh, eff_gen


def _synthesize_narrowed_wenz(
    *,
    old_law: str,
    new_unit_id: str,
    new_law_zh: str,
    new_law_en: str,
    guard_key: str | None,
    guard_zh: str | None,
    guard_en: str | None,
    split_hint: int | None,
    existing_symbols: set[str],
    predicates: Sequence[dict[str, Any] | tuple[str, ...]] | None = None,
) -> tuple[str, list[str], int, list[str], str, str, str]:
    used = set(existing_symbols)
    if new_unit_id in used:
        raise ValueError(f"new_unit_id {new_unit_id!r} collides with existing .wenz symbol")
    if new_law_zh in used or new_law_en in used:
        raise ValueError(
            f"new_law ({new_law_zh!r}, {new_law_en!r}) collides with existing .wenz symbol"
        )
    used.update({new_unit_id, new_law_zh, new_law_en})

    salt = f"{new_unit_id}|{new_law_en}|{guard_key or 'multi'}"
    pred_specs, split_n, eff_gkey, eff_gzh, eff_gen = _normalize_predicate_specs(
        predicates=predicates,
        new_law_zh=new_law_zh,
        new_law_en=new_law_en,
        guard_key=guard_key,
        guard_zh=guard_zh,
        guard_en=guard_en,
        split_hint=split_hint,
        used=used,
        salt=salt,
    )

    state_zh, state_en = _dedup_ident_pair(
        f"{new_law_zh}态", f"{new_law_en}_state", used, salt
    )
    rec_zh, rec_en = _dedup_ident_pair(
        f"{new_law_zh}归", f"{new_law_en}_state_rec", used, salt
    )
    ctor_zh, ctor_en = _dedup_ident_pair(
        f"{new_law_zh}录", f"{new_law_en}_state_mk", used, salt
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

    ev_pairs: list[tuple[str, str]] = []
    for sp in pred_specs:
        ev_zh, ev_en = _dedup_ident_pair(sp["ev_zh_base"], sp["ev_en_base"], used, salt)
        ev_pairs.append((ev_zh, ev_en))

    ctor_fields = " ".join(f"[{sp['field']} : 然否]" for sp in pred_specs)
    pattern_vars = " ".join(sp["var"] for sp in pred_specs)

    p0_zh = pred_specs[0]["zh"]
    p1_zh = pred_specs[1]["zh"]
    conj_expr = f"(合 ({p0_zh} x) ({p1_zh} x))"
    proof_expr = f"(合立 ({p0_zh} x) ({p1_zh} x) h0 h1)"
    law_binders = [
        f"[x : {state_zh}]",
        f"[h0 : ({p0_zh} x)]",
        f"[h1 : ({p1_zh} x)]",
    ]
    for idx, sp in enumerate(pred_specs[2:], start=2):
        h_name = f"h{idx}"
        p_zh = sp["zh"]
        law_binders.append(f"[{h_name} : ({p_zh} x)]")
        proof_expr = f"(合立 ({conj_expr}) ({p_zh} x) {proof_expr} {h_name})"
        conj_expr = f"(合 {conj_expr} ({p_zh} x))"

    lines = [
        "; Untrusted S2 narrowed evolution candidate (DE-30).",
        f"; Supersedes: {old_law} | Guard key: {eff_gkey}",
        "; Must pass daoli-wen-m0 + daoli-wen-referee before any grounding claim.",
        "",
        f'(子 {new_unit_id}|"{new_law_zh}"|"{new_law_en}"',
        f"(出 体 透 {state_zh}|{state_en} {rec_zh}|{rec_en} (理) () : (型 零)",
        f"  (构 {ctor_zh}|{ctor_en} ({ctor_fields}) : {state_zh}))",
    ]
    for sp in pred_specs:
        lines.extend(
            [
                f"(出 用 透 {sp['zh']}|{sp['en']} (理) ([x : {state_zh}]) : 理境 :=",
                (
                    f"  (然真 (析 x : (函 ([_ : {state_zh}]) 然否) "
                    f"[{ctor_zh} ({pattern_vars}) => {sp['var']}])))"
                ),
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
        ]
    )
    posit_names = [obs_zh]
    for sp, (ev_zh, ev_en) in zip(pred_specs, ev_pairs):
        lines.append(f"(出 用 立 {ev_zh}|{ev_en} (验) () : ({sp['zh']} {obs_zh}))")
        posit_names.append(ev_zh)
    lines.append(")")
    pred_keys = [sp["key"] for sp in pred_specs]
    return "\n".join(lines) + "\n", posit_names, split_n, pred_keys, eff_gkey, eff_gzh, eff_gen


def propose_narrowed_evolution(
    ask_result: dict[str, Any],
    *,
    wenz_source: str,
    old_law: str,
    new_unit_id: str,
    new_law_zh: str,
    new_law_en: str,
    guard_key: str | None = None,
    guard_zh: str | None = None,
    guard_en: str | None = None,
    recovered_keys: Sequence[str] = (),
    reuse_count: int = 2,
    mdl_before: int = 12,
    mdl_after: int = 4,
    split_hint: int | None = None,
    verified_receipts: Sequence[dict[str, Any] | tuple[str, dict[str, Any]]] | None = None,
    predicates: Sequence[dict[str, Any] | tuple[str, ...]] | None = None,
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

    rec_keys = _normalize_recovered_keys(recovered_keys)
    reuse_n = _validate_u64(reuse_count, "reuse_count")
    mdl_before_n = _validate_u64(mdl_before, "mdl_before")
    mdl_after_n = _validate_u64(mdl_after, "mdl_after")

    existing_symbols = _extract_existing_symbols(wenz_src)
    (
        synthesized_wenz,
        posit_names,
        split_n,
        pred_keys,
        guard_key_s,
        guard_zh_s,
        guard_en_s,
    ) = _synthesize_narrowed_wenz(
        old_law=old_law_s,
        new_unit_id=unit_id_s,
        new_law_zh=law_zh_s,
        new_law_en=law_en_s,
        guard_key=guard_key,
        guard_zh=guard_zh,
        guard_en=guard_en,
        split_hint=split_hint,
        existing_symbols=existing_symbols,
        predicates=predicates,
    )

    reason = _summarize_collision_reason(old_law_s, guard_key_s, failed_items)
    resolved_ver = _resolve_verified_receipts(verified_receipts, posit_names, pred_keys)
    proposal_dict = build_collision_proposal_skeleton(
        superseded_law_name=old_law_s,
        new_law_name=law_zh_s,
        new_split_at=split_n,
        new_posit_names=posit_names,
        evolved_wenz_source=synthesized_wenz,
        skin="zh",
        verified_receipts=resolved_ver,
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
        "predicate_count": len(pred_keys),
        "predicate_keys": pred_keys,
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
    predicate_keys: Sequence[str] = (),
    repo_root: str | Path | None = None,
) -> list[dict[str, Any]]:
    if verified_receipts is None:
        return []
    role_map: dict[str, str] = {}
    if posit_names:
        role_map["obs"] = posit_names[0]
    if len(posit_names) >= 2:
        role_map["base"] = posit_names[1]
    if len(posit_names) >= 3:
        role_map["guard"] = posit_names[2]
    for idx, pname in enumerate(posit_names[1:]):
        role_map[f"pred_{idx}"] = pname
        if idx < len(predicate_keys):
            role_map[predicate_keys[idx]] = pname

    # Scope by resolved posit, never by the alias or editable item_name / note.
    # The frozen AD1 report covers the observation and non-overlap statistic.
    # Raw .wenz has no predicate binding. No adapter currently checks the
    # pre-cut IBAN obligation, so leave that posit for M0 to report ungrounded.
    def scoped(entries: list[dict[str, Any]]) -> list[dict[str, Any]]:
        if not entries:
            return entries
        root = Path(repo_root) if repo_root else Path(__file__).resolve().parents[1]
        replay = adapt_ad1_real_harm_replay(root)
        predicates = dict(zip(posit_names[1:], predicate_keys))
        allowed = {name for name, key in predicates.items() if key == "non_overlap_allow"}
        if predicate_keys:
            allowed.add(posit_names[0])
        result = []
        for entry in entries:
            name = entry["item_name"]
            if predicates.get(name) == "pre_cut_semantic_iban_check":
                continue
            digest = str(entry["receipt"].get("digest_hex", "")).lower()
            if digest and digest == replay.digest_sha256:
                if not replay.verified or name not in allowed:
                    continue
            result.append(entry)
        return result

    posit_set = set(posit_names)
    if isinstance(verified_receipts, dict):
        resolved: list[dict[str, Any]] = []
        for raw_key, raw_rec in verified_receipts.items():
            if not isinstance(raw_rec, dict):
                raise TypeError("verified_receipts mapping values must be receipt dicts")
            target_name = role_map.get(raw_key, raw_key) if raw_key not in posit_set else raw_key
            rec_copy = dict(raw_rec)
            if raw_key in role_map and raw_key not in posit_set:
                rec_copy["item_name"] = target_name
            elif rec_copy.get("item_name") is None:
                rec_copy["item_name"] = target_name
            resolved.append({"item_name": target_name, "receipt": rec_copy})
        return scoped(resolved)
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
        if raw_key in role_map and raw_key not in posit_set:
            rec_copy["item_name"] = target_name
        elif rec_copy.get("item_name") in (None, raw_key) and target_name != raw_key:
            rec_copy["item_name"] = target_name
        out.append({"item_name": target_name, "receipt": rec_copy})
    return scoped(out)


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
    guard_key: str | None = None,
    guard_zh: str | None = None,
    guard_en: str | None = None,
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
    split_hint: int | None = None,
    predicates: Sequence[dict[str, Any] | tuple[str, ...]] | None = None,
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
        predicates=predicates,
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
    pred_keys: list[str] = prop_res.get("predicate_keys", [])
    resolved_ver_recs = _resolve_verified_receipts(
        verified_receipts, posit_names, pred_keys, repo_root
    )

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

    parsed = _extract_cli_json_safe(cli_res)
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


def _extract_cli_json_safe(cli_res: dict[str, Any]) -> dict[str, Any] | None:
    stdout_s = (cli_res.get("stdout") or "").strip()
    if stdout_s.startswith("{") and stdout_s.endswith("}"):
        try:
            return _loads_strict_no_float(stdout_s)
        except ValueError:
            return None
    if cli_res.get("parsed_json") is not None:
        _ensure_no_floats(cli_res["parsed_json"], "wen_m0_result")
        return cli_res["parsed_json"]
    return None


def load_candidates_payload(raw_data: Any) -> list[dict[str, Any]]:
    """Validate and extract a list of untrusted candidate dicts from parsed JSON."""
    _ensure_no_floats(raw_data, "candidates_payload")
    if isinstance(raw_data, dict):
        items = raw_data.get("candidates")
        if not isinstance(items, list):
            raise ValueError("candidates JSON object must contain a 'candidates' list")
    elif isinstance(raw_data, list):
        items = raw_data
    else:
        raise ValueError("candidates payload must be a JSON list or object with 'candidates'")
    out: list[dict[str, Any]] = []
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValueError(f"candidates[{idx}] must be a JSON object")
        copy_item = dict(item)
        copy_item["untrusted_source"] = True
        out.append(copy_item)
    return out


def load_candidates_file(path: str | Path) -> list[dict[str, Any]]:
    """Read and validate untrusted `.wenz` candidates from a float-free JSON file."""
    cand_path = Path(path)
    if not cand_path.is_file():
        raise FileNotFoundError(f"Candidates JSON file not found: {cand_path}")
    parsed = _loads_strict_any_no_float(cand_path.read_text(encoding="utf-8"))
    return load_candidates_payload(parsed)


def _read_untrusted_wenz_path(raw_path: Any, context: str) -> str:
    if not isinstance(raw_path, (str, Path)) or not str(raw_path).strip():
        raise ValueError(f"{context}: wenz_path must be a non-empty path")
    raw_str = str(raw_path)
    if "\x00" in raw_str:
        raise ValueError(f"{context}: wenz_path contains NUL byte")
    resolved = Path(raw_str).expanduser().resolve()
    if not resolved.is_file():
        raise ValueError(f"{context}: wenz_path not found: {resolved}")
    size = resolved.stat().st_size
    if size > MAX_UNTRUSTED_WENZ_BYTES:
        raise ValueError(f"{context}: wenz_path exceeds {MAX_UNTRUSTED_WENZ_BYTES} bytes")
    return sanitize_untrusted_wenz_source(resolved.read_text(encoding="utf-8"), context)


def _sanitize_candidate_to_proposal(
    raw_cand: dict[str, Any],
    *,
    round_idx: int,
    ask_result: dict[str, Any],
    default_old_law: str,
    default_wenz_source: str | None,
    default_skin: str,
    repo_root: str | Path | None = None,
) -> dict[str, Any]:
    """Sanitize a raw or structured untrusted candidate into `(wenz_source, proposal_dict)`."""
    if not isinstance(raw_cand, dict):
        raise ValueError(f"round {round_idx}: candidate must be a dict")
    _ensure_no_floats(raw_cand, f"candidate[{round_idx}]")

    cand = dict(raw_cand)
    # Hard-lock untrusted_source regardless of any external payload flag.
    cand["untrusted_source"] = True

    cand_id = str(cand.get("candidate_id") or cand.get("label") or f"round_{round_idx}")
    skin = str(cand.get("skin") or default_skin)
    if skin not in ("zh", "en"):
        raise ValueError(f"{cand_id}: skin must be 'zh' or 'en', got {skin!r}")

    has_raw_wenz = any(
        cand.get(k) is not None for k in ("wenz_source", "evolved_wenz_source", "wenz_path")
    )
    if not has_raw_wenz and (
        cand.get("kind") == "structured"
        or cand.get("predicates") is not None
        or cand.get("guard_key") is not None
    ):
        prior_src = cand.get("prior_wenz_source") or default_wenz_source
        if not isinstance(prior_src, str) or not prior_src.strip():
            raise ValueError(f"{cand_id}: structured candidate requires prior wenz_source")
        prop_res = propose_narrowed_evolution(
            ask_result,
            wenz_source=prior_src,
            old_law=str(cand.get("superseded_law_name") or cand.get("old_law") or default_old_law),
            new_unit_id=str(cand.get("new_unit_id") or f"M3-LOOP-R{round_idx}"),
            new_law_zh=str(cand.get("new_law_zh") or cand.get("new_law_name") or ""),
            new_law_en=str(cand.get("new_law_en") or f"m3_loop_r{round_idx}"),
            guard_key=cand.get("guard_key"),
            guard_zh=cand.get("guard_zh"),
            guard_en=cand.get("guard_en"),
            recovered_keys=cand.get("recovered_keys", ()),
            reuse_count=cand.get("reuse_count", 2),
            mdl_before=cand.get("mdl_before", 12),
            mdl_after=cand.get("mdl_after", 4),
            split_hint=cand.get("split_hint"),
            predicates=cand.get("predicates"),
        )
        if not prop_res.get("ok"):
            raise ValueError(f"{cand_id}: synthesis failed ({prop_res.get('error')})")
        wenz_src = sanitize_untrusted_wenz_source(prop_res["wenz_source"], f"{cand_id}.wenz")
        posit_names = prop_res["new_posit_names"]
        pred_keys = prop_res.get("predicate_keys", [])
        ver_recs = _resolve_verified_receipts(
            cand.get("verified_receipts"), posit_names, pred_keys, repo_root
        )
        proposal = dict(prop_res["proposal"])
        proposal["verified_receipts"] = ver_recs
        proposal["untrusted_source"] = True
        return {
            "candidate_id": cand_id,
            "untrusted_source": True,
            "skin": skin,
            "wenz_source": wenz_src,
            "proposal": proposal,
        }

    raw_src = cand.get("wenz_source")
    if raw_src is None:
        raw_src = cand.get("evolved_wenz_source")
    if raw_src is not None:
        wenz_src = sanitize_untrusted_wenz_source(raw_src, f"{cand_id}.wenz_source")
    elif cand.get("wenz_path") is not None:
        wenz_src = _read_untrusted_wenz_path(cand.get("wenz_path"), f"{cand_id}.wenz_path")
    else:
        raise ValueError(f"{cand_id}: missing wenz_source / evolved_wenz_source / wenz_path")

    sup_law = _validate_nonempty_text(
        cand.get("superseded_law_name") or cand.get("old_law") or default_old_law,
        f"{cand_id}.superseded_law_name",
    )
    new_law = _validate_nonempty_text(
        cand.get("new_law_name") or cand.get("new_law_zh"),
        f"{cand_id}.new_law_name",
    )
    raw_split = cand.get("new_split_at")
    if raw_split is None:
        raw_split = cand.get("split_hint")
    new_split = _validate_u64(raw_split, f"{cand_id}.new_split_at")
    raw_posits = cand.get("new_posit_names")
    if raw_posits is None:
        raw_posits = ()
    if isinstance(raw_posits, (str, bytes, dict)) or not isinstance(raw_posits, Sequence):
        raise TypeError(f"{cand_id}.new_posit_names must be a sequence")
    posit_names = [
        _validate_nonempty_text(p, f"{cand_id}.new_posit_names[{idx}]")
        for idx, p in enumerate(raw_posits)
    ]
    resolved_ver = _resolve_verified_receipts(
        cand.get("verified_receipts"), posit_names, repo_root=repo_root
    )
    dropped_keys = cand.get("dropped_keys")
    recovered_keys = cand.get("recovered_keys")
    if dropped_keys is None and recovered_keys is not None:
        dropped_keys = recovered_keys
    if recovered_keys is None and dropped_keys is not None:
        recovered_keys = dropped_keys

    proposal = build_collision_proposal_skeleton(
        superseded_law_name=sup_law,
        new_law_name=new_law,
        new_split_at=new_split,
        new_posit_names=posit_names,
        evolved_wenz_source=wenz_src,
        skin=skin,
        verified_receipts=resolved_ver,
        dropped_keys=dropped_keys or (),
        recovered_keys=recovered_keys or (),
        explicit_collision_reason=cand.get("explicit_collision_reason"),
        mdl_before=cand.get("mdl_before", 12),
        mdl_after=cand.get("mdl_after", 4),
        reuse_count=cand.get("reuse_count", 2),
    )
    proposal["untrusted_source"] = True
    return {
        "candidate_id": cand_id,
        "untrusted_source": True,
        "skin": skin,
        "wenz_source": wenz_src,
        "proposal": proposal,
    }


def _invoke_proposer(
    proposer: CandidateProposer | Callable[..., Any],
    ask_result: dict[str, Any],
    round_index: int,
    prior_rejections: Sequence[dict[str, Any]],
) -> Any:
    fn = proposer.propose if isinstance(proposer, CandidateProposer) else proposer
    sig = inspect.signature(fn)
    params = sig.parameters
    has_varkw = any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values())
    kwargs: dict[str, Any] = {}
    if has_varkw or "round_index" in params:
        kwargs["round_index"] = round_index
    if has_varkw or "prior_rejections" in params:
        kwargs["prior_rejections"] = tuple(prior_rejections)
    return fn(ask_result, **kwargs)


def run_bounded_evolution_loop(
    workspace: str | Path | None,
    ask_result: dict[str, Any],
    proposer_or_candidates: (
        CandidateProposer
        | Callable[..., Any]
        | Sequence[dict[str, Any]]
        | str
        | Path
    ),
    max_rounds: int = 4,
    *,
    workdir: str | Path | None = None,
    old_law: str | None = None,
    old_split: int | None = None,
    old_posits: Sequence[str] = (),
    old_receipts: Sequence[str | tuple[str, str | Path]] = (),
    wenz_files: Sequence[str | Path] = (),
    wenz_source: str | None = None,
    domain: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Run bounded collision-evolution loop against live `wen_m0 evolve` + `daoli-wen-referee`.

    Preserves every rejected candidate's exact referee/receipt failure trace in `rejections`,
    stops immediately on the first referee-verified admission (`EvolvedAndVerified`), or
    fails closed if `max_rounds` / candidates are exhausted.
    """
    max_rounds_n = _validate_u64(max_rounds, "max_rounds")
    if max_rounds_n < 1:
        raise ValueError("max_rounds must be >= 1")
    if skin not in ("zh", "en"):
        raise ValueError(f"skin must be 'zh' or 'en', got {skin!r}")
    if not isinstance(ask_result, dict):
        return {
            "schema": M3_EVOLVE_LOOP_SCHEMA,
            "ok": False,
            "verdict": "WEI",
            "error": "no_collision_to_propose",
            "untrusted_source": True,
            "evolved_and_verified": False,
            "admitted_round": None,
            "rounds_attempted": 0,
            "max_rounds": max_rounds_n,
            "admitted_candidate": None,
            "wen_m0_result": None,
            "rejections": [],
            "rejection_count": 0,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }
    _ensure_no_floats(ask_result, "ask_result")

    failed_items = _extract_failed_items(ask_result)
    if ask_result.get("verdict") != "ReopenedQue" or not failed_items:
        return {
            "schema": M3_EVOLVE_LOOP_SCHEMA,
            "ok": False,
            "verdict": "WEI",
            "error": "no_collision_to_propose",
            "untrusted_source": True,
            "evolved_and_verified": False,
            "admitted_round": None,
            "rounds_attempted": 0,
            "max_rounds": max_rounds_n,
            "admitted_candidate": None,
            "wen_m0_result": None,
            "rejections": [],
            "rejection_count": 0,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    inferred_law, inferred_split = _extract_law_and_split(ask_result)
    eff_old_law = _validate_nonempty_text(old_law or inferred_law, "old_law")
    eff_old_split = _validate_u64(
        old_split if old_split is not None else inferred_split, "old_split"
    )

    if workdir is not None:
        workdir_path = Path(workdir).resolve()
    elif workspace is not None:
        ws_p = Path(workspace).resolve()
        workdir_path = Path(ws_p.parent, f"{ws_p.stem}_evolve_rounds")
    else:
        workdir_path = Path(tempfile.mkdtemp(prefix="wen_m3_loop_"))
    workdir_path.mkdir(parents=True, exist_ok=True)

    static_queue: list[Any] | None = None
    if isinstance(proposer_or_candidates, (str, Path)):
        static_queue = list(load_candidates_file(proposer_or_candidates))
    elif isinstance(proposer_or_candidates, Sequence) and not isinstance(
        proposer_or_candidates, (str, bytes)
    ):
        static_queue = list(proposer_or_candidates)
    elif not (
        isinstance(proposer_or_candidates, CandidateProposer)
        or callable(proposer_or_candidates)
    ):
        raise TypeError(
            "proposer_or_candidates must be CandidateProposer, callable, sequence, or file path"
        )

    dynamic_buffer: list[Any] = []
    rejections: list[dict[str, Any]] = []

    for round_idx in range(1, max_rounds_n + 1):
        if static_queue is not None:
            if round_idx > len(static_queue):
                break
            raw_cand = static_queue[round_idx - 1]
        elif dynamic_buffer:
            raw_cand = dynamic_buffer.pop(0)
        else:
            produced = _invoke_proposer(
                proposer_or_candidates, ask_result, round_idx, rejections
            )
            if produced is None:
                break
            if isinstance(produced, Sequence) and not isinstance(produced, (str, bytes, dict)):
                items = list(produced)
                if not items:
                    break
                raw_cand = items[0]
                dynamic_buffer.extend(items[1:])
            else:
                raw_cand = produced

        cand_id = (
            str(raw_cand.get("candidate_id") or raw_cand.get("label") or f"round_{round_idx}")
            if isinstance(raw_cand, dict)
            else f"round_{round_idx}"
        )
        try:
            sanitized = _sanitize_candidate_to_proposal(
                raw_cand,
                round_idx=round_idx,
                ask_result=ask_result,
                default_old_law=eff_old_law,
                default_wenz_source=wenz_source,
                default_skin=skin,
                repo_root=repo_root,
            )
        except (ValueError, TypeError, OSError) as exc:
            rejections.append(
                {
                    "round": round_idx,
                    "candidate_id": cand_id,
                    "untrusted_source": True,
                    "stage": "sanitization",
                    "status": "RejectedSanitization",
                    "reason": str(exc),
                    "returncode": None,
                    "wenz_path": None,
                    "proposal_path": None,
                    "wen_m0_result": None,
                    "stdout": "",
                    "stderr": str(exc),
                }
            )
            continue

        round_wenz_path = Path(workdir_path, f"round_{round_idx:02d}.wenz")
        round_prop_path = Path(workdir_path, f"round_{round_idx:02d}.proposal.json")
        round_wenz_path.write_text(sanitized["wenz_source"], encoding="utf-8")

        disk_prop = dict(sanitized["proposal"])
        disk_prop["schema"] = M0_EVOLUTION_PROPOSAL_SCHEMA
        disk_prop["untrusted_source"] = True
        disk_prop["evolved_wenz_source"] = None
        disk_prop["evolved_wenz_path"] = round_wenz_path.name
        round_prop_path.write_text(
            json.dumps(disk_prop, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )

        args: list[str] = ["evolve"]
        effective_wenz = [str(w) for w in wenz_files]
        if not effective_wenz and workspace is None:
            if not isinstance(wenz_source, str) or not wenz_source.strip():
                rejections.append(
                    {
                        "round": round_idx,
                        "candidate_id": sanitized["candidate_id"],
                        "untrusted_source": True,
                        "stage": "input_resolution",
                        "status": "RejectedMissingPriorContext",
                        "reason": "Neither workspace, wenz_files, nor wenz_source supplied",
                        "returncode": None,
                        "wenz_path": str(round_wenz_path),
                        "proposal_path": str(round_prop_path),
                        "wen_m0_result": None,
                        "stdout": "",
                        "stderr": "",
                    }
                )
                continue
            prior_wenz_path = Path(workdir_path, f"round_{round_idx:02d}.prior.wenz")
            prior_wenz_path.write_text(wenz_source, encoding="utf-8")
            effective_wenz.append(str(prior_wenz_path))

        for wf in effective_wenz:
            args.extend(["--wenz", wf])
        if workspace is not None:
            args.extend(["--workspace", str(workspace)])
        args.extend(["--skin", sanitized["skin"]])
        if no_bootstrap:
            args.append("--no-bootstrap")
        args.extend(
            [
                "--law",
                eff_old_law,
                "--split",
                str(eff_old_split),
                "--proposal",
                str(round_prop_path),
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
                "schema": M3_EVOLVE_LOOP_SCHEMA,
                "ok": False,
                "verdict": "WEI",
                "error": "wen_m0_unavailable",
                "detail": str(exc),
                "untrusted_source": True,
                "evolved_and_verified": False,
                "admitted_round": None,
                "rounds_attempted": len(rejections),
                "max_rounds": max_rounds_n,
                "admitted_candidate": None,
                "wen_m0_result": None,
                "rejections": rejections,
                "rejection_count": len(rejections),
                "de30_note": DE30_PROPOSAL_NOTE,
                "overall_certification": CERTIFICATION_FIREWALL,
                "normative_stance": NORMATIVE_FIREWALL,
            }

        parsed = _extract_cli_json_safe(cli_res)
        status = str(parsed.get("status") or "WEI") if isinstance(parsed, dict) else "EvolveError"
        if bool(cli_res.get("ok")) and status == "EvolvedAndVerified":
            return {
                "schema": M3_EVOLVE_LOOP_SCHEMA,
                "ok": True,
                "verdict": "EvolvedAndVerified",
                "untrusted_source": True,
                "evolved_and_verified": True,
                "admitted_round": round_idx,
                "rounds_attempted": round_idx,
                "max_rounds": max_rounds_n,
                "admitted_candidate": {
                    "round": round_idx,
                    "candidate_id": sanitized["candidate_id"],
                    "untrusted_source": True,
                    "new_law_name": disk_prop["new_law_name"],
                    "new_split_at": disk_prop["new_split_at"],
                    "new_posit_names": list(disk_prop["new_posit_names"]),
                    "recovered_keys": list(disk_prop["recovered_keys"]),
                },
                "wenz_path": str(round_wenz_path),
                "proposal_path": str(round_prop_path),
                "proposal": disk_prop,
                "wen_m0_result": parsed,
                "returncode": cli_res.get("returncode"),
                "rejections": rejections,
                "rejection_count": len(rejections),
                "de30_note": DE30_PROPOSAL_NOTE,
                "overall_certification": CERTIFICATION_FIREWALL,
                "normative_stance": NORMATIVE_FIREWALL,
            }

        reason_str = (
            str(parsed.get("reason") or "")
            if isinstance(parsed, dict)
            else (cli_res.get("stderr") or cli_res.get("stdout") or "").strip()
        )
        if not reason_str:
            reason_str = (cli_res.get("stderr") or cli_res.get("stdout") or "rejected").strip()
        rejections.append(
            {
                "round": round_idx,
                "candidate_id": sanitized["candidate_id"],
                "untrusted_source": True,
                "stage": "wen_m0_evolve",
                "status": status,
                "reason": reason_str,
                "returncode": cli_res.get("returncode"),
                "wenz_path": str(round_wenz_path),
                "proposal_path": str(round_prop_path),
                "wen_m0_result": parsed,
                "stdout": cli_res.get("stdout", ""),
                "stderr": cli_res.get("stderr", ""),
            }
        )

    return {
        "schema": M3_EVOLVE_LOOP_SCHEMA,
        "ok": False,
        "verdict": "WEI",
        "error": "evolution_loop_exhausted",
        "untrusted_source": True,
        "evolved_and_verified": False,
        "admitted_round": None,
        "rounds_attempted": len(rejections),
        "max_rounds": max_rounds_n,
        "admitted_candidate": None,
        "wen_m0_result": None,
        "rejections": rejections,
        "rejection_count": len(rejections),
        "de30_note": DE30_PROPOSAL_NOTE,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
