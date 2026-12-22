#!/usr/bin/env python3
"""Deterministic Classical Chinese contextual resolver & hazard detector for wen/atlas/.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements). Reads only ``wen/atlas/`` and never ``history/``.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import sys
from typing import Any

NUMERALS = frozenset("一二三四五六七八九十百千万零")
PUNCT_RE = re.compile(r"^[，。；：、？！（）\(\)\[\]《》〈〉·—\-–/\\|,\.;:\?!\s]+$")
CJK_CHAR_RE = re.compile(r"^[\u4e00-\u9fff]$")
PARTICLES = frozenset("不非必可凡有无之所者于以而则若故与及为其")
VERBAL_SLOTS = frozenset({"step_op", "intervention_op", "obs_op"})
NOUN_SLOTS = frozenset({"carrier", "scale", "scope", "meta"})
CLAUSE_BREAKS = frozenset("，。；：？！（）()《》")


def default_atlas_root() -> Path:
    return Path(__file__).resolve().parent.parent


def load_resolver_data(atlas_root: Path, include_shards: bool = False) -> dict[str, Any]:
    """Load atlas JSON artifacts required by the resolver (zero history/ reads)."""
    dyn_cat = json.loads((atlas_root / "dynamics_catalog.json").read_text(encoding="utf-8"))
    compounds_data = json.loads((atlas_root / "compounds.json").read_text(encoding="utf-8"))
    intra_data = json.loads((atlas_root / "edges" / "intra_glyph.json").read_text(encoding="utf-8"))
    s2d_data = json.loads((atlas_root / "edges" / "sense_to_dynamic.json").read_text(encoding="utf-8"))

    laws: list[dict[str, Any]] = []
    laws_path = atlas_root / "laws.json"
    if laws_path.exists():
        laws_obj = json.loads(laws_path.read_text(encoding="utf-8"))
        if isinstance(laws_obj, dict) and isinstance(laws_obj.get("laws"), list):
            laws.extend(laws_obj["laws"])
    if include_shards:
        for lp in sorted(atlas_root.glob("laws_shard_*.json")):
            shard_obj = json.loads(lp.read_text(encoding="utf-8"))
            if isinstance(shard_obj, dict) and isinstance(shard_obj.get("laws"), list):
                laws.extend(shard_obj["laws"])

    glyphs: dict[str, dict[str, Any]] = {}
    senses_by_id: dict[str, dict[str, Any]] = {}
    sense_to_char: dict[str, str] = {}
    for p in sorted((atlas_root / "glyphs").glob("*.json")):
        shard = json.loads(p.read_text(encoding="utf-8"))
        for g in shard.get("glyphs", []):
            ch = g["char"]
            glyphs[ch] = g
            for s in g.get("senses", []):
                senses_by_id[s["id"]] = s
                sense_to_char[s["id"]] = ch

    hazards_by_char: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for e in intra_data.get("edges", []):
        if e.get("type") == "conflation_hazard":
            ch = sense_to_char.get(e.get("from", "")) or sense_to_char.get(e.get("to", ""))
            if ch:
                hazards_by_char[ch].append(e)

    s2d_by_sense: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for m in s2d_data.get("mappings", []):
        s2d_by_sense[m["sense_id"]].append(m)

    dynamics_by_id: dict[str, dict[str, Any]] = {d["id"]: d for d in dyn_cat.get("dynamics", [])}

    compounds_by_form: dict[str, dict[str, Any]] = {}
    for c in compounds_data.get("compounds", []):
        form = c.get("form", "")
        if form and form not in compounds_by_form:
            compounds_by_form[form] = c

    # Index max compound length for greedy longest-match
    max_comp_len = max((len(f) for f in compounds_by_form), default=0)

    return {
        "glyphs": glyphs,
        "senses_by_id": senses_by_id,
        "sense_to_char": sense_to_char,
        "hazards_by_char": dict(hazards_by_char),
        "s2d_by_sense": dict(s2d_by_sense),
        "dynamics_by_id": dynamics_by_id,
        "module_caveats": dyn_cat.get("module_caveats", {}),
        "compounds_by_form": compounds_by_form,
        "max_comp_len": max_comp_len,
        "specimens": compounds_data.get("specimens", []),
        "laws": laws,
    }


def _sense_candidates(glyph: dict[str, Any], include_h0: bool = False) -> list[dict[str, Any]]:
    senses = list(glyph.get("senses", []))
    if not include_h0:
        non_h0 = [s for s in senses if s.get("era") != "H0"]
        if non_h0:
            return non_h0
    return senses


def _pick_by_id(senses_by_id: dict[str, dict[str, Any]], sid: str) -> dict[str, Any] | None:
    return senses_by_id.get(sid)


def _rank_default_sense(senses: list[dict[str, Any]]) -> dict[str, Any]:
    """Prefer mapped S1 H1/H4 senses over S2/S3/U/historical_only."""
    era_pref = {"H1": 0, "H4": 1, "H2": 2, "H3": 3, "H0": 4}
    stratum_pref = {"S1": 0, "S2": 1, "Fa": 2, "S3": 3, "U": 4}
    status_pref = {"mapped": 0, "candidate": 1, "collision_flagged": 2, "historical_only": 3}
    return sorted(
        senses,
        key=lambda s: (
            status_pref.get(s.get("status", ""), 9),
            stratum_pref.get(s.get("stratum", ""), 9),
            era_pref.get(s.get("era", ""), 9),
            s.get("id", ""),
        ),
    )[0]


def _neighbor_non_punct(text: str, pos: int, step: int) -> str:
    i = pos + step
    while 0 <= i < len(text):
        c = text[i]
        if not c.isspace() and not PUNCT_RE.match(c):
            return c
        i += step
    return ""


def _clause_chars(text: str, pos: int) -> tuple[str, str]:
    """Return immediate left/right chars within the same clause (stop at breaks)."""
    left = text[pos - 1] if pos > 0 and text[pos - 1] not in CLAUSE_BREAKS else ""
    right = text[pos + 1] if pos + 1 < len(text) and text[pos + 1] not in CLAUSE_BREAKS else ""
    return left, right


def _is_bare_ambiguous(
    ch: str,
    text: str,
    pos: int,
    glyph: dict[str, dict[str, Any]],
    hazards: list[dict[str, Any]],
    resolved_by_rule: bool,
) -> tuple[bool, list[str]]:
    """Return (is_ambiguous, reasons) for an unframed risky token."""
    if resolved_by_rule:
        return False, []
    left, right = _clause_chars(text, pos)
    is_bare = (left == "" and right == "")
    senses = _sense_candidates(glyph)
    readings = glyph.get("readings", [])
    strata = {s.get("stratum") for s in senses}
    has_red = any(s.get("status") == "collision_flagged" for s in senses)
    reasons: list[str] = []
    if is_bare:
        if len(readings) > 1:
            reasons.append(f"bare polyphonic glyph ({'/'.join(readings)}) without framing context")
        if hazards:
            reasons.append(f"has {len(hazards)} conflation_hazard edge(s) in atlas")
        if len(strata) > 1 and ("S3" in strata or "U" in strata):
            reasons.append(f"multi-stratum collision ({'/'.join(sorted(strata))}) without framing context")
        if has_red:
            reasons.append("contains collision_flagged sense without disambiguating neighbor")
    return bool(reasons), reasons


def _disambiguate_char(
    ch: str,
    text: str,
    pos: int,
    data: dict[str, Any],
    preferred_senses: set[str] | None = None,
) -> tuple[dict[str, Any], bool, str]:
    """Return (chosen_sense, resolved_by_rule, reason_note)."""
    glyph = data["glyphs"][ch]
    senses_by_id = data["senses_by_id"]
    cands = _sense_candidates(glyph)

    # Check immediate neighbors
    left, right = _clause_chars(text, pos)
    left2 = text[pos - 2] if pos >= 2 and text[pos - 2] not in CLAUSE_BREAKS else ""
    right2 = text[pos + 2] if pos + 2 < len(text) and text[pos + 2] not in CLAUSE_BREAKS else ""

    def choose(sid: str, note: str) -> tuple[dict[str, Any], bool, str] | None:
        s = _pick_by_id(senses_by_id, sid)
        if s is not None:
            return s, True, note
        return None

    # Targeted polyphonic & homograph rules matching atlas senses
    if ch == "闭":
        if left == "象" or right in {"集", "合", "包", "可"} or "闭集" in text[max(0, pos - 1):pos + 2]:
            hit = choose("闭@bì@H4", "Contextualized by 象/可/集 → mathematical closure (H4 pred).")
            if hit:
                return hit
        if right in {"而", "门", "关", "之", "塞"} or "无补" in text[pos:pos + 4]:
            hit = choose("闭@bì@H1", "Framed as cutting off flow/supply (闭而无补 / 闭门) → H1 intervention_op.")
            if hit:
                return hit

    if ch == "象":
        if right == "闭":
            hit = choose("象@xiàng@H4", "Before 闭 in 象闭 → mathematical image/representation (H4 carrier).")
            if hit:
                return hit

    if ch == "度":
        if left == "以" or right in {"之", "其", "彼"}:
            hit = choose("度@duó@H1", "Framed as verb after 以 or before 之 → duó (estimate/deliberate, obs_op).")
            if hit:
                return hit
        if right in {"以", "量", "衡", "支", "守"} or left in {"有", "无", "守", "其", "一", "尺"}:
            hit = choose("度@dù@H1", "Framed as measure/scale noun (度以...) → dù (scale, S1).")
            if hit:
                return hit

    if ch == "分":
        if left in {"其", "守", "安", "名", "本", "之"} or right in {"度", "定"}:
            hit = choose("分@fèn@H1", "After possessive 其 / 守 / 名 → fèn (allotment/role/quota, scale).")
            if hit:
                return hit
        if right in {"其", "异", "别", "析", "离", "之"} or left in {"相", "明", "欲"}:
            hit = choose("分@fēn@H1", "Before object 其/异/之 → fēn (partition/distinguish, step_op).")
            if hit:
                return hit

    if ch == "应":
        if right == "当" or right in {"须", "必"}:
            hit = choose("应@yīng@H2", "In 应当 → yīng (normative ought modal, S3 — 独 ⊭ boundary).")
            if hit:
                return hit
        if right in {"之", "变", "答", "验", "声"} or left in {"相", "感", "所", "回"}:
            hit = choose("应@yìng@H1", "Before 之 or as reaction → yìng (causal response, step_op).")
            if hit:
                return hit

    if ch == "当":
        if left == "应":
            hit = choose("当@dāng@H3", "In 应当 → dāng (normative ought modal, S3 — 独 ⊭ boundary).")
            if hit:
                return hit
        if right == "且" or text[pos:pos + 4] == "当且仅当":
            hit = choose("当@dāng@H4", "In 当且仅当 → dāng (IFF connective, S1).")
            if hit:
                return hit
        if left in {"不", "适", "恰", "妥"}:
            hit = choose("当@dàng@H2", "Evaluative predicate → dàng (appropriate/proper, S2).")
            if hit:
                return hit

    if ch == "藏":
        if left in {"于", "之", "宝", "府", "库", "其"}:
            hit = choose("藏@zàng@H1", "Object of preposition 于 or repository noun → zàng (storehouse/carrier).")
            if hit:
                return hit
        if right in {"于", "之", "迹", "隐", "诸", "匿"}:
            hit = choose("藏@cáng@H1", "Before 于/之/迹 → cáng (conceal/hide, obs_op).")
            if hit:
                return hit

    if ch == "缝":
        if right in NUMERALS or (right in {"补", "合", "缀"} and left not in NUMERALS):
            hit = choose("缝@féng@H1", "Before numeral/object → féng (stitch/glue, intervention_op).")
            if hit:
                return hit
        if left in NUMERALS or left in {"一", "五", "单", "其", "之"}:
            hit = choose("缝@fèng@H4", "Counted seam after numeral → fèng (seam/interface, carrier).")
            if hit:
                return hit

    if ch == "省":
        if left in {"自", "三", "反", "内"} or right in {"身", "察"}:
            hit = choose("省@xǐng@H1", "After 自/三/反 → xǐng (self-examine/reflect, obs_op).")
            if hit:
                return hit
        if right in {"约", "文", "略", "刑", "费", "减"}:
            hit = choose("省@shěng@H1", "Before 约/文/略 → shěng (reduce/abridge, intervention_op).")
            if hit:
                return hit

    if ch == "之":
        if right == "" or right in {"而", "则", "故", "于"}:
            hit = choose("之@zhī@H1#2", "Clause-final/pre-connective 之 → object pronoun (H1#2).")
            if hit:
                return hit
        if left in data["glyphs"]:
            lg_slots = {s.get("slot") for s in _sense_candidates(data["glyphs"][left])}
            if lg_slots & VERBAL_SLOTS and not (lg_slots & NOUN_SLOTS):
                hit = choose("之@zhī@H1#2", "Post-verbal 之 → object pronoun (H1#2).")
                if hit:
                    return hit
        hit = choose("之@zhī@H1#1", "Attributive/genitive 之 → field projection (H1#1).")
        if hit:
            return hit

    if ch == "而":
        if "不" in text[pos:pos + 3] or "无" in text[pos:pos + 3] or "异" in text[max(0, pos - 2):pos]:
            hit = choose("而@ér@H1#2", "Contrasting/negated clause after 而 → adversative (yet/but).")
            if hit:
                return hit
        hit = choose("而@ér@H1#1", "Sequential connective 而 → Seq-AND.")
        if hit:
            return hit

    if ch == "自":
        if right in data["glyphs"]:
            rg_slots = {s.get("slot") for s in _sense_candidates(data["glyphs"][right])}
            if rg_slots & VERBAL_SLOTS:
                hit = choose("自@zì@H1#1", "Before verb/obs_op → reflexive (自-X).")
                if hit:
                    return hit
        if left == "" or left in {"始", "来", "出"}:
            hit = choose("自@zì@H1#2", "Origin marker → from/since.")
            if hit:
                return hit

    if ch == "与":
        if right in {"政", "事", "之", "谋", "纠"} or left in {"参", "共", "不"}:
            hit = choose("与@yù@H1", "Participatory context → yù (participate/intervene).")
            if hit:
                return hit
        if left and right:
            hit = choose("与@yǔ@H1", "Coordinating context → yǔ (and/with).")
            if hit:
                return hit

    if ch == "读":
        if left == "可":
            hit = choose("读@dú@H4", "After 可 in 可读 → readout/readable (H4 obs_op).")
            if hit:
                return hit

    # Context hint from specimen preferred sense IDs (only if matching char)
    if preferred_senses:
        matches = [s for s in cands if s["id"] in preferred_senses]
        if matches:
            chosen = _rank_default_sense(matches)
            return chosen, True, "Matched specimen-annotated sense."

    # Context framing via adjacent particle/glyph slot
    if left in PARTICLES or right in PARTICLES:
        chosen = _rank_default_sense(cands)
        return chosen, False, f"Particle-framed default ({left or '^'}|{ch}|{right or '$'})."

    chosen = _rank_default_sense(cands)
    _ = (left2, right2)
    return chosen, False, "Default highest-priority mapped S1 sense."


def resolve_text(
    text: str,
    data: dict[str, Any],
    preferred_senses: set[str] | None = None,
) -> dict[str, Any]:
    """Deterministically segment, disambiguate, and audit a Classical Chinese text."""
    glyphs = data["glyphs"]
    senses_by_id = data["senses_by_id"]
    compounds_by_form = data["compounds_by_form"]
    max_comp_len = data["max_comp_len"]
    s2d_by_sense = data["s2d_by_sense"]
    dynamics_by_id = data["dynamics_by_id"]
    hazards_by_char = data["hazards_by_char"]

    tokens: list[dict[str, Any]] = []
    warnings: list[dict[str, Any]] = []
    triggered_dynamics: set[str] = set()
    triggered_anchors: set[str] = set()

    i = 0
    n = len(text)
    while i < n:
        ch = text[i]

        # 1. Quoted domain terms 「…」
        if ch == "「":
            close = text.find("」", i + 1)
            if close != -1:
                span = text[i:close + 1]
                tokens.append({
                    "kind": "DOMAIN_TERM",
                    "surface": span,
                    "start": i,
                    "end": close + 1,
                    "term": span[1:-1],
                    "note": "Preserved quoted domain noun outside classical operator resolution.",
                })
                i = close + 1
                continue

        # Whitespace / punctuation
        if ch.isspace() or PUNCT_RE.match(ch):
            tokens.append({
                "kind": "PUNCT",
                "surface": ch,
                "start": i,
                "end": i + 1,
            })
            i += 1
            continue

        # 2. Longest-match compound combinator
        matched_comp = None
        if max_comp_len >= 2:
            upper = min(max_comp_len, n - i)
            for length in range(upper, 1, -1):
                sub = text[i:i + length]
                if "「" in sub or "」" in sub:
                    continue
                if sub in compounds_by_form:
                    matched_comp = compounds_by_form[sub]
                    break
        if matched_comp is not None:
            parts = matched_comp.get("parts", [])
            dids = matched_comp.get("dynamic_ids", [])
            part_details = []
            for pid in parts:
                s = senses_by_id.get(pid)
                if s:
                    part_details.append({
                        "sense_id": pid,
                        "reading": s["reading"],
                        "era": s["era"],
                        "slot": s["slot"],
                        "stratum": s["stratum"],
                    })
            for did in dids:
                triggered_dynamics.add(did)
                d = dynamics_by_id.get(did)
                if d:
                    triggered_anchors.update(d.get("lean_anchors", []))
            form = matched_comp["form"]
            tokens.append({
                "kind": "COMPOUND",
                "surface": form,
                "start": i,
                "end": i + len(form),
                "compound_kind": matched_comp.get("kind"),
                "fit": matched_comp.get("fit"),
                "parts": parts,
                "part_details": part_details,
                "meaning": matched_comp.get("meaning", ""),
                "contrast_with": matched_comp.get("contrast_with"),
                "dynamic_ids": list(dids),
            })
            i += len(form)
            continue

        # Numerals
        if ch in NUMERALS:
            tokens.append({
                "kind": "NUMERAL",
                "surface": ch,
                "start": i,
                "end": i + 1,
                "note": "Numeral literal.",
            })
            i += 1
            continue

        # 3. Single-char atlas glyph disambiguation
        if ch in glyphs:
            sense, resolved_by_rule, note = _disambiguate_char(
                ch, text, i, data, preferred_senses=preferred_senses
            )
            hz = hazards_by_char.get(ch, [])
            is_ambig, ambig_reasons = _is_bare_ambiguous(ch, text, i, glyphs[ch], hz, resolved_by_rule)
            mappings = s2d_by_sense.get(sense["id"], [])
            dids = sorted({m["dynamic_id"] for m in mappings})
            for did in dids:
                triggered_dynamics.add(did)
                d = dynamics_by_id.get(did)
                if d:
                    triggered_anchors.update(d.get("lean_anchors", []))

            if is_ambig:
                cand_ids = [s["id"] for s in _sense_candidates(glyphs[ch])]
                warn = {
                    "code": "AMBIGUOUS_OPEN_LOCUS",
                    "status": "未",
                    "char": ch,
                    "start": i,
                    "end": i + 1,
                    "candidates": cand_ids,
                    "reasons": ambig_reasons,
                    "hazard_notes": [e.get("note", "") for e in hz[:3]],
                }
                warnings.append(warn)
                tokens.append({
                    "kind": "AMBIGUOUS_OPEN_LOCUS",
                    "surface": ch,
                    "start": i,
                    "end": i + 1,
                    "status": "未",
                    "sense_id": sense["id"],
                    "reading": sense["reading"],
                    "era": sense["era"],
                    "slot": sense["slot"],
                    "stratum": sense["stratum"],
                    "gloss": sense["gloss"],
                    "candidates": cand_ids,
                    "reasons": ambig_reasons,
                    "hazard_notes": [e.get("note", "") for e in hz[:3]],
                    "dynamic_ids": dids,
                    "note": "; ".join(ambig_reasons),
                })
            else:
                # Surface soft hazard alert if chosen sense is S3/U or collision_flagged
                hz_flag = (sense.get("stratum") in {"S3", "U"} or sense.get("status") == "collision_flagged")
                tokens.append({
                    "kind": "SENSE",
                    "surface": ch,
                    "start": i,
                    "end": i + 1,
                    "sense_id": sense["id"],
                    "reading": sense["reading"],
                    "era": sense["era"],
                    "slot": sense["slot"],
                    "stratum": sense["stratum"],
                    "sense_status": sense["status"],
                    "gloss": sense["gloss"],
                    "dynamic_ids": dids,
                    "hazard_flagged": hz_flag,
                    "note": note,
                })
                if hz_flag:
                    warnings.append({
                        "code": "STRATUM_OR_COLLISION_WATCH",
                        "status": "未" if sense.get("stratum") in {"S3", "U"} else "慎",
                        "char": ch,
                        "sense_id": sense["id"],
                        "stratum": sense["stratum"],
                        "note": f"Resolved to {sense['id']} ({sense['stratum']}/{sense['status']}): verify Four-Wall separation.",
                    })
            i += 1
            continue

        # Unknown / out-of-atlas character
        if CJK_CHAR_RE.match(ch):
            tokens.append({
                "kind": "UNMAPPED_CHAR",
                "surface": ch,
                "start": i,
                "end": i + 1,
                "note": "CJK character not currently in wen/atlas/glyphs/.",
            })
        else:
            tokens.append({
                "kind": "OTHER",
                "surface": ch,
                "start": i,
                "end": i + 1,
            })
        i += 1

    modules = {m for did in triggered_dynamics for m in dynamics_by_id.get(did, {}).get("modules", [])}
    return {
        "text": text,
        "tokens": tokens,
        "warnings": warnings,
        "ambiguous_count": sum(1 for t in tokens if t["kind"] == "AMBIGUOUS_OPEN_LOCUS"),
        "triggered_dynamics": sorted(triggered_dynamics),
        "triggered_lean_anchors": sorted(triggered_anchors),
        "module_caveats": {m: tags for m, tags in data.get("module_caveats", {}).items() if m in modules},
    }


def check_specimens(data: dict[str, Any]) -> dict[str, Any]:
    """Resolve every SPEC-* specimen in compounds.json and verify coverage & purity."""
    results: list[dict[str, Any]] = []
    ok = True
    for sp in data["specimens"]:
        preferred = set(sp.get("sense_ids", []))
        res = resolve_text(sp["text"], data, preferred_senses=preferred)
        resolved_sids: set[str] = set()
        unmapped: list[str] = []
        for t in res["tokens"]:
            if t["kind"] == "COMPOUND":
                resolved_sids.update(t.get("parts", []))
            elif t["kind"] in {"SENSE", "AMBIGUOUS_OPEN_LOCUS"}:
                resolved_sids.add(t["sense_id"])
            elif t["kind"] == "UNMAPPED_CHAR":
                unmapped.append(t["surface"])

        sp_ok = (len(unmapped) == 0 and res["ambiguous_count"] == 0)
        if not sp_ok:
            ok = False
        results.append({
            "id": sp["id"],
            "title": sp["title"],
            "text": sp["text"],
            "ok": sp_ok,
            "unmapped_chars": unmapped,
            "ambiguous_count": res["ambiguous_count"],
            "token_count": len([t for t in res["tokens"] if t["kind"] != "PUNCT"]),
            "triggered_dynamics": res["triggered_dynamics"],
            "expected_dynamics": sorted(sp.get("dynamic_ids", [])),
            "resolved_senses_count": len(resolved_sids),
            "lean_anchors_count": len(res["triggered_lean_anchors"]),
        })
    return {
        "ok": ok,
        "total": len(results),
        "passed": sum(1 for r in results if r["ok"]),
        "specimens": results,
    }


def check_laws(data: dict[str, Any]) -> dict[str, Any]:
    """Resolve every L3 law's text and slots.{premises,mechanism,conclusion} strictly.

    Calls resolve_text WITHOUT preferred_senses so no hazard guard or
    AMBIGUOUS_OPEN_LOCUS rule is weakened or bypassed by law annotations.
    """
    results: list[dict[str, Any]] = []
    ok = True
    for lw in data.get("laws", []):
        slots = lw.get("slots") if isinstance(lw.get("slots"), dict) else {}
        field_specs = (
            ("text", lw.get("text", "")),
            ("slots.premises", slots.get("premises", "")),
            ("slots.mechanism", slots.get("mechanism", "")),
            ("slots.conclusion", slots.get("conclusion", "")),
        )
        field_results: dict[str, dict[str, Any]] = {}
        unmapped_all: list[str] = []
        ambig_total = 0
        law_ok = True
        for fname, ftext in field_specs:
            if not isinstance(ftext, str) or not ftext.strip():
                law_ok = False
                field_results[fname] = {
                    "ok": False,
                    "unmapped_chars": [],
                    "ambiguous_count": 0,
                    "token_count": 0,
                    "error": "empty or non-string field",
                }
                continue
            res = resolve_text(ftext, data)
            unmapped = [t["surface"] for t in res["tokens"] if t["kind"] == "UNMAPPED_CHAR"]
            ambig = res["ambiguous_count"]
            f_ok = (len(unmapped) == 0 and ambig == 0)
            if not f_ok:
                law_ok = False
            unmapped_all.extend(unmapped)
            ambig_total += ambig
            field_results[fname] = {
                "ok": f_ok,
                "unmapped_chars": unmapped,
                "ambiguous_count": ambig,
                "token_count": len([t for t in res["tokens"] if t["kind"] != "PUNCT"]),
                "triggered_dynamics": res["triggered_dynamics"],
            }
        if not law_ok:
            ok = False
        results.append({
            "id": lw.get("id", "?"),
            "dynamic_id": lw.get("dynamic_id", "?"),
            "kind": lw.get("kind", "?"),
            "title": lw.get("title", ""),
            "ok": law_ok,
            "unmapped_chars": unmapped_all,
            "ambiguous_count": ambig_total,
            "fields": field_results,
        })
    return {
        "ok": ok,
        "total": len(results),
        "passed": sum(1 for r in results if r["ok"]),
        "laws": results,
    }


def _format_resolution(res: dict[str, Any]) -> str:
    lines = [f"Text: {res['text']}"]
    for t in res["tokens"]:
        k = t["kind"]
        if k == "PUNCT":
            continue
        if k == "DOMAIN_TERM":
            lines.append(f"  [DOMAIN_TERM] {t['surface']} — {t['note']}")
        elif k == "COMPOUND":
            fit = f" fit={t['fit']}" if t.get("fit") else ""
            lines.append(
                f"  [COMPOUND:{t['compound_kind']}{fit}] {t['surface']} "
                f"parts={t['parts']} dyn={t['dynamic_ids']} — {t['meaning']}"
            )
        elif k == "AMBIGUOUS_OPEN_LOCUS":
            lines.append(
                f"  [AMBIGUOUS_OPEN_LOCUS:未] {t['surface']} candidates={t['candidates']} "
                f"— {t['note']}"
            )
        elif k == "SENSE":
            flag = " [WATCH]" if t.get("hazard_flagged") else ""
            lines.append(
                f"  [{t['sense_id']}]{flag} {t['reading']} {t['era']}/{t['stratum']}/{t['slot']} "
                f"dyn={t['dynamic_ids']} — {t['note']}"
            )
        elif k == "NUMERAL":
            lines.append(f"  [NUMERAL] {t['surface']}")
        elif k == "UNMAPPED_CHAR":
            lines.append(f"  [UNMAPPED_CHAR] {t['surface']}")
    if res["warnings"]:
        lines.append(f"Warnings ({len(res['warnings'])}):")
        for w in res["warnings"]:
            lines.append(f"  - [{w['code']}] {w['char']}: {w.get('note') or '; '.join(w.get('reasons', []))}")
    lines.append(f"Triggered dynamics ({len(res['triggered_dynamics'])}): {res['triggered_dynamics']}")
    lines.append(f"Triggered Lean anchors ({len(res['triggered_lean_anchors'])})")
    for mod, tags in res["module_caveats"].items():
        lines.append(f"  {mod} [{', '.join(tags)}]")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="resolve_wen", description="Deterministic Classical Chinese resolver for wen/atlas/")
    parser.add_argument("--root", type=Path, default=default_atlas_root(), help="Path to wen/atlas/")
    parser.add_argument("--include-shards", action="store_true", help="Also load laws_shard_*.json")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--text", help="Classical Chinese text to resolve")
    group.add_argument("--check-specimens", action="store_true", help="Resolve and verify all SPEC-* specimens")
    group.add_argument("--check-laws", action="store_true", help="Resolve and verify all L3 law text and slot fields")
    parser.add_argument("--json", action="store_true", help="Output JSON")
    args = parser.parse_args(argv)

    atlas_root = args.root.resolve()
    data = load_resolver_data(atlas_root, include_shards=args.include_shards)

    if args.check_laws:
        chk = check_laws(data)
        if args.json:
            print(json.dumps(chk, ensure_ascii=False, indent=2))
        else:
            status = "PASS" if chk["ok"] else "FAIL"
            print(f"resolve_wen check-laws: {status} | {chk['passed']}/{chk['total']} laws clean")
            for lw in chk["laws"]:
                mark = "OK" if lw["ok"] else "FAIL"
                print(
                    f"  [{mark}] {lw['id']} ({lw['dynamic_id']}, {lw['kind']}) {lw['title']} "
                    f"unmapped={lw['unmapped_chars']} ambig={lw['ambiguous_count']}"
                )
        return 0 if chk["ok"] else 1

    if args.check_specimens:
        chk = check_specimens(data)
        if args.json:
            print(json.dumps(chk, ensure_ascii=False, indent=2))
        else:
            status = "PASS" if chk["ok"] else "FAIL"
            print(f"resolve_wen check-specimens: {status} | {chk['passed']}/{chk['total']} specimens clean")
            for sp in chk["specimens"]:
                mark = "OK" if sp["ok"] else "FAIL"
                print(
                    f"  [{mark}] {sp['id']} {sp['title']} "
                    f"tokens={sp['token_count']} senses={sp['resolved_senses_count']} "
                    f"dyn={len(sp['triggered_dynamics'])} unmapped={sp['unmapped_chars']} "
                    f"ambig={sp['ambiguous_count']}"
                )
        return 0 if chk["ok"] else 1

    res = resolve_text(args.text, data)
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(_format_resolution(res))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
