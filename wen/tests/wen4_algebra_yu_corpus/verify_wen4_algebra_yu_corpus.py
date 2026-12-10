#!/usr/bin/env python3
"""Zero-dependency static verifier for the Wen 4.0 Combinator Algebra & Yu Lax Functor corpus.

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` (ZERO bare `assert`, ZERO floats,
ZERO host paths, ZERO Western brackets/ASCII in `.wen4`, exact `08 <-> 10` α-bijection check).
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

FORBIDDEN_WESTERN = (
    "(", ")", "[", "]", "{", "}", "->", "=>", ":", ";", "@", ".{", "——",
    "（", "）", "〔", "〕", "∀", "∃", "⟨", "⟩", "∧", "∨", "↔", "~",
)
BANNED_RETIRED_EXACT = ("称", "迭", "略", "谬", "并证", "本身")
ASCII_ALNUM_RE = re.compile(r"[A-Za-z0-9]")
FORBIDDEN_PATH_SNIPPETS = ("/" + "Users" + "/", "/" + "home" + "/", "C:" + "\\")
BIT_GOLF_TOKENS = ("W4TR", "2 B/glyph", "178,251", "178251", "bit[12]", "bit[13]", "u16")
STORY_ROOTS_08 = ("火", "焰", "情", "心", "炽", "质量", "灰烬")

EXPECTED_SCENARIO_MARKERS: dict[str, tuple[str, ...]] = {
    "01_comb_suo_zhe_adjoint.wen4": ("所见", "主君所见", "守界者", "同蕴者"),
    "02_comb_causative_shi_ling.wen4": ("使", "令", "绝其粮道"),
    "03_comb_yi_yu_mediator.wen4": ("以杯盛水", "细化", "于"),
    "04_comb_focus_ellipsis_and_tie.wen4": ("其之储", "凡甲器、乙器属器", "施核储"),
    "05_comb_inversions.wen4": ("玉简所察", "唯玉简是察", "玉简，观者察之", "以玉杯盛清水"),
    "06_yu_scientific_continuum.wen4": ("立喻曰", "契", "裂", "量容", "喻逾其界"),
    "07_yu_cross_discipline_commons_rl.wen4": ("立喻曰", "契", "裂", "量容", "施喻", "喻逾其界"),
    "08_yu_poetic_emotion_flame.wen4": ("立喻曰", "契", "裂", "量容", "情火喻", "喻逾其界"),
    "09_yu_composition_monotone.wen4": ("立喻曰", "初喻", "次喻", "合喻", "量容", "喻逾其界"),
    "10_yu_alpha_isomorph.wen4": ("立喻曰", "契", "裂", "量容", "甲乙喻", "喻逾其界"),
}


class AlgebraYuCorpusError(RuntimeError):
    """Raised when any Wen 4.0 combinator algebra / `喻` corpus invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AlgebraYuCorpusError(msg)


def _apply_longest_match_bijection(text: str, mapping: dict[str, str]) -> str:
    keys_sorted = sorted(mapping.keys(), key=len, reverse=True)
    pattern = re.compile("|".join(re.escape(k) for k in keys_sorted))
    return pattern.sub(lambda m: mapping[m.group(0)], text)


def main() -> int:
    corpus_dir = Path(__file__).resolve().parent
    spec_dir = corpus_dir.parent.parent / "spec"

    canon = json.loads((spec_dir / "wen4_canon_05.json").read_text(encoding="utf-8"))
    grammar = json.loads((spec_dir / "wen4_grammar_v1.json").read_text(encoding="utf-8"))

    self_src = Path(__file__).resolve().read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in self_src, f"Host path {bad!r} leaked in verifier script")

    manifest_raw = (corpus_dir / "corpus_manifest.json").read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in manifest_raw, f"Host path {bad!r} leaked in corpus_manifest.json")
    for tok in BIT_GOLF_TOKENS:
        require(tok not in manifest_raw, f"Deprecated bit-golf token {tok!r} in corpus_manifest.json")
    manifest = json.loads(manifest_raw)

    require(
        manifest.get("canon_version") == canon.get("canon_version") == "05-wen4-first-principles",
        "canon_version mismatch between corpus_manifest.json and wen4_canon_05.json",
    )
    require(
        manifest.get("grammar_version") == grammar.get("grammar_version") == "wen4_grammar_v1",
        "grammar_version mismatch between corpus_manifest.json and wen4_grammar_v1.json",
    )

    entries = manifest.get("corpus")
    require(isinstance(entries, list) and len(entries) == 10, f"Expected 10 manifest entries, got {len(entries) if isinstance(entries, list) else None}")

    actual_files = sorted(p.name for p in corpus_dir.glob("*.wen4"))
    manifest_files = sorted(e["file"] for e in entries)
    expected_files = sorted(EXPECTED_SCENARIO_MARKERS.keys())
    require(actual_files == manifest_files, f"Disk vs manifest mismatch: {actual_files} != {manifest_files}")
    require(actual_files == expected_files, f"Unexpected corpus file set: {actual_files} != {expected_files}")

    allowed_punct = set(grammar["allowed_punctuation"])
    total_chars = 0
    total_lines = 0
    xihua_count = 0
    texts_by_file: dict[str, str] = {}

    for entry in entries:
        fname = entry["file"]
        text = (corpus_dir / fname).read_text(encoding="utf-8")
        require(text.strip() != "", f"Empty corpus file: {fname}")
        texts_by_file[fname] = text
        total_chars += len(text)
        total_lines += len(text.splitlines())

        for bad in FORBIDDEN_PATH_SNIPPETS:
            require(bad not in text, f"Host path {bad!r} leaked in {fname}")
        for tok in FORBIDDEN_WESTERN:
            require(tok not in text, f"Forbidden Western/bracket token {tok!r} in {fname}")
        m_ascii = ASCII_ALNUM_RE.search(text)
        if m_ascii is not None:
            raise AlgebraYuCorpusError(f"Forbidden ASCII char {m_ascii.group(0)!r} in {fname}")
        for ch in text:
            if ch.isspace() or ("\u4e00" <= ch <= "\u9fff"):
                continue
            require(ch in allowed_punct, f"Non-whitelisted char {ch!r} in {fname}")
        for ret in BANNED_RETIRED_EXACT:
            require(ret not in text, f"Retired/banned token {ret!r} in {fname}")

        stripped_xihua = text.replace("细化", "")
        xihua_count += (len(text) - len(stripped_xihua)) // 2
        require("化" not in stripped_xihua, f"Standalone retired glyph '化' outside '细化' in {fname}")

        require("曰" in text, f"Missing explicit symbol introducer '曰' in {fname}")
        require("之" in text, f"Missing explicit field projection '之' in {fname}")

        if "证：" in text:
            require(text.count("证：") == text.count("毕。"), f"Unbalanced '证：'/'毕。' in {fname}")
            require(text.count("先证") == text.count("小毕"), f"Unbalanced '先证'/'小毕' in {fname}")
        if "立运曰" in text:
            require("乃止。" in text, f"Unclosed '立运曰' without '乃止。' in {fname}")

        for marker in EXPECTED_SCENARIO_MARKERS[fname]:
            require(marker in text, f"Missing required scenario marker {marker!r} in {fname}")

    # Verify exact 08 <-> 10 zero-story-word α-bijection isomorphism
    entry_10 = next((e for e in entries if e["id"] == "AY10"), None)
    require(entry_10 is not None, "Missing AY10 entry in corpus_manifest.json")
    alpha_map = entry_10.get("alpha_bijection_from_08")
    require(isinstance(alpha_map, dict) and len(alpha_map) >= 10, "Missing/incomplete alpha_bijection_from_08")
    keys = list(alpha_map.keys())
    vals = list(alpha_map.values())
    require(len(set(keys)) == len(keys), "alpha_bijection_from_08 keys not distinct")
    require(len(set(vals)) == len(vals), "alpha_bijection_from_08 values not distinct (not injective!)")
    require(not (set(keys) & set(vals)), "alpha_bijection_from_08 keys and values must be disjoint")

    text_08 = texts_by_file["08_yu_poetic_emotion_flame.wen4"]
    text_10 = texts_by_file["10_yu_alpha_isomorph.wen4"]

    for key in keys:
        require(key in text_08, f"Bijection key {key!r} unused in 08_yu_poetic_emotion_flame.wen4")
        require(key not in text_10, f"Story identifier {key!r} leaked into 10_yu_alpha_isomorph.wen4")
    for story_root in STORY_ROOTS_08:
        require(story_root not in text_10, f"Story glyph {story_root!r} leaked into 10_yu_alpha_isomorph.wen4")

    mapped_08 = _apply_longest_match_bijection(text_08, alpha_map)
    require(
        mapped_08 == text_10,
        "Exact α-bijection failed: apply(08_yu_poetic_emotion_flame.wen4, alpha_bijection_from_08) != 10_yu_alpha_isomorph.wen4",
    )
    inv_map = {v: k for k, v in alpha_map.items()}
    unmapped_10 = _apply_longest_match_bijection(text_10, inv_map)
    require(
        unmapped_10 == text_08,
        "Inverse α-bijection failed: apply(10_yu_alpha_isomorph.wen4, inv) != 08_yu_poetic_emotion_flame.wen4",
    )

    print(
        "[PASS] verify_wen4_algebra_yu_corpus.py | "
        f"files={len(entries)} (5 combinator + 4 yu regimes/comp + 1 alpha-isomorph) | "
        f"lines={total_lines} chars={total_chars} | "
        "0 Western/bracket/ASCII | 0 host paths | "
        f"0 retired tokens (DECL-05 '细化'={xihua_count}) | "
        f"08<->10 exact bijection ({len(alpha_map)} symbols, 0 story words) PASS"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AlgebraYuCorpusError as exc:
        print(f"[FAIL] verify_wen4_algebra_yu_corpus.py: {exc}", file=sys.stderr)
        sys.exit(1)
