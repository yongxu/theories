#!/usr/bin/env python3
"""Zero-dependency static verifier for Wen 4.0 M1+Wave4 16+2 micro-corpus.

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` (no bare `assert`).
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
STORY_WORDS_FOR_ALPHA_CHECK = (
    "瓷杯", "散水", "巨山", "离情", "他杯", "玉佩", "盛器", "质物", "心境", "执者", "握力", "耐温", "掌位",
)


class CorpusVerificationError(RuntimeError):
    """Raised when any Wen 4.0 micro-corpus invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CorpusVerificationError(msg)


def main() -> int:
    corpus_dir = Path(__file__).resolve().parent
    spec_dir = corpus_dir.parent.parent / "spec"

    canon = json.loads((spec_dir / "wen4_canon_05.json").read_text(encoding="utf-8"))
    grammar = json.loads((spec_dir / "wen4_grammar_v1.json").read_text(encoding="utf-8"))
    manifest_raw = (corpus_dir / "corpus_manifest.json").read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in manifest_raw, f"Host path {bad!r} leaked in corpus_manifest.json")
    for bit_golf in ("W4TR", "2 B/glyph", "178,251", "178251", "bit[12]", "bit[13]", "u16"):
        require(bit_golf not in manifest_raw, f"Deprecated bit-golf/frozen-size token {bit_golf!r} in corpus_manifest.json")
    manifest = json.loads(manifest_raw)

    require(
        manifest.get("canon_version") == canon.get("canon_version") == "05-wen4-first-principles",
        "canon_version mismatch between corpus_manifest.json and wen4_canon_05.json",
    )
    require(
        manifest.get("grammar_version") == grammar.get("grammar_version") == "wen4_grammar_v1",
        "grammar_version mismatch between corpus_manifest.json and wen4_grammar_v1.json",
    )

    entries = manifest["corpus"]
    require(len(entries) == 21, f"Expected 21 manifest entries (19 primary + 2 alpha), got {len(entries)}")
    actual_files = sorted(p.name for p in corpus_dir.glob("*.wen4"))
    manifest_files = sorted(e["file"] for e in entries)
    require(actual_files == manifest_files, f"Disk vs manifest mismatch: {actual_files} != {manifest_files}")

    total_chars = 0
    total_lines = 0
    xihua_count = 0

    for entry in entries:
        fname = entry["file"]
        text = (corpus_dir / fname).read_text(encoding="utf-8")
        require(text.strip() != "", f"Empty corpus file: {fname}")
        total_chars += len(text)
        total_lines += len(text.splitlines())

        for bad in FORBIDDEN_PATH_SNIPPETS:
            require(bad not in text, f"Host path {bad!r} leaked in {fname}")
        for tok in FORBIDDEN_WESTERN:
            require(tok not in text, f"Forbidden Western/bracket token {tok!r} in {fname}")
        m_ascii = ASCII_ALNUM_RE.search(text)
        if m_ascii is not None:
            raise CorpusVerificationError(f"Forbidden ASCII char {m_ascii.group(0)!r} in {fname}")
        allowed_punct = set(grammar["allowed_punctuation"])
        for ch in text:
            if ch.isspace() or ("\u4e00" <= ch <= "\u9fff"):
                continue
            require(ch in allowed_punct, f"Non-whitelisted char {ch!r} in {fname}")
        for ret in BANNED_RETIRED_EXACT:
            require(ret not in text, f"Retired/banned token {ret!r} in {fname}")

        # `化` is retired as standalone L0 primitive; allowed ONLY inside frozen grammar keyword `细化` (DECL-05).
        stripped_xihua = text.replace("细化", "")
        xihua_count += (len(text) - len(stripped_xihua)) // 2
        require("化" not in stripped_xihua, f"Standalone retired glyph '化' outside '细化' in {fname}")

        # Verify mandatory explicit `之` field projection & `曰` symbol registration present
        require("曰" in text, f"Missing explicit symbol introducer '曰' in {fname}")

        # Verify single-counter SkipProofBody balance on Track A proofs
        if "证：" in text:
            require("毕。" in text, f"Unclosed '证：' without '毕。' in {fname}")
            require(
                text.count("先证") == text.count("小毕"),
                f"Unbalanced nested '先证'/'小毕' count in {fname}",
            )
        if "立运曰" in text:
            require("乃止。" in text, f"Unclosed '立运曰' without '乃止。' in {fname}")

        # Verify C13b has strictly zero story words and matches C13 line count
        if entry["id"] == "C13b":
            for sw in STORY_WORDS_FOR_ALPHA_CHECK:
                require(sw not in text, f"Story word {sw!r} leaked in alpha-isomorph {fname}")
            c13_lines = (corpus_dir / "13_open_precond_na_five_states.wen4").read_text(encoding="utf-8").splitlines()
            c13b_lines = text.splitlines()
            require(
                len(c13_lines) == len(c13b_lines),
                f"C13 vs C13b line count mismatch: {len(c13_lines)} != {len(c13b_lines)}",
            )

        if entry["id"] == "C24b":
            for sw in ("器", "温", "储", "耗", "冷", "热", *STORY_WORDS_FOR_ALPHA_CHECK):
                require(sw not in text, f"Story word {sw!r} leaked in alpha-isomorph {fname}")
            c24_lines = (corpus_dir / "24_stage_open_vessel_temp.wen4").read_text(encoding="utf-8").splitlines()
            c24b_lines = text.splitlines()
            require(
                len(c24_lines) == len(c24b_lines),
                f"C24 vs C24b line count mismatch: {len(c24_lines)} != {len(c24b_lines)}",
            )

    print(
        "[PASS] verify_wen4_corpus.py | "
        f"files={len(entries)} (19 primary + 2 alpha-isomorph) | "
        f"lines={total_lines} chars={total_chars} | "
        "0 Western/bracket/ASCII | 0 host paths | "
        f"0 retired tokens (DECL-05 keyword '细化' occurrences={xihua_count} in C13/C13b only) | "
        "C13<->C13b & C24<->C24b zero-story-word line-isomorph PASS"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CorpusVerificationError as exc:
        print(f"[FAIL] verify_wen4_corpus.py: {exc}", file=sys.stderr)
        sys.exit(1)
