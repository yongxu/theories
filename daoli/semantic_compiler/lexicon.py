"""Compositional Classical & Modern Chinese Lexicon for Seeing the Way (见道).

Pure Python 3.11+ stdlib (`-B -O`-safe: zero `assert`, zero `float`).
Inherits the single authoritative lexical spine from ``daoli.canonical_lexicon``
and materializes stratified, Erlangen-tagged, unfolding-mode-indexed ``LexEntry``
records for ``daoli.semantic_compiler``:
  - Structural & classical grammar particles (`之`, `以`, `于`, `自`, `至`, ...)
  - Classical & Daoli carriers, domains, properties, and actions with ``UnfoldingMode``
    and positional specialization support (`名动` / `意动` / `使动`)
  - Multi-school polysemous entries (`止`, `若`, `者`, `能`, `循`) with
    ``normalize_school_name`` reconciliation
  - Dual-face Firewall 2 guarded glyphs `当` (`当@即` / `当@今` / `当@应`) and
    `常` (`常@恒` / `常@频` / `常@纲`), plus 28 `F5_TEMPORAL_LEXICON` tokens and
    `CLASSICAL_REDUCTIONS_WALL3` (`否则 → 不·然·则`)
  - Rule 2 `unmapped_yet` preservation for `如` and any unseen Hanzi
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any

from daoli.canonical_lexicon import (
    CANONICAL_LEX_ENTRIES,
    CANONICAL_SCHOOLS,
    CAUSATIVE_CHANGE_VERBS,
    CHANG_SPLIT_TAGS,
    CHANG_THREE_WAY_SPLIT,
    CLASSICAL_REDUCTIONS_WALL3,
    DANG_SPLIT_TAGS,
    DANG_THREE_WAY_SPLIT,
    F5_TEMPORAL_LEXICON,
    GRADABLE_PUTATIVE_ADJS,
    IDIOM_DRIFT_CRITERIA,
    IDIOM_DRIFT_LEXICON,
    MULTI_FIBER_OPERATORS,
    MULTI_FIBER_OPERATOR_GLYPHS,
    PAIRED_POLES,
    POLYSEMOUS_GLYPHS,
    POSITIONAL_SHIFT_SPECS,
    ROLE_NOUNS,
    SCHOOL_ALIASES,
    UNFOLDING_MODE_SPECS,
    UNMAPPED_YET_FRAMES,
    UNMAPPED_YET_GLYPHS,
    CanonicalLexEntry,
    PositionalShiftMode,
    UnfoldingMode,
    detect_bare_homograph_leaks,
    get_multi_fiber_metadata,
    normalize_school_name,
    specialize_positional_unfolding,
)

from .algebra import Stratum


@dataclass(frozen=True, slots=True)
class LexEntry:
    """A compositional lexical entry stratified across S1/S2/S3/U."""

    glyph: str
    category: str
    fiber: str
    erlangen: str
    stratum: Stratum
    senses: tuple[dict[str, Any], ...]
    unfolding_mode: UnfoldingMode | None = None
    supported_shifts: tuple[PositionalShiftMode, ...] = (PositionalShiftMode.NONE,)


def _s(sense: str, gloss: str, **extra: Any) -> dict[str, Any]:
    out: dict[str, Any] = {"sense": sense, "gloss": gloss}
    out.update(extra)
    return out


def _coerce_stratum(val: Stratum | str) -> Stratum:
    return val if isinstance(val, Stratum) else Stratum(val)


def _entry_from_canonical(c: CanonicalLexEntry) -> LexEntry:
    return LexEntry(
        glyph=c.glyph,
        category=c.category,
        fiber=c.fiber,
        erlangen=c.erlangen,
        stratum=_coerce_stratum(c.stratum),
        senses=c.senses,
        unfolding_mode=c.unfolding_mode,
        supported_shifts=c.supported_shifts,
    )


LEXICON: dict[str, LexEntry] = {
    entry.glyph: _entry_from_canonical(entry)
    for entry in CANONICAL_LEX_ENTRIES
}

# Multi-character lexemes sorted longest-first for greedy forward segmentation.
# Intentionally excludes `XX` reduplications (`君君`, `生生`) and reflexive
# combinations (`自校`, `自守`) so compositional transformations see their parts.
MULTI_WORD_LEXEMES: tuple[str, ...] = tuple(
    sorted(
        (k for k in LEXICON if len(k) > 1),
        key=len,
        reverse=True,
    )
)


def _select_sense_entry(
    entry: LexEntry,
    school_key: str,
) -> LexEntry | None:
    raw_norm = school_key.strip().lower()
    canon_norm = normalize_school_name(school_key)
    candidates = (raw_norm,) if canon_norm == raw_norm else (raw_norm, canon_norm)

    if entry.glyph == "当":
        for key in candidates:
            if key in DANG_SPLIT_TAGS:
                spec = DANG_SPLIT_TAGS[key]
                return LexEntry(
                    glyph=f"当@{spec['school']}",
                    category=spec["category"],
                    fiber=spec["fiber"],
                    erlangen=spec["erlangen"],
                    stratum=_coerce_stratum(spec["stratum"]),
                    senses=(
                        {
                            "sense": spec["school"],
                            "gloss": spec["gloss"],
                            "replacement": spec["replacement"],
                        },
                    ),
                    unfolding_mode=entry.unfolding_mode,
                    supported_shifts=entry.supported_shifts,
                )

    if entry.glyph == "常":
        for key in candidates:
            if key in CHANG_SPLIT_TAGS:
                spec = CHANG_SPLIT_TAGS[key]
                return LexEntry(
                    glyph=f"常@{spec['school']}",
                    category=spec["category"],
                    fiber=spec["fiber"],
                    erlangen=spec["erlangen"],
                    stratum=_coerce_stratum(spec["stratum"]),
                    senses=(
                        {
                            "sense": spec["school"],
                            "gloss": spec["gloss"],
                            "replacement": spec["replacement"],
                            "time_atom": spec["time_atom"],
                        },
                    ),
                    unfolding_mode=UnfoldingMode.FEEDBACK_FIXPOINT,
                    supported_shifts=entry.supported_shifts,
                )

    for key in candidates:
        if not key or key == "neutral":
            continue
        for s in entry.senses:
            s_school = str(s.get("school", "")).lower()
            s_name = str(s.get("sense", "")).lower()
            s_tag = str(s.get("sense_tag", "")).lower()
            s_tag_suffix = s_tag.partition("@")[2] if "@" in s_tag else ""
            if key in (s_school, s_name, s_tag, s_tag_suffix):
                new_cat = str(s.get("category", entry.category))
                new_erl = str(s.get("erlangen", entry.erlangen))
                new_stratum = _coerce_stratum(s.get("stratum", entry.stratum))
                reordered = (s,) + tuple(other for other in entry.senses if other is not s)
                return replace(
                    entry,
                    category=new_cat,
                    erlangen=new_erl,
                    stratum=new_stratum,
                    senses=reordered,
                )
    return None


def lookup_lex(
    token: str,
    *,
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> LexEntry:
    """Look up `token` with optional `@sense`, `context_school`, and `custom_lexicon`.

    Per AGENTS.md Rule 2 (`依然未知`): unknown tokens and `如` are never discarded
    as deadwood; they resolve to an explicit `UNMAPPED_YET` entry.
    """
    if custom_lexicon and token in custom_lexicon:
        return custom_lexicon[token]

    # Explicit `@tag` annotation (e.g. `当@即`, `当@今`, `当@应`, `常@恒`, `止@mozi`)
    if "@" in token:
        base, _, tag = token.partition("@")
        base_entry: LexEntry | None = None
        if custom_lexicon and base in custom_lexicon:
            base_entry = custom_lexicon[base]
        elif base in LEXICON:
            base_entry = LEXICON[base]
        if base_entry is not None:
            selected = _select_sense_entry(base_entry, tag)
            if selected is not None:
                return selected

    entry = LEXICON.get(token)
    if entry is not None:
        if context_school:
            selected = _select_sense_entry(entry, context_school)
            if selected is not None:
                return selected
        return entry

    return LexEntry(
        glyph=token,
        category="UNMAPPED_YET",
        fiber="UnmappedYet",
        erlangen="UNMAPPED",
        stratum=Stratum.S1,
        senses=(_s("unmapped_yet", f"{token} 依然未知 (Rule 2)", status="依然未知"),),
        unfolding_mode=None,
        supported_shifts=(PositionalShiftMode.NONE,),
    )


def disambiguate_with_context(
    entry: LexEntry,
    *,
    context_text: str = "",
    context_school: str | None = None,
) -> tuple[LexEntry, dict[str, Any] | None]:
    """Disambiguate polysemous entry using `context_school` or hint glyphs in `context_text`.

    Returns `(resolved_entry, ambiguity_record_or_None)`.
    """
    raw_school = (context_school or "").strip().lower()
    if entry.glyph == "生":
        if "生生" in context_text or "向生" in context_text or raw_school == "shengsheng":
            selected = _select_sense_entry(entry, "shengsheng")
            if selected is not None:
                return selected, None
        return entry, None

    if entry.glyph not in POLYSEMOUS_GLYPHS:
        return entry, None

    if context_school:
        selected = _select_sense_entry(entry, context_school)
        if selected is not None:
            return selected, None

    if context_text:
        for s in entry.senses:
            hints = s.get("hint_glyphs", ())
            if any(h in context_text for h in hints):
                school = str(s.get("school", ""))
                selected = _select_sense_entry(entry, school) if school else None
                if selected is not None:
                    return selected, None

    # Ambiguity remains unresolved by context
    amb = {
        "glyph": entry.glyph,
        "selected": entry.senses[0].get("sense_tag", entry.senses[0].get("sense")),
        "candidates": [s.get("sense_tag", s.get("sense")) for s in entry.senses],
        "resolved_by": "default",
    }
    return entry, amb


__all__ = [
    "CANONICAL_SCHOOLS",
    "CAUSATIVE_CHANGE_VERBS",
    "CHANG_SPLIT_TAGS",
    "CHANG_THREE_WAY_SPLIT",
    "CLASSICAL_REDUCTIONS_WALL3",
    "DANG_SPLIT_TAGS",
    "DANG_THREE_WAY_SPLIT",
    "F5_TEMPORAL_LEXICON",
    "GRADABLE_PUTATIVE_ADJS",
    "IDIOM_DRIFT_CRITERIA",
    "IDIOM_DRIFT_LEXICON",
    "LEXICON",
    "LexEntry",
    "MULTI_FIBER_OPERATORS",
    "MULTI_FIBER_OPERATOR_GLYPHS",
    "MULTI_WORD_LEXEMES",
    "PAIRED_POLES",
    "POLYSEMOUS_GLYPHS",
    "POSITIONAL_SHIFT_SPECS",
    "PositionalShiftMode",
    "ROLE_NOUNS",
    "SCHOOL_ALIASES",
    "UNFOLDING_MODE_SPECS",
    "UNMAPPED_YET_FRAMES",
    "UNMAPPED_YET_GLYPHS",
    "UnfoldingMode",
    "detect_bare_homograph_leaks",
    "disambiguate_with_context",
    "get_multi_fiber_metadata",
    "lookup_lex",
    "normalize_school_name",
    "specialize_positional_unfolding",
]
