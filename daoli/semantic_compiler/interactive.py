"""Stratum-safe interactive overlay lexicon & Wen materialization for Op 15.

Pure Python 3.11+ standard library; safe under ``python3 -B -O`` (zero
``assert`` statements, zero ``float`` literals).

Design invariants:
- Default stratum for interactive overlays is ``"S2"`` (finite empirical
  register) — never silently promoted to ``"S1"``.
- ``"S3"`` and ``"U"`` entries are Firewall-2 locked: non-empty ``lean_anchors``
  are rejected immediately with ``FirewallError("E-FW2-SMUGGLE", ...)``, and an
  explicit FW2 ``offer_tag`` (default ``"fw2:<glyph>"``) is always attached on
  the wire.
- ``materialize_overlay_to_wen(entries)`` emits canonical stratum-safe Wen
  prelude definitions (``[S2 CARRIER] X者，物也。`` etc.) that round-trip cleanly
  through Op 15 without collapsing strata or bypassing Firewall 2.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from daoli.canonical_lexicon import (
    CANONICAL_LEX_ENTRIES,
    CHANG_SPLIT_TAGS,
    DANG_SPLIT_TAGS,
    NORMATIVE_MARKERS,
)

from .algebra import FirewallError, Stratum
from .parser import ParseResult, compile_chinese_sentence

VALID_STRATA: frozenset[str] = frozenset({"S1", "S2", "S3", "U"})
_STRATUM_RANK: dict[str, int] = {"S1": 1, "S2": 2, "S3": 3, "U": 4}


def _build_static_fw2_floors() -> dict[str, str]:
    floors: dict[str, str] = {"生生": "S3"}
    for entry in CANONICAL_LEX_ENTRIES:
        st = entry.stratum.value if isinstance(entry.stratum, Stratum) else str(entry.stratum)
        if st in ("S3", "U"):
            floors[entry.glyph] = st
    for marker in NORMATIVE_MARKERS:
        prev = floors.get(marker)
        if prev is None or _STRATUM_RANK["S3"] > _STRATUM_RANK[prev]:
            floors[marker] = "S3"
    for tag, spec in DANG_SPLIT_TAGS.items():
        st = str(spec.get("stratum", ""))
        if st in ("S3", "U"):
            floors[f"当@{tag}"] = st
    for tag, spec in CHANG_SPLIT_TAGS.items():
        st = str(spec.get("stratum", ""))
        if st in ("S3", "U"):
            floors[f"常@{tag}"] = st
    return floors


_STATIC_FW2_FLOORS: dict[str, str] = _build_static_fw2_floors()
VALID_PROVENANCES: frozenset[str] = frozenset({"interactive_overlay", "wen_definition"})
VALID_CATEGORIES: frozenset[str] = frozenset({
    "CARRIER",
    "PRED",
    "PREDICATE",
    "VERB_ACTION",
    "VERB",
    "DO_INTERVENE",
    "OBSERVE",
    "PROPERTY",
    "ADJ",
    "QUOTIENT",
    "QUOTIENT_REL",
    "FW2_OFFER",
    "MODAL_DEONTIC",
    "ADVERB",
    "ADV_DEGREE",
    "ASPECT_TIME",
    "PARTICLE_COMP",
    "UNMAPPED_YET",
})

_CATEGORY_CANONICAL: dict[str, str] = {
    "PREDICATE": "PRED",
    "VERB": "VERB_ACTION",
    "ADJ": "PROPERTY",
    "QUOTIENT_REL": "QUOTIENT",
    "MODAL_DEONTIC": "FW2_OFFER",
}

_WEN_RHS_BY_CATEGORY: dict[str, str] = {
    "CARRIER": "物",
    "PRED": "同",
    "VERB_ACTION": "行",
    "DO_INTERVENE": "控",
    "OBSERVE": "观",
    "PROPERTY": "实",
    "QUOTIENT": "概",
    "FW2_OFFER": "愿",
    "ADVERB": "尚",
    "ADV_DEGREE": "尚",
    "ASPECT_TIME": "时",
    "PARTICLE_COMP": "同",
    "UNMAPPED_YET": "物",
}


def _reject_floats(value: Any, path: str = "overlay") -> None:
    if isinstance(value, float):
        raise ValueError(f"Float values are forbidden in {path}")
    if isinstance(value, Mapping):
        for k, v in value.items():
            _reject_floats(v, f"{path}.{k}")
    elif isinstance(value, (list, tuple)):
        for idx, item in enumerate(value):
            _reject_floats(item, f"{path}[{idx}]")


def _normalize_stratum(raw: str | Stratum) -> str:
    if isinstance(raw, Stratum):
        return raw.value
    if not isinstance(raw, str):
        raise ValueError(f"Invalid stratum type: {type(raw).__name__}")
    val = raw.strip()
    if val not in VALID_STRATA:
        raise ValueError(f"Invalid stratum {raw!r}; expected one of S1, S2, S3, U")
    return val


def _normalize_category(raw: str) -> str:
    if not isinstance(raw, str):
        raise ValueError(f"Invalid category type: {type(raw).__name__}")
    val = raw.strip().upper()
    if val not in VALID_CATEGORIES:
        raise ValueError(f"Invalid overlay category {raw!r}")
    return _CATEGORY_CANONICAL.get(val, val)


@dataclass(frozen=True, slots=True)
class OverlayEntry:
    """One stratum-safe dynamic lexical overlay entry for Op 15."""

    glyph: str
    category: str = "CARRIER"
    stratum: str = "S2"
    offer_tag: str | None = None
    sense_tag: str | None = None
    triggers_projected: bool = False
    provenance: str = "interactive_overlay"
    role_frame: Any = None
    lean_anchors: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.glyph, str) or not self.glyph.strip():
            raise ValueError("OverlayEntry.glyph must be a non-empty string")
        glyph_clean = self.glyph.strip()
        cat_clean = _normalize_category(self.category)
        stratum_clean = _normalize_stratum(self.stratum)

        static_floor = _STATIC_FW2_FLOORS.get(glyph_clean)
        if static_floor is not None and _STRATUM_RANK[stratum_clean] < _STRATUM_RANK[static_floor]:
            raise ValueError(
                f"E-FW2-SMUGGLE: cannot downgrade statically {static_floor} glyph `{glyph_clean}` to stratum `{stratum_clean}`"
            )

        if not isinstance(self.provenance, str) or self.provenance not in VALID_PROVENANCES:
            raise ValueError(
                f"Invalid provenance {self.provenance!r}; expected 'interactive_overlay' or 'wen_definition'"
            )
        if not isinstance(self.triggers_projected, bool):
            raise TypeError("OverlayEntry.triggers_projected must be a bool")

        if isinstance(self.lean_anchors, str):
            anchors_tuple = (self.lean_anchors,) if self.lean_anchors.strip() else ()
        else:
            anchors_tuple = tuple(str(a) for a in self.lean_anchors if str(a).strip())

        if stratum_clean in ("S3", "U") and anchors_tuple:
            raise FirewallError(
                "E-FW2-SMUGGLE",
                f"Stratum {stratum_clean} overlay entry `{glyph_clean}` cannot declare lean_anchors",
            )

        if self.offer_tag is not None:
            if not isinstance(self.offer_tag, str):
                raise TypeError("OverlayEntry.offer_tag must be str or None")
            offer_clean: str | None = self.offer_tag.strip() or None
        else:
            offer_clean = None

        if self.sense_tag is not None:
            if not isinstance(self.sense_tag, str):
                raise TypeError("OverlayEntry.sense_tag must be str or None")
            sense_clean: str | None = self.sense_tag.strip() or None
        else:
            sense_clean = None

        if self.role_frame is not None:
            _reject_floats(self.role_frame, "role_frame")

        object.__setattr__(self, "glyph", glyph_clean)
        object.__setattr__(self, "category", cat_clean)
        object.__setattr__(self, "stratum", stratum_clean)
        object.__setattr__(self, "offer_tag", offer_clean)
        object.__setattr__(self, "sense_tag", sense_clean)
        object.__setattr__(self, "lean_anchors", anchors_tuple)


def _coerce_entries(entries: Iterable[OverlayEntry]) -> tuple[OverlayEntry, ...]:
    out: list[OverlayEntry] = []
    for item in entries:
        if not isinstance(item, OverlayEntry):
            raise TypeError(f"Expected OverlayEntry, got {type(item).__name__}")
        out.append(item)
    return tuple(out)


def overlay_to_wire_dict(entries: Iterable[OverlayEntry]) -> dict[str, Any]:
    """Serialize `OverlayEntry` items into an Op 15 `lexicon_overlay` dict."""
    coerced = _coerce_entries(entries)
    custom_entries: list[dict[str, Any]] = []
    for entry in coerced:
        wire_item: dict[str, Any] = {
            "glyph": entry.glyph,
            "category": entry.category,
            "stratum": entry.stratum,
            "triggers_projected": entry.triggers_projected,
            "provenance": entry.provenance,
        }
        if entry.stratum in ("S3", "U"):
            wire_item["offer_tag"] = entry.offer_tag or f"fw2:{entry.glyph}"
        elif entry.offer_tag is not None:
            wire_item["offer_tag"] = entry.offer_tag
        if entry.sense_tag is not None:
            wire_item["sense_tag"] = entry.sense_tag
        if entry.role_frame is not None:
            wire_item["role_frame"] = entry.role_frame
        custom_entries.append(wire_item)
    return {"custom_entries": custom_entries}


def apply_overlay(
    text: str,
    entries: Sequence[OverlayEntry] | Iterable[OverlayEntry],
    *,
    disambiguation_pin: str | None = None,
    context_school: str | None = None,
) -> ParseResult:
    """Compile `text` through Op 15 with the given stratum-safe overlay entries."""
    wire_overlay = overlay_to_wire_dict(entries)
    return compile_chinese_sentence(
        text,
        context_school=context_school,
        disambiguation_pin=disambiguation_pin,
        lexicon_overlay=wire_overlay,
    )


def materialize_overlay_to_wen(entries: Iterable[OverlayEntry]) -> str:
    """Materialize `OverlayEntry` items into canonical stratum-safe Wen prelude lines.

    Each line has the form ``[<stratum> <category> ...] <glyph>者，<rhs>也。``
    and round-trips cleanly through Op 15 without collapsing epistemic strata.
    """
    coerced = _coerce_entries(entries)
    lines: list[str] = []
    for entry in coerced:
        tags: list[str] = [entry.stratum, entry.category]
        if entry.stratum in ("S3", "U"):
            eff_offer = entry.offer_tag or f"fw2:{entry.glyph}"
            tags.append(f"offer={eff_offer}")
        elif entry.offer_tag is not None:
            tags.append(f"offer={entry.offer_tag}")
        if entry.triggers_projected:
            tags.append("projected")
        if entry.sense_tag is not None:
            tags.append(f"sense={entry.sense_tag}")

        if entry.stratum == "S3":
            rhs = "愿"
        else:
            rhs = _WEN_RHS_BY_CATEGORY.get(entry.category, "物")
        header = " ".join(tags)
        lines.append(f"[{header}] {entry.glyph}者，{rhs}也。")
    return "\n".join(lines)


def parse_wen_prelude_line(sentence: str) -> OverlayEntry | None:
    """Parse a single canonical Wen prelude line emitted by `materialize_overlay_to_wen`."""
    stripped = sentence.strip().rstrip("。；;！!？?")
    if not stripped.startswith("[") or "]" not in stripped:
        return None
    header_raw, body_raw = stripped[1:].split("]", 1)
    body = body_raw.strip()
    if not (body.endswith("也") or body.endswith("矣")):
        return None
    if "者，" in body:
        lhs_raw, _ = body.split("者，", 1)
    elif "者," in body:
        lhs_raw, _ = body.split("者,", 1)
    else:
        return None
    glyph = lhs_raw.strip()
    if not glyph or len(glyph) > 6:
        return None

    tokens = header_raw.strip().split()
    if not tokens:
        return None
    first = tokens[0]
    if ":" in first:
        first_parts = first.split(":", 2)
        stratum_tok = first_parts[0]
        if len(first_parts) >= 2 and first_parts[1]:
            if first_parts[1].upper() not in VALID_CATEGORIES:
                return None
            cat_tok = first_parts[1].upper()
        else:
            cat_tok = "CARRIER"
        tail_tok = first_parts[2] if len(first_parts) == 3 else ""
    else:
        stratum_tok = first
        cat_tok = "CARRIER"
        tail_tok = ""

    if stratum_tok not in VALID_STRATA:
        return None

    offer_tag: str | None = None
    sense_tag: str | None = None
    triggers_projected = False
    if tail_tok:
        if tail_tok.lower() == "projected":
            triggers_projected = True
        else:
            offer_tag = tail_tok

    for tok in tokens[1:]:
        if tok.startswith("offer="):
            val = tok[len("offer="):].strip()
            if val:
                offer_tag = val
        elif tok.startswith("sense="):
            val = tok[len("sense="):].strip()
            if val:
                sense_tag = val
        elif tok.lower() == "projected":
            triggers_projected = True
        elif tok.upper() in VALID_CATEGORIES:
            cat_tok = tok.upper()
        else:
            return None

    return OverlayEntry(
        glyph=glyph,
        category=cat_tok,
        stratum=stratum_tok,
        offer_tag=offer_tag,
        sense_tag=sense_tag,
        triggers_projected=triggers_projected,
        provenance="wen_definition",
    )


__all__ = [
    "OverlayEntry",
    "VALID_CATEGORIES",
    "VALID_PROVENANCES",
    "VALID_STRATA",
    "apply_overlay",
    "materialize_overlay_to_wen",
    "overlay_to_wire_dict",
    "parse_wen_prelude_line",
]
