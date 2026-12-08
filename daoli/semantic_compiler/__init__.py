"""Unified True-Direction Full-Sentence Chinese Semantic Compiler & Live Situational Judgment Engine.

Package root exporting the unified API across:
- ``algebra``: Stratified semantic algebra (S1/S2/S3/U), Firewall 2 polarity
  verification, and real compositional reduction combinators.
- ``verb_schemas``: Open domain-neutral relational verb schemas (``GraphOp``
  primitives, ``VerbSchema``, immutable ``VerbRegistry``, and dynamic
  ``X者，Y也`` definition compiler).
- ``lexicon``: Open Chinese semantic lexicon with polysemous context disambiguation.
- ``parser``: Full-sentence Chinese parser without hardcoded template shells.
- ``situation``: Multi-domain situational state, ``UnfoldingState``, ``Coupling``, and bindings.
- ``evaluator``: Finite-window four-valued situational judgment & premise ablation.
- ``bridge_target_b``: Integration bridge to ``daoli.target_b``, ``Op 14`` correspondence, and ``tools/daoli.py``.
- ``bridge_zh_grammar``: One-way adapter from ``daoli.zh_grammar`` roles and ASTs.
- ``bridge_cgg``: ``SemExpr`` / ``VerbSchema`` / ``UnfoldingState`` lowering onto the
  ``daoli-cgg`` wire (ConstId 1..=23 combinators, Op 12/13/14, Firewall 2, and Rule 2).
- ``cli``: Subcommand handlers (``zh-compile``, ``zh-judge``, ``zh-target-b``, ``zh-verify-transition``) and exact JSON spec loader.

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O``.
"""

from __future__ import annotations

import importlib
import importlib.util
from types import ModuleType
from typing import Any

from ..canonical_lexicon import (
    PositionalShiftMode,
    UnfoldingMode,
    normalize_school_name,
)
from . import algebra, verb_schemas
from .algebra import *  # noqa: F401, F403
from .verb_schemas import *  # noqa: F401, F403

_CORE_SUBMODULES: tuple[str, ...] = (
    "algebra",
    "verb_schemas",
)
_PEER_SUBMODULES: tuple[str, ...] = (
    "lexicon",
    "refinement",
    "parser",
    "situation",
    "evaluator",
    "bridge_target_b",
    "bridge_zh_grammar",
    "bridge_cgg",
    "cli",
)
_ALL_SUBMODULES: tuple[str, ...] = _CORE_SUBMODULES + _PEER_SUBMODULES

_exported_names: list[str] = [
    *_ALL_SUBMODULES,
    "UnfoldingMode",
    "PositionalShiftMode",
    "normalize_school_name",
    *algebra.__all__,
    *verb_schemas.__all__,
]


def _public_names_of(mod: ModuleType) -> list[str]:
    explicit = getattr(mod, "__all__", None)
    if explicit is not None:
        return [name for name in explicit if not name.startswith("_")]
    names: list[str] = []
    for name, val in vars(mod).items():
        if name.startswith("_") or isinstance(val, ModuleType):
            continue
        val_mod = getattr(val, "__module__", None)
        if val_mod is None or val_mod == mod.__name__:
            names.append(name)
    return names


def _bind_submodule(submod_name: str) -> ModuleType | None:
    full_name = f"{__name__}.{submod_name}"
    if importlib.util.find_spec(full_name) is None:
        return None
    mod = importlib.import_module(f".{submod_name}", __name__)
    globals()[submod_name] = mod
    for sym in _public_names_of(mod):
        if sym not in globals():
            globals()[sym] = getattr(mod, sym)
        if sym not in _exported_names:
            _exported_names.append(sym)
    return mod


for _peer in _PEER_SUBMODULES:
    _bind_submodule(_peer)

__all__ = list(dict.fromkeys(_exported_names))


def __getattr__(name: str) -> Any:
    """Lazily resolve peer submodules or their public symbols when present."""
    if name in _PEER_SUBMODULES:
        mod = _bind_submodule(name)
        if mod is not None:
            return mod
        raise AttributeError(f"module {__name__!r} has no attribute {name!r} (submodule not present yet)")
    for peer in _PEER_SUBMODULES:
        mod = globals().get(peer)
        if mod is None:
            mod = _bind_submodule(peer)
        if mod is not None and hasattr(mod, name):
            val = getattr(mod, name)
            globals()[name] = val
            return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
