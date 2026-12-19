"""Layer-1 12-op Kraft-1 compositional discourse calculus for Wen.

Exact 12 prefix-free compositional primitives (Kraft sum 4*2^-3 + 8*2^-4 = 1/1):
  3-bit: REF(000), SYM(001), APP(010), ALL(011)
  4-bit: EX(1000), LVL(1001), CONJ(1010), NOT(1011),
         EQ(1100), STEP(1101), WALL(1110), OMIT(1111)

Layer-1 core (AST, elaborator, arbitrary finite-model evaluator, M0 lowering
bridge, CompBinaryCodec) contains zero CJK characters, zero floats, zero bare
asserts, and zero external dependencies. Classical-ZH and zero-overlap ALT
surface glyph tables live strictly in the Layer-2 codec section at the bottom.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
import hashlib
import json
from types import MappingProxyType
from typing import Any

from .articulation import (
    LibraryContext,
    Op,
    OpCode,
    ScopeError,
    UnresolvedOmissionError,
    WallViolationError,
)
from .codecs.protocol import CodecError
from .semantics import EvidenceOrigin, Sort, StanceAction, WallTag, WorldModel


class CompOp(str, Enum):
    REF = "REF"
    SYM = "SYM"
    APP = "APP"
    ALL = "ALL"
    EX = "EX"
    LVL = "LVL"
    CONJ = "CONJ"
    NOT = "NOT"
    EQ = "EQ"
    STEP = "STEP"
    WALL = "WALL"
    OMIT = "OMIT"


class OmitReason(int, Enum):
    MISSING_LEVEL = 0
    MISSING_EVIDENCE = 1
    MISSING_REF = 2
    UNRESOLVED_DISTINCTION = 3


_WALL_TO_BITS: dict[WallTag, str] = {
    WallTag.S1_LI: "00", WallTag.S2_YAN: "01",
    WallTag.S3_YUAN: "10", WallTag.U_WEI: "11",
}
_BITS_TO_WALL: dict[str, WallTag] = {v: k for k, v in _WALL_TO_BITS.items()}
_WALL_RANK: dict[WallTag, int] = {
    WallTag.S1_LI: 0, WallTag.S2_YAN: 1, WallTag.S3_YUAN: 2, WallTag.U_WEI: 3,
}

# Exact Kraft-1 table: 4 codewords of len 3 + 8 of len 4 = Fraction(1, 1).
COMP_OPCODE_BITS: dict[CompOp, str] = {
    CompOp.REF: "000", CompOp.SYM: "001", CompOp.APP: "010", CompOp.ALL: "011",
    CompOp.EX: "1000", CompOp.LVL: "1001", CompOp.CONJ: "1010", CompOp.NOT: "1011",
    CompOp.EQ: "1100", CompOp.STEP: "1101", CompOp.WALL: "1110", CompOp.OMIT: "1111",
}
_BITS_TO_COMP_OP: dict[str, CompOp] = {v: k for k, v in COMP_OPCODE_BITS.items()}
_OP_ARITY: dict[CompOp, int] = {
    CompOp.REF: 0, CompOp.SYM: 0, CompOp.APP: 2, CompOp.ALL: 2,
    CompOp.EX: 2, CompOp.LVL: 1, CompOp.CONJ: 2, CompOp.NOT: 1,
    CompOp.EQ: 2, CompOp.STEP: 2, CompOp.WALL: 1, CompOp.OMIT: 0,
}

# Canonical Layer-1 vocabulary symbol IDs (ASCII identifiers only).
(
    SYM_SIT, SYM_ACT, SYM_SAFE, SYM_OBS, SYM_HARM,
    SYM_DIST, SYM_DIFF, SYM_HOLD, SYM_NOW, SYM_ACT_NOW,
    SYM_FAST, SYM_TRIAL, SYM_BASE, SYM_META, SYM_BRIDGE,
    SYM_PRED_P, SYM_PRED_Q, SYM_REL_R, SYM_STEP_OK, SYM_UNIT_TRUTH,
) = range(20)

SYM_NAMES: dict[int, str] = {
    SYM_SIT: "SIT", SYM_ACT: "ACT", SYM_SAFE: "SAFE", SYM_OBS: "OBS", SYM_HARM: "HARM",
    SYM_DIST: "DIST", SYM_DIFF: "DIFF", SYM_HOLD: "HOLD", SYM_NOW: "NOW", SYM_ACT_NOW: "ACT_NOW",
    SYM_FAST: "FAST", SYM_TRIAL: "TRIAL", SYM_BASE: "BASE", SYM_META: "META", SYM_BRIDGE: "BRIDGE",
    SYM_PRED_P: "PRED_P", SYM_PRED_Q: "PRED_Q", SYM_REL_R: "REL_R",
    SYM_STEP_OK: "STEP_OK", SYM_UNIT_TRUTH: "UNIT_TRUTH",
}
_NORMATIVE_SYMS: frozenset[int] = frozenset({SYM_HOLD, SYM_FAST})
_DOMAIN_NAME_TO_SYM: dict[str, int] = {"TRIAL": SYM_TRIAL, "BASE": SYM_BASE, "META": SYM_META}
_SYM_TO_DOMAIN_NAME: dict[int, str] = {v: k for k, v in _DOMAIN_NAME_TO_SYM.items()}
_SORT_TO_SYM: dict[Sort, int] = {Sort.SIT: SYM_SIT, Sort.ACT: SYM_ACT}


def _require_nat(val: object, label: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool) or val < 0:
        raise ValueError(f"{label} must be a non-negative int, got {val!r}")
    return val


def kraft_sum() -> Fraction:
    """Return exact Kraft sum of the 12-op prefix-free code (1/1)."""
    return sum((Fraction(1, 1 << len(cw)) for cw in COMP_OPCODE_BITS.values()), Fraction(0, 1))


def is_prefix_free() -> bool:
    """Verify all 12 opcode bitstrings are unique and prefix-free."""
    cws = list(COMP_OPCODE_BITS.values())
    return len(cws) == len(set(cws)) and all(
        not (i != j and b.startswith(a)) for i, a in enumerate(cws) for j, b in enumerate(cws)
    )


@dataclass(frozen=True)
class Term:
    """Immutable 12-op compositional AST node."""

    op: CompOp
    param: int | WallTag | None = None
    args: tuple[Term, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.op, CompOp):
            raise TypeError(f"expected CompOp, got {self.op!r}")
        object.__setattr__(self, "args", tuple(self.args))
        if len(self.args) != _OP_ARITY[self.op]:
            raise ValueError(f"{self.op.value} expects {_OP_ARITY[self.op]} child(ren), got {len(self.args)}")
        if self.op in (CompOp.REF, CompOp.SYM, CompOp.LVL, CompOp.OMIT):
            _require_nat(self.param, f"{self.op.value}.param")
        elif self.op == CompOp.WALL:
            if not isinstance(self.param, WallTag):
                raise ValueError(f"WALL expects WallTag param, got {self.param!r}")
        elif self.param is not None:
            raise ValueError(f"{self.op.value} expects param=None, got {self.param!r}")

    def to_dict(self) -> dict[str, object]:
        out: dict[str, object] = {"op": self.op.value}
        if self.param is not None:
            out["param"] = self.param.value if isinstance(self.param, WallTag) else self.param
        if self.args:
            out["args"] = [a.to_dict() for a in self.args]
        return out

    def canonical_json(self) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))

    def digest_sha256(self) -> str:
        return hashlib.sha256(self.canonical_json().encode("utf-8")).hexdigest()


def T_REF(idx: int) -> Term: return Term(CompOp.REF, idx)
def T_SYM(sym_id: int) -> Term: return Term(CompOp.SYM, sym_id)
def T_APP(fn: Term, arg: Term) -> Term: return Term(CompOp.APP, None, (fn, arg))
def T_ALL(dom: Term, body: Term) -> Term: return Term(CompOp.ALL, None, (dom, body))
def T_EX(dom: Term, body: Term) -> Term: return Term(CompOp.EX, None, (dom, body))
def T_LVL(level: int, body: Term) -> Term: return Term(CompOp.LVL, level, (body,))
def T_CONJ(left: Term, right: Term) -> Term: return Term(CompOp.CONJ, None, (left, right))
def T_NOT(body: Term) -> Term: return Term(CompOp.NOT, None, (body,))
def T_EQ(left: Term, right: Term) -> Term: return Term(CompOp.EQ, None, (left, right))
def T_STEP(sit: Term, act: Term) -> Term: return Term(CompOp.STEP, None, (sit, act))
def T_WALL(wall: WallTag, body: Term) -> Term: return Term(CompOp.WALL, wall, (body,))
def T_OMIT(reason: int | OmitReason) -> Term: return Term(CompOp.OMIT, int(reason))
def T_IMPL(ant: Term, cons: Term) -> Term: return T_NOT(T_CONJ(ant, T_NOT(cons)))
def T_DISJ(left: Term, right: Term) -> Term: return T_NOT(T_CONJ(T_NOT(left), T_NOT(right)))


def _encode_unary(n: int) -> str:
    return ("1" * _require_nat(n, "unary")) + "0"


def _decode_unary(bits: str, pos: int) -> tuple[int, int]:
    count, n = 0, len(bits)
    while pos < n and bits[pos] == "1":
        count += 1
        pos += 1
    if pos >= n:
        raise CodecError(f"unterminated unary integer at offset {pos}")
    return count, pos + 1


class CompBinaryCodec:
    """Self-delimiting Kraft-1 pure '0'/'1' codec for 12-op compositional Terms."""

    name: str = "comp-binary-kraft1"

    def encode(self, term: Term) -> str:
        if not isinstance(term, Term):
            raise CodecError(f"expected Term, got {type(term).__name__}")
        cw = COMP_OPCODE_BITS[term.op]
        if term.op in (CompOp.REF, CompOp.SYM, CompOp.OMIT):
            return cw + _encode_unary(int(term.param))  # type: ignore[arg-type]
        if term.op == CompOp.LVL:
            return cw + _encode_unary(int(term.param)) + self.encode(term.args[0])  # type: ignore[arg-type]
        if term.op == CompOp.WALL:
            return cw + _WALL_TO_BITS[term.param] + self.encode(term.args[0])  # type: ignore[index]
        return cw + "".join(self.encode(a) for a in term.args)

    def _decode_at(self, bits: str, pos: int) -> tuple[Term, int]:
        n = len(bits)
        if pos >= n:
            raise CodecError(f"unexpected end of bitstring at offset {pos}")
        op: CompOp | None = None
        end = pos
        for width in (3, 4):
            if pos + width <= n and bits[pos : pos + width] in _BITS_TO_COMP_OP:
                op = _BITS_TO_COMP_OP[bits[pos : pos + width]]
                end = pos + width
                break
        if op is None:
            raise CodecError(f"invalid opcode prefix at offset {pos}: {bits[pos : pos + 4]!r}")
        if op in (CompOp.REF, CompOp.SYM, CompOp.OMIT):
            val, end = _decode_unary(bits, end)
            return Term(op, val), end
        if op == CompOp.LVL:
            lvl, end = _decode_unary(bits, end)
            body, end = self._decode_at(bits, end)
            return Term(op, lvl, (body,)), end
        if op == CompOp.WALL:
            if end + 2 > n:
                raise CodecError(f"truncated WALL tag at offset {end}")
            wbits, end = bits[end : end + 2], end + 2
            body, end = self._decode_at(bits, end)
            return Term(op, _BITS_TO_WALL[wbits], (body,)), end
        children: list[Term] = []
        for _ in range(_OP_ARITY[op]):
            child, end = self._decode_at(bits, end)
            children.append(child)
        return Term(op, None, tuple(children)), end

    def decode(self, bits: str) -> Term:
        if not isinstance(bits, str) or not bits:
            raise CodecError("bitstring must be a non-empty str")
        for idx, ch in enumerate(bits):
            if ch not in ("0", "1"):
                raise CodecError(f"non-binary char {ch!r} at bit offset {idx}")
        term, end = self._decode_at(bits, 0)
        if end != len(bits):
            raise CodecError(f"trailing bits after term at offset {end}: {len(bits) - end} extra")
        return term


@dataclass(frozen=True)
class CompElaboration:
    """Elaborated compositional judgment with exact wall, gaps, and canonical digest."""

    term: Term
    wall: WallTag
    gaps: frozenset[OmitReason]
    evidence: frozenset[EvidenceOrigin]
    has_normative: bool
    canonical_json: str
    digest_sha256: str


def _has_positive_bridge(term: Term) -> bool:
    """Accept only a positive top-level bridge witness (never negated or nested)."""
    if term.op == CompOp.SYM and term.param == SYM_BRIDGE:
        return True
    if (
        term.op == CompOp.APP
        and term.args[0].op == CompOp.SYM
        and term.args[0].param == SYM_BRIDGE
    ):
        return True
    if term.op == CompOp.CONJ:
        return _has_positive_bridge(term.args[0]) or _has_positive_bridge(term.args[1])
    return False


def _join_wall(a: WallTag, b: WallTag) -> WallTag:
    return b if _WALL_RANK[b] > _WALL_RANK[a] else a


def _elaborate_node(
    term: Term,
    depth: int,
    has_level: bool,
    ctx: LibraryContext,
    fail_on_missing_level: bool,
) -> tuple[Term, WallTag, frozenset[OmitReason], frozenset[EvidenceOrigin], bool]:
    if term.op == CompOp.REF:
        idx = int(term.param)  # type: ignore[arg-type]
        if idx >= depth:
            raise ScopeError("UNBOUND_REF", f"REF({idx}) exceeds binder depth {depth}")
        return term, WallTag.S1_LI, frozenset(), frozenset({EvidenceOrigin.DEDUCTIVE}), False
    if term.op == CompOp.SYM:
        sid = int(term.param)  # type: ignore[arg-type]
        if sid in _NORMATIVE_SYMS:
            return term, WallTag.S3_YUAN, frozenset(), frozenset({EvidenceOrigin.NORMATIVE_STANCE}), True
        return term, WallTag.S1_LI, frozenset(), frozenset({EvidenceOrigin.DEDUCTIVE}), False
    if term.op == CompOp.OMIT:
        raw_r = int(term.param)  # type: ignore[arg-type]
        reason = OmitReason(raw_r) if raw_r in {r.value for r in OmitReason} else OmitReason.MISSING_REF
        return term, WallTag.U_WEI, frozenset({reason}), frozenset({EvidenceOrigin.UNRESOLVED}), False
    if term.op == CompOp.LVL:
        lvl = int(term.param)  # type: ignore[arg-type]
        body, w, gaps, ev, norm = _elaborate_node(term.args[0], depth, True, ctx, fail_on_missing_level)
        return T_LVL(lvl, body), w, gaps, ev, norm
    if term.op in (CompOp.ALL, CompOp.EX):
        dom, dw, dg, dev, dnorm = _elaborate_node(term.args[0], depth, False, ctx, fail_on_missing_level)
        resolved_lvl: int | None = None
        extra_gaps: set[OmitReason] = set()
        if term.op == CompOp.EX and not has_level:
            dom_name = _SYM_TO_DOMAIN_NAME.get(int(dom.param)) if dom.op == CompOp.SYM else None  # type: ignore[arg-type]
            if dom_name is not None:
                cands = tuple(ctx.domain_levels.get(dom_name, ()))
                if len(cands) == 1:
                    resolved_lvl = cands[0]
                elif fail_on_missing_level:
                    raise UnresolvedOmissionError("AMBIGUOUS_UNIVERSE_LEVEL", dom_name, cands)
                else:
                    extra_gaps.add(OmitReason.MISSING_LEVEL)
            elif fail_on_missing_level:
                label = str(dom.param) if dom.op == CompOp.SYM else dom.op.value
                raise UnresolvedOmissionError("MISSING_UNIVERSE_LEVEL", label, ())
            else:
                extra_gaps.add(OmitReason.MISSING_LEVEL)
        body, bw, bg, bev, bnorm = _elaborate_node(term.args[1], depth + 1, False, ctx, fail_on_missing_level)
        out_term = Term(term.op, None, (dom, body))
        if resolved_lvl is not None:
            out_term = T_LVL(resolved_lvl, out_term)
        merged_w = _join_wall(dw, bw)
        if extra_gaps:
            merged_w = _join_wall(merged_w, WallTag.U_WEI)
        merged_ev = dev | bev | (frozenset({EvidenceOrigin.UNRESOLVED}) if extra_gaps else frozenset())
        return out_term, merged_w, (dg | bg | frozenset(extra_gaps)), merged_ev, (dnorm or bnorm)
    if term.op == CompOp.STEP:
        l, lw, lg, lev, lnorm = _elaborate_node(term.args[0], depth, False, ctx, fail_on_missing_level)
        r, rw, rg, rev, rnorm = _elaborate_node(term.args[1], depth, False, ctx, fail_on_missing_level)
        return (
            T_STEP(l, r), _join_wall(WallTag.S2_YAN, _join_wall(lw, rw)),
            lg | rg, lev | rev | frozenset({EvidenceOrigin.OBSERVATION}), lnorm or rnorm,
        )
    if term.op == CompOp.WALL:
        target = term.param
        if not isinstance(target, WallTag):
            raise ScopeError("INVALID_WALL", f"expected WallTag, got {target!r}")
        body, bw, bg, bev, bnorm = _elaborate_node(term.args[0], depth, has_level, ctx, fail_on_missing_level)
        has_bridge = _has_positive_bridge(body)
        if target == WallTag.S1_LI:
            if bnorm or bw == WallTag.S3_YUAN:
                raise WallViolationError("W2_YUAN_CANNOT_BE_LI", WallTag.S3_YUAN, WallTag.S1_LI)
            if bg or bw == WallTag.U_WEI:
                raise WallViolationError("WALL_GAP_BLOCKS_LI", WallTag.U_WEI, WallTag.S1_LI)
            if (bw == WallTag.S2_YAN or EvidenceOrigin.OBSERVATION in bev) and not has_bridge:
                raise WallViolationError("W1_YAN_NOT_ENTAILS_LI", WallTag.S2_YAN, WallTag.S1_LI)
            out_w = WallTag.S1_LI
        elif target == WallTag.S2_YAN:
            if bnorm or bw == WallTag.S3_YUAN:
                raise WallViolationError("W2_YUAN_CANNOT_BE_YAN", WallTag.S3_YUAN, WallTag.S2_YAN)
            out_w = _join_wall(target, bw)
        else:
            out_w = _join_wall(target, bw)
        extra_ev = (
            frozenset({EvidenceOrigin.OBSERVATION}) if target == WallTag.S2_YAN
            else frozenset({EvidenceOrigin.NORMATIVE_STANCE}) if target == WallTag.S3_YUAN
            else frozenset({EvidenceOrigin.UNRESOLVED}) if target == WallTag.U_WEI
            else frozenset()
        )
        return T_WALL(target, body), out_w, bg, (bev | extra_ev), (bnorm or target == WallTag.S3_YUAN)

    new_args: list[Term] = []
    cur_w, cur_g, cur_ev, cur_norm = WallTag.S1_LI, set(), set(), False
    for child in term.args:
        c, cw, cg, cev, cnorm = _elaborate_node(child, depth, False, ctx, fail_on_missing_level)
        new_args.append(c)
        cur_w = _join_wall(cur_w, cw)
        cur_g.update(cg)
        cur_ev.update(cev)
        cur_norm = cur_norm or cnorm
    return Term(term.op, None, tuple(new_args)), cur_w, frozenset(cur_g), frozenset(cur_ev), cur_norm


def elaborate_comp(
    term: Term,
    library_ctx: LibraryContext | None = None,
    *,
    fail_on_missing_level: bool = True,
) -> CompElaboration:
    """Elaborate a 12-op Term checking binder scope, omitted levels, and walls."""
    ctx = library_ctx if library_ctx is not None else LibraryContext()
    norm_term, wall, gaps, ev, has_norm = _elaborate_node(term, 0, False, ctx, fail_on_missing_level)
    if has_norm:
        wall = _join_wall(wall, WallTag.S3_YUAN)
    canon = json.dumps(
        {
            "schema": "wen-comp12-v1", "term": norm_term.to_dict(), "wall": wall.value,
            "gaps": sorted(g.name for g in gaps), "evidence": sorted(e.value for e in ev),
        },
        sort_keys=True, separators=(",", ":"),
    )
    return CompElaboration(
        term=norm_term, wall=wall, gaps=gaps, evidence=ev, has_normative=has_norm,
        canonical_json=canon, digest_sha256=hashlib.sha256(canon.encode("utf-8")).hexdigest(),
    )


def emit_at_wall(
    term: Term, target_wall: WallTag, library_ctx: LibraryContext | None = None
) -> CompElaboration:
    """Enforce emit_S1 / emit_S2 / emit_S3 wall gates strictly."""
    elab = elaborate_comp(term, library_ctx, fail_on_missing_level=False)
    if target_wall == WallTag.S1_LI:
        if elab.has_normative or elab.wall == WallTag.S3_YUAN:
            raise WallViolationError("W2_YUAN_CANNOT_BE_LI", WallTag.S3_YUAN, WallTag.S1_LI)
        if elab.gaps:
            raise UnresolvedOmissionError("GAP_BLOCKS_S1", ",".join(g.name for g in sorted(elab.gaps, key=lambda x: x.value)), ())
        if elab.wall != WallTag.S1_LI:
            raise WallViolationError("W1_YAN_NOT_ENTAILS_LI", elab.wall, WallTag.S1_LI)
    elif target_wall == WallTag.S2_YAN:
        if elab.has_normative or elab.wall == WallTag.S3_YUAN:
            raise WallViolationError("W2_YUAN_CANNOT_BE_YAN", WallTag.S3_YUAN, WallTag.S2_YAN)
        if elab.gaps:
            raise UnresolvedOmissionError("GAP_BLOCKS_S2", ",".join(g.name for g in sorted(elab.gaps, key=lambda x: x.value)), ())
    return elab


@dataclass(frozen=True)
class CompWorld:
    """Arbitrary finite world model for compositional Layer-1 evaluation."""

    name: str
    situations: tuple[str, ...]
    actions: tuple[str, ...]
    obs_partition: Mapping[str, object]
    safe_pred: Mapping[tuple[str, str], bool]
    step_fn: Mapping[tuple[str, str], str] = field(default_factory=dict)
    unary_preds: Mapping[int, Mapping[str, bool]] = field(default_factory=dict)
    binary_preds: Mapping[int, Mapping[tuple[str, str], bool]] = field(default_factory=dict)
    unary_fns: Mapping[int, Mapping[str, object]] = field(default_factory=dict)
    preference_pred: Mapping[str, bool] | None = None
    domains: Mapping[int, tuple[str, ...]] = field(default_factory=dict)
    constants: Mapping[int, object] = field(default_factory=dict)
    bridge_holds: bool = False

    def __post_init__(self) -> None:
        object.__setattr__(self, "situations", tuple(self.situations))
        object.__setattr__(self, "actions", tuple(self.actions))
        object.__setattr__(self, "obs_partition", MappingProxyType(dict(self.obs_partition)))
        object.__setattr__(self, "safe_pred", MappingProxyType(dict(self.safe_pred)))
        object.__setattr__(self, "step_fn", MappingProxyType(dict(self.step_fn)))
        object.__setattr__(self, "unary_preds", MappingProxyType({k: MappingProxyType(dict(v)) for k, v in self.unary_preds.items()}))
        object.__setattr__(self, "binary_preds", MappingProxyType({k: MappingProxyType(dict(v)) for k, v in self.binary_preds.items()}))
        object.__setattr__(self, "unary_fns", MappingProxyType({k: MappingProxyType(dict(v)) for k, v in self.unary_fns.items()}))
        if self.preference_pred is not None:
            object.__setattr__(self, "preference_pred", MappingProxyType(dict(self.preference_pred)))
        object.__setattr__(self, "domains", MappingProxyType({k: tuple(v) for k, v in self.domains.items()}))
        object.__setattr__(self, "constants", MappingProxyType(dict(self.constants)))

    @classmethod
    def from_world_model(cls, m: WorldModel) -> CompWorld:
        pref = {k.value: bool(v) for k, v in m.preference_pred.items()} if m.preference_pred is not None else None
        no_split = all(
            m.safe_pred.get((s0, a)) == m.safe_pred.get((s1, a))
            for s0 in m.situations for s1 in m.situations
            if m.obs_partition.get(s0) == m.obs_partition.get(s1)
            for a in m.actions
        )
        return cls(
            name=m.name, situations=m.situations, actions=m.actions,
            obs_partition=m.obs_partition, safe_pred=m.safe_pred, preference_pred=pref,
            domains={SYM_TRIAL: ("t0",), SYM_BASE: ("b0",), SYM_META: ("m0",)},
            constants={SYM_NOW: m.situations[0] if m.situations else "s0", SYM_ACT_NOW: m.actions[0] if m.actions else "a0"},
            bridge_holds=no_split,
        )


def _eval_value(term: Term, world: CompWorld, env: list[object]) -> object:
    if term.op == CompOp.REF:
        idx = int(term.param)  # type: ignore[arg-type]
        if idx >= len(env):
            raise ScopeError("UNBOUND_REF", f"REF({idx}) >= env depth {len(env)}")
        return env[len(env) - 1 - idx]
    if term.op == CompOp.SYM:
        sid = int(term.param)  # type: ignore[arg-type]
        if sid in world.constants: return world.constants[sid]
        if sid == SYM_SIT: return world.situations
        if sid == SYM_ACT: return world.actions
        if sid in world.domains: return world.domains[sid]
        if sid in (SYM_HOLD, SYM_FAST):
            key = StanceAction.HOLD.value if sid == SYM_HOLD else StanceAction.ACT.value
            return None if world.preference_pred is None else world.preference_pred.get(key)
        if sid == SYM_BRIDGE: return world.bridge_holds
        if sid == SYM_UNIT_TRUTH: return True
        return ("SYM", sid)
    if term.op == CompOp.LVL:
        return _eval_value(term.args[0], world, env)
    if term.op == CompOp.WALL:
        if term.param == WallTag.S3_YUAN and world.preference_pred is None:
            return None
        return _eval_value(term.args[0], world, env)
    if term.op == CompOp.OMIT:
        return None
    if term.op == CompOp.STEP:
        s, a = _eval_value(term.args[0], world, env), _eval_value(term.args[1], world, env)
        return None if (s is None or a is None) else world.step_fn.get((str(s), str(a)))
    if term.op == CompOp.NOT:
        v = _eval_value(term.args[0], world, env)
        return None if v is None else (not bool(v))
    if term.op == CompOp.CONJ:
        lv, rv = _eval_value(term.args[0], world, env), _eval_value(term.args[1], world, env)
        if lv is False or rv is False: return False
        if lv is None or rv is None: return None
        return bool(lv) and bool(rv)
    if term.op == CompOp.EQ:
        lv, rv = _eval_value(term.args[0], world, env), _eval_value(term.args[1], world, env)
        return None if (lv is None or rv is None) else (lv == rv)
    if term.op in (CompOp.ALL, CompOp.EX):
        dom = _eval_value(term.args[0], world, env)
        if not isinstance(dom, tuple):
            raise ScopeError("INVALID_DOMAIN", f"{term.op.value} domain not a tuple: {dom!r}")
        short_val = False if term.op == CompOp.ALL else True
        saw_short = saw_none = False
        for item in dom:
            env.append(item)
            try:
                v = _eval_value(term.args[1], world, env)
            finally:
                env.pop()
            if v is short_val: saw_short = True
            elif v is None: saw_none = True
        if saw_short: return short_val
        return None if saw_none else (not short_val)
    if term.op == CompOp.APP:
        fn_node, arg_node = term.args
        arg_val = _eval_value(arg_node, world, env)
        if fn_node.op == CompOp.APP and fn_node.args[0].op == CompOp.SYM:
            pid = int(fn_node.args[0].param)  # type: ignore[arg-type]
            x_val = _eval_value(fn_node.args[1], world, env)
            if x_val is None or arg_val is None: return None
            if pid == SYM_SAFE: return world.safe_pred.get((str(x_val), str(arg_val)))
            if pid in world.binary_preds: return world.binary_preds[pid].get((str(x_val), str(arg_val)))
            return None
        if fn_node.op == CompOp.SYM:
            pid = int(fn_node.param)  # type: ignore[arg-type]
            if pid in (SYM_HOLD, SYM_FAST):
                key = StanceAction.HOLD.value if pid == SYM_HOLD else StanceAction.ACT.value
                return None if world.preference_pred is None else world.preference_pred.get(key)
            if pid == SYM_BRIDGE: return world.bridge_holds
            if arg_val is None: return None
            if pid == SYM_OBS: return world.obs_partition.get(str(arg_val))
            if pid in world.unary_preds: return world.unary_preds[pid].get(str(arg_val))
            if pid in world.unary_fns: return world.unary_fns[pid].get(str(arg_val))
            if pid == SYM_STEP_OK: return any(world.safe_pred.get((str(arg_val), a)) is True for a in world.actions)
            if pid == SYM_HARM: return any(world.safe_pred.get((str(arg_val), a)) is False for a in world.actions)
        return None
    raise TypeError(f"unsupported CompOp: {term.op!r}")


def eval_comp(term: Term, world: CompWorld) -> bool | None:
    """Evaluate a closed 12-op Term in an arbitrary finite CompWorld."""
    res = _eval_value(term, world, [])
    return None if res is None else bool(res)


def _obs_split_term(evidential: bool) -> Term:
    core = T_LVL(1, T_EX(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_SIT), T_CONJ(
        T_EQ(T_APP(T_SYM(SYM_OBS), T_REF(1)), T_APP(T_SYM(SYM_OBS), T_REF(0))),
        T_LVL(1, T_EX(T_SYM(SYM_ACT), T_NOT(T_EQ(
            T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(2)), T_REF(0)),
            T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(1)), T_REF(0)),
        )))),
    )))))
    return T_WALL(WallTag.S2_YAN, core) if evidential else core


def _obs_all_safe_term(evidential: bool) -> Term:
    core = T_ALL(T_SYM(SYM_SIT), T_ALL(T_SYM(SYM_SIT), T_IMPL(
        T_EQ(T_APP(T_SYM(SYM_OBS), T_REF(1)), T_APP(T_SYM(SYM_OBS), T_REF(0))),
        T_ALL(T_SYM(SYM_ACT), T_CONJ(
            T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(2)), T_REF(0)),
            T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(1)), T_REF(0)),
        )),
    )))
    return T_WALL(WallTag.S2_YAN, core) if evidential else core


def _universal_safe_term() -> Term:
    return T_ALL(T_SYM(SYM_SIT), T_ALL(T_SYM(SYM_ACT), T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(1)), T_REF(0))))


def lower_to_compositional(m0_ops: Sequence[Op], library_ctx: LibraryContext | None = None) -> Term:
    """Losslessly lower any M0 Op stream into the 12-op compositional calculus."""
    from .articulation import elaborate

    f = elaborate(m0_ops, library_ctx).formula
    kind = type(f).__name__

    def _quant(node: Any) -> Term:
        nk = type(node).__name__
        if nk == "Forall": return T_ALL(T_SYM(_SORT_TO_SYM[node.sort]), _quant(node.body))
        if nk == "Exists": return T_LVL(1, T_EX(T_SYM(_SORT_TO_SYM[node.sort]), _quant(node.body)))
        if nk == "SafePair": return T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(node.sit_idx)), T_REF(node.act_idx))
        raise ValueError(f"unsupported quantifier node: {nk}")

    if kind in ("Forall", "Exists", "SafePair"): return _quant(f)
    if kind == "ObsEqHarmSplit": return _obs_split_term(evidential=bool(f.evidential))
    if kind == "ObsEqAllSafe": return _obs_all_safe_term(evidential=bool(f.evidential))
    if kind == "UniversalSafe":
        if bool(f.bridged):
            return T_WALL(WallTag.S1_LI, T_CONJ(T_APP(T_SYM(SYM_BRIDGE), T_SYM(SYM_OBS)), _universal_safe_term()))
        return _universal_safe_term()
    if kind == "NormativeCommit":
        act_sym = SYM_HOLD if f.stance_action == StanceAction.HOLD else SYM_FAST
        stance = T_WALL(WallTag.S3_YUAN, T_APP(T_SYM(act_sym), T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW))))
        if f.condition == "UNRESOLVED_DISTINCTION":
            return T_CONJ(T_WALL(WallTag.U_WEI, T_OMIT(OmitReason.UNRESOLVED_DISTINCTION)), stance)
        return stance
    if kind == "ExistsInDomain":
        dom_sym = _DOMAIN_NAME_TO_SYM.get(f.domain_id, SYM_TRIAL)
        return T_LVL(f.level, T_EX(T_SYM(dom_sym), T_EQ(T_REF(0), T_REF(0))))
    raise ValueError(f"unsupported M0 formula kind: {kind}")


# --- Layer-2 Classical-ZH codec re-exported from codecs/comp_zh_codec.py ---
# (Zero CJK characters reside in compositional.py.)
from .codecs.comp_zh_codec import (  # noqa: E402
    ALT_COMP_ZH_TABLE,
    DEFAULT_COMP_ZH_TABLE,
    CompZhCodec,
    CompZhTable,
)

__all__ = [
    "ALT_COMP_ZH_TABLE", "COMP_OPCODE_BITS", "DEFAULT_COMP_ZH_TABLE",
    "SYM_ACT", "SYM_ACT_NOW", "SYM_BASE", "SYM_BRIDGE", "SYM_DIFF", "SYM_DIST",
    "SYM_FAST", "SYM_HARM", "SYM_HOLD", "SYM_META", "SYM_NAMES", "SYM_NOW",
    "SYM_OBS", "SYM_PRED_P", "SYM_PRED_Q", "SYM_REL_R", "SYM_SAFE", "SYM_SIT",
    "SYM_STEP_OK", "SYM_TRIAL", "SYM_UNIT_TRUTH",
    "CompBinaryCodec", "CompElaboration", "CompOp", "CompWorld", "CompZhCodec", "CompZhTable",
    "OmitReason", "T_ALL", "T_APP", "T_CONJ", "T_DISJ", "T_EQ", "T_EX", "T_IMPL",
    "T_LVL", "T_NOT", "T_OMIT", "T_REF", "T_STEP", "T_SYM", "T_WALL", "Term",
    "elaborate_comp", "emit_at_wall", "eval_comp", "is_prefix_free", "kraft_sum",
    "lower_to_compositional",
]
