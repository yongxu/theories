"""Layer-2 parameterized natural Classical-ZH codec over 12-op compositional Terms.

All CJK surface characters live strictly inside frozen ``IdiomaticZhTable`` data
objects at module level. Zero CJK characters inside functions or methods, zero
floats, zero bare asserts, zero sidecar metadata, zero external dependencies,
and zero runtime reads of archived history.
"""
from __future__ import annotations

from dataclasses import dataclass, fields, replace

from ..compositional import (
    SYM_DIST, SYM_SIT, SYM_UNIT_TRUTH, CompOp, OmitReason,
    T_ALL, T_APP, T_CONJ, T_EQ, T_EX, T_LVL, T_NOT, T_OMIT,
    T_REF, T_STEP, T_SYM, T_WALL, Term,
)
from ..semantics import WallTag
from .comp_zh_codec import ALT_COMP_ZH_TABLE, DEFAULT_COMP_ZH_TABLE, CompZhCodec, CompZhTable
from .protocol import CodecConsistencyError, CodecError

_PUNCT_FIELDS: tuple[str, ...] = ("comma", "semi", "colon", "sep", "period")
_UNRESOLVED_DIST = int(OmitReason.UNRESOLVED_DISTINCTION)


@dataclass(frozen=True)
class IdiomaticZhTable:
    """Parameterized natural-idiom grammar particles and punctuation over CompZhTable."""

    name: str
    base: CompZhTable
    forall_scope: str
    one_marker: str
    pred_marker: str
    forall_obj: str
    same_prefix: str
    split_conj: str
    same_conj: str
    evidential_obs: str
    guard_prefix: str
    subj_var: str
    belong_marker: str
    make_true: str
    level_link: str
    raw_prefix: str
    comma: str
    semi: str
    colon: str
    sep: str
    period: str


_M1_DEFAULT_EXTRA_SYMS: tuple[tuple[int, str], ...] = (
    (20, "式"), (21, "操"), (22, "议"), (23, "务"), (24, "转"), (25, "刹"),
    (26, "靶"), (27, "正账"), (28, "审账"), (29, "草录"), (30, "闸态"),
    (31, "源"), (32, "外端"), (33, "内核"), (34, "返"), (35, "不可逆"),
    (36, "可逆"), (37, "效"), (38, "抹"), (39, "保"), (40, "托"), (41, "伪防"),
)
_M1_ALT_EXTRA_SYMS: tuple[tuple[int, str], ...] = (
    (20, "体"), (21, "举"), (22, "拟"), (23, "役"), (24, "移"), (25, "停"),
    (26, "的"), (27, "实簿"), (28, "稽簿"), (29, "浮笺"), (30, "锁情"),
    (31, "脉"), (32, "客侧"), (33, "枢中"), (34, "折性"), (35, "绝还"),
    (36, "许还"), (37, "果"), (38, "删"), (39, "留"), (40, "假"), (41, "冒卫"),
)
DEFAULT_IDIOMATIC_ZH_TABLE = IdiomaticZhTable(
    name="idiom12-zh-default", base=DEFAULT_COMP_ZH_TABLE,
    forall_scope="皆", one_marker="一", pred_marker="可", forall_obj="诸",
    same_prefix="同", split_conj="而异", same_conj="而同", evidential_obs="尝",
    guard_prefix="未辨其", subj_var="甲", belong_marker="属", make_true="使真",
    level_link="之", raw_prefix="直：",
    comma="，", semi="；", colon="：", sep="、", period="。",
)
ALT_IDIOMATIC_ZH_TABLE = IdiomaticZhTable(
    name="idiom12-zh-alt", base=ALT_COMP_ZH_TABLE,
    forall_scope="悉", one_marker="壹", pred_marker="堪", forall_obj="众",
    same_prefix="齐", split_conj="然殊", same_conj="然齐", evidential_obs="曾",
    guard_prefix="疑析此", subj_var="丙", belong_marker="隶", make_true="致确",
    level_link="于", raw_prefix="径﹕",
    comma="﹐", semi="﹔", colon="﹕", sep="·", period="．",
)
M1_DEFAULT_IDIOMATIC_TABLE = replace(
    DEFAULT_IDIOMATIC_ZH_TABLE, name="idiom12-m1-zh-default",
    base=replace(DEFAULT_COMP_ZH_TABLE, name="comp12-m1-zh-default", sym_tokens=DEFAULT_COMP_ZH_TABLE.sym_tokens + _M1_DEFAULT_EXTRA_SYMS),
)
M1_ALT_IDIOMATIC_TABLE = replace(
    ALT_IDIOMATIC_ZH_TABLE, name="idiom12-m1-zh-alt",
    base=replace(ALT_COMP_ZH_TABLE, name="comp12-m1-zh-alt", sym_tokens=ALT_COMP_ZH_TABLE.sym_tokens + _M1_ALT_EXTRA_SYMS),
)


def _base_all_tokens(b: CompZhTable) -> tuple[str, ...]:
    return (
        b.op_all, b.op_ex, b.op_app, b.op_conj, b.op_not, b.op_eq, b.op_step,
        b.ref_zero, b.ref_one, b.ref_ext, b.ref_tick, b.ref_end,
        b.lvl_suffix, b.lvl_ext, b.lvl_tick, b.lvl_end, *b.digits,
        *(tok for _, tok in b.wall_tokens), *(tok for _, tok in b.omit_tokens),
        b.omit_ext, *(tok for _, tok in b.sym_tokens), b.sym_ext,
    )


def _idiom_fields(t: IdiomaticZhTable) -> tuple[tuple[str, str], ...]:
    return tuple((f.name, getattr(t, f.name)) for f in fields(t) if f.name not in ("name", "base"))


def table_all_chars(table: IdiomaticZhTable) -> frozenset[str]:
    """Return every character occurring in base and idiom surface tokens."""
    chars: set[str] = set()
    for tok in (*_base_all_tokens(table.base), *(v for _, v in _idiom_fields(table))):
        chars.update(tok)
    return frozenset(chars)


def validate_idiomatic_table(table: IdiomaticZhTable) -> list[str]:
    """Validate intra-slot uniqueness, delimiter safety, and prefix-freeness."""
    if not isinstance(table, IdiomaticZhTable):
        return [f"expected IdiomaticZhTable, got {type(table).__name__}"]
    errors: list[str] = []
    try:
        CompZhCodec(table.base)
    except CodecError as exc:
        errors.append(f"invalid base table: {exc}")
    items = _idiom_fields(table)
    for fname, tok in items:
        if not isinstance(tok, str) or not tok:
            errors.append(f"{fname} must be a non-empty str")
        elif any(ch.isspace() for ch in tok):
            errors.append(f"{fname} must not contain whitespace: {tok!r}")
    punct = tuple((p, getattr(table, p)) for p in _PUNCT_FIELDS)
    seen_punct: dict[str, str] = {}
    for pname, pval in punct:
        if pval in seen_punct:
            errors.append(f"duplicate punctuation {pval!r}: {seen_punct[pval]} vs {pname}")
        else:
            seen_punct[pval] = pname
    if errors:
        return errors

    b, wall_map = table.base, dict(table.base.wall_tokens)
    omit_map = {int(k): v for k, v in b.omit_tokens}
    for req_w in (WallTag.S2_YAN, WallTag.S3_YUAN, WallTag.U_WEI):
        if req_w not in wall_map:
            errors.append(f"missing required wall token: {req_w.value}")
    if _UNRESOLVED_DIST not in omit_map:
        errors.append("missing required UNRESOLVED_DISTINCTION omit token")
    for tok in _base_all_tokens(b):
        for pname, pval in punct:
            if pval in tok:
                errors.append(f"base token {tok!r} contains delimiter {pname}={pval!r}")
    for fname, tok in items:
        if fname in _PUNCT_FIELDS:
            continue
        for pname, pval in punct:
            if not (fname == "raw_prefix" and pname == "colon") and pval in tok:
                errors.append(f"{fname}={tok!r} contains delimiter {pname}={pval!r}")
    for n1, n2 in (("one_marker", "subj_var"), ("split_conj", "same_conj"), ("evidential_obs", "same_prefix")):
        v1, v2 = getattr(table, n1), getattr(table, n2)
        if v1.startswith(v2) or v2.startswith(v1):
            errors.append(f"{n1} {v1!r} overlaps {n2} {v2!r}")
    if errors:
        return errors

    entries: list[tuple[str, str]] = [
        ("raw_prefix", table.raw_prefix), ("forall_exists", b.op_all),
        ("exists_forall", b.op_ex + table.one_marker),
        ("exist_in_domain", b.op_ex + table.subj_var + table.belong_marker),
        ("obs_evidential", table.evidential_obs + table.same_prefix),
        ("obs_plain", table.same_prefix), ("guarded_stance", table.guard_prefix),
        ("claim_guarded", wall_map[WallTag.U_WEI] + omit_map[_UNRESOLVED_DIST] + table.semi),
        ("lvl_ext", b.lvl_ext),
        *((f"claim_{w.value}", wtok + table.colon) for w, wtok in b.wall_tokens),
        *((f"lvl_digit_{i}", d + b.lvl_suffix + table.level_link) for i, d in enumerate(b.digits)),
    ]
    for i, (n1, p1) in enumerate(entries):
        for n2, p2 in entries[i + 1 :]:
            if p1.startswith(p2) or p2.startswith(p1):
                errors.append(f"entry prefix overlap: {n1}={p1!r} vs {n2}={p2!r}")
    return errors


def _as_sym(term: Term, se: dict[int, str]) -> int | None:
    return term.param if term.op == CompOp.SYM and isinstance(term.param, int) and term.param in se else None


def _match_bin_rel(term: Term, r1: int, r2: int, se: dict[int, str]) -> int | None:
    if (
        term.op == CompOp.APP and term.args[1] == T_REF(r2)
        and term.args[0].op == CompOp.APP and term.args[0].args[1] == T_REF(r1)
    ):
        return _as_sym(term.args[0].args[0], se)
    return None


def _match_step_app(term: Term, se: dict[int, str]) -> tuple[int, int, int] | None:
    if (
        term.op == CompOp.APP and term.args[1].op == CompOp.STEP
        and (y := _as_sym(term.args[0], se)) is not None
        and (z := _as_sym(term.args[1].args[0], se)) is not None
        and (w := _as_sym(term.args[1].args[1], se)) is not None
    ):
        return (y, z, w)
    return None


def _match_obs_eq(term: Term, se: dict[int, str]) -> int | None:
    if term.op != CompOp.EQ:
        return None
    l, r = term.args
    if l.op == CompOp.APP and r.op == CompOp.APP and l.args[1] == T_REF(1) and r.args[1] == T_REF(0):
        lx = _as_sym(l.args[0], se)
        return lx if lx is not None and lx == _as_sym(r.args[0], se) else None
    return None


def _conj_all(items: list[Term]) -> Term:
    acc = items[-1]
    for item in reversed(items[:-1]):
        acc = T_CONJ(item, acc)
    return acc


class IdiomaticZhCodec:
    """Bijective, parameterized natural Classical-ZH codec for 12-op Terms."""

    def __init__(self, table: IdiomaticZhTable = DEFAULT_IDIOMATIC_ZH_TABLE) -> None:
        if (errs := validate_idiomatic_table(table)):
            raise CodecConsistencyError(f"invalid IdiomaticZhTable {table.name}: {'; '.join(errs)}")
        self.table, self.name, self._raw = table, table.name, CompZhCodec(table.base)
        self._sym_enc: dict[int, str] = dict(table.base.sym_tokens)
        self._wall_enc: dict[WallTag, str] = dict(table.base.wall_tokens)
        self._omit_enc: dict[int, str] = {int(k): v for k, v in table.base.omit_tokens}
        self._sym_desc = tuple(sorted(((v, k) for k, v in table.base.sym_tokens), key=lambda kv: (-len(kv[0]), kv[0])))
        self._wall_desc = tuple(sorted(((v, k) for k, v in table.base.wall_tokens), key=lambda kv: (-len(kv[0]), kv[0])))
        self._guard_clause = f"{self._wall_enc[WallTag.U_WEI]}{self._omit_enc[_UNRESOLVED_DIST]}{table.semi}"

    def all_chars(self) -> frozenset[str]:
        return table_all_chars(self.table)

    def _dispatch(self, term: Term) -> tuple[str, str]:
        if not isinstance(term, Term):
            raise CodecError(f"expected Term, got {type(term).__name__}")
        t, b, se = self.table, self.table.base, self._sym_enc
        # 1. forall_exists
        if (
            term.op == CompOp.ALL and (x := _as_sym(term.args[0], se)) is not None
            and term.args[1].op == CompOp.LVL and term.args[1].param == 1
            and term.args[1].args[0].op == CompOp.EX
            and (y := _as_sym(term.args[1].args[0].args[0], se)) is not None
            and (z := _match_bin_rel(term.args[1].args[0].args[1], 1, 0, se)) is not None
        ):
            return "forall_exists", f"{b.op_all}{se[x]}{t.forall_scope}{b.op_ex}{se[y]}{t.pred_marker}{se[z]}{t.period}"
        # 2. exists_forall
        if (
            term.op == CompOp.LVL and term.param == 1 and term.args[0].op == CompOp.EX
            and (y := _as_sym(term.args[0].args[0], se)) is not None
            and term.args[0].args[1].op == CompOp.ALL
            and (x := _as_sym(term.args[0].args[1].args[0], se)) is not None
            and (z := _match_bin_rel(term.args[0].args[1].args[1], 0, 1, se)) is not None
        ):
            return "exists_forall", f"{b.op_ex}{t.one_marker}{se[y]}{t.pred_marker}{se[z]}{t.forall_obj}{se[x]}{t.period}"
        # 3. obs_split / obs_same
        ev, core = (True, term.args[0]) if term.op == CompOp.WALL and term.param == WallTag.S2_YAN else (False, term)
        if (
            core.op == CompOp.LVL and core.param == 1 and core.args[0].op == CompOp.EX
            and core.args[0].args[0] == T_SYM(SYM_SIT)
            and (mid := core.args[0].args[1]).op == CompOp.LVL and mid.param == 1
            and mid.args[0].op == CompOp.EX and mid.args[0].args[0] == T_SYM(SYM_SIT)
            and mid.args[0].args[1].op == CompOp.CONJ
            and (ox := _match_obs_eq(mid.args[0].args[1].args[0], se)) is not None
        ):
            rhs = mid.args[0].args[1].args[1]
            neg = rhs.op == CompOp.NOT
            if (oy := _match_obs_eq(rhs.args[0] if neg else rhs, se)) is not None:
                return (
                    "obs_split" if neg else "obs_same",
                    f"{t.evidential_obs if ev else ''}{t.same_prefix}{se[ox]}{t.split_conj if neg else t.same_conj}{se[oy]}{t.period}",
                )
        # 4. guarded_stance
        if (
            term.op == CompOp.CONJ and term.args[0].op == CompOp.WALL and term.args[1].op == CompOp.WALL
            and term.args[0].param == WallTag.U_WEI and term.args[1].param == WallTag.S3_YUAN
            and term.args[0].args[0].op == CompOp.NOT and term.args[0].args[0].args[0].op == CompOp.APP
            and term.args[0].args[0].args[0].args[0] == T_SYM(SYM_DIST)
            and (gx := _as_sym(term.args[0].args[0].args[0].args[1], se)) is not None
            and (gs := _match_step_app(term.args[1].args[0], se)) is not None
        ):
            return "guarded_stance", f"{t.guard_prefix}{se[gx]}{t.comma}{self._wall_enc[WallTag.S3_YUAN]}{se[gs[0]]}{b.op_step}{se[gs[1]]}{se[gs[2]]}{t.period}"
        # 5. exist_in_domain
        lvl, dcore = (term.param, term.args[0]) if term.op == CompOp.LVL and isinstance(term.param, int) else (None, term)
        if dcore.op == CompOp.EX and dcore.args[1] == T_SYM(SYM_UNIT_TRUTH) and (dx := _as_sym(dcore.args[0], se)) is not None:
            head = ""
            if lvl is not None:
                ltag = f"{b.digits[lvl]}{b.lvl_suffix}" if 0 <= lvl < len(b.digits) else f"{b.lvl_ext}{b.lvl_tick * lvl}{b.lvl_end}"
                head = f"{ltag}{t.level_link}"
            return "exist_in_domain", f"{head}{b.op_ex}{t.subj_var}{t.belong_marker}{se[dx]}{t.make_true}{t.period}"
        # 6. claim_record
        guarded, inner = (
            (True, term.args[1])
            if term.op == CompOp.CONJ and term.args[0] == T_WALL(WallTag.U_WEI, T_OMIT(_UNRESOLVED_DIST))
            else (False, term)
        )
        if inner.op == CompOp.WALL and isinstance(inner.param, WallTag):
            parts: list[Term] = []
            cur = inner.args[0]
            while cur.op == CompOp.CONJ:
                parts.append(cur.args[0])
                cur = cur.args[1]
            parts.append(cur)
            if len(parts) >= 2:
                rendered: list[str] = []
                for idx, item in enumerate(parts):
                    if item.op == CompOp.APP and (k := _as_sym(item.args[0], se)) is not None and (v := _as_sym(item.args[1], se)) is not None:
                        rendered.append(f"{se[k]}{se[v]}")
                    elif idx == len(parts) - 1 and (st := _match_step_app(item, se)) is not None:
                        rendered.append(f"{se[st[0]]}{b.op_step}{se[st[1]]}{se[st[2]]}")
                    else:
                        rendered = []
                        break
                if rendered:
                    return "claim_record", f"{self._guard_clause if guarded else ''}{self._wall_enc[inner.param]}{t.colon}{t.sep.join(rendered)}{t.period}"
        # 7. raw_fallback
        return "raw_fallback", f"{t.raw_prefix}{self._raw.encode(term)}{t.period}"

    def matched_pattern(self, term: Term) -> str:
        """Return the idiom pattern name selected for ``term``."""
        return self._dispatch(term)[0]

    def encode(self, term: Term) -> str:
        """Encode any 12-op Term losslessly into parameterized natural Classical-ZH."""
        return self._dispatch(term)[1]

    def _consume(self, s: str, pos: int, lit: str, label: str) -> int:
        if not s.startswith(lit, pos):
            raise CodecError(f"expected {label} at offset {pos}: {s[pos:]!r}")
        return pos + len(lit)

    def _parse_sym(self, s: str, pos: int) -> tuple[int, int]:
        for tok, sid in self._sym_desc:
            if s.startswith(tok, pos):
                return sid, pos + len(tok)
        raise CodecError(f"expected symbol token at offset {pos}: {s[pos:]!r}")

    def _parse_seq(self, s: str, pos: int, spec: tuple[tuple[str, str], ...]) -> list[int]:
        syms: list[int] = []
        for kind, val in spec:
            if kind == "sym":
                sid, pos = self._parse_sym(s, pos)
                syms.append(sid)
            else:
                pos = self._consume(s, pos, val, kind)
        if pos != len(s):
            raise CodecError(f"trailing characters at offset {pos}: {s[pos:]!r}")
        return syms

    def _parse_claim_body(self, s: str, pos: int, guarded: bool) -> Term:
        t, b = self.table, self.table.base
        wall = next((wtag for wtok, wtag in self._wall_desc if s.startswith(wtok, pos)), None)
        if wall is None:
            raise CodecError(f"expected wall token at offset {pos}: {s[pos:]!r}")
        pos = self._consume(s, pos + len(self._wall_enc[wall]), t.colon, "colon")
        raw_clauses = s[pos:].split(t.sep)
        if len(raw_clauses) < 2:
            raise CodecError("claim record requires at least two clauses")
        terms: list[Term] = []
        for idx, clause in enumerate(raw_clauses):
            if not clause:
                raise CodecError(f"empty clause at index {idx}")
            a, cpos = self._parse_sym(clause, 0)
            if idx == len(raw_clauses) - 1 and clause.startswith(b.op_step, cpos):
                z, w = self._parse_seq(clause, cpos + len(b.op_step), (("sym", ""), ("sym", "")))
                terms.append(T_APP(T_SYM(a), T_STEP(T_SYM(z), T_SYM(w))))
            else:
                (v,) = self._parse_seq(clause, cpos, (("sym", ""),))
                terms.append(T_APP(T_SYM(a), T_SYM(v)))
        inner = T_WALL(wall, _conj_all(terms))
        return T_CONJ(T_WALL(WallTag.U_WEI, T_OMIT(_UNRESOLVED_DIST)), inner) if guarded else inner

    def _parse_level_head(self, s: str) -> tuple[int, int] | None:
        b, t = self.table.base, self.table
        for val, d in enumerate(b.digits):
            if s.startswith(head := f"{d}{b.lvl_suffix}{t.level_link}"):
                return val, len(head)
        if s.startswith(b.lvl_ext):
            lvl, pos = self._raw._dec_tally(s, len(b.lvl_ext), b.lvl_tick, b.lvl_end)
            return lvl, self._consume(s, pos, t.level_link, "level_link")
        return None

    def decode(self, text: str) -> Term:
        """Parse parameterized natural Classical-ZH back into the exact 12-op Term."""
        if not isinstance(text, str) or not text:
            raise CodecError("surface text must be a non-empty str")
        if any(ch.isspace() for ch in text):
            raise CodecError("surface text must not contain whitespace")
        t, b = self.table, self.table.base
        if not text.endswith(t.period):
            raise CodecError("surface text must terminate with period delimiter")
        body = text[: -len(t.period)]
        if not body:
            raise CodecError("empty surface text before period delimiter")
        if body.startswith(t.raw_prefix):
            return self._raw.decode(body[len(t.raw_prefix) :])  # type: ignore[return-value]
        if body.startswith(b.op_all):
            x, y, z = self._parse_seq(body, len(b.op_all), (("sym", ""), ("forall_scope", t.forall_scope), ("op_ex", b.op_ex), ("sym", ""), ("pred_marker", t.pred_marker), ("sym", "")))
            return T_ALL(T_SYM(x), T_LVL(1, T_EX(T_SYM(y), T_APP(T_APP(T_SYM(z), T_REF(1)), T_REF(0)))))
        if body.startswith(b.op_ex + t.one_marker):
            y, z, x = self._parse_seq(body, len(b.op_ex) + len(t.one_marker), (("sym", ""), ("pred_marker", t.pred_marker), ("sym", ""), ("forall_obj", t.forall_obj), ("sym", "")))
            return T_LVL(1, T_EX(T_SYM(y), T_ALL(T_SYM(x), T_APP(T_APP(T_SYM(z), T_REF(0)), T_REF(1)))))
        dom_head = b.op_ex + t.subj_var + t.belong_marker
        if body.startswith(dom_head):
            (x,) = self._parse_seq(body, len(dom_head), (("sym", ""), ("make_true", t.make_true)))
            return T_EX(T_SYM(x), T_SYM(SYM_UNIT_TRUTH))
        if (lvl_head := self._parse_level_head(body)) is not None:
            (x,) = self._parse_seq(body, lvl_head[1], (("exist_in_domain", dom_head), ("sym", ""), ("make_true", t.make_true)))
            return T_LVL(lvl_head[0], T_EX(T_SYM(x), T_SYM(SYM_UNIT_TRUTH)))
        ev_head = t.evidential_obs + t.same_prefix
        if body.startswith(ev_head) or body.startswith(t.same_prefix):
            ev = body.startswith(ev_head)
            x, pos = self._parse_sym(body, len(ev_head) if ev else len(t.same_prefix))
            if body.startswith(t.split_conj, pos):
                neg, pos = True, pos + len(t.split_conj)
            elif body.startswith(t.same_conj, pos):
                neg, pos = False, pos + len(t.same_conj)
            else:
                raise CodecError(f"expected split/same conjunction at offset {pos}: {body[pos:]!r}")
            (y,) = self._parse_seq(body, pos, (("sym", ""),))
            eq_y = T_EQ(T_APP(T_SYM(y), T_REF(1)), T_APP(T_SYM(y), T_REF(0)))
            core = T_LVL(1, T_EX(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_SIT), T_CONJ(
                T_EQ(T_APP(T_SYM(x), T_REF(1)), T_APP(T_SYM(x), T_REF(0))), T_NOT(eq_y) if neg else eq_y,
            )))))
            return T_WALL(WallTag.S2_YAN, core) if ev else core
        if body.startswith(t.guard_prefix):
            x, y, z, w = self._parse_seq(body, len(t.guard_prefix), (("sym", ""), ("comma", t.comma), ("yuan_wall", self._wall_enc[WallTag.S3_YUAN]), ("sym", ""), ("op_step", b.op_step), ("sym", ""), ("sym", "")))
            return T_CONJ(T_WALL(WallTag.U_WEI, T_NOT(T_APP(T_SYM(SYM_DIST), T_SYM(x)))), T_WALL(WallTag.S3_YUAN, T_APP(T_SYM(y), T_STEP(T_SYM(z), T_SYM(w)))))
        if body.startswith(self._guard_clause):
            return self._parse_claim_body(body, len(self._guard_clause), guarded=True)
        if any(body.startswith(wtok + t.colon) for wtok, _ in self._wall_desc):
            return self._parse_claim_body(body, 0, guarded=False)
        raise CodecError(f"unrecognized idiomatic clause: {body!r}")


__all__ = [
    "ALT_IDIOMATIC_ZH_TABLE", "DEFAULT_IDIOMATIC_ZH_TABLE",
    "M1_ALT_IDIOMATIC_TABLE", "M1_DEFAULT_IDIOMATIC_TABLE",
    "IdiomaticZhCodec", "IdiomaticZhTable", "table_all_chars", "validate_idiomatic_table",
]
