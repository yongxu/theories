"""Layer-2 bijective, bracketless, swappable Classical-ZH codec for 12-op Terms.

Zero floats, zero bare asserts, zero sidecar metadata. All surface characters
live strictly inside ``CompZhTable`` data objects.
"""
from __future__ import annotations

from dataclasses import dataclass

from ..semantics import WallTag
from .protocol import CodecConsistencyError, CodecError


@dataclass(frozen=True)
class CompZhTable:
    """Zero-overlap, prefix-free glyph table for 12-op compositional Terms."""

    name: str
    op_all: str
    op_ex: str
    op_app: str
    op_conj: str
    op_not: str
    op_eq: str
    op_step: str
    ref_zero: str
    ref_one: str
    ref_ext: str
    ref_tick: str
    ref_end: str
    lvl_suffix: str
    lvl_ext: str
    lvl_tick: str
    lvl_end: str
    digits: tuple[str, ...]
    wall_tokens: tuple[tuple[WallTag, str], ...]
    omit_tokens: tuple[tuple[int, str], ...]
    omit_ext: str
    sym_tokens: tuple[tuple[int, str], ...]
    sym_ext: str


# Canonical symbol IDs (mirrored from compositional.py to avoid circular import)
_DEFAULT_SYM_TOKENS: tuple[tuple[int, str], ...] = (
    (0, "境"), (1, "策"), (2, "全"), (3, "见"), (4, "害"),
    (5, "辨"), (6, "异"), (7, "缓"), (8, "今"), (9, "行"),
    (10, "速"), (11, "试"), (12, "本"), (13, "元"), (14, "桥"),
    (15, "甲"), (16, "乙"), (17, "关"), (18, "安"), (19, "真"),
)
_ALT_SYM_TOKENS: tuple[tuple[int, str], ...] = (
    (0, "局"), (1, "谋"), (2, "护"), (3, "观"), (4, "伤"),
    (5, "析"), (6, "殊"), (7, "暂"), (8, "兹"), (9, "动"),
    (10, "急"), (11, "测"), (12, "根"), (13, "顶"), (14, "梁"),
    (15, "丙"), (16, "丁"), (17, "系"), (18, "泰"), (19, "确"),
)

DEFAULT_COMP_ZH_TABLE = CompZhTable(
    name="comp12-zh-default",
    op_all="各", op_ex="有", op_app="施", op_conj="且", op_not="非", op_eq="同", op_step="续",
    ref_zero="近", ref_one="次", ref_ext="回", ref_tick="进", ref_end="止",
    lvl_suffix="阶", lvl_ext="高", lvl_tick="升", lvl_end="封",
    digits=("零", "一", "二", "三", "四", "五", "六", "七", "八", "九"),
    wall_tokens=((WallTag.S1_LI, "理"), (WallTag.S2_YAN, "验"), (WallTag.S3_YUAN, "愿"), (WallTag.U_WEI, "未")),
    omit_tokens=((0, "阙阶"), (1, "阙证"), (2, "阙指"), (3, "阙辨")),
    omit_ext="阙",
    sym_tokens=_DEFAULT_SYM_TOKENS,
    sym_ext="名",
)

ALT_COMP_ZH_TABLE = CompZhTable(
    name="comp12-zh-alt-swapped",
    op_all="凡", op_ex="存", op_app="用", op_conj="复", op_not="莫", op_eq="齐", op_step="递",
    ref_zero="迩", ref_one="仲", ref_ext="溯", ref_tick="推", ref_end="毕",
    lvl_suffix="级", lvl_ext="崇", lvl_tick="登", lvl_end="固",
    digits=("〇", "壹", "贰", "叁", "肆", "伍", "陆", "柒", "捌", "玖"),
    wall_tokens=((WallTag.S1_LI, "法"), (WallTag.S2_YAN, "察"), (WallTag.S3_YUAN, "欲"), (WallTag.U_WEI, "疑")),
    omit_tokens=((0, "缺级"), (1, "缺据"), (2, "缺标"), (3, "缺别")),
    omit_ext="缺",
    sym_tokens=_ALT_SYM_TOKENS,
    sym_ext="符",
)


def _table_all_head_tokens(t: CompZhTable) -> list[str]:
    return [
        t.op_all, t.op_ex, t.op_app, t.op_conj, t.op_not, t.op_eq, t.op_step,
        t.ref_zero, t.ref_one, t.ref_ext, t.lvl_ext, *t.digits,
        *(tok for _, tok in t.wall_tokens), *(tok for _, tok in t.omit_tokens),
        *(tok for _, tok in t.sym_tokens), t.sym_ext,
    ]


class CompZhCodec:
    """Bijective, bracketless, swappable Classical-ZH codec for 12-op Terms."""

    def __init__(self, table: CompZhTable = DEFAULT_COMP_ZH_TABLE) -> None:
        self.table = table
        self.name = table.name
        self._wall_enc = dict(table.wall_tokens)
        self._wall_dec = {v: k for k, v in table.wall_tokens}
        self._omit_enc = {int(k): v for k, v in table.omit_tokens}
        self._omit_dec = {v: int(k) for k, v in table.omit_tokens}
        self._sym_enc = dict(table.sym_tokens)
        self._sym_dec = {v: k for k, v in table.sym_tokens}
        self._digit_dec = {d: i for i, d in enumerate(table.digits)}
        heads = _table_all_head_tokens(table)
        if len(heads) != len(set(heads)):
            raise CodecConsistencyError(f"duplicate head token in {table.name}")
        for i, a in enumerate(heads):
            for j, b in enumerate(heads):
                if i != j and b.startswith(a):
                    raise CodecConsistencyError(f"prefix collision in {table.name}: {a!r} vs {b!r}")

    def all_chars(self) -> frozenset[str]:
        chars: set[str] = set()
        for tok in _table_all_head_tokens(self.table):
            chars.update(tok)
        for tok in (
            self.table.ref_tick, self.table.ref_end, self.table.lvl_suffix,
            self.table.lvl_tick, self.table.lvl_end, self.table.omit_ext,
        ):
            chars.update(tok)
        return frozenset(chars)

    def _dec_tally(self, s: str, pos: int, tick: str, end: str) -> tuple[int, int]:
        count = 0
        while pos < len(s):
            if s.startswith(tick, pos):
                count += 1
                pos += len(tick)
            elif s.startswith(end, pos):
                return count, pos + len(end)
            else:
                raise CodecError(f"invalid tally token at offset {pos}: {s[pos:]!r}")
        raise CodecError("unterminated tally")

    def encode(self, term: object) -> str:
        from ..compositional import CompOp, Term

        if not isinstance(term, Term):
            raise CodecError(f"expected Term, got {type(term).__name__}")
        t = self.table
        if term.op == CompOp.REF:
            idx = int(term.param)  # type: ignore[arg-type]
            return t.ref_zero if idx == 0 else t.ref_one if idx == 1 else f"{t.ref_ext}{t.ref_tick * (idx - 2)}{t.ref_end}"
        if term.op == CompOp.SYM:
            sid = int(term.param)  # type: ignore[arg-type]
            return self._sym_enc[sid] if sid in self._sym_enc else f"{t.sym_ext}{t.ref_tick * sid}{t.ref_end}"
        if term.op == CompOp.LVL:
            lvl = int(term.param)  # type: ignore[arg-type]
            head = f"{t.digits[lvl]}{t.lvl_suffix}" if 0 <= lvl < len(t.digits) else f"{t.lvl_ext}{t.lvl_tick * lvl}{t.lvl_end}"
            return head + self.encode(term.args[0])
        if term.op == CompOp.WALL:
            return self._wall_enc[term.param] + self.encode(term.args[0])  # type: ignore[index]
        if term.op == CompOp.OMIT:
            r = int(term.param)  # type: ignore[arg-type]
            return self._omit_enc[r] if r in self._omit_enc else f"{t.omit_ext}{t.ref_tick * r}{t.ref_end}"
        head_map = {
            CompOp.APP: t.op_app, CompOp.ALL: t.op_all, CompOp.EX: t.op_ex,
            CompOp.CONJ: t.op_conj, CompOp.NOT: t.op_not, CompOp.EQ: t.op_eq, CompOp.STEP: t.op_step,
        }
        return head_map[term.op] + "".join(self.encode(a) for a in term.args)

    def _decode_at(self, s: str, pos: int) -> tuple[object, int]:
        from ..compositional import _OP_ARITY, CompOp, T_LVL, T_OMIT, T_REF, T_SYM, T_WALL, Term

        if pos >= len(s):
            raise CodecError(f"unexpected end of surface text at offset {pos}")
        t = self.table
        if s.startswith(t.ref_zero, pos):
            return T_REF(0), pos + len(t.ref_zero)
        if s.startswith(t.ref_one, pos):
            return T_REF(1), pos + len(t.ref_one)
        if s.startswith(t.ref_ext, pos):
            k, end = self._dec_tally(s, pos + len(t.ref_ext), t.ref_tick, t.ref_end)
            return T_REF(k + 2), end
        for tok, sid in self._sym_dec.items():
            if s.startswith(tok, pos):
                return T_SYM(sid), pos + len(tok)
        if s.startswith(t.sym_ext, pos):
            sid, end = self._dec_tally(s, pos + len(t.sym_ext), t.ref_tick, t.ref_end)
            return T_SYM(sid), end
        for tok, w in self._wall_dec.items():
            if s.startswith(tok, pos):
                body, end = self._decode_at(s, pos + len(tok))
                return T_WALL(w, body), end  # type: ignore[arg-type]
        for tok, r in self._omit_dec.items():
            if s.startswith(tok, pos):
                return T_OMIT(r), pos + len(tok)
        if s.startswith(t.omit_ext, pos):
            r, end = self._dec_tally(s, pos + len(t.omit_ext), t.ref_tick, t.ref_end)
            return T_OMIT(r), end
        for d, val in self._digit_dec.items():
            if s.startswith(d, pos):
                after = pos + len(d)
                if not s.startswith(t.lvl_suffix, after):
                    raise CodecError(f"expected level suffix after digit at offset {after}")
                body, end = self._decode_at(s, after + len(t.lvl_suffix))
                return T_LVL(val, body), end  # type: ignore[arg-type]
        if s.startswith(t.lvl_ext, pos):
            lvl, end = self._dec_tally(s, pos + len(t.lvl_ext), t.lvl_tick, t.lvl_end)
            body, end = self._decode_at(s, end)
            return T_LVL(lvl, body), end  # type: ignore[arg-type]
        for op, tok in (
            (CompOp.APP, t.op_app), (CompOp.ALL, t.op_all), (CompOp.EX, t.op_ex),
            (CompOp.CONJ, t.op_conj), (CompOp.NOT, t.op_not), (CompOp.EQ, t.op_eq), (CompOp.STEP, t.op_step),
        ):
            if s.startswith(tok, pos):
                cur = pos + len(tok)
                children = []
                for _ in range(_OP_ARITY[op]):
                    c, cur = self._decode_at(s, cur)
                    children.append(c)
                return Term(op, None, tuple(children)), cur  # type: ignore[arg-type]
        raise CodecError(f"unrecognized token at offset {pos}: {s[pos:]!r}")

    def decode(self, text: str) -> object:
        if not isinstance(text, str) or not text:
            raise CodecError("surface text must be a non-empty str")
        if any(ch.isspace() for ch in text):
            raise CodecError("surface text must not contain whitespace")
        term, end = self._decode_at(text, 0)
        if end != len(text):
            raise CodecError(f"trailing surface characters at offset {end}: {text[end:]!r}")
        return term


__all__ = ["ALT_COMP_ZH_TABLE", "DEFAULT_COMP_ZH_TABLE", "CompZhCodec", "CompZhTable"]
