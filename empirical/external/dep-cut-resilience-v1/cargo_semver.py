"""Cargo version requirements, OSV SEMVER ranges and cfg() targets.

Only the parts needed to replay resolution on one fixed target
(x86_64-unknown-linux-gnu) are implemented. Unsupported syntax raises
ValueError so that the caller can count it instead of guessing.
"""

from __future__ import annotations

import re
from functools import lru_cache

_VER = re.compile(r"^v?(\d+)(?:\.(\d+))?(?:\.(\d+))?(?:-([0-9A-Za-z.-]+))?(?:\+[0-9A-Za-z.-]+)?$")


class Version(tuple):
    """(major, minor, patch, pre) where pre is () for a release."""

    __slots__ = ()

    def __new__(cls, major, minor, patch, pre=()):
        return super().__new__(cls, (major, minor, patch, tuple(pre)))

    @property
    def triple(self):
        return self[:3]

    @property
    def pre(self):
        return self[3]

    def _key(self):
        # A release sorts after its pre-releases. Numeric identifiers sort
        # before alphanumeric ones, and numerically among themselves.
        pre = self.pre
        if not pre:
            return (self.triple, 1, ())
        return (self.triple, 0, tuple((0, int(p), "") if p.isdigit() else (1, 0, p) for p in pre))

    def __lt__(self, other):
        return self._key() < other._key()

    def __le__(self, other):
        return self._key() <= other._key()

    def __gt__(self, other):
        return self._key() > other._key()

    def __ge__(self, other):
        return self._key() >= other._key()

    def __str__(self):
        s = "%d.%d.%d" % self.triple
        return s + ("-" + ".".join(self.pre) if self.pre else "")


@lru_cache(maxsize=None)
def parse_version(text: str) -> Version:
    m = _VER.match(text.strip())
    if not m or m.group(2) is None or m.group(3) is None:
        raise ValueError(f"not a full semver version: {text!r}")
    pre = tuple(m.group(4).split(".")) if m.group(4) else ()
    return Version(int(m.group(1)), int(m.group(2)), int(m.group(3)), pre)


def bucket(v: Version) -> str:
    """Cargo's compatibility class: the leftmost nonzero component."""
    major, minor, patch = v.triple
    if major:
        return f"{major}"
    if minor:
        return f"0.{minor}"
    return f"0.0.{patch}"


def next_patch(v: Version) -> Version:
    return Version(v[0], v[1], v[2] + 1)


_CMP = re.compile(r"^\s*(\^|~|=|>=|<=|>|<)?\s*([0-9xX*][0-9A-Za-z.*+-]*)\s*$")


def _partial(text):
    """Return (parts, pre, wildcard). parts holds 0-3 ints."""
    core, _, pre = text.partition("-")
    core = core.split("+")[0]
    parts = []
    wildcard = False
    for p in core.split("."):
        if p in ("*", "x", "X"):
            wildcard = True
            break
        if not p.isdigit():
            raise ValueError(f"bad requirement component {text!r}")
        parts.append(int(p))
    if len(parts) > 3:
        raise ValueError(f"bad requirement {text!r}")
    return parts, tuple(pre.split(".")) if pre else (), wildcard


def _comparator(op, parts, pre):
    """One comparator as a predicate on Version. Upper bounds are exclusive releases."""
    n = len(parts)
    if n == 0:
        return lambda v: True
    p = parts + [0] * (3 - n)
    base = Version(p[0], p[1], p[2], pre)

    def between(lo, hi):
        return lambda v: lo <= v and v < hi

    if op == "^":
        if n == 1:
            return between(base, Version(p[0] + 1, 0, 0))
        if p[0] > 0:
            return between(base, Version(p[0] + 1, 0, 0))
        if n == 2 or p[1] > 0:
            return between(base, Version(0, p[1] + 1, 0))
        return between(base, Version(0, 0, p[2] + 1))
    if op == "~":
        if n == 1:
            return between(base, Version(p[0] + 1, 0, 0))
        return between(base, Version(p[0], p[1] + 1, 0))
    if op == "=":
        if n == 3:
            return lambda v: v._key() == base._key()
        if n == 2:
            return between(base, Version(p[0], p[1] + 1, 0))
        return between(base, Version(p[0] + 1, 0, 0))
    if op == ">=":
        return lambda v: v >= base
    if op == ">":
        if n == 3:
            return lambda v: v > base
        nxt = Version(p[0], p[1] + 1, 0) if n == 2 else Version(p[0] + 1, 0, 0)
        return lambda v: v >= nxt
    if op == "<":
        return lambda v: v < base
    if op == "<=":
        if n == 3:
            return lambda v: v <= base
        nxt = Version(p[0], p[1] + 1, 0) if n == 2 else Version(p[0] + 1, 0, 0)
        return lambda v: v < nxt
    raise ValueError(op)


class Req:
    """A Cargo requirement: a conjunction of comparators."""

    def __init__(self, text: str):
        self.text = text
        self.comparators = []
        self.pre_triples = set()
        for raw in text.split(","):
            raw = raw.strip()
            if not raw or raw == "*":
                continue
            m = _CMP.match(raw)
            if not m:
                raise ValueError(f"unsupported requirement {text!r}")
            parts, pre, wildcard = _partial(m.group(2))
            op = m.group(1) or ("=" if wildcard else "^")
            if wildcard and op not in ("=", "^", "~"):
                raise ValueError(f"unsupported wildcard comparator {text!r}")
            if wildcard:
                op = "="
            if pre:
                self.pre_triples.add(tuple(parts + [0] * (3 - len(parts))))
            self.comparators.append(_comparator(op, parts, pre))

    def matches(self, v: Version) -> bool:
        if v.pre and v.triple not in self.pre_triples:
            return False
        return all(c(v) for c in self.comparators)

    def admits_next_patch(self, v: Version) -> bool:
        """Would a hypothetical next patch release of ``v`` satisfy this requirement?"""
        return self.matches(next_patch(Version(*v.triple)))


@lru_cache(maxsize=None)
def req(text: str) -> Req:
    return Req(text)


# --- OSV SEMVER ranges -----------------------------------------------------

def osv_affects(affected: dict, version: Version) -> bool:
    """Evaluate one OSV ``affected`` entry for a crates.io version."""
    if str(version) in set(affected.get("versions", [])):
        return True
    for rng in affected.get("ranges", []):
        if rng.get("type") not in ("SEMVER", "ECOSYSTEM"):
            continue
        events = rng.get("events", [])
        # Walk sorted events: introduced opens, fixed/last_affected closes.
        points = []
        for e in events:
            for kind in ("introduced", "fixed", "last_affected", "limit"):
                if kind in e:
                    val = e[kind]
                    v = Version(0, 0, 0) if val == "0" else parse_version(val)
                    points.append((v, kind))
        points.sort(key=lambda t: (t[0]._key(), {"introduced": 0, "fixed": 1, "last_affected": 2, "limit": 3}[t[1]]))
        inside = False
        for v, kind in points:
            if kind == "introduced":
                if version < v:
                    break
                inside = True
            elif kind == "fixed":
                if version < v:
                    break
                inside = False
            elif kind == "last_affected":
                if version <= v:
                    break
                inside = False
            elif kind == "limit":
                if version >= v:
                    inside = False
                break
        if inside:
            return True
    return False


# --- cfg() on x86_64-unknown-linux-gnu --------------------------------------

TARGET_TRIPLE = "x86_64-unknown-linux-gnu"
_CFG_VALUES = {
    "target_arch": {"x86_64"}, "target_os": {"linux"}, "target_family": {"unix"},
    "target_env": {"gnu"}, "target_vendor": {"unknown"}, "target_pointer_width": {"64"},
    "target_endian": {"little"}, "target_has_atomic": {"8", "16", "32", "64", "ptr"},
    "panic": {"unwind"}, "target_feature": {"sse", "sse2", "fxsr"},
}
_CFG_FLAGS = {"unix"}
_TOK = re.compile(r'\s*(?:(\()|(\))|(,)|(=)|("(?:[^"\\]|\\.)*")|([A-Za-z_][A-Za-z0-9_]*))')


def _tokens(text):
    pos = 0
    out = []
    while pos < len(text):
        m = _TOK.match(text, pos)
        if not m or m.end() == pos:
            if text[pos:].strip() == "":
                break
            raise ValueError(f"bad cfg {text!r}")
        pos = m.end()
        out.append(next(g for g in m.groups() if g is not None))
    return out


def _eval(tokens, i):
    tok = tokens[i]
    if tok in ("all", "any", "not") and i + 1 < len(tokens) and tokens[i + 1] == "(":
        i += 2
        vals = []
        while tokens[i] != ")":
            v, i = _eval(tokens, i)
            vals.append(v)
            if tokens[i] == ",":
                i += 1
        i += 1
        if tok == "all":
            return all(vals), i
        if tok == "any":
            return any(vals), i
        if len(vals) != 1:
            raise ValueError("not() takes one predicate")
        return not vals[0], i
    if i + 2 < len(tokens) and tokens[i + 1] == "=":
        value = tokens[i + 2].strip('"')
        return value in _CFG_VALUES.get(tok, set()), i + 3
    return tok in _CFG_FLAGS, i + 1


@lru_cache(maxsize=None)
def target_applies(target: str | None) -> bool:
    if target is None:
        return True
    t = target.strip()
    if t.startswith("cfg(") and t.endswith(")"):
        tokens = _tokens(t[4:-1])
        value, i = _eval(tokens, 0)
        if i != len(tokens):
            raise ValueError(f"trailing cfg tokens in {target!r}")
        return value
    return t == TARGET_TRIPLE
