"""Independent 3rd `.dcert` Referee (`Daoli-μCIC` wire & kernel verifier).

Zero-dependency pure Python 3.11 implementation (`-B -O` safe, zero `assert`,
zero `float`, zero unbounded recursion on deep ASTs/levels).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import IntEnum
import hashlib
import struct
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

DCERT_MAGIC = b"DCERT\x01"
DCERT_VERSION = 1
MAX_ARITY = 256
U64_MAX = (1 << 64) - 1
MAX_HEAP_BYTES = 128 * 1024 * 1024
DEFAULT_MAX_STEPS = 200_000
DEFAULT_MAX_LEVEL_BRANCHES = 4_096
DEFAULT_MAX_TRAVERSALS = 2_000_000
DEFAULT_MAX_DEPTH = 1_024
DEFAULT_MAX_ALLOC_BYTES = 32 * 1024 * 1024
CEILING_MAX_STEPS = 200_000_000
CEILING_MAX_LEVEL_BRANCHES = 16_777_216
CEILING_MAX_TRAVERSALS = 2_000_000_000
CEILING_MAX_DEPTH = 2_048
CEILING_MAX_ALLOC_BYTES = 1024 * 1024 * 1024


class KernelError(Exception):
    """Machine-readable kernel error aligned with `daoli-kernel` codes."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"{code} ({detail})" if detail else code)
        self.code = code
        self.detail = detail or code


class KernelBudget:
    """Shared resource budget across decoding, level branching, reduction, and checking."""

    def __init__(
        self,
        max_steps: int = 200_000,
        max_level_branches: int = 4_096,
        max_traversals: int = 2_000_000,
        max_alloc_bytes: int = 16 * 1024 * 1024,
        max_depth: int = 1024,
        alloc_probe: Optional[Callable[[], int]] = None,
    ) -> None:
        self.max_steps = max_steps
        self.steps = 0
        self.max_level_branches = max_level_branches
        self.level_branches = 0
        self.max_traversals = max_traversals
        self.traversals = 0
        self.max_alloc_bytes = max_alloc_bytes
        self.alloc_bytes = 0
        self.max_depth = max_depth
        self.alloc_probe = alloc_probe

    @classmethod
    def tight(
        cls,
        max_steps: int,
        max_level_branches: int,
        max_traversals: int,
        max_depth: int,
    ) -> KernelBudget:
        return cls(
            max_steps=max_steps,
            max_level_branches=max_level_branches,
            max_traversals=max_traversals,
            max_alloc_bytes=4 * 1024 * 1024,
            max_depth=max_depth,
        )

    def charge_step(self) -> None:
        self.steps += 1
        if self.steps > self.max_steps:
            raise KernelError("E-LIMIT:STEPS", "LimitSteps")

    def charge_level_branch(self) -> None:
        self.level_branches += 1
        if self.level_branches > self.max_level_branches:
            raise KernelError("E-LIMIT:LEVEL_BRANCH", "LimitLevelBranch")

    def charge_traversal(self) -> None:
        self.traversals += 1
        if self.traversals > self.max_traversals:
            raise KernelError("E-LIMIT:TRAVERSAL", "LimitTraversal")

    def charge_alloc(self, amount: int) -> None:
        if self.alloc_probe is not None and amount > self.alloc_probe():
            raise KernelError("E-LIMIT:MEMORY_BUDGET", "LimitMemoryBudget")
        self.alloc_bytes += amount
        if self.alloc_bytes > self.max_alloc_bytes:
            raise KernelError("E-LIMIT:MEMORY_BUDGET", "LimitMemoryBudget")

    def check_depth(self, depth: int) -> None:
        if depth > self.max_depth:
            raise KernelError("E-LIMIT:DEPTH", "LimitDepth")


# ---------- Taint Lattice ----------


class Stratum(IntEnum):
    S1 = 1
    S2 = 2
    S3 = 3
    U = 4

    @classmethod
    def from_u8(cls, v: int) -> Stratum:
        if v == 1:
            return cls.S1
        if v == 2:
            return cls.S2
        if v == 3:
            return cls.S3
        if v == 4:
            return cls.U
        raise KernelError("E-CERT-INVALID-TAG", f"CertInvalidTag {{ tag: {v} }}")

    def as_str(self) -> str:
        if self == Stratum.S1:
            return "S1"
        if self == Stratum.S2:
            return "S2"
        if self == Stratum.S3:
            return "S3"
        return "U"


def _stratum_rank(s: Stratum) -> int:
    if s == Stratum.S1:
        return 1
    if s == Stratum.S2:
        return 2
    if s == Stratum.S3:
        return 3
    return 255


@dataclass(frozen=True, slots=True)
class TaintEffect:
    """Firewall 2 taint lattice element (`offers` and `eff_vars` checked by subset)."""

    stratum: Stratum
    offers: frozenset[int]
    eff_vars: frozenset[int]

    @classmethod
    def clean_s1(cls) -> TaintEffect:
        return cls(Stratum.S1, frozenset(), frozenset())

    @classmethod
    def s2(cls, offers: Sequence[int]) -> TaintEffect:
        return cls(Stratum.S2, frozenset(offers), frozenset())

    @classmethod
    def reading_u(cls) -> TaintEffect:
        return cls(Stratum.U, frozenset(), frozenset())

    @classmethod
    def eff_var(cls, stratum: Stratum, var: int) -> TaintEffect:
        return cls(stratum, frozenset(), frozenset((var,)))

    def is_clean_s1(self) -> bool:
        return self.stratum == Stratum.S1 and not self.offers and not self.eff_vars

    def validate(self, eff_param_count: int) -> None:
        if self.stratum == Stratum.U:
            if self.offers or self.eff_vars:
                raise KernelError("E-READ-IMPORT", "ReadImport")
            return
        if self.stratum == Stratum.S1 and self.offers:
            raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")
        for v in self.eff_vars:
            if v >= eff_param_count:
                raise KernelError(
                    "E-KERNEL-EFF-SCOPE",
                    f"EffVarOutOfScope {{ var: {v}, scope: {eff_param_count} }}",
                )

    def forbid_reading_u(self) -> None:
        if self.stratum == Stratum.U:
            raise KernelError("E-READ-IMPORT", "ReadImport")

    def le_taint(self, rhs: TaintEffect) -> bool:
        if self.stratum == Stratum.U and rhs.stratum == Stratum.U:
            return True
        if self.stratum == Stratum.U or rhs.stratum == Stratum.U:
            return False
        return (
            _stratum_rank(self.stratum) <= _stratum_rank(rhs.stratum)
            and self.offers.issubset(rhs.offers)
            and self.eff_vars.issubset(rhs.eff_vars)
        )

    def join(self, rhs: TaintEffect) -> TaintEffect:
        if self.stratum == Stratum.U and rhs.stratum == Stratum.U:
            return TaintEffect.reading_u()
        if self.stratum == Stratum.U or rhs.stratum == Stratum.U:
            raise KernelError("E-READ-IMPORT", "ReadImport")
        s = (
            self.stratum
            if _stratum_rank(self.stratum) >= _stratum_rank(rhs.stratum)
            else rhs.stratum
        )
        offers = self.offers | rhs.offers
        eff_vars = self.eff_vars | rhs.eff_vars
        if s == Stratum.S1 and offers:
            s = Stratum.S2
        return TaintEffect(s, offers, eff_vars)

    def subst_eff_vars(self, args: Sequence[TaintEffect]) -> TaintEffect:
        if self.stratum == Stratum.U:
            raise KernelError("E-READ-IMPORT", "ReadImport")
        acc = TaintEffect(self.stratum, self.offers, frozenset())
        for v in self.eff_vars:
            if v >= len(args):
                raise KernelError(
                    "E-KERNEL-EFF-SCOPE",
                    f"EffVarOutOfScope {{ var: {v}, scope: {len(args)} }}",
                )
            arg = args[v]
            arg.forbid_reading_u()
            acc = acc.join(arg)
        return acc


# ---------- Symbolic Universe Levels ----------


class LevelKind(IntEnum):
    ZERO = 0
    SUCC = 1
    MAX = 2
    IMAX = 3
    PARAM = 4


class Level:
    """Universe level expression with iterative equality and zero recursion."""

    __slots__ = ("kind", "a", "b", "param")

    def __init__(
        self,
        kind: LevelKind,
        a: Optional[Level] = None,
        b: Optional[Level] = None,
        param: int = 0,
    ) -> None:
        self.kind = kind
        self.a = a
        self.b = b
        self.param = param

    @classmethod
    def zero(cls) -> Level:
        return cls(LevelKind.ZERO)

    @classmethod
    def one(cls) -> Level:
        return cls(LevelKind.SUCC, cls(LevelKind.ZERO))

    @classmethod
    def succ(cls, inner: Level) -> Level:
        return cls(LevelKind.SUCC, inner)

    @classmethod
    def max(cls, a: Level, b: Level) -> Level:
        return cls(LevelKind.MAX, a, b)

    @classmethod
    def imax(cls, a: Level, b: Level) -> Level:
        return cls(LevelKind.IMAX, a, b)

    @classmethod
    def param_lvl(cls, p: int) -> Level:
        return cls(LevelKind.PARAM, param=p)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Level):
            return False
        stack: List[Tuple[Level, Level]] = [(self, other)]
        while stack:
            l1, l2 = stack.pop()
            if l1 is l2:
                continue
            if l1.kind != l2.kind:
                return False
            if l1.kind == LevelKind.ZERO:
                continue
            if l1.kind == LevelKind.PARAM:
                if l1.param != l2.param:
                    return False
            elif l1.kind == LevelKind.SUCC:
                if l1.a is None or l2.a is None:
                    return False
                stack.append((l1.a, l2.a))
            else:
                if l1.a is None or l1.b is None or l2.a is None or l2.b is None:
                    return False
                stack.append((l1.b, l2.b))
                stack.append((l1.a, l2.a))
        return True

    def check_scope(self, param_count: int, budget: KernelBudget) -> None:
        stack: List[Tuple[Level, int]] = [(self, 0)]
        while stack:
            node, depth = stack.pop()
            budget.check_depth(depth)
            budget.charge_traversal()
            if node.kind == LevelKind.ZERO:
                continue
            if node.kind == LevelKind.PARAM:
                if node.param >= param_count:
                    raise KernelError(
                        "E-KERNEL-LEVEL-SCOPE",
                        f"LevelParamOutOfScope {{ param: {node.param}, scope: {param_count} }}",
                    )
            elif node.kind == LevelKind.SUCC:
                if node.a is not None:
                    stack.append((node.a, depth + 1))
            else:
                if node.b is not None:
                    stack.append((node.b, depth + 1))
                if node.a is not None:
                    stack.append((node.a, depth + 1))

    def subst(self, args: Sequence[Level], budget: KernelBudget) -> Level:
        stack: List[Tuple[int, object, int]] = [(0, self, 0)]
        vals: List[Level] = []
        while stack:
            op, payload, depth = stack.pop()
            if op == 0:
                node = payload  # type: ignore[assignment]
                if not isinstance(node, Level):
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                budget.check_depth(depth)
                budget.charge_traversal()
                if node.kind == LevelKind.ZERO:
                    vals.append(Level.zero())
                elif node.kind == LevelKind.PARAM:
                    if node.param >= len(args):
                        raise KernelError(
                            "E-KERNEL-LEVEL-SCOPE",
                            f"LevelParamOutOfScope {{ param: {node.param}, scope: {len(args)} }}",
                        )
                    budget.charge_alloc(32)
                    vals.append(args[node.param])
                elif node.kind == LevelKind.SUCC:
                    stack.append((1, None, depth))
                    if node.a is not None:
                        stack.append((0, node.a, depth + 1))
                elif node.kind == LevelKind.MAX:
                    stack.append((2, None, depth))
                    if node.b is not None:
                        stack.append((0, node.b, depth + 1))
                    if node.a is not None:
                        stack.append((0, node.a, depth + 1))
                else:
                    stack.append((3, None, depth))
                    if node.b is not None:
                        stack.append((0, node.b, depth + 1))
                    if node.a is not None:
                        stack.append((0, node.a, depth + 1))
            elif op == 1:
                if not vals:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                inner = vals.pop()
                budget.charge_alloc(24)
                vals.append(Level.succ(inner))
            elif op == 2:
                if len(vals) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                vb = vals.pop()
                va = vals.pop()
                budget.charge_alloc(32)
                vals.append(Level.max(va, vb))
            else:
                if len(vals) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                vb = vals.pop()
                va = vals.pop()
                budget.charge_alloc(32)
                vals.append(Level.imax(va, vb))
        if not vals:
            raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
        return vals.pop()

    def collect_params(self, out: Set[int], budget: KernelBudget) -> None:
        stack: List[Tuple[Level, int]] = [(self, 0)]
        while stack:
            node, depth = stack.pop()
            budget.check_depth(depth)
            budget.charge_traversal()
            if node.kind == LevelKind.ZERO:
                continue
            if node.kind == LevelKind.PARAM:
                out.add(node.param)
            elif node.kind == LevelKind.SUCC:
                if node.a is not None:
                    stack.append((node.a, depth + 1))
            else:
                if node.b is not None:
                    stack.append((node.b, depth + 1))
                if node.a is not None:
                    stack.append((node.a, depth + 1))


class _NormLevel:
    __slots__ = ("const_offset", "params")

    def __init__(self, const_offset: int, params: Dict[int, int]) -> None:
        self.const_offset = const_offset
        self.params = params

    @classmethod
    def zero(cls) -> _NormLevel:
        return cls(0, {})

    @classmethod
    def param(cls, p: int, offset: int) -> _NormLevel:
        return cls(0, {p: offset})

    def succ(self) -> _NormLevel:
        new_const = self.const_offset + 1
        if new_const > U64_MAX:
            raise KernelError("E-LIMIT:LEVEL_OVERFLOW", "LevelOverflow")
        new_params: Dict[int, int] = {}
        for p, k in self.params.items():
            nk = k + 1
            if nk > U64_MAX:
                raise KernelError("E-LIMIT:LEVEL_OVERFLOW", "LevelOverflow")
            new_params[p] = nk
        return _NormLevel(new_const, new_params)

    def max(self, other: _NormLevel) -> _NormLevel:
        const_off = (
            other.const_offset
            if other.const_offset > self.const_offset
            else self.const_offset
        )
        merged = dict(self.params)
        for p, k in other.params.items():
            cur = merged.get(p)
            if cur is None or k > cur:
                merged[p] = k
        return _NormLevel(const_off, merged)

    def min_value(self) -> int:
        m = self.const_offset
        for k in self.params.values():
            if k > m:
                m = k
        return m

    def is_always_zero(self) -> bool:
        return self.const_offset == 0 and not self.params

    def leq(self, rhs: _NormLevel) -> bool:
        if self.const_offset > rhs.min_value():
            return False
        for p, k in self.params.items():
            m = rhs.params.get(p)
            if m is None or k > m:
                return False
        return True


def _collect_imax_rhs_params(
    root: Level, out: Set[int], budget: KernelBudget
) -> None:
    stack: List[Tuple[Level, int, bool]] = [(root, 0, False)]
    while stack:
        node, depth, in_rhs = stack.pop()
        budget.check_depth(depth)
        budget.charge_traversal()
        if node.kind == LevelKind.ZERO:
            continue
        if node.kind == LevelKind.PARAM:
            if in_rhs:
                out.add(node.param)
        elif node.kind == LevelKind.SUCC:
            if node.a is not None:
                stack.append((node.a, depth + 1, in_rhs))
        elif node.kind == LevelKind.MAX:
            if node.b is not None:
                stack.append((node.b, depth + 1, in_rhs))
            if node.a is not None:
                stack.append((node.a, depth + 1, in_rhs))
        else:
            if node.b is not None:
                stack.append((node.b, depth + 1, True))
            if node.a is not None:
                stack.append((node.a, depth + 1, in_rhs))


def _eval_branch(
    root: Level,
    branch_index: Dict[int, int],
    mask: int,
    budget: KernelBudget,
) -> _NormLevel:
    stack: List[Tuple[int, Optional[Level], int]] = [(0, root, 0)]
    vals: List[_NormLevel] = []
    while stack:
        op, node, depth = stack.pop()
        if op == 0:
            if node is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            budget.check_depth(depth)
            budget.charge_traversal()
            if node.kind == LevelKind.ZERO:
                vals.append(_NormLevel.zero())
            elif node.kind == LevelKind.PARAM:
                pos = branch_index.get(node.param)
                if pos is not None:
                    if ((mask >> pos) & 1) == 0:
                        vals.append(_NormLevel.zero())
                    else:
                        vals.append(_NormLevel.param(node.param, 1))
                else:
                    vals.append(_NormLevel.param(node.param, 0))
            elif node.kind == LevelKind.SUCC:
                stack.append((1, None, depth))
                stack.append((0, node.a, depth + 1))
            elif node.kind == LevelKind.MAX:
                stack.append((2, None, depth))
                stack.append((0, node.b, depth + 1))
                stack.append((0, node.a, depth + 1))
            else:
                stack.append((3, None, depth))
                stack.append((0, node.b, depth + 1))
                stack.append((0, node.a, depth + 1))
        elif op == 1:
            if not vals:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            vals.append(vals.pop().succ())
        elif op == 2:
            if len(vals) < 2:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            vb = vals.pop()
            va = vals.pop()
            vals.append(va.max(vb))
        else:
            if len(vals) < 2:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            vb = vals.pop()
            va = vals.pop()
            if vb.is_always_zero():
                vals.append(_NormLevel.zero())
            else:
                vals.append(va.max(vb))
    if not vals:
        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
    return vals.pop()


def _prepare_branch_params(
    a: Level, b: Optional[Level], budget: KernelBudget
) -> List[int]:
    pset: Set[int] = set()
    _collect_imax_rhs_params(a, pset, budget)
    if b is not None:
        _collect_imax_rhs_params(b, pset, budget)
    params = sorted(pset)
    if len(params) >= 63:
        raise KernelError("E-LIMIT:LEVEL_BRANCH", "LimitLevelBranch")
    return params


def _compare_branches(
    a: Level, b: Level, equality: bool, budget: KernelBudget
) -> bool:
    params = _prepare_branch_params(a, b, budget)
    branch_index = {p: i for i, p in enumerate(params)}
    count = 1 << len(params)
    for mask in range(count):
        if mask > 0:
            budget.charge_level_branch()
        na = _eval_branch(a, branch_index, mask, budget)
        nb = _eval_branch(b, branch_index, mask, budget)
        if not na.leq(nb) or (equality and not nb.leq(na)):
            return False
    return True


def level_leq(a: Level, b: Level, budget: KernelBudget) -> bool:
    return _compare_branches(a, b, False, budget)


def _level_structurally_eq(
    a: Level, b: Level, budget: KernelBudget
) -> bool:
    stack: List[Tuple[Level, Level, int]] = []
    cur_a = a
    cur_b = b
    depth = 0
    while True:
        budget.check_depth(depth)
        budget.charge_traversal()
        if cur_a.kind == LevelKind.ZERO and cur_b.kind == LevelKind.ZERO:
            pass
        elif cur_a.kind == LevelKind.PARAM and cur_b.kind == LevelKind.PARAM:
            if cur_a.param != cur_b.param:
                return False
        elif cur_a.kind == LevelKind.SUCC and cur_b.kind == LevelKind.SUCC:
            if cur_a.a is None or cur_b.a is None:
                return False
            cur_a = cur_a.a
            cur_b = cur_b.a
            depth += 1
            continue
        elif (cur_a.kind == LevelKind.MAX and cur_b.kind == LevelKind.MAX) or (
            cur_a.kind == LevelKind.IMAX and cur_b.kind == LevelKind.IMAX
        ):
            if (
                cur_a.a is None
                or cur_a.b is None
                or cur_b.a is None
                or cur_b.b is None
            ):
                return False
            stack.append((cur_a.b, cur_b.b, depth + 1))
            cur_a = cur_a.a
            cur_b = cur_b.a
            depth += 1
            continue
        else:
            return False
        if not stack:
            return True
        cur_a, cur_b, depth = stack.pop()


def level_eq(a: Level, b: Level, budget: KernelBudget) -> bool:
    if (a.kind == LevelKind.ZERO and b.kind == LevelKind.SUCC) or (
        a.kind == LevelKind.SUCC and b.kind == LevelKind.ZERO
    ):
        budget.charge_traversal()
        return False
    if _level_structurally_eq(a, b, budget):
        return True
    return _compare_branches(a, b, True, budget)


def level_can_be_zero(lvl: Level, budget: KernelBudget) -> bool:
    params = _prepare_branch_params(lvl, None, budget)
    branch_index = {p: i for i, p in enumerate(params)}
    count = 1 << len(params)
    for mask in range(count):
        if mask > 0:
            budget.charge_level_branch()
        nl = _eval_branch(lvl, branch_index, mask, budget)
        if nl.min_value() == 0:
            return True
    return False


def level_is_always_zero(lvl: Level, budget: KernelBudget) -> bool:
    return level_eq(lvl, Level.zero(), budget)


def check_constraints_acyclic(
    constraints: Sequence[Tuple[int, Level]], budget: KernelBudget
) -> None:
    adj: Dict[int, Set[int]] = {}
    for lhs, rhs in constraints:
        deps: Set[int] = set()
        rhs.collect_params(deps, budget)
        adj.setdefault(lhs, set()).update(deps)
    color: Dict[int, int] = {}
    for root in sorted(adj.keys()):
        if color.get(root, 0) != 0:
            continue
        stack: List[Tuple[int, bool]] = [(root, False)]
        while stack:
            node, exiting = stack.pop()
            budget.charge_traversal()
            if exiting:
                color[node] = 2
                continue
            state = color.get(node, 0)
            if state == 2:
                continue
            if state == 1:
                raise KernelError("E-KERNEL-LEVEL-CYCLE", "LevelCycle")
            color[node] = 1
            stack.append((node, True))
            neighbors = adj.get(node)
            if neighbors is not None:
                for n in sorted(neighbors):
                    ns = color.get(n, 0)
                    if ns == 1:
                        raise KernelError("E-KERNEL-LEVEL-CYCLE", "LevelCycle")
                    if ns == 0:
                        stack.append((n, False))


# ---------- 7-Constructor Terms ----------


class RoleSlot(IntEnum):
    ANY = 0
    PREMISE = 1
    WITNESS = 2
    DOMAIN = 3
    VALUE = 4
    PROOF = 5
    MOTIVE = 6
    ELIM = 7

    @classmethod
    def from_u8(cls, v: int) -> RoleSlot:
        if 0 <= v <= 7:
            return cls(v)
        raise KernelError("E-CERT-INVALID-TAG", f"CertInvalidTag {{ tag: {v} }}")


# Read-only Wall 3 consumer metadata (matching M3A `UCICLowering.lean` `ConstId 1..23` & `RoleSlot` 23->11->8).
# Frozen `DCERT\x01` verification rules above/below remain 100% unchanged.
WALL3_COMBINATOR_SYMBOLS: Dict[int, Tuple[str, str]] = {
    1: ("Core.Root", "leaf"),
    2: ("K1.Pi", "K_1"),
    3: ("K1.Lam", "K_1"),
    4: ("K1.App", "K_1"),
    5: ("K1.Let", "K_1"),
    6: ("K2.SigmaRefine", "K_2"),
    7: ("K2.Restrict", "K_2"),
    8: ("K2.ProjDom", "K_2"),
    9: ("K2.ProjCod", "K_2"),
    10: ("K3.Prod", "K_3"),
    11: ("K3.Meet", "K_3"),
    12: ("K3.Swap", "K_3"),
    13: ("K4.ContextEq", "K_4"),
    14: ("K4.ExactSummary", "K_4"),
    15: ("K4.FiberPin", "K_4"),
    16: ("K4.OpSeq", "K_4"),
    17: ("K5.Lfp", "K_5"),
    18: ("K5.Gfp", "K_5"),
    19: ("K5.Box", "K_5"),
    20: ("K5.Reach", "K_5"),
    21: ("K6a.MonitorFW1", "K_6a"),
    22: ("K6b.OfferFW2", "K_6b"),
    23: ("K6c.QuoteWall4", "K_6c"),
}

ROLE_SLOT_23_TO_11: Dict[str, str] = {
    "subject": "subject",
    "head": "subject",
    "agent": "agent",
    "src": "agent",
    "left": "agent",
    "patient": "patient",
    "dst": "patient",
    "right": "patient",
    "arg": "patient",
    "value": "patient",
    "means": "means",
    "target": "target",
    "live": "context",
    "ctx": "context",
    "mod": "context",
    "rel": "rel",
    "step_rel": "rel",
    "scale": "scale",
    "domain": "domain",
    "summary": "result",
    "result": "result",
    "pred": "body",
    "body": "body",
}

ROLE_SLOT_11_TO_8: Dict[str, RoleSlot] = {
    "body": RoleSlot.ANY,
    "context": RoleSlot.PREMISE,
    "agent": RoleSlot.WITNESS,
    "domain": RoleSlot.DOMAIN,
    "patient": RoleSlot.VALUE,
    "means": RoleSlot.PROOF,
    "target": RoleSlot.MOTIVE,
    "result": RoleSlot.ELIM,
    "subject": RoleSlot.DOMAIN,
    "rel": RoleSlot.PREMISE,
    "scale": RoleSlot.DOMAIN,
}

ROLE_SLOT_8_TO_11: Dict[RoleSlot, str] = {
    RoleSlot.ANY: "body",
    RoleSlot.PREMISE: "context",
    RoleSlot.WITNESS: "agent",
    RoleSlot.DOMAIN: "domain",
    RoleSlot.VALUE: "patient",
    RoleSlot.PROOF: "means",
    RoleSlot.MOTIVE: "target",
    RoleSlot.ELIM: "result",
}


def restore_role_slot_11(kernel_role: RoleSlot, sub_tag: str = "primary") -> str:
    """Lossless restoration from `(RoleSlot, RoleSubTag)` back to all 11 CGG role slots."""
    if kernel_role == RoleSlot.DOMAIN and sub_tag == "subjectSub":
        return "subject"
    if kernel_role == RoleSlot.PREMISE and sub_tag == "relSub":
        return "rel"
    if kernel_role == RoleSlot.DOMAIN and sub_tag == "scaleSub":
        return "scale"
    return ROLE_SLOT_8_TO_11[kernel_role]


class TermKind(IntEnum):
    SORT = 0
    VAR = 1
    CONST = 2
    PI = 3
    LAM = 4
    APP = 5
    LET = 6


class Term:
    """Strictly 7-constructor de Bruijn Term with iterative operations."""

    __slots__ = (
        "kind",
        "level",
        "index",
        "cid",
        "levels",
        "effs",
        "role",
        "eff1",
        "eff2",
        "t1",
        "t2",
        "t3",
    )

    def __init__(
        self,
        kind: TermKind,
        *,
        level: Optional[Level] = None,
        index: int = 0,
        cid: int = 0,
        levels: Tuple[Level, ...] = (),
        effs: Tuple[TaintEffect, ...] = (),
        role: RoleSlot = RoleSlot.ANY,
        eff1: Optional[TaintEffect] = None,
        eff2: Optional[TaintEffect] = None,
        t1: Optional[Term] = None,
        t2: Optional[Term] = None,
        t3: Optional[Term] = None,
    ) -> None:
        self.kind = kind
        self.level = level
        self.index = index
        self.cid = cid
        self.levels = levels
        self.effs = effs
        self.role = role
        self.eff1 = eff1
        self.eff2 = eff2
        self.t1 = t1
        self.t2 = t2
        self.t3 = t3

    @classmethod
    def sort(cls, lvl: Level) -> Term:
        return cls(TermKind.SORT, level=lvl)

    @classmethod
    def prop(cls) -> Term:
        return cls(TermKind.SORT, level=Level.zero())

    @classmethod
    def type0(cls) -> Term:
        return cls(TermKind.SORT, level=Level.one())

    @classmethod
    def var(cls, i: int) -> Term:
        return cls(TermKind.VAR, index=i)

    @classmethod
    def const(
        cls,
        cid: int,
        levels: Sequence[Level] = (),
        effs: Sequence[TaintEffect] = (),
    ) -> Term:
        return cls(
            TermKind.CONST, cid=cid, levels=tuple(levels), effs=tuple(effs)
        )

    @classmethod
    def pi(
        cls,
        role: RoleSlot,
        dom_eff: TaintEffect,
        latent_eff: TaintEffect,
        dom: Term,
        cod: Term,
    ) -> Term:
        return cls(
            TermKind.PI, role=role, eff1=dom_eff, eff2=latent_eff, t1=dom, t2=cod
        )

    @classmethod
    def lam(
        cls,
        role: RoleSlot,
        dom_eff: TaintEffect,
        capture_eff: TaintEffect,
        dom: Term,
        body: Term,
    ) -> Term:
        return cls(
            TermKind.LAM,
            role=role,
            eff1=dom_eff,
            eff2=capture_eff,
            t1=dom,
            t2=body,
        )

    @classmethod
    def app(cls, fn: Term, arg: Term) -> Term:
        return cls(TermKind.APP, t1=fn, t2=arg)

    @classmethod
    def let_in(cls, dom: Term, val: Term, body: Term) -> Term:
        return cls(TermKind.LET, t1=dom, t2=val, t3=body)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Term):
            return False
        stack: List[Tuple[Term, Term]] = [(self, other)]
        while stack:
            a, b = stack.pop()
            if a is b:
                continue
            if a.kind != b.kind:
                return False
            k = a.kind
            if k == TermKind.SORT:
                if a.level != b.level:
                    return False
            elif k == TermKind.VAR:
                if a.index != b.index:
                    return False
            elif k == TermKind.CONST:
                if (
                    a.cid != b.cid
                    or a.effs != b.effs
                    or len(a.levels) != len(b.levels)
                ):
                    return False
                for la, lb in zip(a.levels, b.levels):
                    if la != lb:
                        return False
            elif k in (TermKind.PI, TermKind.LAM):
                if (
                    a.role != b.role
                    or a.eff1 != b.eff1
                    or a.eff2 != b.eff2
                    or a.t1 is None
                    or a.t2 is None
                    or b.t1 is None
                    or b.t2 is None
                ):
                    return False
                stack.append((a.t2, b.t2))
                stack.append((a.t1, b.t1))
            elif k == TermKind.APP:
                if (
                    a.t1 is None
                    or a.t2 is None
                    or b.t1 is None
                    or b.t2 is None
                ):
                    return False
                stack.append((a.t2, b.t2))
                stack.append((a.t1, b.t1))
            else:
                if (
                    a.t1 is None
                    or a.t2 is None
                    or a.t3 is None
                    or b.t1 is None
                    or b.t2 is None
                    or b.t3 is None
                ):
                    return False
                stack.append((a.t3, b.t3))
                stack.append((a.t2, b.t2))
                stack.append((a.t1, b.t1))
        return True

    def _rewrite(
        self,
        cutoff: int,
        *,
        var_fn=None,
        inst: Optional[Tuple[Sequence[Level], Sequence[TaintEffect]]] = None,
        budget: KernelBudget,
    ) -> Term:
        # frame ops: 0=Visit(node, cut, depth), 1=BuildPi, 2=BuildLam, 3=BuildApp, 4=BuildLet
        stack: List[Tuple[int, object, int, int]] = [(0, self, cutoff, 0)]
        vals: List[Term] = []

        def map_eff(eff: TaintEffect) -> TaintEffect:
            if inst is None:
                return eff
            return eff.subst_eff_vars(inst[1])

        while stack:
            op, payload, cut, depth = stack.pop()
            if op == 0:
                node = payload
                if not isinstance(node, Term):
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                budget.check_depth(depth)
                budget.charge_traversal()
                k = node.kind
                if k == TermKind.SORT:
                    lvl = node.level
                    if lvl is None:
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    if inst is not None:
                        new_lvl = lvl.subst(inst[0], budget)
                    else:
                        budget.charge_alloc(24)
                        new_lvl = lvl
                    vals.append(Term.sort(new_lvl))
                elif k == TermKind.VAR:
                    if var_fn is not None:
                        vals.append(var_fn(node.index, cut, budget))
                    else:
                        vals.append(Term.var(node.index))
                elif k == TermKind.CONST:
                    budget.charge_alloc(
                        32 + (len(node.levels) + len(node.effs)) * 24
                    )
                    if inst is not None:
                        new_lvls = tuple(
                            l.subst(inst[0], budget) for l in node.levels
                        )
                        new_effs = tuple(map_eff(e) for e in node.effs)
                        vals.append(Term.const(node.cid, new_lvls, new_effs))
                    else:
                        vals.append(
                            Term.const(node.cid, node.levels, node.effs)
                        )
                elif k == TermKind.PI:
                    if (
                        node.eff1 is None
                        or node.eff2 is None
                        or node.t1 is None
                        or node.t2 is None
                    ):
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    stack.append(
                        (
                            1,
                            (node.role, map_eff(node.eff1), map_eff(node.eff2)),
                            cut,
                            depth,
                        )
                    )
                    stack.append((0, node.t2, cut + 1, depth + 1))
                    stack.append((0, node.t1, cut, depth + 1))
                elif k == TermKind.LAM:
                    if (
                        node.eff1 is None
                        or node.eff2 is None
                        or node.t1 is None
                        or node.t2 is None
                    ):
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    stack.append(
                        (
                            2,
                            (node.role, map_eff(node.eff1), map_eff(node.eff2)),
                            cut,
                            depth,
                        )
                    )
                    stack.append((0, node.t2, cut + 1, depth + 1))
                    stack.append((0, node.t1, cut, depth + 1))
                elif k == TermKind.APP:
                    if node.t1 is None or node.t2 is None:
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    stack.append((3, None, cut, depth))
                    stack.append((0, node.t2, cut, depth + 1))
                    stack.append((0, node.t1, cut, depth + 1))
                else:
                    if node.t1 is None or node.t2 is None or node.t3 is None:
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    stack.append((4, None, cut, depth))
                    stack.append((0, node.t3, cut + 1, depth + 1))
                    stack.append((0, node.t2, cut, depth + 1))
                    stack.append((0, node.t1, cut, depth + 1))
            elif op == 1:
                if len(vals) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                cod = vals.pop()
                dom = vals.pop()
                role, de, le = payload  # type: ignore[misc]
                budget.charge_alloc(64)
                vals.append(Term.pi(role, de, le, dom, cod))
            elif op == 2:
                if len(vals) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                body = vals.pop()
                dom = vals.pop()
                role, de, ce = payload  # type: ignore[misc]
                budget.charge_alloc(64)
                vals.append(Term.lam(role, de, ce, dom, body))
            elif op == 3:
                if len(vals) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                arg = vals.pop()
                fn = vals.pop()
                budget.charge_alloc(32)
                vals.append(Term.app(fn, arg))
            else:
                if len(vals) < 3:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                body = vals.pop()
                val = vals.pop()
                dom = vals.pop()
                budget.charge_alloc(48)
                vals.append(Term.let_in(dom, val, body))
        if not vals:
            raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
        return vals.pop()

    def shift(self, amount: int, cutoff: int, budget: KernelBudget) -> Term:
        def _var_shift(i: int, depth: int, _b: KernelBudget) -> Term:
            if i >= depth and (i - depth) >= cutoff:
                idx = i + amount
                if idx > 0xFFFFFFFF:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                return Term.var(idx)
            return Term.var(i)

        return self._rewrite(0, var_fn=_var_shift, budget=budget)

    def rewrite_vars(self, cutoff: int, budget: KernelBudget, fn) -> Term:
        return self._rewrite(cutoff, var_fn=fn, budget=budget)

    def clone_budgeted(self, budget: KernelBudget) -> Term:
        return self.shift(0, 0, budget)

    def subst_top(self, arg: Term, budget: KernelBudget) -> Term:
        def _subst(i: int, depth: int, b: KernelBudget) -> Term:
            if i == depth:
                return arg.shift(depth, 0, b)
            return Term.var(i - 1 if i > depth else i)

        return self._rewrite(0, var_fn=_subst, budget=budget)

    def inst_levels_and_effs(
        self,
        levels: Sequence[Level],
        effs: Sequence[TaintEffect],
        budget: KernelBudget,
    ) -> Term:
        return self._rewrite(0, inst=(levels, effs), budget=budget)

    def collect_free_vars(self, budget: KernelBudget) -> Set[int]:
        out: Set[int] = set()
        stack: List[Tuple[Term, int, int]] = [(self, 0, 0)]
        while stack:
            node, bdepth, depth = stack.pop()
            budget.check_depth(depth)
            budget.charge_traversal()
            k = node.kind
            if k in (TermKind.SORT, TermKind.CONST):
                continue
            if k == TermKind.VAR:
                if node.index >= bdepth:
                    out.add(node.index - bdepth)
            elif k in (TermKind.PI, TermKind.LAM):
                if node.t2 is not None:
                    stack.append((node.t2, bdepth + 1, depth + 1))
                if node.t1 is not None:
                    stack.append((node.t1, bdepth, depth + 1))
            elif k == TermKind.APP:
                if node.t2 is not None:
                    stack.append((node.t2, bdepth, depth + 1))
                if node.t1 is not None:
                    stack.append((node.t1, bdepth, depth + 1))
            else:
                if node.t3 is not None:
                    stack.append((node.t3, bdepth + 1, depth + 1))
                if node.t2 is not None:
                    stack.append((node.t2, bdepth, depth + 1))
                if node.t1 is not None:
                    stack.append((node.t1, bdepth, depth + 1))
        return out

    def unfold_apps(self, budget: KernelBudget) -> Tuple[Term, List[Term]]:
        cur = self
        rev_args: List[Term] = []
        depth = 0
        while cur.kind == TermKind.APP:
            depth += 1
            budget.check_depth(depth)
            budget.charge_traversal()
            if cur.t1 is None or cur.t2 is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            rev_args.append(cur.t2)
            cur = cur.t1
        rev_args.reverse()
        return cur, rev_args

    @staticmethod
    def mk_apps(
        head: Term, args: Sequence[Term], budget: KernelBudget
    ) -> Term:
        cur = head
        for a in args:
            budget.charge_alloc(32)
            cur = Term.app(cur, a)
        return cur


# ---------- Declarations & Environment ----------


class Totality(IntEnum):
    TOTAL = 0
    PARTIAL = 1


@dataclass(frozen=True, slots=True)
class CtorInput:
    id: int
    name: str
    ty: Term


@dataclass(frozen=True, slots=True)
class InductiveInput:
    id: int
    name: str
    level_params: int
    eff_params: int
    declared_eff: TaintEffect
    num_params: int
    mutual_count: int
    ty: Term
    ctors: Tuple[CtorInput, ...]
    rec_id: int
    rec_name: str
    level_constraints: Tuple[Tuple[int, Level], ...]


@dataclass(frozen=True, slots=True)
class DeclDef:
    id: int
    name: str
    level_params: int
    eff_params: int
    declared_eff: TaintEffect
    totality: Totality
    ty: Term
    val: Term
    transparent: bool
    level_constraints: Tuple[Tuple[int, Level], ...]


@dataclass(frozen=True, slots=True)
class DeclThm:
    id: int
    name: str
    level_params: int
    eff_params: int
    declared_eff: TaintEffect
    totality: Totality
    ty: Term
    proof: Term
    level_constraints: Tuple[Tuple[int, Level], ...]


@dataclass(frozen=True, slots=True)
class DeclInductive:
    ind: InductiveInput


@dataclass(frozen=True, slots=True)
class DeclOffer:
    id: int
    name: str
    summary: str
    has_lean_anchors: bool


@dataclass(frozen=True, slots=True)
class DeclReading:
    id: int
    name: str
    summary: str


DeclInput = DeclDef | DeclThm | DeclInductive | DeclOffer | DeclReading


@dataclass(frozen=True, slots=True)
class RecFieldInfo:
    field_idx: int
    binder_count: int
    binders: Tuple[Tuple[RoleSlot, TaintEffect, TaintEffect, Term], ...]
    target_indices: Tuple[Term, ...]


@dataclass(frozen=True, slots=True)
class CtorInfo:
    ind_id: int
    ctor_idx: int
    num_params: int
    num_fields: int
    fields: Tuple[Tuple[RoleSlot, TaintEffect, TaintEffect, Term], ...]
    rec_fields: Tuple[RecFieldInfo, ...]
    ret_indices: Tuple[Term, ...]


@dataclass(frozen=True, slots=True)
class InductiveInfo:
    num_params: int
    num_indices: int
    result_level: Level
    allows_large_elim: bool
    ctor_ids: Tuple[int, ...]
    rec_id: int


@dataclass(frozen=True, slots=True)
class RecInfo:
    ind_id: int
    num_params: int
    num_indices: int
    num_minors: int
    allows_large_elim: bool
    major_arg_pos: int
    ctor_ids: Tuple[int, ...]


@dataclass(frozen=True, slots=True)
class KindDef:
    val: Term
    transparent: bool


@dataclass(frozen=True, slots=True)
class KindThm:
    proof: Term


@dataclass(frozen=True, slots=True)
class KindInductive:
    info: InductiveInfo


@dataclass(frozen=True, slots=True)
class KindCtor:
    info: CtorInfo


@dataclass(frozen=True, slots=True)
class KindRecursor:
    info: RecInfo


DeclKind = KindDef | KindThm | KindInductive | KindCtor | KindRecursor


@dataclass(frozen=True, slots=True)
class Decl:
    id: int
    name: str
    level_params: int
    level_constraints: Tuple[Tuple[int, Level], ...]
    eff_params: int
    declared_eff: TaintEffect
    ty: Term
    kind: DeclKind


@dataclass(frozen=True, slots=True)
class LocalEntry:
    ty: Term
    eff: TaintEffect
    val: Optional[Term] = None


def _check_parameters(
    levels: int,
    effects: int,
    constraints: Sequence[Tuple[int, Level]],
    budget: KernelBudget,
) -> int:
    if levels > MAX_ARITY or effects > MAX_ARITY:
        raise KernelError("E-LIMIT:MEMORY_BUDGET", "LimitMemoryBudget")
    start = budget.traversals
    for param, rhs in constraints:
        Level.param_lvl(param).check_scope(levels, budget)
        rhs.check_scope(levels, budget)
    copy_bytes = (budget.traversals - start) * 24
    check_constraints_acyclic(constraints, budget)
    return copy_bytes


# ---------- Type Checking, WHNF, Conversion ----------


def scan_term_taint_and_scope(
    env: Env,
    term: Term,
    caller_id: int,
    level_params: int,
    eff_params: int,
    allow_self: Optional[int],
    budget: KernelBudget,
) -> TaintEffect:
    acc = TaintEffect.clean_s1()
    stack: List[Tuple[Term, int]] = [(term, 0)]
    while stack:
        node, depth = stack.pop()
        budget.check_depth(depth)
        budget.charge_traversal()
        k = node.kind
        if k == TermKind.SORT:
            if node.level is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            node.level.check_scope(level_params, budget)
        elif k == TermKind.VAR:
            continue
        elif k == TermKind.CONST:
            for l in node.levels:
                l.check_scope(level_params, budget)
            for e in node.effs:
                e.validate(eff_params)
                e.forbid_reading_u()
                acc = acc.join(e)
            decl = env.get(node.cid)
            if decl is None:
                if allow_self is not None and node.cid == allow_self:
                    raise KernelError(
                        "E-KERNEL-UNKNOWN-CONST",
                        f"UnknownConst {{ id: {node.cid} }}",
                    )
                if node.cid >= caller_id:
                    raise KernelError(
                        "E-KERNEL-FORWARD-REF",
                        f"ForwardConstRef {{ caller: {caller_id}, target: {node.cid} }}",
                    )
                raise KernelError(
                    "E-KERNEL-UNKNOWN-CONST",
                    f"UnknownConst {{ id: {node.cid} }}",
                )
            if len(node.levels) != decl.level_params:
                raise KernelError(
                    "E-KERNEL-LEVEL-ARITY",
                    f"LevelArityMismatch {{ expected: {decl.level_params}, got: {len(node.levels)} }}",
                )
            if len(node.effs) != decl.eff_params:
                raise KernelError(
                    "E-KERNEL-EFF-ARITY",
                    f"EffArityMismatch {{ expected: {decl.eff_params}, got: {len(node.effs)} }}",
                )
            inst_eff = decl.declared_eff.subst_eff_vars(node.effs)
            inst_eff.forbid_reading_u()
            acc = acc.join(inst_eff)
        elif k in (TermKind.PI, TermKind.LAM):
            if (
                node.eff1 is None
                or node.eff2 is None
                or node.t1 is None
                or node.t2 is None
            ):
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            node.eff1.validate(eff_params)
            node.eff1.forbid_reading_u()
            node.eff2.validate(eff_params)
            node.eff2.forbid_reading_u()
            acc = acc.join(node.eff1)
            acc = acc.join(node.eff2)
            stack.append((node.t2, depth + 1))
            stack.append((node.t1, depth + 1))
        elif k == TermKind.APP:
            if node.t1 is None or node.t2 is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            stack.append((node.t2, depth + 1))
            stack.append((node.t1, depth + 1))
        else:
            if node.t1 is None or node.t2 is None or node.t3 is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            stack.append((node.t3, depth + 1))
            stack.append((node.t2, depth + 1))
            stack.append((node.t1, depth + 1))
    return acc


def _build_rec_ih_callback(
    rec_id: int,
    rec_lvls: Tuple[Level, ...],
    rec_effs: Tuple[TaintEffect, ...],
    declared_eff: TaintEffect,
    rec_prefix: Sequence[Term],
    ctor_args: Sequence[Term],
    num_params: int,
    rf: RecFieldInfo,
    budget: KernelBudget,
) -> Term:
    bc = rf.binder_count
    sub_count = num_params + rf.field_idx

    def subst_prefix(t: Term, kept_inner: int) -> Term:
        inst = t.inst_levels_and_effs(rec_lvls, rec_effs, budget)

        def _rw(index: int, depth: int, b: KernelBudget) -> Term:
            if index < depth:
                return Term.var(index)
            rel = index - depth
            if rel < sub_count:
                return ctor_args[sub_count - 1 - rel].shift(depth, 0, b)
            return Term.var(index - sub_count)

        return inst.rewrite_vars(kept_inner, budget, _rw)

    rec_args: List[Term] = [pa.shift(bc, 0, budget) for pa in rec_prefix]
    for tidx in rf.target_indices:
        rec_args.append(subst_prefix(tidx, bc))
    field_val = ctor_args[num_params + rf.field_idx].shift(bc, 0, budget)
    f_args = [Term.var(bc - 1 - b) for b in range(bc)]
    major = Term.mk_apps(field_val, f_args, budget)
    rec_args.append(major)

    body = Term.mk_apps(
        Term.const(rec_id, rec_lvls, rec_effs), rec_args, budget
    )
    captures = declared_eff.subst_eff_vars(rec_effs)
    for eff in rec_effs:
        captures = captures.join(eff)
    for b_idx in range(len(rf.binders) - 1, -1, -1):
        role, dom_eff, latent_eff, dom = rf.binders[b_idx]
        inst_dom = subst_prefix(dom, b_idx)
        domain = dom_eff.subst_eff_vars(rec_effs)
        captures = captures.join(domain).join(
            latent_eff.subst_eff_vars(rec_effs)
        )
        body = Term.lam(role, domain, captures, inst_dom, body)
    return body


_WHNF_CORE = 0
_WHNF_ONE_DELTA = 1
_WHNF_FULL = 2


def whnf_with_ctx(
    env: Env, ctx: Sequence[LocalEntry], term: Term, budget: KernelBudget
) -> Term:
    return _whnf_inner(env, ctx, term, 0, budget)


def _whnf_inner(
    env: Env,
    ctx: Sequence[LocalEntry],
    term: Term,
    depth: int,
    budget: KernelBudget,
) -> Term:
    budget.check_depth(depth)
    cur = term.clone_budgeted(budget)
    return _whnf_owned_mode(env, ctx, cur, depth, _WHNF_FULL, budget)


def _whnf_owned(
    env: Env,
    ctx: Sequence[LocalEntry],
    cur: Term,
    depth: int,
    budget: KernelBudget,
) -> Term:
    return _whnf_owned_mode(env, ctx, cur, depth, _WHNF_FULL, budget)


def _whnf_owned_mode(
    env: Env,
    ctx: Sequence[LocalEntry],
    cur: Term,
    depth: int,
    mode: int,
    budget: KernelBudget,
) -> Term:
    budget.check_depth(depth)
    budget.charge_traversal()
    spine: List[Term] = []

    while True:
        k = cur.kind
        if k == TermKind.APP:
            budget.charge_traversal()
            if cur.t1 is None or cur.t2 is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            spine.append(cur.t2)
            cur = cur.t1
        elif k == TermKind.LET:
            budget.charge_step()
            if cur.t2 is None or cur.t3 is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            cur = cur.t3.subst_top(cur.t2, budget)
        elif k == TermKind.VAR:
            idx = cur.index
            if idx < len(ctx):
                entry = ctx[len(ctx) - 1 - idx]
                if entry.val is not None:
                    budget.charge_step()
                    cur = entry.val.shift(idx + 1, 0, budget)
                    continue
            break
        elif k == TermKind.LAM and spine:
            budget.charge_step()
            if cur.t2 is None:
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            arg = spine.pop()
            cur = cur.t2.subst_top(arg, budget)
        elif k == TermKind.CONST:
            decl = env.get(cur.cid)
            if decl is None:
                break
            dk = decl.kind
            if isinstance(dk, KindDef) and dk.transparent and mode != _WHNF_CORE:
                budget.charge_step()
                cur = dk.val.inst_levels_and_effs(
                    cur.levels, cur.effs, budget
                )
                if mode == _WHNF_ONE_DELTA:
                    mode = _WHNF_CORE
                continue
            if (
                isinstance(dk, KindRecursor)
                and len(spine) > dk.info.major_arg_pos
            ):
                rec_info = dk.info
                major_rev_idx = len(spine) - 1 - rec_info.major_arg_pos
                major_norm = _whnf_inner(
                    env, ctx, spine[major_rev_idx], depth + 1, budget
                )
                mhead, margs = major_norm.unfold_apps(budget)
                if mhead.kind == TermKind.CONST:
                    ctor_decl = env.get(mhead.cid)
                    if ctor_decl is not None and isinstance(
                        ctor_decl.kind, KindCtor
                    ):
                        cinfo = ctor_decl.kind.info
                        if (
                            cinfo.ind_id == rec_info.ind_id
                            and len(margs)
                            == cinfo.num_params + cinfo.num_fields
                        ):
                            budget.charge_step()
                            prefix_len = (
                                rec_info.num_params + 1 + rec_info.num_minors
                            )
                            total_consumed = rec_info.major_arg_pos + 1
                            consumed = [
                                spine.pop() for _ in range(total_consumed)
                            ]
                            minor_pos = rec_info.num_params + 1 + cinfo.ctor_idx
                            minor = consumed[minor_pos].clone_budgeted(budget)

                            call_args: List[Term] = [
                                fa.clone_budgeted(budget)
                                for fa in margs[cinfo.num_params :]
                            ]
                            rec_prefix = consumed[:prefix_len]
                            for rf in cinfo.rec_fields:
                                ih_term = _build_rec_ih_callback(
                                    cur.cid,
                                    cur.levels,
                                    cur.effs,
                                    decl.declared_eff,
                                    rec_prefix,
                                    margs,
                                    cinfo.num_params,
                                    rf,
                                    budget,
                                )
                                call_args.append(ih_term)
                            for a in reversed(call_args):
                                spine.append(a)
                            cur = minor
                            continue
            break
        else:
            break

    spine.reverse()
    return Term.mk_apps(cur, spine, budget)


def _same_application(
    a: Term, b: Term, depth: int, budget: KernelBudget
) -> bool:
    siblings: List[Tuple[Term, Term, int]] = []
    cur_a = a
    cur_b = b
    cur_depth = depth
    while True:
        budget.check_depth(cur_depth)
        budget.charge_traversal()
        if cur_a.kind == TermKind.VAR and cur_b.kind == TermKind.VAR:
            if cur_a.index != cur_b.index:
                return False
        elif cur_a.kind == TermKind.SORT and cur_b.kind == TermKind.SORT:
            if (
                cur_a.level is None
                or cur_b.level is None
                or not level_eq(cur_a.level, cur_b.level, budget)
            ):
                return False
        elif cur_a.kind == TermKind.CONST and cur_b.kind == TermKind.CONST:
            if (
                cur_a.cid != cur_b.cid
                or cur_a.effs != cur_b.effs
                or len(cur_a.levels) != len(cur_b.levels)
            ):
                return False
            for la, lb in zip(cur_a.levels, cur_b.levels):
                if not level_eq(la, lb, budget):
                    return False
        elif cur_a.kind == TermKind.APP and cur_b.kind == TermKind.APP:
            if (
                cur_a.t1 is None
                or cur_a.t2 is None
                or cur_b.t1 is None
                or cur_b.t2 is None
            ):
                return False
            siblings.append((cur_b.t2, cur_a.t2, cur_depth + 1))
            cur_a = cur_a.t1
            cur_b = cur_b.t1
            cur_depth += 1
            continue
        elif (
            (cur_a.kind == TermKind.PI and cur_b.kind == TermKind.PI)
            or (cur_a.kind == TermKind.LAM and cur_b.kind == TermKind.LAM)
        ):
            if (
                cur_a.eff1 != cur_b.eff1
                or cur_a.eff2 != cur_b.eff2
                or cur_a.t1 is None
                or cur_a.t2 is None
                or cur_b.t1 is None
                or cur_b.t2 is None
            ):
                return False
            siblings.append((cur_b.t2, cur_a.t2, cur_depth + 1))
            cur_a = cur_a.t1
            cur_b = cur_b.t1
            cur_depth += 1
            continue
        else:
            return False
        if not siblings:
            return True
        cur_b, cur_a, cur_depth = siblings.pop()


def _levels_all_eq(
    l1: Tuple[Level, ...], l2: Tuple[Level, ...], budget: KernelBudget
) -> bool:
    if len(l1) != len(l2):
        return False
    for la, lb in zip(l1, l2):
        if not level_eq(la, lb, budget):
            return False
    return True


def _term_head_matches(a: Term, b: Term) -> bool:
    if a.kind != b.kind:
        return False
    if a.kind == TermKind.VAR:
        return a.index == b.index
    if a.kind == TermKind.CONST:
        return (
            a.cid == b.cid
            and len(a.levels) == len(b.levels)
            and a.effs == b.effs
        )
    if a.kind in (TermKind.PI, TermKind.LAM):
        return a.role == b.role and a.eff1 == b.eff1 and a.eff2 == b.eff2
    return True


def _term_structurally_eq(a: Term, b: Term, budget: KernelBudget) -> bool:
    stack: List[Tuple[Term, Term, int]] = []
    cur_a = a
    cur_b = b
    depth = 0
    while True:
        budget.check_depth(depth)
        budget.charge_traversal()
        if cur_a.kind != cur_b.kind:
            return False
        if cur_a.kind == TermKind.SORT:
            if (
                cur_a.level is None
                or cur_b.level is None
                or not _level_structurally_eq(cur_a.level, cur_b.level, budget)
            ):
                return False
        elif cur_a.kind == TermKind.VAR:
            if cur_a.index != cur_b.index:
                return False
        elif cur_a.kind == TermKind.CONST:
            if (
                cur_a.cid != cur_b.cid
                or len(cur_a.levels) != len(cur_b.levels)
                or cur_a.effs != cur_b.effs
            ):
                return False
            for la, lb in zip(cur_a.levels, cur_b.levels):
                if not _level_structurally_eq(la, lb, budget):
                    return False
        elif cur_a.kind in (TermKind.PI, TermKind.LAM):
            if (
                cur_a.role != cur_b.role
                or cur_a.eff1 != cur_b.eff1
                or cur_a.eff2 != cur_b.eff2
                or cur_a.t1 is None
                or cur_a.t2 is None
                or cur_b.t1 is None
                or cur_b.t2 is None
            ):
                return False
            stack.append((cur_a.t2, cur_b.t2, depth + 1))
            cur_a = cur_a.t1
            cur_b = cur_b.t1
            depth += 1
            continue
        elif cur_a.kind == TermKind.APP:
            if (
                cur_a.t1 is None
                or cur_a.t2 is None
                or cur_b.t1 is None
                or cur_b.t2 is None
            ):
                return False
            stack.append((cur_a.t2, cur_b.t2, depth + 1))
            cur_a = cur_a.t1
            cur_b = cur_b.t1
            depth += 1
            continue
        elif cur_a.kind == TermKind.LET:
            if (
                cur_a.t1 is None
                or cur_a.t2 is None
                or cur_a.t3 is None
                or cur_b.t1 is None
                or cur_b.t2 is None
                or cur_b.t3 is None
            ):
                return False
            stack.append((cur_a.t3, cur_b.t3, depth + 1))
            stack.append((cur_a.t2, cur_b.t2, depth + 1))
            cur_a = cur_a.t1
            cur_b = cur_b.t1
            depth += 1
            continue
        if not stack:
            return True
        cur_a, cur_b, depth = stack.pop()


def _is_limit_error(exc: KernelError) -> bool:
    return exc.code.startswith("E-LIMIT:")


def _try_proof_irrelevance(
    env: Env,
    ctx: List[LocalEntry],
    n1: Term,
    n2: Term,
    depth: int,
    budget: KernelBudget,
) -> bool:
    try:
        ty1, _ = _infer_type_inner(env, ctx, n1, depth + 1, budget)
        ty2, _ = _infer_type_inner(env, ctx, n2, depth + 1, budget)
        sort_lvl = _check_term_is_sort_inner(env, ctx, ty1, depth + 1, budget)
    except KernelError as exc:
        if _is_limit_error(exc):
            raise
        return False
    return level_is_always_zero(sort_lvl, budget) and _is_def_eq_inner(
        env, ctx, ty1, ty2, depth + 1, budget
    )


def _head_ty_can_return_prop(env: Env, ty: Term, arg_count: int) -> bool:
    cur = ty
    for _ in range(arg_count):
        if cur.kind == TermKind.PI and cur.t2 is not None:
            cur = cur.t2
        else:
            return True
    while cur.kind == TermKind.APP and cur.t1 is not None:
        cur = cur.t1
    if cur.kind == TermKind.SORT:
        return False
    if cur.kind == TermKind.CONST:
        decl = env.get(cur.cid)
        if decl is not None and isinstance(decl.kind, KindInductive):
            return decl.kind.info.result_level.kind != LevelKind.SUCC
    return True


def _app_head_info(
    env: Env, term: Term, budget: KernelBudget
) -> Tuple[Term, int, Optional[int], bool, bool]:
    arg_count = 0
    depth = 0
    cur = term
    while cur.kind == TermKind.APP and cur.t1 is not None:
        depth += 1
        budget.check_depth(depth)
        budget.charge_traversal()
        arg_count += 1
        cur = cur.t1
    transparent_def: Optional[int] = None
    is_prop_ctor_or_thm = False
    maybe_prop = True
    if cur.kind == TermKind.CONST:
        decl = env.get(cur.cid)
        if decl is None:
            maybe_prop = False
        elif isinstance(decl.kind, KindDef):
            transparent_def = cur.cid if decl.kind.transparent else None
            maybe_prop = _head_ty_can_return_prop(env, decl.ty, arg_count)
        elif isinstance(decl.kind, KindThm):
            is_prop_ctor_or_thm = True
            maybe_prop = True
        elif isinstance(decl.kind, KindCtor):
            ind_decl = env.get(decl.kind.info.ind_id)
            can_be_prop = True
            if ind_decl is not None and isinstance(ind_decl.kind, KindInductive):
                can_be_prop = (
                    ind_decl.kind.info.result_level.kind != LevelKind.SUCC
                )
            is_prop_ctor_or_thm = can_be_prop
            maybe_prop = can_be_prop
        elif isinstance(decl.kind, KindRecursor):
            maybe_prop = True
        else:
            maybe_prop = False
    elif cur.kind in (TermKind.SORT, TermKind.PI):
        maybe_prop = False
    return cur, arg_count, transparent_def, is_prop_ctor_or_thm, maybe_prop


def _heads_compatible(h1: Term, h2: Term, budget: KernelBudget) -> bool:
    if h1.kind == TermKind.VAR and h2.kind == TermKind.VAR:
        return h1.index == h2.index
    if h1.kind == TermKind.SORT and h2.kind == TermKind.SORT:
        if h1.level is None or h2.level is None:
            return False
        return level_eq(h1.level, h2.level, budget)
    if h1.kind == TermKind.CONST and h2.kind == TermKind.CONST:
        return (
            h1.cid == h2.cid
            and h1.effs == h2.effs
            and _levels_all_eq(h1.levels, h2.levels, budget)
        )
    return False


def is_def_eq_with_ctx(
    env: Env,
    ctx: List[LocalEntry],
    a: Term,
    b: Term,
    budget: KernelBudget,
) -> bool:
    return _is_def_eq_inner(env, ctx, a, b, 0, budget)


def _is_def_eq_inner(
    env: Env,
    ctx: List[LocalEntry],
    a: Term,
    b: Term,
    base_depth: int,
    budget: KernelBudget,
) -> bool:
    if _same_application(a, b, base_depth, budget):
        return True
    saved_len = len(ctx)
    try:
        # frame ops: 0=Check(t1, t2, depth), 1=PushCtx(entry, None, 0), 2=PopCtx,
        # 3=OrElseDelta((t1, t2), (saved_ctx_len, saved_ctx_epoch), depth),
        # 4=MarkFailOnBacktrack((t1, t2), ctx_epoch, 0)
        stack: List[Tuple[int, object, object, int]] = [
            (0, a.clone_budgeted(budget), b.clone_budgeted(budget), base_depth)
        ]
        ctx_epoch = 0
        next_epoch = 0
        epoch_stack: List[int] = []
        max_failed_cache = 128
        failed_cache: List[Tuple[int, Term, Term]] = []
        failed_cursor = 0

        def backtrack() -> bool:
            nonlocal ctx_epoch, failed_cursor
            while stack:
                fop, fp1, fp2, fdepth = stack.pop()
                if fop == 4:
                    ep = fp2  # type: ignore[assignment]
                    ft1, ft2 = fp1  # type: ignore[misc]
                    if len(failed_cache) < max_failed_cache:
                        failed_cache.append((ep, ft1, ft2))  # type: ignore[arg-type]
                    else:
                        failed_cache[failed_cursor] = (ep, ft1, ft2)  # type: ignore[arg-type]
                        failed_cursor = (failed_cursor + 1) % max_failed_cache
                elif fop == 3:
                    saved_ctx, saved_ep = fp2  # type: ignore[misc]
                    bt1, bt2 = fp1  # type: ignore[misc]
                    del ctx[saved_ctx:]  # type: ignore[misc]
                    del epoch_stack[saved_ctx - saved_len :]  # type: ignore[misc]
                    ctx_epoch = saved_ep  # type: ignore[assignment]
                    u1 = _whnf_owned_mode(
                        env, ctx, bt1, fdepth, _WHNF_ONE_DELTA, budget
                    )
                    u2 = _whnf_owned_mode(
                        env, ctx, bt2, fdepth, _WHNF_ONE_DELTA, budget
                    )
                    stack.append((4, (bt1, bt2), saved_ep, 0))
                    stack.append((0, u1, u2, fdepth))
                    return True
            return False

        while stack:
            op, p1, p2, depth = stack.pop()
            if op == 1:
                ctx.append(p1)  # type: ignore[arg-type]
                epoch_stack.append(ctx_epoch)
                next_epoch += 1
                ctx_epoch = next_epoch
                continue
            if op == 2:
                ctx.pop()
                ctx_epoch = epoch_stack.pop() if epoch_stack else 0
                continue
            if op in (3, 4):
                continue
            t1 = p1  # type: ignore[assignment]
            t2 = p2  # type: ignore[assignment]
            if not isinstance(t1, Term) or not isinstance(t2, Term):
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            budget.check_depth(depth)
            budget.charge_step()

            if _same_application(t1, t2, depth, budget):
                continue
            if t1.kind == TermKind.SORT and t2.kind == TermKind.SORT:
                if backtrack():
                    continue
                return False

            n1 = _whnf_owned_mode(env, ctx, t1, depth, _WHNF_CORE, budget)
            n2 = _whnf_owned_mode(env, ctx, t2, depth, _WHNF_CORE, budget)

            if failed_cache:
                cache_hit = False
                for ep, f1, f2 in failed_cache:
                    if (
                        ep == ctx_epoch
                        and _term_head_matches(f1, n1)
                        and _term_head_matches(f2, n2)
                        and _term_structurally_eq(f1, n1, budget)
                        and _term_structurally_eq(f2, n2, budget)
                    ):
                        cache_hit = True
                        break
                if cache_hit:
                    if backtrack():
                        continue
                    return False

            if _same_application(n1, n2, depth, budget):
                continue

            if n1.kind == TermKind.SORT and n2.kind == TermKind.SORT:
                if (
                    n1.level is not None
                    and n2.level is not None
                    and level_eq(n1.level, n2.level, budget)
                ):
                    continue
                if backtrack():
                    continue
                return False
            if (
                n1.kind == TermKind.VAR
                and n2.kind == TermKind.VAR
                and n1.index == n2.index
            ):
                continue
            if (
                n1.kind == TermKind.CONST
                and n2.kind == TermKind.CONST
                and n1.cid == n2.cid
                and n1.effs == n2.effs
                and _levels_all_eq(n1.levels, n2.levels, budget)
            ):
                continue
            if (n1.kind == TermKind.PI and n2.kind == TermKind.PI) or (
                n1.kind == TermKind.LAM and n2.kind == TermKind.LAM
            ):
                if (
                    n1.eff1 == n2.eff1
                    and n1.eff2 == n2.eff2
                    and n1.t1 is not None
                    and n1.t2 is not None
                    and n2.t1 is not None
                    and n2.t2 is not None
                    and n1.eff1 is not None
                ):
                    stack.append((2, None, None, 0))
                    stack.append((0, n1.t2, n2.t2, depth + 1))
                    stack.append(
                        (
                            1,
                            LocalEntry(n1.t1.clone_budgeted(budget), n1.eff1),
                            None,
                            0,
                        )
                    )
                    stack.append((0, n1.t1, n2.t1, depth + 1))
                    continue
                if backtrack():
                    continue
                return False
            if n1.kind == TermKind.LAM or n2.kind == TermKind.LAM:
                lam_term, other = (
                    (n1, n2) if n1.kind == TermKind.LAM else (n2, n1)
                )
                other_ty, _ = _infer_type_inner(
                    env, ctx, other, depth + 1, budget
                )
                other_ty_norm = _whnf_owned_mode(
                    env, ctx, other_ty, depth + 1, _WHNF_FULL, budget
                )
                if (
                    other_ty_norm.kind != TermKind.PI
                    or other_ty_norm.eff1 != lam_term.eff1
                    or other_ty_norm.eff2 != lam_term.eff2
                    or lam_term.t1 is None
                    or other_ty_norm.t1 is None
                    or lam_term.t2 is None
                    or lam_term.eff1 is None
                    or not _is_def_eq_inner(
                        env, ctx, lam_term.t1, other_ty_norm.t1, depth + 1, budget
                    )
                ):
                    if backtrack():
                        continue
                    return False
                applied = Term.app(other.shift(1, 0, budget), Term.var(0))
                left, right = (
                    (lam_term.t2, applied)
                    if n1.kind == TermKind.LAM
                    else (applied, lam_term.t2)
                )
                stack.append((2, None, None, 0))
                stack.append((0, left, right, depth + 1))
                stack.append((1, LocalEntry(lam_term.t1, lam_term.eff1), None, 0))
                continue

            h1, argc1, def1, prop_ctor1, maybe_prop1 = _app_head_info(
                env, n1, budget
            )
            h2, argc2, def2, prop_ctor2, maybe_prop2 = _app_head_info(
                env, n2, budget
            )

            ran_early_pi = prop_ctor1 or prop_ctor2
            if ran_early_pi and _try_proof_irrelevance(
                env, ctx, n1, n2, depth, budget
            ):
                continue

            if (
                def1 is not None
                and def2 is not None
                and def1 == def2
                and argc1 == argc2
                and argc1 > 0
                and _heads_compatible(h1, h2, budget)
            ):
                stack.append((3, (n1, n2), (len(ctx), ctx_epoch), depth))
                _, a1s = n1.unfold_apps(budget)
                _, a2s = n2.unfold_apps(budget)
                for x, y in reversed(list(zip(a1s, a2s))):
                    stack.append((0, x, y, depth + 1))
                continue

            if (
                n1.kind == TermKind.APP
                and n2.kind == TermKind.APP
                and def1 is None
                and def2 is None
            ):
                if (
                    not ran_early_pi
                    and maybe_prop1
                    and maybe_prop2
                    and _try_proof_irrelevance(env, ctx, n1, n2, depth, budget)
                ):
                    continue
                if argc1 == argc2 and _heads_compatible(h1, h2, budget):
                    _, a1s = n1.unfold_apps(budget)
                    _, a2s = n2.unfold_apps(budget)
                    for x, y in reversed(list(zip(a1s, a2s))):
                        stack.append((0, x, y, depth + 1))
                    continue
                if backtrack():
                    continue
                return False

            if def1 is not None or def2 is not None:
                if def1 is not None and def2 is not None:
                    if def1 > def2:
                        n1 = _whnf_owned_mode(
                            env, ctx, n1, depth, _WHNF_ONE_DELTA, budget
                        )
                    elif def2 > def1:
                        n2 = _whnf_owned_mode(
                            env, ctx, n2, depth, _WHNF_ONE_DELTA, budget
                        )
                    else:
                        n1 = _whnf_owned_mode(
                            env, ctx, n1, depth, _WHNF_ONE_DELTA, budget
                        )
                        n2 = _whnf_owned_mode(
                            env, ctx, n2, depth, _WHNF_ONE_DELTA, budget
                        )
                elif def1 is not None:
                    n1 = _whnf_owned_mode(
                        env, ctx, n1, depth, _WHNF_ONE_DELTA, budget
                    )
                else:
                    n2 = _whnf_owned_mode(
                        env, ctx, n2, depth, _WHNF_ONE_DELTA, budget
                    )
                stack.append((0, n1, n2, depth))
                continue

            if (
                not ran_early_pi
                and maybe_prop1
                and maybe_prop2
                and _try_proof_irrelevance(env, ctx, n1, n2, depth, budget)
            ):
                continue
            if backtrack():
                continue
            return False
        return True
    finally:
        del ctx[saved_len:]


def check_term_is_sort(
    env: Env, ctx: List[LocalEntry], term: Term, budget: KernelBudget
) -> Level:
    return _check_term_is_sort_inner(env, ctx, term, 0, budget)


def _check_term_is_sort_inner(
    env: Env,
    ctx: List[LocalEntry],
    term: Term,
    depth: int,
    budget: KernelBudget,
) -> Level:
    ty, _ = _infer_type_inner(env, ctx, term, depth, budget)
    norm = _whnf_owned(env, ctx, ty, depth, budget)
    if norm.kind != TermKind.SORT or norm.level is None:
        raise KernelError("E-KERNEL-NOT-SORT", "NotASort")
    return norm.level


def infer_type_with_ctx(
    env: Env, ctx: List[LocalEntry], term: Term, budget: KernelBudget
) -> Tuple[Term, TaintEffect]:
    return _infer_type_inner(env, ctx, term, 0, budget)


def _infer_type_inner(
    env: Env,
    ctx: List[LocalEntry],
    root: Term,
    base_depth: int,
    budget: KernelBudget,
) -> Tuple[Term, TaintEffect]:
    saved_len = len(ctx)
    # ops: 0=Visit, 1=AfterPiDom, 2=FinishPi, 3=AfterLamDom, 4=FinishLam, 5=FinishApp, 6=AfterLetDom, 7=AfterLetVal, 8=FinishLet
    stack: List[Tuple[int, object]] = [(0, (root, base_depth))]
    results: List[Tuple[Term, TaintEffect]] = []
    try:
        while stack:
            op, payload = stack.pop()
            if op == 0:
                node, depth = payload  # type: ignore[misc]
                budget.check_depth(depth)
                budget.charge_step()
                k = node.kind
                if k == TermKind.SORT:
                    if node.level is None:
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    results.append(
                        (Term.sort(Level.succ(node.level)), TaintEffect.clean_s1())
                    )
                elif k == TermKind.VAR:
                    idx = node.index
                    if idx >= len(ctx):
                        raise KernelError(
                            "E-KERNEL-UNBOUND-VAR",
                            f"UnboundVar {{ index: {idx}, ctx_len: {len(ctx)} }}",
                        )
                    entry = ctx[len(ctx) - 1 - idx]
                    shifted_ty = entry.ty.shift(idx + 1, 0, budget)
                    results.append((shifted_ty, entry.eff))
                elif k == TermKind.CONST:
                    decl = env.get(node.cid)
                    if decl is None:
                        raise KernelError(
                            "E-KERNEL-UNKNOWN-CONST",
                            f"UnknownConst {{ id: {node.cid} }}",
                        )
                    if len(node.levels) != decl.level_params:
                        raise KernelError(
                            "E-KERNEL-LEVEL-ARITY",
                            f"LevelArityMismatch {{ expected: {decl.level_params}, got: {len(node.levels)} }}",
                        )
                    if len(node.effs) != decl.eff_params:
                        raise KernelError(
                            "E-KERNEL-EFF-ARITY",
                            f"EffArityMismatch {{ expected: {decl.eff_params}, got: {len(node.effs)} }}",
                        )
                    eff = decl.declared_eff.subst_eff_vars(node.effs)
                    for e in node.effs:
                        e.forbid_reading_u()
                        eff = eff.join(e)
                    eff.forbid_reading_u()
                    inst_ty = decl.ty.inst_levels_and_effs(
                        node.levels, node.effs, budget
                    )
                    results.append((inst_ty, eff))
                elif k == TermKind.PI:
                    if (
                        node.eff1 is None
                        or node.eff2 is None
                        or node.t1 is None
                        or node.t2 is None
                    ):
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    node.eff1.forbid_reading_u()
                    node.eff2.forbid_reading_u()
                    stack.append(
                        (1, (node.t1, node.t2, node.eff1, node.eff2, depth))
                    )
                    stack.append((0, (node.t1, depth + 1)))
                elif k == TermKind.LAM:
                    if (
                        node.eff1 is None
                        or node.eff2 is None
                        or node.t1 is None
                        or node.t2 is None
                    ):
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    node.eff1.forbid_reading_u()
                    node.eff2.forbid_reading_u()
                    stack.append(
                        (
                            3,
                            (
                                node.role,
                                node.t1,
                                node.t2,
                                node.eff1,
                                node.eff2,
                                depth,
                            ),
                        )
                    )
                    stack.append((0, (node.t1, depth + 1)))
                elif k == TermKind.APP:
                    if node.t1 is None or node.t2 is None:
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    stack.append((5, (node.t2, depth)))
                    stack.append((0, (node.t2, depth + 1)))
                    stack.append((0, (node.t1, depth + 1)))
                else:
                    if node.t1 is None or node.t2 is None or node.t3 is None:
                        raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                    stack.append((6, (node.t1, node.t2, node.t3, depth)))
                    stack.append((0, (node.t1, depth + 1)))
            elif op == 1:  # AfterPiDom
                dom, cod, dom_eff, latent_eff, depth = payload  # type: ignore[misc]
                if not results:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                dom_sort_ty, dom_infer_eff = results.pop()
                norm_dom = _whnf_owned(env, ctx, dom_sort_ty, depth, budget)
                if norm_dom.kind != TermKind.SORT or norm_dom.level is None:
                    raise KernelError("E-KERNEL-NOT-SORT", "NotASort")
                results.append((Term.sort(norm_dom.level), dom_infer_eff))
                ctx.append(LocalEntry(dom.clone_budgeted(budget), dom_eff))
                stack.append((2, (dom_eff, latent_eff, depth)))
                stack.append((0, (cod, depth + 1)))
            elif op == 2:  # FinishPi
                dom_eff, latent_eff, depth = payload  # type: ignore[misc]
                if len(results) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                cod_sort_ty, cod_infer_eff = results.pop()
                norm_cod = _whnf_owned(env, ctx, cod_sort_ty, depth, budget)
                ctx.pop()
                if norm_cod.kind != TermKind.SORT or norm_cod.level is None:
                    raise KernelError("E-KERNEL-NOT-SORT", "NotASort")
                dom_sort_wrapped, dom_infer_eff = results.pop()
                if (
                    dom_sort_wrapped.kind != TermKind.SORT
                    or dom_sort_wrapped.level is None
                ):
                    raise KernelError("E-KERNEL-NOT-SORT", "NotASort")
                eff = (
                    dom_infer_eff.join(cod_infer_eff)
                    .join(dom_eff)
                    .join(latent_eff)
                )
                results.append(
                    (
                        Term.sort(
                            Level.imax(dom_sort_wrapped.level, norm_cod.level)
                        ),
                        eff,
                    )
                )
            elif op == 3:  # AfterLamDom
                role, dom, body, dom_eff, capture_eff, depth = payload  # type: ignore[misc]
                if not results:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                dom_sort_ty, dom_infer_eff = results.pop()
                norm_dom = _whnf_owned(env, ctx, dom_sort_ty, depth, budget)
                if norm_dom.kind != TermKind.SORT:
                    raise KernelError("E-KERNEL-NOT-SORT", "NotASort")
                body_fvs = body.collect_free_vars(budget)
                outer_capture_eff = TaintEffect.clean_s1()
                for fv in sorted(body_fvs):
                    if fv >= 1:
                        outer_idx = fv - 1
                        if outer_idx < len(ctx):
                            outer_entry = ctx[len(ctx) - 1 - outer_idx]
                            outer_capture_eff = outer_capture_eff.join(
                                outer_entry.eff
                            )
                results.append((Term.prop(), dom_infer_eff))
                ctx.append(LocalEntry(dom.clone_budgeted(budget), dom_eff))
                stack.append(
                    (
                        4,
                        (role, dom, dom_eff, capture_eff, outer_capture_eff),
                    )
                )
                stack.append((0, (body, depth + 1)))
            elif op == 4:  # FinishLam
                role, dom, dom_eff, capture_eff, outer_capture_eff = payload  # type: ignore[misc]
                if len(results) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                body_ty, body_eff = results.pop()
                local_entry = ctx.pop()
                _, dom_infer_eff = results.pop()
                if not outer_capture_eff.le_taint(
                    capture_eff
                ) or not body_eff.le_taint(capture_eff):
                    raise KernelError(
                        "E-KERNEL-CAPTURE-EFF-MISMATCH", "CaptureEffMismatch"
                    )
                lam_eff = dom_infer_eff.join(dom_eff).join(capture_eff)
                pi_ty = Term.pi(
                    role,
                    dom_eff,
                    capture_eff,
                    local_entry.ty,
                    body_ty,
                )
                results.append((pi_ty, lam_eff))
            elif op == 5:  # FinishApp
                arg, depth = payload  # type: ignore[misc]
                if len(results) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                arg_ty, arg_eff = results.pop()
                fn_ty, fn_eff = results.pop()
                norm_fn = _whnf_owned(env, ctx, fn_ty, depth, budget)
                if (
                    norm_fn.kind != TermKind.PI
                    or norm_fn.eff1 is None
                    or norm_fn.eff2 is None
                    or norm_fn.t1 is None
                    or norm_fn.t2 is None
                ):
                    raise KernelError("E-KERNEL-NOT-FN", "NotAFunction")
                if not _is_def_eq_inner(
                    env, ctx, arg_ty, norm_fn.t1, depth + 1, budget
                ):
                    raise KernelError("E-KERNEL-TYPE-MISMATCH", "TypeMismatch")
                if not arg_eff.le_taint(norm_fn.eff1):
                    raise KernelError(
                        "E-KERNEL-DOM-EFF-MISMATCH", "DomEffMismatch"
                    )
                res_ty = norm_fn.t2.subst_top(arg, budget)
                res_eff = fn_eff.join(arg_eff).join(norm_fn.eff2)
                results.append((res_ty, res_eff))
            elif op == 6:  # AfterLetDom
                dom, val, body, depth = payload  # type: ignore[misc]
                if not results:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                dom_sort_ty, dom_infer_eff = results.pop()
                norm_dom = _whnf_owned(env, ctx, dom_sort_ty, depth, budget)
                if norm_dom.kind != TermKind.SORT:
                    raise KernelError("E-KERNEL-LET-TYPE", "InvalidLetType")
                results.append((Term.prop(), dom_infer_eff))
                stack.append((7, (dom, val, body, depth)))
                stack.append((0, (val, depth + 1)))
            elif op == 7:  # AfterLetVal
                dom, val, body, depth = payload  # type: ignore[misc]
                if len(results) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                val_ty, val_eff = results.pop()
                _, dom_infer_eff = results.pop()
                if not _is_def_eq_inner(
                    env, ctx, val_ty, dom, depth + 1, budget
                ):
                    raise KernelError("E-KERNEL-TYPE-MISMATCH", "TypeMismatch")
                prefix_eff = dom_infer_eff.join(val_eff)
                results.append((Term.prop(), prefix_eff))
                ctx.append(
                    LocalEntry(
                        dom.clone_budgeted(budget),
                        prefix_eff,
                        val.clone_budgeted(budget),
                    )
                )
                stack.append((8, val))
                stack.append((0, (body, depth + 1)))
            else:  # FinishLet
                val = payload  # type: ignore[assignment]
                if len(results) < 2:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                body_ty, body_eff = results.pop()
                ctx.pop()
                _, prefix_eff = results.pop()
                total_eff = prefix_eff.join(body_eff)
                res_ty = body_ty.subst_top(val, budget)
                results.append((res_ty, total_eff))
        if not results:
            raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
        return results.pop()
    finally:
        del ctx[saved_len:]


# ---------- Inductive Positivity & Recursor Synthesis ----------


def _mentions_const_normalized(
    env: Env,
    ctx: List[LocalEntry],
    term: Term,
    target: int,
    budget: KernelBudget,
) -> bool:
    saved_len = len(ctx)
    # 0=Visit(node, depth), 1=PushCtx(entry), 2=PopCtx
    stack: List[Tuple[int, object, int]] = [
        (0, term.clone_budgeted(budget), 0)
    ]
    try:
        while stack:
            op, payload, depth = stack.pop()
            if op == 1:
                ctx.append(payload)  # type: ignore[arg-type]
                continue
            if op == 2:
                ctx.pop()
                continue
            node = payload
            if not isinstance(node, Term):
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            budget.check_depth(depth)
            budget.charge_traversal()
            norm = whnf_with_ctx(env, ctx, node, budget)
            k = norm.kind
            if k in (TermKind.SORT, TermKind.VAR):
                continue
            if k == TermKind.CONST:
                if norm.cid == target:
                    return True
            elif k in (TermKind.PI, TermKind.LAM):
                if (
                    norm.t1 is None
                    or norm.t2 is None
                    or norm.eff1 is None
                ):
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                entry = LocalEntry(norm.t1.clone_budgeted(budget), norm.eff1)
                stack.append((2, None, 0))
                stack.append((0, norm.t2, depth + 1))
                stack.append((1, entry, 0))
                stack.append((0, norm.t1, depth + 1))
            elif k == TermKind.APP:
                if norm.t1 is None or norm.t2 is None:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                stack.append((0, norm.t2, depth + 1))
                stack.append((0, norm.t1, depth + 1))
            else:
                if norm.t1 is None or norm.t2 is None or norm.t3 is None:
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                value = norm.t2.clone_budgeted(budget)
                entry = LocalEntry(
                    norm.t1.clone_budgeted(budget),
                    TaintEffect.clean_s1(),
                    norm.t2,
                )
                stack.append((2, None, 0))
                stack.append((0, norm.t3, depth + 1))
                stack.append((1, entry, 0))
                stack.append((0, value, depth + 1))
                stack.append((0, norm.t1, depth + 1))
        return False
    finally:
        del ctx[saved_len:]


def _check_inductive_app(
    env: Env,
    ctx: List[LocalEntry],
    term: Term,
    ind_id: int,
    num_params: int,
    num_indices: int,
    level_params: int,
    eff_params: int,
    binders_above_params: int,
    budget: KernelBudget,
) -> List[Term]:
    head, args = term.unfold_apps(budget)
    if head.kind != TermKind.CONST or head.cid != ind_id:
        raise KernelError("E-KERNEL-IND-HEAD", "InvalidInductiveHead")
    if len(head.levels) != level_params or len(head.effs) != eff_params:
        raise KernelError("E-KERNEL-IND-HEAD", "InvalidInductiveHead")
    for i in range(level_params):
        if head.levels[i] != Level.param_lvl(i):
            raise KernelError("E-KERNEL-IND-HEAD", "InvalidInductiveHead")
    for i in range(eff_params):
        if head.effs[i] != TaintEffect.eff_var(Stratum.S1, i):
            raise KernelError("E-KERNEL-IND-HEAD", "InvalidInductiveHead")
    if len(args) != num_params + num_indices:
        raise KernelError("E-KERNEL-IND-HEAD", "InvalidInductiveHead")
    for p in range(num_params):
        expected_idx = binders_above_params + (num_params - 1 - p)
        norm_arg = whnf_with_ctx(env, ctx, args[p], budget)
        if norm_arg != Term.var(expected_idx):
            raise KernelError("E-KERNEL-IND-UNIFORM-PARAM", "InvalidUniformParam")
    indices: List[Term] = []
    for a in args[num_params:]:
        if _mentions_const_normalized(env, ctx, a, ind_id, budget):
            raise KernelError("E-KERNEL-NON-POSITIVE", "NonStrictlyPositive")
        indices.append(whnf_with_ctx(env, ctx, a, budget))
    return indices


def _check_strict_positivity(
    env: Env,
    ctx: List[LocalEntry],
    field_ty: Term,
    ind_id: int,
    num_params: int,
    num_indices: int,
    level_params: int,
    eff_params: int,
    field_idx: int,
    budget: KernelBudget,
) -> Optional[RecFieldInfo]:
    cur = whnf_with_ctx(env, ctx, field_ty, budget)
    binders: List[Tuple[RoleSlot, TaintEffect, TaintEffect, Term]] = []
    saved_len = len(ctx)
    try:
        while cur.kind == TermKind.PI:
            if (
                cur.t1 is None
                or cur.t2 is None
                or cur.eff1 is None
                or cur.eff2 is None
            ):
                raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
            if _mentions_const_normalized(env, ctx, cur.t1, ind_id, budget):
                raise KernelError("E-KERNEL-NON-POSITIVE", "NonStrictlyPositive")
            binders.append(
                (cur.role, cur.eff1, cur.eff2, cur.t1.clone_budgeted(budget))
            )
            ctx.append(LocalEntry(cur.t1, cur.eff1))
            cur = whnf_with_ctx(env, ctx, cur.t2, budget)

        head_term = cur
        head, args = head_term.unfold_apps(budget)
        if head.kind == TermKind.CONST and head.cid == ind_id:
            extra_depth = field_idx + len(binders)
            target_indices = _check_inductive_app(
                env,
                ctx,
                head_term,
                ind_id,
                num_params,
                num_indices,
                level_params,
                eff_params,
                extra_depth,
                budget,
            )
            return RecFieldInfo(
                field_idx=field_idx,
                binder_count=len(binders),
                binders=tuple(binders),
                target_indices=tuple(target_indices),
            )
        if head.kind == TermKind.CONST:
            mentions_in_args = any(
                _mentions_const_normalized(env, ctx, a, ind_id, budget)
                for a in args
            )
            if mentions_in_args:
                d = env.get(head.cid)
                if d is not None and isinstance(d.kind, KindInductive):
                    raise KernelError(
                        "E-KERNEL-UNSUPPORTED-MUTUAL-NESTED",
                        "UnsupportedMutualOrNested",
                    )
                raise KernelError("E-KERNEL-NON-POSITIVE", "NonStrictlyPositive")
            return None
        if _mentions_const_normalized(env, ctx, head_term, ind_id, budget):
            raise KernelError("E-KERNEL-NON-POSITIVE", "NonStrictlyPositive")
        return None
    finally:
        del ctx[saved_len:]


def _synthesize_recursor_type(
    ind: InductiveInput,
    param_binders: Sequence[Tuple[RoleSlot, TaintEffect, TaintEffect, Term]],
    index_binders: Sequence[Tuple[RoleSlot, TaintEffect, TaintEffect, Term]],
    parsed_ctors: Sequence[Tuple[int, str, Term, CtorInfo, Tuple[bool, ...]]],
    motive_level: Level,
    budget: KernelBudget,
) -> Term:
    p_count = len(param_binders)
    i_count = len(index_binders)
    m_count = len(parsed_ctors)
    id_levels = tuple(Level.param_lvl(i) for i in range(ind.level_params))
    id_effs = tuple(
        TaintEffect.eff_var(Stratum.S1, e) for e in range(ind.eff_params)
    )

    family_eff = ind.declared_eff
    for eff in id_effs:
        family_eff = family_eff.join(eff)

    def generated_pi(role: RoleSlot, dom: Term, cod: Term) -> Term:
        return Term.pi(role, family_eff, family_eff, dom, cod)

    def mk_ind_app(depth_above_params: int, idx_args: Sequence[Term]) -> Term:
        args = [
            Term.var(depth_above_params + (p_count - 1 - p))
            for p in range(p_count)
        ]
        args.extend(idx_args)
        return Term.mk_apps(
            Term.const(ind.id, id_levels, id_effs), args, budget
        )

    motive_idx_vars = [Term.var(i_count - 1 - j) for j in range(i_count)]
    major_dom_in_motive = mk_ind_app(i_count, motive_idx_vars)
    motive_ty = generated_pi(
        RoleSlot.ELIM, major_dom_in_motive, Term.sort(motive_level)
    )
    for role, dom_eff, latent_eff, dom in reversed(index_binders):
        motive_ty = Term.pi(
            role, dom_eff, latent_eff, dom.clone_budgeted(budget), motive_ty
        )

    motive_var_at_end = Term.var(m_count + i_count + 1)
    end_args = [Term.var(i_count - j) for j in range(i_count)]
    end_args.append(Term.var(0))
    body = Term.mk_apps(motive_var_at_end, end_args, budget)

    tail_idx_vars = [Term.var(i_count - 1 - j) for j in range(i_count)]
    major_dom = mk_ind_app(1 + m_count + i_count, tail_idx_vars)
    body = generated_pi(RoleSlot.ELIM, major_dom, body)

    for j in range(i_count - 1, -1, -1):
        role, dom_eff, latent_eff, dom = index_binders[j]
        shifted_dom = dom.shift(1 + m_count, j, budget)
        body = Term.pi(role, dom_eff, latent_eff, shifted_dom, body)

    for k in range(m_count - 1, -1, -1):
        cid, _, _, cinfo, _ = parsed_ctors[k]
        nf = cinfo.num_fields
        nrec = len(cinfo.rec_fields)
        shift_above_params = 1 + k

        motive_var = Term.var(k + nf + nrec)
        ret_args: List[Term] = []
        for ridx in cinfo.ret_indices:
            s1 = ridx.shift(shift_above_params, nf, budget)
            s2 = s1.shift(nrec, 0, budget)
            ret_args.append(s2)
        ctor_args = [
            Term.var(nrec + nf + shift_above_params + (p_count - 1 - p))
            for p in range(p_count)
        ]
        for f in range(nf):
            ctor_args.append(Term.var(nrec + (nf - 1 - f)))
        ctor_app = Term.mk_apps(
            Term.const(cid, id_levels, id_effs), ctor_args, budget
        )
        ret_args.append(ctor_app)
        minor_ty = Term.mk_apps(motive_var, ret_args, budget)

        for ih_pos in range(nrec - 1, -1, -1):
            rf = cinfo.rec_fields[ih_pos]
            bc = rf.binder_count
            ih_motive_var = Term.var(k + nf + ih_pos + bc)
            fields_after = nf - rf.field_idx
            ih_ret_args: List[Term] = []
            for tidx in rf.target_indices:
                s1 = tidx.shift(shift_above_params, bc + rf.field_idx, budget)
                s2 = s1.shift(fields_after + ih_pos, bc, budget)
                ih_ret_args.append(s2)
            f_var = Term.var(bc + ih_pos + (nf - 1 - rf.field_idx))
            f_args = [Term.var(bc - 1 - b) for b in range(bc)]
            f_app = Term.mk_apps(f_var, f_args, budget)
            ih_ret_args.append(f_app)
            ih_ty = Term.mk_apps(ih_motive_var, ih_ret_args, budget)

            capture = family_eff
            for b_idx in range(len(rf.binders) - 1, -1, -1):
                b_role, b_deff, b_leff, b_dom = rf.binders[b_idx]
                s1 = b_dom.shift(
                    shift_above_params, b_idx + rf.field_idx, budget
                )
                s2 = s1.shift(fields_after + ih_pos, b_idx, budget)
                capture = capture.join(b_deff).join(b_leff)
                ih_ty = Term.pi(b_role, b_deff, capture, s2, ih_ty)

            minor_ty = Term.pi(
                RoleSlot.PREMISE, capture, capture, ih_ty, minor_ty
            )

        for f_idx in range(nf - 1, -1, -1):
            f_role, f_deff, f_leff, f_dom = cinfo.fields[f_idx]
            shifted_f_dom = f_dom.shift(shift_above_params, f_idx, budget)
            minor_ty = Term.pi(
                f_role,
                f_deff,
                f_leff.join(family_eff),
                shifted_f_dom,
                minor_ty,
            )

        body = generated_pi(RoleSlot.PREMISE, minor_ty, body)

    body = generated_pi(RoleSlot.MOTIVE, motive_ty, body)

    for role, dom_eff, latent_eff, dom in reversed(param_binders):
        body = Term.pi(
            role, dom_eff, latent_eff, dom.clone_budgeted(budget), body
        )
    return body


class Env:
    """Verified logical environment (`partial`, `[S3]` offers, `[U]` readings excluded)."""

    def __init__(self) -> None:
        self._decls: Dict[int, Decl] = {}
        self._order: List[int] = []

    def get(self, cid: int) -> Optional[Decl]:
        return self._decls.get(cid)

    def decl_order(self) -> Sequence[int]:
        return self._order

    def add_decl(self, decl: DeclInput, budget: KernelBudget) -> None:
        if isinstance(decl, DeclOffer):
            if decl.has_lean_anchors:
                raise KernelError("E-FW2-OFFER-LEAN-ANCHOR", "OfferLeanAnchor")
            raise KernelError("E-FW2-OFFER-LOGICAL", "OfferInLogicalEnv")
        if isinstance(decl, DeclReading):
            raise KernelError("E-READ-IMPORT", "ReadImport")
        if isinstance(decl, DeclDef):
            self._add_value(
                decl.id,
                decl.name,
                decl.level_params,
                decl.eff_params,
                decl.declared_eff,
                decl.totality,
                decl.ty,
                decl.val,
                decl.transparent,
                decl.level_constraints,
                budget,
            )
            return
        if isinstance(decl, DeclThm):
            self._add_value(
                decl.id,
                decl.name,
                decl.level_params,
                decl.eff_params,
                decl.declared_eff,
                decl.totality,
                decl.ty,
                decl.proof,
                None,
                decl.level_constraints,
                budget,
            )
            return
        self._add_inductive(decl.ind, budget)

    def _add_value(
        self,
        cid: int,
        name: str,
        level_params: int,
        eff_params: int,
        declared_eff: TaintEffect,
        totality: Totality,
        ty: Term,
        val: Term,
        transparency: Optional[bool],
        level_constraints: Tuple[Tuple[int, Level], ...],
        budget: KernelBudget,
    ) -> None:
        if totality == Totality.PARTIAL:
            raise KernelError(
                "E-KERNEL-PARTIAL-LOGICAL", "PartialInLogicalEnv"
            )
        if cid in self._decls:
            raise KernelError(
                "E-KERNEL-DUPLICATE-CONST", f"DuplicateConstId {{ id: {cid} }}"
            )
        _check_parameters(level_params, eff_params, level_constraints, budget)
        declared_eff.validate(eff_params)
        declared_eff.forbid_reading_u()

        ty_scan_eff = scan_term_taint_and_scope(
            self, ty, cid, level_params, eff_params, None, budget
        )
        val_scan_eff = scan_term_taint_and_scope(
            self, val, cid, level_params, eff_params, None, budget
        )
        if not ty_scan_eff.le_taint(
            declared_eff
        ) or not val_scan_eff.le_taint(declared_eff):
            raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")

        ctx: List[LocalEntry] = []
        ty_lvl = check_term_is_sort(self, ctx, ty, budget)
        if transparency is None and not level_is_always_zero(ty_lvl, budget):
            raise KernelError("E-KERNEL-NOT-SORT", "NotASort")

        val_ty, val_eff = infer_type_with_ctx(self, ctx, val, budget)
        if not val_eff.le_taint(declared_eff):
            raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")
        if not is_def_eq_with_ctx(self, ctx, val_ty, ty, budget):
            raise KernelError("E-KERNEL-TYPE-MISMATCH", "TypeMismatch")

        kind: DeclKind = (
            KindDef(val, transparency)
            if transparency is not None
            else KindThm(val)
        )
        self._decls[cid] = Decl(
            id=cid,
            name=name,
            level_params=level_params,
            level_constraints=level_constraints,
            eff_params=eff_params,
            declared_eff=declared_eff,
            ty=ty,
            kind=kind,
        )
        self._order.append(cid)

    def _add_inductive(
        self, ind: InductiveInput, budget: KernelBudget
    ) -> None:
        if ind.mutual_count > 1:
            raise KernelError(
                "E-KERNEL-UNSUPPORTED-MUTUAL-NESTED",
                "UnsupportedMutualOrNested",
            )
        if ind.num_params > MAX_ARITY or len(ind.ctors) > MAX_ARITY:
            raise KernelError("E-LIMIT:MEMORY_BUDGET", "LimitMemoryBudget")
        constraint_bytes = _check_parameters(
            ind.level_params, ind.eff_params, ind.level_constraints, budget
        )
        budget.charge_alloc(constraint_bytes * (len(ind.ctors) + 1))
        ind.declared_eff.validate(ind.eff_params)
        ind.declared_eff.forbid_reading_u()

        if ind.id in self._decls:
            raise KernelError(
                "E-KERNEL-DUPLICATE-CONST",
                f"DuplicateConstId {{ id: {ind.id} }}",
            )
        new_ids: Set[int] = {ind.id}
        for c in ind.ctors:
            if c.id in self._decls or c.id in new_ids:
                raise KernelError(
                    "E-KERNEL-DUPLICATE-CONST",
                    f"DuplicateConstId {{ id: {c.id} }}",
                )
            new_ids.add(c.id)
        if ind.rec_id in self._decls or ind.rec_id in new_ids:
            raise KernelError(
                "E-KERNEL-DUPLICATE-CONST",
                f"DuplicateConstId {{ id: {ind.rec_id} }}",
            )

        ty_scan_eff = scan_term_taint_and_scope(
            self,
            ind.ty,
            ind.id,
            ind.level_params,
            ind.eff_params,
            None,
            budget,
        )
        if not ty_scan_eff.le_taint(ind.declared_eff):
            raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")

        ctx: List[LocalEntry] = []
        check_term_is_sort(self, ctx, ind.ty, budget)
        param_binders: List[Tuple[RoleSlot, TaintEffect, TaintEffect, Term]] = []
        index_binders: List[Tuple[RoleSlot, TaintEffect, TaintEffect, Term]] = []
        cur = ind.ty.clone_budgeted(budget)
        total_binders = 0
        while True:
            norm = whnf_with_ctx(self, ctx, cur, budget)
            if norm.kind == TermKind.PI:
                if (
                    norm.t1 is None
                    or norm.t2 is None
                    or norm.eff1 is None
                    or norm.eff2 is None
                ):
                    raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                check_term_is_sort(self, ctx, norm.t1, budget)
                entry_tuple = (
                    norm.role,
                    norm.eff1,
                    norm.eff2,
                    norm.t1.clone_budgeted(budget),
                )
                if total_binders < ind.num_params:
                    param_binders.append(entry_tuple)
                else:
                    index_binders.append(entry_tuple)
                ctx.append(LocalEntry(norm.t1, norm.eff1))
                total_binders += 1
                cur = norm.t2
            elif norm.kind == TermKind.SORT and norm.level is not None:
                res_level = norm.level
                break
            else:
                raise KernelError("E-KERNEL-IND-SORT", "InductiveNotSort")

        if len(param_binders) != ind.num_params:
            raise KernelError(
                "E-KERNEL-IND-UNIFORM-PARAM", "InvalidUniformParam"
            )
        num_indices = len(index_binders)
        res_is_prop = level_is_always_zero(res_level, budget)
        res_can_be_prop = level_can_be_zero(res_level, budget)

        placeholder_info = InductiveInfo(
            num_params=ind.num_params,
            num_indices=num_indices,
            result_level=res_level,
            allows_large_elim=False,
            ctor_ids=tuple(c.id for c in ind.ctors),
            rec_id=ind.rec_id,
        )
        self._decls[ind.id] = Decl(
            id=ind.id,
            name=ind.name,
            level_params=ind.level_params,
            level_constraints=ind.level_constraints,
            eff_params=ind.eff_params,
            declared_eff=ind.declared_eff,
            ty=ind.ty.clone_budgeted(budget),
            kind=KindInductive(placeholder_info),
        )

        parsed_ctors: List[
            Tuple[int, str, Term, CtorInfo, Tuple[bool, ...]]
        ] = []
        try:
            for ctor_idx, ctor in enumerate(ind.ctors):
                c_scan_eff = scan_term_taint_and_scope(
                    self,
                    ctor.ty,
                    ctor.id,
                    ind.level_params,
                    ind.eff_params,
                    ind.id,
                    budget,
                )
                if not c_scan_eff.le_taint(ind.declared_eff):
                    raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")

                cctx: List[LocalEntry] = []
                check_term_is_sort(self, cctx, ctor.ty, budget)
                ccur = ctor.ty.clone_budgeted(budget)

                for p_idx in range(ind.num_params):
                    norm = whnf_with_ctx(self, cctx, ccur, budget)
                    if (
                        norm.kind != TermKind.PI
                        or norm.t1 is None
                        or norm.t2 is None
                        or norm.eff1 is None
                        or norm.eff2 is None
                    ):
                        raise KernelError(
                            "E-KERNEL-IND-UNIFORM-PARAM", "InvalidUniformParam"
                        )
                    p_role, p_deff, p_leff, p_dom = param_binders[p_idx]
                    if (
                        norm.role != p_role
                        or norm.eff1 != p_deff
                        or norm.eff2 != p_leff
                    ):
                        raise KernelError(
                            "E-KERNEL-IND-UNIFORM-PARAM", "InvalidUniformParam"
                        )
                    check_term_is_sort(self, cctx, norm.t1, budget)
                    if not is_def_eq_with_ctx(
                        self, cctx, norm.t1, p_dom, budget
                    ):
                        raise KernelError(
                            "E-KERNEL-IND-UNIFORM-PARAM", "InvalidUniformParam"
                        )
                    cctx.append(LocalEntry(norm.t1, norm.eff1))
                    ccur = norm.t2

                fields: List[Tuple[RoleSlot, TaintEffect, TaintEffect, Term]] = []
                field_is_prop: List[bool] = []
                rec_fields: List[RecFieldInfo] = []
                while True:
                    norm = whnf_with_ctx(self, cctx, ccur, budget)
                    if norm.kind == TermKind.PI:
                        if (
                            norm.t1 is None
                            or norm.t2 is None
                            or norm.eff1 is None
                            or norm.eff2 is None
                        ):
                            raise KernelError("E-LIMIT:DEPTH", "LimitDepth")
                        f_lvl = check_term_is_sort(self, cctx, norm.t1, budget)
                        if not res_is_prop and not level_leq(
                            f_lvl, res_level, budget
                        ):
                            raise KernelError(
                                "E-KERNEL-CTOR-TYPE", "InvalidConstructorType"
                            )
                        is_prop_field = level_is_always_zero(f_lvl, budget)
                        field_idx = len(fields)
                        rec_info = _check_strict_positivity(
                            self,
                            cctx,
                            norm.t1,
                            ind.id,
                            ind.num_params,
                            num_indices,
                            ind.level_params,
                            ind.eff_params,
                            field_idx,
                            budget,
                        )
                        if rec_info is not None:
                            rec_fields.append(rec_info)
                        fields.append(
                            (
                                norm.role,
                                norm.eff1,
                                norm.eff2,
                                norm.t1.clone_budgeted(budget),
                            )
                        )
                        field_is_prop.append(is_prop_field)
                        cctx.append(LocalEntry(norm.t1, norm.eff1))
                        ccur = norm.t2
                    else:
                        ret_term = norm
                        break

                ret_lvl = check_term_is_sort(self, cctx, ccur, budget)
                if not level_eq(ret_lvl, res_level, budget):
                    raise KernelError(
                        "E-KERNEL-CTOR-TYPE", "InvalidConstructorType"
                    )
                ret_indices = _check_inductive_app(
                    self,
                    cctx,
                    ret_term,
                    ind.id,
                    ind.num_params,
                    num_indices,
                    ind.level_params,
                    ind.eff_params,
                    len(fields),
                    budget,
                )
                ctor_info = CtorInfo(
                    ind_id=ind.id,
                    ctor_idx=ctor_idx,
                    num_params=ind.num_params,
                    num_fields=len(fields),
                    fields=tuple(fields),
                    rec_fields=tuple(rec_fields),
                    ret_indices=tuple(ret_indices),
                )
                parsed_ctors.append(
                    (
                        ctor.id,
                        ctor.name,
                        ctor.ty.clone_budgeted(budget),
                        ctor_info,
                        tuple(field_is_prop),
                    )
                )
        finally:
            self._decls.pop(ind.id, None)

        if not res_can_be_prop or not parsed_ctors:
            allows_large_elim = True
        elif len(parsed_ctors) > 1:
            allows_large_elim = False
        else:
            _, _, _, cinfo, f_is_prop = parsed_ctors[0]
            nf = cinfo.num_fields
            ok = True
            for r in range(nf):
                if f_is_prop[r]:
                    continue
                expected_var = nf - 1 - r
                if not any(
                    idx.kind == TermKind.VAR and idx.index == expected_var
                    for idx in cinfo.ret_indices
                ):
                    ok = False
                    break
            allows_large_elim = ok

        if allows_large_elim:
            if ind.level_params == MAX_ARITY:
                raise KernelError("E-LIMIT:MEMORY_BUDGET", "LimitMemoryBudget")
            rec_level_params = ind.level_params + 1
            motive_level = Level.param_lvl(ind.level_params)
        else:
            rec_level_params = ind.level_params
            motive_level = Level.zero()

        rec_ty = _synthesize_recursor_type(
            ind,
            param_binders,
            index_binders,
            parsed_ctors,
            motive_level,
            budget,
        )

        ctor_ids = tuple(cid for cid, _, _, _, _ in parsed_ctors)
        ind_info = InductiveInfo(
            num_params=ind.num_params,
            num_indices=num_indices,
            result_level=res_level,
            allows_large_elim=allows_large_elim,
            ctor_ids=ctor_ids,
            rec_id=ind.rec_id,
        )
        rec_info = RecInfo(
            ind_id=ind.id,
            num_params=ind.num_params,
            num_indices=num_indices,
            num_minors=len(parsed_ctors),
            allows_large_elim=allows_large_elim,
            major_arg_pos=ind.num_params + 1 + len(parsed_ctors) + num_indices,
            ctor_ids=ctor_ids,
        )

        self._decls[ind.id] = Decl(
            id=ind.id,
            name=ind.name,
            level_params=ind.level_params,
            level_constraints=ind.level_constraints,
            eff_params=ind.eff_params,
            declared_eff=ind.declared_eff,
            ty=ind.ty,
            kind=KindInductive(ind_info),
        )
        self._order.append(ind.id)

        for cid, cname, cty, cinfo, _ in parsed_ctors:
            self._decls[cid] = Decl(
                id=cid,
                name=cname,
                level_params=ind.level_params,
                level_constraints=ind.level_constraints,
                eff_params=ind.eff_params,
                declared_eff=ind.declared_eff,
                ty=cty,
                kind=KindCtor(cinfo),
            )
            self._order.append(cid)

        self._decls[ind.rec_id] = Decl(
            id=ind.rec_id,
            name=ind.rec_name,
            level_params=rec_level_params,
            level_constraints=ind.level_constraints,
            eff_params=ind.eff_params,
            declared_eff=ind.declared_eff,
            ty=rec_ty,
            kind=KindRecursor(rec_info),
        )
        self._order.append(ind.rec_id)


# ---------- `"DCERT\x01"` Wire Decoder & Verifier ----------


@dataclass(frozen=True, slots=True)
class CertBundle:
    root_id: int
    decls: Tuple[DeclInput, ...]


@dataclass(frozen=True, slots=True)
class VerifiedCert:
    root_id: int
    root_eff: TaintEffect
    sha256: bytes
    steps_used: int


class _Reader:
    __slots__ = ("data", "pos")

    def __init__(self, data: bytes) -> None:
        self.data = data
        self.pos = 0

    def read_u8(self) -> int:
        if self.pos >= len(self.data):
            raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
        b = self.data[self.pos]
        self.pos += 1
        return b

    def read_bool(self) -> bool:
        b = self.read_u8()
        if b == 0:
            return False
        if b == 1:
            return True
        raise KernelError(
            "E-CERT-INVALID-TAG", f"CertInvalidTag {{ tag: {b} }}"
        )

    def read_u32(self) -> int:
        if self.pos + 4 > len(self.data):
            raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
        (val,) = struct.unpack_from("<I", self.data, self.pos)
        self.pos += 4
        return val

    def read_str(self, budget: KernelBudget) -> str:
        length = self.read_u32()
        end = self.pos + length
        if end > len(self.data):
            raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
        budget.charge_alloc(length + 24)
        raw = self.data[self.pos : end]
        self.pos = end
        try:
            return raw.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            raise KernelError("E-CERT-INVALID-UTF8", "CertInvalidUtf8") from exc

    def read_arity(self) -> int:
        count = self.read_u32()
        if count > MAX_ARITY:
            raise KernelError("E-LIMIT:MEMORY_BUDGET", "LimitMemoryBudget")
        return count

    def remaining(self) -> int:
        rem = len(self.data) - self.pos
        return rem if rem > 0 else 0


def _decode_taint_set(
    r: _Reader, budget: KernelBudget, tag: int
) -> frozenset[int]:
    length = r.read_u32()
    budget.charge_alloc(length * 16)
    items: List[int] = []
    prev: Optional[int] = None
    for _ in range(length):
        budget.charge_traversal()
        cur = r.read_u32()
        if prev is not None and prev >= cur:
            raise KernelError(
                "E-CERT-INVALID-TAG", f"CertInvalidTag {{ tag: {tag} }}"
            )
        items.append(cur)
        prev = cur
    return frozenset(items)


def _decode_taint(r: _Reader, budget: KernelBudget) -> TaintEffect:
    budget.charge_traversal()
    s_byte = r.read_u8()
    stratum = Stratum.from_u8(s_byte)
    offers = _decode_taint_set(r, budget, s_byte)
    eff_vars = _decode_taint_set(r, budget, s_byte)
    return TaintEffect(stratum, offers, eff_vars)


def _decode_level(r: _Reader, budget: KernelBudget) -> Level:
    # 0=Read(depth), 1=BuildSucc, 2=BuildMax, 3=BuildIMax
    stack: List[Tuple[int, int]] = [(0, 0)]
    vals: List[Level] = []
    while stack:
        op, depth = stack.pop()
        if op == 0:
            budget.check_depth(depth)
            budget.charge_traversal()
            tag = r.read_u8()
            if tag == 0:
                vals.append(Level.zero())
            elif tag == 1:
                stack.append((1, 0))
                stack.append((0, depth + 1))
            elif tag == 2:
                stack.append((2, 0))
                stack.append((0, depth + 1))
                stack.append((0, depth + 1))
            elif tag == 3:
                stack.append((3, 0))
                stack.append((0, depth + 1))
                stack.append((0, depth + 1))
            elif tag == 4:
                p = r.read_u32()
                vals.append(Level.param_lvl(p))
            else:
                raise KernelError(
                    "E-CERT-INVALID-TAG", f"CertInvalidTag {{ tag: {tag} }}"
                )
        elif op == 1:
            if not vals:
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            inner = vals.pop()
            budget.charge_alloc(24)
            vals.append(Level.succ(inner))
        elif op == 2:
            if len(vals) < 2:
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            b = vals.pop()
            a = vals.pop()
            budget.charge_alloc(32)
            vals.append(Level.max(a, b))
        else:
            if len(vals) < 2:
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            b = vals.pop()
            a = vals.pop()
            budget.charge_alloc(32)
            vals.append(Level.imax(a, b))
    if not vals:
        raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
    return vals.pop()


def _decode_term(r: _Reader, budget: KernelBudget) -> Term:
    # 0=Read(depth), 1=BuildPi(meta), 2=BuildLam(meta), 3=BuildApp, 4=BuildLet
    stack: List[Tuple[int, object]] = [(0, 0)]
    vals: List[Term] = []
    while stack:
        op, payload = stack.pop()
        if op == 0:
            depth = payload  # type: ignore[assignment]
            budget.check_depth(depth)
            budget.charge_traversal()
            tag = r.read_u8()
            if tag == 0:
                lvl = _decode_level(r, budget)
                budget.charge_alloc(24)
                vals.append(Term.sort(lvl))
            elif tag == 1:
                idx = r.read_u32()
                vals.append(Term.var(idx))
            elif tag == 2:
                cid = r.read_u32()
                lvl_count = r.read_u32()
                budget.charge_alloc(lvl_count * 24)
                lvls = tuple(_decode_level(r, budget) for _ in range(lvl_count))
                eff_count = r.read_u32()
                budget.charge_alloc(eff_count * 32)
                effs = tuple(_decode_taint(r, budget) for _ in range(eff_count))
                vals.append(Term.const(cid, lvls, effs))
            elif tag in (3, 4):
                rb = r.read_u8()
                role = RoleSlot.from_u8(rb)
                dom_eff = _decode_taint(r, budget)
                eff = _decode_taint(r, budget)
                stack.append((1 if tag == 3 else 2, (role, dom_eff, eff)))
                stack.append((0, depth + 1))  # cod / body
                stack.append((0, depth + 1))  # dom
            elif tag == 5:
                stack.append((3, None))
                stack.append((0, depth + 1))  # arg
                stack.append((0, depth + 1))  # fn
            elif tag == 6:
                stack.append((4, None))
                stack.append((0, depth + 1))  # body
                stack.append((0, depth + 1))  # val
                stack.append((0, depth + 1))  # dom
            else:
                raise KernelError(
                    "E-CERT-INVALID-TAG", f"CertInvalidTag {{ tag: {tag} }}"
                )
        elif op == 1:
            if len(vals) < 2:
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            cod = vals.pop()
            dom = vals.pop()
            role, dom_eff, latent_eff = payload  # type: ignore[misc]
            budget.charge_alloc(64)
            vals.append(Term.pi(role, dom_eff, latent_eff, dom, cod))
        elif op == 2:
            if len(vals) < 2:
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            body = vals.pop()
            dom = vals.pop()
            role, dom_eff, capture_eff = payload  # type: ignore[misc]
            budget.charge_alloc(64)
            vals.append(Term.lam(role, dom_eff, capture_eff, dom, body))
        elif op == 3:
            if len(vals) < 2:
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            arg = vals.pop()
            fn = vals.pop()
            budget.charge_alloc(32)
            vals.append(Term.app(fn, arg))
        else:
            if len(vals) < 3:
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            body = vals.pop()
            val = vals.pop()
            dom = vals.pop()
            budget.charge_alloc(48)
            vals.append(Term.let_in(dom, val, body))
    if not vals:
        raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
    return vals.pop()


def _decode_constraints(
    r: _Reader, budget: KernelBudget
) -> Tuple[Tuple[int, Level], ...]:
    n = r.read_u32()
    budget.charge_alloc(n * 32)
    out: List[Tuple[int, Level]] = []
    for _ in range(n):
        p = r.read_u32()
        l = _decode_level(r, budget)
        out.append((p, l))
    return tuple(out)


def _decode_decl(r: _Reader, budget: KernelBudget) -> DeclInput:
    tag = r.read_u8()
    if tag in (1, 2):
        cid = r.read_u32()
        name = r.read_str(budget)
        level_params = r.read_arity()
        eff_params = r.read_arity()
        declared_eff = _decode_taint(r, budget)
        totality = Totality.PARTIAL if r.read_bool() else Totality.TOTAL
        transparent = tag == 1 and r.read_bool()
        level_constraints = _decode_constraints(r, budget)
        ty = _decode_term(r, budget)
        body = _decode_term(r, budget)
        if tag == 1:
            return DeclDef(
                id=cid,
                name=name,
                level_params=level_params,
                eff_params=eff_params,
                declared_eff=declared_eff,
                totality=totality,
                ty=ty,
                val=body,
                transparent=transparent,
                level_constraints=level_constraints,
            )
        return DeclThm(
            id=cid,
            name=name,
            level_params=level_params,
            eff_params=eff_params,
            declared_eff=declared_eff,
            totality=totality,
            ty=ty,
            proof=body,
            level_constraints=level_constraints,
        )
    if tag == 3:
        cid = r.read_u32()
        name = r.read_str(budget)
        level_params = r.read_arity()
        eff_params = r.read_arity()
        declared_eff = _decode_taint(r, budget)
        num_params = r.read_arity()
        mutual_count = r.read_u32()
        rec_id = r.read_u32()
        rec_name = r.read_str(budget)
        level_constraints = _decode_constraints(r, budget)
        ty = _decode_term(r, budget)
        ctor_count = r.read_arity()
        budget.charge_alloc(ctor_count * 48)
        ctors = tuple(
            CtorInput(
                id=r.read_u32(),
                name=r.read_str(budget),
                ty=_decode_term(r, budget),
            )
            for _ in range(ctor_count)
        )
        return DeclInductive(
            InductiveInput(
                id=cid,
                name=name,
                level_params=level_params,
                eff_params=eff_params,
                declared_eff=declared_eff,
                num_params=num_params,
                mutual_count=mutual_count,
                ty=ty,
                ctors=ctors,
                rec_id=rec_id,
                rec_name=rec_name,
                level_constraints=level_constraints,
            )
        )
    if tag == 4:
        cid = r.read_u32()
        name = r.read_str(budget)
        summary = r.read_str(budget)
        has_lean_anchors = r.read_bool()
        return DeclOffer(
            id=cid,
            name=name,
            summary=summary,
            has_lean_anchors=has_lean_anchors,
        )
    if tag == 5:
        cid = r.read_u32()
        name = r.read_str(budget)
        summary = r.read_str(budget)
        return DeclReading(id=cid, name=name, summary=summary)
    raise KernelError(
        "E-CERT-INVALID-TAG", f"CertInvalidTag {{ tag: {tag} }}"
    )


def _decode_bundle(r: _Reader, budget: KernelBudget) -> CertBundle:
    version = r.read_u32()
    if version != DCERT_VERSION:
        raise KernelError(
            "E-CERT-BAD-VERSION", f"CertBadVersion {{ got: {version} }}"
        )
    root_id = r.read_u32()
    decl_count = r.read_u32()
    budget.charge_alloc(decl_count * 64)
    decls = tuple(_decode_decl(r, budget) for _ in range(decl_count))
    return CertBundle(root_id=root_id, decls=decls)


def decode_dcert(
    data: bytes, budget: KernelBudget
) -> Tuple[CertBundle, bytes]:
    """Decode `"DCERT\\x01"` bytes, validating magic, SHA-256, and zero trailing bytes."""
    if len(data) < len(DCERT_MAGIC) + 12 + 32:
        raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
    if data[: len(DCERT_MAGIC)] != DCERT_MAGIC:
        raise KernelError("E-CERT-BAD-MAGIC", "CertBadMagic")
    payload_end = len(data) - 32
    payload = data[:payload_end]
    claimed_hash = data[payload_end:]
    computed_hash = hashlib.sha256(payload).digest()
    checksum_ok = computed_hash == claimed_hash

    r = _Reader(payload[len(DCERT_MAGIC) :])
    bundle: Optional[CertBundle] = None
    decode_err: Optional[KernelError] = None
    try:
        bundle = _decode_bundle(r, budget)
    except KernelError as exc:
        decode_err = exc

    if not checksum_ok:
        if bundle is not None and r.remaining() > 0:
            end = len(DCERT_MAGIC) + r.pos
            if hashlib.sha256(data[:end]).digest() == data[end : end + 32]:
                raise KernelError(
                    "E-CERT-TRAILING-BYTES",
                    f"CertTrailingBytes {{ extra: {r.remaining()} }}",
                )
        raise KernelError("E-CERT-BAD-CHECKSUM", "CertBadChecksum")

    if decode_err is not None:
        raise decode_err
    if r.remaining() != 0:
        raise KernelError(
            "E-CERT-TRAILING-BYTES",
            f"CertTrailingBytes {{ extra: {r.remaining()} }}",
        )
    if bundle is None:
        raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
    return bundle, computed_hash


def verify_dcert_bundle(
    cert_bytes: bytes, budget: Optional[KernelBudget] = None
) -> Tuple[VerifiedCert, Env]:
    """Verify a self-contained `.dcert` bundle without a separate goal bundle."""
    b = budget if budget is not None else KernelBudget()
    bundle, sha256 = decode_dcert(cert_bytes, b)
    env = Env()
    for decl in bundle.decls:
        env.add_decl(decl, b)
    root_decl = env.get(bundle.root_id)
    if root_decl is None:
        raise KernelError(
            "E-CERT-MISSING-ROOT",
            f"CertMissingRoot {{ root_id: {bundle.root_id} }}",
        )
    if not isinstance(root_decl.kind, (KindDef, KindThm)):
        raise KernelError("E-CERT-ROOT-MISMATCH", "CertRootGoalMismatch")
    verified = VerifiedCert(
        root_id=bundle.root_id,
        root_eff=root_decl.declared_eff,
        sha256=sha256,
        steps_used=b.steps,
    )
    return verified, env


def verify_dcert_against_goal_bundle(
    cert_bytes: bytes,
    goal_bytes: bytes,
    budget: Optional[KernelBudget] = None,
) -> Tuple[VerifiedCert, Env]:
    """Verify a `.dcert` certificate against an independently supplied goal bundle."""
    b = budget if budget is not None else KernelBudget()
    goal, _ = decode_dcert(goal_bytes, b)
    vocabulary = Env()
    signature: Optional[
        Tuple[
            Term,
            TaintEffect,
            int,
            int,
            Tuple[Tuple[int, Level], ...],
        ]
    ] = None
    for decl in goal.decls:
        if isinstance(decl, (DeclDef, DeclThm)) and decl.id == goal.root_id:
            if signature is not None:
                raise KernelError(
                    "E-KERNEL-DUPLICATE-CONST",
                    f"DuplicateConstId {{ id: {decl.id} }}",
                )
            _check_parameters(
                decl.level_params,
                decl.eff_params,
                decl.level_constraints,
                b,
            )
            decl.declared_eff.validate(0)
            decl.declared_eff.forbid_reading_u()
            signature = (
                decl.ty,
                decl.declared_eff,
                decl.level_params,
                decl.eff_params,
                decl.level_constraints,
            )
        else:
            vocabulary.add_decl(decl, b)

    if vocabulary.get(goal.root_id) is not None or signature is None:
        raise KernelError("E-CERT-ROOT-MISMATCH", "CertRootGoalMismatch")

    ty, eff, levels, effects, constraints = signature
    scan = scan_term_taint_and_scope(
        vocabulary, ty, goal.root_id, levels, effects, None, b
    )
    if not scan.le_taint(eff):
        raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")
    check_term_is_sort(vocabulary, [], ty, b)

    bundle, sha256 = decode_dcert(cert_bytes, b)
    env = Env()
    for decl in bundle.decls:
        env.add_decl(decl, b)
    root_decl = env.get(bundle.root_id)
    if root_decl is None:
        raise KernelError(
            "E-CERT-MISSING-ROOT",
            f"CertMissingRoot {{ root_id: {bundle.root_id} }}",
        )
    if (
        not isinstance(root_decl.kind, (KindDef, KindThm))
        or root_decl.level_constraints != constraints
        or root_decl.level_params != levels
        or root_decl.eff_params != effects
    ):
        raise KernelError("E-CERT-ROOT-MISMATCH", "CertRootGoalMismatch")

    for cid in vocabulary.decl_order():
        if vocabulary.get(cid) != env.get(cid):
            raise KernelError("E-CERT-ROOT-MISMATCH", "CertRootGoalMismatch")

    if not root_decl.declared_eff.le_taint(eff):
        raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")
    if not is_def_eq_with_ctx(env, [], root_decl.ty, ty, b):
        raise KernelError("E-CERT-ROOT-MISMATCH", "CertRootGoalMismatch")

    verified = VerifiedCert(
        root_id=bundle.root_id,
        root_eff=root_decl.declared_eff,
        sha256=sha256,
        steps_used=b.steps,
    )
    return verified, env


def verify_dcert_clean_s1(
    cert_bytes: bytes,
    goal_bytes: bytes,
    budget: Optional[KernelBudget] = None,
) -> Tuple[VerifiedCert, Env]:
    """Verify a `.dcert` certificate and enforce a closed clean-S1 root bound."""
    verified, env = verify_dcert_against_goal_bundle(
        cert_bytes, goal_bytes, budget
    )
    if not verified.root_eff.is_clean_s1():
        raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")
    return verified, env


def _collect_export_cone(
    env: Env, root_id: int, budget: KernelBudget
) -> List[int]:
    seen = set([root_id])
    work: List[int] = [root_id]

    def enqueue(cid: int) -> None:
        if cid not in seen:
            seen.add(cid)
            work.append(cid)

    def walk_term(t: Term) -> None:
        stack: List[Tuple[Term, int]] = [(t, 0)]
        while stack:
            node, depth = stack.pop()
            budget.check_depth(depth)
            budget.charge_traversal()
            if node.kind == TermKind.CONST:
                enqueue(node.cid)
            elif node.kind in (TermKind.PI, TermKind.LAM, TermKind.APP):
                if node.t2 is not None:
                    stack.append((node.t2, depth + 1))
                if node.t1 is not None:
                    stack.append((node.t1, depth + 1))
            elif node.kind == TermKind.LET:
                if node.t3 is not None:
                    stack.append((node.t3, depth + 1))
                if node.t2 is not None:
                    stack.append((node.t2, depth + 1))
                if node.t1 is not None:
                    stack.append((node.t1, depth + 1))

    while work:
        cid = work.pop()
        decl = env.get(cid)
        if decl is None:
            raise KernelError(
                "E-KERNEL-UNKNOWN-CONST", f"UnknownConst {{ id: {cid} }}"
            )
        walk_term(decl.ty)
        kind = decl.kind
        if isinstance(kind, KindDef):
            walk_term(kind.val)
        elif isinstance(kind, KindThm):
            walk_term(kind.proof)
        elif isinstance(kind, KindInductive):
            for c_id in kind.info.ctor_ids:
                enqueue(c_id)
            enqueue(kind.info.rec_id)
        elif isinstance(kind, KindCtor):
            enqueue(kind.info.ind_id)
        elif isinstance(kind, KindRecursor):
            enqueue(kind.info.ind_id)
            for c_id in kind.info.ctor_ids:
                enqueue(c_id)

    cone: List[int] = []
    for cid in env.decl_order():
        budget.charge_traversal()
        if cid in seen:
            cone.append(cid)
    return cone


def check_export_clean_s1(
    env: Env, root_id: int, budget: Optional[KernelBudget] = None
) -> None:
    """Enforce the FW2 taint gate for Lean 4 export on `root_id`'s dependency cone."""
    if env.get(root_id) is None:
        raise KernelError(
            "E-CERT-MISSING-ROOT", f"CertMissingRoot {{ root_id: {root_id} }}"
        )
    active_budget = budget if budget is not None else KernelBudget.default()
    cone = _collect_export_cone(env, root_id, active_budget)
    for cid in cone:
        decl = env.get(cid)
        if decl is None:
            raise KernelError(
                "E-KERNEL-UNKNOWN-CONST", f"UnknownConst {{ id: {cid} }}"
            )
        if decl.declared_eff.stratum == Stratum.S3:
            raise KernelError("E-FW2-OFFER-LEAN-ANCHOR", "OfferLeanAnchor")
        if not decl.declared_eff.is_clean_s1() or decl.eff_params > 0:
            raise KernelError("E-FW2-TAINT-DROP", "TaintDrop")


def _build_kernel_budget(
    max_steps: int,
    max_branches: int,
    max_traversals: int,
    max_depth: int,
    max_alloc: int,
) -> KernelBudget:
    budget = KernelBudget.tight(
        DEFAULT_MAX_STEPS
        if max_steps == 0
        else min(max_steps, CEILING_MAX_STEPS),
        DEFAULT_MAX_LEVEL_BRANCHES
        if max_branches == 0
        else min(max_branches, CEILING_MAX_LEVEL_BRANCHES),
        DEFAULT_MAX_TRAVERSALS
        if max_traversals == 0
        else min(max_traversals, CEILING_MAX_TRAVERSALS),
        DEFAULT_MAX_DEPTH
        if max_depth == 0
        else min(max_depth, CEILING_MAX_DEPTH),
    )
    budget.max_alloc_bytes = (
        DEFAULT_MAX_ALLOC_BYTES
        if max_alloc == 0
        else min(max_alloc, CEILING_MAX_ALLOC_BYTES)
    )
    return budget


def _verify_kernel_framed(
    payload: bytes, with_alloc_field: bool
) -> Dict[str, object]:
    try:
        pos = 0

        def read_u32() -> int:
            nonlocal pos
            if pos + 4 > len(payload):
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            (v,) = struct.unpack_from("<I", payload, pos)
            pos += 4
            return v

        max_steps = read_u32()
        max_branches = read_u32()
        max_traversals = read_u32()
        max_depth = read_u32()
        max_alloc = read_u32() if with_alloc_field else 0
        dcert_len = read_u32()
        if pos + dcert_len > len(payload):
            raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
        dcert_bytes = payload[pos : pos + dcert_len]
        pos += dcert_len
        goal_len = read_u32()
        if goal_len == 0 or pos + goal_len > len(payload):
            raise KernelError("E-CERT-ROOT-MISMATCH", "CertRootGoalMismatch")
        goal_bytes = payload[pos : pos + goal_len]
        pos += goal_len
        if pos < len(payload):
            raise KernelError(
                "E-CERT-TRAILING-BYTES",
                f"CertTrailingBytes {{ extra: {len(payload) - pos} }}",
            )

        budget = _build_kernel_budget(
            max_steps,
            max_branches,
            max_traversals,
            max_depth,
            max_alloc,
        )
        verified, _ = verify_dcert_against_goal_bundle(
            dcert_bytes, goal_bytes, budget
        )
        return {
            "ok": True,
            "root_id": verified.root_id,
            "sha256": verified.sha256.hex(),
            "stratum": verified.root_eff.stratum.as_str(),
            "steps": verified.steps_used,
            "level_branches": budget.level_branches,
            "traversals": budget.traversals,
            "alloc_bytes": budget.alloc_bytes,
        }
    except KernelError as exc:
        return {
            "ok": False,
            "code": exc.code,
            "detail": exc.detail,
        }


def verify_kernel_op1_frame(payload: bytes) -> Dict[str, object]:
    """Emulate `daoli-kernel-wasm` op 1 wire protocol in pure Python."""
    return _verify_kernel_framed(payload, False)


def verify_kernel_op5_frame(payload: bytes) -> Dict[str, object]:
    """Emulate `daoli-kernel-wasm` op 5 budgeted verify wire protocol in pure Python."""
    return _verify_kernel_framed(payload, True)


def verify_kernel_op2_export_gate(cert_bytes: bytes) -> Dict[str, object]:
    """Emulate `daoli-kernel-wasm` op 2 bundle check + FW2 S1 export gate."""
    try:
        budget = _build_kernel_budget(0, 0, 0, 0, 0)
        verified, env = verify_dcert_bundle(cert_bytes, budget)
        check_export_clean_s1(env, verified.root_id, budget)
        return {
            "ok": True,
            "root_id": verified.root_id,
            "sha256": verified.sha256.hex(),
        }
    except KernelError as exc:
        return {
            "ok": False,
            "code": exc.code,
            "detail": exc.detail,
        }


def verify_kernel_op6_frame(payload: bytes) -> Dict[str, object]:
    """Emulate `daoli-kernel-wasm` op 6 budgeted export gate in pure Python."""
    try:
        pos = 0

        def read_u32() -> int:
            nonlocal pos
            if pos + 4 > len(payload):
                raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
            (v,) = struct.unpack_from("<I", payload, pos)
            pos += 4
            return v

        max_steps = read_u32()
        max_branches = read_u32()
        max_traversals = read_u32()
        max_depth = read_u32()
        max_alloc = read_u32()
        dcert_len = read_u32()
        if pos + dcert_len > len(payload):
            raise KernelError("E-CERT-TRUNCATED", "CertTruncated")
        dcert_bytes = payload[pos : pos + dcert_len]
        pos += dcert_len
        if pos < len(payload):
            raise KernelError(
                "E-CERT-TRAILING-BYTES",
                f"CertTrailingBytes {{ extra: {len(payload) - pos} }}",
            )
        budget = _build_kernel_budget(
            max_steps,
            max_branches,
            max_traversals,
            max_depth,
            max_alloc,
        )
        verified, env = verify_dcert_bundle(dcert_bytes, budget)
        check_export_clean_s1(env, verified.root_id, budget)
        return {
            "ok": True,
            "root_id": verified.root_id,
            "sha256": verified.sha256.hex(),
            "stratum": verified.root_eff.stratum.as_str(),
            "steps": verified.steps_used,
            "level_branches": budget.level_branches,
            "traversals": budget.traversals,
            "alloc_bytes": budget.alloc_bytes,
        }
    except KernelError as exc:
        return {
            "ok": False,
            "code": exc.code,
            "detail": exc.detail,
        }


def _main() -> int:
    import base64
    import json
    import sys

    if len(sys.argv) != 2 or sys.argv[1] != "--batch-json":
        sys.stderr.write("usage: python3 -B -O dcert_referee.py --batch-json\n")
        return 2
    reqs = json.load(sys.stdin)
    out = []
    for item in reqs:
        op = item["op"]
        if op == 1:
            cert_b = base64.b64decode(item["cert"])
            goal_b = base64.b64decode(item["goal"])
            frame = b"".join(
                (
                    bytes(16),
                    struct.pack("<I", len(cert_b)),
                    cert_b,
                    struct.pack("<I", len(goal_b)),
                    goal_b,
                )
            )
            out.append(verify_kernel_op1_frame(frame))
        elif op == 2:
            cert_b = base64.b64decode(item["cert"])
            out.append(verify_kernel_op2_export_gate(cert_b))
        elif op == 5:
            frame = base64.b64decode(item["frame"])
            out.append(verify_kernel_op5_frame(frame))
        elif op == 6:
            frame = base64.b64decode(item["frame"])
            out.append(verify_kernel_op6_frame(frame))
        else:
            out.append({"ok": False, "code": "E-ABI-UNKNOWN-OP"})
    json.dump(out, sys.stdout)
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
