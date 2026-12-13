"""Independent format-1 reader. The sole input from a sender is a byte string."""

from collections.abc import Callable, Sequence
import json
import math
from numbers import Integral, Real


_SCALE = 1024
_LIMIT = 2048
_ZERO = b"[1,[[4,0]]]"
_Program = tuple[tuple[int, ...], ...]


def _encode(program: _Program) -> bytes:
    return json.dumps([1, program], separators=(",", ":")).encode("ascii")


def _decode(wire: bytes) -> _Program:
    if type(wire) is not bytes or not 0 < len(wire) <= _LIMIT:
        raise ValueError("expected 1 to 2048 bytes")
    if any(ch not in b"0123456789-,[]" for ch in wire):
        raise ValueError("only compact arrays of integers allowed")
    try:
        data = json.loads(wire.decode("ascii"))
    except RecursionError as exc:
        raise ValueError("invalid nesting") from exc
    if (not isinstance(data, list) or len(data) != 2 or data[0] != 1
            or not isinstance(data[1], list) or not 1 <= len(data[1]) <= 32):
        raise ValueError("invalid format version or instruction count")
    used = set()
    for i, op in enumerate(data[1]):
        if (not isinstance(op, list) or not op
                or any(type(n) is not int or abs(n) > 32767 for n in op)):
            raise ValueError(f"invalid fields at {i}")
        tag = op[0]
        if tag == 0 and len(op) == 19 and op[1] in (0, 16) and 0 <= op[2] <= _SCALE:
            refs = []
        elif tag == 1 and len(op) == 2 and 0 <= op[1] < 40:
            refs = []
        elif (tag == 2 and len(op) == 3) or (tag == 3 and len(op) == 4):
            refs = op[1:3]
        elif tag == 4 and 2 <= len(op) <= 18 and len(op) % 2 == 0:
            refs = op[2::2]
        else:
            raise ValueError(f"invalid instruction at {i}")
        if any(not 0 <= j < i for j in refs):
            raise ValueError(f"expected earlier instruction at {i}")
        used.update(refs)
    # Edges strictly descend. Every non-root having a user implies reachability.
    if tag not in (0, 4) or len(used) != len(data[1]) - 1:
        raise ValueError("invalid root or unreachable instruction")
    program = tuple(tuple(op) for op in data[1])
    if _encode(program) != wire:
        raise ValueError("noncanonical encoding")
    return program


def _finite(v: float) -> float:
    if not math.isfinite(v):
        raise ValueError("nonfinite value")
    return v


def _read(program: _Program, row: Sequence[float]) -> float:
    try:
        if len(row) != 40 or any(isinstance(x, bool) or not isinstance(x, Real) for x in row):
            raise ValueError("expected 40 real readings")
        x = tuple(_finite(float(v)) for v in row)
    except (TypeError, OverflowError) as exc:
        raise ValueError("invalid readings") from exc
    values = []
    for op in program:
        tag = op[0]
        if tag == 0:
            dot = 0.0
            for i, w in enumerate(op[3:], start=op[1]):
                dot += x[i] * (w / _SCALE)
            v = (op[2] / _SCALE) * math.tanh(_finite(dot))
        elif tag == 1:
            v = x[op[1]]
        elif tag == 2:
            v = values[op[1]] * values[op[2]]
        elif tag == 3:
            v = values[op[1]] if values[op[2]] <= op[3] / _SCALE else -values[op[1]]
        else:
            v = op[1] / _SCALE
            for j in range(2, len(op), 2):
                v += values[op[j]] * (op[j + 1] / _SCALE)
            v = max(-1.0, min(1.0, _finite(v)))
        values.append(_finite(v))
    return values[-1]


def compile_word(wire: bytes) -> Callable[[Sequence[float]], float]:
    """Validate once and return a pure predictor of the signed mean."""
    program = _decode(wire)
    return lambda row: _read(program, row)


def _reverse(program: _Program) -> bytes:
    # tanh and clipping to [-1,1] are odd. Negate only the root's weights.
    root = list(program[-1])
    fields = range(3, 19) if root[0] == 0 else range(1, len(root), 2)
    for i in fields:
        root[i] *= -1
    return _encode((*program[:-1], tuple(root)))


def review(wire: bytes, xs: list[list[float]], ys: list[int]) -> tuple[bytes, str]:
    """Minimize paid-sample loss among deliverable proposals. Ties keep, then retire."""
    program = _decode(wire)
    if len(xs) != len(ys) or any(isinstance(y, bool) or not isinstance(y, Integral)
                                 or y not in (-1, 1) for y in ys):
        raise ValueError("one signed outcome per reading required")
    predictions = [_read(program, row) for row in xs]
    keep = math.fsum((int(y) - p) ** 2 for p, y in zip(predictions, ys, strict=True))
    choices = [(keep, wire, "keep"), (len(ys), _ZERO, "retire")]
    opposite = _reverse(program)
    if len(opposite) <= _LIMIT:
        flip = math.fsum((int(y) + p) ** 2 for p, y in zip(predictions, ys, strict=True))
        choices.append((flip, opposite, "reverse"))
    _, output, decision = min(choices, key=lambda item: item[0])
    return output, decision


def text(wire: bytes) -> str:
    """Render the checked instructions as a calculation with exact coefficients."""
    program = _decode(wire)
    lines = ["输入 x[0..39]。先算前面的项，再算引用它们的项。"]
    for i, op in enumerate(program):
        if op[0] == 0:
            dot = " + ".join(f"({w}/1024) × x[{j}]" for j, w in enumerate(op[3:], op[1]) if w)
            formula = f"({op[2]}/1024) × tanh({dot or '0'})"
        elif op[0] == 1:
            formula = f"x[{op[1]}]"
        elif op[0] == 2:
            formula = f"v{op[1]} × v{op[2]}"
        elif op[0] == 3:
            formula = f"若 v{op[2]} ≤ {op[3]}/1024 则取 v{op[1]}，否则取 −v{op[1]}"
        else:
            terms = [f"{op[1]}/1024"]
            terms.extend(f"({op[j+1]}/1024) × v{op[j]}" for j in range(2, len(op), 2))
            formula = f"把 {' + '.join(terms)} 限制到 [−1,1]"
        lines.append(f"v{i} = {formula}")
    lines.append(f"有符号均值 p = v{len(program)-1}。正号的预测概率为 (1+p)/2。")
    return "\n".join(lines)
