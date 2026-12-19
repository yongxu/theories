"""Layer-2 Kraft-1 prefix-free binary codec for Wen M0.

Implements an instantaneous, self-delimiting pure-bitstring ('0'/'1') encoding
for Layer-1 discourse operation streams. Every OpCode plus a stream-terminating
STOP codeword occupies a leaf in a complete prefix-free binary tree whose exact
Kraft sum equals Fraction(1, 1).

Stdlib only, zero floats, zero bare asserts, zero CJK characters.
"""
from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from ..articulation import Op, OpCode
from ..semantics import Sort, StanceAction
from .protocol import CodecError

_STOP_SYMBOL: str = "STOP"
_STOP_BITS: str = "000"

# Complete binary prefix-free code over 14 leaves (13 OpCodes + STOP):
#   2 leaves at length 3  -> 2 * (1/8)  = 1/4
#  12 leaves at length 4  -> 12 * (1/16) = 3/4
#  Exact Kraft sum        -> 1/4 + 3/4   = Fraction(1, 1)
_OPCODE_BITS: dict[OpCode, str] = {
    OpCode.INTRO_FORALL: "001",
    OpCode.INTRO_EXISTS: "0100",
    OpCode.APPLY_SAFE: "0101",
    OpCode.OBS_SAME_DIFF_HARM: "0110",
    OpCode.OBS_SAME_ALL_SAFE: "0111",
    OpCode.TAG_EVIDENTIAL_FINITE: "1000",
    OpCode.BRIDGE_NO_SPLIT: "1001",
    OpCode.CLAIM_UNIVERSAL_SAFE: "1010",
    OpCode.GUARD_UNRESOLVED: "1011",
    OpCode.STANCE_YUAN: "1100",
    OpCode.CLAIM_ENTAILED_OUGHT: "1101",
    OpCode.PROMOTE_TO_LI: "1110",
    OpCode.EXIST_IN_DOMAIN: "1111",
}

_ALL_CODEWORDS: dict[str, str] = {
    _STOP_SYMBOL: _STOP_BITS,
    **{code.value: bits for code, bits in _OPCODE_BITS.items()},
}

_BITS_TO_SYMBOL: dict[str, OpCode | None] = {
    _STOP_BITS: None,
    **{bits: code for code, bits in _OPCODE_BITS.items()},
}

_MIN_OPCODE_LEN: int = min(len(cw) for cw in _BITS_TO_SYMBOL)
_MAX_OPCODE_LEN: int = max(len(cw) for cw in _BITS_TO_SYMBOL)

_SORT_TO_BIT: dict[Sort, str] = {
    Sort.SIT: "0",
    Sort.ACT: "1",
}
_BIT_TO_SORT: dict[str, Sort] = {
    "0": Sort.SIT,
    "1": Sort.ACT,
}

_STANCE_TO_BIT: dict[StanceAction, str] = {
    StanceAction.HOLD: "0",
    StanceAction.ACT: "1",
}
_BIT_TO_STANCE: dict[str, StanceAction] = {
    "0": StanceAction.HOLD,
    "1": StanceAction.ACT,
}

_NO_ARG_OPCODES: frozenset[OpCode] = frozenset(
    {
        OpCode.APPLY_SAFE,
        OpCode.OBS_SAME_DIFF_HARM,
        OpCode.OBS_SAME_ALL_SAFE,
        OpCode.TAG_EVIDENTIAL_FINITE,
        OpCode.BRIDGE_NO_SPLIT,
        OpCode.CLAIM_UNIVERSAL_SAFE,
        OpCode.GUARD_UNRESOLVED,
        OpCode.PROMOTE_TO_LI,
    }
)

_SORT_OPCODES: frozenset[OpCode] = frozenset(
    {
        OpCode.INTRO_FORALL,
        OpCode.INTRO_EXISTS,
    }
)

_STANCE_OPCODES: frozenset[OpCode] = frozenset(
    {
        OpCode.STANCE_YUAN,
        OpCode.CLAIM_ENTAILED_OUGHT,
    }
)


def _is_exact_int(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _validate_bitstring(bits: object) -> str:
    if not isinstance(bits, str):
        raise CodecError(f"expected bitstring str, got {type(bits).__name__}")
    if not bits:
        raise CodecError("empty bitstring")
    for idx, ch in enumerate(bits):
        if ch not in ("0", "1"):
            raise CodecError(f"non-binary character {ch!r} at bit offset {idx}")
    return bits


def _encode_elias_gamma(value: int) -> str:
    """Encode a positive integer (value >= 1) using Elias gamma coding."""
    if not _is_exact_int(value) or value < 1:
        raise CodecError(f"Elias gamma requires integer >= 1, got {value!r}")
    zero_count = value.bit_length() - 1
    return ("0" * zero_count) + format(value, "b")


def _decode_elias_gamma(bits: str, pos: int) -> tuple[int, int]:
    """Decode a positive integer using Elias gamma coding starting at pos."""
    n = len(bits)
    if pos >= n:
        raise CodecError(f"truncated Elias-gamma value at bit offset {pos}")
    zero_count = 0
    cursor = pos
    while cursor < n and bits[cursor] == "0":
        zero_count += 1
        cursor += 1
    if cursor >= n:
        raise CodecError(f"unterminated Elias-gamma prefix at bit offset {pos}")
    end = cursor + zero_count + 1
    if end > n:
        raise CodecError(
            f"truncated Elias-gamma value at bit offset {pos}: need {end - pos} bits, have {n - pos}"
        )
    return int(bits[cursor:end], 2), end


def _encode_zigzag_gamma(value: int) -> str:
    """Encode any signed integer losslessly via ZigZag mapping + Elias gamma."""
    if not _is_exact_int(value):
        raise CodecError(f"expected exact int, got {value!r}")
    mapped = (2 * value) if value >= 0 else (-2 * value - 1)
    return _encode_elias_gamma(mapped + 1)


def _decode_zigzag_gamma(bits: str, pos: int) -> tuple[int, int]:
    """Decode any signed integer encoded via ZigZag mapping + Elias gamma."""
    gamma_val, end = _decode_elias_gamma(bits, pos)
    mapped = gamma_val - 1
    if mapped % 2 == 0:
        return mapped // 2, end
    return -((mapped + 1) // 2), end


def _encode_utf8_string(text: str) -> str:
    """Encode a non-empty UTF-8 string as Elias-gamma(byte_len) + raw bytes."""
    if not isinstance(text, str) or not text:
        raise CodecError(f"domain_id must be a non-empty str, got {text!r}")
    try:
        raw = text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise CodecError(f"domain_id contains invalid UTF-8 scalar values: {exc}") from exc
    if not raw:
        raise CodecError("domain_id encoded to zero UTF-8 bytes")
    byte_bits = "".join(format(b, "08b") for b in raw)
    return _encode_elias_gamma(len(raw)) + byte_bits


def _decode_utf8_string(bits: str, pos: int) -> tuple[str, int]:
    """Decode a non-empty UTF-8 string prefixed by Elias-gamma(byte_len)."""
    byte_len, cursor = _decode_elias_gamma(bits, pos)
    bit_len = byte_len * 8
    end = cursor + bit_len
    if end > len(bits):
        raise CodecError(
            f"truncated UTF-8 payload at bit offset {cursor}: need {bit_len} bits, have {len(bits) - cursor}"
        )
    raw = bytes(int(bits[i : i + 8], 2) for i in range(cursor, end, 8))
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise CodecError(f"invalid UTF-8 bytes at bit offset {cursor}: {exc}") from exc
    if not text:
        raise CodecError(f"decoded empty UTF-8 domain_id at bit offset {cursor}")
    return text, end


def _encode_payload(op: Op) -> str:
    code = op.code
    arg = op.arg

    if code in _NO_ARG_OPCODES:
        if arg is not None:
            raise CodecError(f"{code.value} expects arg=None, got {arg!r}")
        return ""

    if code in _SORT_OPCODES:
        if not isinstance(arg, Sort):
            raise CodecError(f"{code.value} expects Sort arg, got {arg!r}")
        return _SORT_TO_BIT[arg]

    if code in _STANCE_OPCODES:
        if not isinstance(arg, StanceAction):
            raise CodecError(f"{code.value} expects StanceAction arg, got {arg!r}")
        return _STANCE_TO_BIT[arg]

    if code == OpCode.EXIST_IN_DOMAIN:
        if not isinstance(arg, tuple) or len(arg) != 2:
            raise CodecError(
                f"{code.value} expects (domain_id, level | None), got {arg!r}"
            )
        domain_id, explicit_level = arg
        domain_bits = _encode_utf8_string(domain_id)
        if explicit_level is None:
            level_bits = "0"
        elif _is_exact_int(explicit_level):
            level_bits = "1" + _encode_zigzag_gamma(explicit_level)
        else:
            raise CodecError(
                f"{code.value} explicit_level must be exact int or None, got {explicit_level!r}"
            )
        return domain_bits + level_bits

    raise CodecError(f"unsupported OpCode: {code!r}")


def _decode_opcode(bits: str, pos: int) -> tuple[OpCode | None, str, int]:
    """Match the unique instantaneous prefix-free codeword starting at pos."""
    n = len(bits)
    if pos >= n:
        raise CodecError(f"unexpected end of bitstring at offset {pos}")
    max_width = min(_MAX_OPCODE_LEN, n - pos)
    for width in range(_MIN_OPCODE_LEN, max_width + 1):
        candidate = bits[pos : pos + width]
        if candidate in _BITS_TO_SYMBOL:
            return _BITS_TO_SYMBOL[candidate], candidate, pos + width
    raise CodecError(
        f"truncated opcode at bit offset {pos}: remaining={bits[pos:]!r}"
    )


def _decode_payload(code: OpCode, bits: str, pos: int) -> tuple[object, object, int]:
    """Decode typed payload for code; returns (op_arg, explain_arg, new_pos)."""
    n = len(bits)

    if code in _NO_ARG_OPCODES:
        return None, None, pos

    if code in _SORT_OPCODES:
        if pos >= n:
            raise CodecError(f"truncated Sort payload for {code.value} at bit offset {pos}")
        sort_val = _BIT_TO_SORT[bits[pos]]
        return sort_val, sort_val.value, pos + 1

    if code in _STANCE_OPCODES:
        if pos >= n:
            raise CodecError(
                f"truncated StanceAction payload for {code.value} at bit offset {pos}"
            )
        stance_val = _BIT_TO_STANCE[bits[pos]]
        return stance_val, stance_val.value, pos + 1

    if code == OpCode.EXIST_IN_DOMAIN:
        domain_id, cursor = _decode_utf8_string(bits, pos)
        if cursor >= n:
            raise CodecError(
                f"truncated level presence bit for {code.value} at bit offset {cursor}"
            )
        presence = bits[cursor]
        cursor += 1
        if presence == "0":
            explicit_level: int | None = None
        else:
            explicit_level, cursor = _decode_zigzag_gamma(bits, cursor)
        return (
            (domain_id, explicit_level),
            {"domain_id": domain_id, "explicit_level": explicit_level},
            cursor,
        )

    raise CodecError(f"unsupported OpCode during decode: {code!r}")


class BinaryPrefixCodec:
    """Instantaneous self-delimiting Kraft-1 prefix-free binary codec for Wen M0."""

    name: str = "binary-prefix"

    def encode(self, ops: Sequence[Op]) -> str:
        """Encode a Layer-1 op stream into a pure '0'/'1' bitstring."""
        return self.encode_bits(ops)

    def decode(self, bits: str) -> tuple[Op, ...]:
        """Decode a pure '0'/'1' bitstring back into the exact Layer-1 op stream."""
        return self.decode_bits(bits)

    def encode_bits(self, ops: Sequence[Op]) -> str:
        """Encode a non-empty Layer-1 op stream into a self-delimiting bitstring."""
        if isinstance(ops, (str, bytes, bytearray)):
            raise CodecError(f"expected sequence of Op, got {type(ops).__name__}")
        if not ops:
            raise CodecError("cannot encode empty op stream")

        chunks: list[str] = []
        for idx, op in enumerate(ops):
            if not isinstance(op, Op) or not isinstance(op.code, OpCode):
                raise CodecError(f"step {idx}: expected Op with valid OpCode, got {op!r}")
            if op.code not in _OPCODE_BITS:
                raise CodecError(f"step {idx}: unknown OpCode {op.code!r}")
            chunks.append(_OPCODE_BITS[op.code])
            chunks.append(_encode_payload(op))
        chunks.append(_STOP_BITS)
        return "".join(chunks)

    def decode_prefix(self, bits: str, start: int = 0) -> tuple[tuple[Op, ...], int]:
        """Decode one self-delimiting op stream starting at bit offset ``start``.

        Returns ``(ops, end_offset)`` stopping immediately after the STOP codeword.
        """
        validated = _validate_bitstring(bits)
        if not _is_exact_int(start) or start < 0 or start >= len(validated):
            raise CodecError(f"invalid start bit offset {start!r} for length {len(validated)}")

        ops: list[Op] = []
        cursor = start
        while True:
            code, _opcode_bits, cursor = _decode_opcode(validated, cursor)
            if code is None:
                if not ops:
                    raise CodecError(
                        f"empty op stream (immediate STOP at bit offset {start})"
                    )
                return tuple(ops), cursor
            arg, _explain_arg, cursor = _decode_payload(code, validated, cursor)
            ops.append(Op(code=code, arg=arg))

    def decode_bits(self, bits: str) -> tuple[Op, ...]:
        """Decode an entire self-delimiting bitstring, rejecting any trailing bits."""
        ops, end = self.decode_prefix(bits, start=0)
        if end != len(bits):
            raise CodecError(
                f"trailing bits after STOP at offset {end}: {len(bits) - end} extra bit(s)"
            )
        return ops

    def encode_bytes(self, ops: Sequence[Op]) -> bytes:
        """Encode ops into bytes using unambiguous trailing 1-bit sentinel padding."""
        bits = self.encode_bits(ops)
        pad_zeros = (-(len(bits) + 1)) % 8
        padded = bits + "1" + ("0" * pad_zeros)
        return bytes(int(padded[i : i + 8], 2) for i in range(0, len(padded), 8))

    def decode_bytes(self, data: bytes) -> tuple[Op, ...]:
        """Decode bytes packed with trailing 1-bit sentinel padding back into ops."""
        if not isinstance(data, (bytes, bytearray, memoryview)):
            raise CodecError(f"expected bytes-like input, got {type(data).__name__}")
        raw = bytes(data)
        if not raw:
            raise CodecError("empty byte stream")
        padded = "".join(format(b, "08b") for b in raw)
        sentinel = padded.rfind("1")
        if sentinel < 0:
            raise CodecError("missing 1-bit sentinel padding terminator")
        bits = padded[:sentinel]
        if not bits:
            raise CodecError("empty bitstring before sentinel padding")
        return self.decode_bits(bits)

    def explain_bits(self, bits: str) -> list[dict[str, object]]:
        """Decode step-by-step bit offsets, codewords, payloads, and arguments."""
        validated = _validate_bitstring(bits)
        entries: list[dict[str, object]] = []
        cursor = 0
        op_count = 0

        while True:
            step_start = cursor
            code, opcode_bits, after_opcode = _decode_opcode(validated, cursor)
            if code is None:
                if op_count == 0:
                    raise CodecError("empty op stream (immediate STOP at bit offset 0)")
                entries.append(
                    {
                        "offset": step_start,
                        "end": after_opcode,
                        "width": after_opcode - step_start,
                        "symbol": _STOP_SYMBOL,
                        "opcode_bits": opcode_bits,
                        "payload_bits": "",
                        "bits": validated[step_start:after_opcode],
                        "arg": None,
                    }
                )
                cursor = after_opcode
                break

            arg, explain_arg, after_payload = _decode_payload(code, validated, after_opcode)
            entries.append(
                {
                    "offset": step_start,
                    "end": after_payload,
                    "width": after_payload - step_start,
                    "symbol": code.value,
                    "opcode_bits": opcode_bits,
                    "payload_bits": validated[after_opcode:after_payload],
                    "bits": validated[step_start:after_payload],
                    "arg": explain_arg,
                }
            )
            cursor = after_payload
            op_count += 1

        if cursor != len(validated):
            raise CodecError(
                f"trailing bits after STOP at offset {cursor}: {len(validated) - cursor} extra bit(s)"
            )
        return entries

    def kraft_sum(self) -> Fraction:
        """Return the exact Kraft sum over all OpCode and STOP codewords."""
        total = Fraction(0, 1)
        for codeword in _ALL_CODEWORDS.values():
            total += Fraction(1, 1 << len(codeword))
        return total

    def is_prefix_free(self) -> bool:
        """Verify that every codeword is non-empty binary and no codeword prefixes another."""
        codewords = list(_ALL_CODEWORDS.values())
        if len(codewords) != len(set(codewords)):
            return False
        for cw in codewords:
            if not cw or any(ch not in ("0", "1") for ch in cw):
                return False
        for i, left in enumerate(codewords):
            for j, right in enumerate(codewords):
                if i != j and right.startswith(left):
                    return False
        return True

    def describe_slots(self) -> dict[OpCode, str]:
        """Expose OpCode -> unique prefix-free codeword map for protocol auditing."""
        return dict(_OPCODE_BITS)

    def opcode_table(self) -> dict[str, str]:
        """Return the full symbol -> bitstring table including STOP."""
        return dict(_ALL_CODEWORDS)
