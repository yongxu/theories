"""Layer-2 codec protocol and consistency auditor for Wen M0.

Stdlib only, zero floats, zero bare asserts, zero CJK characters.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Protocol, runtime_checkable

from ..articulation import Op


class CodecError(Exception):
    """Base error raised when encoding or decoding a Wen M0 stream fails."""


class CodecConsistencyError(CodecError):
    """Raised when a codec violates round-trip, injectivity, or wall consistency."""


@runtime_checkable
class WenCodec(Protocol):
    """Structural protocol satisfied by every Layer-2 surface codec.

    Codecs may optionally expose ``describe_slots()`` and ``wall_tag_for(token)``
    metadata hooks for additional consistency auditing.
    """

    name: str

    def encode(self, ops: Sequence[Op]) -> str:
        """Render a Layer-1 operation stream into surface text."""
        ...

    def decode(self, text: str) -> tuple[Op, ...]:
        """Parse surface text back into the exact Layer-1 operation stream."""
        ...


@dataclass(frozen=True)
class CodecAuditResult:
    """Structured outcome of auditing a codec against a sample stream corpus."""

    codec_name: str
    ok: bool
    checked_streams: int
    checks: dict[str, bool]
    errors: tuple[str, ...]


_EMPTY_INPUTS: tuple[str, ...] = ("", "   \n\t  ")
_GARBAGE_INPUTS: tuple[str, ...] = (
    "\x00\x01\x02",
    "<<<INVALID_WEN_GARBAGE_9999>>>",
)


def check_codec_consistency(
    codec: WenCodec,
    sample_streams: Sequence[Sequence[Op]],
    *,
    extra_wall_checks: Callable[[], list[str]] | None = None,
    extra_slot_checks: Callable[[], list[str]] | None = None,
) -> CodecAuditResult:
    """Audit a WenCodec for lossless round-trip, determinism, uniqueness, and fail-closed parse."""
    errors: list[str] = []
    checks: dict[str, bool] = {
        "round_trip": True,
        "deterministic": True,
        "non_empty_unique": True,
        "fail_closed_empty": True,
        "fail_closed_garbage": True,
        "slot_checks": True,
        "wall_checks": True,
    }

    encoded_to_stream: dict[str, tuple[Op, ...]] = {}
    stream_to_encoded: dict[tuple[Op, ...], str] = {}

    for idx, raw_stream in enumerate(sample_streams):
        expected = tuple(raw_stream)
        try:
            enc1 = codec.encode(expected)
            enc2 = codec.encode(expected)
        except Exception as exc:  # noqa: BLE001
            checks["round_trip"] = False
            checks["deterministic"] = False
            errors.append(f"stream[{idx}] encode raised {type(exc).__name__}: {exc}")
            continue

        if enc1 != enc2:
            checks["deterministic"] = False
            errors.append(f"stream[{idx}] non-deterministic encode output")

        if not isinstance(enc1, str) or not enc1.strip():
            checks["non_empty_unique"] = False
            errors.append(f"stream[{idx}] produced empty or non-str encoding")
        else:
            prev_stream = encoded_to_stream.get(enc1)
            if prev_stream is not None and prev_stream != expected:
                checks["non_empty_unique"] = False
                errors.append(f"stream[{idx}] collides with earlier distinct stream")
            else:
                encoded_to_stream[enc1] = expected

            prev_enc = stream_to_encoded.get(expected)
            if prev_enc is not None and prev_enc != enc1:
                checks["deterministic"] = False
                errors.append(f"stream[{idx}] encoded differently on duplicate occurrence")
            else:
                stream_to_encoded[expected] = enc1

        try:
            decoded = codec.decode(enc1)
        except Exception as exc:  # noqa: BLE001
            checks["round_trip"] = False
            errors.append(f"stream[{idx}] decode raised {type(exc).__name__}: {exc}")
            continue

        if decoded != expected:
            checks["round_trip"] = False
            errors.append(
                f"stream[{idx}] round-trip mismatch: expected {expected!r}, got {decoded!r}"
            )

    for empty in _EMPTY_INPUTS:
        try:
            codec.decode(empty)
        except CodecError:
            continue
        except Exception as exc:  # noqa: BLE001
            checks["fail_closed_empty"] = False
            errors.append(
                f"empty input {empty!r} raised {type(exc).__name__} instead of CodecError"
            )
        else:
            checks["fail_closed_empty"] = False
            errors.append(f"empty input {empty!r} did not raise CodecError")

    for garbage in _GARBAGE_INPUTS:
        try:
            codec.decode(garbage)
        except CodecError:
            continue
        except Exception as exc:  # noqa: BLE001
            checks["fail_closed_garbage"] = False
            errors.append(
                f"garbage input {garbage!r} raised {type(exc).__name__} instead of CodecError"
            )
        else:
            checks["fail_closed_garbage"] = False
            errors.append(f"garbage input {garbage!r} did not raise CodecError")

    if hasattr(codec, "describe_slots"):
        describe_slots = getattr(codec, "describe_slots")
        if callable(describe_slots):
            try:
                slots = describe_slots()
            except Exception as exc:  # noqa: BLE001
                checks["slot_checks"] = False
                errors.append(f"describe_slots raised {type(exc).__name__}: {exc}")
            else:
                if isinstance(slots, Mapping):
                    seen_tokens: dict[tuple[str, object], object] = {}
                    for op_key, slot_val in slots.items():
                        if isinstance(slot_val, (str, int, bytes, tuple)):
                            slot_group = (
                                op_key.split(".", 1)[0]
                                if isinstance(op_key, str) and "." in op_key
                                else "default"
                            )
                            bucket_key = (slot_group, slot_val)
                            prev_key = seen_tokens.get(bucket_key)
                            if prev_key is not None and prev_key != op_key:
                                checks["slot_checks"] = False
                                errors.append(
                                    f"slot collision in group {slot_group!r} for "
                                    f"{slot_val!r}: {prev_key!r} vs {op_key!r}"
                                )
                            else:
                                seen_tokens[bucket_key] = op_key

    if extra_slot_checks is not None:
        slot_errors = extra_slot_checks()
        if slot_errors:
            checks["slot_checks"] = False
            errors.extend(f"slot_check: {msg}" for msg in slot_errors)

    if extra_wall_checks is not None:
        wall_errors = extra_wall_checks()
        if wall_errors:
            checks["wall_checks"] = False
            errors.extend(f"wall_check: {msg}" for msg in wall_errors)

    ok = all(checks.values()) and not errors
    return CodecAuditResult(
        codec_name=codec.name,
        ok=ok,
        checked_streams=len(sample_streams),
        checks=checks,
        errors=tuple(errors),
    )
