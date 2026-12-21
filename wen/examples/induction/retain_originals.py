"""Retain originals before learning which count and threshold will matter.

Each addition supplies a fresh, opaque, hashable handle and d counts. The
caller keeps the referenced originals retrievable and may discard unreferenced
ones. Handles confer no way to recover other originals. The stream only grows.

One handoff must exhibit both answers to every test count[j] >= t for which
both have occurred. Constant tests require no witness. No test is an input.
"""
from __future__ import annotations

from collections.abc import Hashable
from dataclasses import dataclass


def _counts(values, width):
    row = tuple(values)
    if not row or (width and len(row) != width):
        raise ValueError("expected a fixed positive number of counts")
    if any(type(v) is not int or v < 0 for v in row):
        raise ValueError("expected nonnegative integer counts")
    return row


@dataclass(frozen=True)
class PairArchive:
    """Keep one original per occupied corner, at most 2**d handles."""

    bounds: tuple[tuple[int, int], ...] = ()
    originals: tuple[tuple[Hashable, tuple[int, ...]], ...] = ()

    def add(self, handle, counts) -> PairArchive:
        row = _counts(counts, len(self.bounds))
        if not self.bounds:
            return PairArchive(tuple((v, v) for v in row), ((handle, row),))
        bounds = tuple((min(lo, v), max(hi, v)) for (lo, hi), v in zip(self.bounds, row))
        # A strict interior value stays interior under all future additions.
        # Store bounds separately because even the last corner may disappear.
        corners = {}
        for key, candidate in self.originals + ((handle, row),):
            if all(v in ends for v, ends in zip(candidate, bounds)):
                corners.setdefault(candidate, key)
        return PairArchive(bounds, tuple((key, v) for v, key in corners.items()))

    def handoff(self) -> tuple[Hashable, ...] | None:
        """Return at most two handles, or None when two cannot suffice."""
        if all(lo == hi for lo, hi in self.bounds):
            return ()
        by_row = {row: key for key, row in self.originals}
        for row, key in by_row.items():
            opposite = tuple(lo + hi - v for v, (lo, hi) in zip(row, self.bounds))
            if opposite in by_row:
                return key, by_row[opposite]
        return None


@dataclass(frozen=True)
class EndpointArchive:
    """Allow up to 2*d originals at handoff. Store each endpoint and its handle."""

    ends: tuple[tuple[tuple[int, Hashable], tuple[int, Hashable]], ...] = ()

    def add(self, handle, counts) -> EndpointArchive:
        row = _counts(counts, len(self.ends))
        if not self.ends:
            return EndpointArchive(tuple(((v, handle), (v, handle)) for v in row))
        return EndpointArchive(tuple(
            ((v, handle) if v < lo[0] else lo, (v, handle) if v > hi[0] else hi)
            for (lo, hi), v in zip(self.ends, row)))

    def handoff(self) -> tuple[Hashable, ...]:
        return tuple(dict.fromkeys(key for ends in self.ends if ends[0][0] != ends[1][0]
                                   for _, key in ends))
