"""The same inherited program with different terms for buying one more reading.

Only allowance() and the original induce.review make decisions. The grader and
archive are downstream. The file of readings for a given equipment, epoch and
environment is shared as a potential outcome, never as free information.
"""

from dataclasses import dataclass
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "flourishing"))
import meeting
import study_return as original
import together as together
from online import Later
from meeting import require
from study_return import PAIRS as PAIRS, induce, np, pool, study
import wire

HERE = Path(__file__).resolve().parent
RING = (1, 2, 3, 0)
CHECKS = {
    "meeting": "0e2387db2eacae705a39da6ed7b0a8a53690c6fb60714442bb93868226762afa",
    "together": "0e99f6e41702fb0d543d5d4a4198b9612f391cf2153992f183512399d6959f99",
    "study_return": "ca3338ae70c675f2262ebbed94c48cd4ff12bdb85d10676a18d949090a08ac21",
    "online": "f8a8aabf440403bfeb9e88a037aa290fbad4ba0413caafa0837999b4f85072d5",
    "pool": "5b542653f3c4400db69f541a704a44ec69d3c3762f8eb48db29547d798dd8f19",
    "study": "bd2b4246de4dff395f51afbf7f46b9df3fe794b2eb0e18d49b60e71817d19fcc",
    "induce": "7bc4daffd7e21661aed42fec10cc34865698c47c5dfc498aef240e2031ca101f",
    "wire": "51fa4fe7a5700da007054cc21130f6659994d29807f7ec3fd382c1c297190f75",
}


def verify_source(name, pin):
    require(original.digest(HERE / name) == pin, "changed protocol", name)
    for module, expected in CHECKS.items():
        current = original.digest(Path(sys.modules[module].__file__))
        require(expected == current, "upstream source changed", module)


def canonical(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def archive(path, obj):
    with Path(path).open("xb") as dest:
        dest.write(gzip.compress(canonical(obj), compresslevel=6, mtime=0))
    print(json.dumps(obj["summary"], sort_keys=True, indent=2))


def allowance(policy, balance, toll, later):
    """Number of packets one may buy, before seeing any. Zero means do not open."""
    require(toll >= 0 and balance >= 0, "negative account")
    cap = 1 if policy == "one" else 8
    keep = 64 + (35 if policy == "leave" and later else 0)
    limit = min(cap, max(0, (balance - toll - keep) // 32))
    require(policy in ("full", "batch", "one", "leave"), "no such policy", policy)
    return 0 if policy == "full" and limit < 8 else limit


@dataclass(frozen=True)
class Inheritance:
    letter: bytes
    balance: int


def inherited(entry):
    require(entry["extra"] is not None, "unpaid previous validation")
    return Inheritance(entry["E"]["report"].encode(), entry["extra"]["end"])


class LimitReached(Exception):
    """The next batch cannot be paid for. No partial response was delivered."""


@lru_cache(maxsize=64)
def device(key, shift):
    return Later(key, shift)


@lru_cache(maxsize=512)
def read(key, shift, world, letter, limit):
    """Stop *before* asking for an unaffordable packet. No reserve borrowed."""
    require(1 <= limit <= 8 and letter != wire.EMPTY, "invalid purchase")
    apparatus = device(key, shift)
    receipts = []

    def buy(part, n):
        require(part == "read" and n == 32, "review terms changed")
        if len(receipts) >= limit:
            raise LimitReached
        offset = 32 * len(receipts)
        rows = apparatus.pair(pool.key("E", world, part), world, False, "three", offset, n)
        receipts.append(pool.block_hash(*rows))
        return rows

    try:
        action, outgoing, _ = induce.review(letter, buy)
    except LimitReached:
        action, outgoing = "unresolved", letter
    return action, outgoing, tuple(receipts)


@lru_cache(maxsize=512)
def grade(key, shift, world, letter, action):
    """An external observer. Not an input to any decision or update."""
    apparatus = device(key, shift)
    options = dict(keep=letter, flip=wire.rescale(letter, -1), retire=wire.EMPTY)
    q = {a: study.assess(apparatus, world, False, b) for a, b in options.items()}
    delivered = action in options
    report = options.get(action, letter)
    x, y, dirs, _, _ = apparatus.unseen(world, False)
    before = wire.act(letter, x, y, dirs)
    choices = wire.act(report, x, y, dirs)
    require(len(choices) == 2048, "changed assessment")
    gain = (1 if q[action] == max(q.values()) else -1) if delivered else 0
    return dict(
        quality=q,
        judgment=gain,
        strict=action in ("keep", "flip") and q[action] > 0.2025,
        changed=int(np.count_nonzero(choices != before)),
        answer=pool.block_hash(choices),
        prior=pool.block_hash(before),
    )


@lru_cache(maxsize=None)
def route(plan, loss, pair):
    clock = (0, 1, 1, 0)
    site = (1, 0, 0, 1)
    r = meeting.actual(plan, loss, *pair, clock, site)
    return r.route if r else ()


def perform(state, plan, pair, loss, price, later, policy, key, shift, world):
    """One attempt. Missing histories cannot inherit a program from a neighbouring branch."""
    path = route(plan, loss, pair)
    fee = price * len(path)
    if state is None:
        return None, dict(action="absent", route=path)
    letter, start = state.letter, state.balance
    require(start >= 64, "lost reserve upstream")
    record = dict(
        route=path,
        fee=fee,
        start=start,
        end=start,
        paid=0,
        receipt=(),
        incoming=sha256(letter).hexdigest(),
        outgoing=sha256(letter).hexdigest(),
    )
    if letter == wire.EMPTY or not path:
        return state, dict(record, action="empty" if letter == wire.EMPTY else "blocked")
    limit = allowance(policy, start, fee, later)
    if not limit:
        return state, dict(record, action="wait")
    action, new, receipts = read(key, shift, world, letter, limit)
    end = start - fee - 32 * len(receipts)
    require(end >= 64 and 1 <= len(receipts) <= limit, "overdraft")
    record.update(
        action=action,
        end=end,
        paid=start - end,
        outgoing=sha256(new).hexdigest(),
        receipt=receipts,
        assessment=grade(key, shift, world, letter, action),
    )
    return Inheritance(new, end), record


def strict(r):
    return r.get("assessment", {}).get("strict", False)


class Book:
    """Save potential purchases once. Each evaluated branch carries its own account."""

    def __init__(self):
        self.records = []
        self._ids = {}

    def apply(self, state, plan, pair, loss, price, later, policy, key, shift, world):
        ident = (state, plan, pair, loss, price, later, policy, key, shift, world)
        if ident not in self._ids:
            end, rec = perform(*ident)
            self._ids[ident] = end, len(self.records)
            self.records.append(
                dict(
                    policy=policy,
                    key=key,
                    shift=shift,
                    world=world,
                    pair=pair,
                    loss=loss,
                    price=price,
                    later=later,
                    plan=plan,
                    **rec,
                )
            )
        return self._ids[ident]
