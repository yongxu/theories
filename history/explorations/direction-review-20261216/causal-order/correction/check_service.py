"""Independent synthetic falsification checks for ServiceWindow, Indispensable, LeastObservation.

Coverage:
- (I) act={a}, repair={r,s}, no free event (6 states; 5 Prior offers + 2 unreachable physical
  offers defaulting to singleton {0}): all 7^5 = 16,807 non-empty 3-signal tables (8 rules, 5
  partitions), plus explicit 5-signal sentinel ({0},{1},{1},{2,4},{3,4}) (32 rules, 52 partitions)
  where 4 is required by both repairs, 2/3 drop alone not together, and no least read exists.
- (II) 2x2+1 free system act={a,b}, repair={r,s}, free={t} (18 states): 4x4 pre-commitment good
  subsets (by t) x 2 post-commitment conventions x 4x4 repair effects (both, r-only, s-only, fails
  after t) x 2 reading schemes (5-signal targeted fixed, 4-signal masked uncertain) = 1,024 cases.

Strict event growth in a finite space makes root BFS over deduplicated per-offer Cartesian outcomes
exact. Uses explicit AssertionError checks (valid under `python3 -B -O`). Not a general proof.
"""

from __future__ import annotations

from collections import deque, namedtuple
from functools import reduce
from itertools import combinations, product
from operator import and_
from typing import Callable

State = frozenset[str]
Offer = tuple[State, str]
PartCache = dict[tuple[tuple[int, ...], int], tuple[frozenset[tuple[int, int]], bool]]
Space = namedtuple("Space", "act repair states futures free_next ctrl_next")
Inst = namedtuple("Inst", "sp good settled need rep_safe init_good at_most_one")


def build_space(act: frozenset[str], repair: frozenset[str], free: frozenset[str]) -> Space:
    ev, ctrl, fr = sorted(act | repair | free), sorted(act | repair), sorted(free)
    states = tuple(
        frozenset(c) for r in range(len(ev) + 1) for c in combinations(ev, r)
        if len(frozenset(c) & act) <= 1 and len(frozenset(c) & repair) <= 1
    )
    st_set = frozenset(states)
    cn = {x: tuple((d, x | {d}) for d in ctrl if d not in x and (x | {d}) in st_set)
          for x in states}
    return Space(
        act, repair, states, {t: tuple(z for z in states if t <= z) for t in states},
        {x: tuple(x | {e} for e in fr if e not in x) for x in states}, cn,
    )


def build_inst(
    sp: Space, good_fn: Callable[[State, str], bool], fixed_fn: Callable[[State, str], bool]
) -> Inst:
    good = frozenset((x, c) for x in sp.states for c in sp.act if good_fn(x, c))
    settled = {x: all((x, c) in good or fixed_fn(x, c) for c in (x & sp.act)) for x in sp.states}
    need = {x: (not settled[x]) or any(d in sp.act and (x, d) in good for d, _ in sp.ctrl_next[x])
            for x in sp.states}
    rep_safe = {(x, d): (not settled[x]) and all(settled[z] for z in sp.futures[y])
                for x in sp.states for d, y in sp.ctrl_next[x] if d in sp.repair}
    pre = [x for x in sp.states if not (x & sp.act) and not (x & sp.repair)]
    ig = tuple((x, c) for x in pre for c, _ in sp.ctrl_next[x] if c in sp.act and (x, c) in good)
    one = all(sum(1 for c, _ in sp.ctrl_next[x] if c in sp.act and (x, c) in good) <= 1
              for x in pre)
    return Inst(sp, good, settled, need, rep_safe, ig, one)


def to_masks(sp: Space, readings: dict[Offer, tuple[int, ...]], n_sig: int) -> dict[Offer, int]:
    if set(readings) != {(x, d) for x in sp.states for d, _ in sp.ctrl_next[x]}:
        raise AssertionError(f"Offer keys mismatch: got {len(readings)}")
    for off, sigs in readings.items():
        if not sigs or any(not (0 <= o < n_sig) for o in sigs):
            raise AssertionError(f"Invalid readings {sigs} for {off} (n_sig={n_sig})")
    return {off: sum(1 << o for o in set(sigs)) for off, sigs in readings.items()}


def operational_rules(inst: Inst, rmasks: dict[Offer, int], n_sig: int) -> tuple[int, ...]:
    """Independent BFS semantics over all acceptance rules (<= 32)."""
    sp, root, ok = inst.sp, frozenset(), []
    for rule in range(1 << n_sig):
        seen, q, valid = {root}, deque([root]), True
        while q and valid:
            x = q.popleft()
            cn = sp.ctrl_next[x]
            opts = [
                (False, True) if (m & rule and m & ~rule) else ((True,) if m & rule else (False,))
                for m in (rmasks[(x, d)] for d, _ in cn)
            ]
            for sample in product(*opts):
                allowed = [d for (d, _), a in zip(cn, sample) if a]
                if (inst.need[x] and not allowed) or any(
                    ((x, d) not in inst.good) if d in sp.act else inst.settled[x] for d in allowed
                ):
                    valid = False
                    break
            else:
                for nxt in [y for (_, y), o in zip(cn, opts) if True in o] + list(sp.free_next[x]):
                    if nxt not in seen:
                        seen.add(nxt)
                        q.append(nxt)
        if valid:
            ok.append(rule)
    return tuple(ok)


def eval_service(
    inst: Inst, rmasks: dict[Offer, int], n_sig: int, pick: frozenset[Offer]
) -> tuple[bool, int, int, int, tuple[State, ...]]:
    """ServiceWindow RHS: Prior, SafeHere (all physical futures), Acceptable, Coverage."""
    sp = inst.sp
    prior = [
        x for x in sp.states
        if not (x & sp.repair) and (not (x & sp.act) or any((z | {c}) <= x for z, c in pick))
    ]
    due = tuple(x for x in prior if inst.need[x])
    dirty = occ = 0
    for x in prior:
        for d, _ in sp.ctrl_next[x]:
            off, m = (x, d), rmasks[(x, d)]
            occ |= m
            if not ((off in inst.good and off in pick) if d in sp.act else inst.rep_safe[off]):
                dirty |= m
    full = (1 << n_sig) - 1
    clean = full & ~dirty
    cov = all(any((rmasks[(x, d)] & ~clean) == 0 for d, _ in sp.ctrl_next[x]) for x in due)
    req = 0
    for x in due:
        req |= reduce(and_, (rmasks[(x, d)] for d, _ in sp.ctrl_next[x]
                             if (rmasks[(x, d)] & ~clean) == 0), full)
    return cov, clean, occ, req, due


def verify_window(
    inst: Inst, rmasks: dict[Offer, int], n_sig: int, picks: tuple[frozenset[Offer], ...], tag: str
) -> tuple[tuple[int, ...], bool, bool, int, int, int, tuple[State, ...]]:
    ok = operational_rules(inst, rmasks, n_sig)
    all_cov, clean, occ, req, due = eval_service(inst, rmasks, n_sig, picks[-1])
    any_cov = all_cov or any(eval_service(inst, rmasks, n_sig, p)[0] for p in picks[:-1])
    if bool(ok) != any_cov:
        raise AssertionError(f"ServiceWindow mismatch ({tag}): op={bool(ok)} cov={any_cov}")
    if inst.at_most_one:
        val = tuple(
            r for r in range(1 << n_sig) if (r & ~clean) == 0
            and all(any((rmasks[(x, d)] & ~r) == 0 for d, _ in inst.sp.ctrl_next[x]) for x in due)
        )
        if ok != val:
            raise AssertionError(f"Single-good valid mismatch ({tag}): op={ok} val={val}")
    return ok, any_cov, all_cov, clean, occ, req, due


def all_partitions(n: int) -> tuple[tuple[int, ...], ...]:
    parts: list[tuple[int, ...]] = [()]
    for i in range(n):
        bit = 1 << i
        parts = [*(p + (bit,) for p in parts),
                 *(p[:j] + (b | bit,) + p[j + 1 :] for p in parts for j, b in enumerate(p))]
    return tuple(parts)


def check_choices(
    ok: tuple[int, ...], clean: int, occ: int, req: int, due: tuple[State, ...],
    n_sig: int, parts: tuple[tuple[int, ...], ...], cache: PartCache, tag: str,
) -> bool:
    if reduce(and_, ok, (1 << n_sig) - 1) != req:
        raise AssertionError(f"required_iff mismatch ({tag}): req={req:#b} ok={ok}")
    key = (ok, occ)
    if key not in cache:
        enough = [p for p in parts if any(all((r & b) in (0, b) for b in p) for r in ok)]
        if not enough:
            raise AssertionError(f"No enough partition ({tag}): ok={ok}")
        apart = frozenset(
            (o, q) for o in range(n_sig) for q in range(n_sig)
            if all(not any((b & ((1 << o) | (1 << q))) == ((1 << o) | (1 << q)) for b in p)
                   for p in enough)
        )
        res = list({tuple(sorted(b & occ for b in p if b & occ)) for p in enough})
        least = any(all(all(any((bo & bp) == bo for bp in rp) for bo in ro) for ro in res)
                    for rp in res)
        cache[key] = (apart, least)
    op_apart, op_least = cache[key]
    thm_apart = frozenset(
        (o, q) for o in range(n_sig) for q in range(n_sig)
        if (((req >> o) & 1) and not ((clean >> q) & 1))
        or (((req >> q) & 1) and not ((clean >> o) & 1))
    )
    if op_apart != thm_apart:
        raise AssertionError(f"apart_iff mismatch ({tag}): op={op_apart} thm={thm_apart}")
    if op_least != ((not due) or ((occ & ~clean) == 0) or ((occ & clean & ~req) == 0)):
        raise AssertionError(f"least_iff mismatch ({tag}): op={op_least}")
    return op_least


def run_i(stats: dict[str, int]) -> None:
    sp = build_space(frozenset(("a",)), frozenset(("r", "s")), frozenset())
    inst = build_inst(sp, lambda x, c: "a" not in x, lambda x, c: bool(x & sp.repair))
    picks = (frozenset(), frozenset(inst.init_good))
    e, a, rs, ss = frozenset(), frozenset(("a",)), frozenset(("r",)), frozenset(("s",))
    live5, dead2 = ((e, "a"), (e, "r"), (e, "s"), (a, "r"), (a, "s")), ((rs, "a"), (ss, "a"))
    parts3, parts5 = all_partitions(3), all_partitions(5)
    if set(live5) | set(dead2) != {(x, d) for x in sp.states for d, _ in sp.ctrl_next[x]}:
        raise AssertionError("Unexpected physical offer set in (I)")
    if len(parts3) != 5 or len(parts5) != 52:
        raise AssertionError(f"Unexpected Bell counts: {len(parts3)}, {len(parts5)}")
    cache3, dead_m = {}, {off: 1 for off in dead2}
    for ms in product(range(1, 8), repeat=5):
        stats["i_tables"] += 1
        ok, any_cov, _, cl, oc, rq, du = verify_window(
            inst, dict(zip(live5, ms)) | dead_m, 3, picks, f"I:{ms}"
        )
        stats["i_solv" if any_cov else "i_unsolv"] += 1
        if any_cov:
            least = check_choices(ok, cl, oc, rq, du, 3, parts3, cache3, f"I:{ms}")
            stats["i_least" if least else "i_no_least"] += 1
            stats["i_dead_excl"] += int((oc & 1) == 0)
    sent = {(e, "a"): (0,), (e, "r"): (1,), (e, "s"): (1,), (a, "r"): (2, 4), (a, "s"): (3, 4)}
    rm5 = to_masks(sp, sent | {off: (0,) for off in dead2}, 5)
    ok5, any5, _, cl5, oc5, rq5, du5 = verify_window(inst, rm5, 5, picks, "I:sentinel")
    if not any5 or ok5 != (21, 25, 29) or ((rq5 >> 4) & 1) != 1 or (rq5 & 12) != 0 or 17 in ok5:
        raise AssertionError(f"Sentinel invariant failed: ok={ok5} req={rq5:#b}")
    if check_choices(ok5, cl5, oc5, rq5, du5, 5, parts5, {}, "I:sentinel"):
        raise AssertionError("Sentinel unexpectedly has a least compression")


def ii_reading(inst: Inst, off: Offer, masked: bool) -> tuple[int, ...]:
    sp, (x, d) = inst.sp, off
    if x & sp.repair:
        return (0,)
    if not masked:
        if d in sp.act:
            return ((0,) if d == "a" else (1,)) if off in inst.good else (2,)
        return (2,) if inst.settled[x] else ((3,) if d == "r" else (4,))
    if d in sp.act:
        return ((((0,) if "t" not in x else (0, 3)) if d == "a" else (1,)) if off in inst.good
                else ((2,) if "t" not in x else (0, 2)))
    return ((2,) if not (x & sp.act) else (2, 3)) if inst.settled[x] else (
        ((3,) if "t" not in x else (0, 3)) if d == "r" else (1,)
    )


def run_ii(stats: dict[str, int]) -> None:
    sp = build_space(frozenset(("a", "b")), frozenset(("r", "s")), frozenset(("t",)))
    if len(sp.states) != 18:
        raise AssertionError(f"Expected 18 states in (II), got {len(sp.states)}")
    all_offers = tuple((x, d) for x in sp.states for d, _ in sp.ctrl_next[x])
    subs = (frozenset(), frozenset(("a",)), frozenset(("b",)), frozenset(("a", "b")))

    def fixed_ok(x: State, m: int) -> bool:
        return (bool(x & sp.repair) if m == 0 else ("r" in x) if m == 1 else ("s" in x) if m == 2
                else (bool(x & sp.repair) and "t" not in x))

    for g0, g1, keep, ea, eb in product(subs, subs, (False, True), range(4), range(4)):
        inst = build_inst(
            sp,
            lambda x, c, g0=g0, g1=g1, k=keep: (c in (g1 if "t" in x else g0))
            and (k or not (x & sp.act)),
            lambda x, c, ea=ea, eb=eb: fixed_ok(x, ea if c == "a" else eb),
        )
        picks = tuple(frozenset(c) for r in range(len(inst.init_good) + 1)
                      for c in combinations(inst.init_good, r))
        solv: dict[bool, bool] = {}
        for masked in (False, True):
            stats["ii_inst"] += 1
            n_sig = 4 if masked else 5
            rm = to_masks(sp, {off: ii_reading(inst, off, masked) for off in all_offers}, n_sig)
            tag = f"II:g0={sorted(g0)},g1={sorted(g1)},keep={keep},e=({ea},{eb}),mask={masked}"
            _ok, any_cov, all_cov, *_ = verify_window(inst, rm, n_sig, picks, tag)
            solv[masked] = any_cov
            stats["ii_solv" if any_cov else "ii_unsolv"] += 1
            stats["ii_single_good"] += int(inst.at_most_one)
            if any_cov and not all_cov:
                stats["ii_suppress"] += 1
                # Group only by whether either repair mode has expiry (ea == 3 or eb == 3); no attribution.
                stats["ii_supp_with_expiry" if (ea == 3 or eb == 3) else "ii_supp_without_expiry"] += 1
            stats["ii_delayed"] += int(any_cov and keep and any(
                inst.settled[frozenset((c,))] and not inst.settled[frozenset((c, "t"))] for c in g0
            ))
        stats["ii_targ_only"] += int(solv[False] and not solv[True])


def main() -> None:
    keys = (
        "i_tables", "i_solv", "i_unsolv", "i_least", "i_no_least", "i_dead_excl", "ii_inst",
        "ii_solv", "ii_unsolv", "ii_single_good", "ii_suppress", "ii_supp_with_expiry",
        "ii_supp_without_expiry", "ii_delayed", "ii_targ_only",
    )
    stats = dict.fromkeys(keys, 0)
    run_i(stats)
    run_ii(stats)
    if stats["i_tables"] != 16807 or stats["ii_inst"] != 1024 or any(stats[k] <= 0 for k in keys):
        raise AssertionError(f"Coverage/witness check failed: {stats}")
    print(
        f"OK: I(tables={stats['i_tables']}+1, solv={stats['i_solv']}, unsolv={stats['i_unsolv']}, "
        f"least={stats['i_least']}, no_least={stats['i_no_least']}, "
        f"dead_excl={stats['i_dead_excl']}) II(inst={stats['ii_inst']}, solv={stats['ii_solv']}, "
        f"unsolv={stats['ii_unsolv']}, single_good={stats['ii_single_good']}, "
        f"suppress={stats['ii_suppress']}[with_expiry={stats['ii_supp_with_expiry']},"
        f"without_expiry={stats['ii_supp_without_expiry']}], "
        f"delayed={stats['ii_delayed']}, targ_only={stats['ii_targ_only']})"
    )


if __name__ == "__main__":
    main()
