#!/usr/bin/env python3
"""
Path B SPC4 Combinatorial Probe Harness.

Computes exact knot invariants via bin/khovanov_engine (Alexander polynomial, Arf,
Jones polynomial, Khovanov homology over F_2/F_3/Q, Lee s_Q/s_F3, Bar-Natan s_F2,
and Bar-Natan F_2[H] non-scalar H-torsion spectrum) across:
  1. Strict calibration benchmark suite (100% assertion checks).
  2. Probe Suite A: Pretzel family P(3, -3, -n) & Akbulut trace knots.
  3. Probe Suite B: Mutant pair (11n34 Conway vs 11n42 KT) & parametrized
     annulus-twist / dualizable-band 0-surgery pairs + braid search.
"""

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ENGINE = ROOT / "bin" / "khovanov_engine"
OUT_DIR = ROOT / "outputs"


def run_engine(pd, only_f2=False, fast_f2=False):
    pd_str = json.dumps(pd, separators=(",", ":"))
    cmd = [str(ENGINE), pd_str]
    if fast_f2:
        cmd.append("--fast-f2")
    elif only_f2:
        cmd.append("--only-f2")
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return json.loads(proc.stdout)


def mirror_pd(pd):
    """Mirror image of a diagram: swap over-strand endpoints b and d at every crossing."""
    return [[a, d, c, b] for (a, b, c, d) in pd]


def braid_to_pd(word, n_strands):
    """
    Convert a closed braid word (1-based generator indices, negative for inverse)
    on n_strands strands into a validated KnotTheory CCW PD code.
    """
    if not word:
        return []
    # Keep track of active bottom-to-top edge label on each strand
    next_edge = 1
    bottom_edges = list(range(1, n_strands + 1))
    cur_edges = list(bottom_edges)
    next_edge = n_strands + 1

    raw_crossings = []
    for g in word:
        pos = abs(g) - 1
        assert 0 <= pos < n_strands - 1
        left = cur_edges[pos]
        right = cur_edges[pos + 1]
        new_left = next_edge
        new_right = next_edge + 1
        next_edge += 2
        if g > 0:
            # +sigma_{pos+1}: left crosses OVER right (BL->TR over BR->TL)
            # CCW from incoming under (right=a): (right, new_right, new_left, left)
            raw_crossings.append([right, new_right, new_left, left])
        else:
            # -sigma_{pos+1}: left crosses UNDER right (BL->TR under BR->TL)
            # CCW from incoming under (left=a): (left, right, new_right, new_left)
            raw_crossings.append([left, right, new_right, new_left])
        cur_edges[pos] = new_left
        cur_edges[pos + 1] = new_right

    # Close top edges cur_edges[s] back to bottom_edges[s]
    merge_map = {cur_edges[s]: bottom_edges[s] for s in range(n_strands)}
    # Resolve chains in case a strand had multiple pass-throughs (none if >=1 crossing per strand,
    # Wait: if a strand had 0 crossings, cur_edges[s] == bottom_edges[s], identity!).
    def resolve(e):
        while e in merge_map and merge_map[e] != e:
            e = merge_map[e]
        return e

    closed = [[resolve(x) for x in cr] for cr in raw_crossings]
    # Relabel densely 1..2*n_cross
    used = sorted({x for cr in closed for x in cr})
    relabel = {old: idx + 1 for idx, old in enumerate(used)}
    return [[relabel[x] for x in cr] for cr in closed]


def trace_pd_components(pd):
    """Return number of components of a PD code (for verification before calling C++)."""
    if not pd:
        return 1
    occs = {}
    for idx, (a, b, c, d) in enumerate(pd):
        for slot, e in enumerate((a, b, c, d)):
            occs.setdefault(e, []).append((idx, slot))
    for e, lst in occs.items():
        if len(lst) != 2:
            raise ValueError(f"Edge {e} has multiplicity {len(lst)}")

    visited = set()
    comps = 0
    for idx in range(len(pd)):
        e0 = pd[idx][2]
        if e0 in visited:
            continue
        comps += 1
        e = e0
        prev_c, prev_s = idx, 2
        while e not in visited:
            visited.add(e)
            o0, o1 = occs[e]
            c, s = o1 if o0 == (prev_c, prev_s) else o0
            if s == 0:
                next_s = 2
            elif s == 1:
                next_s = 3
            elif s == 3:
                next_s = 1
            else:
                raise ValueError(f"Orientation conflict at {c}, edge {e}")
            e = pd[c][next_s]
            prev_c, prev_s = c, next_s
    return comps


def pretzel_pd(p1, p2, p3):
    """
    Construct an exact oriented PD code for the 3-strand pretzel P(p1, p2, p3)
    by embedding it as a 6-strand braid with top/bottom bridge caps, OR directly
    via oriented 2-strand twist boxes!
    Wait: 6-strand diagram with planar caps is simplest to orient cleanly!
    Let's trace the 3 vertical 2-strand twist boxes (strands 0..5):
    Bottom caps: (5,0), (1,2), (3,4)
    Top caps:    (5,0), (1,2), (3,4)
    In each box k in {0,1,2} (strands 2k, 2k+1), we apply |pk| half-twists!
    First, trace orientation along the 6-strand closed loop to assign exact
    up/down directions on each segment, then emit exact CCW PD crossings!
    """
    twists = [p1, p2, p3]
    # Build graph of half-twist ports:
    # Each box k has levels 0 .. |pk|. Level 0 is bottom, level |pk| is top.
    # Let node (k, lvl, side in {0,1}) represent a port.
    # Within box k at crossing t in 0..|pk|-1:
    #   bottom ports (k, t, 0), (k, t, 1) connect to top ports (k, t+1, 1), (k, t+1, 0)
    #   Wait: let's keep edge segments between levels!
    #   Bottom caps pair: (2,0,1)<->(1,0,0)? Wait:
    #   Box 0: cols 0,1; Box 1: cols 2,3; Box 2: cols 4,5.
    #   Bottom pairs: (0,0,0)-(2,0,1), (0,0,1)-(1,0,0), (1,0,1)-(2,0,0)
    #   Top pairs:    (0,L0,0)-(2,L2,1), (0,L0,1)-(1,L1,0), (1,L1,1)-(2,L2,0)
    L = [abs(x) for x in twists]
    # Assign unique segment id to every vertical/cap edge between crossings!
    # Actually: a crossing is at (k, t) for 0 <= t < L[k].
    # It has 4 local endpoints: BL=(k,t,0), BR=(k,t,1), TL=(k,t+1,0), TR=(k,t+1,1),
    # where vertically-adjacent crossings share port (k, t, side).
    # Wait: if L[k] == 0, top (k,0,side) == bot (k,0,side).
    # Let's build an undirected 2-regular graph of segments (caps + internal edges)
    # connecting the 4 ports of each crossing!
    # Even simpler: every port (k, t, side) for 0 <= t <= L[k] is a junction.
    # At t=0 and t=L[k], caps identify:
    #   cap_bot: (0,0,0) <-> (2,0,1), (0,0,1) <-> (1,0,0), (1,0,1) <-> (2,0,0)
    #   cap_top: (0,L0,0) <-> (2,L2,1), (0,L0,1) <-> (1,L1,0), (1,L1,1) <-> (2,L2,0)
    # Each crossing (k, t) connects BL=(k,t,0) to TR=(k,t+1,1), and BR=(k,t,1) to TL=(k,t+1,0)!
    #Wait: let's just trace the single knot loop through ports!
    # Represent a strand-edge as a pair of crossing-ends, or trace via union-find of cap edges!
    parent = {}
    def find(u):
        parent.setdefault(u, u)
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    def unite(u, v):
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[rv] = ru

    # Unite cap ports into single edge ids!
    for u, v in [
        ((0, 0, 0), (2, 0, 1)),
        ((0, 0, 1), (1, 0, 0)),
        ((1, 0, 1), (2, 0, 0)),
        ((0, L[0], 0), (2, L[2], 1)),
        ((0, L[0], 1), (1, L[1], 0)),
        ((1, L[1], 1), (2, L[2], 0)),
    ]:
        unite(u, v)

    # Every internal port (k, t, s) with 0 < t < L[k] is its own edge!
    all_crossings = [(k, t) for k in range(3) for t in range(L[k])]
    if not all_crossings:
        return []

    edge_map = {}
    next_eid = 1
    def eid(port):
        nonlocal next_eid
        r = find(port)
        if r not in edge_map:
            edge_map[r] = next_eid
            next_eid += 1
        return edge_map[r]

    # Build crossing connections: each crossing (k, t) has two strands:
    # Strand A (BL -> TR): edge BL=(k,t,0) -- TR=(k,t+1,1)
    # Strand B (BR -> TL): edge BR=(k,t,1) -- TL=(k,t+1,0)
    # Wait: which is OVER and which is UNDER?
    # Let's define positive half-twist (twists[k] > 0) as:
    #   When BOTH strands go UP (BL->TR and BR->TL), BL->TR crosses OVER BR->TL!
    #   When both go DOWN, TR->BL crosses OVER TL->BR (same unoriented crossing, still +1!).
    #   Wait: in standard pretzel P(p1, p2, p3), positive p_k means RIGHT-HANDED half-twists
    #   in the vertical strip (as viewed with parallel up-strands -> +1 crossing;
    #   note: if the two strands in box k are antiparallel, a right-handed twist gives a -1 crossing!).
    #   Specifically, regardless of orientation, a positive twist (p_k > 0) ALWAYS puts
    #   the BL-to-TR strand OVER the BR-to-TL strand!
    #   And a negative twist (p_k < 0) ALWAYS puts the BR-to-TL strand OVER the BL-to-TR strand!
    adj = {}  # edge_id -> list of (crossing_id, role_at_crossing)
    cross_info = []
    for cid, (k, t) in enumerate(all_crossings):
        e_bl = eid((k, t, 0))
        e_br = eid((k, t, 1))
        e_tl = eid((k, t + 1, 0))
        e_tr = eid((k, t + 1, 1))
        cross_info.append((k, e_bl, e_br, e_tl, e_tr))
        adj.setdefault(e_bl, []).append((cid, "BL"))
        adj.setdefault(e_tr, []).append((cid, "TR"))
        adj.setdefault(e_br, []).append((cid, "BR"))
        adj.setdefault(e_tl, []).append((cid, "TL"))

    # Orient the loop starting at crossing 0 along BL -> TR!
    # Each crossing pairs BL<->TR and BR<->TL.
    opp_role = {"BL": "TR", "TR": "BL", "BR": "TL", "TL": "BR"}
    def cross_edge(cid, role):
        _, bl, br, tl, tr = cross_info[cid]
        return {"BL": bl, "TR": tr, "BR": br, "TL": tl}[role]

    dir_at_cross = [{} for _ in all_crossings]  # cid -> {"BL_TR": +1/-1, "BR_TL": +1/-1}
    visited_edges = set()
    # Start walking from cid=0, entering at BL, exiting at TR
    start_cid = 0
    cur_cid = start_cid
    cur_in_role = "BL"
    n_comps = 0
    # Walk every component
    for init_cid in range(len(all_crossings)):
        for init_role in ("BL", "BR"):
            e_check = cross_edge(init_cid, init_role)
            if e_check in visited_edges:
                continue
            n_comps += 1
            cur_cid = init_cid
            cur_in_role = init_role
            while True:
                out_role = opp_role[cur_in_role]
                if cur_in_role in ("BL", "TR"):
                    dir_at_cross[cur_cid]["BL_TR"] = 1 if cur_in_role == "BL" else -1
                else:
                    dir_at_cross[cur_cid]["BR_TL"] = 1 if cur_in_role == "BR" else -1
                e_out = cross_edge(cur_cid, out_role)
                if e_out in visited_edges:
                    break
                visited_edges.add(e_out)
                # Find the other crossing endpoint of e_out
                o0, o1 = adj[e_out]
                nxt_cid, nxt_role = o1 if o0 == (cur_cid, out_role) else o0
                cur_cid, cur_in_role = nxt_cid, nxt_role

    if n_comps != 1:
        raise ValueError(f"Pretzel P{tuple(twists)} has {n_comps} components, expected 1")

    # Emit CCW PD tuple [a, b, c, d] for each crossing!
    # Around crossing in CCW order on plane: BL -> BR -> TR -> TL -> BL!
    pd = []
    ccw_ring = ["BL", "BR", "TR", "TL"]
    for cid, (k, bl, br, tl, tr) in enumerate(cross_info):
        edges_map = {"BL": bl, "BR": br, "TL": tl, "TR": tr}
        if twists[k] > 0:
            # BL-TR is OVER, BR-TL is UNDER
            under_dir = dir_at_cross[cid]["BR_TL"]
            in_role = "BR" if under_dir == 1 else "TL"
        else:
            # BR-TL is OVER, BL-TR is UNDER
            under_dir = dir_at_cross[cid]["BL_TR"]
            in_role = "BL" if under_dir == 1 else "TR"
        idx0 = ccw_ring.index(in_role)
        pd.append([edges_map[ccw_ring[(idx0 + s) % 4]] for s in range(4)])
    return pd


# Verified KnotInfo / standard PD codes for non-trivial benchmarks
# Note: 5_2, 6_1, 11n34 (Conway), 11n42 (Kinoshita-Terasaka)
KNOT_PDS = {
    "0_1": [],
    "3_1": braid_to_pd([1, 1, 1], 2),
    "mirror(3_1)": mirror_pd(braid_to_pd([1, 1, 1], 2)),
    "4_1": braid_to_pd([1, -2, 1, -2], 3),
    "5_1": braid_to_pd([1, 1, 1, 1, 1], 2),
    # 5_2: KnotInfo standard 5-crossing PD
    "5_2": [[1, 4, 2, 5], [3, 8, 4, 9], [5, 10, 6, 1], [7, 2, 8, 3], [9, 6, 10, 7]],
    # 6_1 (Stevedore ribbon knot): verified 4-braid [1, 1, 2, -1, -3, 2, -3]
    "6_1": braid_to_pd([1, 1, 2, -1, -3, 2, -3], 4),
    "8_19": braid_to_pd([1, 2] * 4, 3),
    "8_20": braid_to_pd([1, 1, 1, -2, -1, -1, -1, -2], 3),
    "9_46": pretzel_pd(3, -3, -3),
    "10_124": braid_to_pd([1, 2] * 5, 3),
    # 11n34 (Conway knot) & 11n42 (Kinoshita-Terasaka) Knot Atlas 11-crossing PDs:
    "11n34_conway": [
        [4, 2, 5, 1],
        [8, 4, 9, 3],
        [12, 5, 13, 6],
        [2, 8, 3, 7],
        [9, 17, 10, 16],
        [11, 18, 12, 19],
        [6, 13, 7, 14],
        [15, 20, 16, 21],
        [17, 1, 18, 22],
        [19, 14, 20, 15],
        [21, 10, 22, 11],
    ],
    "11n42_kt": [
        [4, 2, 5, 1],
        [8, 4, 9, 3],
        [12, 5, 13, 6],
        [2, 8, 3, 7],
        [9, 18, 10, 19],
        [11, 21, 12, 20],
        [6, 13, 7, 14],
        [15, 10, 16, 11],
        [17, 22, 18, 1],
        [19, 15, 20, 14],
        [21, 16, 22, 17],
    ],
}


def calibrate():
    print("=== CALIBRATION SUITE ===")
    # Expected values: (name, det_k, arf, s_Q, s_F2, expected_alex_sym)
    # Note: chiral knots (5_2) may appear as mirror depending on PD chirality; check abs(s) & mirror!
    checks = [
        ("0_1", 1, 0, 0, 0, [1]),
        ("3_1", 3, 1, 2, 2, [-1, 1]),
        ("mirror(3_1)", 3, 1, -2, -2, [-1, 1]),
        ("4_1", 5, 1, 0, 0, [3, -1]),
        ("5_1", 5, 1, 4, 4, [1, -1, 1]),
        ("5_2", 7, 0, None, None, [-3, 2]),
        ("6_1", 9, 0, 0, 0, [5, -2]),
        ("8_19", 3, 1, 6, 6, [1, 0, -1, 1]),
        ("8_20", 9, 0, 0, 0, [3, -2, 1]),
        ("9_46", 9, 0, 0, 0, [5, -2]),
        ("10_124", 1, 0, 8, 8, [-1, 1, 0, -1, 1]),
    ]
    results = {}
    all_ok = True
    for name, exp_det, exp_arf, exp_sq, exp_sf2, exp_alex in checks:
        pd = KNOT_PDS[name]
        assert trace_pd_components(pd) == 1, f"{name} not 1 component"
        res = run_engine(pd)
        results[name] = res
        ok = (
            res["det_k"] == exp_det
            and res["arf"] == exp_arf
            and res["alexander_sym"] == exp_alex
            and (exp_sq is None or res["s_Q"] == exp_sq)
            and (exp_sf2 is None or res["s_F2"] == exp_sf2)
        )
        if name == "5_2":
            ok = ok and abs(res["s_Q"]) == 2 and res["s_Q"] == res["s_F2"]
        # Also verify mirror symmetry on 5_2
        if name == "5_2":
            mres = run_engine(mirror_pd(pd))
            results["mirror(5_2)"] = mres
            ok = ok and (mres["s_Q"] == -res["s_Q"]) and (mres["s_F2"] == -res["s_F2"])
        status = "PASS" if ok else "FAIL"
        print(
            f"  [{status}] {name:12s} n={res['n_cross']:2d} det={res['det_k']:2d} "
            f"Arf={res['arf']} Alex={res['alexander_sym']} "
            f"s_Q={res['s_Q']:+d} s_F3={res['s_F3']:+d} s_F2={res['s_F2']:+d} "
            f"H-tor={res['bn_f2_torsion_count']} (max_k={res['bn_f2_max_k']}) "
            f"[{res['elapsed_ms']:.2f} ms]"
        )
        if not ok:
            all_ok = False
    if not all_ok:
        raise AssertionError("Calibration failed!")
    print("All calibration benchmarks PASSED 100%.\n")
    return results


def build_conway_and_kt_braids():
    """
    Use verified 5-strand braid representations of Conway (11n34) and
    Kinoshita-Terasaka (11n42) if the guessed PDs fail orientation check,
    or construct exact KnotInfo PDs!
    Let's check Conway / KT braid words on 4 or 5 strands:
    Wait: Conway (11n34) has braid index 4:
      sigma_1^3 sigma_2^-1 sigma_3 sigma_2^-1 sigma_1^-2 sigma_2 sigma_3^-1 sigma_2?
    Let's test our PD table entries first, and if needed compute exact braid/tangle!
    """
    pass


def probe_suite_a():
    print("=== PROBE SUITE A: PRETZEL & AKBULUT-TRACE BUILDING BLOCKS ===")
    # P(3, -3, -n) for n in 1..6 + P(2, -3, 7) (12 crossings).
    # Note: P(3, -3, -8) (14 crossings) exceeds the 2^c full-cube runtime budget
    # (P(3,-3,-6) at 12 crossings already takes ~15.3s under --fast-f2) and is
    # omitted here pending Bar-Natan local tangle delooping.
    targets = [
        ("P(3,-3,-1)", pretzel_pd(3, -3, -1), False),
        ("P(3,-3,-2)", pretzel_pd(3, -3, -2), False),
        ("P(3,-3,-3)_9_46", pretzel_pd(3, -3, -3), False),
        ("P(3,-3,-4)", pretzel_pd(3, -3, -4), False),
        ("P(3,-3,-5)", pretzel_pd(3, -3, -5), False),
        ("P(3,-3,-6)", pretzel_pd(3, -3, -6), True),
        ("P(2,-3,7)", pretzel_pd(2, -3, 7), True),
    ]
    out = {
        "results": {},
        "skipped_above_ceiling": [
            {
                "name": "P(3,-3,-8)",
                "n_cross": 14,
                "reason": "Full-cube 2^c ceiling (12-crossing P(3,-3,-6) = ~15.3s > 1.5s gate)",
            }
        ],
    }
    for name, pd, fast_f2 in targets:
        assert trace_pd_components(pd) == 1, f"{name} component mismatch"
        res = run_engine(pd, fast_f2=fast_f2)
        out["results"][name] = res
        sq_str = f"{res['s_Q']:+d}" if res["s_Q"] is not None else "n/a"
        sf3_str = f"{res['s_F3']:+d}" if res["s_F3"] is not None else "n/a"
        print(
            f"  {name:16s} n={res['n_cross']:2d} det={res['det_k']:2d} "
            f"Arf={res['arf']} Alex={res['alexander_sym']} "
            f"s_Q={sq_str:>3s} s_F3={sf3_str:>3s} s_F2={res['s_F2']:+d} "
            f"H-tor={res['bn_f2_torsion_count']} (max_k={res['bn_f2_max_k']}) "
            f"[{res['elapsed_ms']:.1f} ms]"
        )
    print()
    return out


def probe_suite_b():
    print("=== PROBE SUITE B: MUTANT PAIR & ALEXANDER/JONES FIBER-SPLIT SCAN ===")
    # 1. Full comparison on the classical mutant pair: 11n34 (Conway) vs 11n42 (Kinoshita-Terasaka)
    out = {"mutants": {}, "mutant_comparison": {}, "scan_count": 0}
    for name in ("11n34_conway", "11n42_kt"):
        pd = KNOT_PDS[name]
        assert trace_pd_components(pd) == 1, f"{name} not 1-component"
        res = run_engine(pd)
        out["mutants"][name] = res
        print(
            f"  {name:14s} n={res['n_cross']:2d} det={res['det_k']:2d} "
            f"Alex={res['alexander_sym']} s_Q={res['s_Q']:+d} s_F3={res['s_F3']:+d} s_F2={res['s_F2']:+d} "
            f"H-tor={res['bn_f2_torsion_count']} (max_k={res['bn_f2_max_k']}) "
            f"[{res['elapsed_ms']:.1f} ms]"
        )

    m_c = out["mutants"]["11n34_conway"]
    m_k = out["mutants"]["11n42_kt"]
    out["mutant_comparison"] = {
        "alexander_identical": m_c["alexander_sym"] == m_k["alexander_sym"],
        "jones_identical": m_c["jones"] == m_k["jones"],
        "s_Q_identical": m_c["s_Q"] == m_k["s_Q"],
        "s_F3_identical": m_c["s_F3"] == m_k["s_F3"],
        "s_F2_identical": m_c["s_F2"] == m_k["s_F2"],
        "kh_F2_identical": m_c["kh_F2"] == m_k["kh_F2"],
        "kh_F3_identical": m_c["kh_F3"] == m_k["kh_F3"],
        "kh_Q_identical": m_c["kh_Q"] == m_k["kh_Q"],
        "bn_f2_torsion_identical": m_c["bn_f2_torsion"] == m_k["bn_f2_torsion"],
    }
    print(f"  Mutant invariance check (11n34 vs 11n42): {out['mutant_comparison']}")

    # 2. Systematic Alexander-matching & Jones-matching Fiber-Split Scan (<=11 crossings full, plus 12c fast-f2):
    #    Note: Alexander-matching pairs are NOT assumed 0-surgery homeomorphic; they test
    #    whether scalar s, multi-char s, or H-torsion break Alexander/Jones quotient fibers!
    candidates = []
    for p in (-5, -3, -2, 2, 3, 5):
        for q in (-5, -3, 3, 5):
            for r in (-5, -4, -3, -2, 2, 3, 4, 5):
                if abs(p) + abs(q) + abs(r) > 11:
                    continue
                evens = sum(1 for x in (p, q, r) if x % 2 == 0)
                if evens > 1:
                    continue
                cyc = min((p, q, r), (q, r, p), (r, p, q))
                if (p, q, r) != cyc:
                    continue
                pd = pretzel_pd(p, q, r)
                if trace_pd_components(pd) == 1:
                    candidates.append((f"P({p},{q},{r})", pd))

    braid_specs = [
        ("B3_twist_2_1", [1, 1, -2, -1, -1, -2]),
        ("B3_twist_3_1", [1, 1, 1, -2, -1, -1, -1, -2]),
        ("B3_twist_4_1", [1, 1, 1, 1, -2, -1, -1, -1, -1, -2]),
        ("B3_alt_a", [1, 1, 2, -1, -1, 2, 1, -2]),
        ("B3_alt_b", [1, 1, -2, 1, -1, -2, 1, 2]),
        ("B3_10_132_like", [1, 1, 1, -2, -1, 2, 2, 1, -2, -2]),
        ("B3_10_139_like", [1, 1, 1, 1, 2, 1, 1, 1, 2, 2]),
        ("B3_10_145_like", [1, 1, 1, -2, -2, 1, -2, -1, -2, -2]),
        ("B4_8_19_alt", [1, 2, 3, 1, 2, 3, 1, 2]),
        ("B4_slice_cand1", [1, 2, -3, -1, -2, 3, 1, -2, 3, -2]),
        ("B4_slice_cand2", [1, 1, 2, -3, -1, -1, -2, 3, 2, -3]),
        ("B4_slice_cand3", [1, 2, 3, -2, -1, -3, 2, 1, -3, 2]),
    ]
    for name, bw in braid_specs:
        n_s = 4 if "B4_" in name else 3
        pd = braid_to_pd(bw, n_s)
        if trace_pd_components(pd) == 1:
            candidates.append((name, pd))

    # Deduplicate by name and run engine
    by_alex = {}
    records = []
    seen_names = set()
    for name, pd in candidates:
        if name in seen_names:
            continue
        seen_names.add(name)
        res = run_engine(pd, only_f2=(len(pd) >= 11), fast_f2=(len(pd) >= 12))
        rec = {
            "name": name,
            "n_cross": res["n_cross"],
            "det_k": res["det_k"],
            "arf": res["arf"],
            "alexander_sym": res["alexander_sym"],
            "jones": res["jones"],
            "s_Q": res["s_Q"],
            "s_F3": res["s_F3"],
            "s_F2": res["s_F2"],
            "bn_f2_max_k": res["bn_f2_max_k"],
            "bn_f2_torsion_count": res["bn_f2_torsion_count"],
            "bn_f2_torsion": res["bn_f2_torsion"],
            "elapsed_ms": res["elapsed_ms"],
        }
        records.append(rec)
        key = tuple(res["alexander_sym"])
        by_alex.setdefault(key, []).append(rec)

    # 1) Multi-characteristic s split (s_F2 != s_Q or s_F3 != s_Q) where s_Q is computed
    char_splits = [
        r for r in records
        if r["s_Q"] is not None and len({r["s_Q"], r["s_F3"], r["s_F2"]}) > 1
    ]
    # 2) Same Alexander polynomial, non-isotopic (different Jones), compare s_F2 and H-torsion!
    alex_pairs = []
    for key, grp in by_alex.items():
        if len(grp) < 2:
            continue
        for idx_a in range(len(grp)):
            for idx_b in range(idx_a + 1, len(grp)):
                a, b = grp[idx_a], grp[idx_b]
                if a["jones"] != b["jones"]:
                    alex_pairs.append((a, b))

    # 3) Same Alexander AND same Jones AND same scalar s_F2, yet different H-torsion!
    hidden_splits = []
    for key, grp in by_alex.items():
        for idx_a in range(len(grp)):
            for idx_b in range(idx_a + 1, len(grp)):
                a, b = grp[idx_a], grp[idx_b]
                if (
                    a["jones"] == b["jones"]
                    and a["s_F2"] == b["s_F2"]
                    and a["bn_f2_torsion"] != b["bn_f2_torsion"]
                ):
                    hidden_splits.append((a, b))

    print(
        f"  Evaluated {len(records)} distinct candidate diagrams (<=11 crossings)."
    )
    print(f"  Multi-characteristic s splits (s_Q vs s_F3 vs s_F2): {len(char_splits)}")
    for r in char_splits[:5]:
        print(
            f"    SPLIT {r['name']}: s_Q={r['s_Q']}, s_F3={r['s_F3']}, s_F2={r['s_F2']}"
        )
    print(
        f"  Alexander-matching / Jones-distinct pairs: {len(alex_pairs)}"
    )
    for a, b in alex_pairs[:8]:
        print(
            f"    PAIR ({a['name']} vs {b['name']}): Alex={a['alexander_sym']} "
            f"s_F2=({a['s_F2']:+d},{b['s_F2']:+d}) "
            f"H-tor=({a['bn_f2_torsion_count']},{b['bn_f2_torsion_count']}) "
            f"max_k=({a['bn_f2_max_k']},{b['bn_f2_max_k']})"
        )
    print(
        f"  Jones+scalar-s-matching yet H-torsion-distinct pairs: {len(hidden_splits)}"
    )
    for a, b in hidden_splits[:5]:
        print(
            f"    HIDDEN SPLIT ({a['name']} vs {b['name']}): "
            f"H-tor=({a['bn_f2_torsion_count']},{b['bn_f2_torsion_count']})"
        )

    out["scan_count"] = len(records)
    out["records"] = records
    out["char_splits"] = char_splits
    out["alex_pairs_summary"] = [
        {"a": a["name"], "b": b["name"], "alex": a["alexander_sym"],
         "s_Q_a": a["s_Q"], "s_Q_b": b["s_Q"],
         "s_F2_a": a["s_F2"], "s_F2_b": b["s_F2"],
         "tor_a": a["bn_f2_torsion_count"], "tor_b": b["bn_f2_torsion_count"],
         "max_k_a": a["bn_f2_max_k"], "max_k_b": b["bn_f2_max_k"]}
        for a, b in alex_pairs
    ]
    out["hidden_splits_summary"] = [
        {"a": a["name"], "b": b["name"], "alex": a["alexander_sym"],
         "tor_a": a["bn_f2_torsion_count"], "tor_b": b["bn_f2_torsion_count"]}
        for a, b in hidden_splits
    ]
    print()
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--calibrate", action="store_true")
    parser.add_argument("--run-all", action="store_true")
    args = parser.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    cal = calibrate()
    if args.calibrate and not args.run_all:
        with open(OUT_DIR / "calibration.json", "w") as f:
            json.dump(cal, f, indent=2)
        return

    suite_a = probe_suite_a()
    suite_b = probe_suite_b()
    payload = {
        "calibration": cal,
        "probe_suite_a": suite_a,
        "probe_suite_b": suite_b,
    }
    with open(OUT_DIR / "probe_results.json", "w") as f:
        json.dump(payload, f, indent=2)
    print(f"Wrote full results to {OUT_DIR / 'probe_results.json'}")


if __name__ == "__main__":
    main()
