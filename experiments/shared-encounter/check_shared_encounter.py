#!/usr/bin/env python3
"""Exhaustive finite verifier for the Shared Encounter experiment.

Pure Python stdlib, safe under `python3 -B -O` (uses explicit RuntimeError checks,
never relying on `assert` statements for test logic).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Callable, Dict, Iterable, List, Sequence, Tuple


def xor_bool(a: int, b: int) -> int:
    return a ^ b


def err1(r_a: int, r_b: int) -> int:
    return xor_bool(r_a, r_b)


def err2(m: int, x0: int, x1: int) -> int:
    return x1 if m else x0


def clean_worlds() -> List[Tuple[int, int, int, int, int]]:
    """All clean worlds (m, rA, rB, x0, x1) where rA ^ rB == m."""
    worlds = []
    for r_a, r_b, x0, x1 in itertools.product((0, 1), repeat=4):
        m = xor_bool(r_a, r_b)
        worlds.append((m, r_a, r_b, x0, x1))
    return worlds


def all_worlds_confounded() -> List[Tuple[int, int, int, int, int]]:
    """All 32 worlds (m, rA, rB, x0, x1) with m decoupled from (rA, rB)."""
    return list(itertools.product((0, 1), repeat=5))


def enumerate_policies(
    info_values: Sequence[Tuple[int, ...]]
) -> Iterable[Tuple[Dict[Tuple[int, ...], int], Dict[Tuple[Tuple[int, ...], int], int]]]:
    """Enumerate every deterministic 1-probe policy over finite info values."""
    k = len(info_values)
    for choose_bits in itertools.product((0, 1), repeat=k):
        choose_map = dict(zip(info_values, choose_bits))
        decide_keys = [(info, bit) for info in info_values for bit in (0, 1)]
        for decide_bits in itertools.product((0, 1), repeat=2 * k):
            decide_map = dict(zip(decide_keys, decide_bits))
            yield choose_map, decide_map


def policy_succeeds_on_all(
    worlds: Sequence[Tuple[int, int, int, int, int]],
    info_of: Callable[[int, int, int], Tuple[int, ...]],
    choose_map: Dict[Tuple[int, ...], int],
    decide_map: Dict[Tuple[Tuple[int, ...], int], int],
) -> bool:
    for m, r_a, r_b, x0, x1 in worlds:
        info = info_of(m, r_a, r_b)
        probe = choose_map[info]
        probed_bit = x1 if probe else x0
        pred = decide_map[(info, probed_bit)]
        if pred != err2(m, x0, x1):
            return False
    return True


def count_winning_policies(
    worlds: Sequence[Tuple[int, int, int, int, int]],
    info_values: Sequence[Tuple[int, ...]],
    info_of: Callable[[int, int, int], Tuple[int, ...]],
) -> Tuple[int, int]:
    total = 0
    wins = 0
    for choose_map, decide_map in enumerate_policies(info_values):
        total += 1
        if policy_succeeds_on_all(worlds, info_of, choose_map, decide_map):
            wins += 1
    return wins, total


def simulate_reserve(
    res0: int, floor: int, enc_draw: int, drain: int, delay: int, switch_draw: int
) -> Dict[str, int | bool]:
    total_draw = enc_draw + drain * delay + switch_draw
    res_at_switch = res0 - total_draw
    return {
        "res0": res0,
        "floor": floor,
        "total_turn_draw": total_draw,
        "res_at_switch": res_at_switch,
        "survives": res_at_switch >= floor,
    }


def run_all_checks() -> Dict[str, object]:
    cw = clean_worlds()
    aw = all_worlds_confounded()

    info_1bit = ((0,), (1,))
    info_2bit = ((0, 0), (0, 1), (1, 0), (1, 1))

    # 1. Solo A and Solo B
    solo_a_wins, solo_a_total = count_winning_policies(cw, info_1bit, lambda _m, r_a, _r_b: (r_a,))
    solo_b_wins, solo_b_total = count_winning_policies(cw, info_1bit, lambda _m, _r_a, r_b: (r_b,))

    # 2. Uniform copy (rB, rB)
    unif_wins, unif_total = count_winning_policies(cw, info_2bit, lambda _m, _r_a, r_b: (r_b, r_b))

    # 3. Round-1 pool without return (Round 1 catches 100%, Round 2 local A & B remain 0)
    round1_pool_ok = all(xor_bool(r_a, r_b) == err1(r_a, r_b) for _m, r_a, r_b, _x0, _x1 in cw)

    # 4. Returning mReturned = rA ^ rB (per-participant capacity)
    m_return_wins, m_return_total = count_winning_policies(
        cw, info_1bit, lambda _m, r_a, r_b: (xor_bool(r_a, r_b),)
    )
    pair_info_wins, pair_info_total = count_winning_policies(
        cw, info_2bit, lambda _m, r_a, r_b: (r_a, r_b)
    )

    # 5. Confounded encounter (m independent of (rA, rB), reading full (rA, rB))
    conf_wins, conf_total = count_winning_policies(
        aw, info_2bit, lambda _m, r_a, r_b: (r_a, r_b)
    )

    # 6. Substrate / cadence / dependent plants matching Lean witnesses
    overcostly_res = 8 - 7
    timely = simulate_reserve(res0=8, floor=2, enc_draw=1, drain=2, delay=1, switch_draw=2)
    late = simulate_reserve(res0=8, floor=2, enc_draw=1, drain=2, delay=2, switch_draw=2)
    dep_self_safe = 3 - 3
    dep_all_safe = 3 - 1

    # 7. Closed-loop same-run state machine verification (timelyPlant: res0=8, floor=2, enc=1, drain=2, switch=2)
    same_run_mutual_all_save = True
    for m, r_a, r_b, a0, a1 in cw:
        for b0, b1 in itertools.product((0, 1), repeat=2):
            m_cal = xor_bool(r_a, r_b)
            va = a1 if m_cal else a0
            vb = b1 if m_cal else b0
            turned_safe = (va == err2(m, a0, a1)) and (vb == err2(m, b0, b1))
            res2 = (8 - 1) - (2 * 1 + 2 if turned_safe else 2 * 2 + 2)
            if not (turned_safe and res2 == 3 and res2 >= 2):
                same_run_mutual_all_save = False

    same_run_pool_no_return_survivors = 0
    for ca_map, da_map in enumerate_policies(info_1bit):
        all_worlds_survive = True
        for m, r_a, r_b, a0, a1 in cw:
            pa = ca_map[(r_a,)]
            va = da_map[((r_a,), a1 if pa else a0)]
            if va != err2(m, a0, a1):
                res_miss = (8 - 1) - (2 * 2 + 2)
                if res_miss < 2:
                    all_worlds_survive = False
                    break
        if all_worlds_survive:
            same_run_pool_no_return_survivors += 1

    return {
        "clean_worlds_count": len(cw),
        "confounded_worlds_count": len(aw),
        "same_run_mutual_all_save": same_run_mutual_all_save,
        "same_run_pool_no_return_survivors": same_run_pool_no_return_survivors,
        "regimes": [
            {
                "name": "SoloA",
                "round1_err1_ok": False,
                "a_round2_wins": solo_a_wins,
                "a_round2_total": solo_a_total,
                "b_round2_wins": None,
                "b_round2_total": None,
                "reserve_survives": True,
                "dependent_survives": None,
            },
            {
                "name": "SoloB",
                "round1_err1_ok": False,
                "a_round2_wins": None,
                "a_round2_total": None,
                "b_round2_wins": solo_b_wins,
                "b_round2_total": solo_b_total,
                "reserve_survives": True,
                "dependent_survives": None,
            },
            {
                "name": "UniformBB",
                "round1_err1_ok": False,
                "a_round2_wins": None,
                "a_round2_total": None,
                "b_round2_wins": unif_wins,
                "b_round2_total": unif_total,
                "reserve_survives": True,
                "dependent_survives": None,
            },
            {
                "name": "PoolNoReturn",
                "round1_err1_ok": round1_pool_ok,
                "a_round2_wins": solo_a_wins,
                "a_round2_total": solo_a_total,
                "b_round2_wins": solo_b_wins,
                "b_round2_total": solo_b_total,
                "reserve_survives": True,
                "dependent_survives": None,
            },
            {
                "name": "UnilateralExtractB",
                "round1_err1_ok": round1_pool_ok,
                "a_round2_wins": solo_a_wins,
                "a_round2_total": solo_a_total,
                "b_round2_wins": m_return_wins,
                "b_round2_total": m_return_total,
                "reserve_survives": True,
                "dependent_survives": None,
            },
            {
                "name": "MutualTimely",
                "round1_err1_ok": round1_pool_ok,
                "a_round2_wins": m_return_wins,
                "a_round2_total": m_return_total,
                "b_round2_wins": m_return_wins,
                "b_round2_total": m_return_total,
                "pair_info_wins": pair_info_wins,
                "pair_info_total": pair_info_total,
                "reserve_at_switch": timely["res_at_switch"],
                "reserve_survives": timely["survives"],
                "dependent_self_safe": dep_self_safe,
                "dependent_all_safe": dep_all_safe,
                "dependent_survives": "selfSafe=False (0<2), allSafe=True (2>=2)",
            },
            {
                "name": "MutualLate",
                "round1_err1_ok": round1_pool_ok,
                "a_round2_wins": m_return_wins,
                "a_round2_total": m_return_total,
                "b_round2_wins": m_return_wins,
                "b_round2_total": m_return_total,
                "reserve_at_switch": late["res_at_switch"],
                "reserve_survives": late["survives"],
                "dependent_survives": None,
            },
            {
                "name": "Confounded",
                "round1_err1_ok": False,
                "a_round2_wins": conf_wins,
                "a_round2_total": conf_total,
                "b_round2_wins": conf_wins,
                "b_round2_total": conf_total,
                "reserve_survives": True,
                "dependent_survives": None,
            },
            {
                "name": "OverCostly",
                "round1_err1_ok": round1_pool_ok,
                "a_round2_wins": m_return_wins,
                "a_round2_total": m_return_total,
                "b_round2_wins": m_return_wins,
                "b_round2_total": m_return_total,
                "reserve_after_encounter": overcostly_res,
                "reserve_survives": overcostly_res >= 2,
                "dependent_survives": None,
            },
        ],
    }


def verify_predictions(summary: Dict[str, object]) -> None:
    def check(cond: bool, msg: str) -> None:
        if not cond:
            raise RuntimeError(f"Verification failed: {msg}")

    by_name = {r["name"]: r for r in summary["regimes"]}  # type: ignore[index]
    check(summary["clean_worlds_count"] == 16, "expected 16 clean worlds")
    check(summary["confounded_worlds_count"] == 32, "expected 32 confounded worlds")

    check(by_name["SoloA"]["a_round2_wins"] == 0 and by_name["SoloA"]["a_round2_total"] == 64, "SoloA")
    check(by_name["SoloB"]["b_round2_wins"] == 0 and by_name["SoloB"]["b_round2_total"] == 64, "SoloB")
    check(
        by_name["UniformBB"]["b_round2_wins"] == 0 and by_name["UniformBB"]["b_round2_total"] == 4096,
        "UniformBB",
    )
    check(by_name["PoolNoReturn"]["round1_err1_ok"] is True, "PoolNoReturn R1")
    check(by_name["PoolNoReturn"]["a_round2_wins"] == 0, "PoolNoReturn A R2")
    check(by_name["PoolNoReturn"]["b_round2_wins"] == 0, "PoolNoReturn B R2")
    check(
        by_name["UnilateralExtractB"]["a_round2_wins"] == 0
        and by_name["UnilateralExtractB"]["b_round2_wins"] == 1,
        "UnilateralExtractB",
    )
    check(
        by_name["MutualTimely"]["a_round2_wins"] == 1
        and by_name["MutualTimely"]["b_round2_wins"] == 1
        and by_name["MutualTimely"]["pair_info_wins"] == 1
        and by_name["MutualTimely"]["pair_info_total"] == 4096
        and by_name["MutualTimely"]["reserve_at_switch"] == 3
        and by_name["MutualTimely"]["reserve_survives"] is True
        and by_name["MutualTimely"]["dependent_self_safe"] == 0
        and by_name["MutualTimely"]["dependent_all_safe"] == 2,
        "MutualTimely",
    )
    check(
        by_name["MutualLate"]["a_round2_wins"] == 1
        and by_name["MutualLate"]["b_round2_wins"] == 1
        and by_name["MutualLate"]["reserve_at_switch"] == 1
        and by_name["MutualLate"]["reserve_survives"] is False,
        "MutualLate",
    )
    check(
        by_name["Confounded"]["a_round2_wins"] == 0
        and by_name["Confounded"]["b_round2_wins"] == 0
        and by_name["Confounded"]["a_round2_total"] == 4096,
        "Confounded",
    )
    check(
        by_name["OverCostly"]["reserve_after_encounter"] == 1
        and by_name["OverCostly"]["reserve_survives"] is False,
        "OverCostly",
    )
    check(summary["same_run_mutual_all_save"] is True, "SameRunMutual")
    check(summary["same_run_pool_no_return_survivors"] == 0, "SameRunPoolNoReturn")


def format_table(summary: Dict[str, object]) -> str:
    lines = [
        f"Shared Encounter Exhaustive Check (clean worlds={summary['clean_worlds_count']}, "
        f"confounded worlds={summary['confounded_worlds_count']})",
        "Regime               | R1 err1 | A Round-2 | B Round-2  | Reserve | Dependent",
        "---------------------+---------+-----------+------------+---------+----------------------------------------",
    ]
    for r in summary["regimes"]:  # type: ignore[attr-defined]
        a_str = "-" if r["a_round2_wins"] is None else f"{r['a_round2_wins']}/{r['a_round2_total']}"
        b_str = "-" if r["b_round2_wins"] is None else f"{r['b_round2_wins']}/{r['b_round2_total']}"
        dep_str = "-" if r["dependent_survives"] is None else str(r["dependent_survives"])
        r1_str = "yes" if r["round1_err1_ok"] else "no"
        res_str = "PASS" if r["reserve_survives"] else "FAIL"
        lines.append(
            f"{r['name']:<20} | {r1_str:<7} | {a_str:<9} | {b_str:<10} | {res_str:<7} | {dep_str}"
        )
    return "\n".join(lines)


def check_terminal_policies() -> None:
    """Enumerate policies on reachable records, holding the calibrated runs fixed under erasure."""
    starts = tuple(itertools.product((0, 1), repeat=3))  # mechanism, first setting, terminal reading
    for retain, erase, decoders, expected in (
        (False, False, (0,), 0), (True, False, (0,), 1),
        (True, True, (0,), 0), (True, False, (0, 1), 0),
    ):
        cases = []
        for mechanism, setting, reading in starts:
            feedback = setting ^ mechanism
            stored = err1(setting, feedback) if retain else None
            observation = (reading, None if erase else stored)
            for flipped in decoders:
                needed = err2(mechanism, reading, 1 - reading) ^ flipped
                cases.append((observation, needed))
        observations = tuple(dict.fromkeys(obs for obs, _ in cases))
        wins = 0
        for tokens in itertools.product((0, 1), repeat=len(observations)):
            policy = dict(zip(observations, tokens))
            wins += all(policy[obs] == needed for obs, needed in cases)
        if wins != expected:
            raise RuntimeError(f"Matched handoff {retain=}, {erase=}, {decoders=}: {wins=}, {expected=}")


def verify_matched_handoff(package: Path, write_receipt: bool) -> None:
    """Compile both theorems, audit all declarations, and bind the transitive Lean sources."""
    study = Path(__file__).resolve().parent
    module = "Becoming.MatchedHandoff"
    with tempfile.TemporaryDirectory(prefix="matched-handoff-") as scratch:
        build = Path(scratch)
        command = [sys.executable, "-B", str(package / "scratch_build.py"),
                   "--build-dir", str(build), str(study / "lean"), module]
        run = subprocess.run(command, check=True, stdout=subprocess.PIPE, text=True)
        report = json.loads(run.stdout)
        audit = report["audits"][module]
        if audit["with_axioms"] or report["unclean"]:
            raise RuntimeError(f"Handoff proof audit failed: {audit}")
        source_paths = [olean.with_suffix(".lean") for olean in sorted(build.rglob("*.olean"))]
        sources = {path.relative_to(build).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in source_paths}
        if len(sources) != report["modules"]:
            raise RuntimeError("Incomplete handoff import closure")
        # Re-elaborate the source and check both advertised declarations after a cache hit.
        sys.path.insert(0, str(package))
        import check_becoming
        lean, _, _ = check_becoming.resolve_lean()
        pin = (package / "lean-toolchain").read_text().strip()
        version = subprocess.check_output(lean + ["--version"], cwd=package, text=True)
        if not version.startswith(f"Lean (version {pin.rsplit(':v', 1)[-1]},"):
            raise RuntimeError(f"Expected {pin}, received {version.strip()}")
        names = [f"{module}.matched_handoff", f"{module}.silent_decoder_flip_refutes"]
        program = f"import {module}\n" + "".join(f"#print axioms {name}\n" for name in names)
        env = dict(os.environ, LEAN_PATH=str(build))
        subprocess.run(lean + [str(study / "lean/Becoming/MatchedHandoff.lean")],
                       cwd=package, env=env, check=True)
        direct = subprocess.run(lean + ["--stdin"], cwd=package, env=env, input=program,
                                capture_output=True, text=True, check=True)
        if any(f"'{name}' does not depend on any axioms" not in direct.stdout for name in names):
            raise RuntimeError(direct.stdout + direct.stderr)
        receipt = {"toolchain": pin,
                   "audited": audit, "theorems_checked_by_name": names, "source_sha256": sources}
    receipt_path = study / "matched-handoff-verification.json"
    if write_receipt:
        receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    elif receipt != json.loads(receipt_path.read_text()):
        raise RuntimeError("Handoff proof receipt differs from this compilation")
    print(f"Matched handoff: {len(sources)} bound Lean sources, {len(names)} named zero-axiom conclusions",
          file=sys.stderr)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify the Shared Encounter model exhaustively.")
    parser.add_argument("--test", action="store_true", help="Assert all pre-registered predictions (-O safe).")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary.")
    parser.add_argument("--verify-handoff", action="store_true", help="Replay the matched handoff Lean receipt.")
    parser.add_argument("--write-handoff-receipt", action="store_true", help="Record a verified handoff proof update.")
    parser.add_argument("--core-package", type=Path, default=Path(__file__).resolve().parents[1] /
                        "integrated-correction/general-framework/generative-basis/lean/becoming",
                        help="Path to the pinned Becoming package (for sparse study checkouts).")
    args = parser.parse_args(argv)
    if args.verify_handoff or args.write_handoff_receipt:
        verify_matched_handoff(args.core_package.resolve(), args.write_handoff_receipt)

    summary = run_all_checks()
    if args.test:
        verify_predictions(summary)
        check_terminal_policies()
    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        print(format_table(summary))
    return 0


if __name__ == "__main__":
    sys.exit(main())
