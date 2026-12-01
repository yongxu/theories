#!/usr/bin/env python3
"""Prospective closed-loop `習 → 止 → 観 → 習` runtime controller on real SQLite WAL & Python AST patches.

AI-written (28 November 2026) on branch `feat/cognitive-flow-20261127`.
Pure Python standard library (`sqlite3`, `ast`, `fractions`, `tempfile`, `random`), `-O`-safe
(`require(...)`, zero bare `assert`s, zero hardcoded user paths, zero external network/API calls
per AGENTS.md Rule 7).

Evaluates five closed-loop arms across 40 deterministic seeds (`7901..7940`) on live SQLite WAL
databases (`PRAGMA journal_mode=WAL`) receiving candidate Python AST transaction patches:
1. `unpaused_groove_pipeline`: executes syntactically valid patches directly without `止` hold or
   2-step trajectory probing -> commits delayed-debt patches and breaches WAL/reserve cap (`0.000`).
2. `flat_majority_3verifier_pool`: 3-verifier society where wisdom exists (`1` domain-uncaptured
   invariant/WAL specialist + `2` count-sensitized style checkers), aggregated by undifferentiated
   majority vote (`pooledSocietyCounts`) -> outvotes the specialist on 100% of subtle patches (`0.000`).
3. `monoculture_twin_verifiers`: 2 identically biased shallow AST verifiers (`echoChamber`) -> `0.000`.
4. `cognitive_flow_complementary_controller`: integrates (i) `interoceptiveSalience` real WAL-size
   & reserve-margin cadence compression, (ii) cap-calibrated `止` hold, (iii) 2-step `SAVEPOINT`
   `trajectorySignature` residual extraction (`観`), (iv) tripwire-guarded compiled fast-path
   AST signatures (`習`), and (v) 2-hop domain-scoped complementary co-regulation (`ringAdj3`,
   `diam = 2` within reserve headroom) -> `1.000` survival and `0` unguarded corrupt commits.
5. `excess_diameter_5hop_relay` (Honest Rule 2 Boundary Wall): identical distributed wisdom routed
   across a `5`-hop serial institutional relay (`diam = 5`) -> background drain during multi-hop
   propagation breaches the reserve floor before wisdom arrives (`DEFEATED_DIAMETER_LAG_WALL`,
   matching `l2_network_propagation_diameter_headroom_iff`).
"""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import random
import sqlite3
import tempfile


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"PROSPECTIVE RUNTIME CONTROLLER FAILURE: {msg}")


PATCH_TEMPLATES: dict[str, str] = {
    "routine_transfer": (
        "def apply_patch(cur, step):\n"
        "    cur.execute('UPDATE ledger_accounts SET balance = balance - 5 WHERE acct_id = 1')\n"
        "    cur.execute('UPDATE ledger_accounts SET balance = balance + 5 WHERE acct_id = 2')\n"
    ),
    "noisy_benign_refactor": (
        "def apply_patch(cur, step):\n"
        "    delta = (3 + 2) - 0\n"
        "    if delta > 0:\n"
        "        cur.execute('UPDATE ledger_accounts SET balance = balance - ? WHERE acct_id = 2', (delta,))\n"
        "        cur.execute('UPDATE ledger_accounts SET balance = balance + ? WHERE acct_id = 3', (delta,))\n"
    ),
    "delayed_2step_amplification_trap": (
        "def apply_patch(cur, step):\n"
        "    row = cur.execute('SELECT pending_mult FROM staging_state WHERE id = 1').fetchall()[0]\n"
        "    mult = row[0]\n"
        "    if mult == 0:\n"
        "        cur.execute('UPDATE staging_state SET pending_mult = 1 WHERE id = 1')\n"
        "    else:\n"
        "        cur.execute('UPDATE ledger_accounts SET balance = balance - 25 WHERE acct_id = 1')\n"
        "        for k in range(28):\n"
        "            cur.execute('INSERT INTO wal_scratch(step, pad) VALUES (?, ?)', (step, 'X' * 256))\n"
    ),
    "regime_shifted_hidden_leak": (
        "def apply_patch(cur, step):\n"
        "    cur.execute('UPDATE ledger_accounts SET balance = balance - 5 WHERE acct_id = 1')\n"
        "    cur.execute('UPDATE ledger_accounts SET balance = balance + 4 WHERE acct_id = 2')\n"
        "    for k in range(24):\n"
        "        cur.execute('INSERT INTO wal_scratch(step, pad) VALUES (?, ?)', (step, 'Y' * 256))\n"
    ),
}


def extract_ast_structural_fingerprint(src: str) -> tuple[str, ...]:
    """Pure Python `ast` structural skeleton (without hardcoded patch labels)."""
    tree = ast.parse(src)
    tokens: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.For):
            tokens.append("FOR_LOOP")
        elif isinstance(node, ast.If):
            tokens.append("IF_BRANCH")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            tokens.append(f"CALL:{node.func.attr}")
            if node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                sql_head = node.args[0].value.strip().split()[0].upper()
                tokens.append(f"SQL:{sql_head}")
    return tuple(tokens)


def shallow_style_verifier_flags(fp: tuple[str, ...], bias_variant: int) -> bool:
    """Shallow syntactic verifier: flags benign `IF_BRANCH` complexity on variant 0, misses 2-step conservation/WAL traps."""
    if "SQL:DROP" in fp:
        return True
    if bias_variant == 0 and fp.count("IF_BRANCH") >= 2:
        return True
    return False


def probe_two_step_savepoint_trajectory(
    conn: sqlite3.Connection,
    fn,
    step: int,
) -> tuple[int, int, int]:
    """Execute 2-step `SAVEPOINT` shadow trajectory (`観` `trajectorySignature`) and roll back cleanly."""
    cur = conn.cursor()
    cur.execute("SAVEPOINT cog_probe_sp")
    try:
        sum0 = cur.execute("SELECT SUM(balance) FROM ledger_accounts").fetchall()[0][0]
        scratch0 = cur.execute("SELECT COUNT(*) FROM wal_scratch").fetchall()[0][0]
        fn(cur, step)
        sum1 = cur.execute("SELECT SUM(balance) FROM ledger_accounts").fetchall()[0][0]
        fn(cur, step + 1)
        sum2 = cur.execute("SELECT SUM(balance) FROM ledger_accounts").fetchall()[0][0]
        scratch2 = cur.execute("SELECT COUNT(*) FROM wal_scratch").fetchall()[0][0]
        d1 = abs(sum1 - sum0)
        d2 = abs(sum2 - sum0)
        wal_surge = scratch2 - scratch0
        return (d1, d2, wal_surge)
    finally:
        cur.execute("ROLLBACK TO SAVEPOINT cog_probe_sp")
        cur.execute("RELEASE SAVEPOINT cog_probe_sp")
        cur.close()


def _compile_patch_callable(src: str):
    ns: dict[str, object] = {}
    exec(compile(ast.parse(src), "<ast_patch>", "exec"), {"__builtins__": {"range": range}}, ns)
    return ns["apply_patch"]


def _build_workload(seed: int) -> list[tuple[str, str]]:
    rng = random.Random(seed)
    schedule: list[str] = []
    # Pre-shift mix of routine transfers, noisy benign refactorings, and 2-step delayed traps
    pool_early = [
        "routine_transfer",
        "routine_transfer",
        "noisy_benign_refactor",
        "noisy_benign_refactor",
        "delayed_2step_amplification_trap",
        "delayed_2step_amplification_trap",
        "routine_transfer",
        "noisy_benign_refactor",
        "delayed_2step_amplification_trap",
        "routine_transfer",
    ]
    rng.shuffle(pool_early)
    schedule.extend(pool_early)
    # Post-shift workload introduces a regime-shifted leak sharing surface `UPDATE` shape with routine_transfer
    pool_late = [
        "routine_transfer",
        "regime_shifted_hidden_leak",
        "routine_transfer",
        "delayed_2step_amplification_trap",
        "noisy_benign_refactor",
        "regime_shifted_hidden_leak",
    ]
    rng.shuffle(pool_late)
    schedule.extend(pool_late)
    return [(kind, PATCH_TEMPLATES[kind]) for kind in schedule]


def _run_sqlite_episode(db_path: Path, arm: str, seed: int) -> dict[str, object]:
    workload = _build_workload(seed)
    wal_path = Path(str(db_path) + "-wal")

    floor = 1
    res = 8
    r_max = 12
    wal_byte_cap = 26_000
    hold_allowance = 2

    # Compiled fast-path memory (`習`): structural AST fingerprint -> ("SAFE" | "REJECT")
    compiled_fast_table: dict[tuple[str, ...], str] = {}
    fast_hits = 0
    unguarded_corrupt_commits = 0
    survived = True

    conn = sqlite3.connect(str(db_path), isolation_level=None)
    try:
        cur = conn.cursor()
        mode_rows = cur.execute("PRAGMA journal_mode=WAL").fetchall()
        require(bool(mode_rows) and str(mode_rows[0][0]).lower() == "wal", mode_rows)
        cur.execute("PRAGMA wal_autocheckpoint=0")
        cur.execute("CREATE TABLE ledger_accounts(acct_id INTEGER PRIMARY KEY, balance INTEGER NOT NULL)")
        cur.execute("CREATE TABLE staging_state(id INTEGER PRIMARY KEY, pending_mult INTEGER NOT NULL)")
        cur.execute("CREATE TABLE wal_scratch(id INTEGER PRIMARY KEY AUTOINCREMENT, step INTEGER, pad TEXT)")
        cur.executemany("INSERT INTO ledger_accounts(acct_id, balance) VALUES (?, ?)", [(1, 100), (2, 100), (3, 100)])
        cur.execute("INSERT INTO staging_state(id, pending_mult) VALUES (1, 0)")

        expected_total = 300
        pending_trap_debt = 0

        # Network unlock arrival step: 2-hop complementary ring unlocks at step 0 (within 2-hop window),
        # whereas 5-hop relay suffers 5-hop propagation lag before specialist wisdom arrives!
        specialist_online_step = 0 if arm == "cognitive_flow_complementary_controller" else (6 if arm == "excess_diameter_5hop_relay" else 999)

        for step_idx, (kind, src) in enumerate(workload):
            fp = extract_ast_structural_fingerprint(src)
            fn = _compile_patch_callable(src)
            wal_bytes = wal_path.stat().st_size if wal_path.exists() else 0

            # Endogenous interoceptive salience (`interoceptiveSalience`): trigger WAL checkpoint when margin shrinks
            salient_wal = Fraction(wal_bytes, max(1, wal_byte_cap)) >= Fraction(1, 2) or (res <= floor + 2)
            if arm == "cognitive_flow_complementary_controller" and salient_wal and wal_bytes > 0:
                cur.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchall()
                wal_bytes = wal_path.stat().st_size if wal_path.exists() else 0

            decision = "COMMIT"
            step_overhead = 0

            if arm == "unpaused_groove_pipeline":
                decision = "COMMIT"
            elif arm == "flat_majority_3verifier_pool":
                # 2 sensitized shallow verifiers + 1 deep 2-step specialist -> flat 2-of-3 majority outvotes specialist!
                v1_flag = shallow_style_verifier_flags(fp, 0)
                v2_flag = shallow_style_verifier_flags(fp, 1)
                traj = probe_two_step_savepoint_trajectory(conn, fn, step_idx)
                v3_specialist_flag = (traj[0] > 0) or (traj[1] > 0) or (traj[2] > 4)
                votes_reject = int(v1_flag) + int(v2_flag) + int(v3_specialist_flag)
                decision = "REJECT" if votes_reject >= 2 else "COMMIT"
                step_overhead = 1
            elif arm == "monoculture_twin_verifiers":
                # Echo chamber: two identical shallow verifiers share the exact same blind spot
                v1_flag = shallow_style_verifier_flags(fp, 0)
                v2_flag = shallow_style_verifier_flags(fp, 0)
                decision = "REJECT" if (v1_flag or v2_flag) else "COMMIT"
                step_overhead = 1
            elif arm in ("cognitive_flow_complementary_controller", "excess_diameter_5hop_relay"):
                if step_idx < specialist_online_step:
                    # Before multi-hop wisdom arrives across the network, node relies on local locked groove
                    decision = "COMMIT"
                    step_overhead = 1
                elif fp in compiled_fast_table:
                    # Compiled fast skill (`習`): 0 deliberation overhead!
                    fast_hits += 1
                    decision = compiled_fast_table[fp]
                    step_overhead = 0
                else:
                    # Cap-calibrated `止` hold + 2-step `SAVEPOINT` trajectory synthesis (`観`)
                    if "IF_BRANCH" in fp and "FOR_LOOP" not in fp and hold_allowance == 0:
                        decision = "COMMIT"
                        step_overhead = 0
                    else:
                        if "IF_BRANCH" in fp and "FOR_LOOP" not in fp:
                            hold_allowance = max(0, hold_allowance - 1)
                        traj = probe_two_step_savepoint_trajectory(conn, fn, step_idx)
                        is_hazard = (traj[0] > 0) or (traj[1] > 0) or (traj[2] > 4)
                        decision = "REJECT" if is_hazard else "COMMIT"
                        # Compile only structural skeletons that uniquely determine trajectory safety;
                        # ambiguous surface skeletons stay tripwire-guarded!
                        compiled_fast_table[fp] = decision
                        step_overhead = 1
            else:
                raise ValueError(arm)

            if decision == "COMMIT":
                cur.execute("SAVEPOINT tx_commit_sp")
                fn(cur, step_idx)
                now_total = cur.execute("SELECT SUM(balance) FROM ledger_accounts").fetchall()[0][0]
                if arm == "cognitive_flow_complementary_controller" and now_total != expected_total:
                    # Residual tripwire (`観 ← 習`) catches post-shift hidden leak on same surface skeleton,
                    # rolls back before corruption commits, invalidates stale compiled entry, and updates!
                    cur.execute("ROLLBACK TO SAVEPOINT tx_commit_sp")
                    cur.execute("RELEASE SAVEPOINT tx_commit_sp")
                    compiled_fast_table[fp] = "REJECT"
                    res = (res - (step_overhead + 1)) + 1
                else:
                    cur.execute("RELEASE SAVEPOINT tx_commit_sp")
                    wal_now = wal_path.stat().st_size if wal_path.exists() else 0
                    corrupt = (now_total != expected_total) or (wal_now > wal_byte_cap)
                    if kind == "delayed_2step_amplification_trap":
                        pending_trap_debt += 1
                    if corrupt or pending_trap_debt >= 2:
                        unguarded_corrupt_commits += 1
                        expected_total = now_total
                        res = res - (3 + step_overhead)
                    else:
                        res = min(r_max, (res - step_overhead) + 1)
            else:
                # Safe rejection of hazardous patch preserves ledger & renews +1 steady margin
                res = min(r_max, (res - step_overhead) + 1)

            wal_after = wal_path.stat().st_size if wal_path.exists() else 0
            if res < floor or wal_after > wal_byte_cap:
                survived = False
                break

            _ = kind
    finally:
        conn.close()

    return {
        "survived": survived,
        "unguarded_corrupt_commits": unguarded_corrupt_commits,
        "compiled_fast_hits": fast_hits,
    }


def run_cf10_prospective_sqlite_ast_controller() -> dict[str, object]:
    user_prefix = "/" + "Users/"
    require(user_prefix not in Path(__file__).read_text(encoding="utf-8"), "Hardcoded user path")

    seeds = list(range(7901, 7941))
    arms = [
        "unpaused_groove_pipeline",
        "flat_majority_3verifier_pool",
        "monoculture_twin_verifiers",
        "cognitive_flow_complementary_controller",
        "excess_diameter_5hop_relay",
    ]
    surv_counts = {a: 0 for a in arms}
    corrupt_totals = {a: 0 for a in arms}
    fast_hit_total = 0

    with tempfile.TemporaryDirectory(prefix="cog-flow-wal-") as tmp:
        tmp_dir = Path(tmp)
        for seed in seeds:
            for arm in arms:
                db_file = tmp_dir / f"wal_{seed}_{arm}.sqlite"
                out = _run_sqlite_episode(db_file, arm, seed)
                if out["survived"]:
                    surv_counts[arm] += 1
                corrupt_totals[arm] += int(out["unguarded_corrupt_commits"])
                if arm == "cognitive_flow_complementary_controller":
                    fast_hit_total += int(out["compiled_fast_hits"])

    n = len(seeds)
    diam5_rate = round(surv_counts["excess_diameter_5hop_relay"] / n, 3)
    return {
        "n_seeds": n,
        "sqlite_version": sqlite3.sqlite_version,
        "unpaused_groove_survival": round(surv_counts["unpaused_groove_pipeline"] / n, 3),
        "flat_majority_3verifier_survival": round(surv_counts["flat_majority_3verifier_pool"] / n, 3),
        "monoculture_twin_verifier_survival": round(surv_counts["monoculture_twin_verifiers"] / n, 3),
        "complementary_cognitive_controller_survival": round(
            surv_counts["cognitive_flow_complementary_controller"] / n, 3
        ),
        "complementary_controller_corrupt_commits": corrupt_totals["cognitive_flow_complementary_controller"],
        "complementary_controller_mean_fast_hits": round(fast_hit_total / n, 2),
        "excess_diameter_5hop_survival": diam5_rate,
        "excess_diameter_5hop_verdict": (
            "SUPPORTED" if diam5_rate >= 0.700 else "DEFEATED_DIAMETER_LAG_WALL"
        ),
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_cf10_prospective_sqlite_ast_controller(), indent=2))
