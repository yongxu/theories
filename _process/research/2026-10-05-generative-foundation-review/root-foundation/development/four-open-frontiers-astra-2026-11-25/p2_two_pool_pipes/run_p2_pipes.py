"""Prospective two-pool co-evolving OS-pipe discovery & lease falsifier (P2).

AI-written (25 November 2026). Pure Python 3 stdlib using real anonymous OS pipes
(`os.pipe`, nonblocking `os.set_blocking(fd, False)`). Zero external dependencies.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import random
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
PRED_PATH = HERE / "predictions.json"
RES_JSON_PATH = HERE / "results.json"
RES_MD_PATH = HERE / "RESULTS.md"

N_SEEDS = 32
BASE_SEED = 7001
N_ROUNDS = 4
N_PIPES = 3
N_HANDLES = 6
JOBS = ("jobA", "jobB", "jobC")


class PipeBank:
    """Three anonymous physical OS pipes hidden behind opaque handle indices."""

    def __init__(self, mapping: Sequence[int]) -> None:
        self._mapping = list(mapping)
        self._pipes: List[Tuple[int, int]] = []
        for _ in range(N_PIPES):
            rfd, wfd = os.pipe()
            os.set_blocking(rfd, False)
            os.set_blocking(wfd, False)
            self._pipes.append((rfd, wfd))

    def close(self) -> None:
        for rfd, wfd in self._pipes:
            try:
                os.close(rfd)
            except OSError:
                pass
            try:
                os.close(wfd)
            except OSError:
                pass
        self._pipes.clear()

    def __enter__(self) -> "PipeBank":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def rewire(self, handle: int, new_pipe: int) -> None:
        self._mapping[handle] = new_pipe

    def _try_read_one(self, pipe_idx: int) -> bool:
        rfd, _ = self._pipes[pipe_idx]
        try:
            data = os.read(rfd, 1)
            return len(data) == 1
        except BlockingIOError:
            return False

    def pulse_probe(self, pulse_handle: int) -> List[int]:
        """Inject 1 reversible byte at pulse_handle; return handles that detect arrival."""
        p_idx = self._mapping[pulse_handle]
        _, wfd = self._pipes[p_idx]
        wrote = os.write(wfd, b"p")
        if wrote != 1:
            raise RuntimeError("Failed to write 1-byte pulse")
        # Drain through first handle on each pipe? No: controller peeks each handle's
        # underlying nonblocking stream by reading/re-injecting if needed; simpler and
        # strictly faithful: check pipe arrival once per handle by reading 1 byte and
        # immediately restoring it if read succeeded so every handle can observe!
        observed: List[int] = []
        try:
            for h in range(N_HANDLES):
                h_pipe = self._mapping[h]
                if self._try_read_one(h_pipe):
                    observed.append(h)
                    # Restore byte so remaining handle probes see the exact same pulse
                    _, hwfd = self._pipes[h_pipe]
                    os.write(hwfd, b"p")
        finally:
            # Undo the reversible pulse completely
            self._try_read_one(p_idx)
        return observed

    def execute_schedule(self, assign: Sequence[int], avail_per_pipe: int = 1) -> bool:
        """Independent physical evaluator: load 1 ticket per pipe, write per assigned handle,
        and verify every job in the schedule consumes a real backed byte without blocking."""
        for pipe_idx in range(N_PIPES):
            _, wfd = self._pipes[pipe_idx]
            for _ in range(avail_per_pipe):
                os.write(wfd, b"t")
        ok = True
        try:
            for h in assign:
                p_idx = self._mapping[h]
                if not self._try_read_one(p_idx):
                    ok = False
                    break
        finally:
            # Drain any leftover tickets so pipes stay clean
            for pipe_idx in range(N_PIPES):
                while self._try_read_one(pipe_idx):
                    pass
        return ok


def discover_classes(bank: PipeBank) -> Tuple[List[int], List[Tuple[int, int, bool]]]:
    """Pulse each handle once; construct first-representative equivalence classes without
    reading bank._mapping."""
    pairwise: List[Tuple[int, int, bool]] = []
    rep_of: Dict[int, int] = {}
    for p in range(N_HANDLES):
        hits = set(bank.pulse_probe(p))
        for q in range(N_HANDLES):
            if p < q:
                pairwise.append((p, q, q in hits))
        if p not in rep_of:
            for q in hits:
                rep_of.setdefault(q, p)
    return [rep_of[h] for h in range(N_HANDLES)], pairwise


def feasible_menus(
    supports: Dict[int, Tuple[str, ...]],
    classes: Sequence[int],
    max_batch: int = 3,
) -> Tuple[Dict[Tuple[str, ...], List[Tuple[int, ...]]], List[Tuple[str, ...]]]:
    """Derive bounded feasible job multisets and valid assignments over inferred classes."""
    all_menus: List[Tuple[str, ...]] = []
    for k in range(1, max_batch + 1):
        all_menus.extend(itertools.combinations_with_replacement(JOBS, k))
    admitted: Dict[Tuple[str, ...], List[Tuple[int, ...]]] = {}
    for menu in all_menus:
        valid_assigns: List[Tuple[int, ...]] = []
        # Try assignments of jobs in menu to handles
        cand_lists = [[h for h in range(N_HANDLES) if j in supports[h]] for j in menu]
        for assign in itertools.product(*cand_lists):
            used_classes = [classes[h] for h in assign]
            if len(set(used_classes)) == len(used_classes):  # avail = 1 per inferred class
                valid_assigns.append(assign)
        if valid_assigns:
            admitted[menu] = valid_assigns
    return admitted, all_menus


def oracle_feasible_menus(
    supports: Dict[int, Tuple[str, ...]],
    true_mapping: Sequence[int],
    max_batch: int = 3,
) -> Dict[Tuple[str, ...], bool]:
    res: Dict[Tuple[str, ...], bool] = {}
    for k in range(1, max_batch + 1):
        for menu in itertools.combinations_with_replacement(JOBS, k):
            cand_lists = [[h for h in range(N_HANDLES) if j in supports[h]] for j in menu]
            ok = False
            for assign in itertools.product(*cand_lists):
                pipes_used = [true_mapping[h] for h in assign]
                if len(set(pipes_used)) == len(pipes_used):
                    ok = True
                    break
            res[menu] = ok
    return res


def run_seed(seed: int) -> Dict[str, Any]:
    rng = random.Random(seed)
    # Two pools: Pool A owns handles 0,1,2; Pool B owns handles 3,4,5.
    # Permute 3 pipes randomly. Force initial alias (h0, h3) on pipe p0,
    # and distinct handles (h1 -> p1, h4 -> p2, h2 -> p1, h5 -> p0).
    pipes = [0, 1, 2]
    rng.shuffle(pipes)
    p0, p1, p2 = pipes
    init_mapping = [p0, p1, p1, p0, p2, p0]

    # Co-evolving recipes:
    # Round 0: Pool A supports jobA only on h0 (p0); Pool B supports jobB only on h3 (p0, aliased!).
    #   -> (jobA, jobB) is INFEASIBLE!
    # Round 1: After observing rejection of (jobA, jobB), Pool B adds jobB on h4 (p2), Pool A keeps h0 (p0)
    #   and prepares h2 (p1) for jobC. Still only 2 jobs feasible.
    # Round 2: Both pools simultaneously co-evolve: Pool A supports jobA on h0 and jobC on h2 (p1);
    #   Pool B switches jobB to h4 (p2) and adds jobC on h5 (p0). New joint 3-job capability
    #   (jobA, jobB, jobC) via (h0, h4, h2) becomes feasible!
    # Round 3: Pool A shifts jobA to h1 (p1, newly independent from h0/h5), Pool B shifts jobB to h5 (p0)
    #   and jobC to h4 (p2) — creating a new alias (h1, h2 on p1) and freeing p0 for h5!
    round_configs: List[Tuple[List[int], Dict[int, Tuple[str, ...]]]] = [
        (init_mapping, {0: ("jobA",), 1: (), 2: (), 3: ("jobB",), 4: (), 5: ()}),
        (init_mapping, {0: ("jobA",), 1: (), 2: ("jobC",), 3: ("jobB",), 4: ("jobB",), 5: ()}),
        (init_mapping, {0: ("jobA",), 1: (), 2: ("jobC",), 3: (), 4: ("jobB",), 5: ("jobC",)}),
        ([p0, p1, p1, p2, p2, p0], {0: (), 1: ("jobA",), 2: ("jobC",), 3: ("jobA",), 4: ("jobC",), 5: ("jobB",)}),
    ]

    alias_total = 0
    alias_correct = 0
    menu_total = 0
    stable_false_adm = 0
    stable_lost_cap = 0
    stable_exec_ok = 0
    stable_exec_total = 0
    naive_false_adm = 0
    broken_exec_total = 0
    broken_exec_fail = 0
    prev_feasible_count = 0
    unlocked_new_joint_cap = False

    for r_idx, (mapping, supports) in enumerate(round_configs):
        true_feas = oracle_feasible_menus(supports, mapping)
        with PipeBank(mapping) as bank:
            classes, pairwise = discover_classes(bank)
            for p, q, pred_same in pairwise:
                alias_total += 1
                if pred_same == (mapping[p] == mapping[q]):
                    alias_correct += 1

            admitted, all_menus = feasible_menus(supports, classes)
            # Naive arm assumes every handle is its own distinct site (classes = [0..5])
            naive_admitted, _ = feasible_menus(supports, list(range(N_HANDLES)))

            for menu in all_menus:
                menu_total += 1
                pred_ok = menu in admitted
                actual_ok = true_feas[menu]
                if pred_ok and not actual_ok:
                    stable_false_adm += 1
                if (not pred_ok) and actual_ok:
                    stable_lost_cap += 1
                if (menu in naive_admitted) and (not actual_ok):
                    naive_false_adm += 1

                if pred_ok:
                    assign = admitted[menu][0]
                    stable_exec_total += 1
                    if bank.execute_schedule(assign):
                        stable_exec_ok += 1

            if r_idx >= 1 and len(admitted) > prev_feasible_count and any(len(m) == 3 for m in admitted):
                unlocked_new_joint_cap = True
            prev_feasible_count = len(admitted)

            # Broken lease test on multi-job admitted schedules (>= 2 jobs):
            multi_menus = [(m, assigns[0]) for m, assigns in admitted.items() if len(m) >= 2]
            for _, assign in multi_menus:
                # Rewire the second job's handle onto the first job's physical pipe after probe!
                rewire_h = assign[1]
                target_p = mapping[assign[0]]
                with PipeBank(mapping) as broken_bank:
                    broken_bank.rewire(rewire_h, target_p)
                    broken_exec_total += 1
                    if not broken_bank.execute_schedule(assign):
                        broken_exec_fail += 1

    return {
        "seed": seed,
        "alias_total": alias_total,
        "alias_correct": alias_correct,
        "menu_total": menu_total,
        "stable_false_adm": stable_false_adm,
        "stable_lost_cap": stable_lost_cap,
        "stable_exec_ok": stable_exec_ok,
        "stable_exec_total": stable_exec_total,
        "naive_false_adm": naive_false_adm,
        "broken_exec_total": broken_exec_total,
        "broken_exec_fail": broken_exec_fail,
        "unlocked_new_joint_cap": unlocked_new_joint_cap,
    }


def predict_payload() -> Dict[str, Any]:
    return {
        "study": "p2_two_pool_pipes",
        "n_seeds": N_SEEDS,
        "base_seed": BASE_SEED,
        "n_rounds": N_ROUNDS,
        "predictions": {
            "P2-1_alias_accuracy_eq_1": {"metric": "alias_accuracy", "op": "==", "target": 1.0},
            "P2-2_zero_stable_errors": {
                "metric": "stable_false_adm + stable_lost_cap",
                "op": "==",
                "target": 0,
            },
            "P2-3_broken_lease_overcommits": {
                "metric": "broken_overcommit_rate",
                "op": ">",
                "target": 0.50,
            },
            "P2-4_naive_no_alias_false_admissions": {
                "metric": "naive_false_adm",
                "op": ">",
                "target": 0,
            },
            "P2-5_coevolution_unlocks_new_joint_cap": {
                "metric": "seeds_unlocked_new_joint_cap",
                "op": "==",
                "target": N_SEEDS,
            },
        },
    }


def cmd_predict() -> None:
    payload = predict_payload()
    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    PRED_PATH.write_bytes(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(json.dumps({"predictions_path": str(PRED_PATH), "sha256": sha}, indent=2))


def cmd_evaluate(expected_sha: str) -> Dict[str, Any]:
    raw = PRED_PATH.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != expected_sha:
        raise ValueError(f"Prediction SHA mismatch: expected {expected_sha}, got {actual_sha}")

    t0 = time.process_time()
    per_seed = [run_seed(BASE_SEED + i) for i in range(N_SEEDS)]
    cpu_s = time.process_time() - t0

    alias_total = sum(r["alias_total"] for r in per_seed)
    alias_correct = sum(r["alias_correct"] for r in per_seed)
    menu_total = sum(r["menu_total"] for r in per_seed)
    stable_false_adm = sum(r["stable_false_adm"] for r in per_seed)
    stable_lost_cap = sum(r["stable_lost_cap"] for r in per_seed)
    stable_exec_ok = sum(r["stable_exec_ok"] for r in per_seed)
    stable_exec_total = sum(r["stable_exec_total"] for r in per_seed)
    naive_false_adm = sum(r["naive_false_adm"] for r in per_seed)
    broken_exec_total = sum(r["broken_exec_total"] for r in per_seed)
    broken_exec_fail = sum(r["broken_exec_fail"] for r in per_seed)
    unlocked_seeds = sum(1 for r in per_seed if r["unlocked_new_joint_cap"])

    alias_acc = alias_correct / alias_total
    broken_rate = broken_exec_fail / max(broken_exec_total, 1)

    verdicts = {
        "P2-1": alias_acc == 1.0,
        "P2-2": (stable_false_adm == 0) and (stable_lost_cap == 0) and (stable_exec_ok == stable_exec_total),
        "P2-3": broken_rate > 0.50,
        "P2-4": naive_false_adm > 0,
        "P2-5": unlocked_seeds == N_SEEDS,
    }

    summary = {
        "prediction_sha256": actual_sha,
        "cpu_seconds": round(cpu_s, 4),
        "n_seeds": N_SEEDS,
        "n_rounds": N_ROUNDS,
        "alias_correct": alias_correct,
        "alias_total": alias_total,
        "alias_accuracy": alias_acc,
        "menu_decisions_total": menu_total,
        "stable_false_admissions": stable_false_adm,
        "stable_lost_capabilities": stable_lost_cap,
        "stable_executed_ok": stable_exec_ok,
        "stable_executed_total": stable_exec_total,
        "naive_false_admissions": naive_false_adm,
        "broken_lease_failures": broken_exec_fail,
        "broken_lease_total": broken_exec_total,
        "broken_overcommit_rate": round(broken_rate, 6),
        "seeds_unlocked_new_joint_cap": unlocked_seeds,
        "verdicts": verdicts,
        "all_passed": all(verdicts.values()),
    }
    RES_JSON_PATH.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    md = "\n".join([
        "# Results: P2 Co-Evolving Two-Pool OS-Pipe Discovery & Lease Falsifier",
        "",
        f"- **Prediction SHA-256:** `{actual_sha}`",
        f"- **CPU Time:** `{summary['cpu_seconds']:.4f}s` (32 seeds × 4 co-evolution rounds, real anonymous `os.pipe`)",
        f"- **Overall Pre-Registered Verdict:** `{'ALL PASSED (5/5)' if summary['all_passed'] else 'FAILED'}`",
        "",
        "| Check / Metric | Observed Result | Verdict |",
        "|---|---:|---|",
        f"| `P2-1` Pairwise alias accuracy (`pulse_probe`) | `{alias_correct}/{alias_total}` (`{alias_acc:.4f}`) | `{'PASS' if verdicts['P2-1'] else 'FAIL'}` |",
        f"| `P2-2` Stable lease false admissions / lost capabilities / pipe executions | `{stable_false_adm}` / `{stable_lost_cap}` / `{stable_exec_ok}/{stable_exec_total}` | `{'PASS' if verdicts['P2-2'] else 'FAIL'}` |",
        f"| `P2-3` Broken lease post-probe rewire failures | `{broken_exec_fail}/{broken_exec_total}` (`{broken_rate:.4f}`) | `{'PASS' if verdicts['P2-3'] else 'FAIL'}` |",
        f"| `P2-4` Naive no-alias false admissions | `{naive_false_adm}/{menu_total}` | `{'PASS' if verdicts['P2-4'] else 'FAIL'}` |",
        f"| `P2-5` Seeds unlocking new 3-job joint capability under co-evolution | `{unlocked_seeds}/{N_SEEDS}` | `{'PASS' if verdicts['P2-5'] else 'FAIL'}` |",
        "",
    ])
    RES_MD_PATH.write_text(md, encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("predict")
    ev = sub.add_parser("evaluate")
    ev.add_argument("--prediction-sha", required=True)
    args = parser.parse_args()
    if args.cmd == "predict":
        cmd_predict()
    elif args.cmd == "evaluate":
        print(json.dumps(cmd_evaluate(args.prediction_sha), indent=2))


if __name__ == "__main__":
    main()
