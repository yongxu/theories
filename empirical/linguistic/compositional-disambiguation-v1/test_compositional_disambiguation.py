"""Focused unit & synthetic-world control tests for compositional-disambiguation-v1.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``.
Validates:
  1. Exact integer quantization bit-for-bit equality with ``fractions.Fraction``.
  2. Exact ``ListenerLoss`` Brier 3-part conservation, ``cannotTellApart`` twin worlds,
     and ``retellingAdds`` on 3-stage coarsening chains.
  3. Synthetic positive control (W_slot-driven world -> H1, H2, H3a, H4 PASS).
  4. Synthetic null control (context-independent world -> H1, H2 DEFEATED).
  5. Synthetic particle-confound control (particle-only world -> H3a DEFEATED).
  6. FREEZE-SPEC.json verification & RESULTS.json verdict recomputation (when present).
"""
from __future__ import annotations

import json
import random
import sys
import unittest
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import freeze as frz
import model as mod
import run as runner


def _make_synthetic_world(mode: str, seed: int = 12345) -> dict:
    """Build a synthetic classical-like dataset with known ground truth.

    Modes:
      - 'slot_signal': true AB/BA depends strongly on ordered (W_slot(l), W_slot(r))
      - 'null': true AB/BA is independent of (l, r)
      - 'particle_confound': true AB/BA depends ONLY on whether l/r is a particle
    """
    rng = random.Random(seed)
    slots = [f"slot_{i:02d}" for i in range(12)]
    fams = [f"fam_{i}" for i in range(7)]
    # 120 synthetic A_slot chars (10 per slot) + 30 rest chars
    a_chars = [chr(0x4E00 + i) for i in range(120)]
    rest_chars = [chr(0x4E00 + 120 + i) for i in range(30)]
    all_chars = a_chars + rest_chars

    w_slot = {c: slots[i % 12] for i, c in enumerate(a_chars)}
    w_fam = {c: fams[i % 7] for i, c in enumerate(a_chars)}
    # Particles = all chars in slot_00 and slot_01 (20 particles)
    particles = frozenset(c for c in a_chars if w_slot[c] in ("slot_00", "slot_01"))

    pairs = [(chr(0x5000 + 2 * k), chr(0x5000 + 2 * k + 1)) for k in range(16)]
    pair_bias = {pk: 0.45 + 0.1 * (i % 2) for i, pk in enumerate(pairs)}

    # Deterministic slot-pair preference table (asymmetric: (sL, sR) != (sR, sL)!)
    slot_idx = {s: idx for idx, s in enumerate(slots)}
    slot_pref: dict[tuple[tuple[str, str], str, str], float] = {}
    for p_idx, pk in enumerate(pairs):
        for s1 in slots + ["rest", "^"]:
            for s2 in slots + ["rest", "$"]:
                if mode == "null":
                    slot_pref[(pk, s1, s2)] = pair_bias[pk]
                elif mode == "particle_confound":
                    p1 = s1 in ("slot_00", "slot_01")
                    p2 = s2 in ("slot_00", "slot_01")
                    if p1 and not p2:
                        slot_pref[(pk, s1, s2)] = 0.88
                    elif p2 and not p1:
                        slot_pref[(pk, s1, s2)] = 0.12
                    else:
                        slot_pref[(pk, s1, s2)] = pair_bias[pk]
                elif mode == "slot_signal":
                    # Strictly asymmetric directional slot effect:
                    # left-side slots 0..5 push toward AB (+), right-side slots 0..5 push toward BA (-)
                    score = 0
                    if s1 == "^":
                        score += 2
                    elif s1 in slot_idx:
                        score += 1 if ((slot_idx[s1] + p_idx) % 12) < 6 else -1
                    if s2 == "$":
                        score -= 2
                    elif s2 in slot_idx:
                        score += -1 if ((slot_idx[s2] + p_idx) % 12) < 6 else 1
                    if score >= 2:
                        prob = 0.94
                    elif score == 1:
                        prob = 0.78
                    elif score == -1:
                        prob = 0.22
                    elif score <= -2:
                        prob = 0.06
                    else:
                        prob = pair_bias[pk]
                    slot_pref[(pk, s1, s2)] = prob
                else:
                    raise ValueError(mode)

    # Zipf-like weights over characters so top lexical items repeat realistically
    # while tail lexical items remain unseen in bilateral frames
    char_weights = [1.0 / (1 + (i // 12)) for i in range(len(a_chars))] + [0.15] * len(rest_chars)

    def gen_split(n: int, boundary_rate: float = 0.25) -> list[mod.Instance]:
        out: list[mod.Instance] = []
        for _ in range(n):
            pk = rng.choice(pairs)
            l = "^" if rng.random() < boundary_rate else rng.choices(all_chars, weights=char_weights, k=1)[0]
            r = "$" if rng.random() < boundary_rate else rng.choices(all_chars, weights=char_weights, k=1)[0]
            sl = "^" if l == "^" else w_slot.get(l, "rest")
            sr = "$" if r == "$" else w_slot.get(r, "rest")
            p = slot_pref[(pk, sl, sr)]
            z = 1 if rng.random() < p else 0
            out.append((pk, z, l, r))
        return out

    train = gen_split(8000)
    tune = gen_split(1200)
    h1 = gen_split(1500)
    h2 = gen_split(1500)
    h3 = gen_split(1000)

    # Synthetic bigram counts for L_12 learning (reflecting slot co-occurrence only in slot_signal)
    char_counts: Counter[str] = Counter()
    bg_counts: Counter[tuple[str, str]] = Counter()
    for pk, z, l, r in train:
        a, b = (pk[0], pk[1]) if z == 1 else (pk[1], pk[0])
        if l != "^":
            char_counts[l] += 1
            bg_counts[(l, a)] += 1
        if r != "$":
            char_counts[r] += 1
            bg_counts[(b, r)] += 1
    for c in a_chars:
        char_counts[c] += 1

    return {
        "particles": particles,
        "atlas": {
            "a_slot": a_chars,
            "w_slot": w_slot,
            "w_fam": w_fam,
            "chosen_entry": {c: c for c in a_chars},
            "collisions": {},
        },
        "selected_pairs": {pk: (100, 100) for pk in pairs},
        "train_char_counts": char_counts,
        "train_bigram_counts": bg_counts,
        "train_seen_frames": frozenset((pk, l, r) for pk, _, l, r in train),
        "splits": {"TRAIN": train, "TUNE": tune, "H1": h1, "H2": h2, "H3": h3},
    }


class TestExactArithmeticAndListenerLoss(unittest.TestCase):
    def test_quantize_ratio_matches_fraction_round(self) -> None:
        rng = random.Random(42)
        # Test exact half-even edge cases + random ratios
        cases = [(0, 1), (1, 1), (1, 2), (1, 20000), (3, 20000), (5, 20000), (19999, 20000)]
        for _ in range(500):
            den = rng.randint(1, 50000)
            num = rng.randint(0, den)
            cases.append((num, den))
        for num, den in cases:
            got = mod.quantize_ratio_int(num, den, mod.Q_DENOM)
            expected = round(Fraction(num, den) * mod.Q_DENOM)
            expected = max(1, min(mod.Q_DENOM - 1, expected))
            self.assertEqual(got, expected, f"Mismatch for {num}/{den}")

    def test_listener_loss_conservation_and_cannot_tell_apart(self) -> None:
        # Twin worlds from ListenerLoss.cannotTellApart:
        # World 1 (undecided): x in {0,1} both have P(Z=1|x) = 1/2 -> undecided = 1/4, gap = 0
        # World 2 (settled):   x=0 has Z=0, x=1 has Z=1; coarse Y=() merges them -> undecided = 0, gap = 1/4
        pk = ("a", "b")
        w_undecided: list[mod.Instance] = [
            (pk, 0, "0", "r"), (pk, 1, "0", "r"),
            (pk, 0, "1", "r"), (pk, 1, "1", "r"),
        ]
        w_settled: list[mod.Instance] = [
            (pk, 0, "0", "r"), (pk, 0, "0", "r"),
            (pk, 1, "1", "r"), (pk, 1, "1", "r"),
        ]
        coarse_y = lambda inst: inst[0]
        # Imperfect listener predicts 0.6000 (m=6000) -> misread = (0.5 - 0.6)^2 = 1/100
        preds = [6000] * 4
        d1 = mod.decompose_listener_loss(w_undecided, coarse_y, preds)
        d2 = mod.decompose_listener_loss(w_settled, coarse_y, preds)

        self.assertEqual(d1["conservation_residual"], Fraction(0, 1))
        self.assertEqual(d2["conservation_residual"], Fraction(0, 1))
        self.assertEqual(d1["undecided"], Fraction(1, 4))
        self.assertEqual(d1["gap"], Fraction(0, 1))
        self.assertEqual(d2["undecided"], Fraction(0, 1))
        self.assertEqual(d2["gap"], Fraction(1, 4))
        # Exact same record sum (sameRecordSameSum) and same loss!
        self.assertEqual(d1["record_sum"], d2["record_sum"])
        self.assertEqual(d1["loss"], d2["loss"])
        self.assertEqual(d1["misread"], Fraction(1, 100))
        self.assertEqual(d2["misread"], Fraction(1, 100))

    def test_retelling_adds_exact_zero_residual(self) -> None:
        pk = ("a", "b")
        insts: list[mod.Instance] = [
            (pk, 1, "x1", "y1"), (pk, 1, "x1", "y1"), (pk, 0, "x1", "y1"),
            (pk, 0, "x1", "y2"), (pk, 0, "x1", "y2"),
            (pk, 1, "x2", "y1"), (pk, 0, "x2", "y2"), (pk, 1, "x2", "y2"),
        ]
        ret = mod.verify_retelling_adds(
            insts,
            y_fn=lambda inst: (inst[0], inst[2]),
            v_fn=lambda inst: inst[0],
        )
        self.assertTrue(ret["exact_zero"])
        self.assertEqual(ret["residual"], Fraction(0, 1))
        self.assertGreater(ret["gap_x_to_v"], Fraction(0, 1))

    def test_unordered_invariance_and_fast_grouped_exact_match(self) -> None:
        pk = ("a", "b")
        train: list[mod.Instance] = [
            (pk, 1, "x", "y"), (pk, 1, "x", "z"), (pk, 0, "y", "x"), (pk, 0, "z", "y"),
        ] * 5
        eval_i: list[mod.Instance] = [(pk, 1, "x", "y"), (pk, 0, "y", "x"), (pk, 1, "w", "x")]
        prior = mod.PairPrior(train)
        ust = mod.UnorderedBilateralStats(train)
        upreds = mod.predict_unordered_bilateral(eval_i, prior, ust, 5, 10)
        # (x, y) and (y, x) MUST receive identical predictions under B_unordered
        self.assertEqual(upreds[0], upreds[1])

        bst = mod.BilateralStats(train, mod.identity_mapper)
        bpreds = mod.predict_bilateral(eval_i, prior, bst, 5, 10)
        brier_direct = mod.score_predictions(eval_i, bpreds)["brier"]
        brier_fast = mod.fast_score_grouped_bilateral(eval_i, prior, bst, 5, 10)
        self.assertEqual(brier_direct, brier_fast)


class TestSyntheticControls(unittest.TestCase):
    def test_positive_control_slot_signal(self) -> None:
        world = _make_synthetic_world("slot_signal", seed=101)
        out = runner.run_experiment(world, deals_count=39)
        ev = out["evaluation"]
        self.assertEqual(ev["verdicts"]["H1"], "PASS", f"Expected H1 PASS: {ev['checks']['H1']}")
        self.assertEqual(ev["verdicts"]["H4a"], "PASS")
        # W_slot should rank #1 and beat P_func_A on both H1 and H2
        for role in ("H1", "H2"):
            self.assertEqual(out["permutation_W_slot_INT"][role]["rank"], 1)
            self.assertTrue(ev["checks"]["H3"][role]["H3a_beats_PfuncA_ge_1pct"])
            self.assertTrue(ev["checks"]["H4b"][role])

    def test_null_control_defeats_h1_and_h2(self) -> None:
        world = _make_synthetic_world("null", seed=202)
        out = runner.run_experiment(world, deals_count=39)
        ev = out["evaluation"]
        self.assertEqual(ev["verdicts"]["H1"], "DEFEATED")
        self.assertEqual(ev["verdicts"]["H2"], "DEFEATED")
        self.assertEqual(ev["verdicts"]["H4a"], "PASS")

    def test_particle_confound_caught_by_h3a(self) -> None:
        world = _make_synthetic_world("particle_confound", seed=303)
        out = runner.run_experiment(world, deals_count=39)
        ev = out["evaluation"]
        # Particle-only world must NOT pass H3a (W_slot cannot beat P_func_A by >=1%)
        self.assertEqual(ev["verdicts"]["H3a"], "DEFEATED", f"Confound leaked: {ev['checks']['H3']}")
        self.assertEqual(ev["verdicts"]["H4a"], "PASS")


class TestFreezeAndResultsIntegrity(unittest.TestCase):
    def test_freeze_spec_hashes_when_present(self) -> None:
        if not frz.FREEZE_PATH.exists():
            self.skipTest("FREEZE-SPEC.json not yet created")
        spec = frz.verify_freeze()
        self.assertEqual(spec["experiment_id"], "compositional-disambiguation-v1")

    def test_recompute_verdicts_from_results_json_when_present(self) -> None:
        if not runner.RESULTS_PATH.exists():
            self.skipTest("RESULTS.json not yet scored")
        import build_dataset as bd
        payload = json.loads(runner.RESULTS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(
            payload["freeze_spec_sha256"],
            bd.sha256_file(frz.FREEZE_PATH),
            "RESULTS.json freeze_spec_sha256 does not match FREEZE-SPEC.json",
        )
        res = payload["results"]

        def load_scores(tbl: dict) -> dict:
            out = {}
            for r, arms in tbl.items():
                out[r] = {}
                for arm, m in arms.items():
                    out[r][arm] = {
                        "brier": Fraction(m["brier"]["num"], m["brier"]["den"]),
                        "acc": Fraction(m["acc"]["num"], m["acc"]["den"]),
                    }
            return out

        perm = {}
        for r, p in res["permutation_W_slot_INT"].items():
            perm[r] = {
                "p_value": Fraction(p["p_value"]["num"], p["p_value"]["den"]),
                "median_brier": Fraction(p["median_brier"]["num"], p["median_brier"]["den"]),
            }

        decomp_ok = all(
            d["conservation_residual"]["num"] == 0
            and d["record_sum_residual"]["num"] == 0
            and d["misread_nonneg"]
            for arms in res["listener_loss_ALL"].values()
            for d in arms.values()
        )
        retelling_ok = all(
            r["exact_zero"] and r["residual"]["num"] == 0
            for chains in res["retelling_adds_ALL"].values()
            for r in chains.values()
        )
        recomputed = runner.evaluate_gates(
            load_scores(res["scores"]["ALL"]),
            load_scores(res["scores"]["INT"]),
            load_scores(res["scores"]["INT_UNSEEN"]),
            perm,
            decomp_ok,
            retelling_ok,
        )
        self.assertEqual(recomputed["overall"], res["evaluation"]["overall"])
        self.assertEqual(recomputed["verdicts"], res["evaluation"]["verdicts"])


if __name__ == "__main__":
    unittest.main()
