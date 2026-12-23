"""Fast dev unit tests for Frontier 2: Zero-Shared-Dictionary Multi-Tribe Cut Alignment.

Zero bare `assert` statements (safe under `python3 -B -O`).
Verifies:
  1. Zero dictionary leakage: arbitrarily relabeling Tribe B's internal/surface symbol IDs
     leaves ALL dynamics and exact Fraction metrics bit-for-bit invariant.
  2. Automorphism invariance: relabeling Tribe B's feature ordering and private state IDs
     preserves alignment up to automorphism and zero-shot transfer identically.
  3. Exact separation across all 4 conditions on small dev seeds.
"""

from __future__ import annotations

from fractions import Fraction
import random
import unittest

from frontier2_tribal_alignment import (
    build_l_shape_and_holdout,
    make_tribe_encoding,
    relabel_tribe_encoding,
    run_adversarial_zero_sum,
    run_cooperative_contact_write_isolated,
    run_isolated_single_tribe_niche,
    run_scrambled_coupled_world,
    score_all_conditions,
)


class TestFrontier2TribalAlignment(unittest.TestCase):
    def test_zero_dictionary_leakage_relabel_tribe_b_exact_invariance(self) -> None:
        """Arbitrarily relabeling ALL of Tribe B's symbol IDs & coordinate order is bit-for-bit invariant."""
        seed = 42
        k1, k2 = 4, 4
        rng = random.Random(seed)
        enc_a = make_tribe_encoding(rng, k1, k2, "A", symbol_offset=10)
        enc_b = make_tribe_encoding(rng, k1, k2, "B", symbol_offset=500)

        # Build an arbitrary injective symbol relabeling (reversing types & scrambling strings).
        tag_rng = random.Random(1337)
        cache = {}

        def wild_relabel(sym: object) -> object:
            if sym not in cache:
                cache[sym] = f"relabeled_{tag_rng.randrange(10**9)}_{len(cache)}"
            return cache[sym]

        enc_b_relabeled = relabel_tribe_encoding(
            enc_b, wild_relabel, feature_perm=(2, 0, 1)
        )

        base = run_cooperative_contact_write_isolated(
            seed=seed, k1=k1, k2=k2, enc_a=enc_a, enc_b=enc_b
        )
        alt = run_cooperative_contact_write_isolated(
            seed=seed, k1=k1, k2=k2, enc_a=enc_a, enc_b=enc_b_relabeled
        )
        self.assertEqual(base, alt)

        # Also check scrambled-world invariance under relabeling Tribe B.
        scram_base = run_scrambled_coupled_world(
            seed=seed, k1=k1, k2=k2, enc_a=enc_a, enc_b=enc_b
        )
        scram_alt = run_scrambled_coupled_world(
            seed=seed, k1=k1, k2=k2, enc_a=enc_a, enc_b=enc_b_relabeled
        )
        self.assertEqual(scram_base, scram_alt)

    def test_automorphism_invariance_both_tribes(self) -> None:
        """Relabeling both Tribe A and Tribe B internal symbol IDs leaves all scores identical."""
        k1, k2 = 3, 4
        rng = random.Random(7)
        enc_a = make_tribe_encoding(rng, k1, k2, "A", symbol_offset=0)
        enc_b = make_tribe_encoding(rng, k1, k2, "B", symbol_offset=100)

        enc_a2 = relabel_tribe_encoding(enc_a, lambda s: ("Z_A", s))
        enc_b2 = relabel_tribe_encoding(enc_b, lambda s: ("Z_B", s))

        r1 = run_cooperative_contact_write_isolated(
            seed=7, k1=k1, k2=k2, enc_a=enc_a, enc_b=enc_b
        )
        r2 = run_cooperative_contact_write_isolated(
            seed=7, k1=k1, k2=k2, enc_a=enc_a2, enc_b=enc_b2
        )
        self.assertEqual(r1, r2)

    def test_l_shape_probe_count_exact(self) -> None:
        for k1, k2 in ((2, 2), (3, 4), (4, 5)):
            probes, holdout = build_l_shape_and_holdout(k1, k2, anchor=(0, 0))
            self.assertEqual(len(probes), k1 + k2 - 1)
            self.assertEqual(len(probes) + len(holdout), k1 * k2)
            self.assertLess(len(probes), k1 * k2)

    def test_cooperative_contact_achieves_zero_shot_transfer_and_strips_accidental(self) -> None:
        res = run_cooperative_contact_write_isolated(seed=11, k1=4, k2=4)
        self.assertTrue(res["accidental_before_contact"])
        self.assertFalse(res["accidental_feature_retained"])
        self.assertEqual(res["zero_shot_transfer_acc"], Fraction(1, 1))
        self.assertEqual(res["zero_shot_comm_acc"], Fraction(1, 1))
        self.assertEqual(res["alignment_up_to_auto"], Fraction(1, 1))
        self.assertEqual(res["holistic_zero_shot_acc"], Fraction(0, 1))
        self.assertLess(res["random_code_zero_shot_acc"], Fraction(1, 2))
        self.assertEqual(res["probe_count"], 7)
        self.assertEqual(res["full_table_size"], 16)

    def test_cooperative_contact_even_probe_count_grid(self) -> None:
        """Even probe_count (3x4 -> 6 L-shaped probes) must still align 100% on both tribes."""
        res = run_cooperative_contact_write_isolated(seed=11, k1=3, k2=4)
        self.assertEqual(res["probe_count"], 6)
        self.assertTrue(res["accidental_before_contact"])
        self.assertFalse(res["accidental_feature_retained"])
        self.assertEqual(res["zero_shot_transfer_acc"], Fraction(1, 1))
        self.assertEqual(res["zero_shot_comm_acc"], Fraction(1, 1))
        self.assertEqual(res["alignment_up_to_auto"], Fraction(1, 1))

    def test_isolated_niche_retains_accidental_and_fails_out_of_niche(self) -> None:
        res = run_isolated_single_tribe_niche(seed=11, k1=4, k2=4)
        self.assertTrue(res["accidental_feature_retained"])
        self.assertEqual(res["in_niche_transfer_acc"], Fraction(1, 1))
        self.assertEqual(res["zero_shot_transfer_acc"], Fraction(0, 1))

    def test_scrambled_world_blocks_factored_discovery(self) -> None:
        res = run_scrambled_coupled_world(seed=11, k1=4, k2=4)
        self.assertFalse(res["factored_cut_exists"])
        self.assertGreater(res["collision_count"], 0)
        self.assertEqual(res["zero_shot_transfer_acc"], Fraction(0, 1))
        self.assertEqual(res["alignment_up_to_auto"], Fraction(0, 1))

    def test_adversarial_zero_sum_collapses_alignment(self) -> None:
        res = run_adversarial_zero_sum(seed=11, k1=4, k2=4, rounds=120)
        self.assertEqual(res["sender_total_payoff"] + res["receiver_total_payoff"], Fraction(1, 1))
        self.assertEqual(res["distinct_tokens_emitted"], 1)
        self.assertEqual(res["alignment_up_to_auto"], Fraction(1, 4))
        self.assertLess(res["eval_decode_acc"], Fraction(1, 2))

    def test_score_all_conditions_deterministic(self) -> None:
        a = score_all_conditions(seeds=(3, 5), k1=3, k2=3)
        b = score_all_conditions(seeds=(3, 5), k1=3, k2=3)
        self.assertEqual(a, b)
        self.assertEqual(
            set(a.keys()),
            {
                "cooperative_contact_write_isolated",
                "isolated_single_tribe_niche",
                "scrambled_coupled_world",
                "adversarial_zero_sum",
            },
        )


if __name__ == "__main__":
    unittest.main()
