"""Pre-registered blind tests for WenLi Horizon-2 L3 (`验 -> 名` empirical growth & counterexample splits)."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import tempfile
import unittest

from daoli.semantic_compiler import wenli_growth, wenli_kernel


class WenLiGrowthBlindTests(unittest.TestCase):
    def test_zero_prepopulated_cyc_bag_on_empty_log(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            log_path = Path(tmp) / "empty_feedback.jsonl"
            log_path.write_text("", encoding="utf-8")
            rep = wenli_growth.grow_candidates_from_jsonl(log_path)
            self.assertEqual(rep.total_records_read, 0)
            self.assertEqual(rep.unmapped_edge_records, 0)
            self.assertEqual(rep.candidates, ())
            self.assertEqual(rep.prepopulated_cyc_entries, 0)
            self.assertFalse(rep.mutates_s1)
            self.assertTrue(rep.outside_dcert)
            self.assertEqual(rep.overall_certification, "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_cell_and_market_growth_from_synthetic_open_mirror_logs(self) -> None:
        """Pre-registered blind test: `细胞` & `市场` grow ONLY from recurring feedback logs."""
        entries = [
            {
                "timestamp": "2026-12-09T01:00:00Z",
                "mode": "deep",
                "user_kept_on": True,
                "unmapped_edge": json.dumps(
                    {
                        "node_name": "细胞",
                        "target": "生命",
                        "horizon_scope": "境:正常渗透压代谢窗",
                        "predicate": "atp_flux_maintains_membrane",
                    },
                    ensure_ascii=False,
                ),
                "note": "cell homeostasis observed",
            },
            {
                "timestamp": "2026-12-10T02:00:00Z",
                "mode": "deep",
                "user_kept_on": True,
                "unmapped_edge": json.dumps(
                    {
                        "node_name": "细胞",
                        "target": "生命",
                        "horizon_scope": "境:正常渗透压代谢窗",
                        "predicate": "atp_flux_maintains_membrane",
                    },
                    ensure_ascii=False,
                ),
                "note": "second independent day",
            },
            {
                "timestamp": "2026-12-09T03:00:00Z",
                "mode": "compact",
                "user_kept_on": True,
                "unmapped_edge": "市场 -> 开放耗散器 @ 境:流动性充裕平稳期",
                "note": "market liquidity normal",
            },
            {
                "timestamp": "2026-12-11T04:00:00Z",
                "mode": "compact",
                "user_kept_on": True,
                "unmapped_edge": "市场 -> 开放耗散器 @ 境:流动性充裕平稳期",
                "note": "recurring market observation",
            },
            {
                "timestamp": "2026-12-11T05:00:00Z",
                "mode": "compact",
                "user_kept_on": True,
                "unmapped_edge": "一次性孤例 -> 未定 @ 境:偶发",
                "note": "singleton filtered by min_occurrences=2",
            },
        ]
        with tempfile.TemporaryDirectory() as tmp:
            log_path = Path(tmp) / "feedback.jsonl"
            log_path.write_text(
                "\n".join(json.dumps(e, ensure_ascii=False) for e in entries) + "\n",
                encoding="utf-8",
            )
            rep = wenli_growth.grow_candidates_from_jsonl(log_path, min_occurrences=2, strict=True)
            self.assertEqual(rep.total_records_read, 5)
            self.assertEqual(rep.unmapped_edge_records, 5)
            self.assertEqual(len(rep.candidates), 2)
            self.assertEqual(rep.rejected_records, ())

            by_name = {c.node_name: c for c in rep.candidates}
            self.assertEqual(set(by_name.keys()), {"细胞", "市场"})

            for name in ("细胞", "市场"):
                c = by_name[name]
                self.assertEqual(c.tier, 3)
                self.assertEqual(c.edge_kind, "CalibratedEdge")
                self.assertEqual(c.stratum, "S2")
                self.assertEqual(c.mode_base, "yan")
                self.assertEqual(c.horizon_guard["kind"], "LueV")
                self.assertEqual(len(c.provenance_sha256), 64)
                self.assertTrue(c.outside_dcert)
                self.assertFalse(c.mutates_s1)
                self.assertEqual(c.lean_anchors, ())
                self.assertEqual(c.observation_count, 2)
                self.assertEqual(c.distinct_days, 2)
                self.assertEqual(c.overall_certification, "NEVER_CERTIFIED_BY_FINITE_LOGS")
                # Must construct a valid wenli_kernel.CalibratedEdge
                cal = c.to_calibrated_edge()
                self.assertIsInstance(cal, wenli_kernel.CalibratedEdge)
                self.assertTrue(cal.outside_dcert)

    def test_penguin_and_market_regime_shift_counterexample_splits(self) -> None:
        """Pre-registered blind test: `企鹅` & market regime-shift split S2 with 0 S1 breakage & full ledger."""
        tree = wenli_kernel.load_naming_tree()
        s1_before = dict(tree.struct_nodes)

        # 1. Penguin (`企鹅`) counterexample splitting `鸟 -> 飞`
        bird_rep = wenli_growth.grow_candidates_from_records(
            [
                {
                    "timestamp": "2026-12-09T01:00:00Z",
                    "unmapped_edge": json.dumps(
                        {
                            "node_name": "鸟",
                            "target": "飞",
                            "horizon_scope": "境:日常陆空观察窗",
                            "predicate": "default_avian_flight",
                        },
                        ensure_ascii=False,
                    ),
                }
            ],
            strict=True,
        )
        bird_patch = bird_rep.candidates[0]
        split_bird = wenli_growth.apply_counterexample_split(
            bird_patch,
            counterexample_id="cx:penguin-001",
            entity="企鹅",
            counterexample_horizon="境:南极海域泳鸟",
            failure_reason="penguin_is_bird_without_flight",
            sub_horizons=[
                {
                    "node_name": "飞鸟",
                    "target": "飞",
                    "horizon_scope": "境:能飞翼鸟窗",
                    "predicate": "volant_bird_flight",
                },
                {
                    "node_name": "泳鸟",
                    "target": "生命",
                    "horizon_scope": "境:南极海域泳鸟",
                    "predicate": "flightless_aquatic_bird",
                    "covers_counterexample": True,
                },
            ],
            naming_tree=tree,
        )
        self.assertEqual(split_bird.trigger, "shift_reopens_que")
        self.assertEqual(split_bird.reopened_verdict, "QueV")
        self.assertEqual(split_bird.status, "reopened_que_then_split")
        self.assertFalse(split_bird.mutates_s1)
        self.assertTrue(split_bird.s1_intact)
        self.assertTrue(split_bird.outside_dcert)
        self.assertEqual(len(split_bird.specialized_patches), 2)
        self.assertEqual(len(split_bird.failure_ledger), 1)
        self.assertEqual(split_bird.failure_ledger[0].counterexample_id, "cx:penguin-001")
        self.assertEqual(split_bird.failure_ledger[0].entity, "企鹅")
        self.assertEqual(dict(tree.struct_nodes), s1_before)

        # Verify volant patch invalidates under penguin horizon, while aquatic patch covers it
        volant = next(p for p in split_bird.specialized_patches if p.node_name == "飞鸟")
        aquatic = next(p for p in split_bird.specialized_patches if p.node_name == "泳鸟")
        self.assertIn("境:南极海域泳鸟", volant.horizon_guard["invalidated_by_horizons"])
        self.assertNotIn("境:南极海域泳鸟", aquatic.horizon_guard["invalidated_by_horizons"])
        self.assertEqual(volant.refines_edge, bird_patch.edge_id)
        self.assertEqual(aquatic.refines_edge, bird_patch.edge_id)

        # 2. Market regime-shift counterexample retaining prior failure ledger entries
        mkt_rep = wenli_growth.grow_candidates_from_records(
            [
                {
                    "timestamp": "2026-12-09T02:00:00Z",
                    "unmapped_edge": "市场 -> 流动性平滑 @ 境:低波动牛市",
                }
            ],
            strict=True,
        )
        mkt_patch = mkt_rep.candidates[0]
        split_mkt = wenli_growth.apply_counterexample_split(
            mkt_patch,
            counterexample_id="cx:market-liquidity-freeze-2026",
            entity="市场",
            counterexample_horizon="境:流动性枯竭踩踏期",
            failure_reason="orderbook_depth_collapsed_under_regime_shift",
            sub_horizons=[
                {
                    "node_name": "平稳市场",
                    "target": "流动性平滑",
                    "horizon_scope": "境:低波动牛市",
                    "predicate": "normal_depth_regime",
                },
                {
                    "node_name": "危机踩踏市场",
                    "target": "非稳态耗散",
                    "horizon_scope": "境:流动性枯竭踩踏期",
                    "predicate": "liquidity_freeze_regime",
                    "covers_counterexample": True,
                },
            ],
            prior_ledger=split_bird.failure_ledger,
            naming_tree=tree,
        )
        # Failure ledger is strictly append-only (retains prior penguin failure + new market failure)
        self.assertEqual(len(split_mkt.failure_ledger), 2)
        self.assertEqual(
            [e.counterexample_id for e in split_mkt.failure_ledger],
            ["cx:penguin-001", "cx:market-liquidity-freeze-2026"],
        )
        self.assertTrue(split_mkt.s1_intact)

    def test_hard_negative_guards_s1_fw2_fw1_outside_dcert_and_floats(self) -> None:
        # 1. E_S1_IMMUTABLE
        for bad_s1 in (
            {"node_name": "细胞", "target": "生命", "mutate_s1": True},
            {"node_name": "细胞", "target": "生命", "requested_stratum": "S1"},
            {"node_name": "细胞", "target": "生命", "edge_kind": "StructEdge"},
        ):
            with self.assertRaises(wenli_growth.S1ImmutableError) as ctx:
                wenli_growth.grow_candidates_from_records([{"unmapped_edge": bad_s1}], strict=True)
            self.assertEqual(ctx.exception.code, "E_S1_IMMUTABLE")

        # 2. E_FW2_BLOCK (S3, U, non-empty lean_anchors)
        for bad_fw2 in (
            {"node_name": "市场", "target": "善", "requested_stratum": "S3"},
            {"node_name": "市场", "target": "俗解", "requested_stratum": "U"},
            {"node_name": "市场", "target": "生命", "mode_base": "yuan"},
            {"node_name": "市场", "target": "生命", "lean_anchors": ["WenLi.Laws.fake"]},
        ):
            with self.assertRaises(wenli_growth.Firewall2GrowthError) as ctx:
                wenli_growth.grow_candidates_from_records([{"unmapped_edge": bad_fw2}], strict=True)
            self.assertEqual(ctx.exception.code, "E_FW2_BLOCK")

        # 3. NEVER_CERTIFIED_BY_FINITE_LOGS
        for bad_fw1 in (
            {"node_name": "细胞", "target": "生命", "certify_eternal": True},
            {"node_name": "细胞", "target": "生命", "overall_certification": "CERTIFIED_ETERNALLY_SAFE"},
        ):
            with self.assertRaises(wenli_growth.FiniteLogCertificationError) as ctx:
                wenli_growth.grow_candidates_from_records([{"unmapped_edge": bad_fw1}], strict=True)
            self.assertEqual(ctx.exception.code, "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # 4. outside_dcert == False rejected
        with self.assertRaises(wenli_growth.WenLiGrowthError) as ctx_dc:
            wenli_growth.grow_candidates_from_records(
                [{"unmapped_edge": {"node_name": "细胞", "target": "生命", "outside_dcert": False}}],
                strict=True,
            )
        self.assertEqual(ctx_dc.exception.code, "E_OUTSIDE_DCERT_REQUIRED")

        # 5. Non-strict mode quarantines bad records while keeping valid S2 records
        mixed = wenli_growth.grow_candidates_from_records(
            [
                {"unmapped_edge": {"node_name": "细胞", "target": "生命", "mutate_s1": True}},
                {"unmapped_edge": {"node_name": "市场", "target": "善", "requested_stratum": "S3"}},
                {"unmapped_edge": {"node_name": "细胞", "target": "生命", "certify_eternal": True}},
                {"unmapped_edge": "细胞 -> 生命 @ 境:稳态代谢"},
            ],
            strict=False,
        )
        self.assertEqual(len(mixed.candidates), 1)
        self.assertEqual(mixed.candidates[0].node_name, "细胞")
        self.assertEqual(
            [r["error_code"] for r in mixed.rejected_records],
            ["E_S1_IMMUTABLE", "E_FW2_BLOCK", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )

        # 6. Float literal rejected in JSONL
        with self.assertRaises(wenli_kernel.WenLiKernelError):
            wenli_growth.grow_candidates_from_records(
                ['{"unmapped_edge": "细胞 -> 生命", "confidence": 0.95}'],
                strict=True,
            )

    def test_module_hygiene_no_assert_no_float_no_local_home_leaks(self) -> None:
        src_path = Path(wenli_growth.__file__).resolve()
        src = src_path.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", src)
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertFalse(isinstance(node, ast.Assert), "Bare assert forbidden under -B -O")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"Float literal forbidden in wenli_growth.py: {node.value!r}")


if __name__ == "__main__":
    unittest.main()
