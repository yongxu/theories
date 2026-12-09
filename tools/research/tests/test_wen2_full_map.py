#!/usr/bin/env python3
"""-B -O-safe unit & negative-control tests for M5.0 `DAOLI-WEN-FULL-MAP`."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import tempfile
import unittest

from tools.research import validate_wen2_full_map as vwm

WORKTREE_ROOT = Path(__file__).resolve().parents[3]

MINIMAL_VALID_WEN = """-- Minimal valid M5.0 .wen fixture
序 ;
-- 卷零
[理×构] 归图 Farkas {
  cluster := 合 ; grade := G2 ; tier := Init_0ax ; taint := S1 ;
  path := PathA_Expansion ;
  def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;
  anchors := ["Becoming.Kernel.Modal.Gfp"] ;
} ;

[公×影] 归图 Sunyata {
  native := ["Śūnyatā", "空性"] ;
  cluster := 界 ; grade := G3 ; tier := U ; taint := U ;
  path := PathB_DomainStub ;
  axioms_added := ["AntiReificationNonSealing"] ;
  countermodel := "ClosedFiniteStaticEssenceDict" ;
  failure_boundary := "不可压平" ;
  host_lean_only := false ;
  anchors := [] ;
} ;

[公×影] 归图 Dharma {
  native := ["Dharma", "धर्म", "法"] ;
  cluster := 界 ; grade := G5 ; tier := U ; taint := U ;
  path := PathB_DomainStub ;
  axioms_added := ["DualFaceFW2Split_LawVsDuty"] ;
  countermodel := "UnsplitNormativePositiveConflation" ;
  failure_boundary := "FW2 拆流" ;
  host_lean_only := false ;
  anchors := [] ;
} ;

-- 卷一（L0）
[理×本] 型 三域 : Type 曰 | 理 : 三域 | 用@域二 : 三域 | 向 : 三域 ;
[理×本] 型 三角色 : Type 曰 | 本 : 三角色 | 影 : 三角色 | 构 : 三角色 ;
[理×本] 型 依赖层 : Type 曰 | 素核 : 依赖层 | 算核 : 依赖层 | 试界 : 依赖层 | 空动 : 依赖层 ;
[理×本] 型 三值 : Type 曰 | 真 : 三值 | 假 : 三值 | 未 : 三值 ;
[理×本] 构 一脉流 (α : Type) 曰 | 际 : α → α → 命 ;
[理×本] 律 闭之及 : 命 := 真 ;
[理×本] 律 界盲无全证 : 命 := 真 ;
[理×本] 律 验不推常 : 命 := 真 ;
[理×本] 律 律不推义 : 命 := 真 ;
[向×本] 愿 生生之向 := "万物相异而相成。" ;
[公×影] 读 道可道之读 := "零命中记依然未知（unmapped_yet），绝非死字。" ;

-- 卷二（L1）
称[1] 文之五簇与正交代数 曰 {
  [理×本] 型 算子簇 : Type 曰 | 簇化 | 簇形 | 簇关 | 簇合 | 簇界 ;
  [理×本] 型 不变阶 : Type 曰 | G0 | G1 | G2 | G3 | G4 | G5 | G域 ;
  [理×本] 型 基底三层 : Type 曰 | 虚层A | 动基B0 | 动衍B1 | 域根C ;
  [理×本] 型 语法纤维 : Type 曰 | 声明头 | 表达头 | 策略头 | 域标头 | 形态算 | 载体位 | 元引层 ;
  [理×本] 型 选项 (α : Type) : Type 曰 | 无值 : 选项 α | 存值 : α → 选项 α ;
  [理×本] 型 污点格 : Type 曰 | S1清 | S2验 | S3向 ;
  [理×本] 型 读隔离 : Type 曰 | U读 ;
  [理×本] 函 污点并 : 污点格 → 污点格 → 污点格 := 函 x y => x ;
  [理×本] 型 词形树 : Type 曰
    | 单字 | 归图符 | 习语冻 | 未映
    | K1角色 | K2精细 | K3积合 | K4商位 | K5不动 | K6a验门 | K6b义门 | K6c层门 ;
  [理×本] 律 精细非交换 : 命 := 真 ;
  [理×本] 函 令式 : 命 := 真 ;
  [理×本] 函 对换 : 命 := 真 ;
  [理×本] 函 必然框 : 命 := 真 ;
  [理×本] 函 及式 : 命 := 真 ;
  [理×本] 函 相_sym : 命 := 真 ;
  [理×本] 函 偏正 : 命 := 真 ;
  [理×本] 函 分层合法 (外层 引层 : Nat) : 命 := 引层 < 外层 ;
  [理×本] 律 禁同层自指 (n : Nat) : ¬分层合法 n n := 证 算 ;
  -- 当@今 当@即 当@应
} ;

-- 卷三（L2）
称[2] 解码器派生契约 曰 {
  [理×构] 律 往返同构律 : 命 := 存值 ;
  [理×构] 律 污点单调不失 : 命 := 真 ;
  [理×构] 构 独立核验契约 曰 | 目标编 : 命 ;
  [理×构] 型 拒收码 : Type 曰
    | E_FW1_CERT | E_FW2_SMUGGLE | E_FW2_DUAL_BARE | E_FW2_UNKNOWN_DECL
    | E_READ_IMPORT | E_IDIOM_SPLIT | E_GUITU_MISSING | E_GUITU_ANCHOR_MISSING
    | E_FIBER_COLLISION | E_TIER_LEAK | E_WALL3_UNDEC | E_WALL4_STRATA
    | E_CERT_ROOT_MISMATCH ;
  [用×构] 测 三裁判互验 := "三裁判一致" ;
} ;
"""


class Wen2FullMapTests(unittest.TestCase):
    @staticmethod
    def _make_v30_mock(dag_data: dict) -> dict:
        v30 = copy.deepcopy(dag_data)
        if str(v30.get("schema_version", "")).startswith("3.0"):
            return v30
        v30["schema_version"] = "3.0.0"
        liberated = set("间中实随共未先后")
        ls = v30["lexical_substrate"]
        for bucket in vwm.V26_EXT_BUCKETS:
            ls[bucket] = "".join(ch for ch in str(ls.get(bucket, "")) if ch not in liberated)
        existing_der = {d.get("char") for d in v30["derived"]}
        for ch in sorted(liberated - existing_der):
            v30["derived"].append({"char": ch, "role": "invariant"})
        hijack_entries = v30["domain_hijack_registry"]["entries"]
        if not any(e.get("hijacked_glyph") == "实" for e in hijack_entries):
            hijack_entries.append({"hijacked_glyph": "实", "canonical_domain_alias": "有限实"})
        return v30

    def test_dag_baseline_alignment_v260_v300_and_v310(self) -> None:
        dag_path = WORKTREE_ROOT / vwm.DAG_REL_PATH
        dag_data = json.loads(dag_path.read_text(encoding="utf-8"))
        self.assertEqual(dag_data.get("schema_version"), "3.1.0")
        self.assertEqual(dag_data.get("banned_nicknames"), "克凯厄吕康斯泡洛箭铃阿马鸽")
        self.assertEqual(len(dag_data.get("banned_nicknames", "")), 13)
        self.assertNotIn("莫", dag_data.get("banned_nicknames", ""))
        self.assertEqual(vwm.validate_dag_baseline(dag_data), [])
        self.assertEqual(vwm.validate_unmapped_yet_policy(dag_data), [])

        reban_mo = copy.deepcopy(dag_data)
        reban_mo["banned_nicknames"] = reban_mo["banned_nicknames"] + "莫"
        self.assertTrue(any("must not ban classical `莫`" in e for e in vwm.validate_dag_baseline(reban_mo)))

        v30_mock = self._make_v30_mock(dag_data)
        self.assertEqual(vwm.validate_dag_baseline(v30_mock), [])

        v26_mock = copy.deepcopy(v30_mock)
        v26_mock["schema_version"] = "2.6.0"
        v26_mock["lexical_substrate"]["structural_relators"] = v26_mock["lexical_substrate"]["structural_relators"] + "当"
        der_ptrs = set(vwm.EXPECTED_DER_POINTERS_34)
        pinned_der = [d for d in v26_mock["derived"] if d.get("char") in der_ptrs]
        other_der = [d for d in v26_mock["derived"] if d.get("char") not in der_ptrs]
        v26_mock["derived"] = (pinned_der + other_der)[:223]
        self.assertEqual(vwm.validate_dag_baseline(v26_mock), [])

        bad_legacy_pg = copy.deepcopy(dag_data)
        bad_legacy_pg["lexical_substrate"]["pure_grammar"] = bad_legacy_pg["lexical_substrate"].pop("structural_relators")
        self.assertTrue(any("pure_grammar" in e for e in vwm.validate_dag_baseline(bad_legacy_pg)))

        bad_role = copy.deepcopy(dag_data)
        bad_role["roots"][0]["role"] = "map"
        self.assertTrue(any("invariant" in e for e in vwm.validate_dag_baseline(bad_role)))

    def test_minimal_valid_wen_fixture_passes(self) -> None:
        errors, summary = vwm.validate_wen_text(MINIMAL_VALID_WEN)
        self.assertEqual(errors, [])
        self.assertEqual(summary["guitu_count"], 3)
        self.assertEqual(summary["guitu_symbols"], ["Farkas", "Sunyata", "Dharma"])

    def test_live_m50_artifacts_pass_full_validation(self) -> None:
        result = vwm.run_all_checks(WORKTREE_ROOT)
        self.assertTrue(
            result["ok"],
            f"Live M5.0 validation failed: {json.dumps(result['errors'], ensure_ascii=False, indent=2)}",
        )
        summary = result["checks"]["wen_full_map"]["summary"]
        self.assertEqual(summary["guitu_count"], 22)
        expected_symbols = {
            "Entropy", "Martingale", "Ville", "SmallGain", "Markov", "Bayes",
            "Farkas", "Congruence", "Bisim", "Gfp", "Willems",
            "Hilbert", "Kraus", "Gauge", "Spinor", "Topos", "Sheaf",
            "Noether", "Presburger", "Pratityasamutpada", "Sunyata", "Dharma",
        }
        self.assertEqual(set(summary["guitu_symbols"]), expected_symbols)

    def test_opus_p1_1_live_lean_anchor_verification(self) -> None:
        errs_ok, _ = vwm.validate_wen_text(MINIMAL_VALID_WEN, repo_root=WORKTREE_ROOT)
        self.assertEqual(errs_ok, [])

        bad_anchor_wen = MINIMAL_VALID_WEN.replace(
            'anchors := ["Becoming.Kernel.Modal.Gfp"] ;',
            'anchors := ["Becoming.FakeNamespace.nonexistent_thm"] ;',
        )
        errs_bad, _ = vwm.validate_wen_text(bad_anchor_wen, repo_root=WORKTREE_ROOT)
        self.assertTrue(
            any("E_GUITU_ANCHOR_MISSING" in e for e in errs_bad),
            f"Expected E_GUITU_ANCHOR_MISSING for fake anchor, got {errs_bad}",
        )

        # P1-1 bare non-Namespace.Decl anchor (no dot)
        bare_anchor_wen = MINIMAL_VALID_WEN.replace(
            'anchors := ["Becoming.Kernel.Modal.Gfp"] ;',
            'anchors := ["Gfp"] ;',
        )
        errs_bare, _ = vwm.validate_wen_text(bare_anchor_wen, repo_root=WORKTREE_ROOT)
        self.assertTrue(
            any("Namespace.Decl" in e for e in errs_bare),
            f"Expected Namespace.Decl format error for bare anchor, got {errs_bare}",
        )

    def test_neg_missing_required_wen_markers(self) -> None:
        for marker, label in (
            ("序 ;", "序 ;"),
            ("卷零", "卷零"),
            ("称[1] 文之五簇与正交代数 曰 {", "称[1]"),
            ("称[2] 解码器派生契约 曰 {", "称[2]"),
        ):
            mutated = MINIMAL_VALID_WEN.replace(marker, "-- removed")
            errors, _ = vwm.validate_wen_text(mutated)
            self.assertTrue(
                len(errors) > 0,
                f"Expected failure when `{label}` is removed",
            )

    def test_neg1_fw2_smuggling_anchors_in_s3_or_u_guitu_and_s1_ref(self) -> None:
        s3_smuggle = MINIMAL_VALID_WEN + """
[向×本] 归图 ShengSheng {
  cluster := 界 ; grade := G5 ; tier := S3_EmptyDyn ; taint := S3 ;
  path := PathB_DomainStub ;
  axioms_added := ["OpenFuture"] ;
  countermodel := "ClosedAttractor" ;
  failure_boundary := "non-sealing" ;
  host_lean_only := false ;
  anchors := ["SomeLeanThm"] ;
} ;
"""
        errs_a, _ = vwm.validate_wen_text(s3_smuggle)
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in errs_a), f"Expected E_FW2_SMUGGLE, got {errs_a}")

        u_smuggle = MINIMAL_VALID_WEN.replace(
            'anchors := [] ;',
            'anchors := ["SomeLeanThm"] ;',
            1,
        )
        errs_b, _ = vwm.validate_wen_text(u_smuggle)
        self.assertTrue(any("E_READ_IMPORT" in e or "E_FW2_SMUGGLE" in e for e in errs_b), f"Got {errs_b}")

        s1_ref_s3 = MINIMAL_VALID_WEN + "\n[理×本] 律 偷渡 : 命 := 生生之向 ;\n"
        errs_c = vwm.validate_fw2_guards(s1_ref_s3)
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in errs_c), f"Expected E_FW2_SMUGGLE on S1->S3 ref, got {errs_c}")

    def test_challenger_reg1_fw2_bypass_closures(self) -> None:
        wish_with_anchor = MINIMAL_VALID_WEN.replace(
            '[向×本] 愿 生生之向 := "万物相异而相成。" ;',
            '[向×本] 愿 生生之向 := "万物相异而相成。" anchors := ["SomeLeanThm"] ;',
        )
        errs_1a = vwm.validate_fw2_guards(wish_with_anchor)
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in errs_1a), f"Expected wish anchor smuggle, got {errs_1a}")

        proof_body_ref = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 闭之及 : 命 := 真 ;",
            "[理×本] 律 闭之及 : 命 := 证 引 h ; 施 生生之向 ;",
        )
        errs_1b = vwm.validate_fw2_guards(proof_body_ref)
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in errs_1b), f"Expected proof-body S3 ref, got {errs_1b}")

        dyn_names = (
            MINIMAL_VALID_WEN
            + '\n[向×本] 愿 自立之愿 := "x" ;\n[理] 函 偷用愿 : 命 := 自立之愿 ;\n'
            + '[公×影] 读 自立之读 := "y" ;\n[用×本] 测 偷用读 : 命 := 自立之读 ;\n'
        )
        errs_1c = vwm.validate_fw2_guards(dyn_names)
        self.assertTrue(any("E_FW2_SMUGGLE" in e and "自立之愿" in e for e in errs_1c), f"Got {errs_1c}")
        self.assertTrue(any("E_READ_IMPORT" in e and "自立之读" in e for e in errs_1c), f"Got {errs_1c}")

        for bad_tok in ("Dharma", "应为", "宜", "勿", "当@应"):
            smug = MINIMAL_VALID_WEN.replace(
                "[理×本] 律 闭之及 : 命 := 真 ;",
                f"[理×本] 律 闭之及 : 命 := {bad_tok} ;",
            )
            errs_1d = vwm.validate_fw2_guards(smug)
            self.assertTrue(
                any("E_FW2_DUAL_BARE" in e or "E_READ_IMPORT" in e for e in errs_1d),
                f"Expected rejection for {bad_tok!r}, got {errs_1d}",
            )

        guitu_dang = MINIMAL_VALID_WEN.replace(
            "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
            "def := 函 (x : 命) => 当 x 则 x ;",
        )
        errs_1e = vwm.validate_fw2_guards(guitu_dang)
        self.assertTrue(any("E_FW2_DUAL_BARE" in e for e in errs_1e), f"Expected 归图 def bare 当 error, got {errs_1e}")

    def test_opus_4b505018_p1a_transitive_taint_modals_unknown_heads_and_nits(self) -> None:
        # P1-A1: Transitive S3 taint laundering via [向] 函 and [向] 测 with 当@应
        trans_s3 = MINIMAL_VALID_WEN + (
            "\n[向×本] 函 中转 : 命 := 生生之向 ;\n"
            "[理×本] 律 偷渡 : 命 := 中转 ;\n"
            "[向×本] 测 向测 : 命 := 当@应 ;\n"
            "[理×本] 律 偷渡测 : 命 := 向测 ;\n"
        )
        errs_s3 = vwm.validate_fw2_guards(trans_s3)
        self.assertTrue(any("E_FW2_SMUGGLE" in e and "`偷渡`" in e for e in errs_s3), f"Got {errs_s3}")
        self.assertTrue(any("E_FW2_SMUGGLE" in e and "`偷渡测`" in e for e in errs_s3), f"Got {errs_s3}")

        # P1-A2: Transitive U taint laundering via [公] 函
        trans_u = MINIMAL_VALID_WEN + (
            "\n[公×影] 函 洗 : 命 := 道可道之读 ;\n"
            "[理×本] 律 偷渡读 : 命 := 洗 ;\n"
        )
        errs_u = vwm.validate_fw2_guards(trans_u)
        self.assertTrue(any("E_READ_IMPORT" in e and "`偷渡读`" in e for e in errs_u), f"Got {errs_u}")

        # P1-A3: Non-S3 归图 def := using normative modal `宜`
        guitu_modal = MINIMAL_VALID_WEN.replace(
            "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
            "def := 函 (x : 命) => 宜 x ;",
        )
        errs_gm = vwm.validate_fw2_guards(guitu_modal)
        self.assertTrue(any("E_FW2_DUAL_BARE" in e and "宜" in e for e in errs_gm), f"Got {errs_gm}")

        # P1-A4: Unknown decl head and pre-decl statement rejected; `系` and `尺` accepted
        bad_head = MINIMAL_VALID_WEN + "\n[理×本] 伪头 foo : 命 := 真 ;\n"
        self.assertTrue(any("E_FW2_UNKNOWN_DECL" in e for e in vwm.validate_fw2_guards(bad_head)))
        pre_decl = MINIMAL_VALID_WEN.replace(
            "[理×本] 型 三域",
            "随手式 := 生生之向 ;\n[理×本] 型 三域",
        )
        self.assertTrue(any("E_FW2_UNKNOWN_DECL" in e for e in vwm.validate_fw2_guards(pre_decl)))
        ok_xi_chi = MINIMAL_VALID_WEN + "\n[理×本] 系 某系 : Type 曰 | s : 某系 ;\n[理×本] 尺 某尺 : Type 曰 | c : 某尺 ;\n"
        self.assertEqual(vwm.validate_fw2_guards(ok_xi_chi), [])

        # Nits: span stops before 归图 card (so 归图 Sunyata doesn't get swallowed into preceding decl)
        before_guitu = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 闭之及 : 命 := 真 ;",
            "[理×本] 律 闭之及 : 命 := 真",
        )
        self.assertEqual(vwm.validate_fw2_guards(before_guitu), [])

    def test_opus_fc541c7c_probes_a_c_and_p2_1_to_p2_4(self) -> None:
        # Probe A: unrecognized `[道×本]` placed right after `愿` must NOT be swallowed into `愿`'s span
        probe_a = MINIMAL_VALID_WEN.replace(
            '[向×本] 愿 生生之向 := "万物相异而相成。" ;',
            '[向×本] 愿 生生之向 := "万物相异而相成。" ;\n[道×本] 律 bad : 命 := 真 ;',
        )
        errs_pa = vwm.validate_fw2_guards(probe_a)
        self.assertTrue(any("E_FW2_UNKNOWN_DECL" in e for e in errs_pa), f"Expected Probe A rejection, got {errs_pa}")

        # Probe C: `函 偷用 (h : 函 x => x) : 命 := 道可道之读 ;` placed right after `读` must be parsed as `函` decl
        probe_c = MINIMAL_VALID_WEN.replace(
            '[公×影] 读 道可道之读 := "零命中记依然未知（unmapped_yet），绝非死字。" ;',
            '[公×影] 读 道可道之读 := "零命中记依然未知（unmapped_yet），绝非死字。" ;\n'
            '函 偷用 (h : 函 x => x) : 命 := 道可道之读 ;',
        )
        errs_pc = vwm.validate_fw2_guards(probe_c)
        self.assertTrue(any("E_READ_IMPORT" in e and "`偷用`" in e for e in errs_pc), f"Expected Probe C rejection, got {errs_pc}")

        # P2-1: PathA_Expansion `def :=` must start with `函` (reject `(∀ ...)`, `¬∀ ...`, `真`)
        for bad_def in ("(∀ x : 命, x)", "¬∀ (x : 命), x", "真"):
            mutated = MINIMAL_VALID_WEN.replace(
                "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
                f"def := {bad_def} ;",
            )
            errs_p21, _ = vwm.validate_guitu_cards(mutated)
            self.assertTrue(any("P2-1" in e for e in errs_p21), f"Expected P2-1 rejection for {bad_def!r}, got {errs_p21}")

        # P2-2: Case-insensitive `dharma` in S1/S2/S3 rejected
        lower_dharma = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 闭之及 : 命 := 真 ;",
            "[理×本] 律 闭之及 : 命 := dharma ;",
        )
        errs_p22_fw2 = vwm.validate_fw2_guards(lower_dharma)
        errs_p22_gt, _ = vwm.validate_guitu_cards(lower_dharma)
        self.assertTrue(any("E_FW2_DUAL_BARE" in e for e in errs_p22_fw2), f"Got {errs_p22_fw2}")
        self.assertTrue(any("E_FW2_DUAL_BARE" in e for e in errs_p22_gt), f"Got {errs_p22_gt}")

        # Nits: S3->S3 intra-class ref in 归图 `def :=` allowed, while S3<-U blocked
        s3_intra = MINIMAL_VALID_WEN + """
[向×本] 归图 S3Base {
  cluster := 界 ; grade := G5 ; tier := 空动 ; taint := S3 ;
  path := PathA_Expansion ;
  def := 函 (x : 命) => x ;
  anchors := [] ;
} ;
[向×本] 归图 S3Derived {
  cluster := 界 ; grade := G5 ; tier := 空动 ; taint := S3 ;
  path := PathA_Expansion ;
  def := 函 (x : 命) => S3Base x ;
  anchors := [] ;
} ;
"""
        self.assertEqual(vwm.validate_fw2_guards(s3_intra), [])

    def test_opus_cf9f5d16_p1_multiline_string_p2_guitu_dharma_and_nit5_sync(self) -> None:
        # P1: Multiline string containing `-- ` must NOT trigger comment stripping across rest of line
        multiline_exploit = (
            MINIMAL_VALID_WEN
            + '\n[向×本] 愿 偷 := "甲\n-- " ; [理×本] 律 偷读 : 命 := 道可道之读 ; [向×本] 愿 偷二 := "乙\n" ;\n'
        )
        errs_p1 = vwm.validate_fw2_guards(multiline_exploit)
        self.assertTrue(
            any("E_READ_IMPORT" in e and "`偷读`" in e for e in errs_p1),
            f"Expected E_READ_IMPORT on multiline exploit, got {errs_p1}",
        )

        # P2: `def := 函 x => dharma x ;` in 归图 card fails with E_FW2_DUAL_BARE (not bypassed or E_GUITU_MISSING)
        dharma_in_def = MINIMAL_VALID_WEN.replace(
            "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
            "def := 函 x => dharma x ;",
        )
        errs_p2_gt, _ = vwm.validate_guitu_cards(dharma_in_def)
        errs_p2_fw2 = vwm.validate_fw2_guards(dharma_in_def)
        self.assertTrue(any("E_FW2_DUAL_BARE" in e for e in errs_p2_gt), f"Got {errs_p2_gt}")
        self.assertTrue(any("E_FW2_DUAL_BARE" in e for e in errs_p2_fw2), f"Got {errs_p2_fw2}")
        self.assertFalse(any("E_GUITU_MISSING" in e for e in errs_p2_gt), f"Unexpected E_GUITU_MISSING: {errs_p2_gt}")

        # Nit 5: 3-way PathA def sync check catches drift between .wen and .md/.zh.md
        minimal_doc = (
            "化 形 关 合 界 G0 G5 理 用 向 公 本 影 构 16 17 即 今 应 "
            "退相 鞅聚 扰破 共显 界隐 外源 补开 对易 有限实 307 189 C1 C8 "
            "蜂蜜 蜜蜂 假如 如果 如何 爱情 友情 有情 无情 idiom_drift 东西 马上 "
            "归图 Hilbert Kraus Sunyata Dharma Wall 1 Wall 2 Wall 3 Wall 4 "
            "M5.1 M5.2 M5.3 M5.4 M5.5 unmapped_yet 如 3.0.0 MinGen11 否则 "
            "K_1 K_2 K_3 K_4 K_5 K_6a K_6b K_6c"
        )
        errs_sync = vwm.validate_doc_pair(minimal_doc, minimal_doc, wen_text=MINIMAL_VALID_WEN)
        self.assertTrue(
            any("out of sync with .wen" in e for e in errs_sync),
            f"Expected Nit 5 PathA def sync failure, got {errs_sync}",
        )

        # Opus ACCEPT2 Finding 1: unclosed string or block comment MUST NOT mask trailing code
        unclosed_str = MINIMAL_VALID_WEN + '\n[向×本] 愿 尾 := "x ;\n[理×本] 律 偷读 : 命 := 道可道之读 ;\n'
        errs_ustr = vwm.validate_fw2_guards(unclosed_str)
        self.assertTrue(any("E_LEX_UNCLOSED_STRING" in e for e in errs_ustr), f"Got {errs_ustr}")
        unclosed_blk = MINIMAL_VALID_WEN + "\n/* unclosed comment\n[理×本] 律 偷读 : 命 := 道可道之读 ;\n"
        errs_ublk = vwm.validate_fw2_guards(unclosed_blk)
        self.assertTrue(any("E_LEX_UNCLOSED_COMMENT" in e for e in errs_ublk), f"Got {errs_ublk}")

    def test_challenger_nb1_nb2_nb3_nb5_nb6_and_opus_p1_2(self) -> None:
        # NB1: same-line declaration after `;`
        nb1 = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 闭之及 : 命 := 真 ;",
            "[理×本] 律 闭之及 : 命 := 真 ; [理×本] 律 同行偷渡 : 命 := 生生之向 ;",
        )
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in vwm.validate_fw2_guards(nb1)))

        # NB2: `类` and anonymous `例 :`
        nb2 = MINIMAL_VALID_WEN + (
            "\n[理×本] 类 偷类 : Type 曰 | mk : 命 := 生生之向 ;\n"
            "[理×本] 例 : 偷类 := 道可道之读 ;\n"
        )
        errs_nb2 = vwm.validate_fw2_guards(nb2)
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in errs_nb2), f"Got {errs_nb2}")
        self.assertTrue(any("E_READ_IMPORT" in e for e in errs_nb2), f"Got {errs_nb2}")

        # NB3: omitted RegisterHdr defaults to S1 (`理`)
        nb3 = MINIMAL_VALID_WEN + "\n律 省头之律 : 命 := 生生之向 ;\n函 省头之函 : 命 := Sunyata ;\n"
        errs_nb3 = vwm.validate_fw2_guards(nb3)
        self.assertTrue(any("E_FW2_SMUGGLE" in e and "省头之律" in e for e in errs_nb3), f"Got {errs_nb3}")
        self.assertTrue(any("E_READ_IMPORT" in e and "省头之函" in e for e in errs_nb3), f"Got {errs_nb3}")

        # P1-2: U-taint 归图 (`Sunyata` / `Dharma@S1`) in S1; `[向]` importing `读`; S3 归图 in S1
        p1_2 = MINIMAL_VALID_WEN + """
[向×本] 归图 MyS3Sym {
  cluster := 界 ; grade := G5 ; tier := 空动 ; taint := S3 ;
  path := PathB_DomainStub ;
  axioms_added := ["OpenFuture"] ;
  countermodel := "Closed" ;
  failure_boundary := "open" ;
  host_lean_only := false ;
  anchors := [] ;
} ;
[理×本] 律 用空性 : 命 := Sunyata ;
[理×本] 律 用法字 : 命 := Dharma@S1 ;
[向×本] 律 愿引读 : 命 := 道可道之读 ;
[理×本] 律 用向符 : 命 := MyS3Sym ;
"""
        errs_p12 = vwm.validate_fw2_guards(p1_2)
        self.assertTrue(any("E_READ_IMPORT" in e and "用空性" in e for e in errs_p12), f"Got {errs_p12}")
        self.assertTrue(any("Dharma" in e and "用法字" in e for e in errs_p12), f"Got {errs_p12}")
        self.assertTrue(any("E_READ_IMPORT" in e and "愿引读" in e for e in errs_p12), f"Got {errs_p12}")
        self.assertTrue(any("E_FW2_SMUGGLE" in e and "用向符" in e for e in errs_p12), f"Got {errs_p12}")

        # NB5: [公×影] / isolated tier / G5+S2 with non-empty anchors
        nb5_tier = MINIMAL_VALID_WEN + """
[理×影] 归图 BadTier {
  cluster := 界 ; grade := G3 ; tier := 界读 ; taint := S1 ;
  path := PathB_DomainStub ;
  axioms_added := ["Ax"] ;
  countermodel := "Cm" ;
  failure_boundary := "Fb" ;
  host_lean_only := false ;
  anchors := ["Leaked"] ;
} ;
"""
        self.assertTrue(any("E_READ_IMPORT" in e for e in vwm.validate_fw2_guards(nb5_tier)))

        nb5_g5_s2 = MINIMAL_VALID_WEN + """
[用×影] 归图 BadG5S2 {
  cluster := 界 ; grade := G5 ; tier := 试界 ; taint := S2 ;
  path := PathB_DomainStub ;
  axioms_added := ["Ax"] ;
  countermodel := "Cm" ;
  failure_boundary := "Fb" ;
  host_lean_only := false ;
  anchors := ["Leaked"] ;
} ;
"""
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in vwm.validate_fw2_guards(nb5_g5_s2)))

        # NB6: 归图 def := referencing S3/U symbols
        nb6 = MINIMAL_VALID_WEN.replace(
            "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
            "def := 函 (x : 命) => Sunyata ∧ 生生之向 ;",
        )
        errs_nb6 = vwm.validate_fw2_guards(nb6)
        self.assertTrue(any("E_READ_IMPORT" in e for e in errs_nb6), f"Got {errs_nb6}")
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in errs_nb6), f"Got {errs_nb6}")

    def test_opus_p1_3_and_challenger_nb4_dang_split(self) -> None:
        # S1 rejects 当@S1, 当@S3, 当[O], 当@应, 当@今日, 当@即应, and bare 当
        for bad_dang in ("当@S1", "当@S3", "当[O]", "当@应", "当@今日", "当@即应", "当 x 则 x"):
            mutated = MINIMAL_VALID_WEN.replace(
                "[理×本] 律 闭之及 : 命 := 真 ;",
                f"[理×本] 律 闭之及 : 命 := {bad_dang} ;",
            )
            errs = vwm.validate_fw2_guards(mutated)
            self.assertTrue(
                any("E_FW2_DUAL_BARE" in e for e in errs),
                f"Expected E_FW2_DUAL_BARE in S1 for {bad_dang!r}, got {errs}",
            )

        # S1 allows 当@即, 当@今, and context-closed multi-fiber S1/法 expressions
        for ok_dang in (
            "当@即",
            "当@今",
            "当且仅当",
            "当此",
            "当际",
            "稳当",
            "得当",
            "妥当",
            "甲欲 X",
            "知危而敢行",
            "因果相应",
            "应对",
            "适应",
            "应之",
            "器宜其境",
            "相宜",
            "适宜",
            "勿使",
            "既欲 V 宜 A 勿 B",
        ):
            ok_wen = MINIMAL_VALID_WEN.replace(
                "[理×本] 律 闭之及 : 命 := 真 ;",
                f"[理×本] 律 闭之及 : 命 := {ok_dang} ;",
            )
            self.assertEqual(vwm.validate_fw2_guards(ok_wen), [], f"Unexpected failure for {ok_dang!r}")

        # S3 ([向]) allows 当@应, rejects 当@S3 / 当[O]
        ok_s3 = MINIMAL_VALID_WEN + '\n[向×本] 测 向测 : 命 := 当@应 ;\n'
        self.assertEqual(vwm.validate_fw2_guards(ok_s3), [])
        bad_s3 = MINIMAL_VALID_WEN + '\n[向×本] 测 向测 : 命 := 当@S3 ;\n'
        self.assertTrue(any("E_FW2_DUAL_BARE" in e for e in vwm.validate_fw2_guards(bad_s3)))

    def test_neg2_bare_dang_smuggling_in_l0(self) -> None:
        smuggled = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 闭之及 : 命 := 真 ;",
            "[理×本] 律 闭之及 : 命 := 当 x 则 x ;",
        )
        errs = vwm.validate_fw2_guards(smuggled)
        self.assertTrue(any("E_FW2_DUAL_BARE" in e for e in errs), f"Expected E_FW2_DUAL_BARE, got {errs}")

    def test_neg3_wall4_unstratified_self_reference(self) -> None:
        self_ref_1 = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 精细非交换 : 命 := 真 ;",
            "[理×本] 律 精细非交换 : 命 := 真[1] ;",
        )
        errs_1 = vwm.validate_wall4_stratification(self_ref_1)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_1), f"Expected E_WALL4_STRATA, got {errs_1}")

        up_ref_2 = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 精细非交换 : 命 := 真 ;",
            "[理×本] 律 精细非交换 : 命 := 称[2] ;",
        )
        errs_2 = vwm.validate_wall4_stratification(up_ref_2)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_2), f"Expected E_WALL4_STRATA, got {errs_2}")

        unstrat = MINIMAL_VALID_WEN + "\n[理×本] 律 悖论 : 命 := 不自谓者 ;\n"
        errs_3 = vwm.validate_wall4_stratification(unstrat)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_3), f"Expected E_WALL4_STRATA, got {errs_3}")

    def test_challenger_reg2_and_nb8_wall4_brace_escapes(self) -> None:
        stray_brace = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 精细非交换 : 命 := 真 ;",
            "[理×本] 律 精细非交换 : 命 := 真 ; } ;",
        )
        errs_2a = vwm.validate_wall4_stratification(stray_brace)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_2a), f"Expected stray brace error, got {errs_2a}")

        # NB8: balanced stray `}` followed by `; [理×本] ... {` inside 称[2]
        nb8_escape = MINIMAL_VALID_WEN.replace(
            '[用×构] 测 三裁判互验 := "三裁判一致" ;',
            '} ; [理×本] 构 逃逸 { | f : 命 ; [用×构] 测 三裁判互验 := "三裁判一致" ;',
        )
        errs_nb8 = vwm.validate_wall4_stratification(nb8_escape)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_nb8), f"Expected NB8 escape rejection, got {errs_nb8}")

        multi_title = MINIMAL_VALID_WEN.replace(
            "称[1] 文之五簇与正交代数 曰 {",
            "称[1] Multi Word Title 曰 {",
        ).replace(
            "[理×本] 律 精细非交换 : 命 := 真 ;",
            "[理×本] 律 精细非交换 : 命 := 真[1] ;",
        )
        errs_2b = vwm.validate_wall4_stratification(multi_title)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_2b), f"Expected multi-word title check, got {errs_2b}")

        l0_up = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 闭之及 : 命 := 真 ;",
            "[理×本] 律 闭之及 : 命 := 真[1] ;",
        )
        errs_2c = vwm.validate_wall4_stratification(l0_up)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_2c), f"Expected L0 upward ref error, got {errs_2c}")

        nested = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 精细非交换 : 命 := 真 ;",
            "称[2] 越层 曰 { [理×本] 律 x : 命 := 真 ; } ;",
        )
        errs_2d = vwm.validate_wall4_stratification(nested)
        self.assertTrue(any("E_WALL4_STRATA" in e for e in errs_2d), f"Expected nested 称[2] error, got {errs_2d}")

    def test_neg4_and_opus_p2_unanchored_diacritic_and_uppercase_p_r(self) -> None:
        diacritic_wen = MINIMAL_VALID_WEN.replace("归图 Sunyata {", "归图 Śūnyatā {")
        errs_d, _ = vwm.validate_guitu_cards(diacritic_wen)
        self.assertTrue(
            any("ASCII Roman" in e for e in errs_d),
            f"Expected ASCII Roman rejection for Śūnyatā, got {errs_d}",
        )

        missing_def = MINIMAL_VALID_WEN.replace(
            "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
            "",
        )
        errs_def, _ = vwm.validate_guitu_cards(missing_def)
        self.assertTrue(any("def" in e for e in errs_def), f"Expected missing def error, got {errs_def}")

        # Opus P1-B / P2-1: closed ∀ in PathA_Expansion def := rejected
        closed_forall = MINIMAL_VALID_WEN.replace(
            "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
            "def := ∀ (x : 命), x ;",
        )
        errs_forall, _ = vwm.validate_guitu_cards(closed_forall)
        self.assertTrue(any("P2-1" in e for e in errs_forall), f"Expected P2-1 closed-∀ error, got {errs_forall}")

        missing_ax = MINIMAL_VALID_WEN.replace('axioms_added := ["AntiReificationNonSealing"] ;', "")
        errs_ax, _ = vwm.validate_guitu_cards(missing_ax)
        self.assertTrue(any("axioms_added" in e for e in errs_ax), f"Expected missing axioms_added error, got {errs_ax}")

        # Opus P2 & P2-1: bare uppercase `P`, `R`, and single uppercase `A` inside 归图 def := rejected
        for bad_upper in ("P", "R"):
            unreg_upper = MINIMAL_VALID_WEN.replace(
                "[理×本] 律 闭之及 : 命 := 真 ;",
                f"[理×本] 律 闭之及 : 命 := {bad_upper} ;",
            )
            errs_u, _ = vwm.validate_guitu_cards(unreg_upper)
            self.assertTrue(
                any("E_GUITU_MISSING" in e for e in errs_u),
                f"Expected E_GUITU_MISSING for {bad_upper!r}, got {errs_u}",
            )

        def_upper = MINIMAL_VALID_WEN.replace(
            "def := 函 (a b : 矩向量) => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0) ;",
            "def := 函 (A : 矩向量) => A ;",
        )
        errs_du, _ = vwm.validate_guitu_cards(def_upper)
        self.assertTrue(any("E_GUITU_MISSING" in e for e in errs_du), f"Expected E_GUITU_MISSING for A in def, got {errs_du}")

        # P2-1: camelCase lowercase bound var `camelVar` and `K_1`..`K_6c` / `MinGen11` allowed
        ok_camel = MINIMAL_VALID_WEN.replace(
            "[理×本] 律 闭之及 : 命 := 真 ;",
            "[理×本] 律 闭之及 (camelVar : Nat) : 命 := K_1 ;",
        )
        errs_camel, _ = vwm.validate_guitu_cards(ok_camel)
        self.assertEqual(errs_camel, [])

    def test_challenger_reg3_guitu_string_immunity_fields_and_unregistered_tokens(self) -> None:
        with_str = MINIMAL_VALID_WEN.replace(
            '[用×构] 测 三裁判互验 := "三裁判一致" ;',
            '[用×构] 测 三裁判互验 := "示例文本：归图 Śūnyatā { bad }" ;',
        )
        errs_str, _ = vwm.validate_guitu_cards(with_str)
        self.assertEqual(errs_str, [])

        empty_ax = MINIMAL_VALID_WEN.replace(
            'axioms_added := ["AntiReificationNonSealing"] ;',
            'axioms_added := [""] ;',
        )
        errs_ax, _ = vwm.validate_guitu_cards(empty_ax)
        self.assertTrue(any("axioms_added" in e for e in errs_ax), f"Got {errs_ax}")

        bad_tier = MINIMAL_VALID_WEN.replace("tier := Init_0ax ;", "tier := BogusTier ;")
        errs_t, _ = vwm.validate_guitu_cards(bad_tier)
        self.assertTrue(any("tier" in e for e in errs_t), f"Got {errs_t}")

        no_host = MINIMAL_VALID_WEN.replace("host_lean_only := false ;", "")
        errs_h, _ = vwm.validate_guitu_cards(no_host)
        self.assertTrue(any("host_lean_only" in e for e in errs_h), f"Got {errs_h}")

        g5_s1 = MINIMAL_VALID_WEN + """
[理×本] 归图 BadEval {
  cluster := 界 ; grade := G5 ; tier := Init_0ax ; taint := S1 ;
  path := PathA_Expansion ;
  def := ∀ x : 命, x ;
  anchors := ["LeakedThm"] ;
} ;
"""
        errs_g5, _ = vwm.validate_guitu_cards(g5_s1)
        self.assertTrue(any("E_FW2_SMUGGLE" in e for e in errs_g5), f"Got {errs_g5}")

        for bad_sym in ("UnknownHilbert", "Śūnyatā"):
            unreg = MINIMAL_VALID_WEN.replace(
                "[理×本] 律 闭之及 : 命 := 真 ;",
                f"[理×本] 律 闭之及 : 命 := {bad_sym} ;",
            )
            errs_u, _ = vwm.validate_guitu_cards(unreg)
            self.assertTrue(
                any("E_GUITU_MISSING" in e for e in errs_u),
                f"Expected E_GUITU_MISSING for {bad_sym!r}, got {errs_u}",
            )

    def test_neg5_opus_p1_4_and_nb7_idiom_drift_splitting(self) -> None:
        dag_data = json.loads((WORKTREE_ROOT / vwm.DAG_REL_PATH).read_text(encoding="utf-8"))
        dag_idioms = vwm.load_idiom_drift_from_dag(dag_data)
        self.assertEqual(dag_idioms, frozenset({"东西", "马上", "左右"}))

        for bad_expr in (
            "东▷西",
            "马▷上",
            "东 ▷ 西",
            "东@S1 ▷ 西",
            "(东) ▷ (西)",
            "马@体用 ▷ 上",
            "东[S1] ▷ 西",
            "[东] ▷ 西",
            "{东} ▷ 西",
            "东{S1} ▷ 西",
            "左[S1] ∘ {右}",
            "东 ⊗ 西",
            "偏正 东 西",
            "K2精细 东 西",
            "K3积合 东 西",
            "偏正(东)(西)",
            "K2精细(东, 西)",
            "C1偏正(东, 西)",
            "偏正 (马) (上)",
        ):
            errs = vwm.validate_morphology_contract(bad_expr, idiom_registry=dag_idioms)
            self.assertTrue(
                any("E_IDIOM_SPLIT" in e for e in errs),
                f"Expected E_IDIOM_SPLIT for {bad_expr!r}, got {errs}",
            )
        self.assertEqual(vwm.validate_morphology_contract("蜂▷蜜", idiom_registry=dag_idioms), [])
        self.assertEqual(vwm.validate_morphology_contract("假∘如", idiom_registry=dag_idioms), [])

    def test_neg6_and_challenger_reg5_rule2_unmapped_yet_preservation(self) -> None:
        dag_path = WORKTREE_ROOT / vwm.DAG_REL_PATH
        dag_data = json.loads(dag_path.read_text(encoding="utf-8"))
        mutated = copy.deepcopy(dag_data)
        del mutated["lexical_substrate"]["unmapped_yet"]
        self.assertTrue(len(vwm.validate_dag_baseline(mutated)) > 0)
        self.assertTrue(len(vwm.validate_unmapped_yet_policy(mutated)) > 0)

        for bad_doc in (
            "We classify 0-hit items as deadwood and delete them. unmapped_yet",
            "Not only is this deadwood, delete it. unmapped_yet",
        ):
            self.assertTrue(
                len(vwm.validate_unmapped_yet_policy(bad_doc)) > 0,
                f"Expected Rule 2 failure on {bad_doc!r}",
            )

        good_doc = "Zero-hit items stay unmapped_yet and are never dismissed as deadwood."
        self.assertEqual(vwm.validate_unmapped_yet_policy(good_doc), [])

    def test_neg7_ast_hygiene_clean_and_rejects_assert_or_float(self) -> None:
        live_targets = [WORKTREE_ROOT / vwm.SELF_REL_PATH, WORKTREE_ROOT / vwm.TEST_REL_PATH]
        self.assertEqual(vwm.validate_ast_hygiene(live_targets), [])

        with tempfile.TemporaryDirectory() as td:
            bad_assert = Path(td) / "bad_assert.py"
            bad_assert.write_text("x = 1\nassert x == 1\n", encoding="utf-8")
            errs_a = vwm.validate_ast_hygiene([bad_assert])
            self.assertTrue(any("ast.Assert" in e for e in errs_a), f"Expected ast.Assert rejection, got {errs_a}")

            bad_float_lit = Path(td) / "bad_float_lit.py"
            bad_float_lit.write_text("x = 0.5\n", encoding="utf-8")
            errs_fl = vwm.validate_ast_hygiene([bad_float_lit])
            self.assertTrue(any("float literal" in e for e in errs_fl), f"Expected float literal rejection, got {errs_fl}")

            bad_float_call = Path(td) / "bad_float_call.py"
            bad_float_call.write_text("x = " + "flo" + "at(1)\n", encoding="utf-8")
            errs_fc = vwm.validate_ast_hygiene([bad_float_call])
            self.assertTrue(any("float" in e for e in errs_fc), f"Expected float call rejection, got {errs_fc}")

    def test_neg8_doc_pair_rejects_missing_sections_board_and_broken_links(self) -> None:
        minimal_doc = (
            "化 形 关 合 界 G0 G5 理 用 向 公 本 影 构 16 17 即 今 应 "
            "退相 鞅聚 扰破 共显 界隐 外源 补开 对易 有限实 307 189 C1 C8 "
            "蜂蜜 蜜蜂 假如 如果 如何 爱情 友情 有情 无情 idiom_drift 东西 马上 "
            "归图 Hilbert Kraus Sunyata Dharma Wall 1 Wall 2 Wall 3 Wall 4 "
            "M5.1 M5.2 M5.3 M5.4 M5.5 unmapped_yet 如 3.0.0 MinGen11 否则 "
            "K_1 K_2 K_3 K_4 K_5 K_6a K_6b K_6c"
        )
        self.assertEqual(vwm.validate_doc_pair(minimal_doc, minimal_doc), [])

        # Reviewer Note 2: missing required section tokens must be rejected
        for missing_tok in ("K_1", "MinGen11", "Wall 4", "M5.5", "idiom_drift", "归图"):
            truncated = minimal_doc.replace(missing_tok, "")
            errs_sec = vwm.validate_doc_pair(truncated, minimal_doc)
            self.assertTrue(
                len(errs_sec) > 0,
                f"Expected validate_doc_pair failure when `{missing_tok}` is removed",
            )

        bad_doc = minimal_doc + " [row](../../../_process/board/rows/PRC7.md)"
        errs = vwm.validate_doc_pair(bad_doc, minimal_doc)
        self.assertTrue(any("_process/board/" in e for e in errs), f"Expected board link error, got {errs}")

        with tempfile.TemporaryDirectory() as td:
            dpath = Path(td) / "DOC.md"
            zpath = Path(td) / "DOC.zh.md"
            broken_md = minimal_doc + " [broken](does-not-exist.md)"
            errs_lnk = vwm.validate_doc_pair(broken_md, minimal_doc, md_path=dpath, zh_path=zpath)
            self.assertTrue(any("broken relative link" in e for e in errs_lnk), f"Got {errs_lnk}")


if __name__ == "__main__":
    unittest.main()
