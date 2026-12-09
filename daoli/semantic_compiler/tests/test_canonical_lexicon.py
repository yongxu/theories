"""Bidirectional zero-drift and single-source-of-truth tests for ``daoli.canonical_lexicon``.

Pure Python 3.11+ stdlib (``-B -O``-safe: ZERO ``assert`` statements, ZERO
``float`` literals). Verifies:
  1. Exact 115/115 symbol export parity on ``daoli.zh_grammar`` and exact
     ``(m.name, m.value)`` equality for the 4 retained enums against
     ``daoli.canonical_lexicon``, plus ``verify_wall3_fixed_point.py`` raw-source
     regex scanner compatibility.
  2. Bidirectional zero-drift lock across:
       ``daoli.canonical_lexicon`` × ``daoli.zh_grammar`` ×
       ``daoli.semantic_compiler.{lexicon,bridge_zh_grammar,bridge_cgg}`` ×
       ``daoli-cgg/src/ir.rs`` (``ConstId 1..23``, ``ZhRoleSlot``, ``RoleSlot``) ×
       ``experiments/wall3-fixed-point/wall3_glyph_algebra.json``
       (``K_1..K_6c``, ``minimal_primitive_glyph_basis``, ``RT-01..RT-22``).
  3. 8 ``UnfoldingMode``s, ``PositionalShiftMode`` (``名动`` / ``意动`` / ``使动``),
     ``当`` / ``常`` 3-way splits, 28 ``F5_TEMPORAL_LEXICON`` tokens,
     ``否则 -> 不·然·则``, ``UNMAPPED_YET`` Rule 2 discipline, and
     ``normalize_school_name`` reconciliation across VS Code / CLI / lexicon.
"""
from __future__ import annotations

import ast
import json
import re
import unittest
from enum import Enum
from fractions import Fraction
from pathlib import Path

from daoli import canonical_lexicon as cl
from daoli import zh_grammar as zg
from daoli.semantic_compiler import bridge_cgg, bridge_zh_grammar as bzg, lexicon as lex

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_ZH_GRAMMAR_PATH: Path = _REPO_ROOT / "daoli" / "zh_grammar.py"
_RUST_IR_PATH: Path = _REPO_ROOT / "daoli-wasm" / "cgg" / "daoli-cgg" / "src" / "ir.rs"
_ALGEBRA_JSON_PATH: Path = _REPO_ROOT / "experiments" / "wall3-fixed-point" / "wall3_glyph_algebra.json"
_VSCODE_PKG_PATH: Path = _REPO_ROOT / "tools" / "vscode-daoli" / "package.json"

_EXPECTED_ZH_GRAMMAR_EXPORTS: frozenset[str] = frozenset({
    # 9 stdlib imports
    "Any", "Enum", "Fraction", "annotations", "dataclass", "fields", "json", "re", "replace",
    # 14 constants
    "CANONICAL_TOKEN_DISAMBIGUATION", "CULTURAL_COLLISION_ADVISORIES", "E", "K",
    "MAX_LITERAL_DIGITS", "MAX_NESTING", "MAX_SOURCE_BYTES", "MAX_TOKENS",
    "NUMBER", "ORIGIN", "PROP", "RK", "S", "SCALE",
    # 12 enums
    "CggRoleSlot", "ConstructionKind", "DiagnosticSeverity", "ErrorCode",
    "KernelRoleSlot", "KernelStratum", "ParticleKind", "RoleKind", "RoleSlot",
    "RoleSubTag", "Totality", "Wall3Generator",
    # 30 dataclasses
    "Alias", "Apply", "AssocFacet", "Binding", "Bound", "ConceptDecl",
    "ConstructionParse", "ConstructorDecl", "CoordFamily", "CulturalAdvisory",
    "ElaboratedResult", "Endpoint", "FnTy", "FunctionDecl", "Global",
    "GrammarDiagnostic", "Hyp", "IndexTy", "InductiveDecl", "NamedTy", "Param",
    "Prop", "Quant", "Rat", "Scope", "Span", "Spelling", "Telescope", "Term",
    "TokenDisambiguationEntry",
    # 5 type aliases
    "Expr", "Phase4b", "PropNode", "TermNode", "Ty",
    # 13 mapping & lexicon tables
    "CGG11_TO_KERNEL8", "CHANG_THREE_WAY_SPLIT", "CLASSICAL_REDUCTIONS_WALL3",
    "CONSTRUCTION_TO_WALL3_GENERATOR", "DANG_THREE_WAY_SPLIT", "F5_TEMPORAL_LEXICON",
    "IDIOM_DRIFT_CRITERIA", "IDIOM_DRIFT_LEXICON", "KERNEL8_TO_CGG11",
    "UNMAPPED_YET_FRAMES", "UNMAPPED_YET_GLYPHS", "WALL3_ALGEBRA_SPEC", "ZH23_TO_CGG11",
    # 32 functions
    "alpha_equiv", "audit_everyday_temporal_mix", "byte_span_to_line_col",
    "check_cultural_advisories", "classify_surface_token_rule2",
    "classify_wall3_generator", "diagnostic_to_dict", "elaborate",
    "embed_kernel8_to_cgg11", "evaluate_finite", "expr_from_dict", "expr_to_dict",
    "load_golden_json", "lower_obligation", "phase4b_decl_from_dict",
    "phase4b_decl_to_dict", "print_ascii", "print_math", "print_zh",
    "project_cgg11_to_kernel8", "project_zh23_to_cgg11", "project_zh23_to_kernel8",
    "register_extension", "restore_role_slot_11", "role_sub_tag",
    "scope_from_dict", "scope_to_dict", "stratum_join_isolated", "stratum_le",
    "ty_from_dict", "ty_to_dict", "validate_scope",
})


def _reject_nonfinite(token: str) -> None:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


class TestZhGrammarExportParity(unittest.TestCase):
    """Exact 115/115 symbol export parity and raw-enum regex compatibility."""

    def test_exact_115_top_level_exports(self) -> None:
        actual = [n for n in dir(zg) if not n.startswith("_")]
        self.assertEqual(len(_EXPECTED_ZH_GRAMMAR_EXPORTS), 115)
        self.assertEqual(len(actual), 115)
        self.assertEqual(frozenset(actual), _EXPECTED_ZH_GRAMMAR_EXPORTS)

    def test_retained_enums_match_canonical_lexicon_and_regex_scanner(self) -> None:
        raw_text = _ZH_GRAMMAR_PATH.read_text(encoding="utf-8")
        expected_counts = {
            "RoleSlot": 23,
            "ConstructionKind": 5,
            "ParticleKind": 34,
            "RoleKind": 9,
        }
        for cls_name, expected_len in expected_counts.items():
            with self.subTest(enum_name=cls_name):
                zg_enum = getattr(zg, cls_name)
                cl_enum = getattr(cl, cls_name)
                self.assertEqual(
                    [(m.name, m.value) for m in zg_enum],
                    [(m.name, m.value) for m in cl_enum],
                )
                self.assertEqual(len(zg_enum), expected_len)
                # Mirror verify_wall3_fixed_point.py:794 regex check
                m = re.search(
                    rf"class {cls_name}\(str, Enum\):\n((?:    [A-Z0-9_]+ = .*\n)+)",
                    raw_text,
                )
                self.assertIsNotNone(m, f"Regex scanner failed for {cls_name}")
                parsed_names = re.findall(r"^\s+([A-Z0-9_]+)\s*=", m.group(1), re.M)
                self.assertEqual(parsed_names, [mem.name for mem in cl_enum])

    def test_shared_wall3_tables_inherited_by_zh_grammar_and_semantic_compiler(self) -> None:
        self.assertIs(zg.CggRoleSlot, cl.CggRoleSlot)
        self.assertIs(zg.KernelRoleSlot, cl.KernelRoleSlot)
        self.assertIs(zg.RoleSubTag, cl.RoleSubTag)
        self.assertIs(zg.KernelStratum, cl.KernelStratum)
        self.assertIs(zg.Totality, cl.Totality)
        self.assertIs(zg.Wall3Generator, cl.Wall3Generator)
        self.assertIs(zg.DANG_THREE_WAY_SPLIT, cl.DANG_THREE_WAY_SPLIT)
        self.assertIs(zg.CHANG_THREE_WAY_SPLIT, cl.CHANG_THREE_WAY_SPLIT)
        self.assertIs(zg.F5_TEMPORAL_LEXICON, cl.F5_TEMPORAL_LEXICON)
        self.assertIs(zg.IDIOM_DRIFT_LEXICON, cl.IDIOM_DRIFT_LEXICON)
        self.assertIs(zg.UNMAPPED_YET_GLYPHS, cl.UNMAPPED_YET_GLYPHS)
        self.assertIs(zg.UNMAPPED_YET_FRAMES, cl.UNMAPPED_YET_FRAMES)
        self.assertIs(zg.CLASSICAL_REDUCTIONS_WALL3, cl.CLASSICAL_REDUCTIONS_WALL3)
        self.assertIs(zg.WALL3_ALGEBRA_SPEC, cl.WALL3_ALGEBRA_SPEC)

        # semantic_compiler.lexicon and bridge_zh_grammar inherit the exact same spine
        self.assertIs(lex.UnfoldingMode, cl.UnfoldingMode)
        self.assertIs(lex.PositionalShiftMode, cl.PositionalShiftMode)
        self.assertIs(lex.CHANG_THREE_WAY_SPLIT, cl.CHANG_THREE_WAY_SPLIT)
        self.assertIs(lex.F5_TEMPORAL_LEXICON, cl.F5_TEMPORAL_LEXICON)
        self.assertIs(lex.CLASSICAL_REDUCTIONS_WALL3, cl.CLASSICAL_REDUCTIONS_WALL3)
        self.assertIs(lex.normalize_school_name, cl.normalize_school_name)

        self.assertIs(bzg.UnfoldingMode, cl.UnfoldingMode)
        self.assertIs(bzg.PositionalShiftMode, cl.PositionalShiftMode)
        self.assertIs(bzg.CHANG_THREE_WAY_SPLIT, cl.CHANG_THREE_WAY_SPLIT)
        self.assertIs(bzg.F5_TEMPORAL_LEXICON, cl.F5_TEMPORAL_LEXICON)
        self.assertIs(bzg.CLASSICAL_REDUCTIONS_WALL3, cl.CLASSICAL_REDUCTIONS_WALL3)
        self.assertIs(bzg.normalize_school_name, cl.normalize_school_name)


class TestBidirectionalZeroDriftLock(unittest.TestCase):
    """Cross-lock zh_grammar × semantic_compiler × daoli-cgg/src/ir.rs × wall3_glyph_algebra.json."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.rust_src = _RUST_IR_PATH.read_text(encoding="utf-8")
        cls.algebra = json.loads(
            _ALGEBRA_JSON_PATH.read_text(encoding="utf-8"),
            parse_float=Fraction,
            parse_constant=_reject_nonfinite,
        )

    def test_const_id_1_to_23_matches_rust_json_and_bridge_cgg(self) -> None:
        self.assertEqual(len(cl.CONST_ID_COMBINATORS), 23)
        self.assertEqual(sorted(cl.CONST_ID_BY_NUMBER), list(range(1, 24)))

        rust_ids = {
            int(num): name
            for num, name in re.findall(r"(\d+) => Some\(Self::(\w+)\)", self.rust_src)
        }
        self.assertEqual(sorted(rust_ids), list(range(1, 24)))

        json_entries = self.algebra["role_stratum_taint_and_roundtrip"]["ucic_combinator_symbol_table"]["entries"]
        self.assertEqual(len(json_entries), 23)
        json_by_id = {int(e["const_id"]): e for e in json_entries}
        self.assertEqual(sorted(json_by_id), list(range(1, 24)))

        for cid in range(1, 24):
            with self.subTest(const_id=cid):
                cl_spec = cl.CONST_ID_BY_NUMBER[cid]
                cgg_spec = bridge_cgg._COMBINATOR_TABLE[cl_spec.symbol]
                self.assertEqual(cl_spec.const_id, cgg_spec.const_id)
                self.assertEqual(cl_spec.kernel_decl, cgg_spec.kernel_decl)
                self.assertEqual(cl_spec.group, cgg_spec.group)
                self.assertEqual(cl_spec.binary, cgg_spec.binary)
                self.assertEqual(rust_ids[cid], cl_spec.symbol.replace(".", ""))
                self.assertEqual(json_by_id[cid]["symbol"], cl_spec.symbol)

    def test_wall3_generators_min_gen_11_and_rt_vectors(self) -> None:
        gens = self.algebra["compositional_algebra"]["generators"]
        gen_ids = [g["id"] for g in gens]
        self.assertEqual(gen_ids, ["K_1", "K_2", "K_3", "K_4", "K_5", "K_6a", "K_6b", "K_6c"])
        self.assertEqual(list(cl.WALL3_ALGEBRA_SPEC), gen_ids)
        for g in gens:
            with self.subTest(generator=g["id"]):
                self.assertEqual(
                    cl.WALL3_ALGEBRA_SPEC[g["id"]]["padoa_theorem"],
                    g["m3_lean_theorem"],
                )

        # minimal_primitive_glyph_basis: 11 primitive glyphs
        min_gen = self.algebra["minimal_primitive_glyph_basis"]["min_gen_11"]
        self.assertEqual(len(min_gen), 11)
        for item in min_gen:
            glyph = item["glyph"]
            with self.subTest(min_gen_glyph=glyph):
                self.assertIn(glyph, lex.LEXICON)

        # RT-01..RT-22 role slot 23 -> 11 -> 8 alignment
        rt_vecs = self.algebra["role_stratum_taint_and_roundtrip"]["roundtrip_vectors"]
        self.assertEqual([v["id"] for v in rt_vecs], [f"RT-{i:02d}" for i in range(1, 23)])
        for vec in rt_vecs:
            with self.subTest(rt_id=vec["id"]):
                s23 = zg.RoleSlot(vec["role_slot_23"])
                s11 = zg.project_zh23_to_cgg11(s23)
                s8 = zg.project_zh23_to_kernel8(s23)
                self.assertEqual(s11.value, vec["role_slot_11"])
                self.assertEqual(s8.value, vec["role_slot_8"])
                sem_slot = bzg.role_slot_to_semantic_role(s23)
                self.assertIn(sem_slot, bridge_cgg._ROLE_TO_CGG11)

    def test_role_contraction_23_11_8_matches_rust_ir(self) -> None:
        rust_zh_block = re.search(r"pub enum ZhRoleSlot \{(.*?)\}", self.rust_src, re.S)
        self.assertIsNotNone(rust_zh_block)
        rust_zh_variants = re.findall(r"^\s+(\w+),", rust_zh_block.group(1), re.M)
        self.assertEqual(len(rust_zh_variants), 23)

        rust_cgg_block = re.search(r"pub enum RoleSlot \{(.*?)\}", self.rust_src, re.S)
        self.assertIsNotNone(rust_cgg_block)
        rust_cgg_variants = re.findall(r"^\s+(\w+),", rust_cgg_block.group(1), re.M)
        self.assertEqual(len(rust_cgg_variants), 11)

        self.assertEqual(len(cl.ROLE_CONTRACTION_TABLE), 11)
        covered_zh23: set[str] = set()
        for row in cl.ROLE_CONTRACTION_TABLE:
            for z in row["zh23"]:
                covered_zh23.add(z.value)
                c11 = cl.project_zh23_to_cgg11(z)
                k8 = cl.project_zh23_to_kernel8(z)
                self.assertEqual(c11, row["cgg11"])
                self.assertEqual(k8, row["kernel8"])
                self.assertEqual(cl.role_sub_tag(c11), row["sub_tag"])
                self.assertEqual(cl.restore_role_slot_11(k8, cl.role_sub_tag(c11)), c11)
        self.assertEqual(covered_zh23, {m.value for m in zg.RoleSlot})


class TestUnfoldingModesSplitsRule2AndSchools(unittest.TestCase):
    """UnfoldingMode, PositionalShiftMode, 当/常 splits, 28 F5 tokens, 否则, Rule 2, schools."""

    def test_eight_unfolding_modes_and_exemplars(self) -> None:
        self.assertEqual(len(cl.UnfoldingMode), 8)
        self.assertEqual(set(cl.UNFOLDING_MODE_SPECS), set(cl.UnfoldingMode))
        for mode, spec in cl.UNFOLDING_MODE_SPECS.items():
            with self.subTest(mode=mode.value):
                self.assertTrue(spec.unfolding_semantics)
                for cid in spec.const_ids:
                    self.assertIn(cid, cl.CONST_ID_BY_NUMBER)
                for sym in spec.combinator_symbols:
                    self.assertIn(sym, cl.CONST_ID_COMBINATORS)
                for ex in spec.exemplars:
                    base = "生" if ex == "生生" else ex
                    self.assertIn(base, lex.LEXICON)
                    entry = lex.lookup_lex(base)
                    self.assertIsNotNone(entry.unfolding_mode)
                    if ex != "生生":
                        self.assertEqual(entry.unfolding_mode, mode)

    def test_positional_shift_modes(self) -> None:
        self.assertEqual(
            [m.value for m in cl.PositionalShiftMode],
            ["none", "ming_dong", "yi_dong", "shi_dong"],
        )
        jun = lex.lookup_lex("君")
        self.assertIn(cl.PositionalShiftMode.MING_DONG, jun.supported_shifts)
        jun_verb = lex.specialize_positional_unfolding(jun, cl.PositionalShiftMode.MING_DONG)
        self.assertEqual(jun_verb.category, "NOUN_UNFOLD")
        self.assertEqual(jun_verb.senses[0]["positional_shift"], "名动")

        lao = lex.lookup_lex("老")
        self.assertIn(cl.PositionalShiftMode.YI_DONG, lao.supported_shifts)
        lao_put = lex.specialize_positional_unfolding(lao, cl.PositionalShiftMode.YI_DONG)
        self.assertEqual(lao_put.category, "VERB_PUTATIVE")
        self.assertEqual(lao_put.unfolding_mode, cl.UnfoldingMode.PROJECTING_NAMING)
        self.assertEqual(lao_put.senses[0]["positional_shift"], "意动")

        duan = lex.lookup_lex("断")
        self.assertIn(cl.PositionalShiftMode.SHI_DONG, duan.supported_shifts)
        duan_caus = lex.specialize_positional_unfolding(duan, cl.PositionalShiftMode.SHI_DONG)
        self.assertEqual(duan_caus.category, "DO_INTERVENE")
        self.assertEqual(duan_caus.senses[0]["positional_shift"], "使动")

    def test_dang_chang_splits_f5_temporal_and_fouze(self) -> None:
        self.assertEqual(set(cl.DANG_THREE_WAY_SPLIT), {"当[↔]", "当[now]", "当[O]"})
        self.assertEqual(set(cl.CHANG_THREE_WAY_SPLIT), {"常[恒]", "常[频]", "常[纲]"})
        self.assertEqual(len(cl.F5_TEMPORAL_LEXICON), 28)

        for tag, expected_stratum, expected_atom in (
            ("常@恒", "S1", "dao"),
            ("常@频", "S2", "ji"),
            ("常@纲", "S3", "wei"),
        ):
            with self.subTest(tag=tag):
                entry = lex.lookup_lex(tag)
                self.assertEqual(entry.stratum.value, expected_stratum)
                self.assertEqual(entry.senses[0]["time_atom"], expected_atom)
                self.assertIn(tag, cl.F5_TEMPORAL_LEXICON)

        self.assertEqual(cl.CLASSICAL_REDUCTIONS_WALL3["否则"], ("不", "然", "则"))
        r2_fouze = zg.classify_surface_token_rule2("否则")
        self.assertEqual(r2_fouze["rule2_tag"], "closed_reduction")
        self.assertEqual(r2_fouze["expansion"], ("不", "然", "则"))
        self.assertEqual(
            r2_fouze["lean_anchor"],
            "StructuralBasis.MinimalGenerators.fouze_iff_not_then",
        )

    def test_unmapped_yet_rule2_and_school_normalization(self) -> None:
        self.assertIn("如", cl.UNMAPPED_YET_GLYPHS)
        for frame in ("假如", "如果", "如何"):
            self.assertIn(frame, cl.UNMAPPED_YET_FRAMES)
        ru_entry = lex.lookup_lex("如")
        self.assertEqual(ru_entry.category, "UNMAPPED_YET")
        self.assertEqual(ru_entry.senses[0]["status"], "依然未知")
        kun_entry = lex.lookup_lex("鲲")
        self.assertEqual(kun_entry.category, "UNMAPPED_YET")
        self.assertEqual(kun_entry.senses[0]["status"], "依然未知")

        # VS Code package.json enum reconciled with CLI and lexicon
        pkg = json.loads(_VSCODE_PKG_PATH.read_text(encoding="utf-8"))
        vscode_schools = pkg["contributes"]["configuration"]["properties"]["daoli.school"]["enum"]
        normalized_vscode = [cl.normalize_school_name(s) for s in vscode_schools]
        self.assertEqual(len(vscode_schools), 12)
        self.assertTrue(set(normalized_vscode).issuperset({"neutral", "daoist", "mozi", "cgg"}))
        self.assertTrue(set(normalized_vscode).issubset(cl.CANONICAL_SCHOOLS))
        self.assertEqual(set(normalized_vscode), cl.CANONICAL_SCHOOLS)
        self.assertEqual(cl.normalize_school_name("mohist"), "mozi")
        self.assertEqual(cl.normalize_school_name("daodejing"), "daoist")
        self.assertEqual(cl.normalize_school_name("zhidao"), "cgg")
        self.assertEqual(cl.normalize_school_name("shengsheng"), "cgg")
        self.assertEqual(cl.normalize_school_name("legalist"), "legalist")
        self.assertEqual(cl.normalize_school_name("zuozhuan"), "zuozhuan")
        self.assertEqual(cl.normalize_school_name("paleography"), "paleography")
        self.assertEqual(cl.normalize_school_name(None), "neutral")

        # Normalized school lookup preserves disambiguation across aliases
        self.assertEqual(lex.lookup_lex("止", context_school="mohist").senses[0]["sense_tag"], "止@Mozi")
        self.assertEqual(lex.lookup_lex("循", context_school="zhidao").senses[0]["sense_tag"], "循@CGG")
        self.assertEqual(lex.lookup_lex("生", context_school="shengsheng").stratum.value, "S3")

    def test_multi_fiber_operators_dang_qie_jin_dang_and_open_locus_leaks(self) -> None:
        # 1. `当且仅当` is closed S1 IFF, never a homograph leak
        iff_entry = cl.CANONICAL_LEXICON_BY_GLYPH["当且仅当"]
        self.assertEqual(iff_entry.stratum, "S1")
        self.assertEqual(iff_entry.category, "PARTICLE_IFF")
        self.assertIn("当且仅当", cl.DANG_SAFE_WORDS)
        self.assertEqual(cl.detect_unsplit_homographs("甲当且仅当乙。"), [])
        self.assertEqual(cl.detect_bare_homograph_leaks("甲当且仅当乙。"), [])

        # 2. Framed `当`/`常` stay clean; bare unframed `当`/`常` emit OPEN-LOCUS-MULTI-FIBER / 缺
        for clean in ("当今", "当下", "担当", "常稳", "恒常", "非常道", "既欲不坠，当抓古松"):
            with self.subTest(clean=clean):
                self.assertEqual(cl.detect_bare_homograph_leaks(clean), [])

        dang_bare = cl.detect_bare_homograph_leaks("当。")
        self.assertEqual(len(dang_bare), 1)
        self.assertEqual(dang_bare[0]["code"], "OPEN-LOCUS-MULTI-FIBER")
        self.assertEqual(dang_bare[0]["token"], "当")
        self.assertEqual(dang_bare[0]["epistemic_status"], "缺")
        self.assertEqual(dang_bare[0]["status"], "UNDECIDED_UNMAPPED_YET")
        self.assertEqual(dang_bare[0]["allowed_splits"], ("当@即", "当@今", "当@应"))

        chang_bare = cl.detect_bare_homograph_leaks("道常守之。")
        self.assertEqual(len(chang_bare), 1)
        self.assertEqual(chang_bare[0]["code"], "OPEN-LOCUS-MULTI-FIBER")
        self.assertEqual(chang_bare[0]["token"], "常")
        self.assertEqual(chang_bare[0]["epistemic_status"], "缺")
        self.assertEqual(chang_bare[0]["allowed_splits"], ("常@恒", "常@频", "常@纲"))

        # 3. Complete multi-fiber metadata exported for 当、常、欲、敢、应、宜、勿、莫
        expected_glyphs = ("当", "常", "欲", "敢", "应", "宜", "勿", "莫")
        self.assertEqual(cl.MULTI_FIBER_OPERATOR_GLYPHS, expected_glyphs)
        self.assertEqual(tuple(cl.MULTI_FIBER_OPERATORS.keys()), expected_glyphs)
        for g in expected_glyphs:
            with self.subTest(glyph=g):
                meta = cl.get_multi_fiber_metadata(g)
                self.assertIsNotNone(meta)
                self.assertEqual(meta["glyph"], g)
                self.assertEqual(set(meta["layers"]), {"S1", "S2", "法", "S3"})
                self.assertTrue(meta["has_s1_fiber"])
                self.assertTrue(meta["has_s2_fiber"])
                self.assertTrue(meta["has_fa_fiber"])
                self.assertTrue(meta["has_s3_fiber"])
                self.assertTrue(meta["s3_forbid_lean_anchors"])
                self.assertEqual(meta["s3_lean_anchors"], ())
                s3_senses = meta["senses_by_layer"]["S3"]
                self.assertTrue(s3_senses)
                for s in s3_senses:
                    self.assertTrue(s.get("forbid_lean_anchors"))
                    self.assertEqual(tuple(s.get("lean_anchors", ())), ())

    def test_m7a1_owned_files_zero_assert_and_zero_float_literals(self) -> None:
        owned = (
            _REPO_ROOT / "daoli" / "canonical_lexicon.py",
            _ZH_GRAMMAR_PATH,
            _REPO_ROOT / "daoli" / "semantic_compiler" / "lexicon.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "bridge_zh_grammar.py",
            Path(__file__).resolve(),
        )
        for py_path in owned:
            with self.subTest(path=py_path.name):
                tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [])
                self.assertEqual(floats, [])


if __name__ == "__main__":
    unittest.main()
