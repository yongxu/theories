"""Comprehensive unit, property, hygiene, and live-WASM tests for IdiomaticZhCodec."""
from __future__ import annotations

import ast
from dataclasses import replace
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

TESTS_DIR = Path(__file__).resolve().parent
CLASSICAL_DIR = TESTS_DIR.parent
REPO_ROOT = CLASSICAL_DIR.parent.parent
CODEC_PATH = CLASSICAL_DIR / "discourse" / "codecs" / "idiomatic_zh_codec.py"
PARITY_PATH = CLASSICAL_DIR / "discourse" / "idiomatic_parity.py"
REPORT_PATH = CLASSICAL_DIR / "discourse" / "IDIOMATIC_COMPARISON.zh.md"

if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from discourse.articulation import UnresolvedOmissionError, WallViolationError  # noqa: E402
from discourse.codecs.comp_zh_codec import CompZhCodec  # noqa: E402
from discourse.codecs.idiomatic_zh_codec import (  # noqa: E402
    ALT_IDIOMATIC_ZH_TABLE,
    DEFAULT_IDIOMATIC_ZH_TABLE,
    M1_ALT_IDIOMATIC_TABLE,
    M1_DEFAULT_IDIOMATIC_TABLE,
    IdiomaticZhCodec,
    table_all_chars,
    validate_idiomatic_table,
)
from discourse.codecs.protocol import CodecConsistencyError, CodecError  # noqa: E402
from discourse.compositional import (  # noqa: E402
    SYM_ACT, SYM_ACT_NOW, SYM_DIST, SYM_FAST, SYM_HARM, SYM_META, SYM_NOW,
    SYM_OBS, SYM_PRED_P, SYM_PRED_Q, SYM_REL_R, SYM_SAFE, SYM_SIT, SYM_TRIAL,
    SYM_UNIT_TRUTH, CompBinaryCodec, CompOp, CompWorld, OmitReason,
    T_ALL, T_APP, T_CONJ, T_EQ, T_EX, T_LVL, T_NOT, T_OMIT, T_REF, T_STEP,
    T_SYM, T_WALL, Term, elaborate_comp, emit_at_wall, eval_comp,
)
from discourse.m1_live_bridge import (  # noqa: E402
    _M1_MUTATION_SPECS,
    M1_ALT_ZH_TABLE,
    M1_CLAIMS,
    M1_DEFAULT_ZH_TABLE,
    _mutate_binary_sym,
    _mutate_binary_wall,
    elaborate_m1_to_mirror_input,
    invoke_live_wasm,
)
from discourse.semantics import WallTag  # noqa: E402

_SIDECAR_NEEDLE = "; " + "@bridge"
_ARCHIVE_NEEDLE = "hist" + "ory/"
_ALT_M1_SWAPS: dict[str, tuple[tuple[str, str], ...]] = {
    "ad1_rev_flip": (("绝还", "许还"),),
    "ad1_prov_flip": (("客侧", "枢中"),),
    "ad1_allow_to_breach": (("留", "删"), ("浮笺", "稽簿")),
    "snow_crab_eff_only_stays_blocked": (("删", "留"),),
    "snow_crab_eff_and_prov_flip": (("删", "留"), ("客侧", "枢中")),
    "brake_wall_promote": (("欲", "法"),),
}


def _has_cjk(text: str) -> bool:
    return any("\u4e00" <= ch <= "\u9fff" for ch in text)


def _forall_exists(x: int, y: int, z: int) -> Term:
    return T_ALL(T_SYM(x), T_LVL(1, T_EX(T_SYM(y), T_APP(T_APP(T_SYM(z), T_REF(1)), T_REF(0)))))


def _exists_forall(y: int, z: int, x: int) -> Term:
    return T_LVL(1, T_EX(T_SYM(y), T_ALL(T_SYM(x), T_APP(T_APP(T_SYM(z), T_REF(0)), T_REF(1)))))


def _obs_pattern(x: int, y: int, *, evidential: bool, split: bool) -> Term:
    eq_y = T_EQ(T_APP(T_SYM(y), T_REF(1)), T_APP(T_SYM(y), T_REF(0)))
    core = T_LVL(1, T_EX(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_SIT), T_CONJ(
        T_EQ(T_APP(T_SYM(x), T_REF(1)), T_APP(T_SYM(x), T_REF(0))),
        T_NOT(eq_y) if split else eq_y,
    )))))
    return T_WALL(WallTag.S2_YAN, core) if evidential else core


def _random_term(rng: random.Random, depth: int, bound: int) -> Term:
    if depth <= 0:
        choices = [CompOp.SYM, CompOp.OMIT] + ([CompOp.REF] if bound > 0 else [])
        op = rng.choice(choices)
        if op == CompOp.REF:
            return T_REF(rng.randrange(bound))
        if op == CompOp.OMIT:
            return T_OMIT(rng.randrange(6))
        return T_SYM(rng.choice(list(range(20)) + [45, 50]))
    op = rng.choice([
        CompOp.APP, CompOp.ALL, CompOp.EX, CompOp.LVL,
        CompOp.CONJ, CompOp.NOT, CompOp.EQ, CompOp.STEP, CompOp.WALL,
    ])
    if op == CompOp.LVL:
        return T_LVL(rng.randrange(13), _random_term(rng, depth - 1, bound))
    if op == CompOp.WALL:
        return T_WALL(rng.choice(list(WallTag)), _random_term(rng, depth - 1, bound))
    if op == CompOp.NOT:
        return T_NOT(_random_term(rng, depth - 1, bound))
    if op in (CompOp.ALL, CompOp.EX):
        return Term(op, None, (_random_term(rng, depth - 1, bound), _random_term(rng, depth - 1, bound + 1)))
    return Term(op, None, (_random_term(rng, depth - 1, bound), _random_term(rng, depth - 1, bound)))


class TestIdiomaticZhHygieneAndTables(unittest.TestCase):
    def test_hard_loc_budget(self) -> None:
        lines = CODEC_PATH.read_text(encoding="utf-8").splitlines()
        self.assertLessEqual(len(lines), 450, f"idiomatic_zh_codec.py has {len(lines)} lines > 450")

    def test_ast_hygiene_zero_cjk_in_functions_zero_floats_zero_asserts(self) -> None:
        source = CODEC_PATH.read_text(encoding="utf-8")
        self.assertNotIn(_SIDECAR_NEEDLE, source)
        self.assertNotIn(_ARCHIVE_NEEDLE, source)
        tree = ast.parse(source, filename=str(CODEC_PATH))

        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "bare assert forbidden in library codec")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, "float constant forbidden in library codec")
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
                        self.assertFalse(
                            _has_cjk(sub.value),
                            f"CJK char {sub.value!r} found inside function {node.name}",
                        )

    def test_exported_tables_valid_and_zero_overlap(self) -> None:
        for table in (
            DEFAULT_IDIOMATIC_ZH_TABLE,
            ALT_IDIOMATIC_ZH_TABLE,
            M1_DEFAULT_IDIOMATIC_TABLE,
            M1_ALT_IDIOMATIC_TABLE,
        ):
            self.assertEqual(validate_idiomatic_table(table), [], f"table {table.name} invalid")

        self.assertEqual(
            table_all_chars(DEFAULT_IDIOMATIC_ZH_TABLE) & table_all_chars(ALT_IDIOMATIC_ZH_TABLE),
            frozenset(),
        )
        self.assertEqual(
            table_all_chars(M1_DEFAULT_IDIOMATIC_TABLE) & table_all_chars(M1_ALT_IDIOMATIC_TABLE),
            frozenset(),
        )
        self.assertEqual(M1_DEFAULT_IDIOMATIC_TABLE.base, M1_DEFAULT_ZH_TABLE)
        self.assertEqual(M1_ALT_IDIOMATIC_TABLE.base, M1_ALT_ZH_TABLE)


class TestIdiomaticZhPatternsAndParity(unittest.TestCase):
    def setUp(self) -> None:
        self.zh = IdiomaticZhCodec(DEFAULT_IDIOMATIC_ZH_TABLE)
        self.alt = IdiomaticZhCodec(ALT_IDIOMATIC_ZH_TABLE)
        self.raw = CompZhCodec()
        self.bn = CompBinaryCodec()

    def _assert_all_codecs_agree(self, term: Term, expected_pattern: str, expected_zh: str | None = None) -> None:
        zh_s = self.zh.encode(term)
        alt_s = self.alt.encode(term)
        raw_s = self.raw.encode(term)
        bin_s = self.bn.encode(term)

        self.assertEqual(self.zh.matched_pattern(term), expected_pattern)
        self.assertEqual(self.alt.matched_pattern(term), expected_pattern)
        if expected_zh is not None:
            self.assertEqual(zh_s, expected_zh)
        self.assertEqual(self.zh.all_chars() & self.alt.all_chars(), frozenset())

        t_zh = self.zh.decode(zh_s)
        t_alt = self.alt.decode(alt_s)
        t_raw = self.raw.decode(raw_s)
        t_bin = self.bn.decode(bin_s)
        self.assertEqual(t_zh, term)
        self.assertEqual(t_alt, term)
        self.assertEqual(t_raw, term)
        self.assertEqual(t_bin, term)
        self.assertEqual(self.bn.encode(t_zh), bin_s)

        e_zh = elaborate_comp(t_zh, fail_on_missing_level=False)
        e_alt = elaborate_comp(t_alt, fail_on_missing_level=False)
        e_raw = elaborate_comp(t_raw, fail_on_missing_level=False)
        e_bin = elaborate_comp(t_bin, fail_on_missing_level=False)
        self.assertEqual(e_zh.digest_sha256, e_alt.digest_sha256)
        self.assertEqual(e_zh.digest_sha256, e_raw.digest_sha256)
        self.assertEqual(e_zh.digest_sha256, e_bin.digest_sha256)

    def test_m0_target_renderings_and_parity(self) -> None:
        self._assert_all_codecs_agree(_forall_exists(SYM_SIT, SYM_ACT, SYM_SAFE), "forall_exists", "各境皆有策可全。")
        self._assert_all_codecs_agree(_exists_forall(SYM_ACT, SYM_SAFE, SYM_SIT), "exists_forall", "有一策可全诸境。")
        self._assert_all_codecs_agree(_obs_pattern(SYM_OBS, SYM_HARM, evidential=False, split=True), "obs_split", "同见而异害。")
        self._assert_all_codecs_agree(_obs_pattern(SYM_OBS, SYM_HARM, evidential=True, split=True), "obs_split", "尝同见而异害。")
        self._assert_all_codecs_agree(_obs_pattern(SYM_OBS, SYM_HARM, evidential=False, split=False), "obs_same", "同见而同害。")
        self._assert_all_codecs_agree(_obs_pattern(SYM_OBS, SYM_HARM, evidential=True, split=False), "obs_same", "尝同见而同害。")

    def test_unseen_parameterized_triples(self) -> None:
        self._assert_all_codecs_agree(_forall_exists(SYM_PRED_P, SYM_PRED_Q, SYM_REL_R), "forall_exists", "各甲皆有乙可关。")
        self._assert_all_codecs_agree(_exists_forall(SYM_PRED_Q, SYM_REL_R, SYM_PRED_P), "exists_forall", "有一乙可关诸甲。")
        self._assert_all_codecs_agree(_obs_pattern(SYM_PRED_P, SYM_PRED_Q, evidential=False, split=True), "obs_split", "同甲而异乙。")
        self._assert_all_codecs_agree(_obs_pattern(SYM_PRED_P, SYM_PRED_Q, evidential=True, split=False), "obs_same", "尝同甲而同乙。")
        guarded = T_CONJ(
            T_WALL(WallTag.U_WEI, T_NOT(T_APP(T_SYM(SYM_DIST), T_SYM(SYM_PRED_P)))),
            T_WALL(WallTag.S3_YUAN, T_APP(T_SYM(SYM_FAST), T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW)))),
        )
        self._assert_all_codecs_agree(guarded, "guarded_stance", "未辨其甲，愿速续今行。")
        dom_lvl2 = T_LVL(2, T_EX(T_SYM(SYM_META), T_SYM(SYM_UNIT_TRUTH)))
        self._assert_all_codecs_agree(dom_lvl2, "exist_in_domain", "二阶之有甲属元使真。")
        dom_lvl12 = T_LVL(12, T_EX(T_SYM(SYM_TRIAL), T_SYM(SYM_UNIT_TRUTH)))
        self._assert_all_codecs_agree(dom_lvl12, "exist_in_domain")

    def test_fallback_for_non_right_assoc_and_unmapped_sym(self) -> None:
        left_assoc = T_WALL(WallTag.S2_YAN, T_CONJ(
            T_CONJ(T_APP(T_SYM(SYM_PRED_P), T_SYM(SYM_PRED_Q)), T_APP(T_SYM(SYM_REL_R), T_SYM(SYM_NOW))),
            T_APP(T_SYM(SYM_OBS), T_SYM(SYM_HARM)),
        ))
        self._assert_all_codecs_agree(left_assoc, "raw_fallback")
        self._assert_all_codecs_agree(_forall_exists(99, SYM_ACT, SYM_SAFE), "raw_fallback")
        self._assert_all_codecs_agree(T_EX(T_SYM(99), T_SYM(SYM_UNIT_TRUTH)), "raw_fallback")

    def test_50_random_finite_models_eval_parity(self) -> None:
        rng = random.Random(20261219)
        t_ae = _forall_exists(SYM_SIT, SYM_ACT, SYM_SAFE)
        t_ea = _exists_forall(SYM_ACT, SYM_SAFE, SYM_SIT)
        t_split = _obs_pattern(SYM_OBS, SYM_HARM, evidential=True, split=True)
        t_same = _obs_pattern(SYM_OBS, SYM_HARM, evidential=False, split=False)

        for idx in range(50):
            n_s = rng.randint(3, 6)
            n_a = rng.randint(3, 6)
            sits = tuple(f"s{i}" for i in range(n_s))
            acts = tuple(f"a{j}" for j in range(n_a))
            obs = {s: rng.randrange(2) for s in sits}
            safe = {(s, a): rng.choice((True, False)) for s in sits for a in acts}
            world = CompWorld(name=f"rand-{idx}", situations=sits, actions=acts, obs_partition=obs, safe_pred=safe)
            for term in (t_ae, t_ea, t_split, t_same):
                decoded = (
                    self.zh.decode(self.zh.encode(term)),
                    self.alt.decode(self.alt.encode(term)),
                    self.raw.decode(self.raw.encode(term)),
                    self.bn.decode(self.bn.encode(term)),
                )
                vals = [eval_comp(d, world) for d in decoded]
                self.assertTrue(all(v == vals[0] for v in vals), f"eval mismatch on model {idx}")

    def test_50_random_deep_terms_roundtrip(self) -> None:
        rng = random.Random(99887766)
        for _ in range(50):
            term = _random_term(rng, depth=4, bound=0)
            zh_s, alt_s = self.zh.encode(term), self.alt.encode(term)
            self.assertEqual(self.zh.decode(zh_s), term)
            self.assertEqual(self.alt.decode(alt_s), term)
            self.assertEqual(self.bn.encode(self.zh.decode(zh_s)), self.bn.encode(term))


class TestIdiomaticZhLiveM1AndNegatives(unittest.TestCase):
    def setUp(self) -> None:
        self.m1_zh = IdiomaticZhCodec(M1_DEFAULT_IDIOMATIC_TABLE)
        self.m1_alt = IdiomaticZhCodec(M1_ALT_IDIOMATIC_TABLE)
        self.bn = CompBinaryCodec()

    def test_all_4_live_m1_claims_and_6_mutations(self) -> None:
        by_id: dict[str, dict[str, object]] = {}
        for cid, _title, _anchor, term in M1_CLAIMS:
            zh_s = self.m1_zh.encode(term)
            alt_s = self.m1_alt.encode(term)
            bin_s = self.bn.encode(term)
            self.assertEqual(self.m1_zh.matched_pattern(term), "claim_record")
            self.assertEqual(self.m1_alt.matched_pattern(term), "claim_record")
            self.assertNotIn(_SIDECAR_NEEDLE, zh_s)
            self.assertNotIn(_SIDECAR_NEEDLE, alt_s)

            t_zh = self.m1_zh.decode(zh_s)
            t_alt = self.m1_alt.decode(alt_s)
            t_bin = self.bn.decode(bin_s)
            self.assertEqual(t_zh, term)
            self.assertEqual(t_alt, term)
            self.assertEqual(t_bin, term)

            e_zh = elaborate_comp(t_zh, fail_on_missing_level=False)
            e_alt = elaborate_comp(t_alt, fail_on_missing_level=False)
            e_bin = elaborate_comp(t_bin, fail_on_missing_level=False)
            self.assertEqual(e_zh.digest_sha256, e_alt.digest_sha256)
            self.assertEqual(e_zh.digest_sha256, e_bin.digest_sha256)

            wasm_zh = invoke_live_wasm(elaborate_m1_to_mirror_input(t_zh))
            wasm_alt = invoke_live_wasm(elaborate_m1_to_mirror_input(t_alt))
            self.assertTrue(wasm_zh["verified"])
            self.assertTrue(wasm_zh["integrity_verified"])
            self.assertEqual(wasm_zh["derived_status"], wasm_alt["derived_status"])
            self.assertEqual(wasm_zh["derived_airgap_cut_status"], wasm_alt["derived_airgap_cut_status"])
            self.assertEqual(wasm_zh["locks"]["lock_a_sha"], wasm_alt["locks"]["lock_a_sha"])
            self.assertEqual(wasm_zh["locks"]["lock_av_sha"], wasm_alt["locks"]["lock_av_sha"])
            self.assertEqual(wasm_zh["locks"]["lock_b_sha"], wasm_alt["locks"]["lock_b_sha"])

            if cid == "constitutional_brake":
                with self.assertRaises(WallViolationError) as ctx:
                    emit_at_wall(t_zh, WallTag.S1_LI)
                self.assertEqual(ctx.exception.code, "W2_YUAN_CANNOT_BE_LI")

            by_id[cid] = {
                "zh": zh_s, "alt": alt_s, "binary": bin_s,
                "derived_status": wasm_zh["derived_status"],
                "wall": e_zh.wall.value,
            }

        w_bits = ("00", "01", "10", "11")
        for mid, cid, kind, zh_swaps, sym_swaps, exp_before, exp_after in _M1_MUTATION_SPECS:
            base = by_id[cid]
            zh_mut = str(base["zh"])
            alt_mut = str(base["alt"])
            bin_mut = str(base["binary"])
            for o, n in zh_swaps:
                zh_mut = zh_mut.replace(o, n, 1)
            for o, n in _ALT_M1_SWAPS[mid]:
                alt_mut = alt_mut.replace(o, n, 1)

            if kind == "sym":
                for s_old, s_new in sym_swaps:
                    bin_mut = _mutate_binary_sym(bin_mut, s_old, s_new)
                t_zm = self.m1_zh.decode(zh_mut)
                t_am = self.m1_alt.decode(alt_mut)
                t_bm = self.bn.decode(bin_mut)
                self.assertEqual(t_zm, t_am, mid)
                self.assertEqual(t_zm, t_bm, mid)
                self.assertEqual(base["derived_status"], exp_before, mid)
                wm_zh = invoke_live_wasm(elaborate_m1_to_mirror_input(t_zm))
                wm_alt = invoke_live_wasm(elaborate_m1_to_mirror_input(t_am))
                self.assertEqual(wm_zh["derived_status"], exp_after, mid)
                self.assertEqual(wm_alt["derived_status"], exp_after, mid)
            else:
                for s_old, s_new in sym_swaps:
                    bin_mut = _mutate_binary_wall(bin_mut, w_bits[s_old], w_bits[s_new])
                t_zm = self.m1_zh.decode(zh_mut)
                t_am = self.m1_alt.decode(alt_mut)
                t_bm = self.bn.decode(bin_mut)
                self.assertEqual(t_zm, t_am, mid)
                self.assertEqual(t_zm, t_bm, mid)
                self.assertEqual(base["wall"], exp_before, mid)
                for mutated in (t_zm, t_am, t_bm):
                    with self.assertRaises(WallViolationError) as ctx:
                        elaborate_comp(mutated)
                    self.assertEqual(f"WallViolationError:{ctx.exception.code}", exp_after, mid)

    def test_negative_fail_closed_and_missing_level(self) -> None:
        zh = IdiomaticZhCodec(DEFAULT_IDIOMATIC_ZH_TABLE)
        bad_inputs = (
            "",
            "   ",
            "。",
            "各境皆有策可全",
            "各境皆 有策可全。",
            "各境皆有策可全。多",
            "各境皆有策可全。。",
            "各境皆。",
            "同甲而乙。",
            "未辨其甲。",
            "未知：式操、务转。",
            "验：式操。",
            "验：式操、、务转。",
            "直：。",
            "直：非。",
        )
        for bad in bad_inputs:
            with self.assertRaises(CodecError, msg=f"expected CodecError for {bad!r}"):
                zh.decode(bad)

        unleveled = zh.decode("有甲属试使真。")
        self.assertEqual(unleveled, T_EX(T_SYM(SYM_TRIAL), T_SYM(SYM_UNIT_TRUTH)))
        elab = elaborate_comp(unleveled, fail_on_missing_level=False)
        self.assertIn(OmitReason.MISSING_LEVEL, elab.gaps)
        with self.assertRaises(UnresolvedOmissionError):
            elaborate_comp(unleveled, fail_on_missing_level=True)

        bad_tables = (
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, comma="；"),
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, one_marker="甲"),
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, split_conj="而", same_conj="而同"),
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, evidential_obs="同"),
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, raw_prefix="验："),
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, forall_scope=" "),
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, forall_scope="皆、"),
            replace(DEFAULT_IDIOMATIC_ZH_TABLE, period="境"),
        )
        for bt in bad_tables:
            self.assertTrue(validate_idiomatic_table(bt), f"expected validation error for {bt}")
            with self.assertRaises(CodecConsistencyError):
                IdiomaticZhCodec(bt)


class TestIdiomaticParityRunner(unittest.TestCase):
    def test_parity_runner_loc_budget(self) -> None:
        lines = PARITY_PATH.read_text(encoding="utf-8").splitlines()
        self.assertLessEqual(len(lines), 260, f"idiomatic_parity.py has {len(lines)} lines > 260")

    def test_parity_check_deterministic_report_and_json(self) -> None:
        proc_check = subprocess.run(
            [sys.executable, "-B", "-O", str(PARITY_PATH), "--check"],
            cwd=str(REPO_ROOT), capture_output=True, text=True, check=False,
        )
        self.assertEqual(proc_check.returncode, 0, proc_check.stdout + proc_check.stderr)
        self.assertIn("all_ok=True report_ok=True", proc_check.stdout)

        proc_json = subprocess.run(
            [sys.executable, "-B", "-O", str(PARITY_PATH), "--json"],
            cwd=str(REPO_ROOT), capture_output=True, text=True, check=False,
        )
        self.assertEqual(proc_json.returncode, 0, proc_json.stderr)
        data = json.loads(proc_json.stdout)
        self.assertTrue(data["all_ok"])
        self.assertTrue(data["tables"]["ok"])
        self.assertEqual(data["tables"]["kraft_sum"], "1/1")
        self.assertTrue(data["tables"]["is_prefix_free"])
        self.assertEqual(data["random"]["eval_passed"], 50)
        self.assertEqual(data["random"]["deep_passed"], 50)
        self.assertEqual(len(data["m1_claims"]), 4)
        self.assertEqual(len(data["mutations"]), 6)
        self.assertFalse(data["scope"]["rust_formal_refinement_proved"])
        self.assertEqual(data["scope"]["human_blind_readability"], "PENDING_REN_BLIND_TRIAL")

        from discourse.idiomatic_parity import render_report_zh  # noqa: E402
        self.assertEqual(REPORT_PATH.read_text(encoding="utf-8"), render_report_zh(data))


if __name__ == "__main__":
    unittest.main()
