#!/usr/bin/env python3
"""Non-triviality proofs and tests for the 12-op Kraft-1 compositional Layer-1 kernel.

Stdlib unittest only; zero floats, zero bare asserts (safe under python3 -B -O).
"""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import random
import sys
import unittest

CLASSICAL_DIR = Path(__file__).resolve().parent.parent
DISCOURSE_DIR = CLASSICAL_DIR / "discourse"
if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))

from discourse.articulation import (  # noqa: E402
    M0_SAMPLE_STREAMS,
    LibraryContext,
    ScopeError,
    UnresolvedOmissionError,
    WallViolationError,
    elaborate,
)
from discourse.codecs.protocol import CodecError  # noqa: E402
from discourse.compositional import (  # noqa: E402
    ALT_COMP_ZH_TABLE,
    DEFAULT_COMP_ZH_TABLE,
    SYM_ACT,
    SYM_ACT_NOW,
    SYM_BRIDGE,
    SYM_DIFF,
    SYM_DIST,
    SYM_HARM,
    SYM_HOLD,
    SYM_NOW,
    SYM_OBS,
    SYM_PRED_P,
    SYM_PRED_Q,
    SYM_REL_R,
    SYM_SAFE,
    SYM_SIT,
    SYM_STEP_OK,
    SYM_TRIAL,
    CompBinaryCodec,
    CompWorld,
    CompZhCodec,
    OmitReason,
    T_ALL,
    T_APP,
    T_CONJ,
    T_EQ,
    T_EX,
    T_LVL,
    T_NOT,
    T_OMIT,
    T_REF,
    T_STEP,
    T_SYM,
    T_WALL,
    Term,
    elaborate_comp,
    emit_at_wall,
    eval_comp,
    is_prefix_free,
    kraft_sum,
    lower_to_compositional,
)
from discourse.semantics import CANONICAL_MODELS, WallTag, eval_formula  # noqa: E402


def _make_random_worlds(count: int, seed: int = 20261219) -> list[CompWorld]:
    rng = random.Random(seed)
    worlds: list[CompWorld] = []
    for idx in range(count):
        n_s = rng.randint(3, 5)
        n_a = rng.randint(3, 5)
        sits = tuple(f"s{i}" for i in range(n_s))
        acts = tuple(f"a{j}" for j in range(n_a))
        obs_labels = [f"o{k}" for k in range(rng.randint(1, n_s))]
        obs = {s: rng.choice(obs_labels) for s in sits}
        safe = {(s, a): rng.choice((True, False)) for s in sits for a in acts}
        step_fn = {(s, a): rng.choice(sits) for s in sits for a in acts}
        pred_p = {s: rng.choice((True, False)) for s in sits}
        pred_q = {a: rng.choice((True, False)) for a in acts}
        rel_r = {(s, a): rng.choice((True, False)) for s in sits for a in acts}
        no_split = all(
            safe[(s0, a)] == safe[(s1, a)]
            for s0 in sits for s1 in sits if obs[s0] == obs[s1]
            for a in acts
        )
        worlds.append(
            CompWorld(
                name=f"RAND_{idx}",
                situations=sits,
                actions=acts,
                obs_partition=obs,
                safe_pred=safe,
                step_fn=step_fn,
                unary_preds={SYM_PRED_P: pred_p, SYM_PRED_Q: pred_q},
                binary_preds={SYM_REL_R: rel_r},
                domains={SYM_TRIAL: ("t0", "t1")},
                constants={SYM_NOW: sits[0], SYM_ACT_NOW: acts[0]},
                bridge_holds=no_split,
            )
        )
    return worlds


def _unseen_depth3_formulas() -> dict[str, Term]:
    # Flipped depth-3: forall s. exists a. forall s'. (safe(s,a) /\ (R(s',a) -> P(s')))
    d3_all_ex_all = T_ALL(
        T_SYM(SYM_SIT),
        T_LVL(1, T_EX(
            T_SYM(SYM_ACT),
            T_ALL(
                T_SYM(SYM_SIT),
                T_CONJ(
                    T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(2)), T_REF(1)),
                    T_NOT(T_CONJ(
                        T_APP(T_APP(T_SYM(SYM_REL_R), T_REF(0)), T_REF(1)),
                        T_NOT(T_APP(T_SYM(SYM_PRED_P), T_REF(0))),
                    )),
                ),
            ),
        )),
    )
    # Flipped depth-3: exists a. forall s. exists s'. (safe(s,a) /\ Q(a) /\ obs(s)=obs(s'))
    d3_ex_all_ex = T_LVL(1, T_EX(
        T_SYM(SYM_ACT),
        T_ALL(
            T_SYM(SYM_SIT),
            T_LVL(1, T_EX(
                T_SYM(SYM_SIT),
                T_CONJ(
                    T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(1)), T_REF(2)),
                    T_CONJ(
                        T_APP(T_SYM(SYM_PRED_Q), T_REF(2)),
                        T_EQ(T_APP(T_SYM(SYM_OBS), T_REF(1)), T_APP(T_SYM(SYM_OBS), T_REF(0))),
                    ),
                ),
            )),
        ),
    ))
    # Chained STEP + CONJ + NOT + EQ (depth 3 with transition function)
    chained_step = T_WALL(
        WallTag.S2_YAN,
        T_ALL(
            T_SYM(SYM_SIT),
            T_LVL(1, T_EX(
                T_SYM(SYM_ACT),
                T_CONJ(
                    T_APP(T_SYM(SYM_STEP_OK), T_STEP(T_REF(1), T_REF(0))),
                    T_NOT(T_EQ(
                        T_APP(T_SYM(SYM_OBS), T_STEP(T_REF(1), T_REF(0))),
                        T_APP(T_SYM(SYM_OBS), T_REF(1)),
                    )),
                ),
            )),
        ),
    )
    # Depth-4 nested de Bruijn reference exercising REF(2) and REF(3)
    deep_ref = T_ALL(
        T_SYM(SYM_SIT),
        T_ALL(
            T_SYM(SYM_ACT),
            T_ALL(
                T_SYM(SYM_SIT),
                T_ALL(
                    T_SYM(SYM_ACT),
                    T_CONJ(
                        T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(3)), T_REF(2)),
                        T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(1)), T_REF(0)),
                    ),
                ),
            ),
        ),
    )
    return {
        "d3_all_ex_all": d3_all_ex_all,
        "d3_ex_all_ex": d3_ex_all_ex,
        "chained_step": chained_step,
        "deep_ref4": deep_ref,
    }


class TestCompositionalKernel(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.zh = CompZhCodec(DEFAULT_COMP_ZH_TABLE)
        cls.alt = CompZhCodec(ALT_COMP_ZH_TABLE)
        cls.bn = CompBinaryCodec()
        cls.random_worlds = _make_random_worlds(60)

    def test_kraft_one_zero_cjk_core_and_zero_char_overlap(self) -> None:
        self.assertEqual(kraft_sum(), Fraction(1, 1))
        self.assertTrue(is_prefix_free())
        self.assertEqual(sorted(self.zh.all_chars() & self.alt.all_chars()), [])

        comp_path = DISCOURSE_DIR / "compositional.py"
        src = comp_path.read_text(encoding="utf-8")
        cjk_chars = [ch for ch in src if "\u4e00" <= ch <= "\u9fff"]
        self.assertEqual(cjk_chars, [], "Layer-1 compositional.py must contain zero CJK chars")

        tree = ast.parse(src, filename=str(comp_path))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert)
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float)

    def test_seed_crystal_section_2_2_exact_bitstrings_and_zh(self) -> None:
        cases = (
            (
                T_ALL(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_ACT), T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(1)), T_REF(0))))),
                "0110010100110100000110010010001110000100000",
                "各境一阶有策施施全次近",
                WallTag.S1_LI,
            ),
            (
                T_LVL(1, T_EX(T_SYM(SYM_ACT), T_ALL(T_SYM(SYM_SIT), T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(0)), T_REF(1))))),
                "1001101000001100110010010010001110000000010",
                "一阶有策各境施施全近次",
                WallTag.S1_LI,
            ),
            (
                T_WALL(WallTag.S2_YAN, T_LVL(1, T_EX(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_SIT), T_CONJ(
                    T_EQ(T_APP(T_SYM(SYM_OBS), T_REF(1)), T_APP(T_SYM(SYM_OBS), T_REF(0))),
                    T_NOT(T_EQ(T_APP(T_SYM(SYM_HARM), T_REF(1)), T_APP(T_SYM(SYM_HARM), T_REF(0)))),
                )))))),
                "11100110011010000010100110100000101010110001000111100001001000111100000101111000100011111000010010001111100000",
                "验一阶有境一阶有境且同施见次施见近非同施害次施害近",
                WallTag.S2_YAN,
            ),
            (
                T_CONJ(
                    T_WALL(WallTag.U_WEI, T_NOT(T_APP(T_SYM(SYM_DIST), T_SYM(SYM_DIFF)))),
                    T_WALL(WallTag.S3_YUAN, T_APP(T_SYM(SYM_HOLD), T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW)))),
                ),
                "1010111011101101000111111000111111101110100100011111111011010011111111100011111111110",
                "且未非施辨异愿施缓续今行",
                WallTag.U_WEI,
            ),
        )
        for term, exp_bits, exp_zh, exp_wall in cases:
            b = self.bn.encode(term)
            z = self.zh.encode(term)
            a = self.alt.encode(term)
            self.assertEqual(b, exp_bits)
            self.assertEqual(z, exp_zh)
            self.assertEqual(self.bn.decode(b), term)
            self.assertEqual(self.zh.decode(z), term)
            self.assertEqual(self.alt.decode(a), term)
            ez = elaborate_comp(self.zh.decode(z))
            ea = elaborate_comp(self.alt.decode(a))
            eb = elaborate_comp(self.bn.decode(b))
            self.assertEqual(ez.digest_sha256, ea.digest_sha256)
            self.assertEqual(ea.digest_sha256, eb.digest_sha256)
            self.assertEqual(ez.wall, exp_wall)

    def test_lowering_all_m0_streams_and_canonical_models(self) -> None:
        for name, ops in M0_SAMPLE_STREAMS.items():
            ctx = LibraryContext({"TRIAL": (1,)}) if name == "exist_trial_omitted" else LibraryContext()
            term = lower_to_compositional(ops, ctx)
            ej = elaborate(ops, ctx)
            z, a, b = self.zh.encode(term), self.alt.encode(term), self.bn.encode(term)
            tz, ta, tb = self.zh.decode(z), self.alt.decode(a), self.bn.decode(b)
            ez = elaborate_comp(tz, ctx)
            ea = elaborate_comp(ta, ctx)
            eb = elaborate_comp(tb, ctx)
            self.assertEqual(ez.digest_sha256, ea.digest_sha256, name)
            self.assertEqual(ea.digest_sha256, eb.digest_sha256, name)
            if name in ("guarded_stance_hold", "guarded_stance_act"):
                self.assertEqual(ez.wall, WallTag.U_WEI, name)
                self.assertIs(ez.has_normative, True, name)
                self.assertIn(OmitReason.UNRESOLVED_DISTINCTION, ez.gaps, name)
            else:
                self.assertEqual(ez.wall, ej.wall, name)
            if not name.startswith("exist_trial"):
                for mname, model in CANONICAL_MODELS.items():
                    self.assertIs(
                        eval_comp(tz, CompWorld.from_world_model(model)),
                        eval_formula(ej.formula, model).value,
                        f"{name} on {mname}",
                    )

    def test_60_random_models_lowered_and_unseen_depth3_formulas(self) -> None:
        self.assertGreaterEqual(len(self.random_worlds), 50)
        for w in self.random_worlds:
            self.assertGreaterEqual(len(w.situations), 3)
            self.assertGreaterEqual(len(w.actions), 3)

        # Lowered M0 formulas across all 60 random finite models
        for name in ("forall_exists", "exists_forall", "obs_split_li", "obs_all_safe_li", "universal_safe_li"):
            term = lower_to_compositional(M0_SAMPLE_STREAMS[name])
            tz, ta, tb = self.zh.decode(self.zh.encode(term)), self.alt.decode(self.alt.encode(term)), self.bn.decode(self.bn.encode(term))
            self.assertEqual(elaborate_comp(tz).digest_sha256, elaborate_comp(ta).digest_sha256)
            self.assertEqual(elaborate_comp(ta).digest_sha256, elaborate_comp(tb).digest_sha256)
            for w in self.random_worlds:
                vz, va, vb = eval_comp(tz, w), eval_comp(ta, w), eval_comp(tb, w)
                self.assertIs(vz, va, f"{name} on {w.name}")
                self.assertIs(va, vb, f"{name} on {w.name}")

        # Unseen depth-3 / depth-4 compositional formulas across all 60 random models
        unseen = _unseen_depth3_formulas()
        saw_distinction_d3 = False
        for fname, term in unseen.items():
            z, a, b = self.zh.encode(term), self.alt.encode(term), self.bn.encode(term)
            tz, ta, tb = self.zh.decode(z), self.alt.decode(a), self.bn.decode(b)
            dz = elaborate_comp(tz).digest_sha256
            self.assertEqual(dz, elaborate_comp(ta).digest_sha256, fname)
            self.assertEqual(dz, elaborate_comp(tb).digest_sha256, fname)
            for w in self.random_worlds:
                self.assertIs(eval_comp(tz, w), eval_comp(ta, w), f"{fname} on {w.name}")
                self.assertIs(eval_comp(ta, w), eval_comp(tb, w), f"{fname} on {w.name}")

        # Confirm the two flipped depth-3 formulas are genuinely non-equivalent
        t_aea, t_eae = unseen["d3_all_ex_all"], unseen["d3_ex_all_ex"]
        for w in self.random_worlds:
            if eval_comp(t_aea, w) != eval_comp(t_eae, w):
                saw_distinction_d3 = True
                break
        self.assertTrue(saw_distinction_d3, "flipped depth-3 formulas must differ on at least one random model")

    def test_honest_omission_and_wall_guards(self) -> None:
        # CLASSICAL-NOTATION.md:24 missing universe level fails closed
        omitted = T_EX(T_SYM(SYM_TRIAL), T_EQ(T_REF(0), T_REF(0)))
        for codec in (self.zh, self.alt, self.bn):
            rt = codec.decode(codec.encode(omitted))
            with self.assertRaises(UnresolvedOmissionError):
                elaborate_comp(rt, LibraryContext({}))
            with self.assertRaises(UnresolvedOmissionError):
                elaborate_comp(rt, LibraryContext({"TRIAL": (1, 2)}))
            resolved_l1 = elaborate_comp(rt, LibraryContext({"TRIAL": (1,)}))
            explicit_l1 = elaborate_comp(T_LVL(1, omitted))
            explicit_l2 = elaborate_comp(T_LVL(2, omitted))
            self.assertEqual(resolved_l1.digest_sha256, explicit_l1.digest_sha256)
            self.assertNotEqual(explicit_l1.digest_sha256, explicit_l2.digest_sha256)

        # Negated S2 -> S1 bridge without positive BRIDGE witness fails closed
        s2_neg_bridge = T_WALL(WallTag.S1_LI, T_NOT(T_WALL(WallTag.S2_YAN, T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW)))))
        with self.assertRaises(WallViolationError) as cm:
            elaborate_comp(s2_neg_bridge)
        self.assertEqual(cm.exception.code, "W1_YAN_NOT_ENTAILS_LI")

        # Negated or nested SYM_BRIDGE must NOT discharge W1_YAN_NOT_ENTAILS_LI
        obs_yan = T_WALL(WallTag.S2_YAN, T_STEP(T_SYM(SYM_NOW), T_SYM(SYM_ACT_NOW)))
        with self.assertRaises(WallViolationError) as cm_neg_b:
            elaborate_comp(T_WALL(WallTag.S1_LI, T_CONJ(obs_yan, T_NOT(T_SYM(SYM_BRIDGE)))))
        self.assertEqual(cm_neg_b.exception.code, "W1_YAN_NOT_ENTAILS_LI")
        with self.assertRaises(WallViolationError) as cm_arg_b:
            elaborate_comp(T_WALL(WallTag.S1_LI, T_CONJ(obs_yan, T_APP(T_SYM(SYM_OBS), T_SYM(SYM_BRIDGE)))))
        self.assertEqual(cm_arg_b.exception.code, "W1_YAN_NOT_ENTAILS_LI")

        # Positive top-level bridge witness still discharges W1_YAN_NOT_ENTAILS_LI
        pos_bridged = elaborate_comp(T_WALL(WallTag.S1_LI, T_CONJ(obs_yan, T_APP(T_SYM(SYM_BRIDGE), T_SYM(SYM_OBS)))))
        self.assertEqual(pos_bridged.wall, WallTag.S1_LI)

        # Bridge + OMIT must NEVER waive WALL_GAP_BLOCKS_LI or downgrade U_WEI
        with self.assertRaises(WallViolationError) as cm_gap_b:
            elaborate_comp(
                T_WALL(
                    WallTag.S1_LI,
                    T_CONJ(T_APP(T_SYM(SYM_BRIDGE), T_SYM(SYM_OBS)), T_OMIT(OmitReason.MISSING_EVIDENCE)),
                )
            )
        self.assertEqual(cm_gap_b.exception.code, "WALL_GAP_BLOCKS_LI")

        # Normative S3 + U_WEI preserves U_WEI (never downgraded to S3_YUAN) and still blocks S1/S2
        s3 = T_CONJ(T_WALL(WallTag.U_WEI, T_OMIT(OmitReason.UNRESOLVED_DISTINCTION)), T_WALL(WallTag.S3_YUAN, T_SYM(SYM_HOLD)))
        elab_s3 = elaborate_comp(s3)
        self.assertEqual(elab_s3.wall, WallTag.U_WEI)
        self.assertIs(elab_s3.has_normative, True)
        self.assertIn(OmitReason.UNRESOLVED_DISTINCTION, elab_s3.gaps)
        with self.assertRaises(WallViolationError) as cm_s3_li:
            elaborate_comp(T_WALL(WallTag.S1_LI, s3))
        self.assertEqual(cm_s3_li.exception.code, "W2_YUAN_CANNOT_BE_LI")
        with self.assertRaises(WallViolationError) as cm1:
            emit_at_wall(s3, WallTag.S1_LI)
        self.assertEqual(cm1.exception.code, "W2_YUAN_CANNOT_BE_LI")
        with self.assertRaises(WallViolationError) as cm2:
            emit_at_wall(s3, WallTag.S2_YAN)
        self.assertEqual(cm2.exception.code, "W2_YUAN_CANNOT_BE_YAN")

        # WALL(S2_YAN, OMIT(...)) must NOT downgrade U_WEI down to S2_YAN
        elab_yan_gap = elaborate_comp(T_WALL(WallTag.S2_YAN, T_OMIT(OmitReason.MISSING_EVIDENCE)))
        self.assertEqual(elab_yan_gap.wall, WallTag.U_WEI)
        self.assertIn(OmitReason.MISSING_EVIDENCE, elab_yan_gap.gaps)

        # Unpinned EX over non-domain-table symbol (SYM_ACT) fails closed or promotes to U_WEI
        unpinned_act = T_EX(T_SYM(SYM_ACT), T_EQ(T_REF(0), T_REF(0)))
        with self.assertRaises(UnresolvedOmissionError):
            elaborate_comp(unpinned_act, fail_on_missing_level=True)
        elab_act_soft = elaborate_comp(unpinned_act, fail_on_missing_level=False)
        self.assertEqual(elab_act_soft.wall, WallTag.U_WEI)
        self.assertIn(OmitReason.MISSING_LEVEL, elab_act_soft.gaps)

        # Unbound REF fails closed
        with self.assertRaises(ScopeError):
            elaborate_comp(T_REF(0))

    def test_single_bit_and_single_glyph_mutation_sensitivity(self) -> None:
        base = T_ALL(T_SYM(SYM_SIT), T_LVL(1, T_EX(T_SYM(SYM_ACT), T_APP(T_APP(T_SYM(SYM_SAFE), T_REF(1)), T_REF(0)))))
        base_bits = self.bn.encode(base)
        base_zh = self.zh.encode(base)
        base_digest = elaborate_comp(base).digest_sha256

        # Flip every single bit position in base_bits: must fail-closed OR change digest/term
        changed_or_rejected = 0
        for idx in range(len(base_bits)):
            flipped = base_bits[:idx] + ("1" if base_bits[idx] == "0" else "0") + base_bits[idx + 1:]
            try:
                t_mut = self.bn.decode(flipped)
                d_mut = elaborate_comp(t_mut).digest_sha256
            except (CodecError, ScopeError, WallViolationError, UnresolvedOmissionError, ValueError, KeyError):
                changed_or_rejected += 1
            else:
                self.assertNotEqual(d_mut, base_digest, f"bit {idx} flip produced identical digest!")
                changed_or_rejected += 1
        self.assertEqual(changed_or_rejected, len(base_bits))

        # Swap single operative glyph in ZH (次 <-> 近 changes REF(1) <-> REF(0))
        mut_zh = base_zh.replace("次近", "近次", 1)
        self.assertNotEqual(elaborate_comp(self.zh.decode(mut_zh)).digest_sha256, base_digest)
        # Swap quantifier order glyph
        t_alt = self.zh.decode("一阶有策各境施施全近次")
        self.assertNotEqual(elaborate_comp(t_alt).digest_sha256, base_digest)


if __name__ == "__main__":
    unittest.main()
