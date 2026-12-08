#!/usr/bin/env python3
"""Adversarial tamper suite for `DaoliGrammar.ClassicalClosure` (Track CLF1, `-B -O`-safe)."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
BECOMING_DIR = LEAN_ROOT / "becoming"
for _p in (HERE, LEAN_ROOT, BECOMING_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
import check_becoming as core  # noqa: E402
import check_daoli_grammar as cdg  # noqa: E402
import module_checker as mc  # noqa: E402


POSITIVE_LEAN_CHECK = """import DaoliGrammar.ClassicalClosure

#print axioms DaoliGrammar.ClassicalClosure.clf1_huayan_six_aspects_compatible
#print axioms DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional
#print axioms DaoliGrammar.ClassicalClosure.clf1_copresent_padoa_independent
#print axioms DaoliGrammar.ClassicalClosure.clf1_madhyamaka_second_horn_empty
#print axioms DaoliGrammar.ClassicalClosure.clf1_yin_mie_er_xu_without_copresent
#print axioms DaoliGrammar.ClassicalClosure.clf1_bare_reappearance_cannot_separate_xu_from_xinsheng
#print axioms DaoliGrammar.ClassicalClosure.clf1_g1_eval_iff_holds
#print axioms DaoliGrammar.ClassicalClosure.clf1_closure_hierarchy_ranking_stance_dependent
#print axioms DaoliGrammar.ClassicalClosure.clf1_hall_criterion_iff
#print axioms DaoliGrammar.ClassicalClosure.clf1_classical_closure_master
"""

NEGATIVE_TAMPERS: dict[str, str] = {
    "huayan_drop_coarse_depends_on_fine": """import DaoliGrammar.ClassicalClosure
open DaoliGrammar.ClassicalClosure
example {α : Type} (ctx : TwoGrainContext α) {x y : α}
    (hNe : x ≠ y) (hCoarse : ctx.coarse.rel x y) :
    huayanSixAspectsSynchronic ctx x y :=
  clf1_huayan_tong_of_yi_conditional ctx hNe hCoarse
""",
    "madhyamaka_horn_drop_noncoexist": """import DaoliGrammar.ClassicalClosure
open DaoliGrammar.ClassicalClosure
example {α : Type} {R CoPresent : CognitiveGrammar.Rel α}
    (hSim : CausalSimultaneity R CoPresent) :
    ∀ x y, ¬ R x y :=
  clf1_madhyamaka_second_horn_empty hSim
""",
    "yogacara_gap_without_carrier": """import DaoliGrammar.ClassicalClosure
open DaoliGrammar.ClassicalClosure
example {α : Type} {R E M : CognitiveGrammar.Rel α} {x z : α}
    (hBare : BareGapReappear R E x z) :
    GapContinued R E M x z :=
  hBare
""",
    "g1_false_step_all_claim": """import DaoliGrammar.ClassicalClosure
open DaoliGrammar.ClassicalClosure
example : G1Query.Holds sampleG1Sys (.StepAll 0 (.AtomClass 0 2)) 0 :=
  (clf1_g1_eval_iff_holds sampleG1Sys (.StepAll 0 (.AtomClass 0 2)) 0).mp rfl
""",
    "hall_split_drop_hall_condition": """import DaoliGrammar.ClassicalClosure
open DaoliGrammar.ClassicalClosure
example {conds agents : List Nat} {canServe : Nat → Nat → Bool}
    (hDc : Becoming.Distinct conds) (hDa : Becoming.Distinct agents) :
    ∃ assign : Nat → Nat, ValidSplit conds agents canServe assign :=
  clf1_hall_split_sufficiency hDc hDa
""",
    "stance_hierarchy_symmetric_claim": """import DaoliGrammar.ClassicalClosure
open DaoliGrammar.ClassicalClosure
example {α : Type} (dep : CognitiveGrammar.Rel α) (c a b : α)
    (h : StrictlyPriorInHierarchy dep c a b) :
    StrictlyPriorInHierarchy dep c b a :=
  clf1_closure_hierarchy_asymm dep c a b h
""",
}


def _has_compiled_closure(root: Path) -> bool:
    return (
        root.is_dir()
        and (root / "DaoliGrammar" / "ClassicalClosure.olean").is_file()
        and (root / "DaoliGrammar.olean").is_file()
    )


def _resolve_olean_root() -> Path | None:
    env_root = os.environ.get("BECOMING_OLEAN_ROOT")
    if env_root:
        p = Path(env_root)
        return p if _has_compiled_closure(p) else None
    default_root = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    return default_root if _has_compiled_closure(default_root) else None


def _compile_closure_to(work: Path) -> None:
    index = core.module_index()
    order = mc.closure(index, "DaoliGrammar.ClassicalClosure")
    command, lean_bin, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
    lean_sha = core.audit_support.digest(lean_bin.read_bytes())
    context = [cdg.TOOLCHAIN, lean_sha]
    sources = {name: index[name][0].read_bytes() for name in order}
    keys = core.module_keys(context, sources, order)
    for name, data in sources.items():
        dst = work / core.source_file(name)
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    env = {**os.environ, "LEAN_PATH": str(work), "LEAN_NUM_THREADS": "1"}
    for name in order:
        olean_rel = core.source_file(name)[:-5] + ".olean"
        out_path = work / olean_rel
        found = core.reuse(keys[name], [out_path], runner=core.RUNNER)
        if found:
            continue
        with core.lean_slot(lane="light"):
            proc = subprocess.run(
                [*command, "-j1", "-DwarningAsError=true", "-o", olean_rel, core.source_file(name)],
                cwd=work,
                env=env,
                text=True,
                capture_output=True,
                timeout=300,
            )
        if proc.returncode != 0:
            raise RuntimeError(f"Failed compiling {name}: {proc.stdout}\n{proc.stderr}")


class ClassicalClosureTamperTests(unittest.TestCase):
    _temp_dir: tempfile.TemporaryDirectory[str] | None = None
    _olean_root: Path | None = None

    @classmethod
    def setUpClass(cls) -> None:
        root = _resolve_olean_root()
        if root is not None:
            cls._olean_root = root
            return
        cls._temp_dir = tempfile.TemporaryDirectory(prefix="clf1-oleans-")
        work = Path(cls._temp_dir.name)
        _compile_closure_to(work)
        cls._olean_root = work

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._temp_dir is not None:
            cls._temp_dir.cleanup()
            cls._temp_dir = None

    def test_source_hygiene_and_zero_market_words(self) -> None:
        src_path = HERE / "DaoliGrammar" / "ClassicalClosure.lean"
        cdg.audit_source_hygiene(src_path)
        reg, priv = mc.strict_scan_split(src_path.read_text(encoding="utf-8"), target="DaoliGrammar.ClassicalClosure")
        self.assertGreaterEqual(len(reg), 40)
        self.assertEqual(priv, [])
        for item in reg:
            bad = sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
            self.assertEqual(bad, [], f"Market words in {item['name']}: {bad}")

    def test_lean_positive_zero_axioms(self) -> None:
        olean_root = self._olean_root
        if olean_root is None:
            self.fail("Missing compiled .olean root for positive axiom verification")
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root), "LEAN_NUM_THREADS": "1"}
        with tempfile.TemporaryDirectory(prefix="clf1-pos-") as td:
            tdir = Path(td)
            pos = tdir / "PosAxioms.lean"
            pos.write_text(POSITIVE_LEAN_CHECK, encoding="utf-8")
            proc = subprocess.run(
                [*command, "-j1", "-DwarningAsError=true", str(pos)],
                cwd=str(tdir),
                env=env,
                text=True,
                capture_output=True,
                timeout=120,
            )
            out = proc.stdout + proc.stderr
            self.assertEqual(proc.returncode, 0, out)
            for line in out.splitlines():
                if "depends on axioms:" in line:
                    self.fail(f"Unexpected axiom dependency in ClassicalClosure: {line}")
            matches = re.findall(r"does not depend on any axioms", out)
            self.assertEqual(len(matches), 10, out)

    def test_lean_negative_tampers_rejected(self) -> None:
        olean_root = self._olean_root
        if olean_root is None:
            self.fail("Missing compiled .olean root for negative tamper verification")
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root), "LEAN_NUM_THREADS": "1"}
        self.assertGreaterEqual(len(NEGATIVE_TAMPERS), 5)
        with tempfile.TemporaryDirectory(prefix="clf1-neg-") as td:
            tdir = Path(td)
            for name, src in NEGATIVE_TAMPERS.items():
                with self.subTest(tamper=name):
                    neg = tdir / f"Tamper_{name}.lean"
                    neg.write_text(src, encoding="utf-8")
                    proc = subprocess.run(
                        [*command, "-j1", str(neg)],
                        cwd=str(tdir),
                        env=env,
                        text=True,
                        capture_output=True,
                        timeout=120,
                    )
                    out = proc.stdout + proc.stderr
                    self.assertNotEqual(proc.returncode, 0, f"Tamper unexpectedly compiled: {name}\n{out}")
                    low = out.lower()
                    self.assertNotIn("unknown identifier", low, f"Broken tamper test {name}:\n{out}")
                    self.assertNotIn("unknown constant", low, f"Broken tamper test {name}:\n{out}")
                    self.assertNotIn("does not exist", low, f"Missing .olean/import in {name}:\n{out}")
                    self.assertNotIn("object file", low, f"Missing .olean in {name}:\n{out}")
                    self.assertNotIn("bad import", low, f"Bad import in {name}:\n{out}")
                    self.assertTrue(
                        any(
                            tok in low
                            for tok in (
                                "type mismatch",
                                "application type mismatch",
                                "unsolved goals",
                                "invalid field",
                                "no goals to be solved",
                            )
                        ),
                        f"Expected genuine Lean type/proof rejection in {name}, got:\n{out}",
                    )

    def test_receipt_includes_classical_closure_zero_axioms(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
        receipt_path = HERE / "daoli-grammar-verification.json"
        if not receipt_path.is_file():
            self.fail(f"Missing DaoliGrammar receipt: {receipt_path}")
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(data.get("status"), "passed")
        self.assertEqual(data.get("axiom_profile"), [])
        self.assertGreaterEqual(data.get("own_module_count"), 30)
        src_paths = data.get("source_paths") or {}
        src_hashes = data.get("source_sha256") or {}
        self.assertIn("DaoliGrammar.ClassicalClosure", src_paths)
        rel = src_paths["DaoliGrammar.ClassicalClosure"]
        f = LEAN_ROOT / rel
        self.assertTrue(f.is_file(), f"Missing receipt file: {rel}")
        self.assertEqual(hashlib.sha256(f.read_bytes()).hexdigest(), src_hashes.get("DaoliGrammar.ClassicalClosure"))
        mods_by_name = {m["module"]: m for m in data.get("modules") or [] if isinstance(m, dict)}
        cc_mod = mods_by_name["DaoliGrammar.ClassicalClosure"]
        ax_deps = cc_mod.get("axiom_dependencies") or {}
        for req_thm in (
            "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
            "DaoliGrammar.ClassicalClosure.clf1_copresent_padoa_independent",
            "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_second_horn_empty",
            "DaoliGrammar.ClassicalClosure.clf1_bare_reappearance_cannot_separate_xu_from_xinsheng",
            "DaoliGrammar.ClassicalClosure.clf1_g1_eval_iff_holds",
            "DaoliGrammar.ClassicalClosure.clf1_closure_hierarchy_ranking_stance_dependent",
            "DaoliGrammar.ClassicalClosure.clf1_hall_criterion_iff",
            "DaoliGrammar.ClassicalClosure.clf1_classical_closure_master",
        ):
            self.assertIn(req_thm, ax_deps)
            self.assertEqual(ax_deps[req_thm], [], req_thm)


if __name__ == "__main__":
    unittest.main()
