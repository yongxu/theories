"""PRC6 M4.2 verification: Unified 文 1.0 lexer/keywords, CP1 FiberContextDisjoint, Stage 2 parity (`-B -O`-safe)."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[3]
DAOLI_CLI = REPO_ROOT / "tools" / "daoli.py"
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli import prc_surface, unified_wen  # noqa: E402


def _run_daoli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=90,
    )


class TestPrc6UnifiedWen10(unittest.TestCase):
    def test_cp1_fiber_context_disjoint_and_rule2_unmapped_yet(self) -> None:
        res = unified_wen.verify_fiber_context_disjoint()
        self.assertTrue(res["ok"], f"Collisions found: {res['collisions']}")
        self.assertEqual(res["collisions"], [])
        self.assertGreaterEqual(res["entries"], 35)

        # Register 2 `用` and canonical tactic `施` stay disjoint
        reg = unified_wen.decode_symbol_in_fiber("用", "RegisterTag")
        self.assertEqual(reg["status"], "mapped")
        self.assertEqual(reg["concept_id"], "reg.contact")
        tac = unified_wen.decode_symbol_in_fiber("施", "TacticHead")
        self.assertEqual(tac["status"], "mapped")
        self.assertEqual(tac["concept_id"], "tac.apply")

        # Rule 2: unknown glyph is `unmapped_yet` (依然未知), never deadwood
        unk = unified_wen.decode_symbol_in_fiber("如", "DeclHead")
        self.assertEqual(unk["status"], "unmapped_yet")

    def test_unified_comments_in_prc_surface(self) -> None:
        src = (
            "// slash comment\n"
            "-- dash comment\n"
            "# hash comment\n"
            "/* multi-line\n"
            "   block comment */\n"
            "愿 V_open : [S3] \"Keep future open\"\n"
        )
        toks = prc_surface.tokenize_surface(src)
        vals = [t.value for t in toks if t.kind != "NEWLINE"]
        self.assertIn("愿", vals)
        self.assertIn("V_open", vals)

    def test_stage2_self_hosted_acc_rec_and_shared_dag_with_unified_comments(self) -> None:
        rec_src = (
            "-- dash comment\n"
            "# hash comment\n"
            "/* block comment */\n"
            "函 main() → i64 {\n"
            "  返 Acc.rec(函 (n:i64, go:Closure) {\n"
            "    返 若(eq(n,0), 0, add(1,go(sub(n,1))));\n"
            "  }, 42);\n"
            "}"
        )
        p_rec = _run_daoli("wasm-exec", rec_src, "--compiler", "stage2", "--json")
        self.assertEqual(p_rec.returncode, 0, p_rec.stdout + p_rec.stderr)
        d_rec = json.loads(p_rec.stdout)
        self.assertEqual(d_rec["result_i64"], "42")
        self.assertEqual(d_rec["imports"], 0)

        dag_src = (
            "型 Tree { Leaf; Pair(a:Tree,b:Tree); }\n"
            "函 grow(n:i64, t:Tree) → Tree {\n"
            "  返 若(eq(n,0),promote(t),grow(sub(n,1),Pair(t,t)));\n"
            "}\n"
            "函 main() → i64 {\n"
            "  令 tree = grow(30,Leaf);\n"
            "  返 配 tree { Leaf => 0; Pair(a,b) => 42; };\n"
            "}"
        )
        p_dag = _run_daoli("wasm-exec", dag_src, "--compiler", "stage2", "--json")
        self.assertEqual(p_dag.returncode, 0, p_dag.stdout + p_dag.stderr)
        d_dag = json.loads(p_dag.stdout)
        self.assertEqual(d_dag["result_i64"], "42")
        self.assertEqual(d_dag["imports"], 0)

    def test_unified_multi_section_wen_file_proof_plus_exec_plus_spec(self) -> None:
        unified_src = (
            "// Unified 文 1.0: Proof + Executable WASM + Spec in ONE module!\n"
            "序;\n"
            "型 Flag : Type 曰 | ok : Flag;\n"
            "函 idFlag (x : Flag) : Flag := x;\n"
            "律 mp : ∀ (P Q : 命), (P → Q) → P → Q := 证 { 引 P Q hpq hp; 施 hpq; 确 hp; };\n"
            "\n"
            "-- Executable section (non-logical, compiled by self-hosted Stage 2)\n"
            "型 Pair { Mk(a:i64, b:i64); }\n"
            "函 main() → i64 {\n"
            "  返 配 Mk(19, 23) { Mk(x, y) => add(x, y); };\n"
            "}\n"
            "\n"
            "/* Spec section (Stratum 3 open offer, zero lean_anchors) */\n"
            '愿 V_open [S3] { text = "keep downstream futures open" }\n'
        )
        proc = _run_daoli("wen", unified_src, "--compiler", "stage2", "--json")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["verdict"], "UNIFIED_WEN_OK")
        self.assertTrue(data["fiber_disjoint_ok"])
        self.assertTrue(data["proof"]["ok"])
        self.assertTrue(data["proof"]["independent_kernel"]["ok"])
        self.assertTrue(data["proof"]["lean4_exported"])
        self.assertTrue(data["exec"]["ok"])
        self.assertEqual(data["exec"]["result_i64"], "42")
        self.assertFalse(data["exec"]["logical_admission_authority"])
        self.assertTrue(data["spec"]["ok"])

    def test_unified_wen_cross_section_firewall_blocks_read_import_and_s3_anchor(self) -> None:
        bad_read = (
            "序;\n"
            "读 r_classic := \"classical gloss\";\n"
            "律 bad : ∀ (P : 命), r_classic → P := 证 { 引 P h; 确 h; };\n"
        )
        p1 = _run_daoli("wen", bad_read, "--json")
        self.assertEqual(p1.returncode, 4, p1.stdout + p1.stderr)
        self.assertEqual(json.loads(p1.stdout)["verdict"], "COMPILE_ERROR:READ_IMPORT")

        bad_s3 = '愿 V_bad : [S3] "Smuggle" lean_anchors=["Becoming.Foo"]\n'
        p2 = _run_daoli("wen", bad_s3, "--json")
        self.assertEqual(p2.returncode, 4, p2.stdout + p2.stderr)
        self.assertEqual(json.loads(p2.stdout)["verdict"], "REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN")

        # Opus P1-3 regression: Firewall 1 eternal_from_prefix in spec section must fail full compile_check_bundle!
        bad_f1 = '测 bad_eternal [S2] { ir_metadata = "{\\"eternal_from_prefix\\": true}" } := True\n'
        p3 = _run_daoli("wen", bad_f1, "--json")
        self.assertEqual(p3.returncode, 4, p3.stdout + p3.stderr)
        self.assertEqual(json.loads(p3.stdout)["verdict"], "COMPILE_ERROR:F1_ETERNAL_FROM_PREFIX")

        # Opus P2 regression: unclosed /* block comment must fail closed with E-PARSE:COMMENT (exit 2)
        bad_comment = "序; /* unclosed comment\n律 bad : ∀ (P : 命), P := 证 { };\n"
        p4 = _run_daoli("wen", bad_comment, "--json")
        self.assertEqual(p4.returncode, 2, p4.stdout + p4.stderr)
        self.assertEqual(json.loads(p4.stdout)["verdict"], "E-PARSE:COMMENT")

        # Opus P2 regression: exec section referencing a U reading must be blocked by READ_IMPORT
        bad_exec_read = (
            '读 r_gloss := "classical gloss";\n'
            "函 main() -> i64 { 返 r_gloss; }\n"
        )
        p5 = _run_daoli("wen", bad_exec_read, "--json")
        self.assertEqual(p5.returncode, 4, p5.stdout + p5.stderr)
        self.assertEqual(json.loads(p5.stdout)["verdict"], "COMPILE_ERROR:READ_IMPORT")

    def test_unified_wen_tri_surface_projection(self) -> None:
        wen_src = "序; 律 mp : ∀ (P Q : 命), (P → Q) → P → Q := 证 { 引 P Q hpq hp; 施 hpq; 确 hp; };"
        p_ascii = _run_daoli("wen", wen_src, "--surface", "ascii")
        self.assertEqual(p_ascii.returncode, 0, p_ascii.stderr)
        ascii_out = p_ascii.stdout.strip()
        self.assertIn("prelude;", ascii_out)
        self.assertIn("theorem mp", ascii_out)
        self.assertIn("forall", ascii_out)
        self.assertIn("by {", ascii_out)
        # Re-proving the projected ASCII passes the exact same dual referee!
        p_reprove = _run_daoli("prove", ascii_out, "--json")
        self.assertEqual(p_reprove.returncode, 0, p_reprove.stdout + p_reprove.stderr)
        self.assertTrue(json.loads(p_reprove.stdout)["ok"])


if __name__ == "__main__":
    unittest.main()
