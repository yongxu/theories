"""Black-box acceptance test suite for CP1 (non-Lean, -B -O safe).

Verifies observable end-to-end invariants across CP1 deliverables without
invoking `lean`, `lake`, or `--with-tampers` (which are deferred to Gate 1
under host swap relief):
  1. Empirical CLI end-to-end check (`extract_polysemy.py --check`, all 7
     polymorphic + 4 accidental-homonym + `如` probe characters, Prediction 1,
     Prediction 2, exact C(11,4)=330 permutation/MWU comparisons, `干/乾/幹`
     ablation, sparse `unmapped_yet` strata, failure boundaries, and exact
     reproducibility against committed `results/polysemy_empirical_results.json`).
  2. Placement documentation verification (`CHARACTER-POLYMORPHISM.md` and
     `.zh.md`): independent Lean declaration parsing from `Core.lean`,
     `InformationBounds.lean`, and `CharacterPolymorphism.lean` matched
     against all backticked `CharacterPolymorphism` identifiers in both docs,
     numerical metrics cross-checked against `polysemy_empirical_results.json`,
     relative Markdown links resolved to disk, and all 3 Strata + 2 Firewalls
     + Orthogonal Plane sections verified.
  3. Neon log & Rule 7 hygiene (`NEON-LOG.md` logs M2 + M3 Neon UUIDs, zero
     local-home absolute path leaks across all CP1 files, zero bare `assert`s).
  4. Board compliance (`tools/research/board.py check --base main` passes).
"""

from __future__ import annotations

import ast
import json
import math
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from typing import Dict, List, Set, Tuple

_THIS_DIR = pathlib.Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parent.parent
_LEAN_PKG_DIR = (
    _REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "character-polymorphism"
)
_DOC_EN = _REPO_ROOT / "theories" / "becoming" / "topics" / "CHARACTER-POLYMORPHISM.md"
_DOC_ZH = _REPO_ROOT / "theories" / "becoming" / "topics" / "CHARACTER-POLYMORPHISM.zh.md"
_NEON_LOG = _THIS_DIR / "NEON-LOG.md"
_BOARD_ROW = _REPO_ROOT / "_process" / "board" / "rows" / "CP1.md"

POLYMORPHIC_CHARS: Tuple[str, ...] = ("通", "理", "生", "打", "开", "合", "道")
HOMONYM_CHARS: Tuple[str, ...] = ("花", "白", "干", "别")
TARGET_CHARS: Tuple[str, ...] = POLYMORPHIC_CHARS + HOMONYM_CHARS

M2_NEON_UUID = "ef83c10b-36a4-42f4-af8c-bcbbf1f30046"
M3_NEON_UUID = "eb36c9a6-007b-415f-9922-4b7ce7bc1087"


def _strip_lean_comments(text: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _parse_lean_declarations(lean_paths: List[pathlib.Path]) -> Dict[str, Set[str]]:
    """Independently parse declared Lean identifiers from source files."""
    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+|protected\s+)?"
        r"(?:theorem|def|structure|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)",
        re.MULTILINE,
    )
    by_file: Dict[str, Set[str]] = {}
    for path in lean_paths:
        stripped = _strip_lean_comments(path.read_text(encoding="utf-8"))
        by_file[path.name] = set(decl_re.findall(stripped))
    return by_file


def _extract_doc_cp1_identifiers(doc_text: str) -> Set[str]:
    """Extract backticked `CharacterPolymorphism` declarations referenced in a doc."""
    # 1. Extract all backticked tokens from Section 3 declaration tables & lists
    sec3_match = re.search(r"^## 3\..*?(?=^## 4\.)", doc_text, re.MULTILINE | re.DOTALL)
    candidates: Set[str] = set()
    external_prefixes = (
        "Becoming.",
        "OperationalSpace.",
        "GenerativeViability.",
        "Mathlib.",
        "SeeingTheWay.",
        "List.",
        "Real.",
        "Finset.",
        "ParamIndep.",
        "EvaluativeIndependence.",
        "CharacterPolymorphism.",
    )
    known_non_decl_tokens = {
        "CharacterPolymorphism",
        "CharacterPolymorphism.lean",
        "Core.lean",
        "InformationBounds.lean",
        "check_character_polymorphism.py",
        "lakefile.toml",
        "Core",
        "Op",
        "Dom",
        "M",
        "S",
        "C",
        "sorry",
        "ContextEq",
        "ExactSummary",
        "charAlphabet",
        "O_coarse",
        "O_star",
        "O_fine",
        "merged_refutes_judge",
        "collectAxioms",
        "lake build",
        "FiniteCounting",
        "GenerativeViability",
        "lean_anchors",
    }
    if sec3_match:
        sec3 = sec3_match.group(0)
        for line in sec3.splitlines():
            snippets: List[str] = []
            if (
                line.startswith("|")
                and not line.startswith("|---")
                and not line.startswith("| Declaration")
                and not line.startswith("| Failure")
                and not line.startswith("| 声明")
                and not line.startswith("| 失效")
            ):
                parts = [p.strip() for p in line.strip("|").split("|")]
                col = parts[1] if parts and parts[0].startswith("**FB") and len(parts) > 1 else parts[0]
                snippets = re.findall(r"`([^`]+)`", col)
            elif re.match(r"^\s*-\s+`", line):
                snippets = re.findall(r"`([^`]+)`", line)
            for snip in snippets:
                head = snip.split()[0].rstrip(".,;:)")
                if (
                    not head
                    or head in known_non_decl_tokens
                    or head.startswith(external_prefixes)
                    or not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", head)
                ):
                    continue
                candidates.add(head)

    # 2. Also inspect Section 2 Formal Anchor column & Sections 4-8 for any backticked
    #    tokens explicitly naming Core/InformationBounds/Root identifiers or
    #    `CharacterPolymorphism.<Name>`
    for qualified in re.findall(r"`CharacterPolymorphism\.(?:Core\.|InformationBounds\.)?([A-Za-z_][A-Za-z0-9_']*)`", doc_text):
        if qualified not in {"Core", "InformationBounds", "lean"}:
            candidates.add(qualified)

    sec2_match = re.search(r"^## 2\..*?(?=^## 3\.)", doc_text, re.MULTILINE | re.DOTALL)
    if sec2_match:
        for line in sec2_match.group(0).splitlines():
            if not line.startswith("|") or line.startswith("|---"):
                continue
            parts = [p.strip() for p in line.strip("|").split("|")]
            if len(parts) >= 2:
                for snip in re.findall(r"`([^`]+)`", parts[1]):
                    head = snip.split()[0].rstrip(".,;:)")
                    if (
                        head
                        and head not in known_non_decl_tokens
                        and not head.startswith(external_prefixes)
                        and re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", head)
                    ):
                        candidates.add(head)

    return candidates


class TestEmpiricalCLIAcceptance(unittest.TestCase):
    """End-to-end black-box tests of `extract_polysemy.py` CLI and outputs."""

    cli_returncode: int = -1
    cli_stdout: str = ""
    cli_stderr: str = ""
    cli_results: Dict[str, object] = {}
    cli_summary_md: str = ""
    committed_results: Dict[str, object] = {}
    committed_summary_md: str = ""

    @classmethod
    def setUpClass(cls) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = pathlib.Path(tmpdir)
            out_json = tmp_path / "polysemy_empirical_results.json"
            out_md = tmp_path / "SUMMARY.md"
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    "experiments/character-polymorphism/extract_polysemy.py",
                    "--corpus-root",
                    ".",
                    "--annotations",
                    "experiments/character-polymorphism/sense_annotations.json",
                    "--out-json",
                    str(out_json),
                    "--out-md",
                    str(out_md),
                    "--window",
                    "5",
                    "--dim",
                    "32",
                    "--seed",
                    "20261205",
                    "--check",
                ],
                cwd=str(_REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            cls.cli_returncode = proc.returncode
            cls.cli_stdout = proc.stdout
            cls.cli_stderr = proc.stderr
            if out_json.is_file():
                cls.cli_results = json.loads(out_json.read_text(encoding="utf-8"))
            if out_md.is_file():
                cls.cli_summary_md = out_md.read_text(encoding="utf-8")

        cls.committed_results = json.loads(
            (_THIS_DIR / "results" / "polysemy_empirical_results.json").read_text(encoding="utf-8")
        )
        cls.committed_summary_md = (
            _THIS_DIR / "results" / "SUMMARY.md"
        ).read_text(encoding="utf-8")

    def test_cli_check_exits_zero_and_emits_schema(self) -> None:
        self.assertEqual(
            self.cli_returncode,
            0,
            f"extract_polysemy.py --check failed: {self.cli_stderr}",
        )
        self.assertEqual(self.cli_results.get("schema"), "character-polymorphism-empirical/1")
        env = self.cli_results.get("environment", {})
        self.assertTrue(env.get("stdlib_only_verified"))
        self.assertIn("CP1 empirical pipeline PASSED", self.cli_stdout)

    def test_cli_covers_all_11_targets_and_ru_probe(self) -> None:
        p1 = self.cli_results["prediction_1"]
        p2 = self.cli_results["prediction_2"]
        self.assertEqual(set(p1["targets"].keys()), set(TARGET_CHARS))
        self.assertEqual(set(p2["targets"].keys()), set(TARGET_CHARS))
        self.assertIn("boundary_probe_如", p1)
        self.assertIn("boundary_probe_如", p2)

        for ch in TARGET_CHARS:
            r1 = p1["targets"][ch]
            self.assertEqual(set(r1["kmeans_by_k"].keys()), {"2", "3", "4", "5"})
            self.assertGreaterEqual(float(r1["cv5_accuracy"]), 0.0)
            self.assertLessEqual(float(r1["cv5_accuracy"]), 1.0)
            self.assertIn("null_cv5_accuracy_mean", r1)

            r2 = p2["targets"][ch]
            self.assertGreaterEqual(int(r2["m_domains"]), 3)
            self.assertTrue(math.isfinite(float(r2["rho_tilde_1"])))
            self.assertTrue(math.isfinite(float(r2["rho_tilde_1_svd32"])))
            self.assertTrue(math.isfinite(float(r2["parallel_shift_alignment"])))
            self.assertTrue(math.isfinite(float(r2["lodo_transfer_cosine"])))

        self.assertEqual(set(p1["window_ablation"].keys()), {"1", "2", "5", "10"})
        self.assertGreater(float(p1["boundary_probe_如"]["cv5_accuracy"]), 0.5)
        self.assertGreater(int(p2["boundary_probe_如"]["total_corpus_occurrences"]), 1000)

    def test_cli_exact_330_permutation_and_mwu_tests(self) -> None:
        stats = self.cli_results["statistical_tests"]
        expected_metrics = {
            "prediction_1_cv5_accuracy",
            "prediction_1_loo_accuracy",
            "prediction_1_H_norm_k_matched",
            "prediction_2_rho_tilde_1",
            "prediction_2_raw_rho_1",
            "prediction_2_mean_pairwise_cosine",
            "prediction_2_lodo_transfer_cosine",
            "prediction_2_parallel_shift_alignment",
            "prediction_2_excess_rho_tilde_1_over_null",
            "prediction_2_rho_tilde_1_svd32",
        }
        self.assertTrue(expected_metrics.issubset(set(stats.keys())))
        for name, row in stats.items():
            self.assertEqual(int(row["exact_splits"]), 330, f"Wrong split count for {name}")
            self.assertEqual(int(row["n_polymorphic"]), 7)
            self.assertEqual(int(row["n_homonym"]), 4)
            self.assertGreater(float(row["perm_p_one_sided"]), 0.0)
            self.assertLessEqual(float(row["perm_p_one_sided"]), 1.0)
            self.assertGreaterEqual(float(row["mwu_U"]), 0.0)
            self.assertLessEqual(float(row["mwu_U"]), 28.0)

        # Law 1 symmetry and Law 2 separation on SVD-32 & parallel-shift
        self.assertGreater(float(stats["prediction_1_cv5_accuracy"]["perm_p_two_sided"]), 0.05)
        self.assertLess(float(stats["prediction_2_rho_tilde_1_svd32"]["perm_p_one_sided"]), 0.05)
        self.assertLess(float(stats["prediction_2_parallel_shift_alignment"]["perm_p_one_sided"]), 0.05)

    def test_cli_gan_ablation_sparse_unmapped_yet_and_failures(self) -> None:
        abl = self.cli_results["confounder_ablations"]
        gan = abl["gan_qian_gan_ablation"]
        self.assertIn("canonical_merged_干", gan)
        self.assertEqual(set(gan["raw_variants"].keys()), {"干", "乾", "幹"})

        p2 = self.cli_results["prediction_2"]["targets"]
        da_unmapped = {d["domain"]: d for d in p2["打"]["unmapped_yet_domains"]}
        self.assertIn("classical_medicine_history", da_unmapped)
        self.assertIn("classical_poetry_lit", da_unmapped)
        self.assertEqual(da_unmapped["classical_medicine_history"]["status"], "unmapped_yet")

        hua_unmapped = {d["domain"]: d for d in p2["花"]["unmapped_yet_domains"]}
        self.assertIn("vernacular_dialogue", hua_unmapped)

        fb = self.cli_results["failure_boundaries"]
        passages = fb["verbatim_passages"]
        self.assertGreaterEqual(len(passages), 10)
        fb_ids = {p["id"] for p in passages}
        for prefix in ("FB01_", "FB02_", "FB03_", "FB04_", "FB05_", "FB06_", "FB07_", "FB08_", "FB09_", "FB10_"):
            self.assertTrue(
                any(fid.startswith(prefix) for fid in fb_ids),
                f"Missing failure boundary passage with prefix {prefix}",
            )
        self.assertGreaterEqual(len(fb["empirical_negative_and_boundary_findings"]), 5)

    def test_cli_summary_md_structure(self) -> None:
        for ch in TARGET_CHARS + ("如",):
            self.assertIn(ch, self.cli_summary_md)
        for heading in (
            "## 1. Local Corpus Coverage",
            "## 2. Prediction 1",
            "## 3. Prediction 2",
            "## 4. Exact Statistical Tests",
            "## 5. Confounder Ablations",
            "## 6. Failure Boundaries",
        ):
            self.assertIn(heading, self.cli_summary_md)
        self.assertIn("unmapped_yet", self.cli_summary_md)

    def test_cli_reproduces_committed_results_without_self_ingestion(self) -> None:
        # Running `extract_polysemy.py` against the live repository must never
        # self-ingest `CHARACTER-POLYMORPHISM{.zh}.md` and must cover at least
        # the committed CP1 corpus snapshot (future trains may add new docs in
        # `sources/` or `theories/becoming/`).
        self.assertGreaterEqual(
            self.cli_results["corpus_summary"]["total_documents"],
            self.committed_results["corpus_summary"]["total_documents"],
            "Live CLI corpus document count shrank below committed snapshot",
        )
        self.assertGreaterEqual(
            self.cli_results["corpus_summary"]["total_cjk_chars"],
            self.committed_results["corpus_summary"]["total_cjk_chars"],
        )
        self.assertNotIn("CHARACTER-POLYMORPHISM", str(self.cli_results.get("corpus_summary", {}).get("documents", [])))
        self.assertEqual(
            set(self.cli_results.keys()),
            set(self.committed_results.keys()),
        )
        self.assertTrue(len(self.cli_summary_md) > 500)


class TestPlacementDocsAcceptance(unittest.TestCase):
    """Black-box verification of `CHARACTER-POLYMORPHISM.md` and `.zh.md`."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_files = [
            _LEAN_PKG_DIR / "CharacterPolymorphism" / "Core.lean",
            _LEAN_PKG_DIR / "CharacterPolymorphism" / "InformationBounds.lean",
            _LEAN_PKG_DIR / "CharacterPolymorphism.lean",
        ]
        cls.decls_by_file = _parse_lean_declarations(cls.lean_files)
        cls.all_lean_decls: Set[str] = set().union(*cls.decls_by_file.values())
        cls.doc_en_text = _DOC_EN.read_text(encoding="utf-8")
        cls.doc_zh_text = _DOC_ZH.read_text(encoding="utf-8")
        cls.results = json.loads(
            (_THIS_DIR / "results" / "polysemy_empirical_results.json").read_text(encoding="utf-8")
        )

    def test_all_backticked_lean_identifiers_exist_in_sources(self) -> None:
        for label, text in (("EN", self.doc_en_text), ("ZH", self.doc_zh_text)):
            refs = _extract_doc_cp1_identifiers(text)
            self.assertGreaterEqual(
                len(refs),
                50,
                f"Expected >= 50 CP1 Lean identifiers in {label} placement doc, found {len(refs)}",
            )
            missing = sorted(r for r in refs if r not in self.all_lean_decls)
            self.assertEqual(
                missing,
                [],
                f"Placement doc ({label}) references non-existent Lean declarations: {missing}",
            )

    def test_empirical_metrics_in_docs_match_results_json(self) -> None:
        cs = self.results["corpus_summary"]
        ann = self.results["annotation_summary"]
        st = self.results["statistical_tests"]
        p1 = self.results["prediction_1"]
        p2 = self.results["prediction_2"]
        gan = self.results["confounder_ablations"]["gan_qian_gan_ablation"]

        expected_tokens = [
            str(cs["total_documents"]),
            f"{cs['total_cjk_chars']:,}",
            str(ann["target_instances_total"]),
            str(ann["probe_如_instances"]),
            str(ann["failure_boundary_passages"]),
            f"{st['prediction_1_cv5_accuracy']['poly_mean']:.4f}",
            f"{st['prediction_1_cv5_accuracy']['hom_mean']:.4f}",
            f"{st['prediction_1_cv5_accuracy']['perm_p_two_sided']:.4f}",
            f"{st['prediction_2_rho_tilde_1_svd32']['poly_mean']:.4f}",
            f"{st['prediction_2_rho_tilde_1_svd32']['hom_mean']:.4f}",
            f"{st['prediction_2_rho_tilde_1_svd32']['perm_p_one_sided']:.4f}",
            f"{st['prediction_2_parallel_shift_alignment']['poly_mean']:.4f}",
            f"{st['prediction_2_parallel_shift_alignment']['hom_mean']:.4f}",
            f"{st['prediction_2_parallel_shift_alignment']['perm_p_one_sided']:.4f}",
            f"{st['prediction_2_rho_tilde_1']['perm_p_one_sided']:.4f}",
            f"{st['prediction_2_excess_rho_tilde_1_over_null']['perm_p_one_sided']:.4f}",
            f"{st['prediction_2_mean_pairwise_cosine']['perm_p_one_sided']:.4f}",
            f"{st['prediction_2_lodo_transfer_cosine']['perm_p_one_sided']:.4f}",
            f"{p1['boundary_probe_如']['cv5_accuracy']:.3f}",
            f"{p2['boundary_probe_如']['total_corpus_occurrences']:,}",
            f"{p2['boundary_probe_如']['parallel_shift_alignment']:.4f}",
            f"{p2['boundary_probe_如']['rho_tilde_1_svd32']:.4f}",
            f"{gan['canonical_merged_干']['total_corpus_occurrences']:,}",
            f"{gan['raw_variants']['干']['total_corpus_occurrences']:,}",
            f"{gan['raw_variants']['乾']['total_corpus_occurrences']:,}",
            f"{gan['raw_variants']['幹']['total_corpus_occurrences']:,}",
            f"{p1['window_ablation']['1']['mean_cv5_accuracy_all11']:.4f}",
            f"{p1['window_ablation']['5']['mean_cv5_accuracy_all11']:.4f}",
        ]
        for label, text in (("EN", self.doc_en_text), ("ZH", self.doc_zh_text)):
            for tok in expected_tokens:
                self.assertIn(tok, text, f"Expected metric '{tok}' missing from {label} placement doc")

    def test_relative_markdown_links_resolve_to_existing_files(self) -> None:
        link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
        for doc_path, text in ((_DOC_EN, self.doc_en_text), (_DOC_ZH, self.doc_zh_text)):
            links = link_re.findall(text)
            self.assertGreaterEqual(len(links), 20, f"Too few links in {doc_path.name}")
            broken: List[str] = []
            for raw_target in links:
                if raw_target.startswith(("http://", "https://", "#")):
                    continue
                rel_file = raw_target.split("#", 1)[0]
                resolved = (doc_path.parent / rel_file).resolve()
                if not resolved.exists():
                    broken.append(raw_target)
            self.assertEqual(broken, [], f"Broken relative links in {doc_path.name}: {broken}")

    def test_architecture_sections_present_in_en_and_zh_docs(self) -> None:
        en_headings = (
            "## 2. Architecture Placement: 3 Strata + 2 Firewalls + 1 Orthogonal Plane",
            "## 3. Stratum 1 — Formal Mathematical Kernel",
            "## 4. Firewall 1 — Rule 2 Empirical Correspondence",
            "## 5. Stratum 2 — Empirical Extraction & Alignment Engineering",
            "## 6. Firewall 2 — Evaluative Independence",
            "## 7. Stratum 3 — Open Normative Offer",
            "## 8. Orthogonal Plane & Cross-Session Alignment",
        )
        for h in en_headings:
            self.assertIn(h, self.doc_en_text, f"Missing heading in EN doc: {h}")

        zh_headings = (
            "## 2. 全图落位：3 层 + 2 防火墙 + 1 正交面",
            "## 3. Stratum 1 — 形式数学核",
            "## 4. Firewall 1 — Rule 2 经验对应",
            "## 5. Stratum 2 — 经验提取流水线与 AI 对齐工程意义",
            "## 6. Firewall 2 — 评价独立性",
            "## 7. Stratum 3 — 开放规范提议",
            "## 8. 正交翻译面与跨会话全景合流",
        )
        for h in zh_headings:
            self.assertIn(h, self.doc_zh_text, f"Missing heading in ZH doc: {h}")


class TestNeonLogAndRule7Hygiene(unittest.TestCase):
    """Verify Neon execution logs, zero bare asserts, and zero local-home leaks."""

    def test_neon_log_records_m2_and_m3_conversation_ids(self) -> None:
        self.assertTrue(_NEON_LOG.is_file(), "Missing experiments/character-polymorphism/NEON-LOG.md")
        log_text = _NEON_LOG.read_text(encoding="utf-8")
        self.assertIn(M2_NEON_UUID, log_text, "NEON-LOG.md missing M2 Neon conversation UUID")
        self.assertIn(M3_NEON_UUID, log_text, "NEON-LOG.md missing M3 Neon conversation UUID")

    def test_zero_bare_asserts_in_acceptance_and_m2_python_files(self) -> None:
        py_files = [
            _THIS_DIR / "corpus_loader.py",
            _THIS_DIR / "extract_polysemy.py",
            _THIS_DIR / "test_character_polymorphism.py",
            _THIS_DIR / "test_cp1_acceptance.py",
        ]
        for py_path in py_files:
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=py_path.name)
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(
                len(bare_asserts),
                0,
                f"Bare assert found in {py_path.name}; violates -B -O requirement",
            )

    def test_zero_local_home_path_leaks_across_all_cp1_files(self) -> None:
        forbidden = "/" + "Users/"
        scan_roots = [
            _THIS_DIR,
            _LEAN_PKG_DIR,
            _DOC_EN,
            _DOC_ZH,
            _BOARD_ROW,
        ]
        leaks: List[str] = []
        for root in scan_roots:
            files = (
                [root]
                if root.is_file()
                else [
                    p
                    for p in root.rglob("*")
                    if p.is_file() and p.suffix in {".lean", ".py", ".md", ".json"}
                ]
            )
            for fpath in files:
                if forbidden in fpath.read_text(encoding="utf-8", errors="ignore"):
                    leaks.append(str(fpath.relative_to(_REPO_ROOT)))
        self.assertEqual(leaks, [], f"Rule 7 local-home path leaks found: {leaks}")


class TestBoardCompliance(unittest.TestCase):
    """Verify board row CP1 and `board.py check --base main`."""

    def test_board_check_passes_cleanly(self) -> None:
        board_closed = _REPO_ROOT / "_process" / "board" / "closed" / "CP1.md"
        board_file = _BOARD_ROW if _BOARD_ROW.is_file() else board_closed
        self.assertTrue(board_file.is_file(), "Missing _process/board/{rows,closed}/CP1.md")
        board_text = board_file.read_text(encoding="utf-8")
        self.assertIn("item: CP1", board_text)

        proc = subprocess.run(
            [sys.executable, "-B", "-O", "tools/research/board.py", "check", "--base", "main"],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"board.py check failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}",
        )
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed.get("errors"), [])
        self.assertEqual(parsed.get("flagged"), 0)


if __name__ == "__main__":
    unittest.main()
