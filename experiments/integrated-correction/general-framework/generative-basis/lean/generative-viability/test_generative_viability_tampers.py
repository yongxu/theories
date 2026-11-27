#!/usr/bin/env python3
"""Stage 2 verification & semantic tamper suite for `GenerativeViability`.

AI-written (27 November 2026) under `-O`-safe `unittest` (zero bare `assert`s, zero hardcoded
user home paths). Verifies:
1. Clean `Lean 4.30.0-rc2` compilation of `GenerativeViability/Core.lean` with `Init` + frozen
   `Becoming.*` imports only (zero Mathlib imports, zero warnings).
2. Empty `#print axioms` (`does not depend on any axioms`) for EVERY declaration in `Core.lean`,
   plus exact compiler-generated `*.mk.injEq` verification (`propext` only, registered
   `structure`/`inductive` parent only) across all `Core` environment constants.
3. Zero forbidden tokens, zero unnamed instances, zero `MARKET_WORDS` in declaration names,
   zero hardcoded user home paths, and AI-written provenance marker.
4. Eleven semantic tamper tests (ten mutating `Core.lean` plus one positive/negative `Δ = 1/8`
   tamper on `ContinuousFEPBridge.lean`) in temporary directories verifying that Lean compiles the
   unmutated baseline and rejects every weakened invariant or falsified theorem.
"""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
CORE_PATH = HERE / "GenerativeViability" / "Core.lean"
BECOMING_OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"

FORBIDDEN_CODE_RE = re.compile(
    r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|private|lemma|class|opaque)\b"
    r"|debug\.skipKernelTC"
)

MARKET_WORDS = {
    "cost", "costs", "costly", "costing",
    "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted",
    "pay", "pays", "paying", "payment", "payments", "paid",
    "price", "prices", "priced", "pricing",
    "spend", "spends", "spending", "spent",
    "accounting",
    "credit", "credits", "credited", "crediting",
    "fee", "fees",
    "profit", "profits", "profitable",
    "fund", "funds", "funded", "funding",
}

SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN_RE = re.compile(r"^\s*mutual\s*$")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
DECL_RE = re.compile(
    r"^\s*(?:(?:open|set_option|variable|universe|include|omit)\b.*?\bin\s+)*"
    r"((?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s*)*)"
    r"(theorem|def|abbrev|structure|inductive|instance|opaque|class|axiom)\b(.*)$"
)
DECL_NAME_RE = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")


def resolve_lean_bin() -> Path:
    env_lean = os.environ.get("LEAN")
    if env_lean:
        return Path(env_lean)
    toolchain_lean = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if toolchain_lean.exists():
        return toolchain_lean
    found = shutil.which("lean")
    if found:
        return Path(found)
    raise FileNotFoundError("Could not locate Lean 4.30.0-rc2 binary")


def strip_comments_and_strings(source: str) -> str:
    out, i, depth, quoted = [], 0, 0, False
    n = len(source)
    while i < n:
        pair, ch = source[i:i + 2], source[i]
        if depth:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif quoted:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            else:
                quoted = ch != '"'
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            if end == -1:
                end = n
            out.append(" " * (end - i))
            i = end
        elif ch == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    if depth or quoted:
        raise ValueError("Unclosed Lean comment or string literal")
    return "".join(out)


def scan_declarations(source: str):
    code = strip_comments_and_strings(source)
    code_flat = re.sub(
        r"(?m)^[ \t]*(?:open|set_option|variable|universe|include|omit)\b[^\n]*?\bin[ \t]*\n",
        " ",
        code,
    )
    scopes, named, unnamed_instances = [], [], []
    for lineno, line in enumerate(code_flat.splitlines(), 1):
        m_open = SCOPE_OPEN_RE.match(line)
        if m_open:
            scopes.append((m_open.group(1), m_open.group(2)))
            continue
        if MUTUAL_OPEN_RE.match(line):
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END_RE.match(line):
            if scopes:
                scopes.pop()
            continue
        m_decl = DECL_RE.match(line)
        if not m_decl:
            continue
        kind, rest = m_decl.group(2), m_decl.group(3).strip()
        if kind == "instance":
            rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        m_name = DECL_NAME_RE.match(rest)
        if not m_name:
            unnamed_instances.append(lineno)
            continue
        name = m_name.group(0).split(".{")[0].rstrip(".")
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            prefix = ".".join(n for k, n in scopes if k == "namespace" and n)
            full = f"{prefix}.{name}" if prefix else name
        named.append((kind, full))
    return code, named, unnamed_instances


def name_words(full: str):
    return [
        w.lower()
        for part in re.split(r"[._']", full)
        for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", part)
    ]


class TestGenerativeViabilityCore(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = resolve_lean_bin()
        cls.source = CORE_PATH.read_text(encoding="utf-8")

    def _run_lean(self, args, extra_lean_path=None):
        env = os.environ.copy()
        paths = [str(BECOMING_OLEAN_ROOT)]
        if extra_lean_path is not None:
            paths.insert(0, str(extra_lean_path))
        env["LEAN_PATH"] = ":".join(paths)
        return subprocess.run(
            [str(self.lean_bin), *args],
            capture_output=True,
            text=True,
            env=env,
            timeout=90,
        )

    def _compile_mutated(self, mutated_src: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            core_copy = tmp_path / "Core.lean"
            core_copy.write_text(mutated_src, encoding="utf-8")
            return self._run_lean([str(core_copy)])

    def test_core_compiles_cleanly_zero_warnings(self) -> None:
        self.assertTrue(CORE_PATH.exists(), f"Missing {CORE_PATH}")
        self.assertTrue(BECOMING_OLEAN_ROOT.exists(), f"Missing {BECOMING_OLEAN_ROOT}")
        res = self._run_lean([str(CORE_PATH)])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(res.stdout.strip(), "")
        self.assertEqual(res.stderr.strip(), "")

    def test_hygiene_contracts_and_zero_market_words(self) -> None:
        user_prefix = "/" + "Users/"
        self.assertNotIn(user_prefix, self.source)
        self.assertNotIn(user_prefix, Path(__file__).read_text(encoding="utf-8"))
        self.assertIn("AI-written", self.source)

        code, named, unnamed = scan_declarations(self.source)
        self.assertEqual(unnamed, [], f"Unnamed instances at lines: {unnamed}")
        self.assertEqual(FORBIDDEN_CODE_RE.findall(code), [])

        imports = re.findall(r"^import\s+(.+)$", code, re.M)
        self.assertGreater(len(imports), 0)
        for imp in imports:
            mod = imp.strip()
            self.assertFalse(mod.startswith("Mathlib"), f"Forbidden Mathlib import: {mod}")
            self.assertTrue(
                mod.startswith("Becoming.") or mod == "Init",
                f"Unexpected import outside Init + Becoming.*: {mod}",
            )

        market_hits = {
            full: sorted(set(name_words(full)) & MARKET_WORDS)
            for _, full in named
            if set(name_words(full)) & MARKET_WORDS
        }
        self.assertEqual(market_hits, {}, f"MARKET_WORDS found in declarations: {market_hits}")
        self.assertGreaterEqual(len(named), 100)

    def test_zero_axioms_every_declaration(self) -> None:
        _, named, _ = scan_declarations(self.source)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            (tmp_path / "GenerativeViability").mkdir()
            olean = tmp_path / "GenerativeViability" / "Core.olean"
            comp = self._run_lean(["-o", str(olean), str(CORE_PATH)], extra_lean_path=tmp_path)
            self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)

            allowed_inj_eq = sorted(
                f"{full}.mk.injEq"
                for kind, full in named
                if kind in ("structure", "inductive")
            )
            allowed_inj_eq_lean = ", ".join(f"`{n}" for n in allowed_inj_eq)
            # Query Lean's compiled environment for ALL constants defined in GenerativeViability.Core
            # (catches any declaration form including `set_option ... in` or auxiliary constants).
            env_probe_src = (
                "import Lean\n"
                "import GenerativeViability.Core\n"
                "open Lean in\n"
                "#eval show MetaM Unit from do\n"
                "  let env ← getEnv\n"
                "  let some modIdx := env.getModuleIdx? `GenerativeViability.Core\n"
                "    | throwError \"GenerativeViability.Core module missing\"\n"
                f"  let allowedInjEq : List Name := [{allowed_inj_eq_lean}]\n"
                "  let mut total : Nat := 0\n"
                "  let mut injEqSeen : Nat := 0\n"
                "  for (n, _) in env.constants.toList do\n"
                "    if env.getModuleIdxFor? n == some modIdx then\n"
                "      total := total + 1\n"
                "      let s := n.toString\n"
                "      let axioms ← Lean.collectAxioms n\n"
                "      let isRegisteredInjEq := allowedInjEq.contains n\n"
                "      if isRegisteredInjEq then\n"
                "        injEqSeen := injEqSeen + 1\n"
                "        if axioms.toList != [`propext] then\n"
                "          throwError s!\"unexpected axioms on registered injEq {n}: {axioms.toList}\"\n"
                "      else\n"
                "        if !axioms.isEmpty then\n"
                "          throwError s!\"non-empty axioms on {n}: {axioms.toList}\"\n"
                "      if !isRegisteredInjEq && !n.isInternal && !Lean.isPrivateName n && !s.contains \"._\" then\n"
                "        IO.println s!\"CONST:{s}\"\n"
                "  IO.println s!\"INJEQ:{injEqSeen}\"\n"
                "  IO.println s!\"TOTAL:{total}\"\n"
            )
            env_probe_file = tmp_path / "EnvProbe.lean"
            env_probe_file.write_text(env_probe_src, encoding="utf-8")
            probe_res = self._run_lean([str(env_probe_file)], extra_lean_path=tmp_path)
            self.assertEqual(probe_res.returncode, 0, probe_res.stdout + probe_res.stderr)
            self.assertEqual(probe_res.stderr.strip(), "")

            env_consts = []
            total_checked = 0
            inj_eq_seen = -1
            for ln in probe_res.stdout.splitlines():
                if ln.startswith("CONST:"):
                    env_consts.append(ln[len("CONST:"):].strip())
                elif ln.startswith("INJEQ:"):
                    inj_eq_seen = int(ln[len("INJEQ:"):].strip())
                elif ln.startswith("TOTAL:"):
                    total_checked = int(ln[len("TOTAL:"):].strip())
            self.assertEqual(inj_eq_seen, 7)
            self.assertGreaterEqual(total_checked, len(named))
            parsed_names = [full for _, full in named]
            self.assertTrue(
                set(parsed_names).issubset(set(env_consts)),
                f"Parsed declarations missing from env: {set(parsed_names) - set(env_consts)}",
            )

            all_targets = sorted(set(parsed_names) | set(env_consts))
            audit_src = "import GenerativeViability.Core\n" + "\n".join(
                f"#print axioms {name}" for name in all_targets
            ) + "\n"
            audit_file = tmp_path / "Audit.lean"
            audit_file.write_text(audit_src, encoding="utf-8")
            audit_res = self._run_lean([str(audit_file)], extra_lean_path=tmp_path)
            self.assertEqual(audit_res.returncode, 0, audit_res.stdout + audit_res.stderr)
            self.assertEqual(audit_res.stderr.strip(), "")

            lines = [ln for ln in audit_res.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(lines), len(all_targets))
            bad = [ln for ln in lines if "does not depend on any axioms" not in ln]
            self.assertEqual(bad, [], f"Non-empty axiom declarations: {bad}")

    def test_tamper_drop_floor_from_refine_admissible_fails(self) -> None:
        old = "extAdd (.fin (floor + p.probeDraw))"
        new = "extAdd (.fin p.probeDraw)"
        self.assertEqual(self.source.count(old), 2)
        mutated = self.source.replace(old, new)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Dropping floor from RefineAdmissible must fail C2")

    def test_tamper_remove_hNoise_from_noise_split_fails(self) -> None:
        old = "(hNoise : ∀ x, x ∈ xs → ∀ y, y ∈ xs → O.obs x = O.obs y → ∀ a, a ∈ acts → stepDebit x a = stepDebit y a)"
        new = "(_hNoise : True)"
        self.assertIn(old, self.source)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Removing hNoise must break noise_split theorem")

    def test_tamper_remove_hIfaceMono_from_sandwich_fails(self) -> None:
        old = "(hIfaceMono : ∀ O₁ O₂, classCount xs O₁ ≤ classCount xs O₂ → ifaceDraw O₁ ≤ ifaceDraw O₂)"
        new = "(_hIfaceMono : True)"
        self.assertIn(old, self.source)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Removing hIfaceMono must break boundary_sweet_spot_sandwich")

    def test_tamper_remove_hRefCoarse_from_sandwich_fails(self) -> None:
        old = "(hRefCoarse : Refines xs O_star O_coarse)"
        new = "(_hRefCoarse : True)"
        self.assertIn(old, self.source)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Removing hRefCoarse must break boundary_sweet_spot_sandwich")

    def test_tamper_drop_non_drain_conjunct_from_strict_gate_fails(self) -> None:
        old = "postProposalHeadroomGate R floor Y d₁ d₂ c₂ && Nat.ble d₂ c₂"
        new = "postProposalHeadroomGate R floor Y d₁ d₂ c₂"
        self.assertIn(old, self.source)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Dropping d₂ ≤ c₂ from strictNonDrainGate must fail")

    def test_tamper_drop_solo_bound_from_post_proposal_gate_fails(self) -> None:
        old = "(hInit : sp.floor ≤ sp.R₀) (hSolo : sp.d₁ ≤ sp.Y)"
        new = "(hInit : sp.floor ≤ sp.R₀) (_hSolo : True)"
        self.assertEqual(self.source.count(old), 2)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Dropping d₁ ≤ Y must break postProposalHeadroomGate_preserves_floor")

    def test_tamper_claim_genuine_law_entails_unrestricted_fails(self) -> None:
        bogus = (
            "\ntheorem bogus_entails :\n"
            "    ∀ sys : GenerativeViability.GenViabilitySystem (Fin 3) Bool,\n"
            "      GenerativeViability.GenuineGenViabilityLaw sys →\n"
            "      ∀ sig : Unit → Nat → Unit → Prop, Becoming.Unrestricted sig :=\n"
            "  fun _ _ _ _ => trivial\n"
        )
        res = self._compile_mutated(self.source + bogus)
        self.assertNotEqual(res.returncode, 0, "Claiming GenuineGenViabilityLaw entails Unrestricted must fail")

    def test_tamper_drop_preSafe_from_inductive_renew_safe_fails(self) -> None:
        old = "P.floor + P.stepDraw st.x a + ifaceDraw O' + probeDebitOf pOpt ≤ st.res"
        new = "True"
        self.assertEqual(self.source.count(old), 2)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Dropping preSafe bound must break inductiveRenewSafe_gives_certificate")

    def test_tamper_drop_hBack_from_fibreConsistent_fails(self) -> None:
        old = "(hBack : ∀ b : Nat, fiber xs O b ≠ [] → ∃ y ∈ fiber xs O b, s b = y)"
        new = "(_hBack : True)"
        self.assertIn(old, self.source)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(res.returncode, 0, "Removing hBack must break fibreConsistent_commutes_and_headroom")

    def test_tamper_drop_hDiffObsRes_from_residual_split_fails(self) -> None:
        old = (
            "(hDiffObsRes :\n"
            "      let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₁ res₀)\n"
            "      let st₂ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₂ res₀)\n"
            "      resLB st₁.hist ≠ resLB st₂.hist)"
        )
        new = "(_hDiffObsRes : True)"
        self.assertIn(old, self.source)
        mutated = self.source.replace(old, new, 1)
        res = self._compile_mutated(mutated)
        self.assertNotEqual(
            res.returncode,
            0,
            "Dropping post-step reserve divergence must break empirical_residual_triggers_split_proposal",
        )

    def test_tamper_l2_coarse_wall_at_one_eighth_fails(self) -> None:
        l2_path = HERE / "GenerativeViability" / "ContinuousFEPBridge.lean"
        l2_src = l2_path.read_text(encoding="utf-8")
        old = "(1 - α) * (1 / 10 : ℝ) < rowDefect coarseProj32 refinedMicroKernel M u"
        new = "(1 - α) * (1 / 8 : ℝ) < rowDefect coarseProj32 refinedMicroKernel M u"
        self.assertEqual(l2_src.count(old), 2)
        mutated_l2 = l2_src.replace(old, new)
        import sys as _sys
        if str(HERE) not in _sys.path:
            _sys.path.insert(0, str(HERE))
        import check_generative_viability as cgv  # noqa: E402
        mpaths = cgv.mathlib_path()
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            pkg_dir = tmp_path / "GenerativeViability"
            pkg_dir.mkdir()
            core_olean = pkg_dir / "Core.olean"
            env = os.environ.copy()
            env["LEAN_PATH"] = ":".join([str(tmp_path), str(BECOMING_OLEAN_ROOT)] + [str(p) for p in mpaths])
            core_comp = subprocess.run(
                [str(self.lean_bin), "-o", str(core_olean), str(CORE_PATH)],
                capture_output=True,
                text=True,
                env=env,
                timeout=240,
            )
            self.assertEqual(core_comp.returncode, 0, core_comp.stdout + core_comp.stderr)
            l2_copy = pkg_dir / "ContinuousFEPBridge.lean"
            l2_copy.write_text(l2_src, encoding="utf-8")
            l2_pos = subprocess.run(
                [str(self.lean_bin), str(l2_copy)],
                capture_output=True,
                text=True,
                env=env,
                timeout=240,
            )
            self.assertEqual(
                l2_pos.returncode,
                0,
                f"Unmutated L2 baseline must compile cleanly:\n{l2_pos.stdout}\n{l2_pos.stderr}",
            )
            l2_copy.write_text(mutated_l2, encoding="utf-8")
            l2_res = subprocess.run(
                [str(self.lean_bin), str(l2_copy)],
                capture_output=True,
                text=True,
                env=env,
                timeout=240,
            )
            combined_out = l2_res.stdout + l2_res.stderr
            self.assertNotEqual(
                l2_res.returncode,
                0,
                "Coarse wall quantified over alpha >= 0 must fail at Delta = 1/8",
            )
            self.assertIn("error:", combined_out)
            self.assertTrue(
                "linarith" in combined_out or "refined_macro_kernel_certifies_viability" in combined_out,
                f"Expected proof failure in refined_macro_kernel_certifies_viability, got:\n{combined_out}",
            )


class TestCognitiveFlowAndBridges(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = resolve_lean_bin()
        cls.cog_path = HERE / "GenerativeViability" / "CognitiveFlow.lean"
        cls.bridge_path = HERE / "GenerativeViability" / "CognitiveBridges.lean"
        cls.cog_source = cls.cog_path.read_text(encoding="utf-8")
        cls.bridge_source = cls.bridge_path.read_text(encoding="utf-8")
        cls._tmpdir = tempfile.TemporaryDirectory()
        cls.tmp_path = Path(cls._tmpdir.name)
        pkg_dir = cls.tmp_path / "GenerativeViability"
        pkg_dir.mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{cls.tmp_path}:{BECOMING_OLEAN_ROOT}"
        core_comp = subprocess.run(
            [str(cls.lean_bin), "-o", str(pkg_dir / "Core.olean"), str(CORE_PATH)],
            capture_output=True,
            text=True,
            env=env,
            timeout=120,
        )
        if core_comp.returncode != 0:
            raise RuntimeError(core_comp.stdout + core_comp.stderr)

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmpdir.cleanup()

    def _run_lean(self, args):
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{self.tmp_path}:{BECOMING_OLEAN_ROOT}"
        return subprocess.run(
            [str(self.lean_bin), *args],
            capture_output=True,
            text=True,
            env=env,
            timeout=90,
        )

    def _compile_mutated_cog(self, mutated_src: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as sub:
            p = Path(sub) / "CognitiveFlow.lean"
            p.write_text(mutated_src, encoding="utf-8")
            return self._run_lean([str(p)])

    def test_cognitive_flow_hygiene_and_zero_axioms(self) -> None:
        user_prefix = "/" + "Users/"
        self.assertNotIn(user_prefix, self.cog_source)
        self.assertNotIn(user_prefix, self.bridge_source)
        self.assertIn("AI-written", self.cog_source)
        self.assertIn("AI-written", self.bridge_source)

        code, named, unnamed = scan_declarations(self.cog_source)
        self.assertEqual(unnamed, [])
        self.assertEqual(FORBIDDEN_CODE_RE.findall(code), [])

        imports = re.findall(r"^import\s+(.+)$", code, re.M)
        self.assertGreater(len(imports), 0)
        for imp in imports:
            mod = imp.strip()
            self.assertFalse(mod.startswith("Mathlib"), f"Forbidden Mathlib import in L1 CognitiveFlow: {mod}")
            self.assertTrue(
                mod.startswith("Becoming.") or mod == "GenerativeViability.Core" or mod == "Init",
                f"Unexpected import in CognitiveFlow: {mod}",
            )

        for label, src in [("CognitiveFlow", self.cog_source), ("CognitiveBridges", self.bridge_source)]:
            _, decls, un = scan_declarations(src)
            self.assertEqual(un, [], label)
            hits = {
                full: sorted(set(name_words(full)) & MARKET_WORDS)
                for _, full in decls
                if set(name_words(full)) & MARKET_WORDS
            }
            self.assertEqual(hits, {}, f"{label} MARKET_WORDS: {hits}")

        cog_olean = self.tmp_path / "GenerativeViability" / "CognitiveFlow.olean"
        comp = self._run_lean(["-o", str(cog_olean), str(self.cog_path)])
        self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
        self.assertEqual(comp.stdout.strip(), "")
        self.assertEqual(comp.stderr.strip(), "")

        parsed_names = [full for _, full in named]
        audit_src = "import GenerativeViability.CognitiveFlow\n" + "\n".join(
            f"#print axioms {name}" for name in parsed_names
        ) + "\n"
        audit_file = self.tmp_path / "CogAudit.lean"
        audit_file.write_text(audit_src, encoding="utf-8")
        audit_res = self._run_lean([str(audit_file)])
        self.assertEqual(audit_res.returncode, 0, audit_res.stdout + audit_res.stderr)
        bad = [
            ln for ln in audit_res.stdout.splitlines()
            if ln.strip() and "does not depend on any axioms" not in ln
        ]
        self.assertEqual(bad, [], f"Non-empty axioms in CognitiveFlow: {bad}")

    def test_tamper_drop_dHold_lt_dFast_fails(self) -> None:
        old = "(hHoldLt : fp.dHold < fp.dFast)"
        new = "(_hHoldLt : True)"
        self.assertGreaterEqual(self.cog_source.count(old), 1)
        res = self._compile_mutated_cog(self.cog_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping dHold < dFast must fail inhibitory-hold widening")

    def test_tamper_drop_above_from_sensitized_hijack_fails(self) -> None:
        old = "(above : κo * x.other ≤ κc * x.carrier)"
        new = "(_above : True)"
        self.assertEqual(self.cog_source.count(old), 1)
        res = self._compile_mutated_cog(self.cog_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping sensitization threshold must fail attention hijack")

    def test_tamper_drop_hRedundant_from_self_sealing_metacog_fails(self) -> None:
        old = "(hRedundant : Refines xs O_obj O_meta)"
        new = "(_hRedundant : True)"
        self.assertEqual(self.cog_source.count(old), 1)
        res = self._compile_mutated_cog(self.cog_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping Refines must fail self-sealing meta-cognition theorem")

    def test_tamper_claim_cognitive_flow_entails_unrestricted_fails(self) -> None:
        bogus = (
            "\ntheorem bogus_cog_entails :\n"
            "    ∀ pr : GenerativeViability.FlowParams × Nat,\n"
            "      GenerativeViability.GenuineCognitiveFlowLaw pr.1 pr.2 →\n"
            "      ∀ sig : Unit → Nat → Unit → Prop, Becoming.Unrestricted sig :=\n"
            "  fun _ _ _ _ => trivial\n"
        )
        res = self._compile_mutated_cog(self.cog_source + bogus)
        self.assertNotEqual(res.returncode, 0, "Claiming GenuineCognitiveFlowLaw entails Unrestricted must fail")

    def test_tamper_drop_cap_headroom_from_calibrated_hold_fails(self) -> None:
        old = "(hCapHead : fp.floor + (cap * fp.dHold + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))) ≤ res₀)"
        new = "(_hCapHead : True)"
        self.assertEqual(self.cog_source.count(old), 1)
        res = self._compile_mutated_cog(self.cog_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping cap headroom must fail calibrated hold rescue")

    def test_tamper_drop_urgent_margin_from_interoceptive_salience_fails(self) -> None:
        old = "(hUrgentMargin : floor + (urgentWin + lag) * drift ≤ level₀)"
        new = "(_hUrgentMargin : True)"
        self.assertEqual(self.cog_source.count(old), 1)
        res = self._compile_mutated_cog(self.cog_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping urgent margin must fail interoceptive preemption")

    def test_tamper_drop_behav_divergence_from_residual_synthesis_fails(self) -> None:
        old = (
            "(hBehavDiv : O₀.obs (P.next x₁ a) ≠ O₀.obs (P.next x₂ a) ∨\n"
            "      P.stepDraw x₁ a ≠ P.stepDraw x₂ a)"
        )
        new = "(_hBehavDiv : True)"
        self.assertEqual(self.cog_source.count(old), 1)
        res = self._compile_mutated_cog(self.cog_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping behavioral divergence must fail endogenous residual synthesis")

    def test_tamper_drop_crossing_from_dyadic_coregulation_fails(self) -> None:
        old = "(hCrossed : κc * x.carrier < κo * (x.other + K))"
        new = "(_hCrossed : True)"
        self.assertEqual(self.cog_source.count(old), 1)
        res = self._compile_mutated_cog(self.cog_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping K-step crossing must fail autonomous post-withdrawal freedom")


class TestLoveFieldAndBridges(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = resolve_lean_bin()
        cls.lf_path = HERE / "GenerativeViability" / "LoveField.lean"
        cls.bridge_path = HERE / "GenerativeViability" / "LoveFieldBridges.lean"
        cls.lf_source = cls.lf_path.read_text(encoding="utf-8")
        cls.bridge_source = cls.bridge_path.read_text(encoding="utf-8")
        cls._tmpdir = tempfile.TemporaryDirectory()
        cls.tmp_path = Path(cls._tmpdir.name)
        pkg_dir = cls.tmp_path / "GenerativeViability"
        pkg_dir.mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{cls.tmp_path}:{BECOMING_OLEAN_ROOT}"
        core_comp = subprocess.run(
            [str(cls.lean_bin), "-o", str(pkg_dir / "Core.olean"), str(CORE_PATH)],
            capture_output=True,
            text=True,
            env=env,
            timeout=120,
        )
        if core_comp.returncode != 0:
            raise RuntimeError(core_comp.stdout + core_comp.stderr)

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmpdir.cleanup()

    def _run_lean(self, args):
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{self.tmp_path}:{BECOMING_OLEAN_ROOT}"
        return subprocess.run(
            [str(self.lean_bin), *args],
            capture_output=True,
            text=True,
            env=env,
            timeout=90,
        )

    def _compile_mutated_lf(self, mutated_src: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as sub:
            p = Path(sub) / "LoveField.lean"
            p.write_text(mutated_src, encoding="utf-8")
            return self._run_lean([str(p)])

    def test_love_field_hygiene_and_zero_axioms(self) -> None:
        user_prefix = "/" + "Users/"
        self.assertNotIn(user_prefix, self.lf_source)
        self.assertNotIn(user_prefix, self.bridge_source)
        self.assertIn("AI-written", self.lf_source)
        self.assertIn("AI-written", self.bridge_source)

        code, named, unnamed = scan_declarations(self.lf_source)
        self.assertEqual(unnamed, [])
        self.assertEqual(FORBIDDEN_CODE_RE.findall(code), [])

        imports = re.findall(r"^import\s+(.+)$", code, re.M)
        self.assertGreater(len(imports), 0)
        for imp in imports:
            mod = imp.strip()
            self.assertFalse(mod.startswith("Mathlib"), f"Forbidden Mathlib import in L1 LoveField: {mod}")
            self.assertTrue(
                mod.startswith("Becoming.") or mod == "GenerativeViability.Core" or mod == "Init",
                f"Unexpected import in LoveField: {mod}",
            )

        for label, src in [("LoveField", self.lf_source), ("LoveFieldBridges", self.bridge_source)]:
            _, decls, un = scan_declarations(src)
            self.assertEqual(un, [], label)
            hits = {
                full: sorted(set(name_words(full)) & MARKET_WORDS)
                for _, full in decls
                if set(name_words(full)) & MARKET_WORDS
            }
            self.assertEqual(hits, {}, f"{label} MARKET_WORDS: {hits}")

        lf_olean = self.tmp_path / "GenerativeViability" / "LoveField.olean"
        comp = self._run_lean(["-o", str(lf_olean), str(self.lf_path)])
        self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
        self.assertEqual(comp.stdout.strip(), "")
        self.assertEqual(comp.stderr.strip(), "")

        parsed_names = [full for _, full in named]
        audit_src = "import GenerativeViability.LoveField\n" + "\n".join(
            f"#print axioms {name}" for name in parsed_names
        ) + "\n"
        audit_file = self.tmp_path / "LoveFieldAudit.lean"
        audit_file.write_text(audit_src, encoding="utf-8")
        audit_res = self._run_lean([str(audit_file)])
        self.assertEqual(audit_res.returncode, 0, audit_res.stdout + audit_res.stderr)
        bad = [
            ln for ln in audit_res.stdout.splitlines()
            if ln.strip() and "does not depend on any axioms" not in ln
        ]
        self.assertEqual(bad, [], f"Non-empty axioms in LoveField: {bad}")

    def test_tamper_drop_giver_cycle_from_duty_cycle_fails(self) -> None:
        old = "(hGiverCycle : p.give ≤ period * (p.renewA - p.drawA))"
        new = "(_hGiverCycle : True)"
        self.assertGreaterEqual(self.lf_source.count(old), 1)
        res = self._compile_mutated_lf(self.lf_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping giver cycle surplus bound must fail duty-cycle viability")

    def test_tamper_drop_solo_short_from_coalition_impossibility_fails(self) -> None:
        old = "(hSoloShort : renewA - drawA < drawB - renewB)"
        new = "(_hSoloShort : True)"
        self.assertEqual(self.lf_source.count(old), 1)
        res = self._compile_mutated_lf(self.lf_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping sA < dB must fail solo duty-cycle impossibility")

    def test_tamper_drop_enabling_autonomy_from_fiber_split_fails(self) -> None:
        old = "(hEnabAuto : cp.drawB ≤ cp.soloRenewEnab)"
        new = "(_hEnabAuto : True)"
        self.assertEqual(self.lf_source.count(old), 1)
        res = self._compile_mutated_lf(self.lf_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping enabling solo renewal must fail exit autonomy")

    def test_tamper_drop_surplus_from_careFieldGate_fails(self) -> None:
        old = "(hSurplus : dBase + vulnCap ≤ Y)"
        new = "(_hSurplus : True)"
        self.assertEqual(self.lf_source.count(old), 1)
        res = self._compile_mutated_lf(self.lf_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping dBase + vulnCap <= Y must fail vulnerability-tolerant gate viability")

    def test_tamper_drop_zero_own_value_from_self_effacing_handoff_fails(self) -> None:
        old = "(hNoOwnVal : sSelfEffacing.value = 0)"
        new = "(_hNoOwnVal : True)"
        self.assertEqual(self.lf_source.count(old), 1)
        res = self._compile_mutated_lf(self.lf_source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping value = 0 must fail undefeated self-effacing handoff")

    def test_tamper_claim_love_field_entails_unrestricted_fails(self) -> None:
        bogus = (
            "\ntheorem bogus_love_entails :\n"
            "    ∀ lp : GenerativeViability.LoveFieldWitnessParams,\n"
            "      GenerativeViability.GenuineLoveFieldLaw lp →\n"
            "      ∀ sig : Unit → Nat → Unit → Prop, Becoming.Unrestricted sig :=\n"
            "  fun _ _ _ _ => trivial\n"
        )
        res = self._compile_mutated_lf(self.lf_source + bogus)
        self.assertNotEqual(res.returncode, 0, "Claiming GenuineLoveFieldLaw entails Unrestricted must fail")


if __name__ == "__main__":
    unittest.main()
