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
   and zero hardcoded user home paths.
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
# The five L1 reading modules split from ReserveCoupledReading on 30 November 2026 (row NPF),
# in import order, each with the reading modules it imports.
COG_MODULES = (
    ("ReserveCoupledReading", ()),
    ("HoldBeforeSteering", ("ReserveCoupledReading",)),
    ("RefinedReadingPartitions", ("ReserveCoupledReading",)),
    ("CoRegulationAndNetworks", ("ReserveCoupledReading",)),
    ("PlanTransferAndOptions", ()),
)
# Registered structure injEq lemmas per module (7 in all, as before the split).
COG_EXPECTED_INJ_EQ = {
    "ReserveCoupledReading": 4,
    "HoldBeforeSteering": 3,
    "RefinedReadingPartitions": 0,
    "CoRegulationAndNetworks": 0,
    "PlanTransferAndOptions": 0,
}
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


def _load_cgv():
    import sys as _sys
    if str(HERE) not in _sys.path:
        _sys.path.insert(0, str(HERE))
    import check_generative_viability as cgv  # noqa: E402
    return cgv


def _assert_l1_env_zero_axioms(
    tc: unittest.TestCase,
    run_lean,
    module_name: str,
    lean_file: Path,
    source: str,
    tmp_path: Path,
    expected_inj_eq: int,
) -> None:
    _, named, _ = scan_declarations(source)
    pkg_dir = tmp_path / "GenerativeViability"
    pkg_dir.mkdir(exist_ok=True)
    rel_mod = module_name.split(".")[-1]
    olean = pkg_dir / f"{rel_mod}.olean"
    comp = run_lean(["-o", str(olean), str(lean_file)], extra_lean_path=tmp_path)
    tc.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
    tc.assertEqual(comp.stdout.strip(), "", comp.stdout)
    tc.assertEqual(comp.stderr.strip(), "", comp.stderr)

    allowed_inj_eq = sorted(
        f"{full}.mk.injEq"
        for kind, full in named
        if kind in ("structure", "inductive")
    )
    allowed_inj_eq_lean = ", ".join(f"`{n}" for n in allowed_inj_eq)
    env_probe_src = (
        "import Lean\n"
        f"import {module_name}\n"
        "open Lean in\n"
        "#eval show MetaM Unit from do\n"
        "  let env ← getEnv\n"
        f"  let some modIdx := env.getModuleIdx? `{module_name}\n"
        f"    | throwError \"{module_name} module missing\"\n"
        f"  let allowedInjEq : List Name := [{allowed_inj_eq_lean}]\n"
        "  let mut total : Nat := 0\n"
        "  let mut injEqSeen : Nat := 0\n"
        "  let mut congrSeen : Nat := 0\n"
        "  let mut nonempty : List String := []\n"
        "  for (n, _) in env.constants.toList do\n"
        "    if env.getModuleIdxFor? n == some modIdx then\n"
        "      total := total + 1\n"
        "      let s := n.toString\n"
        "      if s.endsWith \".congr_simp\" then\n"
        "        congrSeen := congrSeen + 1\n"
        "      let axioms ← Lean.collectAxioms n\n"
        "      let isRegisteredInjEq := allowedInjEq.contains n\n"
        "      if isRegisteredInjEq then\n"
        "        injEqSeen := injEqSeen + 1\n"
        "        if axioms.toList != [`propext] then\n"
        "          throwError s!\"unexpected axioms on registered injEq {n}: {axioms.toList}\"\n"
        "      else\n"
        "        if !axioms.isEmpty then\n"
        "          nonempty := nonempty.concat s!\"{s}:{axioms.toList}\"\n"
        "      if !isRegisteredInjEq && !n.isInternal && !Lean.isPrivateName n && !s.contains \"._\" then\n"
        "        IO.println s!\"CONST:{s}\"\n"
        "  IO.println s!\"INJEQ:{injEqSeen}\"\n"
        "  IO.println s!\"CONGR:{congrSeen}\"\n"
        "  IO.println s!\"NONEMPTY:{nonempty}\"\n"
        "  IO.println s!\"TOTAL:{total}\"\n"
    )
    probe_name = f"EnvProbe_{rel_mod}.lean"
    env_probe_file = tmp_path / probe_name
    env_probe_file.write_text(env_probe_src, encoding="utf-8")
    probe_res = run_lean([str(env_probe_file)], extra_lean_path=tmp_path)
    tc.assertEqual(probe_res.returncode, 0, probe_res.stdout + probe_res.stderr)
    tc.assertEqual(probe_res.stderr.strip(), "")

    env_consts = []
    total_checked = 0
    inj_eq_seen = -1
    congr_seen = -1
    nonempty_line = ""
    for ln in probe_res.stdout.splitlines():
        if ln.startswith("CONST:"):
            env_consts.append(ln[len("CONST:"):].strip())
        elif ln.startswith("INJEQ:"):
            inj_eq_seen = int(ln[len("INJEQ:"):].strip())
        elif ln.startswith("CONGR:"):
            congr_seen = int(ln[len("CONGR:"):].strip())
        elif ln.startswith("NONEMPTY:"):
            nonempty_line = ln.strip()
        elif ln.startswith("TOTAL:"):
            total_checked = int(ln[len("TOTAL:"):].strip())
    tc.assertEqual(inj_eq_seen, expected_inj_eq)
    tc.assertEqual(congr_seen, 0, f"{module_name} had .congr_simp constants: {congr_seen}")
    tc.assertEqual(nonempty_line, "NONEMPTY:[]", f"{module_name} non-empty axioms: {nonempty_line}")
    tc.assertGreaterEqual(total_checked, len(named))
    parsed_names = [full for _, full in named]
    tc.assertTrue(
        set(parsed_names).issubset(set(env_consts)),
        f"Parsed declarations missing from env: {set(parsed_names) - set(env_consts)}",
    )

    all_targets = sorted(set(parsed_names) | set(env_consts))
    audit_src = f"import {module_name}\n" + "\n".join(
        f"#print axioms {name}" for name in all_targets
    ) + "\n"
    audit_file = tmp_path / f"Audit_{rel_mod}.lean"
    audit_file.write_text(audit_src, encoding="utf-8")
    audit_res = run_lean([str(audit_file)], extra_lean_path=tmp_path)
    tc.assertEqual(audit_res.returncode, 0, audit_res.stdout + audit_res.stderr)
    tc.assertEqual(audit_res.stderr.strip(), "")

    lines = [ln for ln in audit_res.stdout.splitlines() if ln.strip()]
    tc.assertEqual(len(lines), len(all_targets))
    bad = [ln for ln in lines if "does not depend on any axioms" not in ln]
    tc.assertEqual(bad, [], f"Non-empty axiom declarations in {module_name}: {bad}")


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
        with tempfile.TemporaryDirectory() as tmp:
            _assert_l1_env_zero_axioms(
                self,
                self._run_lean,
                "GenerativeViability.Core",
                CORE_PATH,
                self.source,
                Path(tmp),
                expected_inj_eq=7,
            )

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
            "      GenerativeViability.ClosedLoopKeepsFloorAndSplits sys →\n"
            "      ∀ sig : Unit → Nat → Unit → Prop, Becoming.Unrestricted sig :=\n"
            "  fun _ _ _ _ => trivial\n"
        )
        res = self._compile_mutated(self.source + bogus)
        self.assertNotEqual(res.returncode, 0, "Claiming ClosedLoopKeepsFloorAndSplits entails Unrestricted must fail")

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

    def test_tamper_gap4c_drop_hIncompat_from_universal_tension_fails(self) -> None:
        old = (
            "(hIncompat : ∃ y₁ y₂ : X, O₀.obs y₁ = O₀.obs y₂ ∧\n"
            "      ∀ a : Act, ¬ (acceptable y₁ a ∧ acceptable y₂ a))"
        )
        new = "(_hIncompat : True)"
        self.assertEqual(self.source.count(old), 2)
        res = self._compile_mutated(self.source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping hIncompat must break universal_tension_split_opens_correction")

    def test_tamper_gap4c_drop_hPostPolicy_from_universal_tension_fails(self) -> None:
        old = "(hPostPolicy : ∃ π : Nat → Act, ∀ s : X, acceptable s (π ((splitBy O₀ p).obs s)))"
        new = "(_hPostPolicy : True)"
        self.assertEqual(self.source.count(old), 1)
        res = self._compile_mutated(self.source.replace(old, new, 1))
        self.assertNotEqual(res.returncode, 0, "Dropping hPostPolicy must break universal_tension_split_opens_correction")

    def test_core_gap4c_universal_instantiation_probe(self) -> None:
        probe_src = (
            "import GenerativeViability.Core\n"
            "open GenerativeViability Becoming\n"
            "def probePlant : Plant Nat Bool where\n"
            "  next n _ := n % 2\n"
            "  stepDraw n b := if (n % 2 == 0) == b then 0 else 3\n"
            "  renewal _ _ := 1\n"
            "  infeasible _ _ := false\n"
            "  floor := 1\n"
            "def probeO0 : Partition Nat := ⟨fun _ => 0, 1⟩\n"
            "def probeP : Probe Nat := ⟨fun n => n % 2, 1⟩\n"
            "def probeAccept (n : Nat) (b : Bool) : Prop := (n % 2 == 0) = b\n"
            "example :\n"
            "    let st₀ := initClosedState probeO0 0 5\n"
            "    let st₁ := closedLoopStep probePlant [0, 1] [false, true] (fun _ => 0) [probeP] false st₀\n"
            "    st₁.O = splitBy probeO0 probeP ∧\n"
            "    classCount [0, 1] probeO0 < classCount [0, 1] st₁.O ∧\n"
            "    OpenedCorrection.OpensAlong\n"
            "      (closedLoopProcess probePlant [0, 1] [false, true] (fun _ => 0) [probeP] false)\n"
            "      (fun st s => st.O.obs s) probeAccept (fun st _ => probePlant.floor ≤ st.res) st₀ st₁ := by\n"
            "  have hAdm : RefineAdmissible (compatible [0, 1] probeO0 (initClosedState probeO0 0 5).hist)\n"
            "      [false, true] probePlant.stepDebit (fun _ => 0) probePlant.floor probeO0 5 probeP :=\n"
            "    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp rfl\n"
            "  have h := universal_tension_split_opens_correction probePlant [0, 1] [false, true]\n"
            "    (fun _ => 0) probeO0 [probeP] false 0 5 probeP probeAccept (.head _) (by decide) (.head _)\n"
            "    hAdm (fun q hq _ => ListTests.mem_singleton_iff.mp hq)\n"
            "    ⟨0, 1, rfl, fun a ⟨ha1, ha2⟩ => by\n"
            "      dsimp [probeAccept] at ha1 ha2\n"
            "      cases a <;> simp_all⟩\n"
            "    ⟨fun o => Nat.beq o (pairCode 0 0), fun s => by\n"
            "      dsimp [probeAccept, splitBy, probeO0, probeP]\n"
            "      have hm : s % 2 = 0 ∨ s % 2 = 1 := Nat.mod_two_eq_zero_or_one s\n"
            "      rcases hm with hs | hs <;> simp [hs] <;> decide⟩\n"
            "  exact ⟨h.1, h.2.1, h.2.2.2⟩\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "Gap4cProbe.lean"
            p.write_text(probe_src, encoding="utf-8")
            res = self._run_lean([str(p)])
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)


class TestCognitiveFlowAndBridges(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = resolve_lean_bin()
        cls.cog_paths = {name: HERE / "GenerativeViability" / f"{name}.lean" for name, _ in COG_MODULES}
        cls.cog_sources = {name: path.read_text(encoding="utf-8") for name, path in cls.cog_paths.items()}
        cls.bridge_path = HERE / "GenerativeViability" / "ReserveCoupledReadingBridges.lean"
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

    def _run_lean(self, args, extra_lean_path=None):
        env = os.environ.copy()
        paths = [str(self.tmp_path), str(BECOMING_OLEAN_ROOT)]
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

    def _run_lean_with_mathlib(self, args, extra_lean_paths=None):
        cgv = _load_cgv()
        mpaths = cgv.mathlib_path()
        env = os.environ.copy()
        paths = [str(p) for p in (extra_lean_paths or [])] + [str(BECOMING_OLEAN_ROOT)] + [str(p) for p in mpaths]
        env["LEAN_PATH"] = ":".join(paths)
        return subprocess.run(
            [str(self.lean_bin), *args],
            capture_output=True,
            text=True,
            env=env,
            timeout=240,
        )

    def _ensure_cog_olean(self, name: str = "ReserveCoupledReading") -> Path:
        for dep in dict(COG_MODULES)[name]:
            self._ensure_cog_olean(dep)
        cog_olean = self.tmp_path / "GenerativeViability" / f"{name}.olean"
        if not cog_olean.exists():
            comp = self._run_lean(["-o", str(cog_olean), str(self.cog_paths[name])])
            self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
        return cog_olean

    def _cog_count(self, old: str) -> int:
        """Occurrences of `old` across the five L1 reading modules."""
        return sum(src.count(old) for src in self.cog_sources.values())

    def _compile_mutated_module(self, name: str, mutated_src: str) -> subprocess.CompletedProcess:
        for dep in dict(COG_MODULES)[name]:
            self._ensure_cog_olean(dep)
        with tempfile.TemporaryDirectory() as sub:
            p = Path(sub) / f"{name}.lean"
            p.write_text(mutated_src, encoding="utf-8")
            return self._run_lean([str(p)])

    def _compile_cog_replacing(self, old: str, new: str) -> subprocess.CompletedProcess:
        """Replace the first occurrence of `old` in the first reading module holding it, and compile that module."""
        for name, _ in COG_MODULES:
            src = self.cog_sources[name]
            if old in src:
                return self._compile_mutated_module(name, src.replace(old, new, 1))
        raise AssertionError(f"tamper target not found in any reading module: {old!r}")

    def test_cognitive_flow_hygiene_and_zero_axioms(self) -> None:
        user_prefix = "/" + "Users/"
        for name, deps in COG_MODULES:
            source = self.cog_sources[name]
            self.assertNotIn(user_prefix, source, name)

            code, named, unnamed = scan_declarations(source)
            self.assertEqual(unnamed, [], name)
            self.assertEqual(FORBIDDEN_CODE_RE.findall(code), [], name)

            imports = re.findall(r"^import\s+(.+)$", code, re.M)
            self.assertGreater(len(imports), 0, name)
            allowed_project = {"GenerativeViability.Core", "Init"} | {f"GenerativeViability.{d}" for d in deps}
            for imp in imports:
                mod = imp.strip()
                self.assertFalse(mod.startswith("Mathlib"), f"Forbidden Mathlib import in L1 {name}: {mod}")
                self.assertTrue(
                    mod.startswith("Becoming.") or mod in allowed_project,
                    f"Unexpected import in {name}: {mod}",
                )

            hits = {
                full: sorted(set(name_words(full)) & MARKET_WORDS)
                for _, full in named
                if set(name_words(full)) & MARKET_WORDS
            }
            self.assertEqual(hits, {}, f"{name} MARKET_WORDS: {hits}")

            _assert_l1_env_zero_axioms(
                self,
                self._run_lean,
                f"GenerativeViability.{name}",
                self.cog_paths[name],
                source,
                self.tmp_path,
                expected_inj_eq=COG_EXPECTED_INJ_EQ[name],
            )

    def test_cognitive_bridges_hygiene_and_standard_axioms(self) -> None:
        cgv = _load_cgv()
        mpaths = cgv.mathlib_path()
        user_prefix = "/" + "Users/"
        self.assertNotIn(user_prefix, self.bridge_source)

        code, named, unnamed = scan_declarations(self.bridge_source)
        self.assertEqual(unnamed, [], f"Unnamed instances in ReserveCoupledReadingBridges: {unnamed}")
        self.assertEqual(FORBIDDEN_CODE_RE.findall(code), [])
        self.assertIsNone(
            re.search(r"(?m)^[ \t]*(?:open|set_option|variable|universe|include|omit)\b[^\n]*?\bin[ \t]*\n", code),
            "Multi-line open ... in before declaration breaks check_generative_viability",
        )
        self.assertIsNone(re.search(r"\blet\s+rec\b", code), "let rec forbidden in ReserveCoupledReadingBridges")
        self.assertGreaterEqual(len(named), 4)

        hits = {
            full: sorted(set(name_words(full)) & MARKET_WORDS)
            for _, full in named
            if set(name_words(full)) & MARKET_WORDS
        }
        self.assertEqual(hits, {}, f"ReserveCoupledReadingBridges MARKET_WORDS: {hits}")

        imports = re.findall(r"^import\s+(.+)$", code, re.M)
        self.assertGreater(len(imports), 0)
        for imp in imports:
            mod = imp.strip()
            self.assertFalse(
                any(mod == bad or mod.startswith(bad) for bad in cgv.FORBIDDEN_UNBUILT_MATHLIB),
                f"Forbidden unbuilt Mathlib import in ReserveCoupledReadingBridges: {mod}",
            )
            if mod.startswith("Mathlib"):
                rel = mod.replace(".", "/") + ".olean"
                self.assertTrue(
                    any((base / rel).is_file() for base in mpaths),
                    f"Mathlib .olean not prebuilt: {mod}",
                )

        with tempfile.TemporaryDirectory() as btmp:
            bridge_tmp = Path(btmp)
            pkg_dir = bridge_tmp / "GenerativeViability"
            pkg_dir.mkdir()
            for sibling in (
                "Core.olean",
                "ReserveCoupledReading.olean",
                "HoldBeforeSteering.olean",
                "ContinuousFEPBridge.olean",
                "DynamicSubalgebraBoundary.olean",
            ):
                src_olean = BECOMING_OLEAN_ROOT / "GenerativeViability" / sibling
                self.assertTrue(src_olean.exists(), f"Missing prebuilt sibling {src_olean}")
                shutil.copy2(src_olean, pkg_dir / sibling)
            bridge_olean = pkg_dir / "ReserveCoupledReadingBridges.olean"
            comp = self._run_lean_with_mathlib(
                ["-o", str(bridge_olean), str(self.bridge_path)],
                extra_lean_paths=[bridge_tmp],
            )
            self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
            self.assertEqual(comp.stdout.strip(), "", comp.stdout)
            self.assertEqual(comp.stderr.strip(), "", comp.stderr)

            probe_src = (
                "import Lean\n"
                "import GenerativeViability.ReserveCoupledReadingBridges\n"
                "open Lean in\n"
                "#eval show MetaM Unit from do\n"
                "  let env ← getEnv\n"
                "  let some modIdx := env.getModuleIdx? `GenerativeViability.ReserveCoupledReadingBridges\n"
                "    | throwError \"GenerativeViability.ReserveCoupledReadingBridges module missing\"\n"
                "  let stdAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]\n"
                "  let mut total : Nat := 0\n"
                "  let mut badAxioms : List String := []\n"
                "  for (n, _) in env.constants.toList do\n"
                "    if env.getModuleIdxFor? n == some modIdx then\n"
                "      total := total + 1\n"
                "      let s := n.toString\n"
                "      let axioms ← Lean.collectAxioms n\n"
                "      if !axioms.toList.all (fun a => stdAxioms.contains a) then\n"
                "        badAxioms := badAxioms.concat s!\"{s}:{axioms.toList}\"\n"
                "      if !n.isInternal && !Lean.isPrivateName n && !s.contains \"._\" then\n"
                "        IO.println s!\"CONST:{s}\"\n"
                "      IO.println s!\"ANYCONST:{s}\"\n"
                "  IO.println s!\"BADAXIOMS:{badAxioms}\"\n"
                "  IO.println s!\"TOTAL:{total}\"\n"
            )
            probe_file = bridge_tmp / "BridgeEnvProbe.lean"
            probe_file.write_text(probe_src, encoding="utf-8")
            probe_res = self._run_lean_with_mathlib([str(probe_file)], extra_lean_paths=[bridge_tmp])
            self.assertEqual(probe_res.returncode, 0, probe_res.stdout + probe_res.stderr)
            self.assertEqual(probe_res.stderr.strip(), "")

            env_consts = []
            any_consts = []
            bad_axioms_line = ""
            total_checked = 0
            for ln in probe_res.stdout.splitlines():
                if ln.startswith("CONST:"):
                    env_consts.append(ln[len("CONST:"):].strip())
                elif ln.startswith("ANYCONST:"):
                    any_consts.append(ln[len("ANYCONST:"):].strip())
                elif ln.startswith("BADAXIOMS:"):
                    bad_axioms_line = ln.strip()
                elif ln.startswith("TOTAL:"):
                    total_checked = int(ln[len("TOTAL:"):].strip())

            self.assertEqual(bad_axioms_line, "BADAXIOMS:[]", bad_axioms_line)
            self.assertGreaterEqual(total_checked, len(named))
            all_market_hits = {
                cname: sorted(set(name_words(cname)) & MARKET_WORDS)
                for cname in any_consts
                if set(name_words(cname)) & MARKET_WORDS
            }
            self.assertEqual(all_market_hits, {}, f"MARKET_WORDS in ReserveCoupledReadingBridges env: {all_market_hits}")
            parsed_names = [full for _, full in named]
            self.assertTrue(
                set(parsed_names).issubset(set(env_consts)),
                f"Parsed declarations missing from ReserveCoupledReadingBridges env: {set(parsed_names) - set(env_consts)}",
            )

            all_targets = sorted(set(parsed_names) | set(env_consts))
            audit_src = "import GenerativeViability.ReserveCoupledReadingBridges\n" + "\n".join(
                f"#print axioms {name}" for name in all_targets
            ) + "\n"
            audit_file = bridge_tmp / "BridgeAxiomAudit.lean"
            audit_file.write_text(audit_src, encoding="utf-8")
            audit_res = self._run_lean_with_mathlib([str(audit_file)], extra_lean_paths=[bridge_tmp])
            self.assertEqual(audit_res.returncode, 0, audit_res.stdout + audit_res.stderr)
            self.assertEqual(audit_res.stderr.strip(), "")
            self.assertNotIn("sorryAx", audit_res.stdout)
            allowed_std = {"propext", "Classical.choice", "Quot.sound"}
            for dname in all_targets:
                if f"'{dname}' does not depend on any axioms" in audit_res.stdout:
                    continue
                m = re.search(
                    r"'" + re.escape(dname) + r"' depends on axioms:\s*\[([^\]]*)\]",
                    audit_res.stdout,
                )
                self.assertIsNotNone(m, f"Missing/unexpected #print axioms for {dname}:\n{audit_res.stdout}")
                axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
                self.assertTrue(axs <= allowed_std, f"Disallowed axiom on {dname}: {axs}")

    def test_tamper_drop_dHold_lt_dFast_fails(self) -> None:
        old = "(hHoldLt : fp.dHold < fp.dFast)"
        new = "(_hHoldLt : True)"
        self.assertGreaterEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping dHold < dFast must fail inhibitory-hold widening")

    def test_tamper_drop_above_from_sensitized_hijack_fails(self) -> None:
        old = "(above : κo * x.other ≤ κc * x.carrier)"
        new = "(_above : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping sensitization threshold must fail attention hijack")

    def test_tamper_drop_hRedundant_from_self_sealing_metacog_fails(self) -> None:
        old = "(hRedundant : Refines xs O_obj O_meta)"
        new = "(_hRedundant : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping Refines must fail self-sealing meta-cognition theorem")

    def test_tamper_claim_cognitive_flow_entails_unrestricted_fails(self) -> None:
        bogus = (
            "\ntheorem bogus_cog_entails :\n"
            "    ∀ pr : GenerativeViability.FlowParams × Nat,\n"
            "      GenerativeViability.HoldKeepsFloorSteerFalls pr.1 pr.2 →\n"
            "      ∀ sig : Unit → Nat → Unit → Prop, Becoming.Unrestricted sig :=\n"
            "  fun _ _ _ _ => trivial\n"
        )
        res = self._compile_mutated_module("HoldBeforeSteering", self.cog_sources["HoldBeforeSteering"] + bogus)
        self.assertNotEqual(res.returncode, 0, "Claiming HoldKeepsFloorSteerFalls entails Unrestricted must fail")

    def test_tamper_drop_cap_headroom_from_calibrated_hold_fails(self) -> None:
        old = "(hCapHead : fp.floor + (cap * fp.dHold + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))) ≤ res₀)"
        new = "(_hCapHead : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping cap headroom must fail calibrated hold rescue")

    def test_tamper_drop_urgent_margin_from_interoceptive_salience_fails(self) -> None:
        old = "(hUrgentMargin : floor + (urgentWin + lag) * drift ≤ level₀)"
        new = "(_hUrgentMargin : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping urgent margin must fail interoceptive preemption")

    def test_tamper_drop_behav_divergence_from_residual_synthesis_fails(self) -> None:
        old = (
            "(hBehavDiv : O₀.obs (P.next x₁ a) ≠ O₀.obs (P.next x₂ a) ∨\n"
            "      P.stepDraw x₁ a ≠ P.stepDraw x₂ a)"
        )
        new = "(_hBehavDiv : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping behavioral divergence must fail endogenous residual synthesis")

    def test_tamper_drop_crossing_from_dyadic_coregulation_fails(self) -> None:
        old = "(hCrossed : κc * x.carrier < κo * (x.other + K))"
        new = "(_hCrossed : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping K-step crossing must fail autonomous post-withdrawal freedom")

    def test_tamper_gap1_drop_hWindow_from_hold_buys_reading_fails(self) -> None:
        old = "(hWindow : probes.length ≤ fp.lag - 1)"
        new = "(_hWindow : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping hWindow must fail inhibitory_hold_buys_reading_and_avoids_debit")

    def test_tamper_gap1_drop_hHeadroom_from_hold_buys_reading_fails(self) -> None:
        old = "(hHeadroom : fp.floor + (holdPhaseDraw fp + probeChainDraw probes) ≤ res₀)"
        new = "(_hHeadroom : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping hHeadroom must fail inhibitory_hold_buys_reading_and_avoids_debit")

    def test_tamper_gap1_drop_hModel_from_hold_buys_reading_fails(self) -> None:
        old = "(hModel : m.listed = xs)"
        new = "(_hModel : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping hModel must fail HeldForReading coupling")

    def test_tamper_gap2_drop_drift_drain_from_bidirectional_coupling_fails(self) -> None:
        old = (
            "p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c →\n"
            "      ∀ (T m : Nat),\n"
            "        ReadingSchedule.Unread s (some c) T ((p.grace c - 1) + m) →"
        )
        new = "True →\n      ∀ (T m : Nat),\n        True →"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping Unread drift hypothesis must fail Direction A2")

    def test_tamper_gap2_drop_warn_threshold_from_pool_cap_fails(self) -> None:
        old = "(∀ (res : Nat) (q : X → Nat) (P : Nat),\n      res ≤ p.floor + p.warnMargin →"
        new = "(∀ (res : Nat) (q : X → Nat) (P : Nat),\n      True →"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping res ≤ floor + warnMargin must fail Direction B1")

    def test_tamper_gap2_drop_metab_ge_from_b2_crash_fails(self) -> None:
        old = "(p.renewal ≤ totalMetabolicDraw (p.cs.map p.streamOf) →"
        new = "(True →"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping renewal ≤ metabDraw must fail Direction B2")

    def test_tamper_gap3_drop_hBreak_from_scale_disturbance_fails(self) -> None:
        old = "(hBreak : ¬ spec.scale.le (spec.scale.add spec.floor (spec.scale.add (scaleHoldTotalDraw spec) excess)) res₀) :"
        new = "(_hBreak : True) :"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping hBreak must fail scale_disturbance_breaks_headroom")

    def test_tamper_gap3_drop_hConsumeRev_from_scale_disturbance_fails(self) -> None:
        old = (
            "(hConsumeRev : ∀ r b d : V,\n"
            "      spec_alt.scale.le spec_alt.floor b →\n"
            "      spec_alt.scale.le b (spec_alt.stepRes r spec_alt.scale.zero d) →\n"
            "      spec_alt.scale.le (spec_alt.scale.add b d) r)"
        )
        new = "(_hConsumeRev : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping hConsumeRev must fail scale_disturbance_breaks_headroom")

    def test_tamper_gap4b_drop_hCov_from_diagonal_tower_fails(self) -> None:
        old = (
            "(hCov : ∀ n k, k < n →\n"
            "      ∃ idx, idx ∈ rep n ∧ ∀ x, read idx x = Diagonal.gap (fun b => !b) (Diagonal.unfolding k) x)"
        )
        new = "(_hCov : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping covering hypothesis must fail metacognitive_diagonal_tower_breaches_cone")

    def test_gap1_2_3_4_l1_metam_coupling_probes(self) -> None:
        self._ensure_cog_olean("HoldBeforeSteering")
        self._ensure_cog_olean("RefinedReadingPartitions")
        probe_src = (
            "import Lean\n"
            "import GenerativeViability.ReserveCoupledReading\n"
            "import GenerativeViability.HoldBeforeSteering\n"
            "import GenerativeViability.RefinedReadingPartitions\n"
            "open Lean\n"
            "example : GenerativeViability.FlowParams = Becoming.PacedStock.ThreePhaseParams := rfl\n"
            "example : GenerativeViability.FlowState = Becoming.PacedStock.ThreePhaseState := rfl\n"
            "example : GenerativeViability.flowProcess = Becoming.PacedStock.threePhaseProcess := rfl\n"
            "example : GenerativeViability.flowOrbit = Becoming.PacedStock.threePhaseOrbit := rfl\n"
            "example : GenerativeViability.inhibitoryHoldStep = (fun fp => Becoming.PacedStock.threePhaseStep fp true) := rfl\n"
            "example : GenerativeViability.gatedSteerStep = (fun fp => Becoming.PacedStock.threePhaseStep fp false) := rfl\n"
            "example : (GenerativeViability.natEcologySpec 1 4 3 1 (by decide)).scale =\n"
            "    Becoming.Viability.natOrderedScale := rfl\n"
            "example : (GenerativeViability.natFlowSpec GenerativeViability.witnessFlowParams 0 0 0).scale =\n"
            "    Becoming.Viability.natOrderedScale := rfl\n"
            "def collectLocal (env : Environment) (roots : List Name) : NameSet := Id.run do\n"
            "  let mut visited : NameSet := {}\n"
            "  let mut queue : List Name := roots\n"
            "  let mut fuel : Nat := 8000\n"
            "  while !queue.isEmpty && fuel > 0 do\n"
            "    fuel := fuel - 1\n"
            "    match queue with\n"
            "    | [] => break\n"
            "    | n :: rest =>\n"
            "      queue := rest\n"
            "      if visited.contains n then continue\n"
            "      visited := visited.insert n\n"
            "      let s := n.toString\n"
            "      if s.startsWith \"GenerativeViability.\" || s.startsWith \"Becoming.\" then\n"
            "        if let some ci := env.constants.find? n then\n"
            "          for u in ci.type.getUsedConstants do\n"
            "            if !visited.contains u then queue := u :: queue\n"
            "          let val? := match ci with\n"
            "            | .thmInfo v => some v.value\n"
            "            | .defnInfo v => some v.value\n"
            "            | _ => none\n"
            "          if let some v := val? then\n"
            "            for u in v.getUsedConstants do\n"
            "              if !visited.contains u then queue := u :: queue\n"
            "  return visited\n"
            "#eval show MetaM Unit from do\n"
            "  let env ← getEnv\n"
            "  let some g1 := env.constants.find? `GenerativeViability.inhibitory_hold_buys_reading_and_avoids_debit\n"
            "    | throwError \"missing gap1 theorem\"\n"
            "  let g1Type := g1.type.getUsedConstants\n"
            "  for req in [`GenerativeViability.FlowParams, `GenerativeViability.holdInquiryProcess,\n"
            "      `GenerativeViability.fiberHeadroom, `GenerativeViability.Refines,\n"
            "      `Becoming.HeldForReading.shortfall, `Becoming.HeldForReading.byRule,\n"
            "      `Becoming.Viability.Kernel] do\n"
            "    if !g1Type.contains req then throwError s!\"Gap 1 type missing {req}\"\n"
            "  let some g2 := env.constants.find? `GenerativeViability.bidirectional_material_attentional_coupling\n"
            "    | throwError \"missing gap2 theorem\"\n"
            "  let g2Type := g2.type.getUsedConstants\n"
            "  for req in [`GenerativeViability.CoupledEcologyParams, `GenerativeViability.coupledEcologyOrbit,\n"
            "      `GenerativeViability.coupledEcologyProcess, `GenerativeViability.totalUnhandledDrift,\n"
            "      `GenerativeViability.attnWindowOf, `GenerativeViability.poolCapOf,\n"
            "      `Becoming.ReadingSchedule.Within, `Becoming.ReadingSchedule.Unread,\n"
            "      `Becoming.ReadingSchedule.PoolWithin] do\n"
            "    if !g2Type.contains req then throwError s!\"Gap 2 type missing {req}\"\n"
            "  let ecoUsed := collectLocal env [`GenerativeViability.nat_ecology_via_ordered_spec]\n"
            "  for req in [`GenerativeViability.scale_ecology_viable_kernel, `GenerativeViability.scale_ecology_overload_breaches] do\n"
            "    if !ecoUsed.contains req then throwError s!\"nat_ecology_via_ordered_spec missing {req}\"\n"
            "  let flowUsed := collectLocal env [`GenerativeViability.nat_flow_via_ordered_spec]\n"
            "  if !flowUsed.contains `GenerativeViability.scale_inhibitory_hold_widens_headroom then\n"
            "    throwError \"nat_flow_via_ordered_spec missing scale_inhibitory_hold_widens_headroom\"\n"
            "  let diagUsed := collectLocal env [`GenerativeViability.metacognitive_diagonal_tower_breaches_cone]\n"
            "  for req in [`Becoming.PacedStock.diagonal_covering_draw_ge,\n"
            "      `Becoming.Diagonal.unfolding_unfolds, `Becoming.Diagonal.flip_moves] do\n"
            "    if !diagUsed.contains req then throwError s!\"Gap 4b missing {req}\"\n"
            "  let some g4b := env.constants.find? `GenerativeViability.metacognitive_diagonal_tower_breaches_cone\n"
            "    | throwError \"missing gap4b theorem\"\n"
            "  for bad in g4b.type.getUsedConstants do\n"
            "    if bad.toString.contains \"metaTowerDraw\" then throwError s!\"Exogenous {bad} in gap4b type\"\n"
        )
        probe_file = self.tmp_path / "FlowSemanticsProbe.lean"
        probe_file.write_text(probe_src, encoding="utf-8")
        res = self._run_lean([str(probe_file)])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_cognitive_bridges_semantic_probes_and_tampers(self) -> None:
        with tempfile.TemporaryDirectory() as btmp:
            bridge_tmp = Path(btmp)
            probe_src = (
                "import Lean\n"
                "import GenerativeViability.ReserveCoupledReadingBridges\n"
                "open Lean\n"
                "example : (GenerativeViability.l2EcologySpec 1 4 3 1).scale = UniversalKernel.realOrderedScale := rfl\n"
                "example : (GenerativeViability.l2FlowSpec 1 3 3 1 1 1 1 0 0 0\n"
                "    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl).scale =\n"
                "    UniversalKernel.realOrderedScale := rfl\n"
                "example : (∑ ω : Fin 2 → Bool, GenerativeViability.bernoulliProb 2 (9 / 20 : ℝ) ω) = 1 :=\n"
                "  GenerativeViability.sum_bernoulliProb_eq_one 2 (9 / 20)\n"
                "example : (1 : ℝ) + GenerativeViability.hazardHoldDraw_1tick 2 3 1 1 ≤ 6 := by\n"
                "  unfold GenerativeViability.hazardHoldDraw_1tick; norm_num\n"
                "def collectBridge (env : Environment) (roots : List Name) : NameSet := Id.run do\n"
                "  let mut visited : NameSet := {}\n"
                "  let mut queue : List Name := roots\n"
                "  let mut fuel : Nat := 12000\n"
                "  while !queue.isEmpty && fuel > 0 do\n"
                "    fuel := fuel - 1\n"
                "    match queue with\n"
                "    | [] => break\n"
                "    | n :: rest =>\n"
                "      queue := rest\n"
                "      if visited.contains n then continue\n"
                "      visited := visited.insert n\n"
                "      let s := n.toString\n"
                "      if s.startsWith \"GenerativeViability.\" || s.startsWith \"Becoming.\" ||\n"
                "         s.startsWith \"QuantumOperatorLayer.\" || s.startsWith \"UniversalKernel.\" then\n"
                "        if let some ci := env.constants.find? n then\n"
                "          for u in ci.type.getUsedConstants do\n"
                "            if !visited.contains u then queue := u :: queue\n"
                "          let val? := match ci with\n"
                "            | .thmInfo v => some v.value\n"
                "            | .defnInfo v => some v.value\n"
                "            | _ => none\n"
                "          if let some v := val? then\n"
                "            for u in v.getUsedConstants do\n"
                "              if !visited.contains u then queue := u :: queue\n"
                "  return visited\n"
                "#eval show MetaM Unit from do\n"
                "  let env ← getEnv\n"
                "  let some modIdx := env.getModuleIdx? `GenerativeViability.ReserveCoupledReadingBridges\n"
                "    | throwError \"missing ReserveCoupledReadingBridges module\"\n"
                "  let mut ecoRealCount : Nat := 0\n"
                "  let mut flowRealCount : Nat := 0\n"
                "  for (n, ci) in env.constants.toList do\n"
                "    if env.getModuleIdxFor? n == some modIdx then\n"
                "      let used := ci.type.getUsedConstants\n"
                "      if used.contains `GenerativeViability.OrderedEcologySpec && used.contains `Real then\n"
                "        ecoRealCount := ecoRealCount + 1\n"
                "      if used.contains `GenerativeViability.OrderedFlowSpec && used.contains `Real then\n"
                "        flowRealCount := flowRealCount + 1\n"
                "  if ecoRealCount == 0 then throwError \"No OrderedEcologySpec Real in ReserveCoupledReadingBridges\"\n"
                "  if flowRealCount == 0 then throwError \"No OrderedFlowSpec Real in ReserveCoupledReadingBridges\"\n"
                "  let l2Used := collectBridge env [`GenerativeViability.l2_fep_coarse_blindness_vs_refined_flow_viability,\n"
                "    `GenerativeViability.l2_parametric_ecology_and_fep_flow_bridge]\n"
                "  for req in [`UniversalKernel.realOrderedScale,\n"
                "      `GenerativeViability.scale_ecology_viable_kernel,\n"
                "      `GenerativeViability.scale_ecology_overload_breaches,\n"
                "      `GenerativeViability.scale_inhibitory_hold_widens_headroom,\n"
                "      `GenerativeViability.scale_disturbance_breaks_headroom] do\n"
                "    if !l2Used.contains req then throwError s!\"L2 bridge missing {req}\"\n"
                "  for thm in [`GenerativeViability.l3_noncommuting_measurement_disturbs_commuting_widens,\n"
                "      `GenerativeViability.l3_parametric_commuting_vs_pauli_wall] do\n"
                "    let used := collectBridge env [thm]\n"
                "    for req in [`QuantumOperatorLayer.luders_nondisturb_iff_commute,\n"
                "        `GenerativeViability.maxDisturbDraw_eq_zero_of_commute,\n"
                "        `GenerativeViability.incompatible_probe_raises_l3_burden,\n"
                "        `QuantumOperatorLayer.pauli_xz_no_joint_povm,\n"
                "        `GenerativeViability.scale_inhibitory_hold_widens_headroom,\n"
                "        `GenerativeViability.scale_disturbance_breaks_headroom,\n"
                "        `UniversalKernel.realOrderedScale] do\n"
                "      if !used.contains req then throwError s!\"{thm} missing {req}\"\n"
                "  let some bernCi := env.constants.find? `GenerativeViability.bernoulliProb\n"
                "    | throwError \"missing bernoulliProb\"\n"
                "  let bernConsts := bernCi.type.getUsedConstants\n"
                "  for req in [`Fin, `Bool, `Real] do\n"
                "    if !bernConsts.contains req then throwError s!\"bernoulliProb type missing {req}\"\n"
                "  let cf2Used := collectBridge env [`GenerativeViability.cf2_precision_agility_tradeoff_l2,\n"
                "    `GenerativeViability.cf2_calibration_iff_alignment]\n"
                "  for req in [`GenerativeViability.bernoulliProb,\n"
                "      `GenerativeViability.bernoulliProb_nonneg,\n"
                "      `GenerativeViability.sum_bernoulliProb_eq_one,\n"
                "      `GenerativeViability.hazardHoldDraw_2tick,\n"
                "      `GenerativeViability.l2_stochastic_hold_precision_calibration_iff] do\n"
                "    if !cf2Used.contains req then throwError s!\"Gap 5 missing {req}\"\n"
            )
            probe_file = bridge_tmp / "BridgeSemanticsProbe.lean"
            probe_file.write_text(probe_src, encoding="utf-8")
            probe_res = self._run_lean_with_mathlib([str(probe_file)], extra_lean_paths=[bridge_tmp])
            self.assertEqual(probe_res.returncode, 0, probe_res.stdout + probe_res.stderr)

            neg_snippets = [
                (
                    "NegConsumeRev.lean",
                    "import GenerativeViability.ReserveCoupledReadingBridges\n"
                    "open GenerativeViability\n"
                    "theorem bad_consumeRev (spec spec_alt : OrderedFlowSpec ℝ)\n"
                    "    (hSc : spec_alt.scale = spec.scale) (hFl : spec_alt.floor = spec.floor)\n"
                    "    (hLg : spec_alt.lag = spec.lag) (hDf : spec_alt.dFast = spec.dFast)\n"
                    "    (hDh : spec_alt.dHold = spec.dHold) (hDg : spec_alt.dGate = spec.dGate)\n"
                    "    (hIa : spec_alt.iterAdd = spec.iterAdd)\n"
                    "    (hObs : spec.scale.le (spec.scale.add (scaleTotalObsTerm spec) 1) (scaleTotalObsTerm spec_alt))\n"
                    "    (hBreak : ¬ spec.scale.le (spec.scale.add spec.floor (spec.scale.add (scaleHoldTotalDraw spec) 1)) 7) :\n"
                    "    ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_alt))\n"
                    "      (fun st => spec_alt.scale.le spec_alt.floor st.res) ⟨f3_0, spec_alt.lag, 7⟩ :=\n"
                    "  (scale_disturbance_breaks_headroom spec spec_alt 7 1 (by decide)\n"
                    "    hSc hFl hLg hDf hDh hDg hIa hObs (fun _ _ _ _ _ => trivial) hBreak).2.2\n",
                    "Trivial hConsumeRev must fail scale_disturbance_breaks_headroom",
                ),
                (
                    "NegBernoulliRange.lean",
                    "import GenerativeViability.ReserveCoupledReadingBridges\n"
                    "example : ∀ ω : Fin 2 → Bool, 0 ≤ GenerativeViability.bernoulliProb 2 (-1 / 2 : ℝ) ω := by\n"
                    "  intro ω; exact GenerativeViability.bernoulliProb_nonneg 2 (-1 / 2) (by norm_num) (by norm_num) ω\n",
                    "Negative p = -1/2 must fail bernoulliProb_nonneg",
                ),
                (
                    "NegBernoulliSumTwo.lean",
                    "import GenerativeViability.ReserveCoupledReadingBridges\n"
                    "example : (∑ ω : Fin 2 → Bool, GenerativeViability.bernoulliProb 2 (9 / 20 : ℝ) ω) = 2 := by\n"
                    "  rw [GenerativeViability.sum_bernoulliProb_eq_one]; norm_num\n",
                    "PMF sum equal to 2 must fail",
                ),
                (
                    "NegLag2Burst.lean",
                    "import GenerativeViability.ReserveCoupledReadingBridges\n"
                    "example : (1 : ℝ) + GenerativeViability.hazardHoldDraw_2tick 2 3 1 1 ≤ 6 := by\n"
                    "  unfold GenerativeViability.hazardHoldDraw_2tick; norm_num\n",
                    "lag = 2 2-tick burst at res0 = 6 must fail",
                ),
            ]
            for fname, src, msg in neg_snippets:
                nf = bridge_tmp / fname
                nf.write_text(src, encoding="utf-8")
                nres = self._run_lean_with_mathlib([str(nf)], extra_lean_paths=[bridge_tmp])
                self.assertNotEqual(nres.returncode, 0, msg)

            # Mutated-copy tamper check on ReserveCoupledReadingBridges.lean lag = 2 burst wall, in the
            # statement of `cf2_precision_agility_tradeoff_l2` (its second copy left with the retired
            # cross-layer witnesses, row NPC):
            old_wall = "(6 : ℝ) < 1 + hazardHoldDraw_2tick 2 3 1 1"
            new_wall = "1 + hazardHoldDraw_2tick 2 3 1 1 ≤ (6 : ℝ)"
            self.assertEqual(self.bridge_source.count(old_wall), 1)
            mutated_bridge = self.bridge_source.replace(old_wall, new_wall, 1)
            mut_file = bridge_tmp / "CognitiveBridgesMut.lean"
            mut_file.write_text(mutated_bridge, encoding="utf-8")
            mut_res = self._run_lean_with_mathlib([str(mut_file)], extra_lean_paths=[bridge_tmp])
            self.assertNotEqual(mut_res.returncode, 0, "Falsifying lag = 2 burst wall in ReserveCoupledReadingBridges must fail")

    def test_tamper_drop_tripwire_balance_from_skill_compilation_fails(self) -> None:
        old = "(hTripwireBal : compiledUpkeep + tripwireUpkeep ≤ renewal)"
        new = "(_hTripwireBal : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping tripwire balance must fail arbitrary-horizon shift survival")

    def test_tamper_drop_peer_uncaptured_from_mutual_coregulation_fails(self) -> None:
        old = "(hB1Free : κc * xB1.carrier < κo * xB1.other)"
        new = "(_hB1Free : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping peer uncaptured margin must fail mutual bootstrap unlock")

    def test_tamper_drop_traj_divergence_from_multi_step_synthesis_fails(self) -> None:
        old = "(hTrajDiv : trajectorySignature P O₀ word x₁ ≠ trajectorySignature P O₀ word x₂)"
        new = "(_hTrajDiv : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping k-step trajectory divergence must fail multi-step synthesis")

    def test_tamper_drop_edge_from_network_wisdom_propagation_fails(self) -> None:
        old = "(hEdge : u ∈ adj v)"
        new = "(_hEdge : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping graph trust edge must fail multi-hop network unlock")

    def test_tamper_drop_model_error_from_imagination_transfer_fails(self) -> None:
        old = "(hModelErr : ModelErrorOnPlan P Phat εDraw εRen plan x)"
        new = "(_hModelErr : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping ModelErrorOnPlan must fail offline imagination transfer")

    def test_tamper_drop_macro_renewal_from_option_synthesis_fails(self) -> None:
        old = "(hMacroRenew : ∀ r : Nat, r₀ ≤ r → r ≤ planFinalReserve P ω x₀ r)"
        new = "(_hMacroRenew : True)"
        self.assertEqual(self._cog_count(old), 1)
        res = self._compile_cog_replacing(old, new)
        self.assertNotEqual(res.returncode, 0, "Dropping macro-option renewal must fail option Viability.Kernel")


class TestNonPossessiveSupport(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = resolve_lean_bin()
        cls.lf_path = HERE / "GenerativeViability" / "NonPossessiveSupport.lean"
        cls.lf_source = cls.lf_path.read_text(encoding="utf-8")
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
            p = Path(sub) / "NonPossessiveSupport.lean"
            p.write_text(mutated_src, encoding="utf-8")
            return self._run_lean([str(p)])

    def test_non_possessive_support_hygiene_and_zero_axioms(self) -> None:
        user_prefix = "/" + "Users/"
        self.assertNotIn(user_prefix, self.lf_source)

        code, named, unnamed = scan_declarations(self.lf_source)
        self.assertEqual(unnamed, [])
        self.assertEqual(FORBIDDEN_CODE_RE.findall(code), [])

        imports = re.findall(r"^import\s+(.+)$", code, re.M)
        self.assertGreater(len(imports), 0)
        for imp in imports:
            mod = imp.strip()
            self.assertFalse(mod.startswith("Mathlib"), f"Forbidden Mathlib import in L1 NonPossessiveSupport: {mod}")
            self.assertTrue(
                mod.startswith("Becoming.") or mod == "GenerativeViability.Core" or mod == "Init",
                f"Unexpected import in NonPossessiveSupport: {mod}",
            )

        for label, src in [("NonPossessiveSupport", self.lf_source)]:
            _, decls, un = scan_declarations(src)
            self.assertEqual(un, [], label)
            hits = {
                full: sorted(set(name_words(full)) & MARKET_WORDS)
                for _, full in decls
                if set(name_words(full)) & MARKET_WORDS
            }
            self.assertEqual(hits, {}, f"{label} MARKET_WORDS: {hits}")

        lf_olean = self.tmp_path / "GenerativeViability" / "NonPossessiveSupport.olean"
        comp = self._run_lean(["-o", str(lf_olean), str(self.lf_path)])
        self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
        self.assertEqual(comp.stdout.strip(), "")
        self.assertEqual(comp.stderr.strip(), "")

        parsed_names = [full for _, full in named]
        audit_src = "import GenerativeViability.NonPossessiveSupport\n" + "\n".join(
            f"#print axioms {name}" for name in parsed_names
        ) + "\n"
        audit_file = self.tmp_path / "NonPossessiveSupportAudit.lean"
        audit_file.write_text(audit_src, encoding="utf-8")
        audit_res = self._run_lean([str(audit_file)])
        self.assertEqual(audit_res.returncode, 0, audit_res.stdout + audit_res.stderr)
        bad = [
            ln for ln in audit_res.stdout.splitlines()
            if ln.strip() and "does not depend on any axioms" not in ln
        ]
        self.assertEqual(bad, [], f"Non-empty axioms in NonPossessiveSupport: {bad}")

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

    def test_tamper_claim_non_possessive_support_entails_unrestricted_fails(self) -> None:
        bogus = (
            "\ntheorem bogus_love_entails :\n"
            "    ∀ lp : GenerativeViability.NonPossessiveSupportWitnessParams,\n"
            "      GenerativeViability.CareKeepsFloorsOnlyEnablingSurvivesExit lp →\n"
            "      ∀ sig : Unit → Nat → Unit → Prop, Becoming.Unrestricted sig :=\n"
            "  fun _ _ _ _ => trivial\n"
        )
        res = self._compile_mutated_lf(self.lf_source + bogus)
        self.assertNotEqual(res.returncode, 0, "Claiming CareKeepsFloorsOnlyEnablingSurvivesExit entails Unrestricted must fail")


if __name__ == "__main__":
    unittest.main()
