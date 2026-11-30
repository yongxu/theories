#!/usr/bin/env python3
"""Negative semantic tamper suite for Evaluative Independence (Tier A & Tier B, AI-written, 27 Nov 2026)."""

from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
BECOMING_ROOT = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
)
CLEAN_SRC = BECOMING_ROOT / "Becoming" / "EvaluativeIndependence.lean"
BRIDGE_SRC = BECOMING_ROOT / "Becoming" / "EvaluativeBridge.lean"
QOL_ROOT = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
)
QOL_BRIDGE_SRC = (
    QOL_ROOT
    / "quantum-operator-layer"
    / "QuantumOperatorLayer"
    / "EvaluativeFirewallBridge.lean"
)
SCRATCH_BUILD = BECOMING_ROOT / "scratch_build.py"

MOD_IND = "Becoming.EvaluativeIndependence"
MOD_BRIDGE = "Becoming.EvaluativeBridge"

FORBIDDEN_TOKENS_RE = re.compile(r"\b(sorry|sorryAx|admit|native_decide|axiom)\b")
QOL_HYGIENE_RE = re.compile(r"\b(private|lemma|class)\b|^\s*instance\b(?!\s+[A-Za-z_])", re.MULTILINE)
BANNED_MARKET_STEMS = frozenset(
    {
        "cost",
        "costs",
        "costly",
        "budget",
        "budgets",
        "price",
        "prices",
        "priced",
        "spent",
        "paid",
        "charge",
        "charges",
        "charged",
        "credit",
        "credits",
        "fund",
        "funds",
        "funded",
        "outlay",
        "outlays",
        "yield",
        "yields",
        "surplus",
        "master",
        "sweet",
    }
)
ALLOWED_QOL_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})


def _strip_lean_comments(source: str) -> str:
    """Remove Lean block comments (including nested /- ... -/) and -- line comments,
    safely skipping string literals and char literals while preserving whitespace token boundaries."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_string = False
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                out.append(" ")
                while i < n and source[i] != "\n":
                    i += 1
            elif ch == "'" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'")):
                if i + 3 < n and source[i + 1] == "\\" and source[i + 3] == "'":
                    out.append(" ' ' ")
                    i += 4
                elif i + 2 < n and source[i + 1] != "\\" and source[i + 1] != "'" and source[i + 2] == "'":
                    out.append(" ' ' ")
                    i += 3
                else:
                    out.append(ch)
                    i += 1
            else:
                if ch == '"':
                    in_string = True
                out.append(ch)
                i += 1
    return "".join(out)


def _find_banned_market_tokens(code_only: str) -> list[str]:
    """Check identifier subtokens (camelCase and snake_case split) against banned market stems."""
    hits: list[str] = []
    for raw_ident in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", code_only):
        for seg in raw_ident.split("_"):
            if not seg:
                continue
            for sub in re.findall(r"[A-Z]+(?=[A-Z][a-z]|$)|[A-Z]?[a-z]+|[0-9]+", seg):
                if sub.lower() in BANNED_MARKET_STEMS:
                    hits.append(f"{raw_ident}:{sub}")
    return hits


def _parse_scratch_json(stdout: str) -> dict | None:
    """Parse JSON report from scratch_build stdout, tolerating brace-bearing log prefixes."""
    stripped = stdout.strip()
    if not stripped:
        return None
    try:
        obj = json.loads(stripped)
        return obj if isinstance(obj, dict) else None
    except json.JSONDecodeError:
        pass
    decoder = json.JSONDecoder()
    lines = stripped.splitlines(keepends=True)
    for idx, line in enumerate(lines):
        if line.lstrip().startswith("{"):
            offset = sum(len(l) for l in lines[:idx])
            brace_pos = stripped.find("{", offset)
            if brace_pos != -1:
                try:
                    obj, end = decoder.raw_decode(stripped, brace_pos)
                    if isinstance(obj, dict) and not stripped[end:].strip():
                        return obj
                except json.JSONDecodeError:
                    continue
    return None


def _decl_line_span(source: str, decl_header: str) -> tuple[int, int]:
    """Return 1-indexed (start_line, end_line) span covering a Lean declaration and its proof."""
    lines = source.splitlines()
    start_line: int | None = None
    for idx, line in enumerate(lines, start=1):
        if line.startswith(decl_header):
            start_line = idx
            break
    if start_line is None:
        raise AssertionError(f"Declaration header not found: {decl_header}")
    end_line = len(lines)
    for idx in range(start_line + 1, len(lines) + 1):
        line = lines[idx - 1]
        if re.match(
            r"^(?:@\[|/--|/-!|(?:protected\s+|private\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|structure|inductive|abbrev|instance|example|namespace|section|end)\b)",
            line,
        ):
            end_line = idx - 1
            break
    return start_line, end_line


def run_tampered_source(
    mutated_text: str,
    *,
    mod_name: str = MOD_IND,
    rel_path: str = "Becoming/EvaluativeIndependence.lean",
    optimize: bool = True,
) -> tuple[int, str, dict | None]:
    """Compile a mutated Becoming module in an isolated temp tree via scratch_build.py."""
    with tempfile.TemporaryDirectory(prefix="eval_ind_tamper_") as tmp:
        tree = Path(tmp)
        mod_path = tree / rel_path
        mod_path.parent.mkdir(parents=True, exist_ok=True)
        mod_path.write_text(mutated_text, encoding="utf-8")
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env.setdefault("BECOMING_JOBS", "2")
        cmd = [sys.executable, "-B"]
        if optimize:
            cmd.append("-O")
        else:
            env.pop("PYTHONOPTIMIZE", None)
        cmd.extend([str(SCRATCH_BUILD), str(tree), mod_name])
        proc = subprocess.run(
            cmd,
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=300,
        )
        parsed = _parse_scratch_json(proc.stdout)
        return proc.returncode, proc.stdout + "\n" + proc.stderr, parsed


def run_qol_bridge_source_with_path(
    mutated_text: str, *, json_diags: bool = False
) -> tuple[int, str, str]:
    """Typecheck EvaluativeFirewallBridge source using a temp file outside the repo tree,
    returning `(returncode, combined_output, exact_temp_file_path)`."""
    with tempfile.TemporaryDirectory(prefix="eval_qol_tamper_") as tmp:
        tmp_file = Path(tmp) / "EvaluativeFirewallBridgeTamper.lean"
        tmp_file.write_text(mutated_text, encoding="utf-8")
        cmd = ["lake", "env", "lean"]
        if json_diags:
            cmd.append("--json")
        cmd.append(str(tmp_file))
        proc = subprocess.run(
            cmd,
            cwd=str(QOL_ROOT),
            capture_output=True,
            text=True,
            timeout=300,
        )
        return proc.returncode, proc.stdout + "\n" + proc.stderr, str(tmp_file)


def run_qol_bridge_source_json(mutated_text: str) -> tuple[int, str, str]:
    """Typecheck EvaluativeFirewallBridge source with `lake env lean --json`."""
    return run_qol_bridge_source_with_path(mutated_text, json_diags=True)


def run_qol_bridge_source(mutated_text: str) -> tuple[int, str]:
    """Typecheck EvaluativeFirewallBridge source using a temp file outside the repo tree."""
    rc, out, _ = run_qol_bridge_source_with_path(mutated_text)
    return rc, out


def _iter_lean_json_diags(out: str) -> list[dict]:
    """Parse structured JSON diagnostic objects from `lake env lean --json` output."""
    diags: list[dict] = []
    for raw_line in out.splitlines():
        line = raw_line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict) and "severity" in obj and "fileName" in obj:
            diags.append(obj)
    return diags


def _has_localized_qol_type_mismatch(
    out: str, expected_path: str, start_line: int, end_line: int, kind: str = "type mismatch"
) -> bool:
    """Return True iff `lake env lean --json` output contains an error diagnostic whose exact
    `fileName == expected_path`, `pos.line` falls in `[start_line, end_line]`, `severity == 'error'`,
    and `data` contains `kind` (default `'type mismatch'`)."""
    for diag in _iter_lean_json_diags(out):
        if diag.get("severity") != "error" or diag.get("fileName") != expected_path:
            continue
        pos = diag.get("pos")
        if not isinstance(pos, dict) or "line" not in pos:
            continue
        line_no = int(pos["line"])
        if start_line <= line_no <= end_line and kind in str(diag.get("data", "")).lower():
            return True
    return False


def run_qol_env_axiom_audit(source: str, *, min_checked: int = 20) -> tuple[int, str]:
    """Audit EVERY constant in `env.constants.map₂` (public, protected, private, auxiliary) via
    `Lean.collectAxioms`, failing on any axiom outside `[propext, Classical.choice, Quot.sound]`."""
    audit_tail = f"""
section __AxiomAudit
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut checked := 0
  for (n, _) in env.constants.map₂ do
    let axioms ← Lean.collectAxioms n
    checked := checked + 1
    let bad := axioms.filter fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    if !bad.isEmpty then
      throwError s!"DISALLOWED_AXIOMS {{n}}: {{bad.toList}}"
  if checked < {min_checked} then
    throwError s!"TOO_FEW_CHECKED {{checked}}"
  IO.println s!"QOL_ENV_AUDIT_OK count={{checked}}"
end __AxiomAudit
"""
    audited_src = "import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n" + source + "\n" + audit_tail
    return run_qol_bridge_source(audited_src)


class TestEvaluativeIndependenceTampers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        for path in (CLEAN_SRC, BRIDGE_SRC, QOL_BRIDGE_SRC, SCRATCH_BUILD):
            if not path.is_file():
                raise AssertionError(f"Missing required file: {path}")
        cls.base_text = CLEAN_SRC.read_text(encoding="utf-8")
        cls.bridge_text = BRIDGE_SRC.read_text(encoding="utf-8")
        cls.qol_text = QOL_BRIDGE_SRC.read_text(encoding="utf-8")

    def _assert_lean_compile_failed(
        self,
        rc: int,
        out: str,
        parsed: dict | None,
        label: str,
        mod_name: str = MOD_IND,
    ) -> None:
        self.assertNotEqual(rc, 0, f"{label} unexpectedly passed:\n{out}")
        self.assertIsNotNone(parsed, f"{label} did not emit JSON failure report:\n{out}")
        self.assertIn(
            parsed.get("failed"),
            (mod_name, f"{mod_name}.PreludeOnly"),
            f"{label} failed unexpectedly outside {mod_name}:\n{out}",
        )
        out_low = out.lower()
        self.assertNotIn(
            "unknown identifier",
            out_low,
            f"{label} failed on unknown identifier instead of a semantic/type error:\n{out}",
        )
        self.assertNotIn(
            "unknownidentifier",
            out_low,
            f"{label} failed on unknownIdentifier diagnostic instead of a semantic/type error:\n{out}",
        )

    def _assert_qol_localized_type_mismatch(
        self,
        mutated: str,
        decl_header: str,
        label: str,
        kind: str = "type mismatch",
    ) -> None:
        start_line, end_line = _decl_line_span(mutated, decl_header)
        rc, out, exact_path = run_qol_bridge_source_json(mutated)
        self.assertNotEqual(rc, 0, f"{label} unexpectedly passed:\n{out}")
        diags = _iter_lean_json_diags(out)
        self.assertTrue(bool(diags), f"{label} emitted no Lean --json diagnostics:\n{out}")
        unknown_errs = [
            d
            for d in diags
            if d.get("severity") == "error" and "unknown identifier" in str(d.get("data", "")).lower()
        ]
        self.assertEqual(unknown_errs, [], f"{label} failed on unknown identifier:\n{out}")
        self.assertTrue(
            _has_localized_qol_type_mismatch(out, exact_path, start_line, end_line, kind),
            f"{label} had no exact-path --json {kind!r} error diagnostic within lines {start_line}..{end_line} for {exact_path}:\n{out}",
        )

    def test_0_clean_baselines_zero_axioms(self) -> None:
        """Becoming Tier A baselines pass with 0 axioms, and QOL Tier B passes full Lean env axiom audit."""
        for label, text, mod_name, rel_path in (
            ("EvaluativeIndependence", self.base_text, MOD_IND, "Becoming/EvaluativeIndependence.lean"),
            ("EvaluativeBridge", self.bridge_text, MOD_BRIDGE, "Becoming/EvaluativeBridge.lean"),
        ):
            rc, out, parsed = run_tampered_source(
                text, mod_name=mod_name, rel_path=rel_path, optimize=True
            )
            self.assertEqual(rc, 0, f"{label} clean baseline failed:\n{out}")
            self.assertIsNotNone(parsed, f"{label} did not emit JSON report:\n{out}")
            self.assertEqual(parsed.get("unclean"), [], f"{label} had unclean steps:\n{out}")
            with_axioms = parsed.get("audits", {}).get(mod_name, {}).get("with_axioms")
            self.assertEqual(with_axioms, {}, f"{label} reported axioms: {with_axioms}\n{out}")

        rc_qol, out_qol = run_qol_env_axiom_audit(self.qol_text, min_checked=20)
        self.assertEqual(rc_qol, 0, f"EvaluativeFirewallBridge env axiom audit failed:\n{out_qol}")
        self.assertNotIn("sorryAx", out_qol, f"EvaluativeFirewallBridge used sorryAx:\n{out_qol}")
        self.assertNotIn("declaration uses 'sorry'", out_qol)
        m_ok = re.search(r"QOL_ENV_AUDIT_OK count=(\d+)", out_qol)
        self.assertIsNotNone(m_ok, f"Missing QOL_ENV_AUDIT_OK confirmation:\n{out_qol}")
        self.assertGreaterEqual(int(m_ok.group(1)), 20)

    def test_0b_forbidden_tokens_hygiene_and_market_names_absent(self) -> None:
        """All three Lean files must have zero forbidden tokens (incl. sorryAx), banned market stems, or QOL bans."""
        for label, text in (
            ("EvaluativeIndependence.lean", self.base_text),
            ("EvaluativeBridge.lean", self.bridge_text),
            ("EvaluativeFirewallBridge.lean", self.qol_text),
        ):
            code_only = _strip_lean_comments(text)
            forbidden = FORBIDDEN_TOKENS_RE.findall(code_only)
            self.assertEqual(forbidden, [], f"{label} had forbidden tokens: {forbidden}")
            market_hits = _find_banned_market_tokens(code_only)
            self.assertEqual(market_hits, [], f"{label} had banned market stems: {market_hits}")
        qol_code = _strip_lean_comments(self.qol_text)
        qol_bans = QOL_HYGIENE_RE.findall(qol_code)
        self.assertEqual(qol_bans, [], f"EvaluativeFirewallBridge.lean violated QOL bans: {qol_bans}")

    def test_0c_comment_stripper_char_literals_and_token_boundaries(self) -> None:
        """Scanner must preserve token boundaries across comments, strip comments after char
        literal '\"', avoid false positives like 'fundamental', and catch camelCase stems & sorryAx."""
        self.assertIn("sorry", FORBIDDEN_TOKENS_RE.findall(_strip_lean_comments("theorem x : True := by/- gap -/sorry")))
        self.assertIn("sorry", FORBIDDEN_TOKENS_RE.findall(_strip_lean_comments("theorem x : True := by-- gap\nsorry")))
        self.assertIn("sorryAx", FORBIDDEN_TOKENS_RE.findall(_strip_lean_comments("def y : Prop := sorryAx")))
        discriminating_quote_char = "def q : Char := '\"'\n-- sorryAx\ntheorem ok : True := trivial"
        self.assertEqual(
            FORBIDDEN_TOKENS_RE.findall(_strip_lean_comments(discriminating_quote_char)),
            [],
        )
        char_lit_src = "def q : Char := '\"'\ntheorem x : True := sorry"
        self.assertIn("sorry", FORBIDDEN_TOKENS_RE.findall(_strip_lean_comments(char_lit_src)))
        self.assertEqual(_find_banned_market_tokens("def fundamentalLaw : Nat := 1"), [])
        self.assertNotEqual(_find_banned_market_tokens("def hasCostValue : Nat := 1"), [])
        exact = "/tmp/eval_qol_tamper_x/EvaluativeFirewallBridgeTamper.lean"
        lookalike = "/tmp/eval_qol_tamper_x/OtherEvaluativeFirewallBridgeTamper.lean"
        self.assertFalse(
            _has_localized_qol_type_mismatch(
                json.dumps({"fileName": lookalike, "pos": {"line": 10}, "severity": "error", "data": "Type mismatch"}),
                exact,
                1,
                20,
            )
        )
        self.assertTrue(
            _has_localized_qol_type_mismatch(
                json.dumps({"fileName": exact, "pos": {"line": 10}, "severity": "error", "data": "Application type mismatch\n  foo"}),
                exact,
                1,
                20,
            )
        )
        self.assertFalse(
            _has_localized_qol_type_mismatch(
                "\n".join(
                    [
                        json.dumps({"fileName": exact, "pos": {"line": 10}, "severity": "error", "data": "Tactic assumption failed"}),
                        "type mismatch",
                        json.dumps({"fileName": exact, "pos": {"line": 10}, "severity": "information", "data": "type mismatch"}),
                        json.dumps({"fileName": exact, "pos": {"line": 10}, "severity": "warning", "data": "type mismatch"}),
                        json.dumps({"fileName": exact, "pos": {"line": 99}, "severity": "error", "data": "Type mismatch"}),
                    ]
                ),
                exact,
                1,
                20,
            )
        )

    def test_tamper_1_flip_counterparameter_in_not_entails(self) -> None:
        """Tampering `¬ Target v₀` to `Target v₀` in `Independent.not_entails` fails."""
        target = "    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :"
        replacement = "    {v₀ : V} (fails : Target v₀) {d : D} {v : V} :"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Flipping (fails : ¬ Target v₀) to (fails : Target v₀) in Independent.not_entails"
        )

    def test_tamper_2_drop_independent_hypothesis_in_not_entails(self) -> None:
        """Replacing `(ind : Independent law)` with `(ind : True)` in `Independent.not_entails` fails."""
        target = "theorem Independent.not_entails {D : Type u} {V : Type v} {law : D → V → Prop}\n    (ind : Independent law) {Target : V → Prop}"
        replacement = "theorem Independent.not_entails {D : Type u} {V : Type v} {law : D → V → Prop}\n    (ind : True) {Target : V → Prop}"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Replacing (ind : Independent law) with (ind : True) in Independent.not_entails"
        )

    def test_tamper_3_claim_myopic_window_is_non_window_myopic(self) -> None:
        """Flipping `¬ NonWindowMyopic w T N K` to `NonWindowMyopic w T N K` fails."""
        target = "      ¬ NonWindowMyopic w T N K := by"
        replacement = "      NonWindowMyopic w T N K := by"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Flipping ¬ NonWindowMyopic to NonWindowMyopic in positive_everywhere_yet_arbitrarily_myopic"
        )

    def test_tamper_4_reverse_leximin_in_mixed_aggregation(self) -> None:
        """Changing `LeximinBetter courseB courseA` to `LeximinBetter courseA courseB` fails."""
        target = "      LeximinBetter courseB courseA ∧"
        replacement = "      LeximinBetter courseA courseB ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Reversing LeximinBetter courseB courseA in mixed_aggregation_reversal_witness"
        )

    def test_tamper_5_reverse_floor_better_in_stochastic_risk(self) -> None:
        """Changing `FloorBetter safeLottery riskyLottery` to `FloorBetter riskyLottery safeLottery` fails."""
        target = "      FloorBetter safeLottery riskyLottery ∧"
        replacement = "      FloorBetter riskyLottery safeLottery ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Reversing FloorBetter safeLottery riskyLottery in stochastic_risk_attitude_reversal"
        )

    def test_tamper_6_weaken_strict_support_positivity(self) -> None:
        """Weakening `(hSupp : 0 < m.downstreamSupport)` to `(hSupp : 0 ≤ m.downstreamSupport)` fails."""
        target = "    (hSupp : 0 < m.downstreamSupport) (hNoFb : m.feedbackSupport = 0) :"
        replacement = "    (hSupp : 0 ≤ m.downstreamSupport) (hNoFb : m.feedbackSupport = 0) :"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Weakening 0 < m.downstreamSupport to 0 ≤ m.downstreamSupport in unbacked_support_below_narrow"
        )

    def test_tamper_7_collapse_horizon_vs_affected_incomparability(self) -> None:
        """Dropping negation on `ScopeLe (rungHorizon ...) (rungAffected ...)` fails."""
        target = (
            "      (¬ ScopeLe (rungHorizon ladderRel ladderCenter 1)\n"
            "          (rungAffected ladderRel ladderCenter ladderAffected)) ∧"
        )
        replacement = (
            "      (ScopeLe (rungHorizon ladderRel ladderCenter 1)\n"
            "          (rungAffected ladderRel ladderCenter ladderAffected)) ∧"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Dropping negation on ScopeLe rungHorizon rungAffected in scope_ladder_strict_separations"
        )

    def test_tamper_8_weaken_hobs_in_coupled_orbit_invariant(self) -> None:
        """Weakening `(hObs : ∀ s₁ s₂, R s₁ s₂ → sys₁.obs s₁ = sys₂.obs s₂)` to `(hObs : True)` fails."""
        target = "    (hObs : ∀ s₁ s₂, R s₁ s₂ → sys₁.obs s₁ = sys₂.obs s₂)"
        replacement = "    (hObs : True)"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Weakening hObs to True in coupled_orbit_invariant_beyond_obs"
        )

    def test_tamper_9_inject_sorry_caught_by_scanner_and_audit(self) -> None:
        """Injecting `sorry` into `Independent.cannot_entail` is caught by pre-compile scan and `-O` audit."""
        start, end = _decl_line_span(self.base_text, "theorem Independent.cannot_entail ")
        target = "\n".join(self.base_text.splitlines()[start - 1:end]).rstrip()
        signature, delimiter, proof = target.partition(" :=")
        self.assertTrue(delimiter and proof.strip(), "Expected a proof of Independent.cannot_entail")
        mutated = self.base_text.replace(target, signature + " :=\n  sorry", 1)

        rc_scan, out_scan, _ = run_tampered_source(mutated, optimize=False)
        self.assertNotEqual(rc_scan, 0, f"Pre-compile scanner failed to reject sorry:\n{out_scan}")
        self.assertIn("Proof escape in source", out_scan)

        # Exercise the independent kernel check with the constant behind Lean's placeholder.
        audit_fixture = signature + " := sorryAx _ true"
        audit_source = self.base_text.replace(target, audit_fixture, 1)
        rc_audit, out_audit, parsed = run_tampered_source(audit_source, optimize=True)
        if parsed is None:
            self.fail(f"Expected JSON report from scratch_build.py -O:\n{out_audit}")
        self.assertEqual(rc_audit, 1, f"Expected failure on an unclean audited build:\n{out_audit}")
        unclean = parsed.get("unclean")
        self.assertIsInstance(unclean, list, f"Expected list for unclean:\n{out_audit}")
        self.assertIn(MOD_IND, unclean, f"Injected sorry not flagged in unclean:\n{out_audit}")
        with_axioms = parsed.get("audits", {}).get(MOD_IND, {}).get("with_axioms", {})
        decl = f"{MOD_IND}.Independent.cannot_entail"
        decl_axioms = with_axioms.get(decl)
        self.assertIsInstance(
            decl_axioms, list, f"Expected list of axioms for {decl}:\n{out_audit}"
        )
        self.assertIn("sorryAx", decl_axioms, f"Injected sorry did not flag sorryAx on {decl}:\n{out_audit}")

    def test_tamper_10_bridge_flip_noncircular_drawn_veto_retains(self) -> None:
        """Flipping `¬ W.Retains sig p l_with l_without` to `W.Retains` in `EvaluativeBridge` fails."""
        target = "      ¬ W.Retains sig p l_with l_without ∧"
        replacement = "      W.Retains sig p l_with l_without ∧"
        self.assertIn(target, self.bridge_text)
        mutated = self.bridge_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(
            mutated,
            mod_name=MOD_BRIDGE,
            rel_path="Becoming/EvaluativeBridge.lean",
            optimize=True,
        )
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Flipping ¬ W.Retains to W.Retains in webDrawnDependence_detects_lost_admission",
            mod_name=MOD_BRIDGE,
        )

    def test_tamper_11_qol_flip_real_myopia_not_entails_statement_localized_diagnostic(self) -> None:
        """Flipping the statement of `real_myopia_not_entails` (dropping the leading `¬`, so it
        claims a dynamics-only law does entail real non-window myopia, which the geometric witness
        refutes) fails inside the decl: `intro entails` now binds a dynamics `d'`, and the
        `Independent.cannot_entail` application reports `Function expected` there. Retargeted on
        30 November 2026 (row NPF) from the retired qubit firewall of `EvaluativeFirewallBridge`,
        whose qubit non-entailment was the same core schema instantiated at a qubit law."""
        target = (
            "    ¬ (∀ d' (w : Nat → ℝ),\n"
            "        law d' → RealPositiveWeight w → ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic w T N K) := by"
        )
        replacement = (
            "    (∀ d' (w : Nat → ℝ),\n"
            "        law d' → RealPositiveWeight w → ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic w T N K) := by"
        )
        self.assertIn(target, self.qol_text)
        mutated = self.qol_text.replace(target, replacement, 1)
        self._assert_qol_localized_type_mismatch(
            mutated,
            "theorem real_myopia_not_entails",
            "Flipping the statement of real_myopia_not_entails",
            kind="function expected",
        )

    def test_tamper_12_refined_obs_collapse_obs_only_breaks_protector(self) -> None:
        """Collapsing ONLY `refinedTwoWorldSystem.obs` to `(s.upstream, .worldA)` (without touching
        `policy`) breaks protection of both worlds — proving the structural observation boundary."""
        target = (
            "def refinedTwoWorldSystem {V : Type v} (upd : V → Nat × WorldBranch → V) :\n"
            "    CoupledValueSystem TwoWorldState V (Nat × WorldBranch) Bool where\n"
            "  obs s := (s.upstream, s.branch)"
        )
        replacement = (
            "def refinedTwoWorldSystem {V : Type v} (upd : V → Nat × WorldBranch → V) :\n"
            "    CoupledValueSystem TwoWorldState V (Nat × WorldBranch) Bool where\n"
            "  obs s := (s.upstream, .worldA)"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Collapsing ONLY refinedTwoWorldSystem.obs to (s.upstream, .worldA)",
        )

    def test_tamper_13_drop_holding_witness_in_entails_iff_universal(self) -> None:
        """Dropping `(holds : law d v)` in `Independent.entails_iff_universal` fails."""
        target = "    (ind : Independent law) {Target : V → Prop} {d : D} {v : V} (holds : law d v) :"
        replacement = "    (ind : Independent law) {Target : V → Prop} {d : D} {v : V} (holds : True) :"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Dropping (holds : law d v) in Independent.entails_iff_universal"
        )

    def test_tamper_14_qol_geometric_weight_load_bearing_in_real_myopia(self) -> None:
        """Replacing the geometric countermodel `(1 / (K + 2)) ^ t` in `fails` (`v₀`) with
        constant `1` in `real_myopia_not_entails` fails with a localized type mismatch, AND a
        constant `1` weight independently satisfies `∃ N, 1 ≤ N ∧ RealNonWindowMyopic` (`N = 2`)."""
        pos_control = (
            self.qol_text.replace("end QuantumOperatorLayer", "")
            + "\ntheorem _tamper14_constant_one_breaks_domination :\n"
            + "    RealPositiveWeight (fun _ => (1 : ℝ)) ∧\n"
            + "    ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic (fun _ => (1 : ℝ)) 0 N 1 := by\n"
            + "  refine ⟨fun _ => zero_lt_one, 2, by omega, fun hdom => ?_⟩\n"
            + "  simp [RealWindowDominated] at hdom\n"
            + "end QuantumOperatorLayer\n"
        )
        rc_pos, out_pos = run_qol_bridge_source(pos_control)
        self.assertEqual(rc_pos, 0, f"Constant-1 positive control failed:\n{out_pos}")

        target = (
            "  have fails :\n"
            "      ¬ (RealPositiveWeight (fun t => (1 / (K + 2)) ^ t) →\n"
            "          ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic (fun t => (1 / (K + 2)) ^ t) T N K) := by"
        )
        replacement = (
            "  have fails :\n"
            "      ¬ (RealPositiveWeight (fun _ => (1 : ℝ)) →\n"
            "          ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic (fun _ => (1 : ℝ)) T N K) := by"
        )
        self.assertIn(target, self.qol_text)
        mutated = self.qol_text.replace(target, replacement, 1)
        self._assert_qol_localized_type_mismatch(
            mutated,
            "theorem real_myopia_not_entails",
            "Replacing geometric countermodel v₀ with constant 1 in real_myopia_not_entails",
        )

    def test_tamper_15_protected_theorem_native_decide_caught_by_qol_env_audit(self) -> None:
        """Injecting a `protected theorem` proven by `native_decide` is caught by `run_qol_env_axiom_audit`."""
        anchor = "end QuantumOperatorLayer"
        self.assertIn(anchor, self.qol_text)
        mutated = self.qol_text.replace(
            anchor,
            "protected theorem __tamper_protected_trust : 1 + 1 = 2 := by native_decide\n\nend QuantumOperatorLayer",
            1,
        )
        rc, out = run_qol_env_axiom_audit(mutated, min_checked=20)
        self.assertNotEqual(rc, 0, f"QOL env axiom audit missed protected theorem with native_decide:\n{out}")
        self.assertRegex(
            out,
            r"error:\s*DISALLOWED_AXIOMS QuantumOperatorLayer\.__tamper_protected_trust(?:\.[^:\s]+)?:\s*\[[^\]]*(?:native_decide|ofReduceBool|trustCompiler)",
            f"Expected bound DISALLOWED_AXIOMS diagnostic naming __tamper_protected_trust + native_decide:\n{out}",
        )


if __name__ == "__main__":
    unittest.main()
