#!/usr/bin/env python3
"""Machine-checked compiler & 16-way verifier for the Unified Full-Picture Daoli
Formal-Glyph Atlas (`DAOLI-GLYPH-ATLAS.zh.md`), 40-clause Trilayer Treatise
(`DAOLI-JING-TRILAYER.zh.md`), Situational Awareness Context Pack
(`DAOLI-SA-CONTEXT.zh.md`), and Classical Wisdom Orthogonal Lexicon
(`DAOLI-WISDOM-LEXICON.zh.md`), backed by `theories/becoming/results/data/daoli-glyph-dag.json`.

Pure stdlib Python (`-O`-safe). Verifies every formal glyph definition, 4-role tag,
AA/AB morphology compound, legacy Grammar bridge, 6-row Situational Awareness matrix,
L2-Display <-> L2-Lean bidirectional binding, 198-glyph Classical Wisdom Lexicon,
`WisdomFirewallBifurcation.lean` (0-axiom Lean parity), and treatise clause directly
against live Lean 4 files in the repository, enforcing Firewall 1 (Rule 2 empirical
humility) and Firewall 2 (Normative Orientation `向〔生〕` zero-dynamics-anchor isolation).
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RUNTIME = Path("experiments/guarded-alignment-runtime")
DATA_PATH = ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"
OUT_ATLAS = ROOT / "theories" / "becoming" / "daoli" / "DAOLI-GLYPH-ATLAS.zh.md"
OUT_TREATISE = ROOT / "theories" / "becoming" / "daoli" / "DAOLI-JING-TRILAYER.zh.md"
OUT_SA_CONTEXT = ROOT / "theories" / "becoming" / "daoli" / "DAOLI-SA-CONTEXT.zh.md"
OUT_WISDOM_LEXICON = ROOT / "theories" / "becoming" / "daoli" / "DAOLI-WISDOM-LEXICON.zh.md"
OUT_NATIVE_KERNEL = ROOT / "theories" / "becoming" / "daoli" / "DAOLI-NATIVE-KERNEL.zh.md"
LEAN_BASE = ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"

DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+"
    r"([^\s()\[\]{}:]+)",
    re.MULTILINE,
)
THM_DECL_RE = re.compile(r"^(?:theorem|lemma)\s+([^\s(:]+)", re.MULTILINE)
NATIVE_CJK_THM_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma)\s+«([^»]+)»",
    re.MULTILINE,
)
NATIVE_ANY_DECL_NAME_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|instance)\s+([^\s()\[\]{}:]+)",
    re.MULTILINE,
)
NATIVE_CJK_ABBREV_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*abbrev\s+(?:[A-Za-z0-9_.]+\.)?«([^»]+)»",
    re.MULTILINE,
)
NATIVE_MIRROR_RE = re.compile(r"^[ \t]*abbrev\s+([A-Za-z_][A-Za-z0-9_]*)\s*:=\s*@«([^»]+)»\s*$", re.MULTILINE)
NATIVE_EN_NS_BLOCK_RE = re.compile(
    r"namespace\s+(?:Daoli\.)?EN\.(?:Core|Periphery|Synthesis)\b(.*?)end\s+(?:Daoli\.)?EN\.(?:Core|Periphery|Synthesis)\b",
    re.DOTALL,
)
NATIVE_UNEXPANDER_RE = re.compile(r"^[ \t]*@\[app_unexpander\s+«([^»]+)»\]", re.MULTILINE)
NATIVE_NOTATION_TARGET_RE = re.compile(
    r"scoped\s+notation[^\n]*=>\s*(?:\n[ \t]*)?Daoli\.(?:Native|NativePeriphery|NativeSynthesis)\.«([^»]+)»"
)
NATIVE_NOTATION_STR_RE = re.compile(
    r"^[ \t]*(?:(?:local|scoped)\s+)?(?:(?:notation|infixl?|infixr?|prefix|postfix|macro)\b[\s\S]*?=>|syntax\b[^\n]*)",
    re.MULTILINE,
)
NATIVE_PRINT_AXIOMS_RE = re.compile(
    r"^[ \t]*#print\s+axioms\s+Daoli\.(?:Native|NativePeriphery|NativeSynthesis)\.«([^»]+)»", re.MULTILINE
)
REQUIRED_NATIVE_ROSETTA_SLOTS = frozenset({f"K{i}" for i in range(1, 13)} | {"F1", "F2"})
REQUIRED_SLOT_ANCHORS: dict[str, tuple[str, ...]] = {
    "K1": ("闭不推", "同盲不可两全", "码换律不异"),
    "K2": ("步储补耗衡", "偶环中和守核", "复耗必外补", "并溃序守"),
    "K3": ("闭之及", "核即全步守", "中界在粗细间", "守信即有策"),
    "K4": ("错局无全序", "限秩必同"),
    "K5": ("移遗不言", "自指无全言", "常律二限步"),
    "K6": ("正渠不增距", "不对易混态不可传", "险差即熵"),
    "K7": ("察转早于三限", "撤接保返", "返大于守"),
    "K8": ("自复即共衡", "单偏止多偏", "折足自协"),
    "K9": ("私探破伪", "正鞅随限误", "止时不低于熵率"),
    "K10": ("势障限穿率", "协步界守核", "逾步必逸"),
    "K11": ("借复守核", "二步逾一步"),
    "K12": ("谬证无全合", "及尽即自证", "裕足开界无封"),
    "F1": ("窗验不证全", "窗验无常证", "无实皆可推"),
    "F2": ("独不推义", "验独并锁"),
}
ALLOWED_ZERO_AXIOM_CORE_IMPORTS = (
    "Becoming.",
    "Becoming",
    "GenerativeCore",
    "Depletion",
    "RelationalRenewal",
    "InquirySufficiency",
    "ScaleIrreducibility.Core",
    "ScaleIrreducibility.CoreTheory",
    "ScaleIrreducibility.CoreCatalytic",
    "ScaleIrreducibility.CoreWitnesses",
    "GenerativeViability.Core",
    "GenerativeViability.CoreTheory",
    "GenerativeViability.CoreComposition",
    "GenerativeViability.CoreWitnesses",
    "OpenOntology.Core",
    "OpenOntology.CoreTheory",
    "OpenOntology.CoreBridges",
    "OpenOntology.CoreWitnesses",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureClocks",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureWitnesses",
    "Init",
    "Std",
)
STANDARD_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_NATIVE_TOKENS_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|initialize|builtin_initialize|run_cmd)\b|#eval\b|#guard_msgs\b"
)
PRINT_AXIOMS_RE = re.compile(r"^#print\s+axioms\s+([^\s]+)", re.MULTILINE)
IMPORT_RE = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([^\s]+)",
    re.MULTILINE,
)
VALID_NATIVE_KINDS = frozenset({"native_proof", "native_join", "backend_bridge"})


EXPECTED_THEOREMS_TYPE_PINNED = {
    "daoli-l2/DaoliNativeKernel.lean": 14,
    "daoli-l2/DaoliNativePeriphery.lean": 1,
    "daoli-l2/DaoliNativeSynthesis.lean": 2,
}
EXPECTED_ENV_DECLS_AUDITED = {
    "daoli-l2/DaoliNativeKernel.lean": 227,
    "daoli-l2/DaoliNativePeriphery.lean": 85,
    "daoli-l2/DaoliNativeSynthesis.lean": 80,
}

_CHECK_DAOLI_NATIVE_MOD = None


def _load_native_grammar_stripper(lean_base: Path):
    """Load the single authoritative `strip_native_lean_source` from `daoli-l2/check_daoli_native.py`
    so Checks 17-19 and `check_daoli_native.py` share the exact same restricted native source grammar."""
    global _CHECK_DAOLI_NATIVE_MOD
    if _CHECK_DAOLI_NATIVE_MOD is not None:
        return _CHECK_DAOLI_NATIVE_MOD.strip_native_lean_source
    mod_path = lean_base / "daoli-l2" / "check_daoli_native.py"
    if not mod_path.is_file():
        mod_path = LEAN_BASE / "daoli-l2" / "check_daoli_native.py"
    spec = importlib.util.spec_from_file_location("_daoli_check_native_shared", mod_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load shared native grammar from {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    _CHECK_DAOLI_NATIVE_MOD = mod
    return mod.strip_native_lean_source


def _is_lean_id_continue(ch: str) -> bool:
    return bool(ch) and (ch.isalnum() or ch in "_'»₀₁₂₃₄₅₆₇₈₉")


def strip_lean_comments(
    src: str,
    strip_strings: bool = False,
    lex_errors: list[str] | None = None,
    strict_native_grammar: bool = False,
) -> str:
    """Lexer-aware Lean 4 comment stripper.
    When `strict_native_grammar=True` (for `daoli-l2/DaoliNative*.lean`), enforces the
    restricted native source grammar: no character literals outside prime suffixes,
    no string literals outside `scoped notation ... =>` headers (blocking ALL string
    interpolation syntaxes including `s!`, `Macro.trace[...]`, and raw strings), and
    no `{`, `}`, `\\`, `\\n`, `--`, `/-`, `-/` inside notation string tokens."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line_comment = False
    in_string = False
    line_buf: list[str] = []
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
                line_buf.clear()
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                    line_buf.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                    line_buf.clear()
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                if not strip_strings:
                    out.append(ch)
                    out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
                if not strip_strings:
                    out.append(ch)
                i += 1
                continue
            if not strip_strings:
                out.append(ch)
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        # Guillemet identifier `«...»`
        if ch == "«":
            end_g = src.find("»", i + 1)
            if end_g != -1:
                tok = src[i : end_g + 1]
                if strict_native_grammar and lex_errors is not None and any(
                    bad in tok for bad in ('"', "'", "\n", "--", "/-", "-/")
                ):
                    lex_errors.append(f"forbidden char/comment sequence inside guillemet {tok!r}")
                out.append(tok)
                line_buf.append(tok)
                i = end_g + 1
                continue
            if lex_errors is not None:
                lex_errors.append("unclosed guillemet identifier '«'")
                break
        if strict_native_grammar:
            if ch == "'" and (i == 0 or not _is_lean_id_continue(src[i - 1])):
                if lex_errors is not None:
                    lex_errors.append("forbidden character literal outside identifier prime suffix")
                i += 1
                continue
            if ch == '"':
                cur_prefix = "".join(line_buf).lstrip()
                end_q = src.find('"', i + 1)
                if end_q == -1:
                    if lex_errors is not None:
                        lex_errors.append("unclosed string literal")
                    break
                body = src[i + 1 : end_q]
                if lex_errors is not None:
                    if (
                        not cur_prefix.startswith("scoped notation")
                        or "=>" in cur_prefix
                        or any(c in cur_prefix for c in "!.[](){}")
                    ):
                        lex_errors.append("forbidden string literal outside scoped notation header")
                    elif any(bad in body for bad in ("{", "}", "\\", "\n", "--", "/-", "-/")):
                        lex_errors.append("forbidden characters in notation string literal")
                rep = " " if strip_strings else src[i : end_q + 1]
                out.append(rep)
                line_buf.append(" ")
                i = end_q + 1
                continue
        else:
            # General Lean 4 character literal & raw string handling for non-native repo files
            if ch == "'" and (i == 0 or not _is_lean_id_continue(src[i - 1])):
                if nxt == "\\" and i + 2 < n:
                    j = i + 2
                    if src[j] == "x":
                        j += 3
                    elif src[j] == "u" and j + 1 < n and src[j + 1] == "{":
                        end_u = src.find("}", j + 2)
                        j = (end_u + 1) if end_u != -1 else n
                    elif src[j] == "u":
                        j += 5
                    else:
                        j += 1
                    if j < n and src[j] == "'":
                        out.append(" " if strip_strings else src[i : j + 1])
                        i = j + 1
                        continue
                elif i + 2 < n and nxt not in ("\n", "'") and src[i + 2] == "'":
                    out.append(" " if strip_strings else src[i : i + 3])
                    i += 3
                    continue
            if ch == "r" and (i == 0 or not _is_lean_id_continue(src[i - 1])):
                j = i + 1
                while j < n and src[j] == "#":
                    j += 1
                if j < n and src[j] == '"':
                    hashes = j - (i + 1)
                    close_seq = '"' + ("#" * hashes)
                    end_r = src.find(close_seq, j + 1)
                    if end_r != -1:
                        if strip_strings:
                            nl_count = src.count("\n", j + 1, end_r)
                            out.append(" " + ("\n" * nl_count))
                        else:
                            out.append(src[i : end_r + len(close_seq)])
                        i = end_r + len(close_seq)
                        continue
            if ch == '"':
                in_string = True
                if not strip_strings:
                    out.append(ch)
                else:
                    out.append(" ")
                i += 1
                continue
        out.append(ch)
        if ch == "\n":
            line_buf.clear()
        else:
            line_buf.append(ch)
        i += 1
    if lex_errors is not None:
        if in_string:
            lex_errors.append("unclosed string literal")
        if block_depth > 0:
            lex_errors.append("unclosed block comment")
    return "".join(out)


def _is_allowed_zero_axiom_import(mod: str) -> bool:
    for pref in ALLOWED_ZERO_AXIOM_CORE_IMPORTS:
        if pref.endswith("."):
            if mod.startswith(pref):
                return True
        elif mod == pref or mod.startswith(pref + "."):
            return True
    return False


def _resolve_local_lean_module(lean_base: Path, mod: str) -> Path | None:
    rel_parts = mod.split(".")
    candidates = [
        lean_base / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "becoming" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "generative-viability" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "open-ontology" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "constructive-synthesis" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "operational-space" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "quantum-operator-layer" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "scale-irreducibility" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "concern-emergence" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "deeper" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "inquiry-root" / "sufficiency" / Path(*rel_parts).with_suffix(".lean"),
        lean_base / "inquiry-root" / Path(*rel_parts).with_suffix(".lean"),
    ]
    for c in candidates:
        if c.is_file():
            return c
    return None


_IMPORT_SCAN_CACHE: dict[tuple[str, int, int], list[str]] = {}


def _cached_module_imports(mod_file: Path) -> list[str]:
    st = mod_file.stat()
    key = (str(mod_file.resolve()), st.st_mtime_ns, st.st_size)
    cached = _IMPORT_SCAN_CACHE.get(key)
    if cached is not None:
        return cached
    mod_code = strip_lean_comments(mod_file.read_text(encoding="utf-8", errors="ignore"), strip_strings=True)
    imps = IMPORT_RE.findall(mod_code)
    _IMPORT_SCAN_CACHE[key] = imps
    return imps


def check_transitive_core_imports(lean_base: Path, start_code: str, rel_path: str, errors: list[str]) -> None:
    queue = deque(IMPORT_RE.findall(start_code))
    visited: set[str] = set()
    while queue:
        mod = queue.popleft()
        if mod in visited:
            continue
        visited.add(mod)
        if not _is_allowed_zero_axiom_import(mod):
            errors.append(f"{rel_path} forbidden transitive periphery/Mathlib import: {mod}")
            continue
        mod_file = _resolve_local_lean_module(lean_base, mod)
        if mod_file is not None:
            for child in _cached_module_imports(mod_file):
                if child not in visited:
                    queue.append(child)

ALLOWED_TREATISE_PUNCT = set("，。；：")
STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})
LEGACY_V25_SUBSTRATE_KEYS = (
    "pure_grammar",
    "logic_combinators",
    "order_polarity",
    "finite_numerals",
    "unmapped_yet",
)
V26_EXPANSION_SUBSTRATE_KEYS = (
    "finite_numerals_extended",
    "normative_modals_fw2",
    "deixis_and_analogical",
    "inquiry_and_metalang",
    "causal_and_choice_verbs",
    "aspect_and_degree_operators",
    "formal_science_operators",
)
REQUIRED_SUBSTRATE_KEYS = LEGACY_V25_SUBSTRATE_KEYS + V26_EXPANSION_SUBSTRATE_KEYS
ALLOW_EMPTY_SUBSTRATE_KEYS = frozenset({"unmapped_yet"})
EXPECTED_FW2_DUAL_GLYPHS = frozenset("当则为宜应勿故上而以可必宁微诚信常")
EXPECTED_NORMATIVE_MODALS_FW2 = "勿应宜欲敢"
EXPECTED_B0_IRREDUCIBLE = "化反成坏体用立"
EXPECTED_TIER_C_GROUPS = {
    "C1_quantity_dissipation": ("量", "限", "储", "耗", "补", "失"),
    "C2_information_probability_operator": ("率", "距", "熵", "正"),
    "C3_agent_interface_lineage_harm": ("读", "选", "内", "指", "言", "代", "害"),
    "C4_firewalls_and_normative_anchor": ("验", "义", "生"),
}
EXPECTED_HIJACK_ALIASES = {
    "退": "退相",
    "聚": "鞅聚",
    "破": "扰破",
    "显": "共显",
    "隐": "界隐",
    "实": "有限实",
    "源": "外源",
    "开": "补开",
    "易": "对易",
}
CWM_NO_QUANTUM_YI_CHARS = frozenset("变命运法毅安轻执躁志")
REQUIRED_A_GRADE_REDUCTION_SOURCES = (
    "叵", "盍", "诸", "旃", "靡", "罔", "蔑", "匪", "厥", "攸",
    "曷", "胡", "奚", "於", "毋", "而已", "是以", "所以", "何以",
    "于是", "虽然", "然而", "否则", "不然",
)
REQUIRED_B_GRADE_REDUCTION_PAIRS = {("弗", "不之"), ("勿", "毋之")}
VALID_ROLES = frozenset({"invariant", "projection", "construction", "orientation"})
VALID_ALGEBRA_CTORS = frozenset(
    {"K1_App", "K2_Refine", "K3_Sym", "K4_Quot", "K5_Fix", "K6a_FW1", "K6b_FW2", "K6c_Wall4"}
)
VALID_DAOLI_CLI_SUBCOMMANDS = frozenset(
    {"check", "diagnose", "colearning", "refute", "run", "monitor", "compile",
     "parse", "roundtrip",
     "audit-trajectory", "audit-demo", "audit-real", "audit-llm", "ir"}
)
VALID_ROSETTA_SLOTS = frozenset({f"K{i}" for i in range(1, 13)} | {"F1", "F2", "S3"})
VALID_SA_ROWS = frozenset({f"SA{i}" for i in range(1, 7)})
VALID_WISDOM_STATUS = frozenset({"NEW", "CORE_DIRECT", "HOMOGRAPH_SPLIT", "TIER_B_PROMOTED"})
VALID_WISDOM_MODES = frozenset({"MECH", "ETH", "DUAL"})
VALID_WISDOM_RELATIONS = frozenset({"相合", "定域", "相分"})
VALID_WISDOM_PROOF_STATUS = frozenset(
    {"PROVED_REPO", "PROVED_NEW", "FIREWALL_2_ORIENTED", "FUTURE_LEAN_CANDIDATE"}
)
FORBIDDEN_CORE_IMPORTS = (
    "OperationalSpace",
    "QuantumOperatorLayer",
    "FreeEnergy",
    "PassThrough",
    "OverlappingBoundaries",
    "Mathlib",
)


def is_cjk(ch: str) -> bool:
    return len(ch) == 1 and 0x4E00 <= ord(ch) <= 0x9FFF


def build_live_lean_decl_map(repo_root: Path = ROOT) -> dict[str, set[str]]:
    """Scan all live `.lean` files under `lean_base` (10 packages + periphery manifest)."""
    lean_base = repo_root / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"
    decl_map: dict[str, set[str]] = {}
    for p in lean_base.rglob("*.lean"):
        if ".lake" in p.parts:
            continue
        rel = str(p.relative_to(lean_base)).replace("\\", "/")
        txt = p.read_text(encoding="utf-8", errors="ignore")
        decl_map[rel] = {m.group(1) for m in DECL_RE.finditer(strip_lean_comments(txt, strip_strings=True))}
    return decl_map


def _check_anchor_spec(
    cid: str,
    default_mod: str,
    anchors: list[str],
    lean_decl_map: dict[str, set[str]],
    errors: list[str],
    verified_mods: set[str],
    verified_anchors: set[tuple[str, str]],
) -> None:
    for spec in anchors:
        if spec in ("Empirical / TESTS.md", "Normative / THEWAY.md"):
            continue
        if ":" in spec:
            mod_path, decl_name = spec.split(":", 1)
        else:
            mod_path, decl_name = default_mod, spec
        if mod_path not in lean_decl_map:
            errors.append(f"{cid}: missing Lean module '{mod_path}' for anchor '{spec}'")
        elif decl_name not in lean_decl_map[mod_path]:
            errors.append(f"{cid}: missing Lean decl '{decl_name}' in '{mod_path}'")
        else:
            verified_mods.add(mod_path)
            verified_anchors.add((mod_path, decl_name))


def check_grammar_contract(data: dict, grammar_dir: Path) -> list[str]:
    """Check 20. Compare the glyph ledger with the grammar and its wire fixtures."""
    runtime_dir = str(ROOT / RUNTIME)
    if runtime_dir not in sys.path:
        sys.path.append(runtime_dir)
    from guarded_alignment import zh_grammar as grammar

    errors = []
    roles = {row["char"]: row["role"] for row in (*data["roots"], *data["derived"])}
    sub_obj = data.get("lexical_substrate")
    substrate_chars = "".join(sub_obj.values()) if isinstance(sub_obj, dict) else data["strict_glue"]
    vocab = set(roles) | set(substrate_chars)
    if isinstance(sub_obj, dict):
        v25_mapped = "".join(
            sub_obj.get(k, "")
            for k in ("pure_grammar", "logic_combinators", "order_polarity", "finite_numerals")
        )
        mapped_substrate = "".join(v for k, v in sub_obj.items() if k != "unmapped_yet")
        if (
            len(set(roles) | set(v25_mapped)) not in (306, 329)
            or len(set(roles) | set(mapped_substrate)) not in (306, 407, 430)
            or len(vocab) < 306
        ):
            errors.append("mapped closed vocabulary must contain 306 (v2.5), 407 (v2.6), or 430 (v3.0) characters")
    elif len(vocab) != 307:
        errors.append("closed vocabulary must contain 307 characters")

    schema = json.loads((grammar_dir / "prc_v3_adt_schema.json").read_text(encoding="utf-8"))
    for enum in (grammar.ConstructionKind, grammar.RoleSlot, grammar.RoleKind):
        if schema["$defs"][enum.__name__]["enum"] != [member.value for member in enum]:
            errors.append(f"{enum.__name__} differs from the wire schema")

    # The older compound ledger groups the five grammatical readings in two classes.
    families = {"narrowing": {"modify"}, "composition": {"object", "subject_pred", "resultative", "coordinate"}}
    if set.union(*families.values()) != {k.value for k in grammar.ConstructionKind}:
        errors.append("compound classes must cover the five constructions")
    compounds = data["compounds"]["structural_compounds"]
    # These entries restrict an existing concept in the published 307-character ledger.
    narrowing = {"界盲", "晦盲", "静读无异", "偏锁", "私探", "撤后自持", "撤后失守"}
    if {row["word"] for row in compounds if row.get("op_type") == "narrowing"} != narrowing:
        errors.append("narrowing compounds disagree with the glyph ledger")
    for row in compounds:
        if row.get("op_type") not in families:
            errors.append(f"{row['word']} lacks a grammar construction class")

    tokens = [row.token for row in grammar.CANONICAL_TOKEN_DISAMBIGUATION]
    if len(tokens) != len(set(tokens)) or not {"通", "闭", "核"} <= set(tokens):
        errors.append("incomplete or duplicated disambiguation tokens")
    for token in set(tokens) | grammar._BUILTIN_SPELLINGS.keys():
        if any(roles.get(ch) == "orientation" for ch in token):
            errors.append(f"operator {token} has an orientation glyph")
    if any(ch not in vocab for token in tokens for ch in token):
        errors.append("disambiguation token outside the closed vocabulary")

    for token, spelling in grammar._BUILTIN_SPELLINGS.items():
        name = spelling.operator.removeprefix("core.")
        signature = grammar._DOMAIN.get(name)
        if signature is None:
            errors.append(f"{token} missing domain operator {name}")
            continue
        indices, args = signature
        if token == "通":
            indices = ("summary", "live")
        if (spelling.index_roles, spelling.arg_roles) != (indices, args):
            errors.append(f"{token} disagrees with its directional signature")

    golden = grammar.load_golden_json((grammar_dir / "zh_grammar_golden_v1.json").read_text(encoding="utf-8"))
    for name, raw in golden["scopes"].items():
        scope = grammar.scope_from_dict(raw)
        if grammar.validate_scope(scope):
            errors.append(f"invalid golden scope {name}")
        if name == "math":
            spellings = {s.text: s for s in scope.spellings}
            for token in ("拟确", "通", "同", "闭"):
                if spellings.get(token) != grammar._BUILTIN_SPELLINGS.get(token):
                    errors.append(f"math scope disagrees with builtin {token}")
            for token, operator, indices, args in (
                ("拟确", "exact_summary", ("live", "summary"), ()),
                ("通", "exact_summary", ("summary", "live"), ()),
                ("Directed", "directed", (), ("src", "dst")),
                ("Div", "div", (), ("left", "right")),
                ("Add", "add", ("scale",), ("left", "right")),
            ):
                s = spellings.get(token)
                if s is None or (s.operator, s.index_roles, s.arg_roles) != ("core." + operator, indices, args):
                    errors.append(f"invalid ordered roles for {token}")
    if "math" not in golden["scopes"]:
        errors.append("missing math scope")
    return errors


def verify_data(data: dict, repo_root: Path = ROOT, lean_decl_map: dict[str, set[str]] | None = None):
    """Run all automated verification checks; return `(errors, metrics, computed)`."""
    if lean_decl_map is None:
        lean_decl_map = build_live_lean_decl_map(repo_root)

    errors: list[str] = []
    banned: set[str] = set(data["banned_nicknames"])
    roots: list[dict] = data["roots"]
    derived: list[dict] = data["derived"]

    sub_obj = data.get("lexical_substrate")
    strata: dict[str, str] = {k: "" for k in REQUIRED_SUBSTRATE_KEYS}
    substrate_set: set[str] = set()
    if not isinstance(sub_obj, dict):
        errors.append("Missing or invalid 'lexical_substrate' object (legacy flat 'strict_glue' is rejected)")
    else:
        missing_keys = [k for k in REQUIRED_SUBSTRATE_KEYS if k not in sub_obj]
        extra_keys = sorted(set(sub_obj) - set(REQUIRED_SUBSTRATE_KEYS))
        if missing_keys:
            errors.append(f"Missing required lexical_substrate keys: {missing_keys}")
        if extra_keys:
            errors.append(f"Unexpected lexical_substrate keys: {extra_keys}")
        for k in REQUIRED_SUBSTRATE_KEYS:
            val = sub_obj.get(k)
            if not isinstance(val, str) or (not val and k not in ALLOW_EMPTY_SUBSTRATE_KEYS):
                errors.append(f"lexical_substrate[{k!r}] must be a non-empty string")
                continue
            strata[k] = val
            non_cjk = [c for c in val if not is_cjk(c)]
            if non_cjk:
                errors.append(f"Non-CJK chars in lexical_substrate[{k!r}]: {non_cjk}")
            if len(set(val)) != len(val):
                errors.append(f"Duplicate chars inside lexical_substrate[{k!r}]")
            s_set = set(val)
            overlap = sorted(substrate_set & s_set)
            if overlap:
                errors.append(f"Overlap across lexical_substrate strata involving {k!r}: {overlap}")
            substrate_set |= s_set

    if len(strata["pure_grammar"]) > 20:
        errors.append(f"lexical_substrate.pure_grammar length {len(strata['pure_grammar'])} > 20")
    if len(substrate_set) > 160:
        errors.append(f"lexical_substrate total length {len(substrate_set)} > 160")
    if "如" not in strata["unmapped_yet"]:
        errors.append("Rule 2 violation: '如' must remain preserved in lexical_substrate.unmapped_yet")
    num_union = set(strata["finite_numerals"] + strata["finite_numerals_extended"])
    if num_union != set("零一二两三四五六七八九十半"):
        errors.append(
            f"finite_numerals + finite_numerals_extended mismatch: got {sorted(num_union)}"
        )
    if strata["normative_modals_fw2"] != EXPECTED_NORMATIVE_MODALS_FW2:
        errors.append(
            f"lexical_substrate.normative_modals_fw2 mismatch: expected {EXPECTED_NORMATIVE_MODALS_FW2!r}, "
            f"got {strata['normative_modals_fw2']!r}"
        )

    root_map = {r["char"]: r for r in roots}
    derived_map = {d["char"]: d for d in derived}
    if len(root_map) != len(roots):
        errors.append("Duplicate char in roots")
    if len(derived_map) != len(derived):
        errors.append("Duplicate char in derived")

    root_chars = set(root_map)
    derived_chars = set(derived_map)
    all_formal = root_chars | derived_chars

    if root_chars & derived_chars:
        errors.append(f"Overlap roots/derived: {sorted(root_chars & derived_chars)}")
    if all_formal & substrate_set:
        errors.append(f"Overlap formal/lexical_substrate: {sorted(all_formal & substrate_set)}")
    if substrate_set & banned:
        errors.append(f"Overlap lexical_substrate/banned_nicknames: {sorted(substrate_set & banned)}")
    if all_formal & banned:
        errors.append(f"Overlap formal/banned_nicknames: {sorted(all_formal & banned)}")
    for ch in all_formal:
        if not is_cjk(ch):
            errors.append(f"Non-CJK formal char: {ch!r}")

    valid_vocab = all_formal | substrate_set
    deps: dict[str, list[str]] = {}
    rev_deps: dict[str, set[str]] = defaultdict(set)
    for d in derived:
        ch = d["char"]
        expr = d["def_expr"]
        used = set(expr)
        oov = {c for c in used if c not in valid_vocab}
        if oov:
            errors.append(f"OOV in derived '{ch}' ({expr}): {sorted(oov)}")
        if ch in used:
            errors.append(f"Self-reference in derived '{ch}': {expr}")
        d_formal = sorted((used & all_formal) - {ch})
        if not d_formal:
            errors.append(f"Derived '{ch}' depends on zero formal glyphs: {expr}")
        deps[ch] = d_formal
        for dep in d_formal:
            rev_deps[dep].add(ch)

    depth: dict[str, int] = {r: 0 for r in root_chars}
    in_deg = {ch: len(deps[ch]) for ch in derived_chars}
    q = deque(sorted(root_chars))
    topo: list[str] = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in sorted(rev_deps[u]):
            in_deg[v] -= 1
            if in_deg[v] == 0:
                depth[v] = max(depth[x] for x in deps[v]) + 1
                q.append(v)

    if len(topo) != len(all_formal):
        stuck = sorted(all_formal - set(topo))
        errors.append(f"Cycle detected ({len(stuck)} stuck): {stuck}")

    descendants: dict[str, set[str]] = {}
    for ch in all_formal:
        seen: set[str] = set()
        stk = list(rev_deps[ch])
        while stk:
            nxt = stk.pop()
            if nxt not in seen:
                seen.add(nxt)
                stk.extend(rev_deps[nxt])
        descendants[ch] = seen

    unused_roots = sorted(r for r in root_chars if not descendants[r])
    if unused_roots:
        errors.append(f"Unused Tier-0 roots: {unused_roots}")

    verified_mods: set[str] = set()
    verified_anchors: set[tuple[str, str]] = set()
    for kind, entries in [("root", roots), ("derived", derived)]:
        for entry in entries:
            ch = entry["char"]
            mod = entry["module"]
            anchors = entry["anchors"]
            if ch in STRATUM3_GLYPHS:
                if mod != "Normative / THEWAY.md" or anchors:
                    errors.append(
                        f"Firewall-2 violation on {kind} '{ch}': Normative glyph must use "
                        f"'Normative / THEWAY.md' with empty anchors (got module={mod!r}, anchors={anchors!r})"
                    )
                continue
            if mod.startswith("Normative"):
                if anchors:
                    errors.append(f"Firewall-2 violation on {kind} '{ch}': non-empty anchors {anchors}")
                continue
            if mod not in lean_decl_map:
                errors.append(f"Missing Lean module for {kind} '{ch}': {mod}")
                continue
            if not anchors:
                errors.append(f"Empty anchors on non-Normative {kind} '{ch}'")
                continue
            verified_mods.add(mod)
            _check_anchor_spec(ch, mod, anchors, lean_decl_map, errors, verified_mods, verified_anchors)

    # Theorems: benchmark_50 + alignment_holdout_18 + periphery_20
    thm_groups = data["theorems"]
    thm_counts = {}
    for gname in ("benchmark_50", "alignment_holdout_18", "periphery_20"):
        items = thm_groups[gname]
        thm_counts[gname] = len(items)
        for th in items:
            tid = th["id"]
            zh = th["zh"]
            bad = [c for c in zh if is_cjk(c) and c not in valid_vocab]
            if bad:
                errors.append(f"{gname} {tid} OOV: {bad} in {zh}")
            _check_anchor_spec(
                f"{gname}:{tid}", th["module"], th["anchors"], lean_decl_map, errors, verified_mods, verified_anchors
            )

    # Canonical pillars (12)
    for pillar in data["canonical_pillars"]:
        mod = pillar["module"]
        if not mod.startswith("Normative") and mod not in lean_decl_map:
            errors.append(f"Pillar '{pillar['name']}' missing module {mod}")
        missing_g = [x for x in pillar["glyphs"] if x not in all_formal]
        if missing_g or not pillar["glyphs"]:
            errors.append(f"Pillar '{pillar['name']}' invalid glyphs: {missing_g}")

    # 40-clause Treatise
    treatise_clauses = data["treatise_40"]
    treatise_counts: Counter[str] = Counter()
    treatise_mods: set[str] = set()
    treatise_anchors: set[tuple[str, str]] = set()
    stratum3_clauses = 0
    for cl in treatise_clauses:
        cid = cl["id"]
        l1 = cl["l1_zh"]
        l2 = cl["l2_lossless"]
        mod = cl["module"]
        anc = cl["anchors"]
        for ch in l1:
            if ch in ALLOWED_TREATISE_PUNCT:
                continue
            if not is_cjk(ch):
                errors.append(f"Treatise {cid} non-CJK char {ch!r}")
            elif ch not in valid_vocab:
                errors.append(f"Treatise {cid} OOV char {ch!r} in {l1}")
            else:
                treatise_counts[ch] += 1
        if mod.startswith("Normative"):
            stratum3_clauses += 1
            if anc:
                errors.append(f"Treatise {cid} Firewall-2 violation: {anc}")
            if "∅_dyn" not in l2:
                errors.append(f"Treatise {cid} Normative missing '∅_dyn'")
        else:
            if "生" in l1:
                errors.append(f"Treatise {cid} Formal/Empirical clause uses Normative glyph '生': {l1}")
            if not anc:
                errors.append(f"Treatise {cid} empty anchors on {mod}")
            if ("⊢" not in l2) and ("⊬" not in l2):
                errors.append(f"Treatise {cid} missing '⊢'/'⊬' in {l2}")
            _check_anchor_spec(cid, mod, anc, lean_decl_map, errors, treatise_mods, treatise_anchors)

    treatise_used_roots = set(treatise_counts) & root_chars
    treatise_used_formal = set(treatise_counts) & all_formal
    if len(treatise_used_roots) != len(root_chars):
        errors.append(f"Treatise unused Tier-0 roots: {sorted(root_chars - treatise_used_roots)}")

    # Check 9: 4-role classification across all formal glyphs
    role_map: dict[str, str] = {}
    role_counts: Counter[str] = Counter()
    for kind, entries in [("root", roots), ("derived", derived)]:
        for entry in entries:
            ch = entry["char"]
            role = entry.get("role")
            if role not in VALID_ROLES:
                errors.append(f"Invalid role on {kind} '{ch}': {role!r}")
                continue
            role_map[ch] = role
            role_counts[role] += 1
            if (role == "orientation") != (ch in STRATUM3_GLYPHS):
                errors.append(f"Orientation mismatch on '{ch}': role={role!r}")
            if role == "projection":
                pfrom = entry.get("projects_from", [])
                bad_p = [x for x in pfrom if x not in all_formal]
                if not pfrom or bad_p:
                    errors.append(f"Projection '{ch}' invalid projects_from: {pfrom!r}")
            if role == "construction":
                ctrs = entry.get("counters", [])
                bad_c = [x for x in ctrs if x not in all_formal]
                if not ctrs or bad_c:
                    errors.append(f"Construction '{ch}' invalid counters: {ctrs!r}")

    # Check 10: Morphology layer (AA reduplicatives & AB structural compounds)
    compounds_obj = data.get("compounds", {})
    redups = compounds_obj.get("reduplicatives", [])
    struct_cmps = compounds_obj.get("structural_compounds", [])
    if not redups or not struct_cmps:
        errors.append("Missing compounds.reduplicatives or compounds.structural_compounds")
    seen_words: set[str] = set()
    for rw in redups:
        w = rw["word"]
        if w in seen_words:
            errors.append(f"Duplicate compound word: {w}")
        seen_words.add(w)
        if len(w) != 2 or w[0] != w[1] or w[0] not in all_formal:
            errors.append(f"Invalid AA reduplicative: {w!r}")
        if rw.get("role") not in VALID_ROLES:
            errors.append(f"Invalid role on reduplicative {w!r}")
        if "algebra_ctor" in rw and rw.get("algebra_ctor") not in VALID_ALGEBRA_CTORS:
            errors.append(f"Invalid algebra_ctor on reduplicative {w!r}: {rw.get('algebra_ctor')!r}")
        if rw.get("role") == "orientation" or any(c in STRATUM3_GLYPHS for c in w):
            if rw.get("role") != "orientation" or rw.get("anchors") or "∅_dyn" not in rw.get("l2_signature", ""):
                errors.append(f"Firewall-2 violation on reduplicative '{w}'")
        else:
            if not rw.get("anchors"):
                errors.append(f"Missing anchors on reduplicative '{w}'")
            _check_anchor_spec(f"AA:{w}", rw["module"], rw["anchors"], lean_decl_map, errors, verified_mods, verified_anchors)

    for cw in struct_cmps:
        w = cw["word"]
        if w in seen_words:
            errors.append(f"Duplicate compound word: {w}")
        seen_words.add(w)
        if not (2 <= len(w) <= 4) or any(c not in valid_vocab for c in w) or not (set(w) & all_formal):
            errors.append(f"Invalid or OOV structural compound: {w!r}")
        if cw.get("op_type") not in {"narrowing", "composition"}:
            errors.append(f"Invalid op_type on compound '{w}': {cw.get('op_type')!r}")
        if "algebra_ctor" in cw and cw.get("algebra_ctor") not in VALID_ALGEBRA_CTORS:
            errors.append(f"Invalid algebra_ctor on compound '{w}': {cw.get('algebra_ctor')!r}")
        if cw.get("role") not in VALID_ROLES:
            errors.append(f"Invalid role on compound {w!r}")
        if cw.get("role") == "orientation" or any(c in STRATUM3_GLYPHS for c in w):
            if cw.get("role") != "orientation" or cw.get("anchors") or "∅_dyn" not in cw.get("l2_signature", ""):
                errors.append(f"Firewall-2 violation on structural compound '{w}'")
        else:
            if not cw.get("anchors"):
                errors.append(f"Missing anchors on compound '{w}'")
            _check_anchor_spec(f"AB:{w}", cw["module"], cw["anchors"], lean_decl_map, errors, verified_mods, verified_anchors)

    # Check 11: Anti-homograph cross-layer guardrail
    for d in derived:
        ch = d["char"]
        if role_map.get(ch) == "invariant":
            bad_orient = [x for x in deps[ch] if role_map.get(x) == "orientation"]
            if bad_orient:
                errors.append(f"Anti-homograph violation: invariant '{ch}' depends on orientation {bad_orient}")
            if depth.get(ch, 99) <= 2:
                bad_high = [x for x in deps[ch] if role_map.get(x) in {"projection", "construction"}]
                if bad_high:
                    errors.append(f"Anti-homograph violation: shallow invariant '{ch}' (T{depth[ch]}) depends on {bad_high}")

    # Check 12: Legacy Grammar.lean identifier bridge
    bridge = data.get("legacy_grammar_bridge", [])
    if not bridge:
        errors.append("Missing legacy_grammar_bridge")
    for item in bridge:
        mod = item["module"]
        sym = item["legacy_symbol"]
        if mod not in lean_decl_map or sym not in lean_decl_map[mod]:
            errors.append(f"Legacy bridge missing Lean decl '{sym}' in '{mod}'")
        else:
            verified_mods.add(mod)
            verified_anchors.add((mod, sym))

    # Check 13: 6-row Situational Awareness Matrix
    clause_ids_set = {cl["id"] for cl in treatise_clauses}
    sa_matrix = data.get("situational_awareness_matrix", [])
    if len(sa_matrix) != 6:
        errors.append(f"Expected 6 rows in situational_awareness_matrix, got {len(sa_matrix)}")
    seen_sa_ids: set[str] = set()
    sa_by_clause: dict[str, list[str]] = defaultdict(list)
    for row in sa_matrix:
        sid = row.get("id", "")
        if sid in seen_sa_ids or not sid.startswith("SA"):
            errors.append(f"Invalid or duplicate SA id: {sid!r}")
        seen_sa_ids.add(sid)
        for field, expected_role in (
            ("map_glyphs", "invariant"),
            ("projection_glyphs", "projection"),
            ("construction_glyphs", "construction"),
            ("orientation_glyphs", "orientation"),
        ):
            for ch in row.get(field, []):
                if ch not in all_formal:
                    errors.append(f"{sid}: OOV glyph '{ch}' in {field}")
                elif role_map.get(ch) != expected_role:
                    errors.append(
                        f"{sid}: glyph '{ch}' in {field} has role={role_map.get(ch)!r} != {expected_role!r}"
                    )
                if expected_role != "orientation" and ch in STRATUM3_GLYPHS:
                    errors.append(f"{sid}: Firewall-2 violation Normative glyph '{ch}' in {field}")
        for cw in row.get("compounds", []):
            if cw not in seen_words:
                errors.append(f"{sid}: unknown compound '{cw}' not in AA/AB compounds")
        for cid in row.get("treatise_clauses", []):
            if cid not in clause_ids_set:
                errors.append(f"{sid}: unknown treatise clause '{cid}'")
            else:
                sa_by_clause[cid].append(sid)
        cli = row.get("daoli_cli_hook", "")
        if not cli.startswith("python3 tools/daoli.py "):
            errors.append(f"{sid}: invalid daoli_cli_hook {cli!r}")
        else:
            parts = cli[len("python3 tools/daoli.py "):].split()
            if not parts or parts[0] not in VALID_DAOLI_CLI_SUBCOMMANDS:
                errors.append(f"{sid}: unknown tools/daoli.py subcommand in {cli!r}")
        anc = row.get("anchors", [])
        if not anc:
            errors.append(f"{sid}: empty anchors")
        else:
            _check_anchor_spec(sid, row["module"], anc, lean_decl_map, errors, verified_mods, verified_anchors)

    # Check 14: L2-Display <-> L2-Lean bidirectional sync
    lean_base = repo_root / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"
    l2_dir = lean_base / "daoli-l2"
    l2_parsed: dict[str, dict[str, set[str] | list[str]]] = {}
    for fname in ("DaoliL2.lean", "DaoliL2Core.lean", "DaoliL2Periphery.lean"):
        fp = l2_dir / fname
        if not fp.is_file():
            errors.append(f"L2-Lean missing file: daoli-l2/{fname}")
            l2_parsed[fname] = {"thms": set(), "axioms": set(), "imports": []}
        else:
            txt = fp.read_text(encoding="utf-8")
            l2_parsed[fname] = {
                "thms": set(THM_DECL_RE.findall(txt)),
                "axioms": set(PRINT_AXIOMS_RE.findall(txt)),
                "imports": IMPORT_RE.findall(txt),
            }
    core_thms = set(l2_parsed["DaoliL2Core.lean"]["thms"])
    periph_thms = set(l2_parsed["DaoliL2Periphery.lean"]["thms"])
    umbrella_thms = set(l2_parsed["DaoliL2.lean"]["thms"])
    overlap_thms = core_thms & periph_thms
    if overlap_thms:
        errors.append(f"L2-Lean Core/Periphery duplicate theorems: {sorted(overlap_thms)}")
    if (core_thms | periph_thms) != umbrella_thms:
        errors.append(
            f"L2-Lean split/umbrella mismatch: only_split={sorted((core_thms | periph_thms) - umbrella_thms)}, "
            f"only_umbrella={sorted(umbrella_thms - (core_thms | periph_thms))}"
        )
    for imp in l2_parsed["DaoliL2Core.lean"]["imports"]:
        if imp.startswith(FORBIDDEN_CORE_IMPORTS):
            errors.append(f"DaoliL2Core.lean forbidden periphery/Mathlib import: {imp}")

    l2_bindings = data.get("l2_lean_bindings", [])
    seen_l2: set[str] = set()
    l2_by_clause: dict[str, list[str]] = defaultdict(list)
    for b in l2_bindings:
        thm = b.get("theorem", "")
        sf = b.get("split_file", "")
        exp_ax = b.get("expected_axioms", "")
        if thm in seen_l2:
            errors.append(f"Duplicate l2_lean_binding: {thm}")
        seen_l2.add(thm)
        if thm not in umbrella_thms:
            errors.append(f"l2_lean_binding '{thm}' missing from daoli-l2/DaoliL2.lean")
        if sf == "daoli-l2/DaoliL2Core.lean":
            if thm not in core_thms:
                errors.append(f"l2_lean_binding '{thm}' missing from daoli-l2/DaoliL2Core.lean")
            if exp_ax != "zero":
                errors.append(f"l2_lean_binding '{thm}' in DaoliL2Core.lean must expect expected_axioms='zero'")
            if thm not in l2_parsed["DaoliL2Core.lean"]["axioms"]:
                errors.append(f"l2_lean_binding '{thm}' missing #print axioms in DaoliL2Core.lean")
        elif sf == "daoli-l2/DaoliL2Periphery.lean":
            if thm not in periph_thms:
                errors.append(f"l2_lean_binding '{thm}' missing from daoli-l2/DaoliL2Periphery.lean")
            if exp_ax != "standard":
                errors.append(f"l2_lean_binding '{thm}' in DaoliL2Periphery.lean must expect expected_axioms='standard'")
            if thm not in l2_parsed["DaoliL2Periphery.lean"]["axioms"]:
                errors.append(f"l2_lean_binding '{thm}' missing #print axioms in DaoliL2Periphery.lean")
        else:
            errors.append(f"l2_lean_binding '{thm}' invalid split_file={sf!r}")
        if thm not in l2_parsed["DaoliL2.lean"]["axioms"]:
            errors.append(f"l2_lean_binding '{thm}' missing #print axioms in DaoliL2.lean")
        for cid in b.get("clause_ids", []):
            if cid not in clause_ids_set:
                errors.append(f"l2_lean_binding '{thm}' references unknown clause '{cid}'")
            else:
                l2_by_clause[cid].append(thm)
        for ch in b.get("glyphs", []):
            if ch not in all_formal:
                errors.append(f"l2_lean_binding '{thm}' references unknown glyph '{ch}'")
        if not b.get("l2_display"):
            errors.append(f"l2_lean_binding '{thm}' missing l2_display")
    if seen_l2 != umbrella_thms:
        errors.append(
            f"l2_lean_bindings != DaoliL2.lean theorems: missing={sorted(umbrella_thms - seen_l2)}, "
            f"extra={sorted(seen_l2 - umbrella_thms)}"
        )

    # Check 15: Classical Wisdom Lexicon (198-glyph Firewall-2 & 4D Map Verification)
    w_entries = data.get("classical_wisdom_map", [])
    if not w_entries:
        errors.append("Missing classical_wisdom_map")
    valid_pillars = {f"P{i:02d}" for i in range(1, len(data["canonical_pillars"]) + 1)}
    seen_w: set[str] = set()
    w_mode: dict[str, str] = {}
    for entry in w_entries:
        ch = entry.get("char", "")
        if not is_cjk(ch):
            errors.append(f"Wisdom entry non-CJK char: {ch!r}")
        if ch in seen_w:
            errors.append(f"Duplicate char in classical_wisdom_map: {ch!r}")
        seen_w.add(ch)
        if ch in banned:
            errors.append(f"Wisdom glyph '{ch}' overlaps banned_nicknames")
        w_mode[ch] = entry.get("aspect_mode", "")

    overlap_w_chars = seen_w & valid_vocab
    new_w_chars = seen_w - valid_vocab
    allowed_w_vocab = valid_vocab | seen_w

    w_combined_deps: dict[str, set[str]] = {c: set(deps.get(c, [])) for c in all_formal}
    w_expr_deps: dict[tuple[str, str], set[str]] = {}
    w_counts: Counter[str] = Counter()

    for entry in w_entries:
        ch = entry.get("char", "")
        nid = f"W:{ch}"
        status = entry.get("status", "")
        mode = entry.get("aspect_mode", "")
        if status not in VALID_WISDOM_STATUS:
            errors.append(f"Wisdom '{ch}' invalid status={status!r}")
        elif ch in overlap_w_chars and status == "NEW":
            errors.append(f"Wisdom overlap '{ch}' cannot use status='NEW'")
        elif ch in new_w_chars and status != "NEW":
            errors.append(f"Wisdom new glyph '{ch}' must use status='NEW'")
        if status == "HOMOGRAPH_SPLIT" and not entry.get("homograph_note", "").strip():
            errors.append(f"Wisdom HOMOGRAPH_SPLIT '{ch}' missing homograph_note")
        if mode not in VALID_WISDOM_MODES:
            errors.append(f"Wisdom '{ch}' invalid aspect_mode={mode!r}")
        if entry.get("pillar_id") not in valid_pillars:
            errors.append(f"Wisdom '{ch}' invalid pillar_id={entry.get('pillar_id')!r}")
        if entry.get("rosetta_slot") not in VALID_ROSETTA_SLOTS:
            errors.append(f"Wisdom '{ch}' invalid rosetta_slot={entry.get('rosetta_slot')!r}")
        sa_rows = entry.get("sa_rows", [])
        if not sa_rows or any(s not in VALID_SA_ROWS for s in sa_rows):
            errors.append(f"Wisdom '{ch}' invalid sa_rows={sa_rows!r}")
        if entry.get("relation") not in VALID_WISDOM_RELATIONS:
            errors.append(f"Wisdom '{ch}' invalid relation={entry.get('relation')!r}")
        if entry.get("proof_status") not in VALID_WISDOM_PROOF_STATUS:
            errors.append(f"Wisdom '{ch}' invalid proof_status={entry.get('proof_status')!r}")
        if not entry.get("residue", "").strip():
            errors.append(f"Wisdom '{ch}' empty residue")

        w_counts[f"status:{status}"] += 1
        w_counts[f"mode:{mode}"] += 1
        w_counts[f"proof:{entry.get('proof_status')}"] += 1

        exprs: list[tuple[str, str]] = []
        if mode in ("MECH", "ETH"):
            if not entry.get("def_expr") or entry.get("mech_expr") or entry.get("eth_expr"):
                errors.append(f"Wisdom '{ch}' ({mode}) must set def_expr only")
            exprs.append(("def", entry.get("def_expr", "")))
        elif mode == "DUAL":
            if not entry.get("mech_expr") or not entry.get("eth_expr") or entry.get("def_expr"):
                errors.append(f"Wisdom '{ch}' (DUAL) must set mech_expr and eth_expr only")
            exprs.append(("mech", entry.get("mech_expr", "")))
            exprs.append(("eth", entry.get("eth_expr", "")))

        node_deps: set[str] = set()
        for kind, expr in exprs:
            oov = sorted({c for c in expr if c not in allowed_w_vocab})
            if oov:
                errors.append(f"Wisdom '{ch}' ({kind}) OOV chars {oov} in {expr!r}")
            if ch in expr and ch not in substrate_set and status != "HOMOGRAPH_SPLIT":
                errors.append(f"Wisdom '{ch}' ({kind}) self-reference in {expr!r}")
            deps_out: set[str] = set()
            for c in set(expr):
                if c == ch:
                    continue
                if c in all_formal:
                    deps_out.add(c)
                elif c in new_w_chars:
                    deps_out.add(f"W:{c}")
                    if (kind == "mech" or (kind == "def" and mode == "MECH")) and w_mode.get(c) in ("ETH", "DUAL"):
                        errors.append(
                            f"Wisdom Firewall-2 direct leak: '{ch}' ({kind}) references '{c}' ({w_mode.get(c)})"
                        )
            w_expr_deps[(ch, kind)] = deps_out
            node_deps |= deps_out
        if not node_deps:
            errors.append(f"Wisdom '{ch}' depends on zero formal glyphs")
        w_combined_deps[nid] = node_deps

    w_all_nodes = all_formal | {f"W:{ch}" for ch in seen_w}
    w_rev: dict[str, set[str]] = defaultdict(set)
    w_in_deg = {nid: len(w_combined_deps.get(nid, set())) for nid in w_all_nodes}
    for nid in w_all_nodes:
        for d_id in w_combined_deps.get(nid, set()):
            w_rev[d_id].add(nid)
    w_depth: dict[str, int] = {r: 0 for r in root_chars}
    wq = deque(sorted(nid for nid, deg in w_in_deg.items() if deg == 0))
    w_topo: list[str] = []
    while wq:
        u = wq.popleft()
        w_topo.append(u)
        for v in sorted(w_rev[u]):
            w_in_deg[v] -= 1
            if w_in_deg[v] == 0:
                w_depth[v] = max(w_depth[x] for x in w_combined_deps[v]) + 1
                wq.append(v)
    if len(w_topo) != len(w_all_nodes):
        errors.append(f"Wisdom combined DAG cycle detected: {sorted(w_all_nodes - set(w_topo))}")

    w_root_memo: dict[str, set[str]] = {}
    w_visiting: set[str] = set()

    def _w_get_roots(nid: str) -> set[str]:
        if nid in w_root_memo:
            return w_root_memo[nid]
        if nid in w_visiting:
            return set()
        if nid in root_chars:
            w_root_memo[nid] = {nid}
            return {nid}
        w_visiting.add(nid)
        acc: set[str] = set()
        for dep in w_combined_deps.get(nid, set()):
            acc |= _w_get_roots(dep)
        w_visiting.discard(nid)
        w_root_memo[nid] = acc
        return acc

    w_ancestors: dict[str, set[str]] = {}
    for entry in w_entries:
        ch = entry.get("char", "")
        mode = entry.get("aspect_mode", "")
        anchors = entry.get("lean_anchors", [])
        hooks = entry.get("mechanism_hooks", [])
        if mode == "MECH":
            anc = set().union(*(_w_get_roots(dep) for dep in w_expr_deps.get((ch, "def"), set())))
            w_ancestors[ch] = anc
            if "生" in anc:
                errors.append(f"Wisdom Firewall-2 violation: MECH '{ch}' inherits Normative root '生'")
            if not anchors:
                errors.append(f"Wisdom MECH '{ch}' missing lean_anchors")
            else:
                _check_anchor_spec(f"W:{ch}", "", anchors, lean_decl_map, errors, verified_mods, verified_anchors)
        elif mode == "ETH":
            anc = set().union(*(_w_get_roots(dep) for dep in w_expr_deps.get((ch, "def"), set())))
            w_ancestors[ch] = anc
            if "生" not in anc:
                errors.append(f"Wisdom Firewall-2 audit: ETH '{ch}' must inherit Normative root '生'")
            if anchors:
                errors.append(f"Wisdom Firewall-2 violation: ETH '{ch}' must have empty lean_anchors (got {anchors})")
            if not hooks:
                errors.append(f"Wisdom ETH '{ch}' missing mechanism_hooks")
            else:
                _check_anchor_spec(f"W:{ch}:hook", "", hooks, lean_decl_map, errors, verified_mods, verified_anchors)
        elif mode == "DUAL":
            m_anc = set().union(*(_w_get_roots(dep) for dep in w_expr_deps.get((ch, "mech"), set())))
            e_anc = set().union(*(_w_get_roots(dep) for dep in w_expr_deps.get((ch, "eth"), set())))
            w_ancestors[ch] = m_anc | e_anc
            if "生" in m_anc:
                errors.append(f"Wisdom Firewall-2 violation: DUAL '{ch}' mech_expr inherits Normative root '生'")
            if "生" not in e_anc:
                errors.append(f"Wisdom Firewall-2 audit: DUAL '{ch}' eth_expr must inherit Normative root '生'")
            if not anchors:
                errors.append(f"Wisdom DUAL '{ch}' missing lean_anchors")
            else:
                _check_anchor_spec(f"W:{ch}", "", anchors, lean_decl_map, errors, verified_mods, verified_anchors)
            if not hooks:
                errors.append(f"Wisdom DUAL '{ch}' missing mechanism_hooks")
            else:
                _check_anchor_spec(f"W:{ch}:hook", "", hooks, lean_decl_map, errors, verified_mods, verified_anchors)

    # Check 16: Firewall-2 Auto-Bifurcation Lean parity (daoli-l2/WisdomFirewallBifurcation.lean <-> results/wisdom/)
    wisdom_dir = repo_root / "theories" / "becoming" / "results" / "wisdom" / "wisdoms"
    if not wisdom_dir.is_dir() and repo_root != ROOT:
        wisdom_dir = ROOT / "theories" / "becoming" / "results" / "wisdom" / "wisdoms"
    wfb_theorems: list[str] = []
    if wisdom_dir.is_dir():
        for wp in sorted(wisdom_dir.glob("*.json")):
            try:
                wobj = json.loads(wp.read_text(encoding="utf-8"))
            except (OSError, ValueError):
                continue
            if not isinstance(wobj, dict):
                continue
            for field in ("awaited_lean_anchors", "lean_anchors"):
                for anc in wobj.get(field) or []:
                    if isinstance(anc, str) and anc.startswith("WisdomFirewallBifurcation."):
                        wfb_theorems.append(anc.split(".", 1)[1])
    if not wfb_theorems:
        errors.append("Missing wisdom_firewall_theorems in results/wisdom/wisdoms/")
    if len(set(wfb_theorems)) != len(wfb_theorems):
        errors.append("Duplicate names in wisdom_firewall_theorems")
    wfb_file = l2_dir / "WisdomFirewallBifurcation.lean"
    if not wfb_file.is_file():
        errors.append("Missing Lean file: daoli-l2/WisdomFirewallBifurcation.lean")
    else:
        wfb_txt = wfb_file.read_text(encoding="utf-8")
        for imp in IMPORT_RE.findall(wfb_txt):
            if imp.startswith(FORBIDDEN_CORE_IMPORTS):
                errors.append(f"WisdomFirewallBifurcation.lean forbidden periphery/Mathlib import: {imp}")
        wfb_code = re.sub(r"/-.*?-/", "", wfb_txt, flags=re.S)
        wfb_code = re.sub(r"--[^\n]*", "", wfb_code)
        if re.search(r"\bsorry\b", wfb_code):
            errors.append("WisdomFirewallBifurcation.lean contains 'sorry'")
        wfb_decls = set(THM_DECL_RE.findall(wfb_txt))
        wfb_axioms = set(PRINT_AXIOMS_RE.findall(wfb_txt))
        wfb_expected = set(wfb_theorems)
        if wfb_decls != wfb_expected:
            errors.append(
                f"wisdom_firewall_theorems != WisdomFirewallBifurcation.lean decls: "
                f"missing={sorted(wfb_expected - wfb_decls)}, extra={sorted(wfb_decls - wfb_expected)}"
            )
        if wfb_axioms != wfb_expected:
            errors.append(
                f"wisdom_firewall_theorems != #print axioms in WisdomFirewallBifurcation.lean: "
                f"missing={sorted(wfb_expected - wfb_axioms)}, extra={sorted(wfb_axioms - wfb_expected)}"
            )
        verified_mods.add("daoli-l2/WisdomFirewallBifurcation.lean")
        for thm_name in wfb_expected & wfb_decls:
            verified_anchors.add(("daoli-l2/WisdomFirewallBifurcation.lean", thm_name))

    # Check 17 & 18: Native Glyph x Math Kernel parity, ASCII mirrors, Firewall-2 lexical lock,
    # transitive zero-axiom core import audit, SHA-256 Lean elaboration/axiom receipt verification,
    # 0-OOV closed vocabulary check, and exact notation <-> @[app_unexpander] parity.
    native_bindings = data.get("native_kernel_bindings", [])
    if not native_bindings:
        errors.append("Missing native_kernel_bindings")
    native_files = {
        "daoli-l2/DaoliNativeKernel.lean": "zero",
        "daoli-l2/DaoliNativePeriphery.lean": "standard",
        "daoli-l2/DaoliNativeSynthesis.lean": "standard",
    }
    receipt_path = l2_dir / "daoli-native-verification.json"
    receipt_obj: dict = {}
    receipt_files: dict[str, dict] = {}
    if not receipt_path.is_file():
        errors.append("Missing SHA-256 Lean verification receipt: daoli-l2/daoli-native-verification.json")
    else:
        try:
            receipt_obj = json.loads(receipt_path.read_text(encoding="utf-8"))
            if receipt_obj.get("status") != "passed":
                errors.append(f"daoli-native-verification.json status != 'passed': {receipt_obj.get('status')!r}")
            receipt_files = receipt_obj.get("files", {})
        except Exception as exc:
            errors.append(f"Invalid daoli-native-verification.json: {exc}")

    strip_native_shared = _load_native_grammar_stripper(lean_base)
    native_parsed: dict[str, dict[str, object]] = {}
    native_unexpanders_total = 0
    native_abbrevs_total = 0
    native_rfl_checks = 0
    for rel_path, expected_file_ax in native_files.items():
        fp = lean_base / rel_path
        if not fp.is_file():
            errors.append(f"Missing Native Glyph×Math Lean file: {rel_path}")
            native_parsed[rel_path] = {
                "thms": set(),
                "mirrors": {},
                "axioms": set(),
                "abbrevs": set(),
                "unexpanders": set(),
            }
            continue
        raw_bytes = fp.read_bytes()
        txt = raw_bytes.decode("utf-8")
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()
        code_no_comments, _ = strip_native_shared(txt, strip_strings=False)
        code_no_str, lex_errs = strip_native_shared(txt, strip_strings=True)
        for le in lex_errs:
            errors.append(f"{rel_path} lexical restriction violation: {le}")

        # SHA-256 receipt parity (guarantees separate-input .olean audit, Lean.collectAxioms, pins, and exact counts)
        rec_entry = receipt_files.get(rel_path)
        if not rec_entry:
            errors.append(f"daoli-native-verification.json missing entry for {rel_path}")
        else:
            if rec_entry.get("sha256") != actual_sha:
                errors.append(
                    f"SHA-256 mismatch for {rel_path}: receipt={rec_entry.get('sha256')} != disk={actual_sha} "
                    f"(re-run daoli-l2/check_daoli_native.py --write-receipt)"
                )
            if (
                not rec_entry.get("type_pins_verified")
                or not rec_entry.get("warning_as_error")
                or not rec_entry.get("env_audit_passed")
                or not rec_entry.get("kernel_collect_axioms")
                or not rec_entry.get("separate_input_olean_audit")
                or not rec_entry.get("authored_defs_closed")
            ):
                errors.append(
                    f"Receipt for {rel_path} missing type_pins_verified / warning_as_error / env_audit_passed / "
                    f"kernel_collect_axioms / separate_input_olean_audit / authored_defs_closed"
                )
            if rec_entry.get("expected_axiom_profile") != expected_file_ax:
                errors.append(
                    f"Receipt axiom profile mismatch for {rel_path}: {rec_entry.get('expected_axiom_profile')!r}"
                )

        if expected_file_ax == "zero":
            check_transitive_core_imports(lean_base, code_no_str, rel_path, errors)
            native_rfl_checks = len(re.findall(r"^[ \t]*example\s*:.*:=\s*rfl\s*$", code_no_str, re.MULTILINE))
            if native_rfl_checks < 5:
                errors.append(f"{rel_path} expected >= 5 definitional rfl self-checks, found {native_rfl_checks}")

        bad_tok = FORBIDDEN_NATIVE_TOKENS_RE.search(code_no_str)
        if bad_tok:
            errors.append(f"{rel_path} contains forbidden token '{bad_tok.group(0)}'")

        # Scan comment-stripped code only (prevents commented-out mirrors/unexpanders/axioms from passing)
        thms = set(NATIVE_CJK_THM_RE.findall(code_no_str))
        any_decl_names = set(NATIVE_ANY_DECL_NAME_RE.findall(code_no_str))
        abbrevs = set(NATIVE_CJK_ABBREV_RE.findall(code_no_str))
        unexpanders = set(NATIVE_UNEXPANDER_RE.findall(code_no_comments))
        notation_targets = set(NATIVE_NOTATION_TARGET_RE.findall(code_no_comments))
        axioms_printed = set(NATIVE_PRINT_AXIOMS_RE.findall(code_no_str))
        mirrors_raw = NATIVE_MIRROR_RE.findall(code_no_str)
        mirror_by_thm: dict[str, str] = {}
        seen_ascii: set[str] = set()
        for ascii_name, cjk_thm in mirrors_raw:
            if ascii_name in seen_ascii:
                errors.append(f"{rel_path} duplicate ASCII mirror '{ascii_name}'")
            seen_ascii.add(ascii_name)
            if cjk_thm in mirror_by_thm:
                errors.append(
                    f"{rel_path} extra/duplicate ASCII mirror for theorem «{cjk_thm}»: "
                    f"'{mirror_by_thm[cjk_thm]}' and '{ascii_name}'"
                )
            else:
                mirror_by_thm[cjk_thm] = ascii_name
        extra_mirror_targets = sorted(set(mirror_by_thm.keys()) - thms)
        if extra_mirror_targets:
            errors.append(f"{rel_path} ASCII mirror references unknown theorem(s): {extra_mirror_targets}")
        en_blocks = NATIVE_EN_NS_BLOCK_RE.findall(code_no_str)
        if not en_blocks:
            errors.append(f"{rel_path} missing Daoli.EN.* mirror namespace block")
        en_ns_decls: set[str] = set()
        for blk in en_blocks:
            en_ns_decls.update(NATIVE_ANY_DECL_NAME_RE.findall(blk))
        extra_en_decls = sorted(en_ns_decls - seen_ascii)
        if extra_en_decls:
            errors.append(f"{rel_path} extra/unmapped declaration(s) inside Daoli.EN.*: {extra_en_decls}")
        native_unexpanders_total += len(unexpanders)
        native_abbrevs_total += len(abbrevs)
        if rec_entry:
            pinned_set = set(rec_entry.get("pinned_abbrev_names", []))
            if abbrevs != pinned_set or rec_entry.get("abbrevs_pinned") != len(pinned_set):
                errors.append(
                    f"Receipt pinned_abbrev_names mismatch for {rel_path}: "
                    f"extra_unpinned={sorted(abbrevs - pinned_set)}, missing={sorted(pinned_set - abbrevs)}"
                )
            if rec_entry.get("theorem_count") != len(thms):
                errors.append(
                    f"Receipt theorem_count mismatch for {rel_path}: "
                    f"receipt={rec_entry.get('theorem_count')} != source={len(thms)}"
                )
            if rec_entry.get("mirrors_verified") != len(thms):
                errors.append(
                    f"Receipt mirrors_verified mismatch for {rel_path}: "
                    f"receipt={rec_entry.get('mirrors_verified')} != source={len(thms)}"
                )
            if rec_entry.get("unexpanders_roundtripped") != len(unexpanders):
                errors.append(
                    f"Receipt unexpanders_roundtripped mismatch for {rel_path}: "
                    f"receipt={rec_entry.get('unexpanders_roundtripped')} != source={len(unexpanders)}"
                )
            exp_pins = EXPECTED_THEOREMS_TYPE_PINNED[rel_path]
            if rec_entry.get("theorems_type_pinned") != exp_pins:
                errors.append(
                    f"Receipt theorems_type_pinned mismatch for {rel_path}: "
                    f"receipt={rec_entry.get('theorems_type_pinned')} != expected={exp_pins}"
                )
            exp_decls = EXPECTED_ENV_DECLS_AUDITED[rel_path]
            if rec_entry.get("env_decls_audited") != exp_decls:
                errors.append(
                    f"Receipt env_decls_audited mismatch for {rel_path}: "
                    f"receipt={rec_entry.get('env_decls_audited')} != expected={exp_decls}"
                )

        # Firewall-2 lexical lock + 0-OOV check across ALL authored declarations (incl. qualified/private/def/axiom)
        for decl_name in sorted(any_decl_names):
            s3_hits = sorted(set(decl_name) & STRATUM3_GLYPHS)
            if s3_hits:
                errors.append(
                    f"Native Firewall-2 lexical violation: declaration '{decl_name}' in {rel_path} uses Normative {s3_hits}"
                )
            oov = sorted(c for c in decl_name if is_cjk(c) and c not in valid_vocab)
            if oov:
                errors.append(
                    f"Native 0-OOV violation: declaration '{decl_name}' in {rel_path} has OOV chars {oov}"
                )
        for not_hdr in NATIVE_NOTATION_STR_RE.findall(code_no_comments):
            s3_not = sorted(set(not_hdr) & STRATUM3_GLYPHS)
            if s3_not:
                errors.append(
                    f"Native Firewall-2 lexical violation: notation in {rel_path} uses Normative {s3_not}"
                )
        # Exact notation <-> @[app_unexpander] bijection: every scoped notation macro must have an unexpander
        dangling_unexp = sorted(unexpanders - abbrevs)
        if dangling_unexp:
            errors.append(f"{rel_path} @[app_unexpander] references undeclared abbrev(s): {dangling_unexp}")
        missing_unexp = sorted(notation_targets - unexpanders)
        if missing_unexp:
            errors.append(f"{rel_path} scoped notation missing @[app_unexpander] for: {missing_unexp}")
        if not unexpanders:
            errors.append(f"{rel_path} missing @[app_unexpander] pretty-printers")

        native_parsed[rel_path] = {
            "thms": thms,
            "mirrors": mirror_by_thm,
            "axioms": axioms_printed,
            "abbrevs": abbrevs,
            "unexpanders": unexpanders,
            "receipt_axioms": (rec_entry or {}).get("axioms", {}),
        }
        verified_mods.add(rel_path)

    seen_native_thms: dict[str, set[str]] = {k: set() for k in native_files}
    seen_native_ascii: set[str] = set()
    native_kind_counts: Counter[str] = Counter()
    native_slot_thms: dict[str, set[str]] = defaultdict(set)
    for b in native_bindings:
        thm = b.get("theorem", "")
        ascii_m = b.get("ascii_mirror", "")
        sf = b.get("split_file", "")
        exp_ax = b.get("expected_axioms", "")
        kind = b.get("kind", "")
        slot = b.get("rosetta_slot", "")
        if not thm or not all(is_cjk(c) for c in thm):
            errors.append(f"native_kernel_binding non-CJK theorem name: {thm!r}")
        s3_hits = sorted(set(thm) & STRATUM3_GLYPHS)
        if s3_hits:
            errors.append(f"Native Firewall-2 lexical violation: binding '{thm}' uses Normative {s3_hits}")
        oov = sorted(c for c in thm if c not in valid_vocab)
        if oov:
            errors.append(f"Native 0-OOV violation: binding '{thm}' has OOV chars {oov}")
        if not ascii_m or ascii_m in seen_native_ascii:
            errors.append(f"native_kernel_binding invalid/duplicate ascii_mirror {ascii_m!r} for '{thm}'")
        seen_native_ascii.add(ascii_m)
        if kind not in VALID_NATIVE_KINDS:
            errors.append(f"native_kernel_binding '{thm}' invalid kind={kind!r}")
        native_kind_counts[kind] += 1
        if slot not in VALID_ROSETTA_SLOTS or slot == "S3":
            errors.append(f"native_kernel_binding '{thm}' invalid mechanistic rosetta_slot={slot!r}")
        else:
            native_slot_thms[slot].add(thm)
        if not b.get("signature_preview", "").strip():
            errors.append(f"native_kernel_binding '{thm}' missing signature_preview")
        if sf not in native_files:
            errors.append(f"native_kernel_binding '{thm}' invalid split_file={sf!r}")
            continue
        if exp_ax != native_files[sf]:
            errors.append(
                f"native_kernel_binding '{thm}' in {sf} must expect expected_axioms={native_files[sf]!r} (got {exp_ax!r})"
            )
        if thm in seen_native_thms[sf]:
            errors.append(f"Duplicate native_kernel_binding '{thm}' in {sf}")
        seen_native_thms[sf].add(thm)
        parsed = native_parsed[sf]
        if thm not in parsed["thms"]:
            errors.append(f"native_kernel_binding '{thm}' missing theorem «{thm}» in {sf}")
        else:
            verified_anchors.add((sf, f"«{thm}»"))
        actual_mirror = parsed["mirrors"].get(thm)
        if actual_mirror != ascii_m:
            errors.append(
                f"native_kernel_binding '{thm}' ascii_mirror mismatch in {sf}: expected '{ascii_m}', got {actual_mirror!r}"
            )
        if thm not in parsed["axioms"]:
            errors.append(f"native_kernel_binding '{thm}' missing #print axioms in {sf}")
        rec_ax_map = parsed.get("receipt_axioms", {})
        if thm not in rec_ax_map:
            errors.append(f"native_kernel_binding '{thm}' missing from Lean receipt axioms in {sf}")
        else:
            actual_axs = rec_ax_map[thm]
            if exp_ax == "zero" and actual_axs != []:
                errors.append(f"Lean receipt axiom violation for '{thm}': expected [], got {actual_axs}")
            elif exp_ax == "standard" and not set(actual_axs).issubset(STANDARD_LEAN_AXIOMS):
                errors.append(f"Lean receipt non-standard axiom violation for '{thm}': {actual_axs}")

    for rel_path in native_files:
        parsed_thms = native_parsed[rel_path]["thms"]
        bound_thms = seen_native_thms[rel_path]
        if parsed_thms != bound_thms:
            errors.append(
                f"native_kernel_bindings != {rel_path} theorems: "
                f"missing={sorted(parsed_thms - bound_thms)}, extra={sorted(bound_thms - parsed_thms)}"
            )
    if receipt_obj:
        if receipt_obj.get("total_theorems") != len(native_bindings):
            errors.append(
                f"Receipt total_theorems={receipt_obj.get('total_theorems')} != {len(native_bindings)}"
            )
        if receipt_obj.get("total_abbrevs_pinned") != native_abbrevs_total:
            errors.append(
                f"Receipt total_abbrevs_pinned={receipt_obj.get('total_abbrevs_pinned')} != {native_abbrevs_total}"
            )
        if receipt_obj.get("total_theorems_type_pinned") != sum(EXPECTED_THEOREMS_TYPE_PINNED.values()):
            errors.append(
                f"Receipt total_theorems_type_pinned={receipt_obj.get('total_theorems_type_pinned')} "
                f"!= {sum(EXPECTED_THEOREMS_TYPE_PINNED.values())}"
            )
        if receipt_obj.get("total_unexpanders_roundtripped") != native_unexpanders_total:
            errors.append(
                f"Receipt total_unexpanders_roundtripped={receipt_obj.get('total_unexpanders_roundtripped')} "
                f"!= {native_unexpanders_total}"
            )

    # Check 19: Complete 12/12 DAOLI-ROSETTA (K1-K12 + F1 + F2) full-spine slot & anchor pinning
    covered_native_slots = {b.get("rosetta_slot", "") for b in native_bindings}
    missing_native_slots = sorted(REQUIRED_NATIVE_ROSETTA_SLOTS - covered_native_slots)
    if missing_native_slots:
        errors.append(
            f"Native Rosetta full-spine gap (Check 19): missing slots {missing_native_slots}"
        )
    for req_slot, req_anchors in REQUIRED_SLOT_ANCHORS.items():
        present = native_slot_thms.get(req_slot, set())
        missing_anc = [a for a in req_anchors if a not in present]
        if missing_anc:
            errors.append(
                f"Native Rosetta slot-anchor pin mismatch (Check 19) for {req_slot}: missing {missing_anc}"
            )

    # Check 20: P0-1 FW2 Dual-Position Guardrails & Normative Modals Isolation
    fw2_guard = data.get("fw2_dual_guard")
    fw2_entries: list[dict] = []
    if not isinstance(fw2_guard, dict):
        errors.append("Missing or invalid 'fw2_dual_guard' object")
    else:
        if fw2_guard.get("normative_modals_fw2") != EXPECTED_NORMATIVE_MODALS_FW2:
            errors.append(
                f"fw2_dual_guard.normative_modals_fw2 mismatch: {fw2_guard.get('normative_modals_fw2')!r}"
            )
        dang_split = fw2_guard.get("dang_three_way_split", {})
        if (
            dang_split.get("iff", {}).get("replacement") != "即"
            or dang_split.get("now", {}).get("replacement") != "今"
            or dang_split.get("deontic_O", {}).get("replacement") != "应"
        ):
            errors.append("fw2_dual_guard.dang_three_way_split must split 当 -> 即(↔) / 今(now) / 应(FW2 O)")
        fw2_entries = fw2_guard.get("entries", [])
        seen_fw2: set[str] = set()
        for row in fw2_entries:
            ch = row.get("char", "")
            if ch in seen_fw2:
                errors.append(f"Duplicate char in fw2_dual_guard: {ch!r}")
            seen_fw2.add(ch)
            for req_f in ("slot_id", "s1_role", "s3_role", "disambiguation_rule"):
                if not str(row.get(req_f, "")).strip():
                    errors.append(f"fw2_dual_guard '{ch}' missing {req_f}")
        if seen_fw2 != EXPECTED_FW2_DUAL_GLYPHS:
            errors.append(
                f"fw2_dual_guard glyph coverage mismatch: missing={sorted(EXPECTED_FW2_DUAL_GLYPHS - seen_fw2)}, "
                f"extra={sorted(seen_fw2 - EXPECTED_FW2_DUAL_GLYPHS)}"
            )

    norm_fw2_set = set(strata["normative_modals_fw2"])
    for d in derived:
        hits = sorted(norm_fw2_set & set(d.get("def_expr", "")))
        if hits:
            errors.append(f"FW2 isolation violation: Stratum-1 derived '{d['char']}' uses normative_modals_fw2 {hits}")
    for cl in treatise_clauses:
        if not cl["module"].startswith("Normative"):
            hits = sorted(norm_fw2_set & set(cl.get("l1_zh", "")))
            if hits:
                errors.append(f"FW2 isolation violation: Treatise {cl['id']} uses normative_modals_fw2 {hits}")
    for nb in native_bindings:
        hits = sorted(norm_fw2_set & set(nb.get("theorem", "")))
        if hits:
            errors.append(f"FW2 isolation violation: Native theorem '{nb['theorem']}' uses normative_modals_fw2 {hits}")
    for w in w_entries:
        mode = w.get("aspect_mode", "")
        if mode == "MECH":
            hits = sorted(norm_fw2_set & set(w.get("def_expr") or ""))
            if hits:
                errors.append(f"FW2 isolation violation: CWM MECH '{w['char']}' uses normative_modals_fw2 {hits}")
        elif mode == "DUAL":
            hits = sorted(norm_fw2_set & set(w.get("mech_expr") or ""))
            if hits:
                errors.append(f"FW2 isolation violation: CWM DUAL '{w['char']}' mech_expr uses normative_modals_fw2 {hits}")

    # Check 21: P0-2 Three-Tier Boundary Law
    ttbl = data.get("three_tier_boundary_law")
    tier_c_total = 0
    if not isinstance(ttbl, dict):
        errors.append("Missing or invalid 'three_tier_boundary_law' object")
    else:
        ta = ttbl.get("tier_a_structural_operators", {})
        tb = ttbl.get("tier_b_universal_process", {})
        tc = ttbl.get("tier_c_domain_axiom_roots", {})
        if tb.get("b0_irreducible") != EXPECTED_B0_IRREDUCIBLE:
            errors.append(
                f"three_tier_boundary_law.tier_b_universal_process.b0_irreducible mismatch: "
                f"expected {EXPECTED_B0_IRREDUCIBLE!r}, got {tb.get('b0_irreducible')!r}"
            )
        b1_duals = tb.get("b1_process_duals", "")
        if not b1_duals:
            errors.append("three_tier_boundary_law missing b1_process_duals")
        elif len(set(b1_duals)) != len(b1_duals) or len(b1_duals) != 41:
            errors.append(
                f"three_tier_boundary_law.b1_process_duals must have 41 unique chars, got len={len(b1_duals)} uniq={len(set(b1_duals))}"
            )
        cwm_xref = tb.get("cwm_cross_reference", {}).get("chars", "")
        if not set("化定进虚取舍观").issubset(set(cwm_xref)):
            errors.append("three_tier_boundary_law cwm_cross_reference missing required CWM process chars")
        if set(cwm_xref) & substrate_set:
            errors.append(
                f"Collision: CWM process chars {sorted(set(cwm_xref) & substrate_set)} leaked into lexical_substrate"
            )
        tc_groups = tc.get("groups", {})
        tier_c_set: set[str] = set()
        for gname, exp_tup in EXPECTED_TIER_C_GROUPS.items():
            actual = tuple(tc_groups.get(gname, ()))
            if actual != exp_tup:
                errors.append(f"three_tier_boundary_law Tier C group {gname} mismatch: {actual!r} != {exp_tup!r}")
            overlap_tc = tier_c_set & set(actual)
            if overlap_tc:
                errors.append(f"Duplicate root across Tier C groups: {sorted(overlap_tc)}")
            tier_c_set |= set(actual)
        tier_c_total = len(tier_c_set)
        tier_ab_roots = set(ta.get("tier_ab_roots_in_legacy_30", []))
        if tier_ab_roots & tier_c_set:
            errors.append(f"Overlap Tier A/B roots and Tier C roots: {sorted(tier_ab_roots & tier_c_set)}")
        if (tier_ab_roots | tier_c_set) != root_chars:
            errors.append(
                f"Three-tier root partition != 30 roots: missing={sorted(root_chars - (tier_ab_roots | tier_c_set))}, "
                f"extra={sorted((tier_ab_roots | tier_c_set) - root_chars)}"
            )
        # Strict Tier B0/B1 -> Tier C acyclicity & 0 overloaded '更' in derived[].def_expr
        tier_b_strict = (set(EXPECTED_B0_IRREDUCIBLE) | set(b1_duals)) - {"利", "损", "借"}
        for d in derived:
            ch = d["char"]
            de = d.get("def_expr", "")
            if "更" in de:
                errors.append(f"Overloaded '更' still in derived '{ch}' def_expr: {de!r}")
            if ch in tier_b_strict:
                up_hits = sorted(set(de) & tier_c_set)
                if up_hits:
                    errors.append(f"Tier B -> Tier C upward leak in derived '{ch}': {up_hits} in {de!r}")

    # Check 22: P0-2 Domain-Hijack Registry (8+1) & CWM Homograph Contamination Audit
    hijack_reg = data.get("domain_hijack_registry")
    hijack_entries: list[dict] = []
    if not isinstance(hijack_reg, dict):
        errors.append("Missing or invalid 'domain_hijack_registry' object")
    else:
        hijack_entries = hijack_reg.get("entries", [])
        seen_hijack: dict[str, str] = {}
        for row in hijack_entries:
            hg = row.get("hijacked_glyph", "")
            alias = row.get("canonical_domain_alias", "")
            if hg in seen_hijack:
                errors.append(f"Duplicate hijacked_glyph in domain_hijack_registry: {hg!r}")
            seen_hijack[hg] = alias
            if hg not in derived_map:
                errors.append(f"domain_hijack_registry '{hg}' missing from derived")
            if not alias or len(alias) < 2:
                errors.append(f"domain_hijack_registry '{hg}' invalid canonical_domain_alias={alias!r}")
        if seen_hijack != EXPECTED_HIJACK_ALIASES:
            errors.append(
                f"domain_hijack_registry aliases mismatch: expected {EXPECTED_HIJACK_ALIASES!r}, got {seen_hijack!r}"
            )
    for w in w_entries:
        ch = w.get("char", "")
        if ch in CWM_NO_QUANTUM_YI_CHARS:
            for fld in ("def_expr", "mech_expr", "eth_expr"):
                if "易" in (w.get(fld) or ""):
                    errors.append(f"CWM homograph contamination: '{ch}' ({fld}) still references quantum '易'")
        if ch == "盈":
            d_txt = w.get("def_expr") or ""
            if "折" in d_txt or "退" in d_txt:
                errors.append(f"CWM homograph contamination: '盈' still references '折'/'退': {d_txt!r}")

    # Check 23: P1-2 Classical Reductions (A-grade consensus >= 35 & B-grade disputed with counterexample_watch)
    cred = data.get("classical_reductions")
    a_grade_list: list[dict] = []
    b_grade_list: list[dict] = []
    if not isinstance(cred, dict):
        errors.append("Missing or invalid 'classical_reductions' object")
    else:
        a_grade_list = cred.get("a_grade_consensus", [])
        b_grade_list = cred.get("b_grade_disputed", [])
        if len(a_grade_list) < 35:
            errors.append(f"classical_reductions.a_grade_consensus count {len(a_grade_list)} < 35")
        a_sources: set[str] = set()
        for row in a_grade_list:
            src = row.get("source", "")
            tgt = row.get("target", "")
            if not src or not tgt or row.get("grade") != "A" or not row.get("category"):
                errors.append(f"Invalid A-grade classical_reductions row: {row!r}")
            if src in a_sources:
                errors.append(f"Duplicate A-grade reduction source: {src!r}")
            a_sources.add(src)
        missing_a_req = [s for s in REQUIRED_A_GRADE_REDUCTION_SOURCES if s not in a_sources]
        if missing_a_req:
            errors.append(f"Missing required A-grade reduction sources: {missing_a_req}")

        b_pairs: set[tuple[str, str]] = set()
        b_sources: set[str] = set()
        for row in b_grade_list:
            src = row.get("source", "")
            tgt = row.get("target", "")
            if not src or not tgt or row.get("grade") != "B" or not str(row.get("counterexample_watch", "")).strip():
                errors.append(f"Invalid B-grade classical_reductions row (must set counterexample_watch): {row!r}")
            if src in b_sources:
                errors.append(f"Duplicate B-grade reduction source: {src!r}")
            b_sources.add(src)
            b_pairs.add((src, tgt))
        missing_b_req = sorted(REQUIRED_B_GRADE_REDUCTION_PAIRS - b_pairs)
        if missing_b_req:
            errors.append(f"Missing required B-grade disputed hypotheses: {missing_b_req}")
        if a_sources & b_sources:
            errors.append(f"Overlap between A-grade and B-grade reduction sources: {sorted(a_sources & b_sources)}")

    # Check 24: Grammar & wire schema contract (PP7)
    try:
        issues = check_grammar_contract(data, repo_root / RUNTIME / "guarded_alignment")
    except (OSError, KeyError, TypeError, ValueError, ImportError, AttributeError) as exc:
        issues = [str(exc)]
    errors.extend(f"Check 24: {issue}" for issue in issues)

    used_corpus_chars: set[str] = set()
    for d in derived:
        used_corpus_chars.update(d.get("def_expr", ""))
    for gname in ("benchmark_50", "alignment_holdout_18", "periphery_20"):
        for th in thm_groups.get(gname, []):
            used_corpus_chars.update(th.get("zh", ""))
    for cl in treatise_clauses:
        used_corpus_chars.update(cl.get("l1_zh", ""))
    for rw in redups:
        used_corpus_chars.update(rw.get("word", ""))
    for cw in struct_cmps:
        used_corpus_chars.update(cw.get("word", ""))
    for w in w_entries:
        for fld in ("def_expr", "mech_expr", "eth_expr"):
            used_corpus_chars.update(w.get(fld) or "")
    for nb in native_bindings:
        used_corpus_chars.update(nb.get("theorem", ""))
    substrate_unobserved = sorted(substrate_set - used_corpus_chars)

    substrate_v25_total = sum(len(strata[k]) for k in LEGACY_V25_SUBSTRATE_KEYS)
    substrate_v26_expansion = sum(len(strata[k]) for k in V26_EXPANSION_SUBSTRATE_KEYS)
    metrics = {
        "pure_grammar": len(strata["pure_grammar"]),
        "logic_combinators": len(strata["logic_combinators"]),
        "order_polarity": len(strata["order_polarity"]),
        "finite_numerals": len(strata["finite_numerals"]),
        "unmapped_yet": len(strata["unmapped_yet"]),
        "finite_numerals_extended": len(strata["finite_numerals_extended"]),
        "normative_modals_fw2": len(strata["normative_modals_fw2"]),
        "deixis_and_analogical": len(strata["deixis_and_analogical"]),
        "inquiry_and_metalang": len(strata["inquiry_and_metalang"]),
        "causal_and_choice_verbs": len(strata["causal_and_choice_verbs"]),
        "aspect_and_degree_operators": len(strata["aspect_and_degree_operators"]),
        "formal_science_operators": len(strata["formal_science_operators"]),
        "substrate_v25_total": substrate_v25_total,
        "substrate_v26_expansion": substrate_v26_expansion,
        "substrate_unobserved": substrate_unobserved,
        "substrate_total": len(substrate_set),
        "fw2_dual_guard_count": len(fw2_entries),
        "tier_c_roots_count": tier_c_total,
        "hijack_registry_count": len(hijack_entries),
        "reductions_a_count": len(a_grade_list),
        "reductions_b_count": len(b_grade_list),
        "glue": len(strata["pure_grammar"]),
        "roots": len(roots),
        "derived": len(derived),
        "total_formal": len(all_formal),
        "closed_vocab": len(valid_vocab),
        "max_depth": max(depth.values()) if depth else 0,
        "depth_dist": {d: sum(1 for dp in depth.values() if dp == d) for d in sorted(set(depth.values()))},
        "verified_mods": len(verified_mods),
        "verified_anchors": len(verified_anchors),
        "thm_total": sum(thm_counts.values()),
        "pillars_total": len(data["canonical_pillars"]),
        "treatise_clauses": len(treatise_clauses),
        "treatise_cjk": sum(treatise_counts.values()),
        "treatise_formal_used": len(treatise_used_formal),
        "treatise_roots_used": len(treatise_used_roots),
        "treatise_glue_used": len(set(treatise_counts) & set(strata["pure_grammar"])),
        "treatise_substrate_used": len(set(treatise_counts) & substrate_set),
        "treatise_mods": len(treatise_mods),
        "treatise_anchors": len(treatise_anchors),
        "treatise_stratum3": stratum3_clauses,
        "role_counts": {r: role_counts[r] for r in ("invariant", "projection", "construction", "orientation")},
        "reduplicatives_count": len(redups),
        "structural_compounds_count": len(struct_cmps),
        "legacy_bridge_count": len(bridge),
        "sa_rows": len(sa_matrix),
        "l2_bindings": len(l2_bindings),
        "l2_core_thms": len(core_thms),
        "l2_periph_thms": len(periph_thms),
        "wisdom_total": len(w_entries),
        "wisdom_new": w_counts["status:NEW"],
        "wisdom_core_direct": w_counts["status:CORE_DIRECT"],
        "wisdom_homograph_split": w_counts["status:HOMOGRAPH_SPLIT"],
        "wisdom_tier_b_promoted": w_counts["status:TIER_B_PROMOTED"],
        "wisdom_mech": w_counts["mode:MECH"],
        "wisdom_eth": w_counts["mode:ETH"],
        "wisdom_dual": w_counts["mode:DUAL"],
        "wisdom_proved_repo": w_counts["proof:PROVED_REPO"],
        "wisdom_proved_new": w_counts["proof:PROVED_NEW"],
        "wisdom_fw2": w_counts["proof:FIREWALL_2_ORIENTED"],
        "wisdom_candidates": w_counts["proof:FUTURE_LEAN_CANDIDATE"],
        "wisdom_max_depth": max(w_depth.values()) if w_depth else 0,
        "wisdom_firewall_theorems": len(wfb_theorems),
        "native_core_thms": len(seen_native_thms["daoli-l2/DaoliNativeKernel.lean"]),
        "native_periph_thms": len(seen_native_thms["daoli-l2/DaoliNativePeriphery.lean"]),
        "native_synth_thms": len(seen_native_thms["daoli-l2/DaoliNativeSynthesis.lean"]),
        "native_total_thms": len(native_bindings),
        "native_proof_count": native_kind_counts["native_proof"],
        "native_join_count": native_kind_counts["native_join"],
        "native_bridge_count": native_kind_counts["backend_bridge"],
        "native_unexpanders": native_unexpanders_total,
        "native_abbrevs": native_abbrevs_total,
        "native_rfl_checks": native_rfl_checks,
        "native_rosetta_slots": len(covered_native_slots & REQUIRED_NATIVE_ROSETTA_SLOTS),
    }
    computed = {
        "deps": deps,
        "rev_deps": rev_deps,
        "depth": depth,
        "descendants": descendants,
        "role_map": role_map,
        "sa_by_clause": dict(sa_by_clause),
        "l2_by_clause": dict(l2_by_clause),
        "wisdom_depth": w_depth,
        "wisdom_ancestors": w_ancestors,
        "wfb_theorems": wfb_theorems,
        "substrate_unobserved": substrate_unobserved,
    }
    return errors, metrics, computed


def render_atlas(data: dict, metrics: dict, computed: dict) -> str:
    deps = computed["deps"]
    rev = computed["rev_deps"]
    depth = computed["depth"]
    desc = computed["descendants"]
    max_d = metrics["max_depth"]

    lines = [
        "# 道理 / 智慧形式汉字：全图无环释字总谱（Full-Picture Glyph Atlas）",
        "",
        "[English README](../../../README.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [Formal Kernel](../KERNEL.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [原生字数内核](DAOLI-NATIVE-KERNEL.zh.md) · [L2 Lossless Spec](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [《道理经》三层对照总典](DAOLI-JING-TRILAYER.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [古典智慧正交总谱](DAOLI-WISDOM-LEXICON.zh.md)",
        "",
        f"> **Scope / 定位声明**：本页由 [`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) 根据权威数据源 [`results/data/daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)（`schema_version: {data.get('schema_version')}`）自动生成（请勿手改）。它在 **L1 极简汉字密文层** 与 **L3 Lean 4 形式化内核** 之间建立无环依赖拓扑：`{metrics['roots']}` 个 Tier-0 核心极核 → `{metrics['derived']}` 个递归衍生字 = **`{metrics['total_formal']}` 形式字**（配 `{metrics['substrate_total']}` 非领域词汇基底 = v2.5 `{metrics['substrate_v25_total']}` 基核 + v2.6 `{metrics['substrate_v26_expansion']}` 零碰撞正交扩展，含 `{metrics['normative_modals_fw2']}` 隔离 `FW2` 模态与 `{metrics['unmapped_yet']}` 依然未知 `如` = **`{metrics['closed_vocab']}` 闭集**），配套 **`{metrics['fw2_dual_guard_count']}`** 跨 FW2 双面字护栏、**三层边界律**（`Tier A 虚 / Tier B 动 化反成坏体用立 / Tier C {metrics['tier_c_roots_count']} 纯域根`）、**`{metrics['hijack_registry_count']}`** 领域劫持别名表、以及 **`{metrics['reductions_a_count']}` A 级 + `{metrics['reductions_b_count']}` B 级古典归约方程**，并通过 [`DAOLI-NATIVE-KERNEL.zh.md`](DAOLI-NATIVE-KERNEL.zh.md) 提供完整 `12/12` Rosetta 槽位的原生 `字 × 数学` Lean 4 脊梁（`{metrics['native_core_thms']}` 条 `0`-axiom + `{metrics['native_periph_thms']}` 条操作算核 + `{metrics['native_synth_thms']}` 条构造综合 = `{metrics['native_total_thms']}` 条，配 `1:1` ASCII 镜像与 `{metrics['native_unexpanders']}` 个 `@[app_unexpander]`），向 [`DAOLI-WISDOM-LEXICON.zh.md`](DAOLI-WISDOM-LEXICON.zh.md) 延展出 **`{metrics['wisdom_total']}` 个古典智慧正交字坐标**（`Δ|ROOTS|=0`），全面映射 [`CANONICAL-MAP.md`](../topics/CANONICAL-MAP.md) 的 **`{metrics['pillars_total']}` 大理论支柱**与 **`{metrics['thm_total']}` 条跨层标志性定理**，同时严守 **不推一 · 验**（`PremiseRecognition`）与 **不推二 · 独**（`EvaluativeIndependence`，规范立向 `向〔生〕` 刻意零动力学锚点）。",
        "",
        "## 一、24 重自动化校验 Scorecard",
        "",
        "| 校验项目 | 实测指标 | 约束要求 | 状态 |",
        "| :--- | :--- | :--- | :---: |",
        f"| 1. 分层词汇基底与纯语法极限 | v2.5 `{metrics['substrate_v25_total']}`（`{metrics['pure_grammar']}` 纯语法 + `{metrics['logic_combinators']}` 逻辑 + `{metrics['order_polarity']}` 序阶 + `{metrics['finite_numerals']}` 数词 + `{metrics['unmapped_yet']}` 依然未知）+ v2.6 `{metrics['substrate_v26_expansion']}` = **`{metrics['substrate_total']}`** 字 | 纯语法 `≤ 20`、12 子桶两两互斥、零实词/禁用字碰撞、不假设死字（`如` 保留于 `unmapped_yet`） | PASS |",
        f"| 2. 核心极核极限收敛 | **`{metrics['roots']}`** 原子基字（`40 → 30` 再压；全图 `Δ\\|ROOTS\\| = 0`） | 无环真极小生成基 | PASS |",
        f"| 3. 全图形式字闭集 | `{metrics['roots']}` 极核 + `{metrics['derived']}` 衍生 = **`{metrics['total_formal']}`** 形式字（闭集 **`{metrics['closed_vocab']}`** 字） | 单字唯一、零借音昵称 | PASS |",
        f"| 4. 递归定义 `0 OOV` | `{metrics['derived']}/{metrics['derived']}` 定义式零未定义字 | 严格落于下层形式字与非领域词汇基底 | PASS |",
        f"| 5. Kahn DAG 无环性 | `0` 环路，拓扑深 `0..{max_d}`（`{metrics['depth_dist']}`） | 严格偏序展开 | PASS |",
        f"| 6. 极核全活跃 + 不推二（独） | `{metrics['roots']}/{metrics['roots']}` 极核后代 `> 0`；规范立向 `向〔生〕` (`生/计/愿`) 锚点为 `[]` | 零悬空基字；断绝是→应当偷渡 | PASS |",
        f"| 7. 实仓 Lean 4 全检 | **`{metrics['verified_mods']}`** 模块 / **`{metrics['verified_anchors']}`** 实名声明 100% 命中 | 直接扫描现仓 `.lean` 源码 | PASS |",
        f"| 8. 定理 + 支柱 + 《道理经》 | **`{metrics['thm_total']}/{metrics['thm_total']}`** 定理、`{metrics['pillars_total']}/{metrics['pillars_total']}` 支柱、`{metrics['treatise_clauses']}/{metrics['treatise_clauses']}` 经文全 `0 OOV` | 全图结构拓扑贯通 | PASS |",
        f"| 9. 四重操作角色分类 | `Invariant={metrics['role_counts']['invariant']}` · `Projection={metrics['role_counts']['projection']}` · `Construction={metrics['role_counts']['construction']}` · `Orientation={metrics['role_counts']['orientation']}` | 严格区分不变纹理、切面、解法与立向 | PASS |",
        f"| 10. 叠词/复合词代数层 | `AA` 叠词 **`{metrics['reduplicatives_count']}`** 项 · `AB` 复合词 **`{metrics['structural_compounds_count']}`** 项（`0 OOV`） | `Δ\\|GLYPHS\\|=0` 合词不造新字 | PASS |",
        f"| 11. 反同形双关跨层警报 | `0` 条 `invariant` 引用 `orientation` 或浅层引用 `projection/construction` | 机器拦截顺手借字漂移 | PASS |",
        f"| 12. 旧 `Grammar.lean` 桥接 | **`{metrics['legacy_bridge_count']}`** 条历史标识实名验真与字位让渡明示 | 防旧力学 `«生»` 击穿 Firewall 2 | PASS |",
        f"| 13. 6 维当下态势矩阵 | **`{metrics['sa_rows']}/6`** 态势行四角色零越界、`daoli.py` 接口与 Lean 锚全检 | 把全图转化为可操作随身态势包 | PASS |",
        f"| 14. L2-Display ↔ L2-Lean 双向同步 | **`{metrics['l2_bindings']}/20`** 定理 1:1 对应（`零公理核 {metrics['l2_core_thms']}` + `算析拓域 {metrics['l2_periph_thms']}`） | 防 L2 规范与实编 Lean 漂移 | PASS |",
        f"| 15. 古典智慧 4D 正交总谱 | **`{metrics['wisdom_total']}`** 字（`{metrics['wisdom_mech']}M/{metrics['wisdom_eth']}E/{metrics['wisdom_dual']}D`，`Δ\\|ROOTS\\|=0`，`0` OOV，`0` 环，深 `≤{metrics['wisdom_max_depth']}`） | 防火墙 2 血缘自动隔离 + `P×K×SA` 全定址 | PASS |",
        f"| 16. 防火墙 2 自动双分 Lean 内核 | [`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean) **`{metrics['wisdom_firewall_theorems']}/{metrics['wisdom_firewall_theorems']}`** 声明（`0` 公理） | `THM_DECL` × `#print axioms` 1:1 全检 | PASS |",
        f"| 17. 原生字数内核 × 分离输入 `.olean` 收据 × 防火墙词法锁 | [`DaoliNativeKernel.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeKernel.lean) **`{metrics['native_core_thms']}`**（`0` 公理，`{metrics['native_rfl_checks']}` 项 `rfl` 自检）+ [`DaoliNativePeriphery.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativePeriphery.lean) **`{metrics['native_periph_thms']}`** + [`DaoliNativeSynthesis.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeSynthesis.lean) **`{metrics['native_synth_thms']}`** = **`{metrics['native_total_thms']}`** 条；由 [`daoli-native-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/daoli-native-verification.json) SHA-256 锁定分离输入 `.olean` 实编（`-DwarningAsError`）、`{metrics['native_abbrevs']}/{metrics['native_abbrevs']}` 原语精确集合闭锁与 `rfl` 钉死、`{sum(EXPECTED_THEOREMS_TYPE_PINNED.values())}` 核心定理裸类型钉死、`{metrics['native_total_thms']}/{metrics['native_total_thms']}` 镜像核检与 `Lean.collectAxioms` | 候选模块独立传递导入闭集 + 零豁免常量表闭集审计 + 静态禁 `生/计/愿` / `sorry` / `axiom` / `#eval` / `initialize` | PASS |",
        f"| 18. 原生内核 `0 OOV` 与记号↔反展开双射 | **`{metrics['native_abbrevs']}`** 汉字原语与 **`{metrics['native_total_thms']}`** 定理全落 `{metrics['closed_vocab']}` 闭集（`0 OOV`）；**`{metrics['native_unexpanders']}`** 个 `@[app_unexpander]` 全覆盖全部 `scoped notation` | `Δ\\|ROOTS\\|=0, Δ\\|GLYPHS\\|=0`；删任一反展开器即失败 | PASS |",
        f"| 19. 全脊梁 `12/12` Rosetta 槽位与锚点钉死 | **`{metrics['native_rosetta_slots']}/14`**（`K1–K12` + `F1` + `F2` 100% 命中并钉死各槽位代表锚点） | 互换 `F1`/`F2` 或删锚即报错 | PASS |",
        f"| 20. FW2 双面字护栏与规范模态隔离 | `{metrics['fw2_dual_guard_count']}` 字（16 槽，`当→即/今/应` 三拆）+ `normative_modals_fw2`（`{metrics['normative_modals_fw2']}` 字 `勿应宜欲敢`） | Stratum-1 `def_expr` / 经文 / 原生核 / CWM-MECH 零越界出现 | PASS |",
        f"| 21. 三层边界律（虚 · 动 · 域） | `Tier A` 虚 + `Tier B0`（`化反成坏体用立`）+ `Tier C`（**`{metrics['tier_c_roots_count']}`** 纯域根，余 `10` 入 Tier A/B） | `30/30` 极核全覆互斥；CWM 过程字外引零碰撞 | PASS |",
        f"| 22. 领域劫持登记与 CWM 同形清污 | **`{metrics['hijack_registry_count']}`** 劫持字标准别名（`退相/鞅聚/扰破/共显/界隐/有限实/外源/补开/对易`） | CWM `变` 等 10 字清零误引量子「易」，`盈` 清零「折/退」 | PASS |",
        f"| 23. 古典汉语显式归约表 | **`{metrics['reductions_a_count']}`** 条 A 级共识方程 + **`{metrics['reductions_b_count']}`** 条 B 级假说（含 `counterexample_watch`） | `≥ 35` A 级等价；`弗:=不之` / `勿:=毋之` 显式挂反例守望 | PASS |",
        "| 24. 运行时文法与 Wire 契约 | 5 种构词读法 / 306+407+430 闭集映射 / `zh_grammar` 原语角色双向一致 | 与 `prc_v3_adt_schema.json` 及 `zh_grammar_golden_v1.json` 零漂移 | PASS |",
        "",
        f"## 二、全图拓扑结构（`{metrics['roots']}` 极核 → `{metrics['pillars_total']}` 大支柱 → `{metrics['total_formal']}` 形式字）",
        "",
        "```mermaid",
        "flowchart TD",
        '  R["30 Tier-0 核心极核<br/>(步 态 界 际 入 同 合 | 序 失 限 量 耗 储 补 | 律 读 选 率 正 距 熵 | 内 言 指 害 代 | 义 验 生)"]',
        '  R --> K1["形式理域（理）· 关系素核<br/>闭 核 控 策 返 盲 宽 遗 展 复 枯"]',
        '  R --> K2["形式理域（理）· 操作算核与 LayerJoins<br/>基 渠 缩 效 共 易 锐 锥 斜 退 对 确 挽 纠 枢"]',
        '  R --> L2["L2-continuous & FreeEnergy & Learning<br/>贯 潜 惊 惑 功 逝 谱 隙 连 趋 管 混 词 码 简 学 筹 聚 特 韧 噪 延"]',
        '  R --> CS["Constructive Synthesis & Viability & Overlapping<br/>探 察 切 转 几 交 敛 逸 封 凝 微 阶 托 撤 扶 占 助 网 护 叠 戈 和 点 媒 谬 轮 标 源"]',
        '  R --> S2["经验用域（用）· AI 对齐护轨与不推一（验）<br/>机 偏 锁 晦 伪 私 滞 拐 稳 缓 持 惯 绊 实 情 验"]',
        '  R -. "不推二 · 独 (律 ⊭ 义: 独 推 敌)" .- S3["规范立向（向〔生〕· 零动力学锚）<br/>生 · 计 · 愿"]',
        "```",
        "",
        "## 三、`CANONICAL-MAP.md` 12 大支柱对照总表",
        "",
        f"| Full Picture 支柱 | 代表 Lean 模块（100% 实仓验真） | 代表字集（全在 {metrics['total_formal']} 字闭集内） |",
        "| :--- | :--- | :--- |",
    ]
    for p in data["canonical_pillars"]:
        g_str = " ".join(f"`{x}(T{depth[x]})`" for x in p["glyphs"])
        lines.append(f"| {p['name']} | `{p['module']}` | {g_str} |")

    lines.extend([
        "",
        f"## 四、Tier-0 核心极核（`{metrics['roots']}` 原子基字，按传递后代影响度排序）",
        "",
        "| 排名 | 字 | 角色 | 语义簇 | 直接入度 | 传递后代数 | Lean 4 锚点 | 核心释义（与前提边界） |",
        "| :---: | :---: | :---: | :--- | :---: | :---: | :--- | :--- |",
    ])
    ranked = sorted(data["roots"], key=lambda r: (-len(desc[r["char"]]), r["cluster"], r["char"]))
    for i, r in enumerate(ranked, 1):
        ch = r["char"]
        anc = "`—` (规范立向 向〔生〕 刻意零锚)" if not r["anchors"] else f"`{r['module']}`: `{', '.join(r['anchors'])}`"
        lines.append(f"| {i} | **{ch}** | `{r['role']}` | {r['cluster']} | {len(rev[ch])} | **{len(desc[ch])}** | {anc} | {r['gloss']}。*{r['premise_note']}* |")

    lines.extend([
        "",
        f"### 4.1 不可再压的七道物理/逻辑硬壁垒（40 → 30 收敛极限）",
        "",
        "| 拒绝消融之基字 | 所属壁垒 | 若强压将丢失的本质区别 |",
        "| :--- | :--- | :--- |",
    ])
    for w in data["irreducible_walls"]:
        lines.append(f"| **{w['glyphs']}** | {w['wall']} | {w['reason']} |")

    lines.extend([
        "",
        f"## 五、递归衍生字谱（Tier 1 – Tier {max_d}，共 `{metrics['derived']}` 字）",
        "",
        "> 每一层的 `X := 公式` 仅使用非领域词汇基底（纯语法虚词 / 逻辑组合子 / 序阶极性 / 有限数词）与**严格更低层**汉字，零循环定义、零生字；并标明所属操作角色（`Invariant` / `Projection` / `Construction` / `Orientation`）。",
        "",
    ])
    for lv in range(1, max_d + 1):
        nodes = sorted((d for d in data["derived"] if depth[d["char"]] == lv), key=lambda x: (x["tag"], x["char"]))
        lines.append(f"### Tier {lv}（本层 `{len(nodes)}` 字）")
        lines.append("")
        lines.append("| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |")
        lines.append("| :---: | :---: | :--- | :--- | :--- | :---: | :--- |")
        for d in nodes:
            ch = d["char"]
            role_label = d["role"]
            if role_label == "projection":
                role_cell = f"`projection` ← `{' '.join(d['projects_from'])}`"
            elif role_label == "construction":
                role_cell = f"`construction` ⚔ `{' '.join(d['counters'])}`"
            else:
                role_cell = f"`{role_label}`"
            dep_str = " ".join(f"`{x}({depth[x]})`" for x in deps[ch])
            anc = "`—` (规范立向 向〔生〕 刻意零锚)" if not d["anchors"] else f"`{d['module']}`: `{', '.join(d['anchors'])}`"
            lines.append(f"| **{ch}** | {role_cell} | {d['tag']} | **{ch}** := `{d['def_expr']}` | {dep_str} | {len(rev[ch])} | {anc}；{d['premise_note']} |")
        lines.append("")

    cmps = data["compounds"]
    lines.extend([
        f"## 六、中文构词代数层（`AA` 叠词态势 × `AB` 复合词收束与整合，`Δ|GLYPHS| = 0`）",
        "",
        f"> 在 `{metrics['total_formal']}` 形式单字与整句《道理经》之间，中文通过 **叠词（`AA`）** 表达跨步/跨尺度持续态势，通过 **双字复合词（`AB`）** 实现**边界收束（Narrowing）**与**结构整合（Composition）**——零新增单字即可长出精确的态势感知与理性表达词库。",
        "",
        f"### 6.1 叠词态势算子（`AA` · 共 `{metrics['reduplicatives_count']}` 项）",
        "",
        "| 叠词 | 角色 | 动力学 / 态势含义 | L2 无损形式签名 | Lean 4 实名锚点 |",
        "| :---: | :---: | :--- | :--- | :--- |",
    ])
    for rw in cmps["reduplicatives"]:
        anc = "`—` (规范立向 向〔生〕 零动力学锚)" if not rw["anchors"] else f"`{rw['module']}`: `{', '.join(rw['anchors'])}`"
        lines.append(f"| **{rw['word']}** | `{rw['role']}` | {rw['operator_sense']} | `{rw['l2_signature']}` | {anc} |")

    lines.extend([
        "",
        f"### 6.2 复合词结构算子（`AB` · 共 `{metrics['structural_compounds_count']}` 项）",
        "",
        "| 复合词 | 构词机制 | 角色 | 理性界定（含自盲吸锁/文化投影映射） | L2 无损形式签名 | Lean 4 实名锚点 |",
        "| :---: | :---: | :---: | :--- | :--- | :--- |",
    ])
    for cw in cmps["structural_compounds"]:
        cproj = f"；*人文/历史投影*：`{'`、`'.join(cw['cultural_projections'])}`" if cw.get("cultural_projections") else ""
        anc = "`—` (规范立向 向〔生〕 零动力学锚)" if not cw["anchors"] else f"`{cw['module']}`: `{', '.join(cw['anchors'])}`"
        lines.append(f"| **{cw['word']}** | `{cw['op_type']}` | `{cw['role']}` | {cw['sense']}{cproj} | `{cw['l2_signature']}` | {anc} |")

    lines.extend([
        "",
        f"## 七、历史词表让渡桥接（`Grammar.lean` · 共 `{metrics['legacy_bridge_count']}` 项）",
        "",
        "| 旧 Lean 标识符 | 原文件 | 原动力学/等价用法 | 二维域格（理·用·向〔生〕·公）对应与不推界限 |",
        "| :---: | :--- | :--- | :--- |",
    ])
    for b in data["legacy_grammar_bridge"]:
        lines.append(f"| `{b['legacy_symbol']}` | `{b['module']}` | {b['legacy_meaning']} | {b['stratum_3_mapping']} |")

    sub = data["lexical_substrate"]
    unmapped_display = " ".join(sorted(sub["unmapped_yet"])) if sub["unmapped_yet"] else "（当前为空）"
    fw2_guard = data["fw2_dual_guard"]
    ttbl = data["three_tier_boundary_law"]
    hijack_reg = data["domain_hijack_registry"]
    cred = data["classical_reductions"]
    lines.extend([
        "",
        f"## 八、非领域词汇基底（`{metrics['substrate_total']}` 字 = v2.5 基核 `{metrics['substrate_v25_total']}` + 扩展 `{metrics['substrate_v26_expansion']}` · 12 子桶互斥，零实词/禁用字碰撞）",
        "",
        f"> `schema_version: {data.get('schema_version')}` 保留 v2.5 既有 5 桶基核（`{metrics['substrate_v25_total']}` 字，原 `当` 已三拆为 `即/今/应`）并将非西方 `(字, 位)` 正交功能家族（`{metrics['substrate_v26_expansion']}` 字，与 `{metrics['roots']} roots ∪ {metrics['derived']} derived ∪ 14 banned_nicknames` 绝对零碰撞）置于以下显式扩展子桶；遵循 Rule 2，「依然未知」`unmapped_yet` 永久保留，`0` 出现绝不视作「死字」。",
        "",
        f"### 8.1 纯语法虚词集（`{metrics['pure_grammar']}` 字 `≤ 20`，零领域与零逻辑语义）",
        "",
        f"`{' '.join(sorted(sub['pure_grammar']))}`",
        "",
        f"### 8.2 逻辑、量词、模态与关系组合子（`{metrics['logic_combinators']}` 字，对应 Lean `Init` `Prop`/`Rel` 基底）",
        "",
        f"`{' '.join(sorted(sub['logic_combinators']))}`",
        "",
        f"### 8.3 序阶极性比较子（`{metrics['order_polarity']}` 字，为 Tier-0 `序` 定向破对偶）",
        "",
        f"`{' '.join(sorted(sub['order_polarity']))}`",
        "",
        f"### 8.4 有限基数 / 数词字面量（v2.5 `{metrics['finite_numerals']}` + v2.6 `{metrics['finite_numerals_extended']}` = `13` 字：`零一二两三四五六七八九十半`）",
        "",
        "| 数词字面量 | 数学常量 | 语境数学意义与实仓出处 |",
        "| :---: | :---: | :--- |",
        "| `零` | `0 : ℕ` | 数值零基元（v2.6 新增，严格解耦于存在否定「无」，区分 `0 ≠ ∅ ≠ ¬∃`） |",
        "| `一` | `1 : ℕ` | 单位步、单界或单一整体（如 `步步` 单步、`为一体`） |",
        "| `二` | `2 : ℕ` | 二元正锥 / 双通道 / 两态基底（如 `退斜乃单分正锥，对分二锥`、`二步逾一步`） |",
        "| `两` | `2 : ℕ` | 成对耦合双方 / 对称对偶量（如 `两态`、`两界`、`两步`） |",
        "| `三` | `3 : ℕ` | 三重退化期限（枯/锁/晦`三限`）与三向区分（`同盲三判`、`三分`） |",
        "| `四` | `4 : ℕ` | 四重障碍 / 护栏基数（`四盲合一`、`四盾判真伪`） |",
        "| `五 七 八 九 十` | `5, 7, 8, 9, 10 : ℕ` | 十进制闭环扩展数基（`finite_numerals_extended`） |",
        "| `六` | `6 : ℕ` | 最小公倍周期耦合窗口（`C06`：`二三环，六窗同入`，即 `lcm(2, 3) = 6`） |",
        "| `半` | `1/2` | 二分临界比例（`finite_numerals_extended`） |",
        "",
        f"### 8.5 依然未知 / 待识规律（`{metrics['unmapped_yet']}` 字；当前有限语料未覆盖，严禁假定为「死字」）",
        "",
        f"`{unmapped_display}`",
        "",
        "- `如`：见于 `例如`（举证/反例见证）、`如同`（结构同态/相似/模拟，交连于 `8.6` `deixis_and_analogical`）与条件比况（`如…则…`）；永久保留于 `unmapped_yet` 契约，严禁删作「死字」。",
        "",
        f"### 8.6 v2.6.0 非西方 `(字, 位)` 结构正交扩展（`{metrics['substrate_v26_expansion']}` 字，7 子桶两两互斥）",
        "",
        f"- **`finite_numerals_extended`（`{metrics['finite_numerals_extended']}` 字）**：`{' '.join(sub['finite_numerals_extended'])}`",
        f"- **`normative_modals_fw2`（`{metrics['normative_modals_fw2']}` 字 · Stratum 3 FW2 隔离槽）**：`{' '.join(sub['normative_modals_fw2'])}`（Stratum-1 `def_expr` 机器锁死零出现）",
        f"- **`deixis_and_analogical`（`{metrics['deixis_and_analogical']}` 字 · 流内指示、人称与局域拓扑；类比 `如` 交连 8.5）**：`{' '.join(sub['deixis_and_analogical'])}`",
        f"- **`inquiry_and_metalang`（`{metrics['inquiry_and_metalang']}` 字 · 主动探询与分层元语言隔离）**：`{' '.join(sub['inquiry_and_metalang'])}`",
        f"- **`causal_and_choice_verbs`（`{metrics['causal_and_choice_verbs']}` 字 · Pearl 因果阶梯与实然取何动作基）**：`{' '.join(sub['causal_and_choice_verbs'])}`",
        f"- **`aspect_and_degree_operators`（`{metrics['aspect_and_degree_operators']}` 字 · 时序体貌与认知势态）**：`{' '.join(sub['aspect_and_degree_operators'])}`",
        f"- **`formal_science_operators`（`{metrics['formal_science_operators']}` 字 · 范畴/K3/部分整体/递归/集合差/对称/替换/分层）**：`{' '.join(sub['formal_science_operators'])}`",
        "",
        f"## 九、FW2 跨层双面字护栏（`fw2_dual_guard` · `{metrics['fw2_dual_guard_count']}` 字 / 16 槽）",
        "",
        f"> **「当」三拆铁律**：`当[↔] → 即`（如当且仅当）· `当[now] → 今`（如当际）· `当[O] → 应`（入 `normative_modals_fw2`：`{' '.join(sub['normative_modals_fw2'])}`）。",
        "",
        "| 槽位 | 字 | 现行v2.5基底 | Stratum-1 机制位型 | Stratum-3 FW2 规范位型 | 消歧隔离规则 |",
        "| :---: | :---: | :---: | :--- | :--- | :--- |",
    ])
    for row in fw2_guard["entries"]:
        in_v25 = "是" if row["in_v25_substrate"] else "否"
        lines.append(
            f"| `{row['slot_id']}` | **{row['char']}** | {in_v25} | {row['s1_role']} | {row['s3_role']} | {row['disambiguation_rule']} |"
        )
    tb = ttbl["tier_b_universal_process"]
    tc = ttbl["tier_c_domain_axiom_roots"]
    lines.extend([
        "",
        "## 十、三层边界律（Tier A 虚 · Tier B 动 · Tier C 域）与 `8+1` 领域劫持登记表",
        "",
        f"- **依赖铁律**：`{ttbl['dependency_rule']}`",
        f"- **Tier A（虚 · 非领域结构算子）**：涵盖 `lexical_substrate` 12 子桶及旧 30 根中 `{len(ttbl['tier_a_structural_operators']['tier_ab_roots_in_legacy_30'])}` 枚结构/过程根（`{' '.join(ttbl['tier_a_structural_operators']['tier_ab_roots_in_legacy_30'])}`）。",
        f"- **Tier B（动 · 通用过程层）**：不可约 7 基 `b0_irreducible = {tb['b0_irreducible']}`；通用衍生/对偶 `b1_process_duals = {tb['b1_process_duals']}`；CWM 共享过程字（`{tb['cwm_cross_reference']['chars']}`）在此交连引用而不撞入 `lexical_substrate`。",
        f"- **Tier C（域 · `{metrics['tier_c_roots_count']}` 纯分域公理根）**：",
        f"  - `C1` 量度与耗散储耗（6）：`{' '.join(tc['groups']['C1_quantity_dissipation'])}`",
        f"  - `C2` 信息概率与算子几何（4）：`{' '.join(tc['groups']['C2_information_probability_operator'])}`",
        f"  - `C3` 代理、接口、符号与代际（7）：`{' '.join(tc['groups']['C3_agent_interface_lineage_harm'])}`",
        f"  - `C4` 双防火墙与规范愿向锚（3）：`{' '.join(tc['groups']['C4_firewalls_and_normative_anchor'])}`",
        "",
        "### 10.1 `8+1` 领域劫持别名登记表（`domain_hijack_registry`）",
        "",
        "| 原劫持单字 | 标准领域别名 | Tier B 通用过程义 | 窄领域定理实指（保留旧 ID 向后兼容） | 锚点 |",
        "| :---: | :---: | :--- | :--- | :--- |",
    ])
    for row in hijack_reg["entries"]:
        anc = ", ".join(f"`{a}`" for a in row["derived_anchors"])
        lines.append(
            f"| **{row['hijacked_glyph']}** | **`{row['canonical_domain_alias']}`** | {row['universal_tier_b_sense']} | {row['narrow_domain_sense']} | `{row['derived_module']}`: {anc} |"
        )
    lines.extend([
        "",
        f"## 十一、古典汉语显式归约表（`classical_reductions` · `{metrics['reductions_a_count']}` A 级共识 + `{metrics['reductions_b_count']}` B 级待证伪假说）",
        "",
        "### 11.1 A 级共识归约方程（前 24 必检方程 + 扩展全表共 `{metrics['reductions_a_count']}` 条）",
        "",
        "| 源形 | 归约目标 | 类别 | 说明 |",
        "| :---: | :---: | :--- | :--- |",
    ])
    for row in cred["a_grade_consensus"]:
        lines.append(f"| **{row['source']}** | `{row['target']}` | `{row['category']}` | {row['note']} |")
    lines.extend([
        "",
        f"### 11.2 B 级争议假说（含显式 `counterexample_watch` · `{metrics['reductions_b_count']}` 条）",
        "",
        "| 源形 | 假说展开 | 假说说明 | 反例守望（Counterexample Watch） |",
        "| :---: | :---: | :--- | :--- |",
    ])
    for row in cred["b_grade_disputed"]:
        lines.append(
            f"| **{row['source']}** | `{row['target']}` | {row['hypothesis']} | {row['counterexample_watch']} |"
        )
    lines.append("")
    return "\n".join(lines)


def render_treatise(data: dict, metrics: dict, computed: dict | None = None) -> str:
    clauses = data["treatise_40"]
    sections = data["treatise_sections"]
    grouped: dict[str, list[dict]] = {s["name"]: [] for s in sections}
    for cl in clauses:
        grouped[cl["section"]].append(cl)

    if computed and "role_map" in computed:
        role_map = computed["role_map"]
        sa_by_clause = computed["sa_by_clause"]
        l2_by_clause = computed["l2_by_clause"]
    else:
        role_map = {item["char"]: item["role"] for item in data["roots"] + data["derived"]}
        sa_by_clause = defaultdict(list)
        for row in data.get("situational_awareness_matrix", []):
            for cid in row.get("treatise_clauses", []):
                sa_by_clause[cid].append(row["id"])
        l2_by_clause = defaultdict(list)
        for b in data.get("l2_lean_bindings", []):
            for cid in b.get("clause_ids", []):
                l2_by_clause[cid].append(b["theorem"])

    lines = [
        "# 《道理经》通篇密文 · 三层对照总典（L1 Full Treatise · L2 Lossless · L3 Lean 4 Crosswalk）",
        "",
        "[English README](../../../README.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [Glyph Atlas](DAOLI-GLYPH-ATLAS.zh.md) · [L2 Lossless Spec](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [古典智慧正交总谱](DAOLI-WISDOM-LEXICON.zh.md)",
        "",
        f"> **Scope / 生成说明**：本卷由 [`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) 从 [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)（`schema_version: {data.get('schema_version')}`）自动生成并核验。以 **`{metrics['closed_vocab']}` 闭集**（`{metrics['roots']}` 核心极核 + `{metrics['derived']}` 衍生字 + `{metrics['substrate_total']}` 分层非领域词汇基底 = v2.5 `{metrics['substrate_v25_total']}` 基核 + v2.6 `{metrics['substrate_v26_expansion']}` 正交扩展，含 `{metrics['unmapped_yet']}` 依然未知 `如`）四篇 **`{metrics['treatise_clauses']}` 节**、全篇 **`{metrics['treatise_cjk']}` 汉字（`0 OOV`，动用 `{metrics['treatise_roots_used']}/{metrics['roots']}` 全部极核与 `{metrics['treatise_formal_used']}/{metrics['total_formal']}` 形式字）** 贯通 [`KERNEL.md`](../KERNEL.md)、[`ALIGNMENT-FOUNDATION.md`](../ALIGNMENT-FOUNDATION.md)、[`THEWAY.md`](../../../THEWAY.md) 与 `L2-continuous / L3-operator / OverlappingBoundaries` 全图算析拓域模块。除 Normative（`C28–C30` 刻意零动力学锚点 `∅_dyn`）外，其余 **`{metrics['treatise_clauses'] - metrics['treatise_stratum3']}` 节 100% 绑定实仓 `{metrics['treatise_mods']}` 模块 / `{metrics['treatise_anchors']}` 条 Lean 4 声明**。",
        "",
        "---",
        "",
        "## 一、L1 通篇连续密文（《道理经》四篇 40 节 · 0 OOV）",
        "",
    ]
    for sec in sections:
        items = grouped[sec["name"]]
        body = "".join(x["l1_zh"] for x in items)
        cjk_len = sum(1 for c in body if is_cjk(c))
        lines.append(f"### {sec['name']}（{len(items)} 节 · {cjk_len} 汉字）")
        lines.append("")
        lines.append(f"*{sec['desc']}*")
        lines.append("")
        lines.append(f"> {body}")
        lines.append("")

    lines.extend([
        "---",
        "",
        "## 二、三层逐节无损对照表（L1 密文 | L2 无损陈述 | 角色与态势 | L3 Lean 4 锚点与前提边界）",
        "",
    ])
    for sec in sections:
        lines.append(f"### {sec['name']}")
        lines.append("")
        lines.append("| # | L1 密文 | L2 无损陈述 | 角色与态势（M/P/C/O · SA · L2） | L3 Lean 4 锚点与前提边界 |")
        lines.append("| :---: | :--- | :--- | :--- | :--- |")
        for cl in grouped[sec["name"]]:
            mod = cl["module"]
            if mod.startswith("Normative"):
                anc_text = "`Normative / THEWAY.md` · `[]`（Firewall 2 零动力学锚点）"
            else:
                parts = []
                for spec in cl["anchors"]:
                    if ":" in spec:
                        m, d = spec.split(":", 1)
                        parts.append(f"`{m.split('/')[-1]}:{d}`")
                    else:
                        parts.append(f"`{spec}`")
                anc_text = f"`{mod}`: " + ", ".join(parts)
            rc: Counter[str] = Counter()
            for ch in cl["l1_zh"]:
                if ch in role_map:
                    rc[role_map[ch]] += 1
            role_tag = f"`I{rc['invariant']}/P{rc['projection']}/C{rc['construction']}/O{rc['orientation']}`"
            sa_ids = sa_by_clause.get(cl["id"], [])
            sa_tag = f" · `{','.join(sa_ids)}`" if sa_ids else ""
            l2_thms = l2_by_clause.get(cl["id"], [])
            l2_tag = f" · `{', '.join(l2_thms)}`" if l2_thms else ""
            lines.append(
                f"| **{cl['id']}** | {cl['l1_zh']} | `{cl['l2_lossless']}` | {role_tag}{sa_tag}{l2_tag} | {anc_text}。*{cl['premise_note']}* |"
            )
        lines.append("")

    lines.extend([
        "---",
        "",
        f"## 三、结构边界：为什么这套 {metrics['closed_vocab']} 字闭集与 Lean 4 双轨互补",
        "",
        "1. **L1 索引骨架与跨尺全景**：单靠自然散文难以一眼贯通 `700+` Lean 文件；经 DAG 压缩后，从关系闭核 `C01`、量子非对易 `C08/C36`、临界慢化与主动察转 `C19–C21`、非占有扶持 `C24` 到止戈叠界 `C38`，全部结构路径与因果传导在同一密文中清晰可读。",
        "2. **L2 补齐逻辑无损**：在 [`DAOLI-L2-LOSSLESS-SPEC.zh.md`](DAOLI-L2-LOSSLESS-SPEC.zh.md) 下，L1 汉字宏通过左向右量词绑定、`[前提] ⊢ 结论` 与下标参数一一映射至可编译 Lean 4 `Prop`，并由 `daoli_glyph_dag.py` Check 14 保持 20/20 双向同步。",
        "3. **两条防火墙决不让步**：L1/L2 仅是高密度陈述与思维拓扑地图；经验对应必须经受有限证伪与实测壁垒（`TESTS.md`、`C26`），而 `生 / 计 / 愿` 规范抉择永远带有 `∅_dyn` 标志并由 `C27` 切断从动力学偷渡的可能。",
        "",
    ])
    return "\n".join(lines)


def render_sa_context(data: dict, metrics: dict, computed: dict) -> str:
    """Render the standalone, working-memory-sized Situational Awareness Context Pack."""
    clauses = data["treatise_40"]
    sections = data["treatise_sections"]
    grouped: dict[str, list[dict]] = {s["name"]: [] for s in sections}
    for cl in clauses:
        grouped[cl["section"]].append(cl)

    cmps = data["compounds"]
    aa_str = " · ".join(f"**{x['word']}**(`{x['role']}`)" for x in cmps["reduplicatives"])
    ab_rows = []
    for x in cmps["structural_compounds"]:
        proj = f" / 投影:{','.join(x['cultural_projections'])}" if x.get("cultural_projections") else ""
        ab_rows.append(f"**{x['word']}**(`{x['op_type']}/{x['role']}`{proj})")

    lines = [
        "# 道理 / 智慧 · 当下态势感知随身操作上下文包（Situational Awareness Context Pack）",
        "",
        "[English README](../../../README.md) · [Direction 北极星](../../../_process/DIRECTION.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [全图释字总谱](DAOLI-GLYPH-ATLAS.zh.md) · [《道理经》三层对照](DAOLI-JING-TRILAYER.zh.md) · [L2 无损规范](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [古典智慧正交总谱](DAOLI-WISDOM-LEXICON.zh.md) · [THEWAY](../../../THEWAY.md)",
        "",
        f"> **完整北极星定位（Working-Memory Context · `0` 手工漂移）**：本文件由 [`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) 从 [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) 自动生成并经 **24 重检查** 核验。它把全仓 **`{metrics['roots']}` 极核 → `{metrics['total_formal']}` 四角色形式字 → `{metrics['wisdom_total']}` 古典智慧正交字（`{metrics['wisdom_firewall_theorems']}` 条 `0`-axiom 防火墙定理）→ `{metrics['reduplicatives_count']} AA / {metrics['structural_compounds_count']} AB` 词 → `{metrics['treatise_clauses']}` 节《道理经》（`{metrics['treatise_cjk']}` 字）→ `{metrics['l2_bindings']}` 条实编 L2 定理** 折叠成一份人类工作记忆与 AI 上下文窗口都能直接整块装载的**当下态势感知（Situational Awareness）操作面板**。",
        "",
        "---",
        "",
        "## 一、四步操作协议 × 二阶防钝化清醒（Invariant · Projection · Construction · Orientation）",
        "",
        "| 环节 | 核心追问 | 结构落座 | 四角色代表字 |",
        "| :--- | :--- | :--- | :--- |",
        f"| **1. `Invariant`（先认硬纹理）** | 此处跨尺度通用的盲区、枯竭、时限与自锁是什么？ | 形式理域（理）+ 二不推（验 · 独） | `际 闭 核 界 盲 遗 储 耗 补 枯 机 偏 锁 晦 验 独`（`{metrics['role_counts']['invariant']}` 字） |",
        f"| **2. `Projection`（定位当下切面）** | 我们此刻正站在哪一幕具体格局里？（速度/噪声/叠界） | 外延投影 + 实证接触 | `混 折 演 势 拐 缓 稳 漂 噪 延 叠 戈 背 占`（`{metrics['role_counts']['projection']}` 字） |",
        f"| **3. `Construction`（窗口内下构造）** | 在死限关闭前，可动用哪一套可撤回、可验证护栏？ | 构造合成 + [`tools/daoli.py`](../../../tools/daoli.py) | `宽 探 私 持 绊 接 撤 扶 助 网 护 和 裕`（`{metrics['role_counts']['construction']}` 字） |",
        f"| **4. `Orientation`（守住外部记账）** | 谁在扛不可返的代价？我是在赋能（扶）还是占位（占）？ | 规范立向（向〔生〕 · `∅_dyn` 零动力学锚） | `生 计 愿`（`{metrics['role_counts']['orientation']}` 字；不推二 · 独 严格隔离） |",
        "",
        "> **为什么二阶感知（Meta-Awareness）不是封闭自我套娃？** `GenerativeViability.metacognitive_diagonal_tower_breaches_cone` 已证明：关起门来无限堆“关于观察的观察”高塔必破覆盖锥、越套越盲；活着的二阶感知只靠三条硬外接守住通道不钝化：**`验`（拒绝历史绿灯外推永真）· `探 / 绊`（不公告主动探测与未明先持）· `宽 / 契 / 扶`（对异质证人与受影响方保持可撤回开放接口）**。",
        "",
        "---",
        "",
        f"## 二、随身全图密文（《道理经》四篇 `{metrics['treatise_clauses']}` 节 · `{metrics['treatise_cjk']}` 汉字 · 零生字）",
        "",
    ]
    for sec in sections:
        body = "".join(x["l1_zh"] for x in grouped[sec["name"]])
        lines.append(f"- **{sec['name']}**：{body}")

    lines.extend([
        "",
        "---",
        "",
        "## 三、六维当下态势感知操作矩阵（`SA1`–`SA6`）",
        "",
        "| 编号与处境 | 四角色字组（`M / P / C / O`）与 `AA/AB` 词 | 经文 | 二阶防钝化警报（Meta-Awareness）与 CLI 挂钩 | Lean 4 实仓锚点 |",
        "| :--- | :--- | :--- | :--- | :--- |",
    ])
    for row in data["situational_awareness_matrix"]:
        role_bits = [
            f"`M`:{' '.join(row['map_glyphs'])}",
            f"`P`:{' '.join(row['projection_glyphs'])}",
            f"`C`:{' '.join(row['construction_glyphs'])}",
        ]
        if row["orientation_glyphs"]:
            role_bits.append(f"`O`:{' '.join(row['orientation_glyphs'])}`[∅_dyn]`")
        glyph_cell = "<br>".join(role_bits) + f"<br>词：`{' · '.join(row['compounds'])}`"
        clauses_cell = " ".join(f"`{c}`" for c in row["treatise_clauses"])
        fw_note = f"<br>*边界：{row['cli_firewall_note']}*" if row.get("cli_firewall_note") else ""
        alarm_cell = f"{row['meta_awareness_alarm']}<br>`{row['daoli_cli_hook']}`{fw_note}"
        anc_parts = []
        for spec in row["anchors"]:
            if ":" in spec:
                m, d = spec.split(":", 1)
                anc_parts.append(f"`{m.split('/')[-1]}:{d}`")
            else:
                anc_parts.append(f"`{row['module'].split('/')[-1]}:{spec}`")
        lines.append(
            f"| **{row['id']} · {row['title']}**<br>{row['situation']} | {glyph_cell} | {clauses_cell} | {alarm_cell} | {'<br>'.join(anc_parts)} |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## 四、中文构词速查：`AA` 叠词态势 × `AB` 结构收束与自盲吸锁词汇",
        "",
        f"- **`AA` 持续态势叠词（`{metrics['reduplicatives_count']}` 项）**：{aa_str}",
        f"- **`AB` 边界收束 / 结构组合词（`{metrics['structural_compounds_count']}` 项）**：{' · '.join(ab_rows)}",
        "- **主病灶译名约定**：动力学核心机制正名为 **自盲吸锁（`Self-Sealing Capture` / 晦锁）** 与 **自反闭锁（`Reflective Capture` / 偏锁·机锁）**，保留 **`meta-attractor`** 作为历史总称别名；**`腐 / 腐败 / 异化 / 内卷 / 蔽锢`** 仅作经验用域（用）人类制度/文化投影，不将伦理谴责混作力学定理。",
        "",
        "---",
        "",
        f"## 五、`L2-Display ↔ L2-Lean` 实编双向锚定表（`零公理核 {metrics['l2_core_thms']}` + `算析拓域 {metrics['l2_periph_thms']}` = `{metrics['l2_bindings']}` 条）",
        "",
        f"> 实仓 Lean 双模块：[`DaoliL2Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliL2Core.lean)（`0` 公理快检） · [`DaoliL2Periphery.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliL2Periphery.lean)（Mathlib 标准公理），由 `daoli_glyph_dag.py` Check 14 自动锁死 `20/20` 双向一致。",
        "",
        "| Lean 实名定理 | 分层与公理 | 经文 | 核心字 | L2 无损陈述签名 |",
        "| :--- | :---: | :---: | :--- | :--- |",
    ])
    for b in data["l2_lean_bindings"]:
        layer_tag = "`Core · 0-ax`" if b["expected_axioms"] == "zero" else "`Periph · Std`"
        cl_str = " ".join(f"`{c}`" for c in b["clause_ids"])
        g_str = " ".join(b["glyphs"])
        lines.append(f"| `{b['theorem']}` | {layer_tag} | {cl_str} | {g_str} | `{b['l2_display']}` |")

    lines.extend([
        "",
        "---",
        "",
        "## 六、接过本上下文时立刻执行的五条防钝化硬纪律",
        "",
        "1. **全绿即警报（Firewall 1）**：任何有限窗口的零违规监测只表示“尚未发现反例”（`⌈验_T⌉ ⊬ 永立`），绝不可签署“永远安全”。",
        "2. **追踪改尺来源（Self-Refit Provenance）**：每次调优/对齐改写评价尺前，先查样本是否由上一轮既得份额单边回喂（防 `偏锁/晦锁`）。",
        "3. **先察缓滞、未明先持（`持/察/转`）**：一旦观测到恢复变慢（`缓缓`）或通信延迟抬头，先冻结加速、守住可转轨预算，再下转向策略。",
        "4. **并发活重读与止戈死区（`接/和`）**：多主体接力坚持提交后活重读（`serial`），重叠边界保持确定性阈值与宽容复开（`zhigePush`）。",
        "5. **撤出自立与零偷渡记账（`扶` vs `占` · 独 ⊭）**：任何能力交付必须通过“若辅助撤离，对方能否守核”测试；所有不可返损耗归入规范立向 `向〔生〕` `计[∅_dyn]` 公开承担，不由动力学替人决定。",
        "",
    ])
    return "\n".join(lines)


def render_wisdom_lexicon(data: dict, metrics: dict, computed: dict) -> str:
    """Render the 198-glyph Classical Wisdom Lexicon & 4D Map Coordinate Index."""
    w_entries = data["classical_wisdom_map"]
    wfb_thms = computed["wfb_theorems"]
    w_depth = computed["wisdom_depth"]
    pillars = data["canonical_pillars"]

    by_pillar: dict[str, list[dict]] = defaultdict(list)
    by_rosetta: dict[str, list[dict]] = defaultdict(list)
    by_sa: dict[str, list[dict]] = defaultdict(list)
    by_family: dict[str, list[dict]] = defaultdict(list)
    thm_to_chars: dict[str, list[str]] = defaultdict(list)

    for e in w_entries:
        ch = e["char"]
        by_pillar[e["pillar_id"]].append(e)
        by_rosetta[e["rosetta_slot"]].append(e)
        for sa in e["sa_rows"]:
            by_sa[sa].append(e)
        by_family[e["family"]].append(e)
        for spec in e.get("lean_anchors", []) + e.get("mechanism_hooks", []):
            if spec.startswith("daoli-l2/WisdomFirewallBifurcation.lean:"):
                thm_to_chars[spec.split(":", 1)[1]].append(ch)

    core_direct_str = "/".join(e["char"] for e in w_entries if e["status"] == "CORE_DIRECT")
    wisdom_overlap_total = (
        metrics["wisdom_core_direct"]
        + metrics["wisdom_homograph_split"]
        + metrics["wisdom_tier_b_promoted"]
    )

    lines = [
        "# 道理 / 智慧古典总谱：198 字正交展开与 4D 地图定位（Classical Wisdom Orthogonal Lexicon）",
        "",
        "[English README](../../../README.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [Daoli Rosetta](DAOLI-ROSETTA.md) · [全图无环释字总谱](DAOLI-GLYPH-ATLAS.zh.md) · [《道理经》三层对照](DAOLI-JING-TRILAYER.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [L2 无损规范](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [THEWAY](../../../THEWAY.md)",
        "",
        f"> **Scope / 生成声明**：本总谱由 [`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) 从权威数据源 [`results/data/daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) 自动生成并经 **24 重校验** 核实。在严格维持 **`Δ|ROOTS| = 0`**（`{metrics['roots']}` 核心极核 + `{metrics['derived']}` 衍生 + `{metrics['substrate_total']}` 非领域词汇基底 = `{metrics['closed_vocab']}` 基础闭集不增任何新公理基字）的前提下，把儒/道/易/墨/法/兵/医/禅/宋明 **`{metrics['wisdom_total']}` 个古典智慧核心字** 以 `0 OOV`、`0` 环路（最大 DAG 深 `{metrics['wisdom_max_depth']}`）展开并逐一定址于 **`Canonical Pillar (P01–P12)` × `Rosetta Slot (K1–K12 / F1 / F2 / S3)` × `Situational Awareness (SA1–SA6)` × `Firewall-2 (MECH / ETH / DUAL)`** 四维地图坐标，并配实仓零公理模块 [`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean)（**`{metrics['wisdom_firewall_theorems']}/{metrics['wisdom_firewall_theorems']}` 条 `0`-axiom 声明**）。",
        "",
        "---",
        "",
        "## 一、全盘统计与 Firewall 2 自动血缘分叉协议",
        "",
        "| 维度 | 实测指标 | 结构意义 |",
        "| :--- | :--- | :--- |",
        f"| 总收录古典字量 | **`{metrics['wisdom_total']}`** 字（`10` 大家族） | 全集覆盖道体、认知、德性、秩序、修养、几策、工巧、迷病、竞乱与超域 |",
        f"| 基集兼容性 (`Δ\\|ROOTS\\|=0`) | `NEW={metrics['wisdom_new']}` · `CORE_DIRECT={metrics['wisdom_core_direct']}` (`{core_direct_str}`) · `HOMOGRAPH_SPLIT={metrics['wisdom_homograph_split']}` · `TIER_B_PROMOTED={metrics['wisdom_tier_b_promoted']}` | `0` 新增 Tier-0 极核；`{wisdom_overlap_total}` 重叠/升格字显式消歧不偷换概念 |",
        f"| Firewall 2 防火墙模式 | `MECH={metrics['wisdom_mech']}` · `ETH={metrics['wisdom_eth']}` · `DUAL={metrics['wisdom_dual']}` | 血缘自动判分：含 `生`（或其后代）归 `ETH`/`DUAL` 伦理支，机制支严格零动力学违规 |",
        f"| 证明锚定现状 | `PROVED_REPO={metrics['wisdom_proved_repo']}` · `PROVED_NEW={metrics['wisdom_proved_new']}` · `FIREWALL_2_ORIENTED={metrics['wisdom_fw2']}` · `CANDIDATE={metrics['wisdom_candidates']}` | 每条 `MECH`/`DUAL` 直指实仓 `.lean` 声明；`ETH` 刻意 `lean_anchors=[]` 仅配 `mechanism_hooks` |",
        f"| 零公理防火墙内核 | [`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean) **`{metrics['wisdom_firewall_theorems']}`** 声明 | 零 `Mathlib`、零 `sorry`、100% `#print axioms` 无公理 |",
        "",
        "> **核心机制**：Check 15 对每个古典字递归追踪至 `30` 个 Tier-0 极核：**凡机械定义式（`def_expr` / `mech_expr`）传递祖先触及 `生`（含 `计`/`愿` 或任何 `ETH`/`DUAL` 字）即自动报 Firewall-2 泄漏**；凡 `ETH`（`23` 字）与 `DUAL`（`6` 字）的 `eth_expr` 必须显现 `生` 且拒绝赋予动力学定理为规范依据，将价值残余显式封入每条目的 `residue` 栏。",
        "",
        "---",
        "",
        f"## 二、配套零公理 Lean 4 内核：[`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean)（`{len(wfb_thms)}` 条 `0`-axiom 声明）",
        "",
        "| # | 实仓 Lean 4 声明 | 公理审计 | 直接锚定该定理的古典智慧字 |",
        "| :---: | :--- | :---: | :--- |",
    ]
    for idx, thm in enumerate(wfb_thms, 1):
        chars = thm_to_chars.get(thm, [])
        c_str = " ".join(f"**{c}**" for c in dict.fromkeys(chars)) if chars else "`核心引理 / 框架组合`"
        lines.append(f"| {idx} | `{thm}` | `0 axioms` | {c_str} |")

    lines.extend([
        "",
        "---",
        "",
        "## 三、4D 地图反向索引（Canonical Pillars · Rosetta Slots · Situational Awareness）",
        "",
        "### 3.1 按 `CANONICAL-MAP.md` 12 大支柱索引（`P01–P12`）",
        "",
        "| 支柱编号与名称 | 字数 | 落座本支柱之古典智慧字 |",
        "| :--- | :---: | :--- |",
    ])
    for i, p in enumerate(pillars, 1):
        pid = f"P{i:02d}"
        entries = by_pillar.get(pid, [])
        g_list = " ".join(f"`{e['char']}({e['aspect_mode']})`" for e in entries) if entries else "`—`"
        lines.append(f"| **{pid}** · {p['name']} | {len(entries)} | {g_list} |")

    lines.extend([
        "",
        "### 3.2 按 `DAOLI-ROSETTA.md` 槽位索引（`K1–K12 · F1 · F2 · S3`）",
        "",
        "| Rosetta 槽位 | 字数 | 落座本槽位之古典智慧字 |",
        "| :---: | :---: | :--- |",
    ])
    rosetta_order = [f"K{i}" for i in range(1, 13)] + ["F1", "F2", "S3"]
    for slot in rosetta_order:
        entries = by_rosetta.get(slot, [])
        g_list = " ".join(f"`{e['char']}({e['aspect_mode']})`" for e in entries) if entries else "`—`"
        lines.append(f"| **{slot}** | {len(entries)} | {g_list} |")

    lines.extend([
        "",
        "### 3.3 按态势感知矩阵行索引（`SA1–SA6`）",
        "",
        "| SA 行 | 字数 | 关联古典智慧字 |",
        "| :---: | :---: | :--- |",
    ])
    for sa in [f"SA{i}" for i in range(1, 7)]:
        entries = by_sa.get(sa, [])
        g_list = " ".join(f"`{e['char']}`" for e in entries) if entries else "`—`"
        lines.append(f"| **{sa}** | {len(entries)} | {g_list} |")

    lines.extend([
        "",
        "---",
        "",
        "## 四、焦点示范：十组高密度经典字与防偷渡双分（`道 理 仁 义 智 信 和 谐 友 善`）",
        "",
        "| 字 | 模式 | 4D 坐标 | 正交展开（机制面 `MECH` / 伦理面 `ETH`） | 实仓 Lean 4 锚点 / 机制钩子 & 哲学残余 |",
        "| :---: | :---: | :---: | :--- | :--- |",
    ])
    spotlight = ["道", "理", "仁", "义", "智", "信", "和", "谐", "友", "善"]
    w_by_char = {e["char"]: e for e in w_entries}
    for ch in spotlight:
        e = w_by_char[ch]
        coord = f"`{e['pillar_id']} · {e['rosetta_slot']} · {','.join(e['sa_rows'])}`"
        if e["aspect_mode"] == "DUAL":
            expr_txt = f"`MECH`: {e['mech_expr']}<br>`ETH`: {e['eth_expr']}"
        else:
            expr_txt = f"`{e['aspect_mode']}`: {e['def_expr']}"
        ancs = [f"`{s}`" for s in e.get("lean_anchors", [])]
        hooks = [f"hook:`{s}`" for s in e.get("mechanism_hooks", [])]
        ref_txt = "<br>".join(ancs + hooks) + f"<br>*残余：{e['residue']}*"
        lines.append(f"| **{ch}** | `{e['aspect_mode']}` | {coord} | {expr_txt} | {ref_txt} |")

    lines.extend([
        "",
        "---",
        "",
        f"## 五、既有 {metrics['closed_vocab']} 词表重名消歧与 Tier-B 升格表（`{metrics['wisdom_core_direct']}` 直用 + `{metrics['wisdom_homograph_split']}` 同形拆义 + `{metrics['wisdom_tier_b_promoted']}` Tier-B 升格 = `{wisdom_overlap_total}` 字）",
        "",
        "| 字 | 处理方式 | 模式 | 4D 坐标 | 古典补充展开与消歧说明 |",
        "| :---: | :---: | :---: | :---: | :--- |",
    ])
    for e in w_entries:
        if e["status"] == "NEW":
            continue
        expr = e["def_expr"] if e["aspect_mode"] != "DUAL" else f"`M`: {e['mech_expr']} / `E`: {e['eth_expr']}"
        note = e["homograph_note"] or "与 Tier-0/1 形式义完全同构直用"
        lines.append(
            f"| **{e['char']}** | `{e['status']}` | `{e['aspect_mode']}` | `{e['pillar_id']}·{e['rosetta_slot']}` | {expr}（{note}） |"
        )

    lines.extend([
        "",
        "---",
        "",
        f"## 六、十大家族全表（共 `{metrics['wisdom_total']}` 字，100% 0-OOV 正交展开）",
        "",
    ])
    for fam, entries in by_family.items():
        lines.append(f"### {fam}（`{len(entries)}` 字）")
        lines.append("")
        lines.append("| 字 | 状态/深度 | 模式 | 4D 坐标 | 关系/证明 | 正交展开（`MECH / ETH`） | Lean 4 锚点 / 机制钩子与残余 |")
        lines.append("| :---: | :---: | :---: | :---: | :---: | :--- | :--- |")
        for e in entries:
            ch = e["char"]
            dp = w_depth.get(f"W:{ch}", "-")
            coord = f"`{e['pillar_id']}·{e['rosetta_slot']}·{','.join(e['sa_rows'])}`"
            rel_pf = f"{e['relation']}<br>`{e['proof_status']}`"
            if e["aspect_mode"] == "DUAL":
                expr = f"`M`: {e['mech_expr']}<br>`E`: {e['eth_expr']}"
            else:
                expr = e["def_expr"]
            refs = [f"`{s}`" for s in e.get("lean_anchors", [])] + [f"hook:`{s}`" for s in e.get("mechanism_hooks", [])]
            ref_cell = "<br>".join(refs) + f"<br>*残余：{e['residue']}*"
            lines.append(f"| **{ch}** | `{e['status']}` (`T{dp}`) | `{e['aspect_mode']}` | {coord} | {rel_pf} | {expr} | {ref_cell} |")
        lines.append("")

    cands = [e for e in w_entries if e["proof_status"] == "FUTURE_LEAN_CANDIDATE"]
    lines.extend([
        "---",
        "",
        f"## 七、诚实缺口清单：`FUTURE_LEAN_CANDIDATE`（共 `{len(cands)}` 项）",
        "",
        "| 字 | 家族 | 4D 坐标 | 当前替代近邻锚点 | 待补强形式化命题方向 |",
        "| :---: | :--- | :---: | :--- | :--- |",
    ])
    for e in cands:
        lines.append(
            f"| **{e['char']}** | {e['family']} | `{e['pillar_id']}·{e['rosetta_slot']}` | {', '.join(f'`{s}`' for s in e['lean_anchors'])} | {e['residue']} |"
        )
    lines.append("")
    return "\n".join(lines)


def render_native_kernel(data: dict, metrics: dict, _computed: dict) -> str:
    bindings = data.get("native_kernel_bindings", [])
    core_rows = [b for b in bindings if b["split_file"] == "daoli-l2/DaoliNativeKernel.lean"]
    periph_rows = [b for b in bindings if b["split_file"] == "daoli-l2/DaoliNativePeriphery.lean"]
    synth_rows = [b for b in bindings if b["split_file"] == "daoli-l2/DaoliNativeSynthesis.lean"]
    lines = [
        "# 道理原生「字 × 数学」完整形式脊梁总览（Complete `12/12` Native Glyph × Math Spine）",
        "",
        "[English README](../../../README.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [Formal Kernel](../KERNEL.md) · [全图无环释字总谱](DAOLI-GLYPH-ATLAS.zh.md) · [L2 无损规范](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [《道理经》三层对照](DAOLI-JING-TRILAYER.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [古典智慧正交总谱](DAOLI-WISDOM-LEXICON.zh.md)",
        "",
        f"> **Scope / 自动生成声明**：本页由 [`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) 从 [`results/data/daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)（`schema_version: {data.get('schema_version')}`）自动生成，并通过 **Check 17–19** 实时锁定 `12/12` Rosetta 槽位（`K1–K12` + `F1` + `F2`）、源码与 `#print axioms` 一致性（请勿手改）。",
        "",
        "## 一、融洽而不封：统一符号底座与二维域格（理·用·向〔生〕·公）定位",
        "",
        "> **形式边界说明**：`«码换律不异»` 证明沿任意互逆双射拉回 `(R, P, G)` 时四项指定构造（`闭`、`及`、`核[守步]`、`同`）严格不变（为字与数学符号的转码对等提供形式化支点，而非自然语言使用习惯的经验断言）；`«四盾判真伪»` 是四条各自具备显式前提的限制性定理的合取封装（空前提坍塌、对角不可穷尽、有限窗无法充要分类、参量独立定律不蕴涵反参量目标），并非统一的“真理性充分判据”；现实系统是否满足前提仍须由 Rule 2 经验识别与实证测试裁定。",
        "",
        f"1. **形式理域（`理`）· 完整 `12/12` 原生「字 × 数学」脊梁**：[`DaoliNativeKernel.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeKernel.lean)（**`{metrics['native_core_thms']}`** 条严格 **`0` 公理** `Init`-only 声明）+ [`DaoliNativePeriphery.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativePeriphery.lean)（**`{metrics['native_periph_thms']}`** 条操作算核声明）+ [`DaoliNativeSynthesis.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeSynthesis.lean)（**`{metrics['native_synth_thms']}`** 条构造综合支柱声明）= **`{metrics['native_total_thms']}`** 条定理，全覆盖 **`K1–K12` + `F1` + `F2`**（`{metrics['native_rosetta_slots']}/14`），并由 [`check_daoli_native.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/check_daoli_native.py) 执行静态禁词预检（`initialize`/`#eval`/`run_cmd`/`sorry`/`axiom`）与**分离编译输入**两进程核验（先以 `-DwarningAsError=true` 独立编译 `.olean`，再由另一 Lean 进程通过标准前端导入该 `.olean` 审计，避免共享 `FileMap`/输入缓冲：`{metrics['native_abbrevs']}/{metrics['native_abbrevs']}` 汉字原语 `abbrev` 精确集合闭锁与 `rfl` 全钉死 + `{sum(EXPECTED_THEOREMS_TYPE_PINNED.values())}` 条核心/防火墙/反排与旗舰合一裸类型钉死 + `{metrics['native_total_thms']}/{metrics['native_total_thms']}` 镜像 `rfl` 与 `Expr`/`levelParams` 全检 + `Lean.collectAxioms` 内核公理审计 + 候选模块独立传递导入闭集全审），锁定于 SHA-256 收据 [`daoli-native-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/daoli-native-verification.json)。表达式记号全部采用裸汉字配 **`{metrics['native_unexpanders']}`** 个 `@[app_unexpander]`；所有标识符 **`0 OOV`** 落于 `{metrics['closed_vocab']}` 闭集（`Δ|ROOTS|=0, Δ|GLYPHS|=0`），词法层与内核常量表双锁硬禁规范立向（`向〔生〕`）定向字（`生 / 计 / 愿`）。",
        f"2. **零拷贝后端引擎**：现有 `Becoming.*`、`OperationalSpace.*`、`ConstructiveSynthesis.*` 等文件零改动，由 `abbrev` 定义等价（`{metrics['native_rfl_checks']}` 项 `rfl` 实编自检）无缝衔接，零破坏既有论文收据与 Mathlib 生态。",
        f"3. **公共桥面（`公 ⇄`）· 双轨镜像**：全部 **`{metrics['native_total_thms']}`** 条原生定理均在 `Daoli.EN.Core` / `Daoli.EN.Periphery` / `Daoli.EN.Synthesis` 具备 `1:1` 机器核验的 ASCII/English 镜像，兼顾去范式化构思与国际可检互通。",
        "",
        "## 二、原生跨层证明、合取封装与精确前提范围（全部 `0` 公理 `Init`-only）",
        "",
        "| 原生定理 | ASCII 镜像 | 类型 | 公理 | 精确证明内容与前提边界 |",
        "| :--- | :--- | :---: | :---: | :--- |",
        "| **`«闭不推»` → `«四盲合一»`** | `closed_not_entails` → `four_blindnesses_unified` | `native_join` | `0` | 由同一条 1 行定理 `«闭不推»` 分别实例化：**商盲**（`«同盲不可两全»`）、**读盲**（摘要判官盲）、**Firewall 1 充要否定**（给定 `闭[«窗同» T] M` 与不可分好/坏轨对，排除充要分类，仍允许保守未拒）、**Firewall 2**（给定 `独[«律»]`、成立见证与同动力学反参量，否定蕴涵） |",
        "| **`«码换律不异»`** | `symbol_relabeling_preserves_invariants` | `native_proof` | `0` | 沿互逆双射 `互逆[f, g]` 对 `(R, P, G)` 作拉回时，四项指定构造（`闭` / `及` / `核[守步]` / `同`）严格等价 |",
        "| **`«无实皆可推»`** | `vacuous_premise_entails_anything` | `native_proof` | `0` | 纯逻辑空前提坍塌（空谓词蕴涵任意谓词）与见证阻爆（存在逻辑见证则不蕴涵 `False`）；经验前提识别属 Rule 2 |",
        "| **`«通而不封»`** | `coherent_yet_unsealed` | `native_join` | `0` | 三条独立已证定理之合取封装（`«自指无全言»` ∧ `«宽界必分盲»` ∧ `«裕足开界无封»`），不另行宣称跨系统统一融洽定理 |",
        "| **`«四盾判真伪»`** | `four_gates_against_fake_symbol_systems` | `native_join` | `0` | 四条独立限制性定理之合取封装（`«无实皆可推»` ∧ `«自指无全言»` ∧ `«窗验不证全»` 充要否定 ∧ `«独不推义»`），非充分真理判据 |",
        "| **`«闭核合一»`** | `closed_gfp_dissipative_unification` | `native_join` | `0` | 在 `耗 ≤ 补` 下，从单步闭性 `闭` 并行导出传递保持（`«闭之及»`）与最大不动点（`«核为至大守»`），再由核导出全有限迹守界（含空子水平与守卫死锁） |",
        "| **`«验独并锁»`** | `dual_firewall_joint_lock` | `native_join` | `0` | 在 Firewall 1 前提（窗闭 + 不可分好/坏轨对）与 Firewall 2 前提（`独[«律»]` + 成立见证 + 同动力学反参量）下，并列给出有限窗充要分类否定（仍允许保守未拒）与定律不蕴涵目标 |",
        "",
        f"## 三、零公理原生内核全表（[`DaoliNativeKernel.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeKernel.lean) · `{len(core_rows)}/{len(core_rows)}` `0`-axiom）",
        "",
        "> **编辑摘要说明**：下述三表中末列均为便于阅读的压缩编辑摘要，不替代权威类型；完整机器核验类型以所链 `.lean` 源码与 [`check_daoli_native.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/check_daoli_native.py) 实编收据 [`daoli-native-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/daoli-native-verification.json) 为准。",
        "",
        "| # | 原生定理名（`Daoli.Native`） | `1:1` ASCII 镜像（`Daoli.EN.Core`） | 类型 | 槽位 | `字 × 数学` 编辑摘要（以 Lean 源码为准） |",
        "| :---: | :--- | :--- | :---: | :---: | :--- |",
    ]
    for i, b in enumerate(core_rows, 1):
        lines.append(
            f"| {i} | `«{b['theorem']}»` | `{b['ascii_mirror']}` | `{b['kind']}` | `{b['rosetta_slot']}` | `{b['signature_preview']}` |"
        )
    lines.extend([
        "",
        f"## 四、操作算核与算析拓域原生全表（[`DaoliNativePeriphery.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativePeriphery.lean) · `{len(periph_rows)}/{len(periph_rows)}` 标准三公理）",
        "",
        "| # | 原生定理名（`Daoli.NativePeriphery`） | `1:1` ASCII 镜像（`Daoli.EN.Periphery`） | 类型 | 槽位 | `字 × 数学` 编辑摘要（以 Lean 源码为准） |",
        "| :---: | :--- | :--- | :---: | :---: | :--- |",
    ])
    for i, b in enumerate(periph_rows, 1):
        lines.append(
            f"| {i} | `«{b['theorem']}»` | `{b['ascii_mirror']}` | `{b['kind']}` | `{b['rosetta_slot']}` | `{b['signature_preview']}` |"
        )
    lines.extend([
        "",
        f"## 五、构造性综合原生支柱全表（[`DaoliNativeSynthesis.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeSynthesis.lean) · `{len(synth_rows)}/{len(synth_rows)}` 标准三公理）",
        "",
        "| # | 原生定理名（`Daoli.NativeSynthesis`） | `1:1` ASCII 镜像（`Daoli.EN.Synthesis`） | 类型 | 槽位 | `字 × 数学` 编辑摘要（以 Lean 源码为准） |",
        "| :---: | :--- | :--- | :---: | :---: | :--- |",
    ])
    for i, b in enumerate(synth_rows, 1):
        lines.append(
            f"| {i} | `«{b['theorem']}»` | `{b['ascii_mirror']}` | `{b['kind']}` | `{b['rosetta_slot']}` | `{b['signature_preview']}` |"
        )
    lines.extend([
        "",
        "## 六、Lean 4 词法、闭集与全脊梁硬规则（Check 17–19 机器守卫）",
        "",
        "1. **裸字记号 + 书名号标识**：Lean `v4.30.0-rc2` 词法器允许 `scoped notation` 中直接使用裸汉字（如 `闭[R] P`、`同[R] u₁ u₂`、`独[«律»]`、`信核[G]`、`自复[G, 1]`），仅要求汉字声明标识符加 `«...»`；配合 `@[app_unexpander]` 后，InfoView 证明目标与 `#check` 均直接呈现裸字数学表达式。",
        "2. **不推二（独 ⊭）词法硬锁（Check 17）**：扫描三文件全部原生 `abbrev` 与 `theorem` 声明，凡含规范立向（`向〔生〕`）定向字（`生 / 计 / 愿`）即刻报错，永久阻断同形跨域污染。",
        f"3. **`0 OOV` 闭集与反展开守卫（Check 18）**：所有原生原语与定理名 100% 落于既有 `{metrics['closed_vocab']}` 闭集（`Δ|ROOTS|=0, Δ|GLYPHS|=0`），并锁死全部 `@[app_unexpander]` 完整性。",
        "4. **`12/12` Rosetta 槽位完备守卫（Check 19）**：强制要求原生脊梁全覆盖 `K1–K12` + `F1` + `F2`（`14/14`），缺任一槽位即失败。",
        "",
    ])
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify & render Full-Picture Daoli Glyph Atlas, Native Glyph×Math Kernel, Trilayer Treatise, SA Context Pack & Classical Wisdom Lexicon"
    )
    parser.add_argument("--verify", action="store_true", help="Run full verification against live Lean files")
    parser.add_argument("--render", action="store_true", help="Verify and render markdown pages")
    parser.add_argument("--write", action="store_true", help="Alias for --render: verify and write markdown pages")
    args = parser.parse_args(argv)
    if not args.verify and not args.render and not args.write:
        args.verify = True

    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    errors, metrics, computed = verify_data(data, ROOT)
    print(
        f"daoli_glyph_dag: roots={metrics['roots']}, derived={metrics['derived']}, "
        f"formal={metrics['total_formal']}, pure_grammar={metrics['pure_grammar']}, unmapped_yet={metrics['unmapped_yet']}, "
        f"substrate={metrics['substrate_total']} (v2.5={metrics['substrate_v25_total']}+v2.6={metrics['substrate_v26_expansion']}), "
        f"closed={metrics['closed_vocab']}, fw2_guard={metrics['fw2_dual_guard_count']}, tier_c={metrics['tier_c_roots_count']}, "
        f"hijack={metrics['hijack_registry_count']}, reductions={metrics['reductions_a_count']}A/{metrics['reductions_b_count']}B, "
        f"max_depth={metrics['max_depth']}, mods={metrics['verified_mods']}, anchors={metrics['verified_anchors']}, "
        f"theorems={metrics['thm_total']}, pillars={metrics['pillars_total']}, "
        f"sa_rows={metrics['sa_rows']}, l2_bindings={metrics['l2_bindings']}, "
        f"native={metrics['native_total_thms']} ({metrics['native_core_thms']}core/{metrics['native_periph_thms']}periph/{metrics['native_synth_thms']}synth, "
        f"{metrics['native_unexpanders']}unexp, {metrics['native_join_count']}joins, slots={metrics['native_rosetta_slots']}/14), "
        f"wisdom={metrics['wisdom_total']} ({metrics['wisdom_mech']}M/{metrics['wisdom_eth']}E/{metrics['wisdom_dual']}D, wfb={metrics['wisdom_firewall_theorems']}), "
        f"treatise={metrics['treatise_clauses']} clauses ({metrics['treatise_cjk']} cjk, {metrics['treatise_roots_used']}/30 roots)"
    )
    if errors:
        print(f"FAILED ({len(errors)} error(s)):")
        for e in errors:
            print("  -", e)
        return 1
    print("ALL VERIFICATION CHECKS PASSED (0 errors).")
    if args.render or args.write:
        atlas_md = render_atlas(data, metrics, computed)
        treatise_md = render_treatise(data, metrics, computed)
        sa_md = render_sa_context(data, metrics, computed)
        wisdom_md = render_wisdom_lexicon(data, metrics, computed)
        native_md = render_native_kernel(data, metrics, computed)
        OUT_ATLAS.write_text(atlas_md, encoding="utf-8")
        OUT_TREATISE.write_text(treatise_md, encoding="utf-8")
        OUT_SA_CONTEXT.write_text(sa_md, encoding="utf-8")
        OUT_WISDOM_LEXICON.write_text(wisdom_md, encoding="utf-8")
        OUT_NATIVE_KERNEL.write_text(native_md, encoding="utf-8")
        print(
            f"Rendered {OUT_ATLAS.name} ({len(atlas_md)} chars), "
            f"{OUT_TREATISE.name} ({len(treatise_md)} chars), "
            f"{OUT_SA_CONTEXT.name} ({len(sa_md)} chars), "
            f"{OUT_WISDOM_LEXICON.name} ({len(wisdom_md)} chars), "
            f"{OUT_NATIVE_KERNEL.name} ({len(native_md)} chars)."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
