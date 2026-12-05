"""Target A Compiler: compiles Typed PRC IR obligations to CompilerTarget Lean 4.

Pure Python 3.11+ standard library (`-O`-safe, zero `assert` statements, exact `Fraction`).
Routes obligations across three Lean 4 target libraries:
  - `CompilerTarget` (`[S1/0ax]`, strict `[]` axioms)
  - `CompilerTarget.Way` (`«见道».«跨种同道收敛»`, strict `[]` axioms)
  - `CompilerTarget.Periphery` (`[S1/Std3]`, axioms subset of `{propext, Classical.choice, Quot.sound}`)
plus optional `DaoliDSL` (`use_dsl=True`) for surface macro elaboration.
"""

from __future__ import annotations

import copy
import hashlib
import hmac
import itertools
import json
import os
import re
import subprocess
import tempfile
import threading
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Collection, Mapping, Sequence

from . import lean_witness
from . import prc_ir as ir
from .prc_ir import (
    ClaimDecl,
    LawDecl,
    MapDecl,
    OfferDecl,
    PairDecl,
    PrcBundle,
    RunMonitorDecl,
    SysDecl,
)
from . import target_b


CORE_LIBRARY = "CompilerTarget"
WAY_LIBRARY = "CompilerTarget.Way"
PERIPHERY_LIBRARY = "CompilerTarget.Periphery"
DSL_LIBRARY = "DaoliDSL"

DEFAULT_IMPORT_MANIFEST_PATH = Path(__file__).resolve().parent / "prc_import_manifest.json"
DEFAULT_LEAN_TIMEOUT_SECONDS = 360
DEFAULT_PERIPHERY_LEAN_TIMEOUT_SECONDS = 900

STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_FORBIDDEN_TARGET_A_CORE = re.compile(
    r"\b(?:sorry(?:Ax)?|axiom|propext|Classical\.choice|Quot\.sound|simp(?:a|_all)?|"
    r"decide|native_decide|run_cmd|run_elab|run_meta|initialize|builtin_initialize|"
    r"Nat\.lt_of_sub_eq_succ|Lean\.ofReduceBool|unsafe|implemented_by|admit)\b|#eval\b"
)

_FORBIDDEN_TARGET_A_PERIPHERY = re.compile(
    r"\b(?:sorry(?:Ax)?|axiom|decide|native_decide|run_cmd|run_elab|run_meta|initialize|builtin_initialize|"
    r"Lean\.ofReduceBool|unsafe|implemented_by|admit)\b|#eval\b"
)

_FORBIDDEN_TARGET_A_SYNTAX = re.compile(
    r"(?:\b(?:local|scoped)\s+)?\b(?:notation3?|macro(?:_rules)?|syntax(?:_cat)?|"
    r"declare_syntax_cat|(?:command_|term_)?elab(?:_rules)?|infix[lr]?|prefix|postfix|attribute)\b"
    r"|\b(?:def|abbrev|opaque|structure|inductive|class|instance|theorem|lemma|axiom)\s+"
    r"(?:_root_\.)?(?:\b(?:False|True|Nat|Prop|Eq|And|Or|Not|Iff|Bool|Unit|Empty|Type|Sort)\b|"
    r"«(?:False|True|Nat|Prop|Eq|And|Or|Not|Iff|Bool|Unit|Empty|Type|Sort)»)"
    r"|\bnamespace\s+(?:Init|Lean|Std|IO|System|Daoli|Becoming|ConstructiveSynthesis|"
    r"OperationalSpace|UmegakiDPI|SymbolicFlow)\b|\btype_of\s*%"
)

_ALLOWED_CORE_IMPORTS: frozenset[str] = frozenset(
    {CORE_LIBRARY, WAY_LIBRARY, DSL_LIBRARY}
)
_ALLOWED_PERIPHERY_IMPORTS: frozenset[str] = _ALLOWED_CORE_IMPORTS | frozenset(
    {PERIPHERY_LIBRARY}
)
_IMPORT_ORDER: tuple[str, ...] = (
    CORE_LIBRARY,
    WAY_LIBRARY,
    PERIPHERY_LIBRARY,
    DSL_LIBRARY,
)
_LEAN_PROP_ATOM_RE = re.compile(r"[^\W\d]\w*'*!?")
_LEAN_RESERVED_ATOMS = frozenset("""
    _ True False Prop Type Sort let fun in by match with where if then else theorem def
    abbrev axiom sorry admit end namespace section open variable variables structure inductive
    class instance opaque example lemma import export private protected mutual universe universes
    deriving set_option attribute macro macro_rules syntax syntax_cat declare_syntax_cat elab
    elab_rules notation notation3 infix infixl infixr prefix postfix have show suffices calc
    nomatch do return for unless try catch finally forall exists rec extending extends renaming
    hiding using at partial unsafe noncomputable scoped local include omit prelude builtin_initialize
    initialize as from termination_by decreasing_by decreasing_trivial match_syntax quotation
    while repeat loop break continue else_if inferInstance inferInstanceAs where finally
    letI haveI let_fun recursion_by implemented_by coinductive public meta module all
    nonrec add_decl_doc assert_not_exists assert_not_imported init_quot recommended_spelling
    register_error_explanation register_tactic_tag with_weak_namespace docs_to_verso
    end_local_scope tactic_extension tactic_alt tactic_tag tactic_name binder_predicate
    dbg_trace idbg let_expr match_expr let_λ let_delayed let_tmp mdata no_index nofun
    show_term_elab coinductive_fixpoint inductive_fixpoint partial_fixpoint StateRefT
    leading_parser trailing_parser logNamedError logNamedErrorAt logNamedWarning
    logNamedWarningAt throwNamedError throwNamedErrorAt mut λ
""".split())


def _is_valid_lean_atom(name: Any) -> bool:
    return (isinstance(name, str) and _LEAN_PROP_ATOM_RE.fullmatch(name) is not None
            and name not in _LEAN_RESERVED_ATOMS and not _FORBIDDEN_TARGET_A_CORE.search(name))


def _strip_lean_comments(source: str) -> str:
    return lean_witness.strip_lean_comments(source)


def _extract_lean_imports(
    stripped_source: str, allowed_imports: frozenset[str],
) -> tuple[list[str], str | None]:
    found, error = lean_witness.extract_lean_imports(stripped_source, allowed_imports)
    ordered = [m for m in _IMPORT_ORDER if m in found]
    return ordered + [m for m in found if m not in ordered], error


def _norm_key(text: Any) -> str:
    return re.sub(r"[\s_.\-«»()]", "", str(text or "")).casefold()


_OPERATOR_ALIASES = {"<=": "≤", ">=": "≥", "!=": "≠", "->": "→", "<->": "↔"}
_TYPE_TOKEN_RE = re.compile(r"«[^«»\r\n]+»|\w+'*|<->|<=|>=|!=|->|\S")


def _type_key(text: str) -> tuple[str, ...]:
    return tuple(_OPERATOR_ALIASES.get(t, t) for t in _TYPE_TOKEN_RE.findall(text))


_same_ir = ir.same_ir


def _safe_ident(raw: str, prefix: str = "V_commit_") -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not cleaned:
        cleaned = "item"
    return f"{prefix}{cleaned}"


@dataclass(frozen=True)
class BinderSpec:
    binder: str
    role: str
    expected_type: str
    op_aliases: frozenset[str]


@dataclass(frozen=True)
class TheoremSpec:
    spec_id: str
    target_lib: str
    lean_thm: str
    en_thm: str
    allowed_axioms: frozenset[str]
    aliases: frozenset[str]
    binders: tuple[BinderSpec, ...]
    supports_finite_refutation: bool = False
    module: str = ""
    builtin_spec_id: str | None = None
    is_dynamic_manifest: bool = False
    manifest_entry: Mapping[str, Any] | None = None
    execution_class: str = "wasm_pure"


_THEOREM_SPEC_LIST: tuple[TheoremSpec, ...] = (
    TheoremSpec(
        spec_id="quotient_blindness",
        builtin_spec_id="quotient_blindness",
        target_lib=CORE_LIBRARY,
        lean_thm="Daoli.Target.«同盲不可两全»",
        en_thm="Daoli.EN.Target.quotient_blindness_no_exact_cert",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "quotientblindness",
                "同盲不可两全",
                "daolitarget同盲不可两全",
                "daolientargetquotientblindnessnoexactcert",
                "agreerefutesclosedcert",
                "quotientblindnessnoexactcert",
            }
        ),
        binders=(
            BinderSpec(
                binder="hAgree",
                role="agree",
                expected_type="同[R] u₁ u₂",
                op_aliases=frozenset({"agree", "同", "r", "rel", "relat", "hagree"}),
            ),
            BinderSpec(
                binder="hYes",
                role="pred_yes",
                expected_type="P u₁",
                op_aliases=frozenset({"p", "pred", "predat", "at", "pat", "hyes", "yes"}),
            ),
            BinderSpec(
                binder="hNo",
                role="pred_no",
                expected_type="¬ P u₂",
                op_aliases=frozenset({"not", "notp", "hno", "no"}),
            ),
            BinderSpec(
                binder="hClosed",
                role="closed",
                expected_type="闭[R] C",
                op_aliases=frozenset({"closed", "modalclosed", "closedrp", "hclosed"}),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="competing_clocks_iff",
        builtin_spec_id="competing_clocks_iff",
        target_lib=CORE_LIBRARY,
        lean_thm="Daoli.Target.«察转早于三限»",
        en_thm="Daoli.EN.Target.reflective_competing_clocks_iff",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "察转早于三限",
                "clocksiff",
                "competingclocks",
                "competingclocksiff",
                "reflectivecompetingclocksiff",
                "daolitarget察转早于三限",
                "daolientargetreflectivecompetingclocksiff",
            }
        ),
        binders=(),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="coupled_pair_scale",
        builtin_spec_id="coupled_pair_scale",
        target_lib=CORE_LIBRARY,
        lean_thm="Daoli.Target.«偶环中和守核_泛»",
        en_thm="Daoli.EN.Target.cyclic_pair_scale_invariant",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "偶环中和守核泛",
                "cyclicpairscaleinvariant",
                "coupledpairscale",
                "coupledpair",
                "weightedcoupledpair",
                "daolitarget偶环中和守核泛",
                "daolientargetcyclicpairscaleinvariant",
            }
        ),
        binders=(
            BinderSpec(
                binder="hI",
                role="interchange",
                expected_type="Interchange M",
                op_aliases=frozenset({"interchange", "hinterchange", "hi"}),
            ),
            BinderSpec(
                binder="hRC",
                role="right_cancellative",
                expected_type="RightCancellative M",
                op_aliases=frozenset({"rightcancellative", "hrightcancellative", "hrc", "rc"}),
            ),
            BinderSpec(
                binder="hCyclicNeutral",
                role="cyclic_neutral",
                expected_type="∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) → draw₁ +[M] draw₂ ≤[M] supply₁ +[M] supply₂",
                op_aliases=frozenset(
                    {
                        "cyclicneutral",
                        "hcyclicneutral",
                        "weightedcyclicneutral",
                        "hweightedcyclicneutral",
                        "neutral",
                        "drawlesupply",
                        "allowedneutral",
                    }
                ),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="anti_ranking",
        builtin_spec_id="anti_ranking",
        target_lib=CORE_LIBRARY,
        lean_thm="Daoli.Target.«错局无全序»",
        en_thm="Daoli.EN.Target.total_refutes_crossed_relations",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "错局无全序",
                "antiranking",
                "totalrefutescrossedrelations",
                "daolitarget错局无全序",
            }
        ),
        binders=(
            BinderSpec(
                binder="leTotal",
                role="total_preorder",
                expected_type="∀ x y, le x y ∨ le y x",
                op_aliases=frozenset({"letotal", "total", "totalpreorder"}),
            ),
            BinderSpec(
                binder="hCross1",
                role="crossed_1",
                expected_type="live c a ∧ ¬ live c b",
                op_aliases=frozenset({"hcross1", "crossed1", "cross1"}),
            ),
            BinderSpec(
                binder="hCross2",
                role="crossed_2",
                expected_type="live d b ∧ ¬ live d a",
                op_aliases=frozenset({"hcross2", "crossed2", "cross2"}),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="diagonal_incomplete",
        builtin_spec_id="diagonal_incomplete",
        target_lib=CORE_LIBRARY,
        lean_thm="Becoming.Kernel.Diagonal.Unfolds.incomplete",
        en_thm="Becoming.Kernel.Diagonal.Unfolds.incomplete",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "diagonal",
                "diagonalunfolds",
                "unfoldsincomplete",
                "becomingkerneldiagonalunfoldsincomplete",
                "incomplete",
            }
        ),
        binders=(
            BinderSpec(
                binder="hUnfolds",
                role="diagonal_unfolds",
                expected_type="Becoming.Kernel.Diagonal.Unfolds same f φ",
                op_aliases=frozenset({"diagonalunfolds", "unfolds", "hunfolds"}),
            ),
            BinderSpec(
                binder="hMoves",
                role="moves",
                expected_type="Becoming.Kernel.Diagonal.Moves same f",
                op_aliases=frozenset({"moves", "hmoves"}),
            ),
        ),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="diagonal_claims_incomplete",
        builtin_spec_id="diagonal_claims_incomplete",
        target_lib=CORE_LIBRARY,
        lean_thm="Daoli.Target.«自指无全言»",
        en_thm="Daoli.EN.Target.diagonal_unfolds_incomplete",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "自指无全言",
                "claimsincomplete",
                "diagonalunfoldsincomplete",
                "daolitarget自指无全言",
                "daolientargetdiagonalunfoldsincomplete",
            }
        ),
        binders=(),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="param_indep",
        builtin_spec_id="param_indep",
        target_lib=CORE_LIBRARY,
        lean_thm="Daoli.Target.«独不推义»",
        en_thm="Daoli.EN.Target.param_indep_cannot_entail_dep",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "独不推义",
                "paramindep",
                "paramindepcannotentail",
                "paramindepcannotentaildep",
                "daolitarget独不推义",
            }
        ),
        binders=(
            BinderSpec(
                binder="hInd",
                role="param_indep",
                expected_type="Becoming.Kernel.Modal.ParamIndep law",
                op_aliases=frozenset({"paramindep", "hind", "ind"}),
            ),
            BinderSpec(
                binder="hHold",
                role="law_holds",
                expected_type="law d v",
                op_aliases=frozenset({"lawholds", "hhold", "holds"}),
            ),
            BinderSpec(
                binder="hFail",
                role="target_fails",
                expected_type="¬ Target d v₀",
                op_aliases=frozenset({"targetfails", "hfail", "fails"}),
            ),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="cross_species_way",
        builtin_spec_id="cross_species_way",
        target_lib=WAY_LIBRARY,
        lean_thm="Daoli.Target.Way.«跨种同道收敛»",
        en_thm="Daoli.EN.TargetWay.cross_species_way_converges",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "跨种同道收敛",
                "见道跨种同道收敛",
                "crossspecies",
                "crossspecieswayconverges",
                "standpoint",
                "daolitargetway跨种同道收敛",
                "daolientargetwaycrossspecieswayconverges",
            }
        ),
        binders=(
            BinderSpec("hInit", "hinit", "«见道».«道» F x₀", frozenset({"hinit", "init", "dao"})),
            BinderSpec("hPass", "hpass", "∀ i, «见道».«痛痒穿透» F (Z i) (M i)", frozenset({"hpass", "pass", "passthrough", "痛痒穿透"})),
            BinderSpec("hObsCompat", "hobscompat", "∀ i x y, Daoli.Target.Way.«同观» obs_rel i x y → (M i).«观» x = (M i).«观» y", frozenset({"hobscompat", "obscompat"})),
            BinderSpec("hRelEdge", "hreledge", "∀ x y, rel x y → F.«缘» x y", frozenset({"hreledge", "reledge"})),
            BinderSpec("hCov", "coverage", "∀ g, ∃ q, Becoming.WithinClosure rel (center q) g", frozenset({"hcov", "coverage", "cov"})),
            BinderSpec("hSub", "subtrue", "∀ p, Becoming.SubTrue (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p)", frozenset({"hsub", "subtrue"})),
            BinderSpec("hNoSelfOther", "standpointinvariant", "Becoming.StandpointInvariant sig", frozenset({"hnoselfother", "standpointinvariant", "noselfother"})),
            BinderSpec("hPStep", "hpstep", "∀ s a t, P.step s a t → F.«缘» s t", frozenset({"hpstep", "pstep"})),
            BinderSpec("hProjInit", "hprojinit", "π c₀ = x₀", frozenset({"hprojinit", "projinit"})),
            BinderSpec("hQStep", "hqstep", "∀ c₁ b c₂, Q.step c₁ b c₂ → F.«缘» (π c₁) (π c₂)", frozenset({"hqstep", "qstep"})),
            BinderSpec("hOpen", "openfuture", "ConstructiveSynthesis.ReflectiveCapture.OpenFuture P targets x₀", frozenset({"hopen", "openfuture"})),
            BinderSpec("hRev", "revocable", "Daoli.Native.«可撤» P Q π x₀ c₀", frozenset({"hrev", "revocable", "可撤"})),
        ),
        supports_finite_refutation=True,
    ),
    TheoremSpec(
        spec_id="dv_gap_eq_kl",
        builtin_spec_id="dv_gap_eq_kl",
        target_lib=PERIPHERY_LIBRARY,
        lean_thm="ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl",
        en_thm="Daoli.EN.TargetPeriphery.dv_gap_eq_kl",
        allowed_axioms=STANDARD_AXIOMS,
        aliases=frozenset(
            {
                "险差即熵",
                "dvgapeqkl",
                "operationalspacedvgapeqkl",
                "operationalspacedonskervaradhandvgapeqkl",
                "probabilitycoredonskervaradhandvgapeqkl",
                "daolitargetperiphery险差即熵",
                "daolientargetperipherydvgapeqkl",
                "continuousperiphery",
            }
        ),
        binders=(
            BinderSpec("hπ", "is_full_support_prior", "ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π", frozenset({"isfullsupportprior", "fullsupport", "hpi", "hπ"})),
            BinderSpec("hq", "is_simplex_dist", "ProbabilityCore.DonskerVaradhan.IsSimplexDist S q", frozenset({"issimplexdist", "simplex", "hq"})),
            BinderSpec("hθ", "pos_theta", "0 < θ", frozenset({"lt", "gt", "postheta", "htheta", "hθ"})),
        ),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="umegaki_dpi_kraus",
        builtin_spec_id="umegaki_dpi_kraus",
        target_lib=PERIPHERY_LIBRARY,
        lean_thm="UmegakiDPI.umegakiRelEnt_dpi_kraus",
        en_thm="Daoli.EN.TargetPeriphery.umegakiRelEnt_dpi_kraus",
        allowed_axioms=STANDARD_AXIOMS,
        aliases=frozenset(
            {
                "umegakirelentdpikraus",
                "umegakidpiumegakirelentdpikraus",
                "daolitargetperipheryumegakirelentdpikraus",
                "daolientargetperipheryumegakirelentdpikraus",
            }
        ),
        binders=(
            BinderSpec(
                "hsupp",
                "support_le",
                "UmegakiDPI.SupportLe ρ.mat σ.mat",
                frozenset({"supportle", "hsupp", "supp"}),
            ),
        ),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="residual_passthrough",
        builtin_spec_id="residual_passthrough",
        target_lib=PERIPHERY_LIBRARY,
        lean_thm="SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground",
        en_thm="Daoli.EN.TargetPeriphery.residual_passthrough_contracts_and_tracks_moving_ground",
        allowed_axioms=STANDARD_AXIOMS,
        aliases=frozenset(
            {
                "residualpassthroughcontractsandtracksmovingground",
                "symbolicflowresidualpassthroughcontractsandtracksmovingground",
                "daolitargetperipheryresidualpassthroughcontractsandtracksmovingground",
                "daolientargetperipheryresidualpassthroughcontractsandtracksmovingground",
            }
        ),
        binders=(
            BinderSpec("hStepPos", "step_pos", "0 < η * (1 - lam)", frozenset({"hsteppos", "steppos"})),
            BinderSpec("hStepLeOne", "step_le_one", "η * (1 - lam) ≤ 1", frozenset({"hstepleone", "stepleone"})),
            BinderSpec("hDrift", "drift_bound", "∀ t : Nat, |target (t + 1) - target t| ≤ Δ", frozenset({"hdrift", "drift", "driftbound"})),
            BinderSpec("hRadius", "radius_bound", "Δ ≤ R_track * (η * (1 - lam))", frozenset({"hradius", "radius", "radiusbound"})),
            BinderSpec("hInit", "init_bound", "|θ₀ - target 0| ≤ R_track", frozenset({"hinit", "initbound", "init"})),
        ),
        supports_finite_refutation=False,
    ),
)

KNOWN_THEOREM_SPECS: dict[str, TheoremSpec] = {
    spec.spec_id: spec for spec in _THEOREM_SPEC_LIST
}

_ALIAS_INDEX: dict[str, TheoremSpec] = {
    alias: spec
    for spec in _THEOREM_SPEC_LIST
    for alias in (spec.aliases | {_norm_key(spec.spec_id)})
}


def _manifest_entry_aliases(entry: Mapping[str, Any], *, canonical: bool = False) -> frozenset[str]:
    vals: list[str] = []
    fields = ("id", "wen_name", "en_name")
    if canonical:
        fields += ("spec_id", "decl", "en_decl", "upstream_decl")
    for k in fields:
        v = entry.get(k)
        if v:
            vals.append(str(v))
    for a in entry.get("aliases", ()):
        if a:
            vals.append(str(a))
    return frozenset(_norm_key(v) for v in vals if _norm_key(v))


def _find_builtin_spec_for_entry(entry: Mapping[str, Any]) -> TheoremSpec | None:
    # Only canonical default registrations may select a specialized builtin emitter.
    # New entries, even for a known declaration, must check their own explicit type.
    from .prc_surface import _entry_from_dict
    canonical_rows = (ir.load_exact_json_file(DEFAULT_IMPORT_MANIFEST_PATH).get("entries", ())
                      if DEFAULT_IMPORT_MANIFEST_PATH.is_file() else ())
    normalized = _entry_from_dict(entry).to_dict()
    if not any(str(row.get("id")) == str(entry.get("id"))
               and _same_ir(_entry_from_dict(row).to_dict(), normalized) for row in canonical_rows):
        return None
    decl_norms = {
        _norm_key(entry.get("decl")),
        _norm_key(entry.get("en_decl")),
        _norm_key(entry.get("upstream_decl")),
    } - {""}
    for base in _THEOREM_SPEC_LIST:
        if _norm_key(base.lean_thm) in decl_norms or _norm_key(base.en_thm) in decl_norms:
            return base
    spec_key = str(entry.get("spec_id") or entry["id"])
    return KNOWN_THEOREM_SPECS.get(spec_key)


def _validate_repo_module(module: str) -> str:
    """Only clean identifiers in the explicitly supported repository module families."""
    if not isinstance(module, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", module):
        raise ValueError(f"Invalid Lean module identifier: {module!r}")
    root = module.split(".", 1)[0]
    if not (
        module in {CORE_LIBRARY, WAY_LIBRARY, PERIPHERY_LIBRARY, "DaoliDSL"}
        or root in {"OperationalSpace", "Becoming", "SeeingTheWay", "UmegakiDPI", "SymbolicFlow"}
    ):
        raise ValueError(f"Unauthorized repository module: {module!r}")
    return module


def _manifest_entry_to_theorem_spec(entry: Mapping[str, Any]) -> TheoremSpec:
    _validate_repo_module(str(entry.get("module", CORE_LIBRARY)))
    entry_id = str(entry["id"])
    base = _find_builtin_spec_for_entry(entry)
    extra_aliases = _manifest_entry_aliases(entry, canonical=base is not None)
    if base is not None:
        return replace(
            base,
            aliases=base.aliases | extra_aliases,
            module=str(entry.get("module") or base.module),
            manifest_entry=dict(entry),
            execution_class=str(
                entry.get("execution_class")
                or ("host_lean_only" if base.allowed_axioms else "wasm_pure")
            ),
        )

    mod = str(entry.get("module", CORE_LIBRARY))
    is_std3 = (
        mod == PERIPHERY_LIBRARY
        or str(entry.get("stratum", "")) == "S1/Std3"
        or str(entry.get("axiom_profile", "")) == "standard"
        or bool(entry.get("noncomputable", False))
    )
    if mod in {CORE_LIBRARY, WAY_LIBRARY, PERIPHERY_LIBRARY}:
        target_lib = mod
    else:
        target_lib = PERIPHERY_LIBRARY if is_std3 else CORE_LIBRARY
    allowed_axioms = STANDARD_AXIOMS if (is_std3 or target_lib == PERIPHERY_LIBRARY) else frozenset()
    lean_thm = str(entry.get("upstream_decl") or entry["decl"])
    en_thm = str(entry.get("en_decl") or lean_thm)

    req_premises = [str(p) for p in entry.get("required_premises", ())]

    binders: list[BinderSpec] = []
    for idx, req in enumerate(req_premises):
        row = _required_telescope_binder(entry, idx, req)
        binder_name = str(row["name"]) if row is not None else f"hPremise{idx + 1}"
        if any(b.binder == binder_name for b in binders):
            raise ValueError(f"Duplicate required manifest binder: {binder_name!r}")
        binders.append(BinderSpec(binder_name, "manifest_premise",
                                  str(row["type"]) if row is not None and req == binder_name else req,
                                  frozenset({_norm_key(binder_name)})))

    exec_cls = str(
        entry.get("execution_class")
        or ("host_lean_only" if allowed_axioms else "wasm_pure")
    )
    return TheoremSpec(
        spec_id=entry_id,
        target_lib=target_lib,
        lean_thm=lean_thm,
        en_thm=en_thm,
        allowed_axioms=allowed_axioms,
        aliases=extra_aliases | {_norm_key(entry_id)},
        binders=tuple(binders),
        supports_finite_refutation=("target_b" in entry.get("supported_backends", ())),
        module=mod,
        is_dynamic_manifest=True,
        manifest_entry=dict(entry),
        execution_class=exec_cls,
    )


def _load_manifest_entries(
    manifest: Any = None,
    bundle: PrcBundle | None = None,
) -> list[dict[str, Any]]:
    data_default = (ir.load_exact_json_file(DEFAULT_IMPORT_MANIFEST_PATH).get("entries", ())
                    if DEFAULT_IMPORT_MANIFEST_PATH.is_file() else ())
    canonical_ids = {row["id"] for row in data_default}
    entries = [dict(row) for row in data_default]

    if manifest is not None:
        if isinstance(manifest, (str, Path)):
            p = Path(manifest)
            if p.is_file():
                data = ir.load_exact_json_file(p)
                entries.extend(dict(row) for row in data.get("entries", ()))
        elif isinstance(manifest, Mapping):
            entries.extend(dict(row) for row in manifest.get("entries", ()))
        elif hasattr(manifest, "entries") and callable(manifest.entries):
            entries.extend(e.to_dict() if hasattr(e, "to_dict") else dict(e) for e in manifest.entries())
        elif isinstance(manifest, Sequence) and not isinstance(manifest, (str, bytes)):
            entries.extend(dict(row) for row in manifest)

    from .prc_surface import _entry_from_dict

    reserved = set(_ALIAS_INDEX) | {_norm_key(key) for key in KNOWN_THEOREM_SPECS}
    canonical_count = len(data_default)
    deduped: dict[str, dict[str, Any]] = {}
    for i, row in enumerate(entries):
        row = _entry_from_dict(row).to_dict()
        rid = row["id"]
        if rid in deduped:
            if not _same_ir(row, deduped[rid]) or rid not in canonical_ids:
                raise ValueError(f"Conflicting manifest entry: {rid}")
            continue
        keys = _manifest_entry_aliases(row, canonical=i < canonical_count)
        if i >= canonical_count and (keys & reserved or not _norm_key(rid)):
            raise ValueError(f"Manifest routing collision or invalid id: {rid!r}")
        reserved.update(keys)
        deduped[rid] = row

    if bundle is not None and bundle.metadata.get("manifest_entry") is not None:
        meta_entry = bundle.metadata["manifest_entry"]
        if not isinstance(meta_entry, Mapping) or "id" not in meta_entry:
            raise ValueError("metadata.manifest_entry must be a registered manifest entry")
        row = _entry_from_dict(meta_entry).to_dict()
        rid = str(row["id"])
        if rid not in deduped or not _same_ir(row, deduped[rid]):
            raise ValueError(f"Untrusted or unregistered metadata manifest_entry: {rid!r}")
    return list(deduped.values())


def load_manifest_theorem_specs(
    manifest: Any = None,
    bundle: PrcBundle | None = None,
) -> tuple[dict[str, TheoremSpec], dict[str, TheoremSpec]]:
    """Dynamically load manifest entries alongside built-in `KNOWN_THEOREM_SPECS`."""
    specs_by_id: dict[str, TheoremSpec] = dict(KNOWN_THEOREM_SPECS)
    alias_index: dict[str, TheoremSpec] = dict(_ALIAS_INDEX)

    for entry in _load_manifest_entries(manifest=manifest, bundle=bundle):
        spec = _manifest_entry_to_theorem_spec(entry)
        specs_by_id[spec.spec_id] = spec
        for alias in spec.aliases:
            previous = alias_index.get(alias)
            # The shipped diagonal_incomplete registration names a different
            # theorem from the legacy opcode. Explicit registration IDs resolve below.
            if previous is None or previous.spec_id == spec.spec_id:
                alias_index[alias] = spec
            elif spec.is_dynamic_manifest:
                raise ValueError(f"Manifest alias collision: {alias!r}")
    return specs_by_id, alias_index


def _selected_context(bundle: PrcBundle, kind: type, selector: str, *, carrier: str | None = None):
    keys = ("system_id", "sys_id") if selector in {"system_id", "sys_id"} else (selector,)
    selectors = ir.validate_bundle_selectors(bundle)
    selected = next((selectors[k] for k in keys if k in selectors), None)
    candidates = [selected] if selected is not None else [d for d in bundle.declarations if isinstance(d, kind)]
    if carrier is not None:
        candidates = [d for d in candidates if d.carrier.get("kind") == carrier]
    return candidates[0] if len(candidates) == 1 else None


def _find_target_decl(bundle: PrcBundle) -> LawDecl | ClaimDecl | PairDecl | None:
    selectors = ir.validate_bundle_selectors(bundle)
    if "pair_id" in selectors and not selectors.keys() & {"law_id", "claim_id", "target_claim_id"}:
        return selectors["pair_id"]
    obligation = ir.select_obligation_decl(bundle)
    if obligation is not None:
        return obligation
    pairs = [d for d in bundle.declarations if isinstance(d, PairDecl)]
    if len(pairs) > 1:
        raise ValueError("Ambiguous pair target: provide an explicit selector")
    return next(iter(pairs), None)


def _check_theorem_stratum(stratum, spec):
    entry = spec.manifest_entry or {}
    if stratum == "S1/0ax" and (
        spec.allowed_axioms or spec.target_lib == PERIPHERY_LIBRARY
        or entry.get("stratum") == "S1/Std3" or entry.get("noncomputable")
    ):
        raise ir.PrcCompileError(ir.COMPILE_ERR_STRATUM, "The selected theorem exceeds the declared S1/0ax profile")


def resolve_theorem_target(
    bundle: PrcBundle,
    decl: LawDecl | ClaimDecl | PairDecl | None = None,
    *,
    manifest: Any = None,
) -> dict[str, Any]:
    """Resolve the Target A theorem specification, target Lean library, and axiom profile."""
    if decl is None:
        decl = _find_target_decl(bundle)
    specs, alias_index = load_manifest_theorem_specs(manifest=manifest, bundle=bundle)

    candidates: list[str] = []
    q = bundle.query
    for key in ("theorem", "law", "kind", "schema", "query_kind"):
        if key in q and q[key] is not None:
            candidates.append(str(q[key]))
    if decl is not None:
        candidates.append(decl.id)
        if isinstance(decl, (LawDecl, ClaimDecl)):
            conc = decl.conclusion
            if isinstance(conc, Mapping) and "op" in conc:
                candidates.append(str(conc["op"]))
        if isinstance(decl, PairDecl):
            candidates.append("coupled_pair_scale")
    if isinstance(bundle.raw.get("core_law"), str):
        candidates.append(bundle.raw["core_law"])

    registered = {s.manifest_entry["id"]: s for s in specs.values() if s.manifest_entry}
    entry_id = q.get("manifest_entry_id")
    meta = bundle.metadata.get("manifest_entry")
    if entry_id is None and "theorem" in q and meta and q["theorem"] in (
            meta.get("decl"), meta.get("en_decl"), meta.get("upstream_decl")):
        entry_id = meta["id"]
    matched = None
    if entry_id is not None:
        if meta is not None and entry_id != meta["id"]:
            raise ValueError("Manifest entry selector conflicts with metadata.manifest_entry")
        if not isinstance(entry_id, str) or entry_id not in registered:
            raise ValueError(f"Unknown manifest entry: {entry_id!r}")
        matched = registered[entry_id]
        entry = matched.manifest_entry
        if "theorem" in q and _norm_key(q["theorem"]) not in (
            matched.aliases | {_norm_key(entry[k]) for k in ("decl", "en_decl", "upstream_decl") if entry.get(k)}
        ):
            raise ValueError("Theorem conflicts with the selected manifest entry")
    elif "theorem" in q:
        name = q["theorem"]
        if not isinstance(name, str) or not name:
            raise ValueError("query.theorem requires a nonempty name")
        matched = registered.get(name) or alias_index.get(_norm_key(name))
        if matched is None:
            matches = [s for s in registered.values() if name in {
                s.manifest_entry.get(k) for k in ("decl", "en_decl", "upstream_decl")}]
            if len(matches) > 1:
                raise ValueError("Ambiguous proof term: select a manifest_entry_id")
            matched = matches[0] if matches else None
    else:
        matched = next((alias_index[_norm_key(c)] for c in candidates
                        if _norm_key(c) in alias_index), None)

    # Fall back to Periphery detection if any SysDecl/LawDecl marks S1/Std3 or realPeriphery
    if matched is None:
        system = _selected_context(bundle, SysDecl, "system_id")
        is_periphery = (system is not None and (
            system.is_continuous_periphery or system.scale_sort == "realPeriphery"
        )) or (isinstance(decl, (LawDecl, ClaimDecl)) and decl.stratum == "S1/Std3")
        if is_periphery:
            return {
                "spec": None,
                "target_lib": PERIPHERY_LIBRARY,
                "allowed_axioms": STANDARD_AXIOMS,
                "resolved_theorem": str(q.get("theorem", "")),
            }
        return {
            "spec": None,
            "target_lib": CORE_LIBRARY,
            "allowed_axioms": frozenset(),
            "resolved_theorem": str(q.get("theorem", "")),
        }

    if isinstance(decl, (LawDecl, ClaimDecl)):
        _check_theorem_stratum(decl.stratum, matched)
    return {
        "spec": matched,
        "target_lib": matched.target_lib,
        "allowed_axioms": matched.allowed_axioms,
        "resolved_theorem": matched.lean_thm,
    }


def _conclusion_matches_spec(bundle: PrcBundle, law: LawDecl | ClaimDecl | PairDecl, spec: TheoremSpec) -> bool:
    from .prc_surface import _manifest_conclusion_matches

    if isinstance(law, PairDecl):
        conc = law.raw.get("conclusion")
        if conc is None or conc == {}:
            return not spec.is_dynamic_manifest and spec.builtin_spec_id == "coupled_pair_scale"
    else:
        if law.raw.get("expr") is not None:
            return False
        conc = law.conclusion
    if not isinstance(conc, Mapping):
        return False
    entry = spec.manifest_entry or {}
    if _manifest_conclusion_matches(conc, entry):
        return True
    # Legacy IR uses theorem/schema opcodes as explicit shorthand references.
    op = str(conc.get("op", ""))
    if set(conc) == {"op"} and _norm_key(op) in spec.aliases | {_norm_key(spec.spec_id)}:
        return True
    if spec.is_dynamic_manifest:
        return False
    if spec.builtin_spec_id == "competing_clocks_iff":
        if op == "iff" and set(conc) == {"op", "left", "right"}:
            left, right = conc.get("left", {}), conc.get("right", {})
            return (isinstance(left, Mapping) and isinstance(right, Mapping)
                    and set(left) == {"op", "clocks"} and set(right) == {"op", "clocks"}
                    and left["op"] == "exists_escape" and right["op"] == "window_open"
                    and isinstance(left["clocks"], str) and _same_ir(left["clocks"], right["clocks"])
                    and ("system_id" not in bundle.query or left["clocks"] == bundle.query["system_id"]))
        return False
    if spec.builtin_spec_id == "diagonal_incomplete":
        return conc == {"op": "forall_stage_unsaid_gap"}
    if spec.builtin_spec_id == "cross_species_way":
        return conc in ({"op": "SeeingTheWayBundle"}, {"op": "TenConjunctionWay"})
    if spec.builtin_spec_id == "dv_gap_eq_kl":
        return conc == {"op": "eq", "left": "riskSensitiveValue S π ℓ θ - dvObjective S π ℓ θ q",
                        "right": "(1 / θ) * divergence S q (tiltedLaw S π ℓ θ)"}
    return False


_is_prop_ast = ir.is_prop_ast


def _required_telescope_binder(entry: Mapping[str, Any], index: int, req: str) -> Mapping[str, Any] | None:
    telescope = entry.get("telescope", ())
    required_type = _type_key(req)
    accepted_types = {required_type}
    # The DV manifest uses these two registered, unqualified predicate heads.
    # Qualify only the head; all argument tokens must be identical.
    if required_type and required_type[0] in {"IsFullSupportPrior", "IsSimplexDist"}:
        accepted_types.add(("OperationalSpace", ".", "DonskerVaradhan", ".", *required_type))
        accepted_types.add(("ProbabilityCore", ".", "DonskerVaradhan", ".", *required_type))
    candidates = [t for t in telescope if _type_key(t["type"]) in accepted_types]
    if not candidates:
        # A proposition parameter P : Prop still requires a witness of P.
        candidates = [t for t in telescope if req == t["name"] and _type_key(t["type"]) != ("Prop",)]

    templates = entry.get("ir_premises", ())
    if index < len(templates):
        template = templates[index]
        hint_keys = ["binder", "id"]
        if template.get("op") != "call":
            hint_keys.append("name")
        # A required type with no telescope witness creates this explicit binder
        # in the rendered signature. A template may already name it.
        generated = f"hPremise{index + 1}"
        if not candidates and all(t["name"] != generated for t in telescope):
            if all(template[key] == generated for key in hint_keys if key in template):
                return None
        for key in hint_keys:
            if key in template:
                candidates = [t for t in candidates if t["name"] == template[key]]
                if not candidates:
                    raise ValueError(f"Manifest {key} {template[key]!r} conflicts with required premise {req!r}")
    if len(candidates) == 1:
        return candidates[0]
    if candidates:
        prior = entry.get("required_premises", ())[:index]
        occurrence = sum(_type_key(r) == required_type for r in prior)
        if occurrence < len(candidates):
            return candidates[occurrence]
    return None


def _elaborate_prop_aliases(
    node: Mapping[str, Any], aliases: Mapping[str, Any] | Sequence[tuple[str, str, tuple[str, ...]]],
    params: Mapping[str, Any],
    declarations: Any = (),
) -> tuple[dict[str, Any], list[str]]:
    """Elaborate sequential local proposition aliases without reparsing the authored AST."""
    def valid_name(name: Any) -> str:
        if not _is_valid_lean_atom(name):
            raise ValueError(f"Invalid propositional atom: {name!r}")
        return name

    ordered = []
    for name, typ in params.items():
        valid_name(name)
        if typ not in ("Prop", "Any"):
            raise ValueError(f"Propositional parameter {name!r} has non-Prop type {typ!r}")
        ordered.append(name)
    if isinstance(declarations, Mapping):
        declared = dict(declarations)
    else:
        declared = {d.id: d for d in declarations}
    expanded: dict[str, dict[str, Any]] = {}
    bindings = (list(aliases.items()) if isinstance(aliases, Mapping)
                else [(name, ref) for name, ref, _ in aliases])
    pending = {name for name, _ in bindings}

    def expand(n: Mapping[str, Any]) -> dict[str, Any]:
        bound = frozenset(params) | expanded.keys()
        n = ir.normalize_prop_ast(n, bound=bound)
        if not _is_prop_ast(n, bound=bound):
            raise ValueError("Alias/body is not a proposition")
        op = n["op"]
        if op == "atom":
            name = str(n["name"])
            if name in expanded:
                return dict(expanded[name])
            if name in pending and name not in params:
                raise ValueError(f"Cyclic or unresolved sequential alias: {name!r}")
            valid_name(name)
            if name not in params and name in declared:
                raise ValueError(f"Declaration {name!r} is not a local Prop parameter")
            return {"op": "atom", "name": name}
        if op == "bool":
            return {"op": "bool", "value": n["value"]}
        if op == "not":
            return {"op": op, "arg": expand(n["arg"])}
        if op == "pre_imp":
            return {"op": op, "premises": [expand(p) for p in n["premises"]],
                    "conclusion": expand(n["conclusion"])}
        return {"op": op, "left": expand(n["left"]), "right": expand(n["right"])}

    for name, value in bindings:
        valid_name(name)
        if isinstance(value, Mapping) and "ref" in value:
            value = value["ref"]
        if isinstance(value, str):
            value = ({"op": "atom", "name": value} if _is_valid_lean_atom(value) or value in ir._BOOL_LITERALS
                     else ir.parse_prop_expr(value, bound=frozenset(params) | expanded.keys()))
        expanded[name] = expand(value)
        pending.discard(name)
    result = expand(node)
    ordered.extend(a for a in _collect_prop_atoms(result) if a not in ordered)
    return result, ordered


def _render_manifest_signature(entry: Mapping[str, Any]) -> tuple[str, str]:
    """Render the manifest's independent type claim and an ordered theorem application."""
    ident = f"(?:{ir._QUALIFIED_PART_RE.pattern})"
    decl = str(entry.get("upstream_decl") or entry.get("decl", ""))

    def safe_fragment(value: Any) -> str:
        if not isinstance(value, str) or any(ord(c) < 32 or ord(c) in range(127, 160)
                                             or c in "\u2028\u2029" for c in value):
            raise ValueError(f"Invalid manifest Lean fragment: {value!r}")
        text = value.strip()
        if (not text or any(x in text for x in ("#", "/-", "-/", "--"))
                or _FORBIDDEN_TARGET_A_CORE.search(text)
                or _FORBIDDEN_TARGET_A_SYNTAX.search(text)
                or re.search(r"\b(?:import|namespace|section|end|set_option|command|example|theorem|lemma|def|abbrev|opaque|structure|inductive|class|instance|run_meta|run_elab)\b", text)):
            raise ValueError(f"Invalid manifest Lean fragment: {text!r}")
        return text

    for field in ("decl", "upstream_decl", "en_decl"):
        if entry.get(field) is not None:
            qualified = safe_fragment(entry[field])
            if re.fullmatch(ident + r"(?:\." + ident + r")*", qualified) is None:
                raise ValueError(f"Invalid manifest theorem identifier: {qualified!r}")
    if not decl:
        raise ValueError("Missing manifest theorem identifier")
    conclusion = safe_fragment(entry.get("conclusion_template", ""))
    rows: list[dict[str, str]] = []
    names: set[str] = set()

    def valid_binder(name: str) -> None:
        safe_fragment(name)
        if re.fullmatch(ident, name) is None or name in _LEAN_RESERVED_ATOMS:
            raise ValueError(f"Invalid manifest binder: {name!r}")

    def add(name: str, typ: str, kind: str) -> None:
        valid_binder(name)
        if name in names:
            raise ValueError(f"Invalid or duplicate manifest binder: {name!r}")
        if kind not in {"explicit", "implicit", "instance"}:
            raise ValueError(f"Invalid manifest binder kind: {kind!r}")
        names.add(name)
        rows.append({"name": name, "type": safe_fragment(typ), "kind": kind})

    for t in entry.get("telescope", ()):
        add(t.get("name", ""), t.get("type", ""), t.get("kind", "explicit"))
    for i, instance in enumerate(entry.get("instances", ())):
        if isinstance(instance, Mapping):
            typ = safe_fragment(instance.get("type", ""))
            name = instance.get("name", f"inst{i}")
        else:
            typ = safe_fragment(instance)
            name = f"inst{i}"
        valid_binder(name)
        if typ in names or any(_type_key(typ) == _type_key(t["type"]) for t in rows):
            continue
        # A proof constant is not a typeclass assumption.
        head = typ.split()[0].split(".")[-1] if typ.split() else ""
        if not head or not head[0].isupper() or " " not in typ:
            continue
        add(name, typ, "instance")
    for i, req in enumerate(entry.get("required_premises", ())):
        req = safe_fragment(req)
        if _required_telescope_binder(entry, i, req) is not None:
            continue
        add(f"hPremise{i + 1}", req, "explicit")
    lets = []
    for binding in entry.get("let_bindings", ()):
        binding = safe_fragment(binding).rstrip(";").strip()
        if re.fullmatch(r"let\s+" + ident + r"(?:\s*:[^;]+)?\s*:=\s*[^;]+", binding) is None:
            raise ValueError(f"Invalid manifest let binding: {binding!r}")
        lets.append(binding + "; ")
    brackets = {"explicit": ("(", ")"), "implicit": ("{", "}"), "instance": ("[", "]")}
    binders = []
    fun_binders = []
    for t in rows:
        left, right = brackets[t["kind"]]
        binders.append(f"{left}{t['name']} : {t['type']}{right}")
        fun_binders.append("{" + t["name"] + "}" if t["kind"] == "implicit" else t["name"])
    sig = "".join(lets) + conclusion
    decl_lean = ".".join(
        f"«{seg}»" if not seg.startswith("«") and any(ord(ch) >= 0x2E80 for ch in seg) else seg
        for seg in ir.split_qualified_parts(decl)
    )
    proof = "@" + decl_lean
    if rows:
        ident_tok_re = ir._QUALIFIED_PART_RE
        used_in_tail = set(ident_tok_re.findall(sig))
        pending_binders: list[str] = []
        for t in reversed(rows):
            name = t["name"]
            typ = t["type"]
            kind = t["kind"]
            if kind == "explicit" and name not in used_in_tail:
                if pending_binders:
                    sig = f"∀ {' '.join(pending_binders)}, {sig}"
                    pending_binders = []
                needs_parens = any(tok in typ for tok in ("∀", "→", "↔", "->", "<->", "∃", "let "))
                sig = f"({typ}) → {sig}" if needs_parens else f"{typ} → {sig}"
            else:
                left, right = brackets[kind]
                pending_binders.insert(0, f"{left}{name} : {typ}{right}")
            used_in_tail.update(ident_tok_re.findall(typ))
        if pending_binders:
            sig = f"∀ {' '.join(pending_binders)}, {sig}"
        proof = f"fun {' '.join(fun_binders)} => {proof} {' '.join(t['name'] for t in rows)}"
    return sig, proof


_QUOTIENT_BINDER_NAMES = {"hR": "hAgree", "hP1": "hYes", "hP2": "hNo", "hC": "hClosed"}
_STRUCTURED_PREMISES = frozenset({
    "bool", "not", "and", "or", "imp", "iff", "forall", "exists",
    "lt", "le", "gt", "ge", "eq", "ne", "call",
})


def _match_premise_binder(premise: Mapping[str, Any], spec: TheoremSpec,
                          used_binders: set[str], shadowed: Collection[str] = ()) -> str | None:
    """Return the unique unused binder whose registered premise matches this node."""
    from .prc_surface import _template_ir

    op = premise.get("op")
    if not isinstance(op, str):
        return None
    keys = set(premise)
    shadowed = {ir._name_key(name) for name in shadowed}
    names = {b.binder for b in spec.binders}
    aliases = (_QUOTIENT_BINDER_NAMES if not spec.is_dynamic_manifest
               and spec.builtin_spec_id == "quotient_blindness" else {})
    if op == "atom" and keys == {"op", "name"}:
        name = premise["name"]
    elif keys == {"op"}:
        name = op
    else:
        name = None
    if name is not None:
        if not isinstance(name, str):
            return None
        name = ir._name_key(name)
        if name in shadowed:
            return None
        binder = aliases.get(name, name)
        return binder if binder in names and binder not in used_binders and binder not in shadowed else None

    raw = op == "raw_premise"
    if raw:
        if not {"op", "text"} <= keys <= {"op", "text", "id", "binder"}:
            return None
        if not isinstance(premise["text"], str):
            return None
        if ir._name_key(premise["text"]) in shadowed:
            return None
        text = _type_key(premise["text"])
    elif op not in _STRUCTURED_PREMISES and keys != {"op", "args"}:
        return None

    entry = spec.manifest_entry or {}
    required = entry.get("required_premises", ())
    templates = entry.get("ir_premises", ())
    candidates = []
    for index, binder in enumerate(spec.binders):
        types = {binder.expected_type}
        if index < len(required):
            req = required[index]
            types.add(req)
            row = _required_telescope_binder(entry, index, req)
            if row:
                types.add(row["type"])
        if binder.binder in shadowed:
            continue
        if raw:
            if any(premise[k] != binder.binder for k in ("id", "binder") if k in premise):
                continue
            matches = (aliases.get(ir._name_key(premise["text"]), ir._name_key(premise["text"])) == binder.binder
                       or any(text == _type_key(t) for t in types))
        else:
            matches = index < len(templates) and _same_ir(premise, templates[index])
            if not matches and op in _STRUCTURED_PREMISES:
                matches = any(_same_ir(premise, _template_ir(t)) for t in types)
            if not matches and keys == {"op", "args"}:
                # Legacy IR may leave off enclosing namespaces on a predicate.
                for typ in types:
                    words = typ.split()
                    if (len(words) > 1 and re.fullmatch(r"[^\W\d]\w*(?:\.[^\W\d]\w*)*", op)
                            and (words[0] == op or words[0].endswith("." + op))
                            and _same_ir(words[1:], premise["args"])):
                        matches = True
                        break
        if matches and binder.binder not in used_binders:
            candidates.append(binder.binder)
    return candidates[0] if len(candidates) == 1 else None


def _query_law(bundle: PrcBundle) -> LawDecl:
    premises = bundle.query.get("premises", [])
    conclusion = bundle.query.get("conclusion", {})
    if isinstance(conclusion, bool):
        conclusion = {"op": "bool", "value": conclusion}
    if (not isinstance(conclusion, Mapping) or not isinstance(premises, (list, tuple))
            or any(not isinstance(p, Mapping) for p in premises)):
        raise ValueError("Query premises and conclusion require IR proposition nodes")
    return ir._parse_decl({"id": "query", "kind": "law", "premises": premises,
                           "conclusion": conclusion})


class _QueryOverride(ValueError):
    """A compiler obligation override, reported with the static rejection exit code."""


def _validate_query_obligation(bundle: PrcBundle, decl: LawDecl | ClaimDecl | PairDecl | None) -> None:
    sources = ir.query_selector_sources(bundle)
    envs = ([decl.raw["env"]] if decl is not None and "env" in decl.raw else [])
    envs.extend(source["env"] for source in sources if "env" in source)
    if envs and (not isinstance(envs[0], Mapping) or any(not _same_ir(envs[0], env) for env in envs[1:])):
        raise _QueryOverride("Conflicting query environments")
    if decl is None:
        return
    for source in sources:
        for key in ("premises", "conclusion", "expr"):
            if key not in source:
                continue
            authored = getattr(decl, key, decl.raw.get(key))
            if not _same_ir(authored, source[key], proposition=key in {"premises", "conclusion"}):
                detail = f"query.{key} conflicts with the authored declaration"
                if source is bundle.query and key in ("premises", "conclusion"):
                    raise ValueError(detail)
                raise _QueryOverride(detail)


def localize_missing_premises(
    bundle: PrcBundle,
    law: LawDecl | ClaimDecl | PairDecl | None = None,
    *,
    manifest: Any = None,
) -> dict[str, Any]:
    """Check submitted premises against the ordered dependent theorem telescope."""
    law = law or _find_target_decl(bundle)
    _validate_query_obligation(bundle, law)
    resolved = resolve_theorem_target(bundle, law, manifest=manifest)
    return _localize_obligation(bundle, law, resolved)


def _localize_obligation(bundle: PrcBundle, law: LawDecl | ClaimDecl | PairDecl | None,
                         resolved: Mapping[str, Any]) -> dict[str, Any]:
    spec: TheoremSpec | None = resolved["spec"]
    if spec is None:
        return {
            "theorem": resolved["resolved_theorem"] or (law.id if law else ""),
            "target_lib": resolved["target_lib"],
            "missing_premises": [], "satisfied_binders": [],
            "complete": "theorem" not in bundle.query,
        }

    law = law or _query_law(bundle)
    premises = law.premises if isinstance(law, (LawDecl, ClaimDecl)) else law.raw.get("premises", ())
    missing: list[dict[str, Any]] = []
    used: set[str] = set()

    def record(name: str, role: str, expected: str, location: str) -> None:
        missing.append({"theorem": spec.lean_thm, "missing_binder": name, "role": role,
                        "expected_type": expected, "ir_location": location})

    params = getattr(law, "params", {})
    telescope = {row["name"]: row["type"] for row in (spec.manifest_entry or {}).get("telescope", ())}
    # Shorthand lowering installs the registered telescope itself as params.
    shadowed = set(law.aliases) | {name for name, _, _ in law.let_aliases}
    shadowed.update(ir._decl_bindings(law))
    shadowed.update(vo["id"] for vo in law.raw.get("val_obj_decls", ()) if isinstance(vo.get("id"), str))
    if params != telescope:
        shadowed.update(params)
    for index, premise in enumerate(premises):
        match = _match_premise_binder(premise, spec, used, shadowed)
        if match is None:
            record("premise_mismatch", "premise_mismatch", "Registered theorem premise",
                   f"{law.id}.premises[{index}]")
        else:
            used.add(match)
    if isinstance(law, (LawDecl, ClaimDecl, PairDecl)) and not _conclusion_matches_spec(bundle, law, spec):
        record("conclusion_mismatch", "conclusion_mismatch",
               (spec.manifest_entry or {}).get("conclusion_template", spec.spec_id), law.id)

    builtin = None if spec.is_dynamic_manifest else spec.builtin_spec_id
    location = law.id
    if builtin == "coupled_pair_scale":
        pair = law if isinstance(law, PairDecl) else _selected_context(bundle, PairDecl, "pair_id")
        if pair is not None:
            location = pair.id
            if pair.interchange_proof:
                used.add("hI")
            if pair.right_cancellative_proof:
                used.add("hRC")
            if pair.allowed.get("guard") in {"draw_le_supply", "neutral"}:
                used.add("hCyclicNeutral")
    elif builtin == "competing_clocks_iff":
        conc_op = _norm_key(getattr(law, "conclusion", {}).get("op", ""))
        if conc_op != "iff" and "existsescape" in {conc_op, _norm_key(bundle.query.get("goal"))}:
            sys_decl = _selected_context(bundle, SysDecl, "system_id", carrier="CompetingClocks")
            clocks = sys_decl.raw.get("clocks", ()) if sys_decl else ()
            vals = [ir.to_nonneg_frac(v, "clock") for v in clocks]
            if len(vals) != 5 or vals[0] + vals[1] >= min(vals[2:]):
                record("hWindow", "window_open", "几[C]", law.id)
    elif builtin == "residual_passthrough":
        params = getattr(law, "params", {})
        if not params:
            system = _selected_context(bundle, SysDecl, "system_id")
            if system:
                params = system.raw.get("params") or system.bindings
        if params and not any(arrow in str(params.get("target", "")) for arrow in ("→", "->")):
            record("target", "parameter", "Nat → ℝ", law.id)
    satisfied = []
    for binder in spec.binders:
        if binder.binder in used:
            satisfied.append(binder.binder)
        else:
            record(binder.binder, binder.role, binder.expected_type, location)

    return {
        "theorem": spec.lean_thm,
        "en_theorem": spec.en_thm,
        "target_lib": spec.target_lib,
        "missing_premises": missing,
        "satisfied_binders": satisfied,
        "complete": not missing,
    }


def _wrap_commitments(
    v_set: Sequence[str],
    inner_sig: str,
    inner_proof: str,
) -> tuple[str, str]:
    if not v_set:
        return inner_sig, inner_proof
    ordered = sorted(set(v_set))
    sig = inner_sig
    for v in reversed(ordered):
        ident = _safe_ident(v)
        sig = f"∀ ({ident} : Prop), {ident} → {sig}"
    intros = " ".join(f"_{_safe_ident(v)} _h_{_safe_ident(v)}" for v in ordered)
    proof = f"by\n  intro {intros}\n  exact ({inner_proof})"
    return sig, proof


def _prove_prop_ast_lean(node: Mapping[str, Any]) -> str:
    op = str(node["op"])
    if op == "bool" and node["value"]:
        return "True.intro"
    if op == "not" and not ir.eval_prop_expr(node["arg"]):
        return f"(fun h => {_prove_false_ast_lean(node['arg'], 'h')})"
    if op == "and":
        return f"⟨{_prove_prop_ast_lean(node['left'])}, {_prove_prop_ast_lean(node['right'])}⟩"
    if op == "or":
        if ir.eval_prop_expr(node["left"]):
            return f"Or.inl ({_prove_prop_ast_lean(node['left'])})"
        return f"Or.inr ({_prove_prop_ast_lean(node['right'])})"
    if op == "imp":
        if not ir.eval_prop_expr(node["left"]):
            return f"fun h => False.elim ({_prove_false_ast_lean(node['left'], 'h')})"
        return f"fun _ => {_prove_prop_ast_lean(node['right'])}"
    if op == "iff":
        lhs_val = ir.eval_prop_expr(node["left"])
        rhs_val = ir.eval_prop_expr(node["right"])
        if lhs_val and rhs_val:
            return f"⟨fun _ => {_prove_prop_ast_lean(node['right'])}, fun _ => {_prove_prop_ast_lean(node['left'])}⟩"
        if not lhs_val and not rhs_val:
            return (
                f"⟨fun h => False.elim ({_prove_false_ast_lean(node['left'], 'h')}), "
                f"fun h => False.elim ({_prove_false_ast_lean(node['right'], 'h')})⟩"
            )
    if op == "pre_imp":
        prems = node["premises"]
        for i, prem in enumerate(prems):
            if not ir.eval_prop_expr(prem):
                names = [f"h{j}" if j == i else "_" for j in range(len(prems))]
                return f"fun {' '.join(names)} => False.elim ({_prove_false_ast_lean(prem, f'h{i}')})"
        names = ["_" for _ in prems]
        body = _prove_prop_ast_lean(node["conclusion"])
        return f"fun {' '.join(names)} => {body}" if names else body
    raise ValueError(f"Cannot build zero-axiom term proof for prop AST {node!r}")


def _prove_false_ast_lean(node: Mapping[str, Any], var: str) -> str:
    op = str(node["op"])
    if op == "bool" and not node["value"]:
        return var
    if op == "not" and ir.eval_prop_expr(node["arg"]):
        return f"({var} ({_prove_prop_ast_lean(node['arg'])}))"
    if op == "and":
        if not ir.eval_prop_expr(node["left"]):
            return _prove_false_ast_lean(node["left"], f"({var}).1")
        return _prove_false_ast_lean(node["right"], f"({var}).2")
    if op == "or":
        return (
            f"(Or.elim ({var}) "
            f"(fun hL => {_prove_false_ast_lean(node['left'], 'hL')}) "
            f"(fun hR => {_prove_false_ast_lean(node['right'], 'hR')}))"
        )
    if op == "imp":
        if ir.eval_prop_expr(node["left"]) and not ir.eval_prop_expr(node["right"]):
            return _prove_false_ast_lean(
                node["right"], f"({var} ({_prove_prop_ast_lean(node['left'])}))"
            )
    if op == "pre_imp":
        prems = node["premises"]
        if all(ir.eval_prop_expr(p) for p in prems) and not ir.eval_prop_expr(node["conclusion"]):
            applied = var
            for prem in prems:
                applied = f"({applied} ({_prove_prop_ast_lean(prem)}))"
            return _prove_false_ast_lean(node["conclusion"], applied)
    if op == "iff":
        if ir.eval_prop_expr(node["left"]) and not ir.eval_prop_expr(node["right"]):
            return _prove_false_ast_lean(
                node["right"], f"(({var}).mp ({_prove_prop_ast_lean(node['left'])}))"
            )
        if not ir.eval_prop_expr(node["left"]) and ir.eval_prop_expr(node["right"]):
            return _prove_false_ast_lean(
                node["left"], f"(({var}).mpr ({_prove_prop_ast_lean(node['right'])}))"
            )
    raise ValueError(f"Cannot build zero-axiom falsity term for prop AST {node!r}")


def _collect_prop_atoms(node: Mapping[str, Any]) -> list[str]:
    seen: list[str] = []

    def _walk(n: Mapping[str, Any]) -> None:
        op = str(n["op"])
        if op == "atom":
            name = str(n["name"])
            if name not in seen:
                seen.append(name)
        elif op == "not":
            _walk(n["arg"])
        elif op in {"and", "or", "imp", "iff"}:
            _walk(n["left"])
            _walk(n["right"])
        elif op == "pre_imp":
            for p in n["premises"]:
                _walk(p)
            _walk(n["conclusion"])

    _walk(node)
    return seen


def _subst_prop_atoms(node: Mapping[str, Any], env: Mapping[str, bool]) -> dict[str, Any]:
    op = str(node["op"])
    if op == "bool":
        return {"op": "bool", "value": bool(node["value"])}
    if op == "atom":
        return {"op": "bool", "value": bool(env[str(node["name"])])}
    if op == "not":
        return {"op": "not", "arg": _subst_prop_atoms(node["arg"], env)}
    if op in {"and", "or", "imp", "iff"}:
        return {
            "op": op,
            "left": _subst_prop_atoms(node["left"], env),
            "right": _subst_prop_atoms(node["right"], env),
        }
    if op == "pre_imp":
        return {
            "op": "pre_imp",
            "premises": [_subst_prop_atoms(p, env) for p in node["premises"]],
            "conclusion": _subst_prop_atoms(node["conclusion"], env),
        }
    raise ValueError(f"Unsupported prop AST node {op!r}")


def _to_g4ip_formula(node: Mapping[str, Any]) -> tuple[Any, ...]:
    op = str(node["op"])
    if op == "bool":
        return ("T",) if node["value"] else ("F",)
    if op == "atom":
        return ("A", str(node["name"]))
    if op == "not":
        return ("IMP", _to_g4ip_formula(node["arg"]), ("F",))
    if op == "and":
        return ("AND", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "or":
        return ("OR", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "imp":
        return ("IMP", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "iff":
        return ("IFF", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "pre_imp":
        res = _to_g4ip_formula(node["conclusion"])
        for prem in reversed(node["premises"]):
            res = ("IMP", _to_g4ip_formula(prem), res)
        return res
    raise ValueError(f"Unsupported prop AST node {op!r}")


def _g4ip_solve(
    ctx: tuple[tuple[str, tuple[Any, ...]], ...],
    goal: tuple[Any, ...],
    counter: list[int],
) -> str | None:
    def _fresh() -> str:
        idx = counter[0]
        counter[0] += 1
        return f"_h{idx}"

    def _bind(binder: str, body: str) -> str:
        return binder if re.search(rf"\b{re.escape(binder)}\b", body) else "_"

    # 1. Right invertible rules
    if goal == ("T",):
        return "True.intro"
    if goal[0] == "AND":
        pa = _g4ip_solve(ctx, goal[1], counter)
        if pa is None:
            return None
        pb = _g4ip_solve(ctx, goal[2], counter)
        if pb is None:
            return None
        return f"⟨{pa}, {pb}⟩"
    if goal[0] == "IFF":
        h1, h2 = _fresh(), _fresh()
        p1 = _g4ip_solve((*ctx, (h1, goal[1])), goal[2], counter)
        if p1 is None:
            return None
        p2 = _g4ip_solve((*ctx, (h2, goal[2])), goal[1], counter)
        if p2 is None:
            return None
        return f"⟨(fun {_bind(h1, p1)} => {p1}), (fun {_bind(h2, p2)} => {p2})⟩"
    if goal[0] == "IMP":
        h = _fresh()
        body = _g4ip_solve((*ctx, (h, goal[1])), goal[2], counter)
        if body is None:
            return None
        return f"(fun {_bind(h, body)} => {body})"

    # 2. Left invertible rules
    for idx, (term, form) in enumerate(ctx):
        rest = ctx[:idx] + ctx[idx + 1 :]
        if form == ("F",):
            return f"(False.elim {term})"
        if form == ("T",):
            return _g4ip_solve(rest, goal, counter)
        if form[0] == "AND":
            return _g4ip_solve(
                (*rest, (f"{term}.1", form[1]), (f"{term}.2", form[2])),
                goal,
                counter,
            )
        if form[0] == "IFF":
            return _g4ip_solve(
                (
                    *rest,
                    (f"{term}.mp", ("IMP", form[1], form[2])),
                    (f"{term}.mpr", ("IMP", form[2], form[1])),
                ),
                goal,
                counter,
            )
        if form[0] == "OR":
            hl, hr = _fresh(), _fresh()
            pl = _g4ip_solve((*rest, (hl, form[1])), goal, counter)
            if pl is None:
                return None
            pr = _g4ip_solve((*rest, (hr, form[2])), goal, counter)
            if pr is None:
                return None
            return f"(Or.elim {term} (fun {_bind(hl, pl)} => {pl}) (fun {_bind(hr, pr)} => {pr}))"
        if form[0] == "IMP":
            ante, cons = form[1], form[2]
            if ante == ("T",):
                return _g4ip_solve((*rest, (f"({term} True.intro)", cons)), goal, counter)
            if ante == ("F",):
                return _g4ip_solve(rest, goal, counter)
            if ante[0] == "AND":
                hc, hd = _fresh(), _fresh()
                new_term = f"(fun {hc} {hd} => {term} ⟨{hc}, {hd}⟩)"
                return _g4ip_solve(
                    (*rest, (new_term, ("IMP", ante[1], ("IMP", ante[2], cons)))),
                    goal,
                    counter,
                )
            if ante[0] == "IFF":
                hcd, hdc = _fresh(), _fresh()
                new_term = f"(fun {hcd} {hdc} => {term} ⟨{hcd}, {hdc}⟩)"
                return _g4ip_solve(
                    (
                        *rest,
                        (
                            new_term,
                            ("IMP", ("IMP", ante[1], ante[2]), ("IMP", ("IMP", ante[2], ante[1]), cons)),
                        ),
                    ),
                    goal,
                    counter,
                )
            if ante[0] == "OR":
                hc, hd = _fresh(), _fresh()
                tl = f"(fun {hc} => {term} (Or.inl {hc}))"
                tr = f"(fun {hd} => {term} (Or.inr {hd}))"
                return _g4ip_solve(
                    (*rest, (tl, ("IMP", ante[1], cons)), (tr, ("IMP", ante[2], cons))),
                    goal,
                    counter,
                )
            if ante[0] == "A":
                for aterm, aform in rest:
                    if aform == ante:
                        return _g4ip_solve((*rest, (f"({term} {aterm})", cons)), goal, counter)

    # 3. Identity
    if goal[0] == "A":
        for term, form in ctx:
            if form == goal:
                return term

    # 4. Non-invertible choices
    if goal[0] == "OR":
        pl = _g4ip_solve(ctx, goal[1], counter)
        if pl is not None:
            return f"(Or.inl {pl})"
        pr = _g4ip_solve(ctx, goal[2], counter)
        if pr is not None:
            return f"(Or.inr {pr})"

    for idx, (term, form) in enumerate(ctx):
        if form[0] == "IMP" and form[1][0] == "IMP":
            c, d = form[1][1], form[1][2]
            b = form[2]
            rest = ctx[:idx] + ctx[idx + 1 :]
            hd = _fresh()
            db_term = f"(fun {hd} => {term} (fun _ => {hd}))"
            pcd = _g4ip_solve((*rest, (db_term, ("IMP", d, b))), ("IMP", c, d), counter)
            if pcd is not None:
                res = _g4ip_solve((*rest, (f"({term} {pcd})", b)), goal, counter)
                if res is not None:
                    return res

    return None


def _prove_intuitionistic_prop_lean(node: Mapping[str, Any]) -> str | None:
    return _g4ip_solve((), _to_g4ip_formula(node), [0])


def _emit_prop_ast_lean(node: Mapping[str, Any]) -> str:
    op = str(node["op"])
    if op == "bool":
        return "True" if node["value"] else "False"
    if op == "atom":
        return str(node["name"])
    if op == "not":
        return f"(¬ ({_emit_prop_ast_lean(node['arg'])}))"
    if op in {"and", "or", "imp", "iff"}:
        sym = {"and": "∧", "or": "∨", "imp": "→", "iff": "↔"}[op]
        lhs = _emit_prop_ast_lean(node["left"])
        rhs = _emit_prop_ast_lean(node["right"])
        return f"(({lhs}) {sym} ({rhs}))"
    if op == "pre_imp":
        rhs = _emit_prop_ast_lean(node["conclusion"])
        for prem in reversed(node["premises"]):
            rhs = f"(({_emit_prop_ast_lean(prem)}) → {rhs})"
        return rhs
    raise ValueError(f"Unsupported prop AST node {op!r}")


def _build_core_scale_source(
    bundle: PrcBundle,
    v_set: Sequence[str],
    use_dsl: bool,
    *,
    allow_refutation: bool = False,
    comparisons=None,
) -> dict[str, Any]:
    sys_decl = _selected_context(bundle, SysDecl, "system_id")
    if sys_decl is None:
        raise ValueError("Scale obligation requires a SysDecl")
    imports = ["import CompilerTarget"]
    if use_dsl:
        imports.append("import DaoliDSL")
    opens = ["open scoped Daoli.Target", "open Becoming.Kernel.DissipativeOpen"]
    if use_dsl:
        opens.append("open scoped Daoli.DSL")

    items: list[dict[str, Any]] = []
    for op in sys_decl.ops if comparisons is None else comparisons:
        cmp = target_b._SCALE_CMP_MAP.get(op.get("op"))
        if not cmp:
            continue
        sort = ir.resolve_node_scale(op) or sys_decl.scale_sort
        if sort not in {"natOrderedScale", "natEqScale"}:
            raise ValueError(f"Unsupported Core scale sort {sort!r}")
        left, right = (int(target_b._eval_scale_term(op[k], sort, (sort,), sort)) for k in ("left", "right"))
        if min(left, right) < 0:
            raise ValueError("Nat scale operands must be non-negative")
        if cmp in {"ge", "gt"}:
            left, right = right, left
            cmp = "le" if cmp == "ge" else "lt"
        holds = target_b._scale_cmp_eval(left, right, cmp, sort)
        if cmp == "eq" or sort == "natEqScale" and cmp == "le":
            clause = f"({left} = {right})" if cmp == "eq" else f"({left} ≤[natEqScale] {right})"
            proof = "rfl" if holds else f"(fun h => {lean_witness._nat_neq_proof(left, right)})"
        elif cmp == "lt" and sort == "natEqScale":
            clause = f"({left} ≤[natEqScale] {right} ∧ ¬ ({right} ≤[natEqScale] {left}))"
            proof = "(fun h => h.2 h.1.symm)"
        else:
            clause = f"({left} < {right})" if cmp == "lt" else f"({left} ≤[natOrderedScale] {right})"
            lower = left + int(cmp == "lt")
            if holds:
                if lower == 0:
                    proof = f"Nat.zero_le {right}"
                elif right - lower > 64:
                    proof = f"(nat_le_of_ble (a := {lower}) (b := {right}) rfl)"
                else:
                    proof = f"(Nat.le_refl {lower})"
                    for _ in range(right - lower):
                        proof = f"(Nat.le_succ_of_le {proof})"
            elif right > 64:
                proof = f"(fun h => nat_lt_contradiction h (nat_le_of_ble (a := {right}+1) (b := {lower}) rfl))"
            else:
                term = "h"
                for _ in range(right):
                    term = f"(Nat.le_of_succ_le_succ {term})"
                proof = f"(fun h => Nat.not_succ_le_zero {lower - right - 1} {term})"
        if any(helper in proof for helper in ("nat_le_of_ble", "nat_lt_contradiction")) and lean_witness._ARITH not in opens:
            opens.append(lean_witness._ARITH)
        items.append({"clause": clause, "holds": holds, "pos": proof if holds else None,
                      "neg": None if holds else proof})
    if not items:
        raise ValueError("No verifiable scale operations found")

    all_hold = all(item["holds"] for item in items)
    conj_sig = " ∧ ".join(item["clause"] for item in items)
    if all_hold:
        proof_parts = [str(item["pos"]) for item in items]
        inner_sig = conj_sig
        inner_proof = "⟨" + ", ".join(proof_parts) + "⟩" if len(proof_parts) > 1 else proof_parts[0]
        sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
        src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
        return {"all_hold": True, "refuted": False, "lean_source": src, "expected_signature": sig}

    if allow_refutation:
        bad_idx = next(i for i, item in enumerate(items) if not item["holds"])
        bad_neg = str(items[bad_idx]["neg"])
        if len(items) == 1:
            inner_neg_sig = f"¬ {items[0]['clause']}"
            inner_neg_proof = bad_neg
        else:
            inner_neg_sig = f"¬ ({conj_sig})"
            proj = "h"
            for _ in range(bad_idx):
                proj = f"{proj}.2"
            if bad_idx < len(items) - 1:
                proj = f"{proj}.1"
            inner_neg_proof = f"(fun h => {bad_neg} {proj})"
        sig, proof = _wrap_commitments(v_set, inner_neg_sig, inner_neg_proof)
        src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
        return {"all_hold": False, "refuted": True, "lean_source": src, "expected_signature": sig}

    return {
        "all_hold": False,
        "refuted": False,
        "lean_source": "",
        "expected_signature": conj_sig,
    }


def _emit_core_scale_source(bundle: PrcBundle, v_set: Sequence[str], use_dsl: bool) -> tuple[str, str]:
    built = _build_core_scale_source(bundle, v_set, use_dsl, allow_refutation=True)
    return str(built["lean_source"]), str(built["expected_signature"])


def _theorem_signature_and_proof(spec: TheoremSpec, bundle: PrcBundle | None = None) -> tuple[str, str]:
    """Render the registered theorem's independent type and its proof term."""
    if spec.is_dynamic_manifest:
        return _render_manifest_signature(spec.manifest_entry or {})

    if spec.builtin_spec_id == "competing_clocks_iff":
        sys_decl = (_selected_context(bundle, SysDecl, "system_id", carrier="CompetingClocks")
                    if bundle else None)
        if sys_decl is not None and isinstance(sys_decl.raw.get("clocks"), Sequence):
            times = [str(ir.to_exact_int(v, "clock")) for v in sys_decl.raw["clocks"]]
            inner_sig = (
                "∀ C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks, "
                "(∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, "
                "Daoli.Target.«解锁» C π) ↔ Daoli.Target.«几» C"
            )
            inner_proof = "fun C => Daoli.Target.«察转早于三限» C"
            if times and len(times) == 5:
                vals = [int(t) for t in times]
                if vals[0] + vals[1] < min(vals[2:]):
                    c_term = "⟨" + ", ".join(times) + "⟩"
                    inner_sig = (
                        f"let C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks := {c_term}; "
                        "(∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, "
                        "Daoli.Target.«解锁» C π) ↔ Daoli.Target.«几» C"
                    )
                    inner_proof = f"Daoli.Target.«察转早于三限» {c_term}"
        else:
            inner_sig = (
                "∀ C : ConstructiveSynthesis.ReflectiveCapture.CompetingClocks, "
                "(∃ π : ConstructiveSynthesis.ReflectiveCapture.CausalPolicy, "
                "Daoli.Target.«解锁» C π) ↔ Daoli.Target.«几» C"
            )
            inner_proof = "fun C => Daoli.Target.«察转早于三限» C"

    elif spec.builtin_spec_id == "quotient_blindness":
        inner_sig = (
            "∀ {U : Type} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U}, "
            "同[R] u₁ u₂ → P u₁ → ¬ P u₂ → 闭[R] C → ¬ (∀ u, C u ↔ P u)"
        )
        inner_proof = (
            "fun hAgree hYes hNo hClosed => "
            "Daoli.Target.«同盲不可两全» hAgree hYes hNo hClosed"
        )

    elif spec.builtin_spec_id == "coupled_pair_scale":
        inner_sig = (
            "∀ {V : Type} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) "
            "(hI : Becoming.Kernel.DissipativeOpen.Interchange M), "
            "Becoming.Kernel.DissipativeOpen.RightCancellative M → "
            "∀ {X₁ U₁ Y₁ X₂ U₂ Y₂ : Type} "
            "(D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁) "
            "(D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂) "
            "(R : V) (Allow : (X₁ × X₂) → (U₁ × U₂) → Prop), "
            "(∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) → "
            "D₁.inRate u₁ (D₁.out x₁ u₁) +[M] D₂.inRate u₂ (D₂.out x₂ u₂) ≤[M] "
            "D₁.outRate u₁ (D₁.out x₁ u₁) +[M] D₂.outRate u₂ (D₂.out x₂ u₂)) → "
            "闭[Becoming.Kernel.Modal.procStepRel ((Daoli.Target.coupledPairScale M hI D₁ D₂).toProcess Allow)] "
            "(fun p => D₁.storage p.1 +[M] D₂.storage p.2 ≤[M] R)"
        )
        inner_proof = (
            "fun {V} M hI hRC {X₁} {U₁} {Y₁} {X₂} {U₂} {Y₂} D₁ D₂ R Allow hNeutral => "
            "(@Daoli.Target.«偶环中和守核_泛» V M hI hRC X₁ U₁ Y₁ X₂ U₂ Y₂ D₁ D₂ R Allow hNeutral).1"
        )

    elif spec.builtin_spec_id == "anti_ranking":
        inner_sig = (
            "∀ {C S : Type} (live : C → S → Prop) (le : S → S → Prop), "
            "(∀ x y, le x y ∨ le y x) → ∀ {c d : C} {a b : S}, "
            "live c a → ¬ live c b → live d b → ¬ live d a → "
            "¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)"
        )
        inner_proof = (
            "fun {C} {S} live le leTotal {c} {d} {a} {b} hca hcb hdb hda => "
            "@Becoming.Kernel.Enriched.total_refutes_crossed_relations C S live le leTotal c d a b hca hcb hdb hda"
        )

    elif spec.builtin_spec_id == "diagonal_incomplete":
        inner_sig = (
            "∀ {A B : Type} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}, "
            "Becoming.Kernel.Diagonal.Unfolds same f φ → "
            "Becoming.Kernel.Diagonal.Moves same f → "
            "∀ n : Nat, ¬ Becoming.Kernel.Diagonal.Says same (φ n) (Becoming.Kernel.Diagonal.gap f (φ n))"
        )
        inner_proof = (
            "fun hUnfolds hMoves n => "
            "Becoming.Kernel.Diagonal.Unfolds.incomplete hUnfolds hMoves n"
        )

    elif spec.builtin_spec_id == "diagonal_claims_incomplete":
        inner_sig = (
            "∀ {A : Type} (ψ : A → A → Prop), "
            "¬ ∀ g : A → Prop, Becoming.Kernel.Diagonal.Says Iff ψ g"
        )
        inner_proof = "fun ψ => Daoli.Target.«自指无全言» ψ"

    elif spec.builtin_spec_id == "param_indep":
        inner_sig = (
            "∀ {D V : Type} {law : D → V → Prop}, "
            "Becoming.Kernel.Modal.ParamIndep law → ∀ {Target : D → V → Prop} "
            "{d : D} {v : V}, law d v → ∀ {v₀ : V}, ¬ Target d v₀ → "
            "¬ (∀ d' v', law d' v' → Target d' v')"
        )
        inner_proof = (
            "fun {D} {V} {law} ind {Target} {d} {v} holds {v₀} fails => "
            "@Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep D V law ind Target d v holds v₀ fails"
        )

    elif spec.builtin_spec_id == "cross_species_way":
        inner_sig = (
            "∀ {World Context Agent A C B : Type 0} {Obs View : Agent → Type 0} "
            "(F : «见道».«道场» World Context) "
            "(Z : ∀ i : Agent, «见道».«择压» World (View i)) "
            "(M : ∀ i : Agent, «见道».«心智» World (Obs i)) "
            "(obs_rel : Agent → World → World → Prop) "
            "(x₀ : World), «见道».«道» F x₀ → "
            "(∀ i : Agent, «见道».«痛痒穿透» F (Z i) (M i)) → "
            "(∀ i x y, Daoli.Target.Way.«同观» obs_rel i x y → (M i).«观» x = (M i).«观» y) → "
            "∀ (rel : World → World → Prop) (center : Agent → World) (sig : Agent → Nat → World → Prop), "
            "(∀ x y, rel x y → F.«缘» x y) → "
            "(∀ g : World, ∃ q : Agent, Becoming.WithinClosure rel (center q) g) → "
            "(∀ p : Agent, Becoming.SubTrue (Becoming.Boundary rel (center p)) (Becoming.SignificantWithin sig p)) → "
            "Becoming.StandpointInvariant sig → "
            "∀ (P : Generative.Process World A) (Q : Generative.Process C B) "
            "(π : C → World) (targets : (World → Prop) → Prop) (c₀ : C), "
            "(∀ s a t, P.step s a t → F.«缘» s t) → "
            "π c₀ = x₀ → "
            "(∀ c₁ b c₂, Q.step c₁ b c₂ → F.«缘» (π c₁) (π c₂)) → "
            "ConstructiveSynthesis.ReflectiveCapture.OpenFuture P targets x₀ → "
            "Daoli.Native.«可撤» P Q π x₀ c₀ → "
            "Daoli.Target.Way.«十合见道结论» F Z M obs_rel x₀ rel center sig P Q π targets c₀"
        )
        inner_proof = (
            "fun F Z M obs_rel x₀ hInit hPass hObsCompat rel center sig "
            "hRelEdge hCov hSub hNoSelfOther P Q π targets c₀ hPStep hProjInit hQStep hOpen hRev => "
            "Daoli.Target.Way.«跨种同道收敛» F Z M obs_rel x₀ hInit hPass hObsCompat rel center sig "
            "hRelEdge hCov hSub hNoSelfOther P Q π targets c₀ hPStep hProjInit hQStep hOpen hRev"
        )

    elif spec.builtin_spec_id == "dv_gap_eq_kl":
        inner_sig = (
            "∀ {U : Type} (S : Finset U) (π ℓ q : U → ℝ) (θ : ℝ), "
            "ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π → "
            "ProbabilityCore.DonskerVaradhan.IsSimplexDist S q → "
            "0 < θ → "
            "ProbabilityCore.DonskerVaradhan.riskSensitiveValue S π ℓ θ - "
            "ProbabilityCore.DonskerVaradhan.dvObjective S π ℓ θ q = "
            "(1 / θ) * Becoming.FreeEnergy.divergence S q (ProbabilityCore.DonskerVaradhan.tiltedLaw S π ℓ θ)"
        )
        inner_proof = (
            "fun S π ℓ q θ hπ hq hθ => "
            "ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl S π ℓ q (θ := θ) hπ hq hθ"
        )

    elif spec.builtin_spec_id == "umegaki_dpi_kraus":
        inner_sig = (
            "∀ {ι m n : Type} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] "
            "(Φ : QuantumOperatorLayer.KrausChannel ι m n) "
            "(ρ σ : QuantumOperatorLayer.DensityState m), "
            "UmegakiDPI.SupportLe ρ.mat σ.mat → "
            "UmegakiDPI.umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ "
            "UmegakiDPI.umegakiRelEnt ρ σ"
        )
        inner_proof = (
            "fun Φ ρ σ hsupp => UmegakiDPI.umegakiRelEnt_dpi_kraus Φ ρ σ hsupp"
        )

    elif spec.builtin_spec_id == "residual_passthrough":
        inner_sig = (
            "∀ (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ), "
            "0 < η * (1 - lam) → "
            "η * (1 - lam) ≤ 1 → "
            "(∀ t : Nat, |target (t + 1) - target t| ≤ Δ) → "
            "Δ ≤ R_track * (η * (1 - lam)) → "
            "|θ₀ - target 0| ≤ R_track → "
            "let ρ := 1 - η * (1 - lam); "
            "(0 ≤ ρ ∧ ρ < 1) ∧ "
            "(∀ t : Nat, |SymbolicFlow.judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| = ρ ^ t * |θ₀ - θ_star|) ∧ "
            "(∀ t : Nat, |SymbolicFlow.judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track)"
        )
        inner_proof = (
            "fun η lam θ₀ θ_star Δ R_track target hStepPos hStepLeOne hDrift hRadius hInit => "
            "SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground "
            "η lam θ₀ θ_star Δ R_track target hStepPos hStepLeOne hDrift hRadius hInit"
        )

    else:
        raise ValueError(f"Unsupported Target A theorem spec {spec.spec_id!r}")

    return inner_sig, inner_proof


def _emit_theorem_obligation_lean(
    bundle: PrcBundle,
    spec: TheoremSpec,
    decl: LawDecl | ClaimDecl | PairDecl | None,
    v_set: Sequence[str],
    use_dsl: bool,
) -> tuple[str, str]:
    if isinstance(decl, (LawDecl, ClaimDecl, PairDecl)) and not _conclusion_matches_spec(bundle, decl, spec):
        raise ValueError("Cannot emit library theorem for an incompatible obligation")
    imports = [f"import {spec.target_lib}"]
    if use_dsl and spec.target_lib == CORE_LIBRARY:
        imports.append(f"import {DSL_LIBRARY}")
    opens: list[str] = []
    if spec.target_lib == CORE_LIBRARY:
        opens.append("open scoped Daoli.Target")
    elif spec.target_lib == WAY_LIBRARY:
        opens.append("open scoped Daoli.Target.Way")
    elif spec.target_lib == PERIPHERY_LIBRARY:
        opens.append("open scoped Daoli.Target.Periphery")
    if use_dsl and spec.target_lib == CORE_LIBRARY:
        opens.append("open scoped Daoli.DSL")

    if spec.is_dynamic_manifest and spec.module:
        module = _validate_repo_module(spec.module)
        if f"import {module}" not in imports:
            imports.append(f"import {module}")
    inner_sig, inner_proof = _theorem_signature_and_proof(spec, bundle)
    sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
    src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
    return src, sig


_DISALLOWED_DYNAMIC_PREFIXES: tuple[str, ...] = ("Lean", "Mathlib", "Init", "Std", "IO", "System")

_TARGET_A_CACHE_LOCK = threading.Lock()
_TARGET_A_CACHE: dict[str, dict[str, Any]] = {}
_TARGET_A_CACHE_MAX = 2048


def _target_a_cache_key(
    binary: str,
    lean_path: str,
    thm_name: str,
    expected_signature: str | None,
    allowed_axioms: frozenset[str],
    extra_allowed_imports: frozenset[str],
    lean_source: str,
) -> str:
    binary_resolved, binary_mtime_ns, binary_size = lean_witness._binary_fingerprint(binary)
    olean_fp = lean_witness._olean_fingerprint(lean_path)
    payload = json.dumps(
        [
            "target_a_v1",
            binary_resolved,
            binary_mtime_ns,
            binary_size,
            lean_path,
            olean_fp,
            thm_name,
            expected_signature,
            sorted(allowed_axioms),
            sorted(extra_allowed_imports),
            lean_source,
        ],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _is_valid_target_a_cached_report(report: Any) -> bool:
    if not isinstance(report, dict):
        return False
    required = {
        "verified",
        "verdict",
        "exit_code",
        "axioms",
        "allowed_axioms",
        "checked_signature",
        "expected_signature",
        "error",
    }
    if not required.issubset(report.keys()):
        return False
    return (
        isinstance(report["verified"], bool)
        and isinstance(report["verdict"], str)
        and type(report["exit_code"]) is int
        and isinstance(report["axioms"], list)
        and all(isinstance(x, str) for x in report["axioms"])
        and isinstance(report["allowed_axioms"], list)
        and all(isinstance(x, str) for x in report["allowed_axioms"])
        and isinstance(report["checked_signature"], str)
        and isinstance(report["expected_signature"], str)
        and (report["error"] is None or isinstance(report["error"], str))
    )


def _lookup_target_a_cache(cache_key: str, disk_path: Path) -> dict[str, Any] | None:
    with _TARGET_A_CACHE_LOCK:
        hit = _TARGET_A_CACHE.get(cache_key)
        if hit is not None:
            return copy.deepcopy(hit)
    if disk_path.is_file():
        auth_key = lean_witness._cache_hmac_key(disk_path.parent, create=False)
        try:
            payload = json.loads(disk_path.read_text(encoding="utf-8"))
        except (OSError, ValueError, TypeError):
            payload = None
        if (
            auth_key is not None
            and isinstance(payload, dict)
            and payload.get("key") == cache_key
            and isinstance(payload.get("mac"), str)
            and _is_valid_target_a_cached_report(payload.get("report"))
            and hmac.compare_digest(
                payload["mac"],
                lean_witness._cache_entry_mac(auth_key, cache_key, payload["report"]),
            )
        ):
            cached = copy.deepcopy(payload["report"])
            with _TARGET_A_CACHE_LOCK:
                if len(_TARGET_A_CACHE) >= _TARGET_A_CACHE_MAX and cache_key not in _TARGET_A_CACHE:
                    _TARGET_A_CACHE.pop(next(iter(_TARGET_A_CACHE)))
                _TARGET_A_CACHE[cache_key] = copy.deepcopy(cached)
            return cached
    return None


def _store_target_a_cache(cache_key: str, disk_path: Path, report: dict[str, Any]) -> None:
    snapshot = copy.deepcopy(report)
    with _TARGET_A_CACHE_LOCK:
        if len(_TARGET_A_CACHE) >= _TARGET_A_CACHE_MAX and cache_key not in _TARGET_A_CACHE:
            _TARGET_A_CACHE.pop(next(iter(_TARGET_A_CACHE)))
        _TARGET_A_CACHE[cache_key] = snapshot
    tmp_path = disk_path.with_name(f".{cache_key}.{os.getpid()}.{threading.get_ident()}.tmp")
    try:
        disk_path.parent.mkdir(parents=True, exist_ok=True)
        auth_key = lean_witness._cache_hmac_key(disk_path.parent, create=True)
        if auth_key is None:
            return
        mac = lean_witness._cache_entry_mac(auth_key, cache_key, snapshot)
        tmp_path.write_text(
            json.dumps(
                {"key": cache_key, "report": snapshot, "mac": mac},
                ensure_ascii=False,
                separators=(",", ":"),
                sort_keys=True,
            ),
            encoding="utf-8",
        )
        os.replace(tmp_path, disk_path)
    except OSError:
        try:
            if tmp_path.exists():
                tmp_path.unlink()
        except OSError:
            pass


def verify_target_a_lean(
    lean_source: str,
    *,
    thm_name: str = "compiled_thm",
    expected_signature: str | None = None,
    allowed_axioms: frozenset[str] = frozenset(),
    extra_allowed_imports: frozenset[str] = frozenset(),
    timeout_seconds: int | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Verify Target A Lean source with two-module `.olean` oracle isolation and axiom check."""
    report: dict[str, Any] = {
        "verified": False,
        "verdict": "LEAN_VERIFICATION_FAILED",
        "exit_code": 1,
        "axioms": [],
        "allowed_axioms": sorted(allowed_axioms),
        "checked_signature": "",
        "expected_signature": expected_signature if isinstance(expected_signature, str) else "",
        "error": None,
    }

    def _fail(message: str, verdict: str = "LEAN_VERIFICATION_FAILED") -> dict[str, Any]:
        report.update(
            error=message,
            verdict=verdict,
            exit_code=ir.verdict_exit_code(verdict),
        )
        return report

    if not isinstance(lean_source, str):
        return _fail("Lean source must be a string")
    if expected_signature is not None and not isinstance(expected_signature, str):
        return _fail("Invalid expected type", "TYPE_ORACLE_MISMATCH")
    if not isinstance(thm_name, str) or not lean_witness._NAME.fullmatch(thm_name):
        return _fail("Invalid Lean theorem name")

    stripped_source = _strip_lean_comments(lean_source)
    forbidden_re = (
        _FORBIDDEN_TARGET_A_PERIPHERY
        if allowed_axioms
        else _FORBIDDEN_TARGET_A_CORE
    )
    forbidden = forbidden_re.search(stripped_source)
    if forbidden:
        return _fail(f"Forbidden Lean token: {forbidden.group()}")
    syntax_bad = _FORBIDDEN_TARGET_A_SYNTAX.search(stripped_source)
    if syntax_bad:
        return _fail(f"Forbidden Lean syntax/shadowing token: {syntax_bad.group()}")

    try:
        safe_extra = frozenset(_validate_repo_module(m) for m in extra_allowed_imports)
    except ValueError as exc:
        return _fail(str(exc))
    allowed_imports = ((_ALLOWED_PERIPHERY_IMPORTS if allowed_axioms else _ALLOWED_CORE_IMPORTS)
                       | safe_extra)
    candidate_imports, import_err = _extract_lean_imports(lean_source, allowed_imports)
    if import_err:
        return _fail(import_err)

    base_timeout = (
        DEFAULT_PERIPHERY_LEAN_TIMEOUT_SECONDS
        if (allowed_axioms or PERIPHERY_LIBRARY in candidate_imports)
        else DEFAULT_LEAN_TIMEOUT_SECONDS
    )
    if timeout_seconds is not None:
        effective_timeout = max(1, int(timeout_seconds))
    else:
        env_to = os.environ.get("PRC_LEAN_TIMEOUT", "").strip()
        effective_timeout = (
            max(base_timeout, int(env_to))
            if env_to.isdigit()
            else base_timeout
        )

    expected = " ".join((expected_signature or "").split())
    if expected.startswith(thm_name + " : "):
        expected = expected[len(thm_name) + 3 :]
    if expected_signature is not None and (
        not expected
        or forbidden_re.search(expected)
        or _FORBIDDEN_TARGET_A_SYNTAX.search(expected)
        or re.search(r"#|/-|--", expected)
    ):
        return _fail("Invalid expected type", "TYPE_ORACLE_MISMATCH")

    oracle_imports = [f"import {mod}" for mod in candidate_imports]
    oracle_imports.append("import Candidate")
    oracle_opens: list[str] = []
    if any(
        mod in candidate_imports
        for mod in (CORE_LIBRARY, WAY_LIBRARY, PERIPHERY_LIBRARY)
    ):
        oracle_opens.append("open scoped Daoli.Target")
        oracle_opens.append("open Becoming.Kernel.DissipativeOpen")
    if WAY_LIBRARY in candidate_imports:
        oracle_opens.append("open scoped Daoli.Target.Way")
    if PERIPHERY_LIBRARY in candidate_imports:
        oracle_opens.append("open scoped Daoli.Target.Periphery")
    if DSL_LIBRARY in candidate_imports:
        oracle_opens.append("open scoped Daoli.DSL")

    oracle_lines = [*oracle_imports, *oracle_opens, ""]
    check_line = len(oracle_lines) + 1
    oracle_lines.append(f"#check @{thm_name}")
    oracle_lines.append(f"#print axioms {thm_name}")
    oracle = "PrcTargetAExpectedType"
    if expected_signature is not None:
        while oracle == thm_name or oracle in lean_source or oracle in expected:
            oracle += "_"
        oracle_lines.append(f"theorem {oracle} : ({expected}) := @{thm_name}")
        oracle_lines.append(f"#check @{oracle}")
    oracle_src = "\n".join(oracle_lines) + "\n"

    cache_enabled = os.environ.get("DAOLI_LEAN_WITNESS_NO_CACHE") != "1"
    cache_key: str | None = None
    disk_path: Path | None = None

    def _finish(result: dict[str, Any]) -> dict[str, Any]:
        if cache_enabled and cache_key is not None and disk_path is not None:
            _store_target_a_cache(cache_key, disk_path, result)
        return result

    try:
        root = (
            Path(repo_root).resolve()
            if repo_root is not None
            else Path(__file__).resolve().parents[1]
        )
        binary, path = lean_witness._toolchain(root)
        if cache_enabled:
            cache_key = _target_a_cache_key(
                binary,
                path,
                thm_name,
                expected_signature,
                allowed_axioms,
                safe_extra,
                lean_source,
            )
            disk_path = root / "tmp" / ".cache" / "prc-target-a" / f"{cache_key}.json"
            cached = _lookup_target_a_cache(cache_key, disk_path)
            if cached is not None:
                return cached
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            cand_file = td_path / "Candidate.lean"
            cand_olean = td_path / "Candidate.olean"
            cand_file.write_text(lean_source, encoding="utf-8")
            env = {**lean_witness.os.environ, "LEAN_PATH": f"{td_path}:{path}"}
            jobs = lean_witness._lean_jobs()
            with lean_witness._lean_slot_context(root):
                run1 = subprocess.run(
                    [
                        binary,
                        "-j",
                        jobs,
                        "-DwarningAsError=true",
                        "--json",
                        "-R",
                        str(td_path),
                        "-o",
                        str(cand_olean),
                        cand_file.name,
                    ],
                    cwd=td,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=effective_timeout,
                )
            try:
                cand_msgs = [json.loads(line) for line in run1.stdout.splitlines() if line.strip()]
                cand_errors = [m for m in cand_msgs if m["severity"] in {"error", "warning"}]
            except (ValueError, KeyError, TypeError):
                return _fail(run1.stderr or run1.stdout or "Unreadable candidate compiler output")
            if cand_errors or run1.returncode or run1.stderr.strip() or not cand_olean.is_file():
                detail = "\n".join(f"Line {m['pos']['line']}: {m['data']}" for m in cand_errors)
                return _finish(_fail(detail or run1.stderr or f"Lean exited with {run1.returncode}"))

            oracle_file = td_path / "OracleCheck.lean"
            oracle_file.write_text(oracle_src, encoding="utf-8")
            with lean_witness._lean_slot_context(root):
                run = subprocess.run(
                    [binary, "-j", jobs, "-DwarningAsError=true", "--json", oracle_file.name],
                    cwd=td,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=effective_timeout,
                )
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        return _fail(str(exc))

    try:
        messages = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
        infos = {m["pos"]["line"]: m["data"] for m in messages if m["severity"] == "information"}
        errors = [m for m in messages if m["severity"] in {"error", "warning"}]
    except (ValueError, KeyError, TypeError):
        return _fail(run.stderr or run.stdout or "Unreadable compiler output")

    actual = infos.get(check_line, "")
    actual_match = re.match(rf"^@?(?:_root_\.)?{re.escape(thm_name)}(?:\.\{{[^}}]*\}})?\s*:", actual)
    if actual_match:
        report["checked_signature"] = " ".join(actual[actual_match.end() :].split())
    receipt = infos.get(check_line + 1, "")
    leak = re.fullmatch(
        re.escape(f"'{thm_name}' depends on axioms: ") + r"\[([^\]]*)\]",
        receipt,
    )
    if leak:
        report["axioms"] = [x.strip() for x in leak[1].split(",") if x.strip()]

    if errors or run.returncode or run.stderr.strip():
        verdict = "LEAN_VERIFICATION_FAILED"
        if (
            errors
            and expected_signature is not None
            and all(m["pos"]["line"] > check_line + 1 for m in errors)
        ):
            verdict = "TYPE_ORACLE_MISMATCH"
        detail = "\n".join(f"Line {m['pos']['line']}: {m['data']}" for m in errors)
        return _finish(_fail(detail or run.stderr or f"Lean exited with {run.returncode}", verdict))

    if leak:
        disallowed = set(report["axioms"]) - set(allowed_axioms)
        if disallowed:
            return _finish(
                _fail(
                    f"Disallowed axioms {sorted(disallowed)} in {receipt}",
                    "AXIOM_LEAK_DETECTED",
                )
            )
    elif receipt != f"'{thm_name}' does not depend on any axioms":
        return _finish(_fail("Missing named compiler axiom receipt"))

    if not report["checked_signature"]:
        return _finish(_fail("Missing named compiler signature receipt"))

    if expected_signature is not None:
        wanted = infos.get(check_line + 3, "")
        oracle_match = re.match(rf"^@?(?:_root_\.)?{re.escape(oracle)}(?:\.\{{[^}}]*\}})?\s*:", wanted)
        if not oracle_match or report["checked_signature"] != " ".join(
            wanted[oracle_match.end() :].split()
        ):
            return _finish(_fail("Checked type differs from the expected type", "TYPE_ORACLE_MISMATCH"))

    report.update(verified=True, verdict=ir.VERDICT_PROVED, exit_code=0)
    return _finish(report)


def _bundle_v_set(bundle: PrcBundle, checked: ir.CompileCheckResult) -> tuple[str, ...]:
    target = _find_target_decl(bundle)
    if target is not None:
        return tuple(checked.v_set_map.get(target.id, ()))
    for key in ("monitor_id", "run_id", "system_id"):
        if key in bundle.query:
            return tuple(checked.v_set_map.get(bundle.query[key], ()))
    combined: set[str] = set()
    for d in bundle.declarations:
        if isinstance(d, (ClaimDecl, RunMonitorDecl)):
            combined.update(checked.v_set_map.get(d.id, ()))
    return tuple(sorted(combined))


def _maybe_write_lean(emit_lean_path: Path | None, source: str) -> None:
    if emit_lean_path is not None:
        Path(emit_lean_path).write_text(source, encoding="utf-8")


def _refutation_bundle(bundle: PrcBundle) -> PrcBundle:
    if bundle.stage in {"refute", "check_claim"}:
        return bundle
    query = dict(bundle.query)
    if query.get("kind") == bundle.stage:
        query["kind"] = "refute"
    return replace(bundle, stage="refute", query=query, raw={**bundle.raw, "stage": "refute", "query": query})


def compile_target_a(
    bundle: PrcBundle,
    *,
    verify_lean: bool = True,
    allow_refutation_fallback: bool = True,
    bound_n: int = 4,
    bound_k: int = 8,
    smt_mode: str = "off",
    use_dsl: bool = False,
    emit_lean_path: Path | None = None,
    manifest: Any = None,
    timeout_seconds: int | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Compile a Typed PRC IR bundle targeting `CompilerTarget*` (Target A)."""
    try:
        ir.validate_bundle_selectors(bundle)
        checked = ir.compile_check_bundle(bundle)
        if bundle.stage == "reading_lock":
            if not checked.ok:
                return checked.to_dict()
            bounds = {"bound_n": bound_n, "bound_k": bound_k} if "sub_ids" in bundle.query else {}
            return target_b._reading(bundle, verify_lean, repo_root, smt_mode=smt_mode, **bounds)
        target_decl = _find_target_decl(bundle)
        _validate_query_obligation(bundle, target_decl)
        resolved = resolve_theorem_target(bundle, target_decl, manifest=manifest)
        spec: TheoremSpec | None = resolved["spec"]
        system = _selected_context(bundle, SysDecl, "system_id")
        if target_decl is None or isinstance(target_decl, (LawDecl, ClaimDecl)):
            target_b._check_goal_overlays(bundle, target_decl, system)
        if target_decl is None and (spec is not None or "theorem" in bundle.query):
            _query_law(bundle)
    except _QueryOverride as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 4, "detail": str(exc)}
    except ir.PrcCompileError as exc:
        return {
            "verdict": exc.code,
            "exit_code": ir.verdict_exit_code(exc.code),
            **exc.to_dict(),
        }

    except (ValueError, TypeError, KeyError) as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}

    # Schema check for [S3] offers
    if bundle.stage == "schema_check" and checked.ok:
        return checked.to_dict()

    # Firewall 2 static block vs explicit ParamIndep counter-parameter certificate
    has_param_indep_cert = isinstance(target_decl, LawDecl) and target_decl.param_indep_cert is not None
    is_param_indep_query = target_b._key(bundle.query.get("kind", bundle.query.get("schema", ""))) in {
        "paramindep",
        "modalparamindep",
    }

    if not checked.ok:
        if (
            checked.verdict == ir.COMPILE_ERR_SMUGGLE
            and bundle.stage in {"refute", "check_claim"}
            and isinstance(target_decl, LawDecl)
            and (has_param_indep_cert or is_param_indep_query)
        ):
            diagnostic_law = replace(target_decl, target_stratum=None)
            diagnostic_bundle = replace(
                bundle,
                declarations=tuple(
                    diagnostic_law if d is target_decl else d for d in bundle.declarations
                ),
                by_id={**bundle.by_id, target_decl.id: diagnostic_law},
            )
            remaining = ir.compile_check_bundle(diagnostic_bundle)
            if not remaining.ok:
                return remaining.to_dict()
            res = target_b.evaluate_target_b(
                diagnostic_bundle,
                bound_n=bound_n,
                bound_k=bound_k,
                smt_mode=smt_mode,
                verify_lean=verify_lean,
                repo_root=repo_root,
            )
            if res.get("lean_source"):
                _maybe_write_lean(emit_lean_path, res["lean_source"])
            return res
        out = checked.to_dict()
        if checked.verdict == ir.COMPILE_ERR_SMUGGLE:
            out["firewall2_note"] = "Mechanism/empirical dynamics cannot entail Stratum 3 norms (`独不推义`)."
        return out

    if bundle.stage == "compiler_typecheck" and (
        is_param_indep_query
        or has_param_indep_cert
    ):
        return {
            "verdict": ir.COMPILE_ERR_SMUGGLE,
            "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_SMUGGLE),
            "firewall2_note": "ParamIndep blocks [S1]/[S2] -> [S3] entailment (`独不推义`).",
        }

    if bundle.stage == "compiler_typecheck":
        return checked.to_dict()

    # Explicit ParamIndep certificate request (e.g., G05.b_cert)
    if (is_param_indep_query or has_param_indep_cert) and bundle.stage in {"refute", "check_claim", "compile"}:
        ref_bundle = _refutation_bundle(bundle)
        res = target_b.evaluate_target_b(
            ref_bundle,
            bound_n=bound_n,
            bound_k=bound_k,
            smt_mode=smt_mode,
            verify_lean=verify_lean,
            repo_root=repo_root,
        )
        if res.get("lean_source"):
            _maybe_write_lean(emit_lean_path, res["lean_source"])
        return {**res, "target_lib": CORE_LIBRARY}

    v_set = _bundle_v_set(bundle, checked)
    taint_info = {"V_set": list(v_set), "v_set_map": {k: list(v) for k, v in checked.v_set_map.items()}}

    # Authored ASTs are the obligation; query text may only repeat that same AST.
    authored_ast: Mapping[str, Any] | None = None
    ast: Mapping[str, Any] | None = None
    try:
        if isinstance(target_decl, (LawDecl, ClaimDecl)):
            authored_ast = ir.authored_prop_ast(target_decl)
        prop_queries = [src["prop_expr"] for src in ir.query_selector_sources(bundle) if "prop_expr" in src]
        if prop_queries:
            bound = ir.declaration_bound_names(target_decl)
            parsed = ir.parse_prop_expr(prop_queries[0], bound=bound)
            if any(ir.parse_prop_expr(q, bound=bound) != parsed for q in prop_queries[1:]):
                raise ValueError("Conflicting query propositions")
            if isinstance(target_decl, (LawDecl, ClaimDecl)):
                if authored_ast is None or not _same_ir(parsed, authored_ast):
                    raise ValueError("query.prop_expr conflicts with the authored declaration")
            elif target_decl is not None or any(isinstance(d, (LawDecl, ClaimDecl)) for d in bundle.declarations):
                raise ValueError("query.prop_expr cannot override a declaration target")
            else:
                ast = parsed
        if authored_ast is not None:
            expanded = target_b._expand_law_aliases(authored_ast, target_b._law_alias_bindings(target_decl), target_decl.params)
            if not target_b._is_scale_node(expanded):
                ast = authored_ast
        if ast is not None:
            ast, atoms = _elaborate_prop_aliases(
                ast, (target_decl.let_aliases or target_decl.aliases) if isinstance(target_decl, (LawDecl, ClaimDecl)) else {},
                target_decl.params if isinstance(target_decl, (LawDecl, ClaimDecl)) else {},
                bundle.declarations,
            )
    except (ValueError, TypeError, KeyError, ir.PrcCompileError) as exc:
        return {"verdict": ir.COMPILE_ERR_PRECEDENCE, "exit_code": 4,
                "target_lib": CORE_LIBRARY, "detail": str(exc), "taint": taint_info}

    if ast is not None:
        imports = ["import CompilerTarget"] + (["import DaoliDSL"] if use_dsl else [])
        opens = ["open scoped Daoli.Target"] + (["open scoped Daoli.DSL"] if use_dsl else [])
        if not atoms:
            holds = ir.eval_prop_expr(ast)
            if not holds:
                inner_sig = f"¬ ({_emit_prop_ast_lean(ast)})"
                inner_proof = f"fun h => {_prove_false_ast_lean(ast, 'h')}"
                sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
                src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
                _maybe_write_lean(emit_lean_path, src)
                if not verify_lean:
                    return {
                        "verdict": ir.VERDICT_REFUTED,
                        "exit_code": 3,
                        "target_lib": CORE_LIBRARY,
                        "prop_expr": ir.format_prop_expr(ast),
                        "lean_source": src,
                        "expected_signature": sig,
                        "taint": taint_info,
                    }
                ver = verify_target_a_lean(
                    src,
                    expected_signature=sig,
                    allowed_axioms=frozenset(),
                    repo_root=repo_root,
                )
                verdict = ir.VERDICT_REFUTED if ver["verified"] else ver["verdict"]
                exit_code = 3 if ver["verified"] else ver["exit_code"]
                return {
                    "verdict": verdict,
                    "exit_code": exit_code,
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "lean_source": src,
                    "expected_signature": sig,
                    "lean_verification": ver,
                    "taint": taint_info,
                }
            inner_sig = _emit_prop_ast_lean(ast)
            inner_proof = _prove_prop_ast_lean(ast)
            # For PR1 `前[False] ⊩ (True ↔ False)`, preserve surface notation directly
            if (
                ast["op"] == "pre_imp"
                and len(ast["premises"]) == 1
                and ast["premises"][0] == {"op": "bool", "value": False}
                and ast["conclusion"] == {"op": "iff", "left": {"op": "bool", "value": True}, "right": {"op": "bool", "value": False}}
            ):
                inner_sig = "前[False] ⊩ (True ↔ False)"
                inner_proof = "fun hFalse => ⟨fun _ => hFalse, fun h => False.elim h⟩"
        else:
            if len(atoms) > 12:
                return {
                    "verdict": ir.VERDICT_UNDECIDED_BOUNDED,
                    "exit_code": 0,
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "reason": "too_many_symbolic_atoms",
                    "taint": taint_info,
                }
            counterexample: dict[str, bool] | None = None
            for bits in itertools.product((False, True), repeat=len(atoms)):
                env = dict(zip(atoms, bits))
                if not ir.eval_prop_expr(ast, env):
                    counterexample = env
                    break
            quant = " ".join(f"({a} : Prop)" for a in atoms)
            inner_prop = _emit_prop_ast_lean(ast)
            if counterexample is not None:
                subst_ast = _subst_prop_atoms(ast, counterexample)
                inst_args = " ".join("True" if counterexample[a] else "False" for a in atoms)
                inner_sig = f"¬ (∀ {quant}, {inner_prop})"
                inner_proof = f"fun h => {_prove_false_ast_lean(subst_ast, f'(h {inst_args})')}"
                sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
                src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
                _maybe_write_lean(emit_lean_path, src)
                if not verify_lean:
                    return {
                        "verdict": ir.VERDICT_REFUTED,
                        "exit_code": 3,
                        "target_lib": CORE_LIBRARY,
                        "prop_expr": ir.format_prop_expr(ast),
                        "counterexample": counterexample,
                        "lean_source": src,
                        "expected_signature": sig,
                        "taint": taint_info,
                    }
                ver = verify_target_a_lean(
                    src,
                    expected_signature=sig,
                    allowed_axioms=frozenset(),
                    repo_root=repo_root,
                )
                verdict = ir.VERDICT_REFUTED if ver["verified"] else ver["verdict"]
                exit_code = 3 if ver["verified"] else ver["exit_code"]
                return {
                    "verdict": verdict,
                    "exit_code": exit_code,
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "counterexample": counterexample,
                    "lean_source": src,
                    "expected_signature": sig,
                    "lean_verification": ver,
                    "taint": taint_info,
                }
            body_proof = _prove_intuitionistic_prop_lean(ast)
            if body_proof is None:
                return {
                    "verdict": ir.COMPILE_ERR_MISSING_PREMISE,
                    "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_MISSING_PREMISE),
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "missing_premises": [
                        {
                            "theorem": "CoreProp",
                            "missing_binder": "Classical.em",
                            "role": "classical_axiom",
                            "expected_type": f"∀ {quant}, {inner_prop}",
                            "ir_location": "query.prop_expr",
                        }
                    ],
                    "taint": taint_info,
                }
            inner_sig = f"∀ {quant}, {inner_prop}"
            inner_proof = f"fun {' '.join('_' for _ in atoms)} => {body_proof}"
        sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
        src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
        _maybe_write_lean(emit_lean_path, src)
        if not verify_lean:
            return {
                "verdict": ir.VERDICT_OBLIGATION_EMITTED,
                "exit_code": 0,
                "target_lib": CORE_LIBRARY,
                "lean_source": src,
                "expected_signature": sig,
                "taint": taint_info,
            }
        ver = verify_target_a_lean(
            src,
            expected_signature=sig,
            allowed_axioms=frozenset(),
            repo_root=repo_root,
        )
        return {
            "verdict": ver["verdict"],
            "exit_code": ver["exit_code"],
            "target_lib": CORE_LIBRARY,
            "lean_source": src,
            "expected_signature": sig,
            "lean_verification": ver,
            "taint": taint_info,
        }

    # Direct PR3 OrderedScale comparison check on SysDecl ops
    if isinstance(target_decl, (LawDecl, ClaimDecl)) and target_b._has_periphery_obligation(
            {"premises": target_decl.premises, "conclusion": target_decl.conclusion, "expr": target_decl.raw.get("expr")}):
        return {"verdict": ir.VERDICT_UNBOUNDED_DELEGATE, "exit_code": ir.verdict_exit_code(ir.VERDICT_UNBOUNDED_DELEGATE),
                "target_lib": PERIPHERY_LIBRARY, "taint": taint_info}
    if (system and target_decl is None and spec is None and "theorem" not in bundle.query
            and (system.scale_sort == "realPeriphery" or target_b._is_scale_problem(system.raw))):
        # Only the direct Nat comparison fragment has a Core proof generator.
        # Preserve the complete obligation when using the bounded evaluator.
        try:
            problem = target_b._problem(bundle)
            comparisons = []
            targets = () if problem["_system_delegates"] else target_b._scale_targets(problem)
            for node in targets:
                while isinstance(node, Mapping) and "expr" in node and "op" not in node:
                    node = node["expr"]
                comparisons.append(ir.parse_authored_expr(node, bound=problem["_bound"]))
            direct = (not problem.get("premises") and all(
                isinstance(op, Mapping) and op.get("op") in target_b._SCALE_CMP_MAP and
                (ir.resolve_node_scale(op) or system.scale_sort) in {"natOrderedScale", "natEqScale"}
                for op in comparisons))
        except (KeyError, TypeError, ValueError) as exc:
            return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}
        if not direct or problem["_system_delegates"] or target_b._has_periphery_obligation(problem):
            evaluation = bundle if bundle.stage == "witness" else _refutation_bundle(bundle)
            result = target_b.evaluate_target_b(evaluation, bound_n=bound_n, bound_k=bound_k,
                                                verify_lean=verify_lean, smt_mode=smt_mode, repo_root=repo_root)
            if result.get("lean_source"):
                _maybe_write_lean(emit_lean_path, result["lean_source"])
            return {"taint": taint_info, **result}

        allow_scale_refute = bundle.stage == "refute" or (
            allow_refutation_fallback and bundle.stage != "witness"
        )
        try:
            built = _build_core_scale_source(bundle, v_set, use_dsl, allow_refutation=allow_scale_refute,
                                             comparisons=comparisons)
        except (KeyError, TypeError, ValueError) as exc:
            return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}
        src = str(built["lean_source"])
        sig = str(built["expected_signature"])
        if not built["all_hold"]:
            if not built["refuted"]:
                if bundle.stage == "witness":
                    return {
                        "verdict": ir.VERDICT_UNDECIDED_BOUNDED,
                        "exit_code": 0,
                        "target_lib": CORE_LIBRARY,
                        "expected_signature": sig,
                        "taint": taint_info,
                    }
                return {
                    "verdict": ir.COMPILE_ERR_MISSING_PREMISE,
                    "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_MISSING_PREMISE),
                    "target_lib": CORE_LIBRARY,
                    "expected_signature": sig,
                    "missing_premises": [
                        {
                            "theorem": "CoreScale",
                            "missing_binder": "scale_inequality",
                            "role": "scale_check",
                            "expected_type": sig,
                            "ir_location": "query.system_id",
                        }
                    ],
                    "taint": taint_info,
                }
            _maybe_write_lean(emit_lean_path, src)
            if not verify_lean:
                return {
                    "verdict": ir.VERDICT_REFUTED,
                    "exit_code": 3,
                    "target_lib": CORE_LIBRARY,
                    "lean_source": src,
                    "expected_signature": sig,
                    "taint": taint_info,
                }
            ver = verify_target_a_lean(
                src,
                expected_signature=sig,
                allowed_axioms=frozenset(),
                repo_root=repo_root,
            )
            verdict = ir.VERDICT_REFUTED if ver["verified"] else ver["verdict"]
            exit_code = 3 if ver["verified"] else ver["exit_code"]
            return {
                "verdict": verdict,
                "exit_code": exit_code,
                "target_lib": CORE_LIBRARY,
                "lean_source": src,
                "expected_signature": sig,
                "lean_verification": ver,
                "taint": taint_info,
            }
        _maybe_write_lean(emit_lean_path, src)
        if not verify_lean:
            return {
                "verdict": ir.VERDICT_OBLIGATION_EMITTED,
                "exit_code": 0,
                "target_lib": CORE_LIBRARY,
                "lean_source": src,
                "expected_signature": sig,
                "taint": taint_info,
            }
        ver = verify_target_a_lean(
            src,
            expected_signature=sig,
            allowed_axioms=frozenset(),
            repo_root=repo_root,
        )
        return {
            "verdict": ver["verdict"],
            "exit_code": ver["exit_code"],
            "target_lib": CORE_LIBRARY,
            "lean_source": src,
            "expected_signature": sig,
            "lean_verification": ver,
            "taint": taint_info,
        }

    target_lib: str = resolved["target_lib"]
    allowed_axioms: frozenset[str] = resolved["allowed_axioms"]
    try:
        localization = _localize_obligation(bundle, target_decl, resolved)
    except (ValueError, TypeError, KeyError) as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}

    # Bounded synthesis / OpenFuture / unproved finite laws delegate to Target B on refute/check_claim
    if spec is None or not localization["complete"]:
        missing_list = localization["missing_premises"]
        if not missing_list and target_decl is not None:
            missing_list = [
                {
                    "theorem": resolved["resolved_theorem"] or target_decl.id,
                    "missing_binder": "unmatched_obligation",
                    "role": "theorem_match",
                    "expected_type": "Registered CompilerTarget theorem",
                    "ir_location": target_decl.id,
                }
            ]
        # A manifest telescope is an abstract obligation. A failed binder match
        # can be refuted only when the bundle also supplies a finite instance.
        finite_instance = (isinstance(target_decl, PairDecl) or
                           system is not None and system.carrier.get("kind") not in {"Nat", "Real"})
        query_only_theorem = target_decl is None and (spec is not None or "theorem" in bundle.query)
        if (allow_refutation_fallback and target_lib != PERIPHERY_LIBRARY and not query_only_theorem
                and (spec is None or finite_instance)):
            ref_bundle = _refutation_bundle(bundle)
            tb = target_b.evaluate_target_b(
                ref_bundle,
                bound_n=bound_n,
                bound_k=bound_k,
                smt_mode=smt_mode,
                verify_lean=verify_lean,
                repo_root=repo_root,
            )
            if tb["verdict"] == ir.VERDICT_REFUTED:
                if tb.get("lean_source"):
                    _maybe_write_lean(emit_lean_path, tb["lean_source"])
                return {
                    "taint": taint_info,
                    **tb,
                    "target_lib": target_lib,
                    "missing_premises": missing_list,
                }
            if tb["verdict"] == ir.VERDICT_UNBOUNDED_DELEGATE or tb["exit_code"] in (1, 2, 4):
                return {**tb, "target_lib": target_lib, "missing_premises": missing_list}
        return {
            "verdict": ir.COMPILE_ERR_MISSING_PREMISE,
            "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_MISSING_PREMISE),
            "target_lib": target_lib,
            "theorem": localization["theorem"],
            "missing_premises": missing_list,
            "taint": taint_info,
        }

    # Check if a finite instance refutes even when spec matched (e.g. G06 quotient blindness, G07 clocks, G08 anti_ranking, G15.a vs G01.b_rival)
    check_finite = bundle.stage == "refute" or (
        bundle.stage == "compile" and system is not None and "clocks" in system.raw
    )
    if (allow_refutation_fallback and check_finite and not spec.is_dynamic_manifest
            and spec.supports_finite_refutation
            and spec.builtin_spec_id in {"quotient_blindness", "competing_clocks_iff", "anti_ranking"}):
        ref_bundle = _refutation_bundle(bundle)
        tb = target_b.evaluate_target_b(
            ref_bundle, bound_n=bound_n, bound_k=bound_k, smt_mode=smt_mode,
            verify_lean=verify_lean, repo_root=repo_root,
        )
        if tb["verdict"] == ir.VERDICT_REFUTED or tb["exit_code"] in (1, 2, 4):
            if tb.get("lean_source"):
                _maybe_write_lean(emit_lean_path, tb["lean_source"])
            return {"taint": taint_info, **tb, "target_lib": target_lib}

    # Emit Lean 4 obligation targeting CompilerTarget / Way / Periphery (+ optional DaoliDSL)
    try:
        src, sig = _emit_theorem_obligation_lean(bundle, spec, target_decl, v_set, use_dsl)
    except (ValueError, TypeError, KeyError) as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}
    _maybe_write_lean(emit_lean_path, src)
    if not verify_lean:
        return {
            "verdict": ir.VERDICT_OBLIGATION_EMITTED,
            "exit_code": 0,
            "target_lib": target_lib,
            "theorem": spec.lean_thm,
            "en_theorem": spec.en_thm,
            "use_dsl": use_dsl,
            "lean_source": src,
            "expected_signature": sig,
            "taint": taint_info,
        }

    extra_imports = (
        frozenset({spec.module})
        if spec.is_dynamic_manifest and spec.module
        else frozenset()
    )
    ver = verify_target_a_lean(
        src,
        expected_signature=sig,
        allowed_axioms=allowed_axioms,
        extra_allowed_imports=extra_imports,
        timeout_seconds=timeout_seconds,
        repo_root=repo_root,
    )
    return {
        "verdict": ver["verdict"],
        "exit_code": ver["exit_code"],
        "target_lib": target_lib,
        "theorem": spec.lean_thm,
        "en_theorem": spec.en_thm,
        "use_dsl": use_dsl,
        "execution_class": spec.execution_class,
        "lean_source": src,
        "expected_signature": sig,
        "lean_verification": ver,
        "taint": taint_info,
    }
