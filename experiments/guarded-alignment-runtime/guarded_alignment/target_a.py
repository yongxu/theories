"""Target A Compiler: compiles Typed PRC IR obligations to CompilerTarget Lean 4.

Pure Python 3.11+ standard library (`-O`-safe, zero `assert` statements, exact `Fraction`).
Routes obligations across three Lean 4 target libraries:
  - `CompilerTarget` (`[S1/0ax]`, strict `[]` axioms)
  - `CompilerTarget.Way` (`«见道».«跨种同道收敛»`, strict `[]` axioms)
  - `CompilerTarget.Periphery` (`[S1/Std3]`, axioms subset of `{propext, Classical.choice, Quot.sound}`)
plus optional `DaoliDSL` (`use_dsl=True`) for surface macro elaboration.
"""

from __future__ import annotations

import itertools
import json
import re
import subprocess
import tempfile
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Mapping, Sequence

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

STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_FORBIDDEN_TARGET_A_CORE = re.compile(
    r"\b(?:sorry(?:Ax)?|axiom|propext|Classical\.choice|Quot\.sound|simp(?:a|_all)?|"
    r"decide|native_decide|run_cmd|initialize|builtin_initialize|"
    r"Nat\.lt_of_sub_eq_succ|Lean\.ofReduceBool|unsafe|implemented_by|admit)\b|#eval\b"
)

_FORBIDDEN_TARGET_A_PERIPHERY = re.compile(
    r"\b(?:sorry(?:Ax)?|axiom|decide|native_decide|run_cmd|initialize|builtin_initialize|"
    r"Lean\.ofReduceBool|unsafe|implemented_by|admit)\b|#eval\b"
)

_FORBIDDEN_TARGET_A_SYNTAX = re.compile(
    r"(?:\b(?:local|scoped)\s+)?\b(?:notation3?|macro(?:_rules)?|syntax(?:_cat)?|"
    r"declare_syntax_cat|elab(?:_rules)?|infix[lr]?|prefix|postfix|attribute)\b"
    r"|\b(?:def|abbrev|opaque|structure|inductive|class|instance|theorem|lemma|axiom)\s+"
    r"(?:_root_\.)?(?:\b(?:False|True|Nat|Prop|Eq|And|Or|Not|Iff|Bool|Unit|Empty|Type|Sort)\b|"
    r"«(?:False|True|Nat|Prop|Eq|And|Or|Not|Iff|Bool|Unit|Empty|Type|Sort)»)"
    r"|\bnamespace\s+(?:Init|Lean|Std|IO|System|Daoli|Becoming|ConstructiveSynthesis|"
    r"OperationalSpace|UmegakiDPI|SymbolicFlow)\b"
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
_LEAN_RESERVED_ATOMS: frozenset[str] = frozenset(
    {
        "let",
        "fun",
        "in",
        "by",
        "match",
        "with",
        "where",
        "if",
        "then",
        "else",
        "theorem",
        "def",
        "abbrev",
        "axiom",
        "Prop",
        "Type",
        "Sort",
        "sorry",
        "admit",
    }
)


def _strip_lean_comments(source: str) -> str:
    """Replace Lean line/block comments with spaces while preserving newlines and strings."""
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
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _extract_lean_imports(
    stripped_source: str,
    allowed_imports: frozenset[str],
) -> tuple[list[str], str | None]:
    """Extract and validate top-level Lean `import` statements."""
    found: list[str] = []
    seen: set[str] = set()
    for raw_line in stripped_source.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line == "import" or line.startswith("import "):
            mods = line.split()[1:]
            if not mods:
                return [], "Empty Lean import statement"
            for mod in mods:
                if not lean_witness._NAME.fullmatch(mod) or mod not in allowed_imports:
                    return [], f"Unauthorized Lean import: {mod}"
                if mod not in seen:
                    seen.add(mod)
                    found.append(mod)
    ordered = [m for m in _IMPORT_ORDER if m in seen]
    for m in found:
        if m not in ordered:
            ordered.append(m)
    return ordered, None


def _norm_key(text: Any) -> str:
    return re.sub(r"[\s_.\-«»()]", "", str(text or "")).casefold()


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


_THEOREM_SPEC_LIST: tuple[TheoremSpec, ...] = (
    TheoremSpec(
        spec_id="quotient_blindness",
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
        target_lib=CORE_LIBRARY,
        lean_thm="Daoli.Target.«偶环中和守核_泛»",
        en_thm="Daoli.EN.Target.cyclic_pair_scale_invariant",
        allowed_axioms=frozenset(),
        aliases=frozenset(
            {
                "偶环中和守核泛",
                "偶环中和守核",
                "cyclicpairscaleinvariant",
                "cyclicpairdissipativeinvariant",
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
        target_lib=PERIPHERY_LIBRARY,
        lean_thm="OperationalSpace.DonskerVaradhan.dv_gap_eq_kl",
        en_thm="Daoli.EN.TargetPeriphery.dv_gap_eq_kl",
        allowed_axioms=STANDARD_AXIOMS,
        aliases=frozenset(
            {
                "险差即熵",
                "dvgapeqkl",
                "operationalspacedvgapeqkl",
                "operationalspacedonskervaradhandvgapeqkl",
                "daolitargetperiphery险差即熵",
                "daolientargetperipherydvgapeqkl",
                "continuousperiphery",
            }
        ),
        binders=(
            BinderSpec("hπ", "is_full_support_prior", "OperationalSpace.DonskerVaradhan.IsFullSupportPrior S π", frozenset({"isfullsupportprior", "fullsupport", "hpi", "hπ"})),
            BinderSpec("hq", "is_simplex_dist", "OperationalSpace.DonskerVaradhan.IsSimplexDist S q", frozenset({"issimplexdist", "simplex", "hq"})),
            BinderSpec("hθ", "pos_theta", "0 < θ", frozenset({"lt", "gt", "postheta", "htheta", "hθ"})),
        ),
        supports_finite_refutation=False,
    ),
    TheoremSpec(
        spec_id="umegaki_dpi_kraus",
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


def _find_target_decl(bundle: PrcBundle) -> LawDecl | ClaimDecl | PairDecl | None:
    q = bundle.query
    for key in ("law_id", "claim_id", "target_claim_id", "pair_id"):
        ref = q.get(key)
        if isinstance(ref, str) and ref in bundle.by_id:
            decl = bundle.by_id[ref]
            if isinstance(decl, (LawDecl, ClaimDecl, PairDecl)):
                return decl
    laws = [d for d in bundle.declarations if isinstance(d, LawDecl)]
    if len(laws) == 1:
        return laws[0]
    claims = [d for d in bundle.declarations if isinstance(d, ClaimDecl)]
    if len(claims) == 1:
        return claims[0]
    pairs = [d for d in bundle.declarations if isinstance(d, PairDecl)]
    if len(pairs) == 1:
        return pairs[0]
    return None


def resolve_theorem_target(
    bundle: PrcBundle,
    decl: LawDecl | ClaimDecl | PairDecl | None = None,
) -> dict[str, Any]:
    """Resolve the Target A theorem specification, target Lean library, and axiom profile."""
    if decl is None:
        decl = _find_target_decl(bundle)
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

    matched: TheoremSpec | None = None
    for cand in candidates:
        k = _norm_key(cand)
        if k in _ALIAS_INDEX:
            matched = _ALIAS_INDEX[k]
            break

    # Fall back to Periphery detection if any SysDecl/LawDecl marks S1/Std3 or realPeriphery
    if matched is None:
        is_periphery = any(
            isinstance(d, SysDecl)
            and (d.is_continuous_periphery or d.scale_sort == "realPeriphery")
            for d in bundle.declarations
        ) or (
            isinstance(decl, (LawDecl, ClaimDecl)) and decl.stratum == "S1/Std3"
        )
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

    return {
        "spec": matched,
        "target_lib": matched.target_lib,
        "allowed_axioms": matched.allowed_axioms,
        "resolved_theorem": matched.lean_thm,
    }


def _premise_tokens(prem: Mapping[str, Any]) -> set[str]:
    toks: set[str] = set()
    for field in ("id", "op", "kind", "name", "binder"):
        if field in prem and prem[field] is not None:
            toks.add(_norm_key(prem[field]))
    return toks


def localize_missing_premises(
    bundle: PrcBundle,
    law: LawDecl | ClaimDecl | PairDecl,
) -> dict[str, Any]:
    """Check submitted premises against the ordered dependent theorem telescope."""
    resolved = resolve_theorem_target(bundle, law)
    spec: TheoremSpec | None = resolved["spec"]
    if spec is None:
        return {
            "theorem": resolved["resolved_theorem"] or law.id,
            "target_lib": resolved["target_lib"],
            "missing_premises": [],
            "satisfied_binders": [],
            "complete": True,
        }

    premises = tuple(law.premises) if isinstance(law, (LawDecl, ClaimDecl)) else ()
    # Also collect query-level premises if provided there
    if not premises and isinstance(bundle.query.get("premises"), Sequence):
        premises = tuple(
            p if isinstance(p, Mapping) else {"op": str(p)}
            for p in bundle.query["premises"]
        )

    present_tokens: list[set[str]] = [_premise_tokens(p) for p in premises]
    missing: list[dict[str, Any]] = []
    satisfied: list[str] = []

    if spec.spec_id == "coupled_pair_scale":
        pairs = [d for d in bundle.declarations if isinstance(d, PairDecl)]
        pair = law if isinstance(law, PairDecl) else (pairs[0] if len(pairs) == 1 else None)
        for binder in spec.binders:
            ok = False
            if binder.role == "interchange":
                ok = bool(pair and pair.interchange_proof) or any(
                    bool(t & binder.op_aliases) for t in present_tokens
                )
            elif binder.role == "right_cancellative":
                ok = bool(pair and pair.right_cancellative_proof) or any(
                    bool(t & binder.op_aliases) for t in present_tokens
                )
            elif binder.role == "cyclic_neutral":
                guard = (pair.allowed.get("guard") if pair else "") or ""
                ok = guard in {"draw_le_supply", "neutral"} or any(
                    bool(t & binder.op_aliases) for t in present_tokens
                )
            if ok:
                satisfied.append(binder.binder)
            else:
                missing.append(
                    {
                        "theorem": spec.lean_thm,
                        "missing_binder": binder.binder,
                        "role": binder.role,
                        "expected_type": binder.expected_type,
                        "ir_location": pair.id if pair else law.id,
                    }
                )
    elif spec.spec_id == "competing_clocks_iff":
        # Empty premise gate for biconditional; if claiming bare exists_escape, check window_open or clocks
        conc = law.conclusion if isinstance(law, (LawDecl, ClaimDecl)) else {}
        conc_op = _norm_key(conc.get("op") if isinstance(conc, Mapping) else "")
        goal_op = _norm_key(bundle.query.get("goal", ""))
        if conc_op == "iff":
            pass
        elif "existsescape" in {conc_op, goal_op} and not any(
            bool(t & {"windowopen", "几", "hwindow"}) for t in present_tokens
        ):
            # Check if competing clocks sys satisfies the inequality directly
            sys_decl = next(
                (
                    d
                    for d in bundle.declarations
                    if isinstance(d, SysDecl)
                    and d.carrier.get("kind") == "CompetingClocks"
                ),
                None,
            )
            clocks_ok = False
            if sys_decl is not None and isinstance(sys_decl.raw.get("clocks"), Sequence):
                vals = [ir.to_nonneg_frac(v, "clock") for v in sys_decl.raw["clocks"]]
                if len(vals) == 5:
                    clocks_ok = vals[0] + vals[1] < min(vals[2:])
            if not clocks_ok:
                missing.append(
                    {
                        "theorem": spec.lean_thm,
                        "missing_binder": "hWindow",
                        "role": "window_open",
                        "expected_type": "几[C]",
                        "ir_location": law.id,
                    }
                )
    elif spec.spec_id == "cross_species_way":
        # Check standpoint subset vs full cross_species
        is_standpoint_sub = (
            _norm_key(bundle.query.get("kind", "")) == "standpoint"
            or (isinstance(law, LawDecl) and bool(law.val_obj_decls))
        )
        active_binders = (
            tuple(
                b
                for b in spec.binders
                if b.role in {"coverage", "subtrue", "standpointinvariant"}
            )
            if is_standpoint_sub
            else spec.binders
        )
        for binder in active_binders:
            if any(bool(t & binder.op_aliases) for t in present_tokens):
                satisfied.append(binder.binder)
            else:
                missing.append(
                    {
                        "theorem": spec.lean_thm,
                        "missing_binder": binder.binder,
                        "role": binder.role,
                        "expected_type": binder.expected_type,
                        "ir_location": law.id,
                    }
                )
    else:
        # Ordered dependent telescope match
        if spec.spec_id == "residual_passthrough":
            explicit_params: dict[str, Any] = {}
            if isinstance(law, LawDecl) and law.params:
                explicit_params.update(law.params)
            else:
                for d in bundle.declarations:
                    if isinstance(d, SysDecl):
                        raw_params = d.raw.get("params")
                        if isinstance(raw_params, Mapping) and raw_params:
                            explicit_params.update(raw_params)
                        elif d.bindings:
                            explicit_params.update(d.bindings)
            if explicit_params:
                target_type = explicit_params.get("target")
                target_str = str(target_type or "")
                if "target" not in explicit_params or (
                    "→" not in target_str and "->" not in target_str
                ):
                    missing.append(
                        {
                            "theorem": spec.lean_thm,
                            "missing_binder": "target",
                            "role": "parameter",
                            "expected_type": "Nat → ℝ",
                            "ir_location": law.id,
                        }
                    )
        for binder in spec.binders:
            if any(bool(t & binder.op_aliases) for t in present_tokens):
                satisfied.append(binder.binder)
            else:
                missing.append(
                    {
                        "theorem": spec.lean_thm,
                        "missing_binder": binder.binder,
                        "role": binder.role,
                        "expected_type": binder.expected_type,
                        "ir_location": law.id,
                    }
                )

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
    if op == "not" and node["arg"].get("op") == "bool" and not node["arg"]["value"]:
        return "False.elim"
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
            return _prove_false_ast_lean(node["left"], f"{var}.1")
        return _prove_false_ast_lean(node["right"], f"{var}.2")
    if op == "or":
        return (
            f"(Or.elim {var} "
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
                node["right"], f"({var}.mp ({_prove_prop_ast_lean(node['left'])}))"
            )
        if not ir.eval_prop_expr(node["left"]) and ir.eval_prop_expr(node["right"]):
            return _prove_false_ast_lean(
                node["left"], f"({var}.mpr ({_prove_prop_ast_lean(node['right'])}))"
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
) -> dict[str, Any]:
    sys_decl = next((d for d in bundle.declarations if isinstance(d, SysDecl)), None)
    if sys_decl is None:
        raise ValueError("Scale obligation requires a SysDecl")
    imports = ["import CompilerTarget"]
    if use_dsl:
        imports.append("import DaoliDSL")
    opens = ["open scoped Daoli.Target", "open Becoming.Kernel.DissipativeOpen"]
    if use_dsl:
        opens.append("open scoped Daoli.DSL")

    items: list[dict[str, Any]] = []
    for op in sys_decl.ops:
        if op.get("op") in {"<=", "≤"}:
            sort = str(op.get("scale_sort", sys_decl.scale_sort))
            left = ir.to_exact_int(op["left"], "left")
            right = ir.to_exact_int(op["right"], "right")
            if left < 0 or right < 0:
                raise ValueError("Nat scale operands must be non-negative")
            if sort == "natOrderedScale":
                clause = f"({left} ≤[natOrderedScale] {right})"
                if left <= right:
                    if left == 0:
                        pos_proof = f"Nat.zero_le {right}"
                    else:
                        pos_proof = f"(Nat.le_refl {left})"
                        for _ in range(right - left):
                            pos_proof = f"(Nat.le_succ_of_le {pos_proof})"
                    items.append({"clause": clause, "holds": True, "pos": pos_proof, "neg": None})
                else:
                    term = "h"
                    for _ in range(right):
                        term = f"(Nat.le_of_succ_le_succ {term})"
                    neg_proof = f"(fun h => Nat.not_succ_le_zero {left - right - 1} {term})"
                    items.append({"clause": clause, "holds": False, "pos": None, "neg": neg_proof})
            elif sort == "natEqScale":
                clause = f"({left} ≤[natEqScale] {right})"
                if left == right:
                    items.append({"clause": clause, "holds": True, "pos": "rfl", "neg": None})
                else:
                    term = "h"
                    for _ in range(min(left, right)):
                        term = f"(Nat.succ.inj {term})"
                    items.append(
                        {
                            "clause": clause,
                            "holds": False,
                            "pos": None,
                            "neg": f"(fun h => Nat.noConfusion {term})",
                        }
                    )
            else:
                raise ValueError(f"Unsupported Core scale sort {sort!r}")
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


def _emit_theorem_obligation_lean(
    bundle: PrcBundle,
    spec: TheoremSpec,
    decl: LawDecl | ClaimDecl | PairDecl | None,
    v_set: Sequence[str],
    use_dsl: bool,
) -> tuple[str, str]:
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

    if spec.spec_id == "competing_clocks_iff":
        sys_decl = next(
            (
                d
                for d in bundle.declarations
                if isinstance(d, SysDecl)
                and d.carrier.get("kind") == "CompetingClocks"
            ),
            None,
        )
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

    elif spec.spec_id == "quotient_blindness":
        inner_sig = (
            "∀ {U : Type} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U}, "
            "同[R] u₁ u₂ → P u₁ → ¬ P u₂ → 闭[R] C → ¬ (∀ u, C u ↔ P u)"
        )
        inner_proof = (
            "fun hAgree hYes hNo hClosed => "
            "Daoli.Target.«同盲不可两全» hAgree hYes hNo hClosed"
        )

    elif spec.spec_id == "coupled_pair_scale":
        inner_sig = (
            "∀ {V : Type} (M : Becoming.Kernel.DissipativeOpen.OrderedScale V) "
            "(hI : Becoming.Kernel.DissipativeOpen.Interchange M) "
            "(hRC : Becoming.Kernel.DissipativeOpen.RightCancellative M) "
            "{X₁ U₁ Y₁ X₂ U₂ Y₂ : Type} "
            "(D₁ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₁ U₁ Y₁) "
            "(D₂ : Becoming.Kernel.DissipativeOpen.DiscreteDissipative V M X₂ U₂ Y₂) "
            "(R : V) (Allow : (X₁ × X₂) → (U₁ × U₂) → Prop), "
            "(∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) → "
            "D₁.draw u₁ (D₁.out x₁ u₁) +[M] D₂.draw u₂ (D₂.out x₂ u₂) ≤[M] "
            "D₁.supply u₁ (D₁.out x₁ u₁) +[M] D₂.supply u₂ (D₂.out x₂ u₂)) → "
            "闭[Becoming.Kernel.Modal.procStepRel ((Daoli.Target.coupledPairScale M hI D₁ D₂).toProcess Allow)] "
            "(fun p => D₁.storage p.1 +[M] D₂.storage p.2 ≤[M] R)"
        )
        inner_proof = (
            "fun M hI hRC D₁ D₂ R Allow hNeutral => "
            "(Daoli.Target.«偶环中和守核_泛» M hI hRC D₁ D₂ R Allow hNeutral).1"
        )

    elif spec.spec_id == "anti_ranking":
        inner_sig = (
            "∀ {C S : Type} (live : C → S → Prop) (le : S → S → Prop) "
            "(leTotal : ∀ x y, le x y ∨ le y x) {c d : C} {a b : S}, "
            "live c a → ¬ live c b → live d b → ¬ live d a → "
            "¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)"
        )
        inner_proof = (
            "fun live le leTotal hca hcb hdb hda => "
            "Becoming.Kernel.Enriched.total_refutes_crossed_relations live le leTotal hca hcb hdb hda"
        )

    elif spec.spec_id == "diagonal_incomplete":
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

    elif spec.spec_id == "diagonal_claims_incomplete":
        inner_sig = (
            "∀ {A : Type} (ψ : A → A → Prop), "
            "¬ ∀ g : A → Prop, Becoming.Kernel.Diagonal.Says Iff ψ g"
        )
        inner_proof = "fun ψ => Daoli.Target.«自指无全言» ψ"

    elif spec.spec_id == "param_indep":
        inner_sig = (
            "∀ {D V : Type} {law : D → V → Prop} "
            "(ind : Becoming.Kernel.Modal.ParamIndep law) {Target : D → V → Prop} "
            "{d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target d v₀), "
            "¬ (∀ d' v', law d' v' → Target d' v')"
        )
        inner_proof = (
            "fun ind holds fails => "
            "Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep ind holds fails"
        )

    elif spec.spec_id == "cross_species_way":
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

    elif spec.spec_id == "dv_gap_eq_kl":
        inner_sig = (
            "∀ {U : Type} (S : Finset U) (π ℓ q : U → ℝ) (θ : ℝ), "
            "OperationalSpace.DonskerVaradhan.IsFullSupportPrior S π → "
            "OperationalSpace.DonskerVaradhan.IsSimplexDist S q → "
            "0 < θ → "
            "OperationalSpace.DonskerVaradhan.riskSensitiveValue S π ℓ θ - "
            "OperationalSpace.DonskerVaradhan.dvObjective S π ℓ θ q = "
            "(1 / θ) * Becoming.FreeEnergy.divergence S q (OperationalSpace.DonskerVaradhan.tiltedLaw S π ℓ θ)"
        )
        inner_proof = (
            "fun S π ℓ q θ hπ hq hθ => "
            "OperationalSpace.DonskerVaradhan.dv_gap_eq_kl S π ℓ q (θ := θ) hπ hq hθ"
        )

    elif spec.spec_id == "umegaki_dpi_kraus":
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

    elif spec.spec_id == "residual_passthrough":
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

    sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
    src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
    return src, sig


def verify_target_a_lean(
    lean_source: str,
    *,
    thm_name: str = "compiled_thm",
    expected_signature: str | None = None,
    allowed_axioms: frozenset[str] = frozenset(),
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
        "expected_signature": expected_signature or "",
        "error": None,
    }

    def _fail(message: str, verdict: str = "LEAN_VERIFICATION_FAILED") -> dict[str, Any]:
        report.update(
            error=message,
            verdict=verdict,
            exit_code=ir.verdict_exit_code(verdict),
        )
        return report

    if not lean_witness._NAME.fullmatch(thm_name):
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

    allowed_imports = (
        _ALLOWED_PERIPHERY_IMPORTS if allowed_axioms else _ALLOWED_CORE_IMPORTS
    )
    candidate_imports, import_err = _extract_lean_imports(stripped_source, allowed_imports)
    if import_err:
        return _fail(import_err)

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

    try:
        root = (
            Path(repo_root).resolve()
            if repo_root is not None
            else Path(__file__).resolve().parents[3]
        )
        binary, path = lean_witness._toolchain(root)
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            cand_file = td_path / "Candidate.lean"
            cand_olean = td_path / "Candidate.olean"
            cand_file.write_text(lean_source, encoding="utf-8")
            env = {**lean_witness.os.environ, "LEAN_PATH": f"{td_path}:{path}"}
            run1 = subprocess.run(
                [
                    binary,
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
                timeout=120,
            )
            try:
                cand_msgs = [json.loads(line) for line in run1.stdout.splitlines() if line.strip()]
                cand_errors = [m for m in cand_msgs if m["severity"] in {"error", "warning"}]
            except (ValueError, KeyError, TypeError):
                return _fail(run1.stderr or run1.stdout or "Unreadable candidate compiler output")
            if cand_errors or run1.returncode or run1.stderr.strip() or not cand_olean.is_file():
                detail = "\n".join(f"Line {m['pos']['line']}: {m['data']}" for m in cand_errors)
                return _fail(detail or run1.stderr or f"Lean exited with {run1.returncode}")

            oracle_file = td_path / "OracleCheck.lean"
            oracle_file.write_text(oracle_src, encoding="utf-8")
            run = subprocess.run(
                [binary, "-DwarningAsError=true", "--json", oracle_file.name],
                cwd=td,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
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
        return _fail(detail or run.stderr or f"Lean exited with {run.returncode}", verdict)

    if leak:
        disallowed = set(report["axioms"]) - set(allowed_axioms)
        if disallowed:
            return _fail(
                f"Disallowed axioms {sorted(disallowed)} in {receipt}",
                "AXIOM_LEAK_DETECTED",
            )
    elif receipt != f"'{thm_name}' does not depend on any axioms":
        return _fail("Missing named compiler axiom receipt")

    if not report["checked_signature"]:
        return _fail("Missing named compiler signature receipt")

    if expected_signature is not None:
        wanted = infos.get(check_line + 3, "")
        oracle_match = re.match(rf"^@?(?:_root_\.)?{re.escape(oracle)}(?:\.\{{[^}}]*\}})?\s*:", wanted)
        if not oracle_match or report["checked_signature"] != " ".join(
            wanted[oracle_match.end() :].split()
        ):
            return _fail("Checked type differs from the expected type", "TYPE_ORACLE_MISMATCH")

    report.update(verified=True, verdict=ir.VERDICT_PROVED, exit_code=0)
    return report


def _bundle_v_set(bundle: PrcBundle, checked: ir.CompileCheckResult) -> tuple[str, ...]:
    q = bundle.query
    for key in ("claim_id", "monitor_id", "run_id"):
        cid = q.get(key)
        if isinstance(cid, str) and checked.v_set_map.get(cid):
            return checked.v_set_map[cid]
    combined: set[str] = set()
    for d in bundle.declarations:
        if isinstance(d, (ClaimDecl, RunMonitorDecl)):
            combined.update(checked.v_set_map.get(d.id, ()))
    return tuple(sorted(combined))


def _maybe_write_lean(emit_lean_path: Path | None, source: str) -> None:
    if emit_lean_path is not None:
        Path(emit_lean_path).write_text(source, encoding="utf-8")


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
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Compile a Typed PRC IR bundle targeting `CompilerTarget*` (Target A)."""
    try:
        checked = ir.compile_check_bundle(bundle)
    except ir.PrcCompileError as exc:
        return {
            "verdict": exc.code,
            "exit_code": ir.verdict_exit_code(exc.code),
            **exc.to_dict(),
        }

    # Reading-lock delegation
    if bundle.stage == "reading_lock":
        return target_b._reading(bundle, verify_lean, repo_root)

    # Schema check for [S3] offers
    if bundle.stage == "schema_check" and checked.ok:
        return checked.to_dict()

    # Firewall 2 static block vs explicit ParamIndep counter-parameter certificate
    target_decl = _find_target_decl(bundle)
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
        or any(isinstance(d, LawDecl) and d.param_indep_cert is not None for d in bundle.declarations)
    ):
        return {
            "verdict": ir.COMPILE_ERR_SMUGGLE,
            "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_SMUGGLE),
            "firewall2_note": "ParamIndep blocks [S1]/[S2] -> [S3] entailment (`独不推义`).",
        }

    # Explicit ParamIndep certificate request (e.g., G05.b_cert)
    if (is_param_indep_query or has_param_indep_cert) and bundle.stage in {"refute", "check_claim", "compile"}:
        ref_bundle = bundle if bundle.stage in {"refute", "check_claim"} else replace(bundle, stage="refute")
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

    # Direct PR1 propositional expression check (`prop_expr` in query)
    if "prop_expr" in bundle.query:
        try:
            ast = ir.parse_prop_expr(str(bundle.query["prop_expr"]))
        except ir.PrcCompileError as exc:
            return {
                "verdict": exc.code,
                "exit_code": ir.verdict_exit_code(exc.code),
                "target_lib": CORE_LIBRARY,
                **exc.to_dict(),
                "taint": taint_info,
            }
        atoms = _collect_prop_atoms(ast)
        bad_atoms = [
            a for a in atoms
            if a in _LEAN_RESERVED_ATOMS or _FORBIDDEN_TARGET_A_CORE.search(a)
        ]
        if bad_atoms:
            return {
                "verdict": ir.COMPILE_ERR_PRECEDENCE,
                "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_PRECEDENCE),
                "target_lib": CORE_LIBRARY,
                "detail": f"Reserved propositional atom(s): {bad_atoms}",
                "taint": taint_info,
            }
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
    sys_ops = [
        op
        for d in bundle.declarations
        if isinstance(d, SysDecl)
        for op in d.ops
        if op.get("op") in {"<=", "≤"}
    ]
    if sys_ops and target_decl is None:
        allow_scale_refute = bundle.stage == "refute" or (
            allow_refutation_fallback and bundle.stage != "witness"
        )
        built = _build_core_scale_source(
            bundle, v_set, use_dsl, allow_refutation=allow_scale_refute
        )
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

    resolved = resolve_theorem_target(bundle, target_decl)
    spec: TheoremSpec | None = resolved["spec"]
    target_lib: str = resolved["target_lib"]
    allowed_axioms: frozenset[str] = resolved["allowed_axioms"]

    # Localize missing premises against ordered dependent telescope
    localization = (
        localize_missing_premises(bundle, target_decl)
        if target_decl is not None
        else {
            "theorem": resolved["resolved_theorem"],
            "target_lib": target_lib,
            "missing_premises": [],
            "satisfied_binders": [],
            "complete": True,
        }
    )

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
        if allow_refutation_fallback and target_lib != PERIPHERY_LIBRARY:
            ref_bundle = (
                bundle
                if bundle.stage in {"refute", "check_claim"}
                else replace(bundle, stage="refute")
            )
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
                    **tb,
                    "target_lib": target_lib,
                    "missing_premises": missing_list,
                    "taint": taint_info,
                }
            if tb["exit_code"] in (1, 4):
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
    if spec.supports_finite_refutation and bundle.stage == "refute" and allow_refutation_fallback:
        if spec.spec_id in {"quotient_blindness", "competing_clocks_iff", "anti_ranking"}:
            tb = target_b.evaluate_target_b(
                bundle,
                bound_n=bound_n,
                bound_k=bound_k,
                smt_mode=smt_mode,
                verify_lean=verify_lean,
                repo_root=repo_root,
            )
            if tb["verdict"] == ir.VERDICT_REFUTED:
                if tb.get("lean_source"):
                    _maybe_write_lean(emit_lean_path, tb["lean_source"])
                return {**tb, "target_lib": target_lib, "taint": taint_info}

    # Emit Lean 4 obligation targeting CompilerTarget / Way / Periphery (+ optional DaoliDSL)
    src, sig = _emit_theorem_obligation_lean(bundle, spec, target_decl, v_set, use_dsl)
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

    ver = verify_target_a_lean(
        src,
        expected_signature=sig,
        allowed_axioms=allowed_axioms,
        repo_root=repo_root,
    )
    return {
        "verdict": ver["verdict"],
        "exit_code": ver["exit_code"],
        "target_lib": target_lib,
        "theorem": spec.lean_thm,
        "en_theorem": spec.en_thm,
        "use_dsl": use_dsl,
        "lean_source": src,
        "expected_signature": sig,
        "lean_verification": ver,
        "taint": taint_info,
    }
