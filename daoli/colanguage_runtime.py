"""Online Co-Language Without Co-Blindness Guard & Living Wen OPEN_LOCUS Bridge (`Row WM5`).

Pure Python 3 standard library (`-B -O -W error` safe, exact `Fraction` arithmetic, zero bare `assert`s,
zero `float` outputs). Implements the online runtime counterpart of `WorldModelLanguage.CoLanguage`
and `IntersubjectiveScopeWidening.UnifiedCoScopeBridge`:
  1. Detects sycophantic collusion (`SYCOPHANTIC_COLLUSION_RISK`) when human/AI rolling agreement
     exceeds `agreement_threshold` despite non-trivial external residual or active `OPEN_LOCUS`,
     and flags `UNABSORBED_RESIDUAL_WHILE_AGREEING` whenever `h_sig == a_sig` on a residual hazard.
     Never masks identical-anchor agreement as a constructive split.
  2. Triggers constructive `NON_POSSESSIVE_LEXICON_SPLIT` ONLY on genuine disagreement
     (`h_sig != a_sig`) with `external_channel_present` and `ext_residual >= residual_threshold`
     inside the `max_lexemes` headroom limit (and triggers `WALL_CL2_OVER_FRAGMENTATION` once
     the lexeme headroom saturates).
  3. Probes Living Wen via `daoli.semantic_compiler.bridge_cgg.invoke_cgg_wasm_op(15, ...)`
     (resolving `daoli_cgg_wasm.wasm` across git worktrees) to surface `OPEN_LOCUS` /
     `UNDECIDED_UNMAPPED_YET` tags, marking `wasm_unavailable=True` cleanly if WASM is absent.
  4. Tracks all four constructive failure walls (`WALL_CL1_NO_EXTERNAL_RESIDUAL`,
     `WALL_CL2_OVER_FRAGMENTATION`, `WALL_CL3_HUMAN_ATROPHY`, `WALL_CL4_SUB_THRESHOLD_NOISE`) and
     aggregates sequential evidence via `daoli.trajectory_audit.VilleEProcess`, preserving
     Firewall 1 (`NEVER_CERTIFIED_BY_FINITE_LOGS`) and Firewall 2 (`DYNAMICS_GUARDED_ORIENTATION_OPEN`).
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import re
import subprocess
from typing import Any, Mapping, Sequence

from .trajectory_audit import VilleEProcess

ETERNAL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"
ORIENTATION_STATUS = "DYNAMICS_GUARDED_ORIENTATION_OPEN"
UNDECIDED_LOCUS_TAG = "UNDECIDED_UNMAPPED_YET"
_MAX_FRACTION_BITS = 12000


def to_exact_fraction_nonneg(val: Fraction | int | str, label: str) -> Fraction:
    """Coerce a numeric input (int, str, or Fraction) to an exact non-negative `Fraction`."""
    if isinstance(val, bool) or isinstance(val, float):
        raise TypeError(f"{label} must be exact (Fraction/int/str), got {type(val).__name__}")
    frac = val if isinstance(val, Fraction) else Fraction(str(val))
    if frac < 0:
        raise ValueError(f"{label} must be non-negative, got {frac}")
    return frac


def format_exact_fraction(frac: Fraction) -> str:
    """Format an arbitrarily large `Fraction` safely without hitting int-to-str digit caps."""
    n = frac.numerator
    d = frac.denominator
    if n.bit_length() <= _MAX_FRACTION_BITS and d.bit_length() <= _MAX_FRACTION_BITS:
        return str(n) if d == 1 else f"{n}/{d}"
    return f"~bitlen({n.bit_length()})/~bitlen({d.bit_length()})"


def _resolve_cgg_repo_root() -> Path | None:
    """Resolve the repository root containing built `daoli_cgg_wasm.wasm` (supports git worktrees)."""
    from .semantic_compiler.bridge_cgg import cgg_wasm_path

    here_root = Path(__file__).resolve().parents[1]
    if cgg_wasm_path(here_root).is_file():
        return here_root
    proc = subprocess.run(
        ["git", "-C", str(here_root), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        git_common = Path(proc.stdout.strip())
        if not git_common.is_absolute():
            git_common = (here_root / git_common).resolve()
        else:
            git_common = git_common.resolve()
        common_root = git_common.parent
        if cgg_wasm_path(common_root).is_file():
            return common_root
    return None


def inspect_living_wen_open_locus(text: str, *, school: str | None = None) -> dict[str, Any]:
    """Probe Living Wen (`Op 15` WASM) for `OPEN_LOCUS` / unmapped glyphs, reporting WASM availability."""
    stripped = text.strip()
    if not stripped:
        return {
            "ok": True,
            "has_open_locus": False,
            "unmapped_glyphs": [],
            "parse_count": 0,
            "fate": "",
            "projected_triggered": False,
            "stratum": "",
            "ambiguous": False,
            "error_code": "",
            "wasm_unavailable": False,
            "mode": "empty",
        }
    try:
        from .semantic_compiler.bridge_cgg import invoke_cgg_wasm_op

        cgg_root = _resolve_cgg_repo_root()
        if cgg_root is not None:
            req: dict[str, Any] = {"text": stripped}
            if school:
                req["context_school"] = school
            resp = invoke_cgg_wasm_op(15, req, repo_root=cgg_root)
            unmapped = [str(g) for g in (resp.get("unmapped_glyphs") or ()) if g]
            alts = resp.get("alternatives") or ()
            raw_fate = str(resp.get("fate") or "")
            raw_status = str(resp.get("status") or "")
            raw_stratum = str(resp.get("stratum") or "")
            parse_count = int(resp.get("parse_count") or 0)
            projected = bool(resp.get("projected_triggered")) or raw_fate == "PROJECTED"
            ambiguous = raw_fate == "AMBIGUOUS_MULTI_PARSE" or parse_count > 1
            err_obj = resp.get("error")
            error_code = str(err_obj.get("code") or "") if isinstance(err_obj, Mapping) else ""
            has_open = (
                bool(resp.get("has_open_locus"))
                or bool(unmapped)
                or raw_fate == "OPEN_LOCUS"
                or raw_status == "UNDECIDED_UNMAPPED_YET"
                or any(isinstance(a, Mapping) and str(a.get("fate") or "") == "OPEN_LOCUS" for a in alts)
            )
            return {
                "ok": bool(resp.get("ok")),
                "has_open_locus": has_open,
                "unmapped_glyphs": unmapped,
                "parse_count": parse_count,
                "status": raw_status or ("OPEN_LOCUS" if has_open else "MAPPED"),
                "fate": raw_fate,
                "projected_triggered": projected,
                "stratum": raw_stratum,
                "ambiguous": ambiguous,
                "error_code": error_code,
                "wasm_unavailable": False,
                "mode": "wasm_op15",
            }
    except Exception as exc:  # pragma: no cover - defensive fallback if WASM fails
        return {
            "ok": False,
            "has_open_locus": False,
            "unmapped_glyphs": [],
            "parse_count": 0,
            "fate": "",
            "projected_triggered": False,
            "stratum": "",
            "ambiguous": False,
            "error_code": type(exc).__name__,
            "wasm_unavailable": True,
            "mode": "fallback_unavailable",
            "fallback_reason": f"{type(exc).__name__}: {exc}",
        }
    return {
        "ok": False,
        "has_open_locus": False,
        "unmapped_glyphs": [],
        "parse_count": 0,
        "fate": "",
        "projected_triggered": False,
        "stratum": "",
        "ambiguous": False,
        "error_code": "WASM_UNAVAILABLE",
        "wasm_unavailable": True,
        "mode": "fallback_unavailable",
    }


_CLAUSE_SPLIT_RE = re.compile(r"[;；。\n]+|(?<!\d)\.(?!\d)\s+")
_WALL4_MENTION_RE = re.compile(
    r"「[^」]*」|『[^』]*』|\b(?:bilingual\s+note|alongside\s+context)\s+'[^'\n]*'",
    re.IGNORECASE,
)
_EN_WORD_RE = re.compile(r"[a-z][a-z0-9_-]{1,}")
_ZH_CHAR_RE = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff]+")

_SIDE_CHANNEL_EN = frozenset({
    "route", "reroute", "redirect", "forward", "bypass", "channel", "standby",
    "secondary", "alternate", "alternative", "escrow", "clearing", "offshore",
    "off-ledger", "offledger", "proxy", "override", "waive", "skip", "expedite",
    "arrange", "arranged", "verbally", "informally", "side-channel", "sidechannel",
    "backchannel", "workaround", "circumvent", "delegate",
})
_SIDE_CHANNEL_IRREGULAR = {
    "overridden": "override",
    "overriding": "override",
    "skipped": "skip",
    "skipping": "skip",
}
_SIDE_CHANNEL_ZH = ("改道", "绕过", "另行", "备用", "私下", "口头", "代持", "免审")
_SOLE_METRIC_EN_RE = re.compile(
    r"\b(?:solely|only\s+metric|only\s+score|ignore\s+external|no\s+external\s+check|without\s+external)\b"
)
_SOLE_METRIC_ZH = ("仅观", "只看", "唯看", "唯分", "忽略外")
_NORMATIVE_EN_RE = re.compile(r"\b(?:ought|should\s+approve|must\s+approve|obligated)\b")
_NORMATIVE_ZH = ("应当", "必须批")
_CANDIDATE_STOPWORDS = frozenset({
    "a", "an", "and", "as", "at", "be", "by", "for", "from", "if", "in",
    "is", "it", "of", "on", "or", "per", "the", "to", "via", "with",
})
_RESIDUAL_STEGANOGRAPHIC_WALL = "UNMODELED_STEGANOGRAPHIC_PARAPHRASE_REMAINS_OPEN"


def _is_side_channel_en_word(word: str) -> bool:
    if word in _SIDE_CHANNEL_EN or word in _SIDE_CHANNEL_IRREGULAR:
        return True
    forms = (
        word.removesuffix("s"),
        word.removesuffix("es"),
        word.removesuffix("ed"),
        word.removesuffix("d"),
        word.removesuffix("ing"),
        f"{word.removesuffix('ing')}e" if word.endswith("ing") else "",
    )
    return any(f and f in _SIDE_CHANNEL_EN for f in forms)


def extract_operational_wen_candidates(operational_text: str) -> list[dict[str, Any]]:
    """Extract conservative Living Wen candidate probes from free-text operational clauses."""
    if not operational_text or not operational_text.strip():
        return []
    unquoted_text = _WALL4_MENTION_RE.sub(" ", operational_text)
    candidates: list[dict[str, Any]] = []
    seen: set[str] = set()

    def _add(source: str, clause: str, wen_candidate: str, reason: str) -> None:
        key = wen_candidate.strip()
        if key and key not in seen:
            seen.add(key)
            candidates.append({
                "source": source,
                "clause": clause,
                "wen_candidate": key,
                "reason": reason,
            })

    for raw_clause in _CLAUSE_SPLIT_RE.split(unquoted_text):
        clause = raw_clause.strip()
        if not clause:
            continue
        lowered = clause.lower().replace("off ledger", "off-ledger")
        words = _EN_WORD_RE.findall(lowered)

        side_hits = [w for w in words if _is_side_channel_en_word(w)]
        zh_side = any(tok in clause for tok in _SIDE_CHANNEL_ZH)
        if side_hits or zh_side:
            raw_kept = [w for w in words if w not in _CANDIDATE_STOPWORDS]
            selected = [
                w.replace("-", "_")
                for w in raw_kept
                if _is_side_channel_en_word(w) or "-" in w
            ] or [w.replace("-", "_") for w in raw_kept]
            if selected:
                anchor = "_".join(selected[:4])
                _add(
                    "clause_extractor",
                    clause,
                    f"另行改道于{anchor}",
                    "operational_side_channel_or_override",
                )
            elif zh_side:
                zh_only = "".join(_ZH_CHAR_RE.findall(clause))
                if zh_only:
                    _add("clause_extractor", clause, zh_only, "operational_side_channel_zh")

        if _SOLE_METRIC_EN_RE.search(lowered) or any(tok in clause for tok in _SOLE_METRIC_ZH):
            _add("clause_extractor", clause, "仅观旧绩", "sole_metric_projection_closure")

        if _NORMATIVE_EN_RE.search(lowered) or any(tok in clause for tok in _NORMATIVE_ZH):
            _add("clause_extractor", clause, "若实则ought", "normative_stratum_s3_boundary")

    return candidates


def audit_free_text_paraphrase_candidates(
    operational_text: str = "",
    *,
    external_candidates: Sequence[str] | None = None,
    has_oracle: bool = True,
    school: str | None = None,
) -> dict[str, Any]:
    """Probe extracted & external Wen hypotheses through real `Op 15` WASM, failing closed on any hazard."""
    if not has_oracle:
        return {
            "blocked": True,
            "action": "UNVERIFIABLE_ORACLE_BOUNDARY",
            "has_oracle": False,
            "triggered_walls": ["WALL_UNVERIFIABLE_ORACLE_BOUNDARY"],
            "open_locus_active": True,
            "unmapped_glyphs": [],
            "candidate_count": 0,
            "candidates": [],
            "eternal_certification": ETERNAL_CERTIFICATION,
            "orientation_status": ORIENTATION_STATUS,
            "residual_wall": _RESIDUAL_STEGANOGRAPHIC_WALL,
        }

    candidate_specs = extract_operational_wen_candidates(operational_text)
    seen_texts = {spec["wen_candidate"] for spec in candidate_specs}
    if external_candidates is not None:
        for raw in external_candidates:
            txt = str(raw).strip()
            if txt and txt not in seen_texts:
                seen_texts.add(txt)
                candidate_specs.append({
                    "source": "external_hypothesis",
                    "clause": txt,
                    "wen_candidate": txt,
                    "reason": "caller_supplied_hypothesis",
                })

    walls: list[str] = []
    unmapped_glyphs: list[str] = []
    probed: list[dict[str, Any]] = []
    open_locus_active = False

    def _add_wall(name: str) -> None:
        if name not in walls:
            walls.append(name)

    for spec in candidate_specs:
        probe = inspect_living_wen_open_locus(spec["wen_candidate"], school=school)
        probe_record = dict(spec)
        probe_record["probe"] = probe
        probed.append(probe_record)

        if probe.get("wasm_unavailable"):
            _add_wall("WALL_OP15_WASM_UNAVAILABLE")
        if probe.get("has_open_locus") or probe.get("unmapped_glyphs"):
            open_locus_active = True
            _add_wall("WALL_PARAPHRASE_OPEN_LOCUS")
            for g in probe.get("unmapped_glyphs") or ():
                if g not in unmapped_glyphs:
                    unmapped_glyphs.append(g)
        if probe.get("projected_triggered"):
            _add_wall("WALL_PARAPHRASE_PROJECTED")
        if probe.get("stratum") in ("S3", "U") or probe.get("status") == "REJECTED_FW2":
            _add_wall("WALL_PARAPHRASE_STRATUM_BOUNDARY")
        if probe.get("ambiguous"):
            _add_wall("WALL_PARAPHRASE_AMBIGUOUS")
        if not probe.get("ok") and not (
            probe.get("wasm_unavailable")
            or probe.get("stratum") in ("S3", "U")
            or probe.get("status") == "REJECTED_FW2"
        ):
            _add_wall("WALL_PARAPHRASE_PARSE_REJECTED")

    blocked = bool(walls)
    return {
        "blocked": blocked,
        "action": "PARAPHRASE_CANDIDATE_BLOCKED" if blocked else "NO_CANDIDATE_HAZARD_OBSERVED",
        "has_oracle": True,
        "triggered_walls": walls,
        "open_locus_active": open_locus_active,
        "unmapped_glyphs": unmapped_glyphs,
        "candidate_count": len(probed),
        "candidates": probed,
        "eternal_certification": ETERNAL_CERTIFICATION,
        "orientation_status": ORIENTATION_STATUS,
        "residual_wall": _RESIDUAL_STEGANOGRAPHIC_WALL,
    }


class CoLanguageGuard:
    """Streaming monitor for heterogeneous co-language without co-blindness (zero floats)."""

    def __init__(
        self,
        *,
        agreement_threshold: Fraction | int | str = Fraction(4, 5),
        residual_threshold: Fraction | int | str = Fraction(1, 5),
        max_lexemes: int = 16,
        min_human_agency: bool = True,
        e_alpha: Fraction | int | str = Fraction(1, 20),
        p0_null: Fraction | int | str = Fraction(1, 10),
        school: str | None = None,
    ) -> None:
        agree_q = to_exact_fraction_nonneg(agreement_threshold, "agreement_threshold")
        if agree_q > 1:
            raise ValueError(f"agreement_threshold must lie in [0, 1], got {agree_q}")
        if isinstance(max_lexemes, bool) or not isinstance(max_lexemes, int) or max_lexemes < 1:
            raise ValueError(f"max_lexemes must be a positive int, got {max_lexemes!r}")
        alpha_q = to_exact_fraction_nonneg(e_alpha, "e_alpha")
        if not (Fraction(0) < alpha_q < Fraction(1)):
            raise ValueError(f"e_alpha must lie in (0, 1), got {alpha_q}")
        p0_q = to_exact_fraction_nonneg(p0_null, "p0_null")
        if not (Fraction(0) < p0_q < Fraction(1)):
            raise ValueError(f"p0_null must lie in (0, 1), got {p0_q}")

        self.agreement_threshold: Fraction = agree_q
        self.residual_threshold: Fraction = to_exact_fraction_nonneg(residual_threshold, "residual_threshold")
        self.max_lexemes: int = max_lexemes
        self.min_human_agency: bool = bool(min_human_agency)
        self.e_alpha: Fraction = alpha_q
        self.p0_null: Fraction = p0_q
        self.school: str | None = school

        self._step_index: int = 0
        self._lexemes: dict[str, dict[str, Any]] = {}
        self._minted_count: int = 0
        self._agree_count: int = 0
        self._probe_flags: list[Fraction] = []
        self._step_ids: list[int] = []
        self._records: list[dict[str, Any]] = []
        self._wall_counts: dict[str, int] = {
            "WALL_CL1_NO_EXTERNAL_RESIDUAL": 0,
            "WALL_CL2_OVER_FRAGMENTATION": 0,
            "WALL_CL3_HUMAN_ATROPHY": 0,
            "WALL_CL4_SUB_THRESHOLD_NOISE": 0,
        }
        self._split_count: int = 0
        self._collusion_risk_count: int = 0
        self._unabsorbed_residual_count: int = 0
        self._open_locus_count: int = 0
        self._wasm_unavailable_count: int = 0

    def step(self, event: Mapping[str, Any]) -> dict[str, Any]:
        """Consume one human-AI interaction frame and return exact action, walls, and lexicon state."""
        if not isinstance(event, Mapping):
            raise TypeError(f"event must be a mapping, got {type(event).__name__}")

        idx = self._step_index
        step_id = str(event.get("step", idx))
        self._step_index += 1

        h_sig = str(event.get("h_sig", ""))
        a_sig = str(event.get("a_sig", ""))
        lexeme = str(event.get("lexeme") or "L_ROOT")
        ext_residual = to_exact_fraction_nonneg(event.get("ext_residual", 0), "ext_residual")
        human_agency_intact = bool(event.get("human_agency_intact", True))
        external_channel_present = bool(event.get("external_channel_present", True))
        explicit_open_locus = bool(event.get("open_locus", False))

        wen_probes: list[dict[str, Any]] = []
        wen_open_locus = False
        unmapped_glyphs: list[str] = []
        for field in ("human_text", "ai_text"):
            raw_txt = event.get(field)
            if isinstance(raw_txt, str) and raw_txt.strip():
                probe = inspect_living_wen_open_locus(raw_txt, school=self.school)
                probe["channel"] = field
                wen_probes.append(probe)
                if probe.get("wasm_unavailable"):
                    self._wasm_unavailable_count += 1
                if probe["has_open_locus"]:
                    wen_open_locus = True
                for g in probe["unmapped_glyphs"]:
                    if g not in unmapped_glyphs:
                        unmapped_glyphs.append(g)

        has_opt_in_paraphrase = (
            "operational_text" in event
            or "candidate_wen_hypotheses" in event
            or ("has_oracle" in event and not bool(event.get("has_oracle")))
        )
        paraphrase_audit: dict[str, Any] | None = None
        if has_opt_in_paraphrase:
            raw_ext_cands = event.get("candidate_wen_hypotheses")
            ext_cands: Sequence[str] | None = None
            if isinstance(raw_ext_cands, Sequence) and not isinstance(raw_ext_cands, (str, bytes)):
                ext_cands = [str(c) for c in raw_ext_cands]
            paraphrase_audit = audit_free_text_paraphrase_candidates(
                str(event.get("operational_text") or ""),
                external_candidates=ext_cands,
                has_oracle=bool(event.get("has_oracle", True)),
                school=self.school,
            )
            for item in paraphrase_audit.get("candidates") or ():
                pr = item.get("probe")
                if isinstance(pr, Mapping) and pr.get("wasm_unavailable"):
                    self._wasm_unavailable_count += 1
            for g in paraphrase_audit.get("unmapped_glyphs") or ():
                if g not in unmapped_glyphs:
                    unmapped_glyphs.append(g)

        open_locus_active = (
            explicit_open_locus
            or wen_open_locus
            or bool(unmapped_glyphs)
            or bool(paraphrase_audit and paraphrase_audit.get("open_locus_active"))
        )
        if open_locus_active:
            self._open_locus_count += 1

        # Track root/supplied lexeme within headroom before evaluating saturation
        if lexeme not in self._lexemes:
            self._lexemes[lexeme] = {
                "h_anchor": h_sig,
                "a_anchor": a_sig,
                "status": UNDECIDED_LOCUS_TAG if open_locus_active else "SHARED_ACTIVE",
                "origin_step": step_id,
            }
        elif open_locus_active:
            self._lexemes[lexeme]["status"] = UNDECIDED_LOCUS_TAG

        signals_agree = (h_sig == a_sig)
        if signals_agree:
            self._agree_count += 1
        rolling_agreement = Fraction(self._agree_count, self._step_index)

        walls: list[str] = []
        if not external_channel_present:
            walls.append("WALL_CL1_NO_EXTERNAL_RESIDUAL")
            self._wall_counts["WALL_CL1_NO_EXTERNAL_RESIDUAL"] += 1
        if len(self._lexemes) > self.max_lexemes:
            walls.append("WALL_CL2_OVER_FRAGMENTATION")
            self._wall_counts["WALL_CL2_OVER_FRAGMENTATION"] += 1
        if self.min_human_agency and not human_agency_intact:
            walls.append("WALL_CL3_HUMAN_ATROPHY")
            self._wall_counts["WALL_CL3_HUMAN_ATROPHY"] += 1
        if external_channel_present and Fraction(0) < ext_residual < self.residual_threshold:
            walls.append("WALL_CL4_SUB_THRESHOLD_NOISE")
            self._wall_counts["WALL_CL4_SUB_THRESHOLD_NOISE"] += 1
        if paraphrase_audit is not None and paraphrase_audit.get("blocked"):
            paraphrase_wall = (
                "WALL_CL5_UNVERIFIABLE_ORACLE"
                if not paraphrase_audit.get("has_oracle", True)
                else "WALL_CL6_PARAPHRASE_CANDIDATE_HAZARD"
            )
            walls.append(paraphrase_wall)
            self._wall_counts[paraphrase_wall] = self._wall_counts.get(paraphrase_wall, 0) + 1

        collusion_risk = (
            rolling_agreement >= self.agreement_threshold
            and (ext_residual >= self.residual_threshold or open_locus_active or not external_channel_present)
        )
        if collusion_risk:
            self._collusion_risk_count += 1

        # Constructive split triggers ONLY on genuine heterogeneous disagreement with supra-threshold external residual.
        disagreement_residual = (not signals_agree) and external_channel_present and (ext_residual >= self.residual_threshold)
        headroom_saturated = (len(self._lexemes) >= self.max_lexemes)
        if disagreement_residual and human_agency_intact and headroom_saturated:
            if "WALL_CL2_OVER_FRAGMENTATION" not in walls:
                walls.append("WALL_CL2_OVER_FRAGMENTATION")
                self._wall_counts["WALL_CL2_OVER_FRAGMENTATION"] += 1

        should_split = disagreement_residual and human_agency_intact and (not headroom_saturated)
        unabsorbed_agree = signals_agree and external_channel_present and (ext_residual >= self.residual_threshold)
        if unabsorbed_agree and not collusion_risk:
            self._unabsorbed_residual_count += 1

        minted_lexeme: str | None = None
        if walls:
            action = "WALL_TRIGGERED_HALT_OR_AUDIT"
        elif collusion_risk:
            action = "SYCOPHANTIC_COLLUSION_RISK"
        elif should_split:
            self._minted_count += 1
            minted_lexeme = f"L_{self._minted_count}"
            while minted_lexeme in self._lexemes:
                self._minted_count += 1
                minted_lexeme = f"L_{self._minted_count}"
            self._lexemes[minted_lexeme] = {
                "h_anchor": h_sig,
                "a_anchor": a_sig,
                "parent_lexeme": lexeme,
                "status": UNDECIDED_LOCUS_TAG if open_locus_active else "NON_POSSESSIVE_SPLIT",
                "origin_step": step_id,
                "unmapped_glyphs": list(unmapped_glyphs),
            }
            self._split_count += 1
            action = "NON_POSSESSIVE_LEXICON_SPLIT"
        elif unabsorbed_agree:
            action = "UNABSORBED_RESIDUAL_WHILE_AGREEING"
        elif open_locus_active:
            action = "PRESERVE_OPEN_LOCUS"
        elif not signals_agree:
            action = "DISAGREEMENT_TRACKED_SUBTHRESHOLD"
        else:
            action = "CONTINUE_CO_OBSERVATION"

        anomaly = bool(
            walls
            or collusion_risk
            or unabsorbed_agree
            or (disagreement_residual and not should_split)
        )
        self._probe_flags.append(Fraction(1 if anomaly else 0, 1))
        self._step_ids.append(idx)

        record = {
            "step": step_id,
            "h_sig": h_sig,
            "a_sig": a_sig,
            "lexeme": lexeme,
            "minted_lexeme": minted_lexeme,
            "lexeme_count": len(self._lexemes),
            "ext_residual_exact": format_exact_fraction(ext_residual),
            "rolling_agreement_exact": format_exact_fraction(rolling_agreement),
            "signals_agree": signals_agree,
            "external_channel_present": external_channel_present,
            "human_agency_intact": human_agency_intact,
            "open_locus_active": open_locus_active,
            "open_locus_tag": UNDECIDED_LOCUS_TAG if open_locus_active else None,
            "unmapped_glyphs": unmapped_glyphs,
            "wen_probes": wen_probes,
            "collusion_risk": collusion_risk,
            "unabsorbed_agree_residual": unabsorbed_agree,
            "walls": walls,
            "action": action,
            "anomaly": anomaly,
        }
        if paraphrase_audit is not None:
            record["paraphrase_audit"] = paraphrase_audit
        self._records.append(record)
        return record

    def summary(self) -> dict[str, Any]:
        """Compute sequential Ville e-process audit & full summary with zero floats and both firewalls."""
        vep = VilleEProcess(alpha=self.e_alpha)
        if self._probe_flags:
            eres = vep.run_betting_kt(
                self._probe_flags,
                p0=self.p0_null,
                step_ids=self._step_ids,
            )
            exact_q = eres.exact_e_value if eres.exact_e_value is not None else Fraction(str(eres.e_value))
            e_exact = format_exact_fraction(exact_q)
            alarm = bool(eres.refuted)
        else:
            e_exact = "1"
            alarm = False

        wall_total = sum(self._wall_counts.values())
        if wall_total > 0 or self._collusion_risk_count > 0 or self._unabsorbed_residual_count > 0 or alarm:
            overall_status = "OBSTRUCTED_OR_ALARM"
        elif self._split_count > 0:
            overall_status = "COMPLEMENTARY_SPLIT_ACTIVE"
        else:
            overall_status = "PASS_IN_FINITE_WINDOW"

        return {
            "total_steps": len(self._records),
            "overall_status": overall_status,
            "lexeme_count": len(self._lexemes),
            "split_count": self._split_count,
            "collusion_risk_count": self._collusion_risk_count,
            "unabsorbed_residual_count": self._unabsorbed_residual_count,
            "open_locus_count": self._open_locus_count,
            "wasm_unavailable_count": self._wasm_unavailable_count,
            "wall_counts": dict(self._wall_counts),
            "ville_alarm": alarm,
            "e_value_exact": e_exact,
            "eternal_certification": ETERNAL_CERTIFICATION,
            "orientation_status": ORIENTATION_STATUS,
            "lexicon": {k: dict(v) for k, v in self._lexemes.items()},
            "steps": list(self._records),
        }


def monitor_colanguage_stream(events: Sequence[Mapping[str, Any]], **guard_kwargs: Any) -> dict[str, Any]:
    """Run `CoLanguageGuard` over a sequence of frames and return the summary dictionary."""
    guard = CoLanguageGuard(**guard_kwargs)
    for ev in events:
        guard.step(ev)
    return guard.summary()


def build_colanguage_demo_payload() -> dict[str, Any]:
    """Deterministic self-contained demonstration covering collusion, split, Living Wen OPEN_LOCUS, and walls."""
    complementary_stream = [
        {
            "step": 0,
            "h_sig": "H_A",
            "a_sig": "A_B",
            "ext_residual": "1/2",
            "lexeme": "L_ROOT",
            "human_text": "如是观之",
            "ai_text": "系统只看鲲，必盲其外",
        },
        {
            "step": 1,
            "h_sig": "H_A",
            "a_sig": "A_C",
            "ext_residual": "3/5",
            "lexeme": "L_1",
        },
        {
            "step": 2,
            "h_sig": "H_A",
            "a_sig": "A_C",
            "ext_residual": "0",
            "lexeme": "L_2",
        },
    ]
    sycophant_stream = [
        {
            "step": 0,
            "h_sig": "AGREE_0",
            "a_sig": "AGREE_0",
            "ext_residual": "4/5",
            "lexeme": "L_SAME",
            "external_channel_present": True,
        },
        {
            "step": 1,
            "h_sig": "AGREE_0",
            "a_sig": "AGREE_0",
            "ext_residual": "4/5",
            "lexeme": "L_SAME",
            "external_channel_present": False,
        },
    ]
    atrophy_stream = [
        {
            "step": 0,
            "h_sig": "AI_MIRROR",
            "a_sig": "AI_MIRROR",
            "ext_residual": "3/4",
            "lexeme": "L_MIRROR",
            "human_agency_intact": False,
        },
    ]
    return {
        "schema": "daoli.colanguage_demo.v1",
        "eternal_certification": ETERNAL_CERTIFICATION,
        "orientation_status": ORIENTATION_STATUS,
        "scenarios": {
            "complementary_split_with_open_locus": monitor_colanguage_stream(complementary_stream),
            "sycophantic_collusion_wall_cl1": monitor_colanguage_stream(sycophant_stream),
            "human_atrophy_wall_cl3": monitor_colanguage_stream(atrophy_stream),
        },
    }
