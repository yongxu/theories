"""WEN 4.0 Faithful External Scratchpad Bridge (`AdaptiveHorizons` ↔ `FullGlyphDelta`).

Operationalizes the verified externalized recurrence and quotient-faithfulness theorems of
`Dao.Core.Extensions.AdaptiveHorizons`:
  - `externalizedScratchpadLiftsFixedDepth`: fixed-depth operators gain exact unbounded
    parity (`seqParity`) and causal-hop (`followHops`) recurrence through an externalized tape.
  - `faithfulScratchpadQuotientIff`: a compressed scratchpad token mapping preserves exact
    recurrence iff zero one-step quotient fiber splits occur.
  - `lossyScratchpadRefutesRecurrence`: any shared-token transition split provides a finite
    constructive refutation witness against the compressed rule.

Pure Python 3.11+ standard library only. Zero floats. Standalone import-safe.

Permanent Firewalls:
  - 验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS
  - 独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

CERTIFICATION_BOUNDARY = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_BOUNDARY = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"

LEAN_ANCHORS: dict[str, str] = {
    "lift": "Dao.Core.Extensions.AdaptiveHorizons.externalizedScratchpadLiftsFixedDepth",
    "faithful_iff": "Dao.Core.Extensions.AdaptiveHorizons.faithfulScratchpadQuotientIff",
    "lossy_refutes": "Dao.Core.Extensions.AdaptiveHorizons.lossyScratchpadRefutesRecurrence",
    "fw1": "Dao.Core.Extensions.AdaptiveHorizons.finiteAdaptiveHistoryNeverCertifies",
    "fw2": "Dao.Core.Extensions.AdaptiveHorizons.adaptiveArchitectureNotEntailsNormativeWay",
}

_FORBIDDEN_BRACKETS = ("(", ")", "[", "]", "{", "}")
_TAINT_PREFIXES = ("闻曰", "愿曰", "立运曰", "隶验")
_GENESIS_DIGEST = hashlib.sha256(b"WEN4_SCRATCHPAD_GENESIS_V1").hexdigest()


def _assert_no_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Zero-float invariant violated at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, float):
                raise ValueError(f"Zero-float key at {path}")
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_floats(item, f"{path}[{idx}]")


def _canonical_json(obj: Any) -> str:
    _assert_no_floats(obj)
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def _chain_step_digest(prev_digest: str, step_payload: dict[str, Any]) -> str:
    msg = f"{prev_digest}|{_canonical_json(step_payload)}".encode("utf-8")
    return hashlib.sha256(msg).hexdigest()


@dataclass(frozen=True)
class ScratchpadTransition:
    """One observed transition `(s, q(s), tok, s', q(s'))` on a scratchpad quotient."""

    state_id: str
    scratch_tok: str
    action_tok: str
    next_state_id: str
    next_scratch_tok: str


def _coerce_transition(raw: ScratchpadTransition | dict[str, Any]) -> ScratchpadTransition:
    if isinstance(raw, ScratchpadTransition):
        return raw
    if isinstance(raw, dict):
        return ScratchpadTransition(
            state_id=str(raw["state_id"]),
            scratch_tok=str(raw["scratch_tok"]),
            action_tok=str(raw["action_tok"]),
            next_state_id=str(raw["next_state_id"]),
            next_scratch_tok=str(raw["next_scratch_tok"]),
        )
    raise TypeError(f"Unsupported transition entry: {type(raw).__name__}")


def audit_scratchpad_quotient(
    transitions: Sequence[ScratchpadTransition | dict[str, Any]],
) -> dict[str, Any]:
    """Check one-step transition determinism on `(scratch_tok, action_tok)` (`faithfulScratchpadQuotientIff`)."""
    seen: dict[tuple[str, str], ScratchpadTransition] = {}
    for raw in transitions:
        tr = _coerce_transition(raw)
        key = (tr.scratch_tok, tr.action_tok)
        prev = seen.get(key)
        if prev is None:
            seen[key] = tr
            continue
        if prev.next_scratch_tok != tr.next_scratch_tok:
            out = {
                "ok": True,
                "status": "LOSSY_SCRATCHPAD_REFUTED",
                "faithful": False,
                "lean_anchor": LEAN_ANCHORS["lossy_refutes"],
                "fiber_split_witness": {
                    "s1": prev.state_id,
                    "s2": tr.state_id,
                    "shared_scratch_tok": tr.scratch_tok,
                    "action_tok": tr.action_tok,
                    "next_tok_1": prev.next_scratch_tok,
                    "next_tok_2": tr.next_scratch_tok,
                },
                "certification_boundary": CERTIFICATION_BOUNDARY,
                "normative_boundary": NORMATIVE_BOUNDARY,
            }
            _assert_no_floats(out)
            return out

    out = {
        "ok": True,
        "status": "FAITHFUL_QUOTIENT",
        "faithful": True,
        "lean_anchor": LEAN_ANCHORS["faithful_iff"],
        "reduced_rule_size": len(seen),
        "fiber_split_witness": None,
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def run_parity_scratchpad_lift(bits: Sequence[bool]) -> dict[str, Any]:
    """Execute unbounded XOR fold over a hash-chained lossless scratchpad tape."""
    acc = False
    cur_digest = _GENESIS_DIGEST
    tape: list[dict[str, Any]] = []

    for idx, raw_bit in enumerate(bits):
        bit = bool(raw_bit)
        next_acc = acc ^ bit
        payload = {
            "step": idx,
            "prev_acc": acc,
            "bit": bit,
            "next_acc": next_acc,
        }
        cur_digest = _chain_step_digest(cur_digest, payload)
        tape.append({**payload, "step_digest": cur_digest})
        acc = next_acc

    out = {
        "ok": True,
        "bit_count": len(bits),
        "final_parity": acc,
        "tape": tape,
        "chain_digest": cur_digest,
        "lean_anchor": LEAN_ANCHORS["lift"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def run_causal_hop_scratchpad_lift(
    table: dict[int, int],
    start: int,
    hops: int,
) -> dict[str, Any]:
    """Execute arbitrary `hops` pointer chasing (`followHops`) over a hash-chained tape."""
    if isinstance(hops, bool) or not isinstance(hops, int) or hops < 0:
        raise ValueError("hops must be a non-negative integer")
    cur_node = int(start)
    cur_digest = _GENESIS_DIGEST
    tape: list[dict[str, Any]] = []

    for hop_idx in range(hops):
        if cur_node not in table:
            raise KeyError(f"Missing transition for node {cur_node} at hop {hop_idx}")
        next_node = int(table[cur_node])
        payload = {
            "step": hop_idx,
            "cur_node": cur_node,
            "next_node": next_node,
        }
        cur_digest = _chain_step_digest(cur_digest, payload)
        tape.append({**payload, "step_digest": cur_digest})
        cur_node = next_node

    out = {
        "ok": True,
        "hops": hops,
        "start": int(start),
        "final_node": cur_node,
        "tape": tape,
        "chain_digest": cur_digest,
        "lean_anchor": LEAN_ANCHORS["lift"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out


def verify_scratchpad_tape_integrity(
    tape: Sequence[dict[str, Any]],
    expected_chain_digest: str,
) -> dict[str, Any]:
    """Verify every step in a scratchpad tape against its SHA-256 hash chain."""
    cur_digest = _GENESIS_DIGEST
    for idx, entry in enumerate(tape):
        _assert_no_floats(entry, f"tape[{idx}]")
        step_digest = str(entry.get("step_digest", ""))
        payload = {k: v for k, v in entry.items() if k != "step_digest"}
        expected_step = _chain_step_digest(cur_digest, payload)
        if step_digest != expected_step:
            return {
                "ok": False,
                "status": "SCRATCHPAD_TAMPER_DETECTED",
                "first_bad_step": idx,
                "lean_anchor": LEAN_ANCHORS["lossy_refutes"],
                "certification_boundary": CERTIFICATION_BOUNDARY,
                "normative_boundary": NORMATIVE_BOUNDARY,
            }
        cur_digest = expected_step

    if cur_digest != expected_chain_digest:
        return {
            "ok": False,
            "status": "SCRATCHPAD_TAMPER_DETECTED",
            "first_bad_step": len(tape),
            "lean_anchor": LEAN_ANCHORS["lossy_refutes"],
            "certification_boundary": CERTIFICATION_BOUNDARY,
            "normative_boundary": NORMATIVE_BOUNDARY,
        }

    return {
        "ok": True,
        "status": "TAPE_CHAIN_VERIFIED",
        "step_count": len(tape),
        "chain_digest": cur_digest,
        "lean_anchor": LEAN_ANCHORS["lift"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }


def _import_seed_bridge():
    bridge_dir = str(Path(__file__).resolve().parent)
    if bridge_dir not in sys.path:
        sys.path.insert(0, bridge_dir)
    import seed_bridge  # type: ignore[import-not-found]

    return seed_bridge


def _static_fallback_draft_check(
    wen4_source: str,
    *,
    require_pure_s1: bool,
) -> dict[str, Any]:
    clauses = [
        line.strip()
        for line in wen4_source.splitlines()
        if line.strip() and not line.strip().startswith("--")
    ]
    has_s2 = any(c.startswith("闻曰") or "隶验" in c for c in clauses)
    has_s3 = any(c.startswith("愿曰") for c in clauses)
    has_eff = any(c.startswith("立运曰") for c in clauses)
    is_pure_s1 = not (has_s2 or has_s3 or has_eff)

    if require_pure_s1 and not is_pure_s1:
        return {
            "ok": False,
            "status": "REJECTED_S1_TAINT",
            "error_code": "E-SCRATCHPAD-S1-TAINT",
            "engine_mode": "STATIC_FALLBACK_NO_WASM",
            "wall_taint": {
                "is_pure_s1": False,
                "has_s2": has_s2,
                "has_s3": has_s3,
                "has_eff": has_eff,
            },
            "lean_anchor": LEAN_ANCHORS["lossy_refutes"],
            "certification_boundary": CERTIFICATION_BOUNDARY,
            "normative_boundary": NORMATIVE_BOUNDARY,
        }

    cur_digest = _GENESIS_DIGEST
    for idx, cl in enumerate(clauses):
        cur_digest = _chain_step_digest(cur_digest, {"clause_idx": idx, "clause": cl})

    return {
        "ok": True,
        "status": "STATIC_BRACKETLESS_CHECKED_NO_WASM",
        "engine_mode": "STATIC_FALLBACK_NO_WASM",
        "clause_count": len(clauses),
        "is_pure_s1": is_pure_s1,
        "chain_digest": cur_digest,
        "lean_anchor": LEAN_ANCHORS["lift"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }


def verify_wen4_scratchpad_draft(
    wen4_source: str,
    *,
    require_pure_s1: bool = True,
    wasm_path: str | Path | None = None,
) -> dict[str, Any]:
    """Verify a bracketless WEN 4.0 draft as a faithful externalized scratchpad trace."""
    src = str(wen4_source or "")
    if not src.strip():
        return {
            "ok": False,
            "status": "EMPTY_DRAFT",
            "error_code": "E-EMPTY-DRAFT",
            "certification_boundary": CERTIFICATION_BOUNDARY,
            "normative_boundary": NORMATIVE_BOUNDARY,
        }

    for br in _FORBIDDEN_BRACKETS:
        if br in src:
            return {
                "ok": False,
                "status": "REJECTED_BRACKET_SYNTAX",
                "error_code": "E-WEN4-BRACKET-FORBIDDEN",
                "offending_bracket": br,
                "certification_boundary": CERTIFICATION_BOUNDARY,
                "normative_boundary": NORMATIVE_BOUNDARY,
            }

    sb = _import_seed_bridge()
    try:
        res = sb.session_update_text(src, session_id="scratchpad", wasm_path=wasm_path)
    except sb.SeedWasmMissingError:
        out = _static_fallback_draft_check(src, require_pure_s1=require_pure_s1)
        _assert_no_floats(out)
        return out

    wall = res.get("wall_taint") or {}
    is_pure_s1 = bool(wall.get("is_pure_s1", False))
    if require_pure_s1 and not is_pure_s1:
        out = {
            "ok": False,
            "status": "REJECTED_S1_TAINT",
            "error_code": "E-SCRATCHPAD-S1-TAINT",
            "engine_mode": "LIVE_SEED_WASM_OP10",
            "wall_taint": wall,
            "lean_anchor": LEAN_ANCHORS["lossy_refutes"],
            "certification_boundary": CERTIFICATION_BOUNDARY,
            "normative_boundary": NORMATIVE_BOUNDARY,
        }
        _assert_no_floats(out)
        return out

    error_codes = res.get("error_codes") or []
    verdict = res.get("verdict")
    if error_codes or verdict == "悖":
        out = {
            "ok": False,
            "status": "SCRATCHPAD_REFUTED",
            "error_code": str(error_codes[0]) if error_codes else "E-SCRATCHPAD-REFUTED",
            "error_codes": list(error_codes),
            "verdict": verdict,
            "engine_mode": "LIVE_SEED_WASM_OP10",
            "lean_anchor": LEAN_ANCHORS["lossy_refutes"],
            "certification_boundary": CERTIFICATION_BOUNDARY,
            "normative_boundary": NORMATIVE_BOUNDARY,
        }
        _assert_no_floats(out)
        return out

    frames = res.get("frames") or []
    cur_digest = _GENESIS_DIGEST
    for fr in frames:
        payload = {
            "step_idx": int(fr.get("step_idx", 0)),
            "glyph": str(fr.get("glyph", "")),
            "pre_digest": str((fr.get("pre_roots") or {}).get("state_digest64", "")),
            "post_digest": str((fr.get("post_roots") or {}).get("state_digest64", "")),
        }
        cur_digest = _chain_step_digest(cur_digest, payload)

    out = {
        "ok": True,
        "status": "VERIFIED_FAITHFUL_SCRATCHPAD",
        "engine_mode": "LIVE_SEED_WASM_OP10",
        "verdict": verdict,
        "is_pure_s1": is_pure_s1,
        "frame_count": len(frames),
        "state_digest64": str(res.get("state_digest64", "")),
        "chain_digest": cur_digest,
        "lean_anchor": LEAN_ANCHORS["lift"],
        "certification_boundary": CERTIFICATION_BOUNDARY,
        "normative_boundary": NORMATIVE_BOUNDARY,
    }
    _assert_no_floats(out)
    return out
