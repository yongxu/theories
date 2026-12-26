"""Optional lazy WenLi kernel, pipeline, and growth hooks for Open Mirror (敞镜).

Pure Python 3 standard library only (with optional lazy imports of
`daoli.semantic_compiler.wenli_kernel`, `wenli_pipeline`, and `wenli_growth`).
Safe under `python3 -B -O`: ZERO bare `assert`, ZERO float literals/`float()`.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Callable

from ..cards import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SURFACE_INNER_ALIGNED,
    SURFACE_INNER_SPLIT,
)


def _load_wenli_kernel() -> tuple[
    Callable[[str], Any] | None,
    Callable[[dict[str, Any]], dict[str, Any]] | None,
]:
    """Lazily import optional `daoli.semantic_compiler.wenli_kernel` hooks."""
    try:
        from daoli.semantic_compiler import wenli_kernel  # type: ignore[import-not-found]

        eval_fn = getattr(wenli_kernel, "evaluate_wenli", None)
        propose_fn = getattr(wenli_kernel, "propose_name_node_from_feedback", None)
        return (
            eval_fn if callable(eval_fn) else None,
            propose_fn if callable(propose_fn) else None,
        )
    except Exception:
        return None, None


_ORIG_LOAD_WENLI_KERNEL = _load_wenli_kernel


def _resolve_loader_patch(attr_name: str, orig_fn: Callable[..., Any]) -> Callable[..., Any]:
    """Resolve patched `_load_wenli_*` across `mirror_core`, `detectors`, or local module."""
    if __package__:
        for mod_suffix in ("mirror_core", "detectors"):
            mod = sys.modules.get(f"{__package__}.{mod_suffix}")
            if mod is not None:
                patched = getattr(mod, attr_name, None)
                if callable(patched) and patched is not orig_fn:
                    return patched
    local_fn = globals().get(attr_name)
    if callable(local_fn) and local_fn is not orig_fn:
        return local_fn
    return orig_fn


def _call_load_wenli_kernel() -> tuple[
    Callable[[str], Any] | None,
    Callable[[dict[str, Any]], dict[str, Any]] | None,
]:
    """Resolve `_load_wenli_kernel` through `mirror_core` or `detectors` if patched."""
    return _resolve_loader_patch("_load_wenli_kernel", _ORIG_LOAD_WENLI_KERNEL)()


_ORIG_CALL_WENLI_KERNEL = _call_load_wenli_kernel


def _load_wenli_pipeline() -> Callable[..., Any] | None:
    """Lazily import optional `daoli.semantic_compiler.wenli_pipeline.run_wenli_pipeline`."""
    try:
        from daoli.semantic_compiler import wenli_pipeline  # type: ignore[import-not-found]

        run_fn = getattr(wenli_pipeline, "run_wenli_pipeline", None)
        return run_fn if callable(run_fn) else None
    except Exception:
        return None


_ORIG_LOAD_WENLI_PIPELINE = _load_wenli_pipeline


def _call_load_wenli_pipeline() -> Callable[..., Any] | None:
    """Resolve `_load_wenli_pipeline` through `mirror_core` or `detectors` if patched."""
    return _resolve_loader_patch("_load_wenli_pipeline", _ORIG_LOAD_WENLI_PIPELINE)()


_ORIG_CALL_WENLI_PIPELINE = _call_load_wenli_pipeline


def _load_wenli_growth() -> Callable[..., Any] | None:
    """Lazily import `daoli.semantic_compiler.wenli_growth.grow_candidates_from_jsonl`."""
    try:
        from daoli.semantic_compiler import wenli_growth

        return wenli_growth.grow_candidates_from_jsonl
    except Exception:
        return None


_ORIG_LOAD_WENLI_GROWTH = _load_wenli_growth


def _call_load_wenli_growth() -> Callable[..., Any] | None:
    """Resolve `_load_wenli_growth` through `mirror_core` or `detectors` if patched."""
    return _resolve_loader_patch("_load_wenli_growth", _ORIG_LOAD_WENLI_GROWTH)()


_ORIG_CALL_WENLI_GROWTH = _call_load_wenli_growth


def _resolve_call_patch(attr_name: str, orig_fn: Callable[..., Any]) -> Callable[..., Any]:
    if __package__:
        det_mod = sys.modules.get(f"{__package__}.detectors")
        if det_mod is not None:
            patched = getattr(det_mod, attr_name, None)
            if callable(patched) and patched is not orig_fn:
                return patched
    local_fn = globals().get(attr_name)
    if callable(local_fn) and local_fn is not orig_fn:
        return local_fn
    return orig_fn


def _evaluate_wenli_deep(text: str) -> dict[str, Any]:
    """Run opt-in `wenli_kernel` + unified `wenli_pipeline` (`Op 8 -> Op 17 -> Op 7`)."""
    eval_fn, _ = _resolve_call_patch("_call_load_wenli_kernel", _ORIG_CALL_WENLI_KERNEL)()
    if eval_fn is None:
        return {
            "available": False,
            "fallback": True,
            "reason": "wenli_kernel_unavailable",
            "surface_inner_alignment": "",
        }
    try:
        verdict = eval_fn(text)
        status = str(getattr(verdict, "status", "缺"))
        alignment = SURFACE_INNER_ALIGNED if status in ("定", "略") else SURFACE_INNER_SPLIT
        out: dict[str, Any] = {
            "available": True,
            "fallback": False,
            "status": status,
            "epistemic_l1": str(getattr(verdict, "epistemic_l1", "缺")),
            "verdict_kind": str(getattr(verdict, "verdict_kind", "QueV")),
            "mode_base": str(getattr(verdict, "mode_base", "yan")),
            "mode_level": int(getattr(verdict, "mode_level", 0)),
            "surface_summary": str(getattr(verdict, "surface_summary", "")),
            "inner_trace": list(getattr(verdict, "inner_trace", ())),
            "debts": list(getattr(verdict, "debts", ())),
            "unmapped_tokens": list(getattr(verdict, "unmapped_tokens", ())),
            "bridge_audit": dict(getattr(verdict, "bridge_audit", {})),
            "sealable_to_dcert": bool(getattr(verdict, "sealable_to_dcert", False)),
            "summary_zh": str(getattr(verdict, "summary_zh", "")),
            "surface_inner_alignment": alignment,
        }
        run_pipeline = _resolve_call_patch(
            "_call_load_wenli_pipeline", _ORIG_CALL_WENLI_PIPELINE
        )()
        if run_pipeline is not None:
            try:
                pipe = run_pipeline(text, include_kernel=False, prefer_wasm=True)
                slot_d = getattr(pipe, "slot_dispatch", {}) or {}
                gate_d = getattr(pipe, "seal_gate", {}) or {}
                out["pipeline_schema"] = str(
                    getattr(pipe, "schema_version", "wenli-unified-pipeline-v1")
                )
                out["slot_summary"] = {
                    "dispatches": len(slot_d.get("dispatches", ())),
                    "unmapped_ru": list(slot_d.get("unmapped_ru", ())),
                    "fw2_taint": bool(slot_d.get("fw2_taint", False)),
                }
                out["abduce_verdict"] = str(getattr(pipe, "unified_verdict", out["verdict_kind"]))
                out["abduce_engine"] = str(getattr(pipe, "abduce_engine", "unavailable_fallback"))
                out["fiber_ir_gate_verdict"] = str(gate_d.get("verdict", "NEEDS_PROBE"))
                out["unified_sealable"] = bool(
                    out["sealable_to_dcert"] and getattr(pipe, "unified_sealable", False)
                )
            except Exception as pexc:
                out["pipeline_error"] = f"{pexc.__class__.__name__}"
        return out
    except Exception as exc:
        return {
            "available": False,
            "fallback": True,
            "reason": f"wenli_kernel_error: {exc.__class__.__name__}",
            "surface_inner_alignment": "",
        }


def _strip_floats(value: Any) -> Any:
    """Convert any float to string so WenLi exact-JSON / zero-float contracts are preserved."""
    if isinstance(value, float):
        return str(value)
    if isinstance(value, dict):
        return {str(k): _strip_floats(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_strip_floats(item) for item in value]
    return value


def propose_unmapped_edge_candidate(
    unmapped_edge: str | dict[str, Any],
    *,
    note: str = "",
) -> dict[str, Any] | None:
    """Build a non-mutating `验 -> 名` 3阶 `CalibratedEdge [S2]` candidate from feedback."""
    edge_dict: dict[str, Any]
    if isinstance(unmapped_edge, dict):
        if not unmapped_edge:
            return None
        edge_dict = _strip_floats(unmapped_edge)
    else:
        cleaned = (unmapped_edge or "").strip()
        if not cleaned:
            return None
        parsed: Any = None
        if cleaned.startswith("{"):
            try:
                parsed = json.loads(cleaned)
            except json.JSONDecodeError:
                parsed = None
        if isinstance(parsed, dict) and parsed:
            edge_dict = _strip_floats(parsed)
        else:
            edge_dict = {
                "node_name": cleaned,
                "predicate": (note or "").strip() or "feedback_observed_candidate",
                "source": "open_mirror_feedback",
            }
    if note and "predicate" not in edge_dict and "reason" not in edge_dict:
        edge_dict["predicate"] = note.strip()

    _, propose_fn = _resolve_call_patch("_call_load_wenli_kernel", _ORIG_CALL_WENLI_KERNEL)()
    if propose_fn is not None:
        try:
            proposal = dict(propose_fn(edge_dict))
            proposal["outside_dcert"] = True
            proposal["mutates_s1"] = False
            proposal["source"] = "wenli_kernel"
            return proposal
        except Exception:
            pass

    node_name = (
        str(
            edge_dict.get("node_name")
            or edge_dict.get("name")
            or edge_dict.get("token")
            or edge_dict.get("surface")
            or "unmapped_candidate"
        ).strip()
        or "unmapped_candidate"
    )
    target = (
        str(
            edge_dict.get("target")
            or edge_dict.get("target_struct_node")
            or edge_dict.get("parent")
            or "unmapped_yet"
        ).strip()
        or "unmapped_yet"
    )
    scope = (
        str(
            edge_dict.get("horizon_scope")
            or edge_dict.get("scope")
            or edge_dict.get("context_horizon")
            or f"境:待标定反馈({node_name})"
        ).strip()
        or f"境:待标定反馈({node_name})"
    )
    predicate = (
        str(
            edge_dict.get("predicate")
            or edge_dict.get("reason")
            or edge_dict.get("kind")
            or "feedback_observed_candidate"
        ).strip()
        or "feedback_observed_candidate"
    )
    horizon_guard: dict[str, Any] = {
        "kind": "LueV",
        "scope": scope,
        "predicate": predicate,
        "in_scope_verdict": "LueV",
        "invalidated_by_horizons": [],
    }
    edge_id = f"cal:candidate:{node_name}->{target}"
    canonical_body = {
        "node_id": node_name,
        "edge_id": edge_id,
        "target": target,
        "mode_base": "yan",
        "stratum": "S2",
        "horizon_guard": horizon_guard,
        "outside_dcert": True,
        "status": "unmapped_yet_candidate",
    }
    encoded_body = json.dumps(
        canonical_body, sort_keys=True, ensure_ascii=False, separators=(",", ":")
    ).encode("utf-8")
    prov_sha = hashlib.sha256(encoded_body).hexdigest()
    return {
        "tier": 3,
        "edge_kind": "CalibratedEdge",
        "edge_id": edge_id,
        "node_name": node_name,
        "target_struct_node": target,
        "mode_base": "yan",
        "stratum": "S2",
        "status": "unmapped_yet_candidate",
        "horizon_guard": horizon_guard,
        "provenance_sha256": prov_sha,
        "outside_dcert": True,
        "mutates_s1": False,
        "lean_anchors": [],
        "raw_feedback": dict(edge_dict),
        "source": "stdlib_fallback",
    }


def _parse_raw_feedback_edge(raw_edge: Any) -> dict[str, Any]:
    if isinstance(raw_edge, dict):
        return dict(raw_edge)
    cleaned = str(raw_edge).strip()
    if cleaned.startswith("{"):
        return json.loads(cleaned)
    scope = ""
    body = cleaned
    if "@" in body:
        left, right = body.split("@", 1)
        body = left.strip()
        scope = right.strip()
    node = body
    target = "unmapped_yet"
    pred = "feedback_observed_candidate"
    if "->" in body:
        src, dst = body.split("->", 1)
        node = src.strip()
        dst_c = dst.strip()
        if ":" in dst_c:
            tp, pp = dst_c.split(":", 1)
            target = tp.strip() or "unmapped_yet"
            pred = pp.strip() or pred
        else:
            target = dst_c or "unmapped_yet"
    elif "→" in body:
        src, dst = body.split("→", 1)
        node = src.strip()
        target = dst.strip() or "unmapped_yet"
    elif ":" in body:
        src, pp = body.split(":", 1)
        node = src.strip()
        pred = pp.strip() or pred
    edge_dict: dict[str, Any] = {
        "node_name": node or "unmapped_candidate",
        "target": target,
        "predicate": pred,
    }
    if scope:
        edge_dict["horizon_scope"] = scope
    return edge_dict


def mirror_grow_candidates(
    log_path: str | Path,
    *,
    min_occurrences: int = 1,
    strict: bool = False,
) -> dict[str, Any]:
    """Opt-in `验 -> 名` candidate growth from an append-only Open Mirror feedback JSONL log."""
    path = Path(log_path)
    if not path.exists():
        raise FileNotFoundError(f"Feedback log not found: {path}")

    grow_fn = _resolve_call_patch("_call_load_wenli_growth", _ORIG_CALL_WENLI_GROWTH)()
    if grow_fn is not None:
        rep = grow_fn(path, min_occurrences=min_occurrences, strict=strict)
        payload = rep.to_dict()
        payload["engine"] = "wenli_growth"
        return payload

    if (
        not isinstance(min_occurrences, int)
        or isinstance(min_occurrences, bool)
        or min_occurrences < 1
    ):
        raise ValueError("min_occurrences must be a positive integer")

    total_read = 0
    unmapped_count = 0
    rejected: list[dict[str, Any]] = []
    buckets: dict[tuple[str, str, str], dict[str, Any]] = {}
    s1_markers = {"S1", "LI", "理", "STRUCTEDGE", "STRUCT_EDGE", "STRUCT"}
    fw2_markers = {"S3", "U", "YUAN", "DU", "愿", "应", "读", "NORMATIVE", "ISOLATED_GLOSS"}

    for idx, raw_line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        s = raw_line.strip()
        if not s:
            continue
        row = json.loads(s)
        total_read += 1
        raw_edge = row.get("unmapped_edge")
        if raw_edge is None or (isinstance(raw_edge, str) and not raw_edge.strip()):
            continue
        unmapped_count += 1
        note = str(row.get("note", "")).strip()
        ts = str(row.get("timestamp", "")).strip()
        edge_dict = _parse_raw_feedback_edge(raw_edge)

        req_stratum = str(
            edge_dict.get("requested_stratum")
            or edge_dict.get("stratum")
            or row.get("requested_stratum")
            or ""
        ).strip().upper()
        edge_kind = str(
            edge_dict.get("edge_kind") or edge_dict.get("target_edge_kind") or ""
        ).strip().upper()

        err_code: str | None = None
        err_msg = ""
        if bool(edge_dict.get("certify_eternal")) or bool(row.get("certify_eternal")):
            err_code = CERTIFICATION_FIREWALL
            err_msg = "Finite empirical feedback cannot certify eternal safety"
        elif (
            bool(edge_dict.get("mutate_s1"))
            or req_stratum in s1_markers
            or edge_kind in s1_markers
        ):
            err_code = "E_S1_IMMUTABLE"
            err_msg = "Empirical feedback cannot mutate S1 StructEdge"
        elif req_stratum in fw2_markers or bool(edge_dict.get("lean_anchors")):
            err_code = "E_FW2_BLOCK"
            err_msg = "Empirical feedback cannot promote into S3/U or attach lean_anchors"
        elif "outside_dcert" in edge_dict and edge_dict["outside_dcert"] is not True:
            err_code = "E_OUTSIDE_DCERT_REQUIRED"
            err_msg = "CalibratedEdge candidate must keep outside_dcert=True"

        if err_code is not None:
            if strict:
                raise ValueError(f"{err_code}: {err_msg}")
            rejected.append(
                {
                    "record_index": idx,
                    "error_code": err_code,
                    "detail": f"{err_code}: {err_msg}",
                    "timestamp": ts,
                }
            )
            continue

        prop = propose_unmapped_edge_candidate(edge_dict, note=note)
        if prop is None:
            continue
        key = (
            str(prop["node_name"]),
            str(prop["target_struct_node"]),
            str(prop["horizon_guard"]["scope"]),
        )
        b = buckets.setdefault(
            key,
            {"prop": prop, "count": 0, "days": set(), "timestamps": [], "notes": []},
        )
        b["count"] += 1
        if ts:
            b["timestamps"].append(ts)
            if len(ts) >= 10:
                b["days"].add(ts[:10])
        if note and note not in b["notes"]:
            b["notes"].append(note)

    candidates: list[dict[str, Any]] = []
    for key in sorted(buckets.keys()):
        b = buckets[key]
        if b["count"] < min_occurrences:
            continue
        cand = dict(b["prop"])
        cand["observation_count"] = b["count"]
        cand["distinct_days"] = len(b["days"])
        cand["timestamps"] = sorted(b["timestamps"])
        cand["notes"] = b["notes"]
        cand["outside_dcert"] = True
        cand["mutates_s1"] = False
        cand["lean_anchors"] = []
        cand["overall_certification"] = CERTIFICATION_FIREWALL
        cand["normative_stance"] = NORMATIVE_FIREWALL
        candidates.append(cand)

    return {
        "source": path.name,
        "engine": "stdlib_fallback",
        "total_records_read": total_read,
        "unmapped_edge_records": unmapped_count,
        "min_occurrences": min_occurrences,
        "candidate_count": len(candidates),
        "rejected_count": len(rejected),
        "candidates": candidates,
        "rejected_records": rejected,
        "failure_ledger": [],
        "prepopulated_cyc_entries": 0,
        "mutates_s1": False,
        "outside_dcert": True,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
