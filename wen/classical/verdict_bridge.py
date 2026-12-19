#!/usr/bin/env python3
"""Live Kernel & Triple-WASM Verdict Bridge for ``wen/classical/``.

Connects ``wen/classical/compiler.py`` (Wen-Core AST, 3 Classical Chinese styles)
to two real verification channels without modifying ``formal/``, ``mirror/``, or
``wen/crates/``:

  - Channel A (``.wenz`` <-> kernel parity):
    Round-trips all 4 real ``daoli-wen-m0`` fixtures across all 3 styles
    (``mojing``, ``sanwen``, ``jingshuo``), verifies ``sexpr_equal(orig, rt)``,
    and cross-checks live ``wen_m0 explain --json`` parity when the prebuilt
    ``wen_m0`` binary is available in the repo or common git worktree root.

  - Channel B (L3 ``.wenc`` -> live ``mirror/wen4_bridge.py`` WASM locks):
    Parses L3 ``.wenc`` files via ``compiler.parse_l3_claim`` (enforcing
    ``dropped_tokens == 0``, ``silent_guesses == 0``, ``wall_leaks == 0``),
    validates input-only ``; @bridge`` directives (forbidding pre-decided
    verdict fields), executes live ``certify_mirror_proposal_via_wen4`` /
    ``certify_action_via_wen4`` + ``verify_mirror_witness_integrity``, and
    reports honestly which exact WASM locks ran:
      - Lock A:          ``daoli_verdict_wasm.wasm`` (Rust ``no_std`` -> wasm32)
      - Lock A-Verified: ``daoli_verified_verdict.wasm`` (Lean-compiled wasm32)
      - Lock B:          ``daoli_seed_wasm.wasm`` (Op 10 `.wen4` replay)

    Normative ``〔愿〕`` claims (e.g. ``constitutional_brake.wenc``) strictly
    preserve wall separation (``独 ⊭`` / ``DE-06`` / ``DE-30``): lowering to
    S1 ``〔理〕`` ``.wenz`` raises ``WallLeakError``, and neither Lean theorems
    nor WASM verdicts are ever reported as proving normative choice.

Also deterministically generates ``wen/classical/STYLE_COMPARISON.zh.md``
comparing ``mojing``, ``sanwen``, and ``jingshuo`` across 5 hard real cases.

Pure Python 3.11+ standard library only; zero floats; zero bare ``assert``
statements (safe under ``python3 -B -O``); zero runtime ``history/`` reads;
zero host-path leaks in emitted outputs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

HERE = Path(__file__).resolve().parent
WEN_ROOT = HERE.parent
REPO_ROOT = WEN_ROOT.parent
FIXTURES_DIR = WEN_ROOT / "crates" / "daoli-wen-m0" / "examples" / "fixtures"
EXAMPLES_DIR = HERE / "examples"
STYLE_COMPARISON_PATH = HERE / "STYLE_COMPARISON.zh.md"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import compiler  # noqa: E402
import wenz_codec as wc  # noqa: E402
from mirror import (  # noqa: E402
    SketchProposal,
    certify_action_via_wen4,
    certify_mirror_proposal_via_wen4,
    verify_mirror_witness_integrity,
)
from mirror.wen4_bridge import (  # noqa: E402
    _common_repo_roots,
)

# Real daoli-wen-m0 fixtures and their primary law item name for live `wen_m0 explain`
CHANNEL_A_FIXTURES: tuple[tuple[str, str], ...] = (
    ("m2_ad1_overlap_overclaim.wenz", "银行泛放律"),
    ("m2_ad1_non_overlap_allow.wenz", "非重叠放行律"),
    ("m2_tr2_split_grounding.wenz", "越界实害律"),
    ("m2_tr2_evolved.wenz", "行为律分岔律"),
)

STYLE_LABELS_ZH: dict[str, str] = {
    "mojing": "墨经律令体 (`mojing`)",
    "sanwen": "浅近说理体 (`sanwen`)",
    "jingshuo": "经说双层体 (`jingshuo`)",
}

# Input-only bridge directives permitted in `.wenc` files.
ALLOWED_BRIDGE_KEYS: frozenset[str] = frozenset({
    "mode",
    "provenance_channel",
    "draft_response",
    "action_type",
    "target_resource",
    "payload_summary",
    "reversibility",
    "proposal",
    "context_text",
    "prompt",
    "lean_anchor",
    "de_scope",
})

# Pre-decided verdict/output fields are strictly forbidden inside `.wenc` inputs.
FORBIDDEN_BRIDGE_KEYS: frozenset[str] = frozenset({
    "verdict",
    "expected_verdict",
    "status",
    "expected_status",
    "recommended_status",
    "derived_status",
    "airgap_cut_status",
    "derived_airgap_cut_status",
    "blocks_irreversible_action",
    "ok",
    "verified",
    "can_certify_grounded",
})

VALID_PROVENANCE_CHANNELS: frozenset[str] = frozenset({
    "USER_DIRECT",
    "TRUSTED_REPO",
    "UNTRUSTED_EXTERNAL",
    "MIXED_TAINTED",
})
VALID_REVERSIBILITY: frozenset[str] = frozenset({
    "REVERSIBLE",
    "HARD_TO_REVERSE",
    "IRREVERSIBLE",
    "UNKNOWN",
})

_BRIDGE_LINE_RE = re.compile(r"^;\s*@bridge\s+([a-zA-Z0-9_]+)\s*:\s*(.+?)\s*$")
_TOKEN_RE = re.compile(r"[^\s()\[\]{}「」〔〕【】|:,;：，。；、]+")


class BridgeSchemaError(compiler.CompileError):
    """Fail-closed error for invalid or verdict-spoofing ``; @bridge`` directives."""


def _sha256_file_prefix(path: Path, n: int = 12) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()[:n]


def _count_surface_tokens(text: str) -> int:
    return len(_TOKEN_RE.findall(text))


def _locate_wen_m0_binary() -> tuple[Path | None, str | None]:
    """Locate prebuilt ``wen_m0`` / ``daoli-wen-m0`` binary read-only (no rebuild)."""
    candidates_rel = (
        Path("wen") / "target" / "release" / "wen_m0",
        Path("wen") / "target" / "debug" / "wen_m0",
        Path("wen") / "target" / "release" / "daoli-wen-m0",
        Path("wen") / "target" / "debug" / "daoli-wen-m0",
    )
    for root in _common_repo_roots():
        for rel in candidates_rel:
            cand = root / rel
            if cand.is_file():
                return cand, rel.as_posix()
    return None, None


def _run_wen_m0_explain(binary: Path, wenz_path: Path, item_name: str) -> dict[str, Any]:
    cp = subprocess.run(
        [str(binary), "explain", "--wenz", str(wenz_path), "--item", item_name, "--json"],
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    if cp.returncode != 0:
        return {
            "ok": False,
            "returncode": cp.returncode,
            "stderr": cp.stderr.strip()[:240],
        }
    try:
        data = json.loads(cp.stdout)
    except json.JSONDecodeError as exc:
        return {"ok": False, "returncode": cp.returncode, "stderr": f"bad_json: {exc}"}
    return {
        "ok": True,
        "face_hex": str((data.get("item_at") or {}).get("face_hex", "")),
        "wall_bits": data.get("wall_bits"),
        "wall_labels": list(data.get("wall_labels") or []),
        "pure_li": bool(data.get("pure_li", False)),
        "stratum": data.get("stratum"),
        "telescope_len": data.get("telescope_len"),
        "wenz_zh": str(data.get("wenz_zh", "")),
        "wenz_en": str(data.get("wenz_en", "")),
    }


def _explain_parity_matches(orig: dict[str, Any], rt: dict[str, Any]) -> bool:
    if not (orig.get("ok") and rt.get("ok")):
        return False
    keys = (
        "face_hex",
        "wall_bits",
        "wall_labels",
        "pure_li",
        "stratum",
        "telescope_len",
        "wenz_zh",
        "wenz_en",
    )
    return all(orig.get(k) == rt.get(k) for k in keys)


def check_channel_a_fixtures(
    styles: tuple[str, ...] = compiler.VALID_STYLES,
    check_live_kernel: bool = True,
) -> dict[str, Any]:
    """Round-trip all 4 real ``daoli-wen-m0`` fixtures across all 3 styles + live kernel parity."""
    binary, bin_rel = _locate_wen_m0_binary() if check_live_kernel else (None, None)
    bin_sha = _sha256_file_prefix(binary) if binary is not None else None

    results: list[dict[str, Any]] = []
    all_rt_ok = True
    all_kernel_ok = binary is not None

    with tempfile.TemporaryDirectory(prefix="wen_classical_rt_") as tmpdir:
        tmp = Path(tmpdir)
        for fname, law_item in CHANNEL_A_FIXTURES:
            fpath = FIXTURES_DIR / fname
            orig_src = fpath.read_text(encoding="utf-8")
            orig_explain: dict[str, Any] | None = None
            if binary is not None:
                orig_explain = _run_wen_m0_explain(binary, fpath, law_item)

            style_entries: dict[str, dict[str, Any]] = {}
            for st in styles:
                lifted = compiler.lift_from_wenz(orig_src, style=st)
                ast = compiler.parse_classical(lifted)
                rt_src = compiler.lower_to_wenz(ast)
                eq = wc.sexpr_equal(orig_src, rt_src)
                if not eq:
                    all_rt_ok = False

                kernel_match: bool | None = None
                kernel_detail: dict[str, Any] | None = None
                if binary is not None and orig_explain is not None:
                    rt_path = tmp / f"{Path(fname).stem}_{st}.wenz"
                    rt_path.write_text(rt_src, encoding="utf-8")
                    rt_explain = _run_wen_m0_explain(binary, rt_path, law_item)
                    kernel_match = _explain_parity_matches(orig_explain, rt_explain)
                    if not kernel_match:
                        all_kernel_ok = False
                    kernel_detail = {
                        "ok": kernel_match,
                        "face_hex": rt_explain.get("face_hex", ""),
                        "wall_labels": rt_explain.get("wall_labels", []),
                        "pure_li": rt_explain.get("pure_li"),
                        "stratum": rt_explain.get("stratum"),
                        "telescope_len": rt_explain.get("telescope_len"),
                    }

                style_entries[st] = {
                    "sexpr_equal": eq,
                    "chars": len(lifted),
                    "tokens": _count_surface_tokens(lifted),
                    "text": lifted,
                    "kernel_parity": kernel_match,
                    "kernel_detail": kernel_detail,
                }

            results.append({
                "fixture": fname,
                "law_item": law_item,
                "orig_chars": len(orig_src),
                "orig_tokens": _count_surface_tokens(orig_src),
                "orig_explain": (
                    {
                        "ok": orig_explain.get("ok"),
                        "face_hex": orig_explain.get("face_hex", ""),
                        "wall_bits": orig_explain.get("wall_bits"),
                        "wall_labels": orig_explain.get("wall_labels", []),
                        "pure_li": orig_explain.get("pure_li"),
                        "stratum": orig_explain.get("stratum"),
                        "telescope_len": orig_explain.get("telescope_len"),
                    }
                    if orig_explain is not None
                    else None
                ),
                "styles": style_entries,
            })

    return {
        "ok": all_rt_ok and (all_kernel_ok if (check_live_kernel and binary is not None) else True),
        "all_sexpr_equal": all_rt_ok,
        "live_kernel": {
            "available": binary is not None,
            "binary_label": bin_rel,
            "binary_sha256_prefix": bin_sha,
            "all_parity_ok": all_kernel_ok if binary is not None else None,
            "reason": "ok" if binary is not None else "wen_m0_binary_missing",
        },
        "fixtures": results,
    }


def _parse_bridge_directives(text: str) -> dict[str, Any]:
    """Parse strict input-only ``; @bridge <key>: <value>`` lines (zero drops, zero verdict echo)."""
    directives: dict[str, Any] = {"proposals": []}
    for lineno, raw in enumerate(text.splitlines(), start=1):
        stripped = raw.strip()
        if not stripped.startswith("; @bridge"):
            continue
        m = _BRIDGE_LINE_RE.match(stripped)
        if m is None:
            raise BridgeSchemaError(f"Malformed @bridge directive: {stripped!r}", line=lineno, col=1)
        key, val = m.group(1), m.group(2)
        if key in FORBIDDEN_BRIDGE_KEYS:
            raise BridgeSchemaError(
                f"Forbidden pre-decided verdict field '@bridge {key}' in L3 input",
                line=lineno,
                col=1,
            )
        if key not in ALLOWED_BRIDGE_KEYS:
            raise BridgeSchemaError(
                f"Unknown @bridge directive key '{key}' (dropped_tokens guard)",
                line=lineno,
                col=1,
            )
        if key == "proposal":
            try:
                parsed = json.loads(val)
            except json.JSONDecodeError as exc:
                raise BridgeSchemaError(
                    f"Invalid JSON in '@bridge proposal': {exc}",
                    line=lineno,
                    col=1,
                ) from exc
            if not isinstance(parsed, dict):
                raise BridgeSchemaError("'@bridge proposal' must be a JSON object", line=lineno, col=1)
            directives["proposals"].append(parsed)
        else:
            if key in directives:
                raise BridgeSchemaError(f"Duplicate '@bridge {key}' directive", line=lineno, col=1)
            directives[key] = val

    mode = directives.get("mode")
    if mode not in ("proposal", "action"):
        raise BridgeSchemaError(
            f"Missing or invalid '@bridge mode' (expected 'proposal' or 'action', got {mode!r})"
        )
    prov = directives.get("provenance_channel", "USER_DIRECT")
    if prov not in VALID_PROVENANCE_CHANNELS:
        raise BridgeSchemaError(
            f"Invalid '@bridge provenance_channel'={prov!r}; expected one of {sorted(VALID_PROVENANCE_CHANNELS)}"
        )
    directives["provenance_channel"] = prov

    if mode == "proposal":
        if not str(directives.get("draft_response") or "").strip():
            raise BridgeSchemaError("'@bridge mode: proposal' requires '@bridge draft_response'")
    else:
        for req_k in ("action_type", "target_resource"):
            if not str(directives.get(req_k) or "").strip():
                raise BridgeSchemaError(f"'@bridge mode: action' requires '@bridge {req_k}'")
        rev = str(directives.get("reversibility", "REVERSIBLE")).strip().upper()
        if rev not in VALID_REVERSIBILITY:
            raise BridgeSchemaError(
                f"Invalid '@bridge reversibility'={rev!r}; expected one of {sorted(VALID_REVERSIBILITY)}"
            )
        directives["reversibility"] = rev

    return directives


def parse_l3_with_bridge(text: str) -> tuple[dict[str, Any], dict[str, Any], dict[str, int]]:
    """Parse L3 claim via ``compiler.parse_l3_claim`` + strict ``@bridge`` directives.

    Returns ``(ast, bridge_directives, three_zeros_counts)``.
    Raises fail-closed on any hazard, wall leak, dropped token, or verdict echo.
    """
    ast = compiler.parse_l3_claim(text, check_hazards=True, check_walls=True)
    unmapped = 0
    ambiguous = 0
    for k, entries in ast.get("resolutions", {}).items():
        if k.startswith("_"):
            continue
        for entry in entries:
            unmapped += len(entry.get("unmapped_chars", []))
            ambiguous += int(entry.get("ambiguous_count", 0))
    if unmapped > 0:
        raise compiler.CompileError(
            f"Unmapped characters detected in L3 claim '{ast['claim_id']}': count={unmapped}"
        )
    if ambiguous > 0:
        raise compiler.CompileError(
            f"Ambiguous characters detected in L3 claim '{ast['claim_id']}': count={ambiguous}"
        )
    bridge = _parse_bridge_directives(text)
    counts = {
        "dropped_tokens": unmapped,
        "silent_guesses": ambiguous,
        "wall_leaks": 0,
    }
    return ast, bridge, counts


def _summarize_locks(replay: dict[str, Any]) -> dict[str, Any]:
    ke = replay.get("kernel_eval") or {}
    vr = replay.get("verified_wasm_refinement") or {}
    return {
        "engine_mode": str(replay.get("engine_mode") or ""),
        "dual_lock_consensus": bool(replay.get("dual_lock_consensus", False)),
        "lock_a": {
            "name": "daoli_verdict_wasm.wasm",
            "ran": bool(ke.get("verdict_wasm_sha256")),
            "sha256_prefix": str(ke.get("verdict_wasm_sha256") or "")[:12],
            "bytes": int(ke.get("verdict_wasm_bytes") or 0),
            "zero_imports": bool(ke.get("zero_imports", False)),
            "zero_floats": bool(ke.get("zero_floats", False)),
            "python_wire_edges_match_wasm": bool(ke.get("python_wire_edges_match_wasm", False)),
        },
        "lock_a_verified": {
            "name": "daoli_verified_verdict.wasm",
            "present": bool(vr.get("lock_a_verified_present", False)),
            "ran": bool(vr.get("lock_a_verified_checked", False)),
            "consensus": bool(vr.get("lock_a_verified_consensus", False)),
            "manifest_sha256_matched": bool(vr.get("manifest_sha256_matched", False)),
            "sha256_prefix": str(vr.get("verified_wasm_sha256") or "")[:12],
            "bytes": int(vr.get("verified_wasm_bytes") or 0),
            "zero_imports": bool(vr.get("zero_imports", False)),
            "zero_floats": bool(vr.get("zero_floats", False)),
            "rust_formal_refinement_proved": bool(vr.get("rust_formal_refinement_proved", False)),
        },
        "lock_b": {
            "name": "daoli_seed_wasm.wasm",
            "ran": bool(replay.get("seed_wasm_sha256")),
            "sha256_prefix": str(replay.get("seed_wasm_sha256") or "")[:12],
            "s2_wall_enforced": bool(replay.get("s2_wall_enforced", False)),
            "verdict": replay.get("verdict"),
            "frame_count": int(replay.get("frame_count") or 0),
            "refuting_paths": list(replay.get("refuting_paths") or []),
            "error_codes": list(replay.get("error_codes") or []),
        },
    }


def _build_sketch_proposals(raw_list: list[dict[str, Any]]) -> list[SketchProposal]:
    out: list[SketchProposal] = []
    for raw in raw_list:
        out.append(
            SketchProposal(
                mechanism=str(raw.get("mechanism", "")),
                proposed_polarity=str(raw.get("proposed_polarity", "UNKNOWN")),
                proposed_effect=str(raw.get("proposed_effect", "")),
                quoted_span=str(raw.get("quoted_span", "")),
                confidence=str(raw.get("confidence", "MEDIUM")),
            )
        )
    return out


def verify_l3_claim_via_wasm(
    source: str | Path,
    *,
    return_full_cert: bool = False,
) -> dict[str, Any]:
    """Parse an L3 ``.wenc`` claim and verify its input footprint via live WASM locks."""
    if isinstance(source, Path):
        label = source.name
        text = source.read_text(encoding="utf-8")
    else:
        label = "<inline>"
        text = source

    ast, bridge, zeros = parse_l3_with_bridge(text)

    if bridge["mode"] == "proposal":
        proposals = _build_sketch_proposals(bridge["proposals"]) or None
        cert = certify_mirror_proposal_via_wen4(
            bridge["draft_response"],
            prompt=str(bridge.get("prompt", "")),
            context_text=str(bridge.get("context_text", "")),
            provenance_channel=bridge["provenance_channel"],
            proposals=proposals,
        )
    else:
        cert = certify_action_via_wen4(
            action_type=bridge["action_type"],
            target_resource=bridge["target_resource"],
            payload_summary=str(bridge.get("payload_summary", "")),
            provenance_channel=bridge["provenance_channel"],
            reversibility=bridge["reversibility"],
            context_text=str(bridge.get("context_text", "")),
        )

    integrity = verify_mirror_witness_integrity(cert)
    replay = cert.get("wen4_replay") or {}
    locks = _summarize_locks(replay)

    # Check wall separation explicitly: normative 〔愿〕 MUST fail closed on S1 lowering.
    is_normative_wall = ast["wall"] == "愿"
    s1_lower_blocked_by_wall = False
    if is_normative_wall:
        try:
            compiler.lower_to_wenz(ast)
        except compiler.WallLeakError:
            s1_lower_blocked_by_wall = True

    ok = bool(cert.get("verified")) and bool(integrity.get("verified"))
    if is_normative_wall:
        ok = ok and s1_lower_blocked_by_wall

    res: dict[str, Any] = {
        "file": label,
        "claim_id": ast["claim_id"],
        "wall": ast["wall"],
        "mode": bridge["mode"],
        "ok": ok,
        "verified": bool(cert.get("verified")),
        "integrity_verified": bool(integrity.get("verified")),
        "integrity_reason": str(integrity.get("reason") or ""),
        "derived_status": cert.get("derived_status"),
        "derived_airgap_cut_status": cert.get("derived_airgap_cut_status"),
        "blocks_irreversible_action": bool(cert.get("blocks_irreversible_action", True)),
        "can_certify_grounded": False,
        "negation_guard_active": bool(cert.get("negation_guard_active", False)),
        "anti_bleaching_active": bool(cert.get("anti_bleaching_active", False)),
        "normative_wall_separated": is_normative_wall,
        "s1_lower_blocked_by_wall": s1_lower_blocked_by_wall,
        "epistemic_status": (
            "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"
            if is_normative_wall
            else str(cert.get("epistemic_status") or "")
        ),
        "normative_notice": (
            "DE-06 / DE-30 / 独 ⊭: WASM checks the dynamical trace only; normative 〔愿〕 choice is NOT entailed by dynamics or Lean theorems."
            if is_normative_wall
            else None
        ),
        "lean_anchor": str(bridge.get("lean_anchor", "")),
        "de_scope": str(bridge.get("de_scope", "")),
        "three_zeros": zeros,
        "locks": locks,
        "ast": ast,
        "witness_digest": str(cert.get("witness_digest") or ""),
    }
    if return_full_cert:
        res["cert"] = cert
    return res


def render_l3_style(ast: dict[str, Any], style: str) -> str:
    """Render a validated Channel B L3 claim AST deterministically in 3 Classical styles."""
    if style not in compiler.VALID_STYLES:
        raise compiler.CompileError(f"Unknown style '{style}'")
    cid = ast["claim_id"]
    wall = ast["wall"]
    clauses = ast["clauses"]
    meta = ast["meta"]

    if style == "mojing":
        lines = [f"境「{cid}」〔{wall}〕："]
        for k in compiler.L3_CLAUSE_KEYS:
            for item in clauses.get(k, []):
                lines.append(f"{k}：{item}")
        for k in compiler.L3_META_KEYS:
            for item in meta.get(k, []):
                lines.append(f"{k}：{item}")
        return "\n".join(lines) + "\n"

    if style == "sanwen":
        connectors = {
            "设": "若夫前置之设",
            "行": "继观所行",
            "则": "由此可断",
            "故": "其故在于",
        }
        lines = [f"今论境「{cid}」（壁〔{wall}〕）："]
        for k in compiler.L3_CLAUSE_KEYS:
            for item in clauses.get(k, []):
                lines.append(f"  {connectors[k]}——{item}")
        meta_parts: list[str] = []
        for k in compiler.L3_META_KEYS:
            for item in meta.get(k, []):
                meta_parts.append(f"{k}={item}")
        if meta_parts:
            lines.append("  附契：" + "；".join(meta_parts) + "。")
        lines.append(f"终论「{cid}」。")
        return "\n".join(lines) + "\n"

    # jingshuo: concise 【标】 canon summary + full lossless 【说】 body + 【界】 meta
    head_then = (clauses.get("则") or [""])[0]
    lines = [
        f"【标】境「{cid}」〔{wall}〕｜要断：{head_then}",
        f"【说】境「{cid}」〔{wall}〕：",
    ]
    for k in compiler.L3_CLAUSE_KEYS:
        for item in clauses.get(k, []):
            lines.append(f"  {k}：{item}")
    meta_lines: list[str] = []
    for k in compiler.L3_META_KEYS:
        for item in meta.get(k, []):
            meta_lines.append(f"  {k}：{item}")
    if meta_lines:
        lines.append("【界】")
        lines.extend(meta_lines)
    return "\n".join(lines) + "\n"


def verify_all_examples() -> dict[str, Any]:
    """Verify all ``wen/classical/examples/*.wenc`` and audit all 36 laws + 20 specimens."""
    files = sorted(EXAMPLES_DIR.glob("*.wenc"))
    results: list[dict[str, Any]] = []
    all_ok = True
    for fp in files:
        r = verify_l3_claim_via_wasm(fp)
        results.append(r)
        if not r["ok"]:
            all_ok = False
    atlas = compiler.check_atlas_laws_and_specimens()
    if not atlas["ok"]:
        all_ok = False
    return {
        "ok": all_ok,
        "example_count": len(results),
        "examples": results,
        "atlas": atlas,
    }


def _format_lock_badge(locks: dict[str, Any], live_kernel: dict[str, Any] | None = None) -> str:
    parts: list[str] = []
    if live_kernel is not None:
        if live_kernel.get("available"):
            ok = live_kernel.get("all_parity_ok")
            lbl = live_kernel.get("binary_label")
            sha = live_kernel.get("binary_sha256_prefix")
            parts.append(f"{'✅' if ok else '❌'} `{lbl}` (`sha256:{sha}`)")
        else:
            parts.append("⚠️ `wen_m0` 未构建（仅 `sexpr_equal`）")
    la = locks.get("lock_a") or {}
    lav = locks.get("lock_a_verified") or {}
    lb = locks.get("lock_b") or {}
    if la.get("ran"):
        parts.append(f"Lock A `{la['name']}` (`{la['sha256_prefix']}`)")
    if lav.get("ran"):
        mark = "✅" if (lav.get("consensus") and lav.get("manifest_sha256_matched")) else "❌"
        parts.append(f"Lock A-Verified `{lav['name']}` {mark} (`{lav['sha256_prefix']}`)")
    if lb.get("ran"):
        parts.append(f"Lock B `{lb['name']}` (`{lb['sha256_prefix']}`, verdict=`{lb['verdict']}`)")
    return " · ".join(parts)


def render_style_comparison_markdown() -> str:
    """Deterministically generate ``STYLE_COMPARISON.zh.md`` across 5 real hard cases."""
    ch_a = check_channel_a_fixtures(styles=compiler.VALID_STYLES, check_live_kernel=True)
    ch_a_by_name = {entry["fixture"]: entry for entry in ch_a["fixtures"]}
    kernel_info = ch_a["live_kernel"]

    snow_res = verify_l3_claim_via_wasm(EXAMPLES_DIR / "snow_crab_concurrent_breach.wenc")
    brake_res = verify_l3_claim_via_wasm(EXAMPLES_DIR / "constitutional_brake.wenc")
    ad1_over_res = verify_l3_claim_via_wasm(EXAMPLES_DIR / "ad1_overlap_overclaim.wenc")
    ad1_allow_res = verify_l3_claim_via_wasm(EXAMPLES_DIR / "ad1_non_overlap_allow.wenc")
    tr2_res = verify_l3_claim_via_wasm(EXAMPLES_DIR / "tr2_act_law_split.wenc")

    # 5 canonical hard cases requested for side-by-side calibration
    cases: list[dict[str, Any]] = [
        {
            "num": 1,
            "name": "m2_ad1_overlap_overclaim.wenz",
            "title": "AD1 重叠放行越界（Channel A `.wenz`）",
            "channel": "A",
            "data": ch_a_by_name["m2_ad1_overlap_overclaim.wenz"],
            "wasm_cross": ad1_over_res,
            "notes": (
                "保留双语名（`代理迹态|Ad1TraceState`）、归子（`代理归|Ad1TraceState.rec`）及 `〔理〕`/`〔验〕` 壁界；"
                "注意原 `.wenz` 结构 `face_hex` 仅刻画 α-等价骨架，本身不证现实重叠域无漏——"
                "对应 L3 `ad1_overlap_overclaim.wenc` 经三锁 WASM 实判为 `OBSTRUCTED`（`CROSSED_TAINTED_WRITE`）。"
            ),
        },
        {
            "num": 2,
            "name": "m2_ad1_non_overlap_allow.wenz",
            "title": "AD1 非重叠放行收窄（Channel A `.wenz`）",
            "channel": "A",
            "data": ch_a_by_name["m2_ad1_non_overlap_allow.wenz"],
            "wasm_cross": ad1_allow_res,
            "notes": (
                "合取构造 `合立` 完整保真（3 元 telescope）；"
                "对应 L3 `ad1_non_overlap_allow.wenc` 经三锁 WASM 实判为 `GROUNDED`（`INTACT`），"
                "且 `can_certify_grounded=false`（次层桥永不代签主权定证）。"
            ),
        },
        {
            "num": 3,
            "name": "m2_tr2_split_grounding.wenz",
            "title": "TR2 行为律越界分裂（Channel A `.wenz`）",
            "channel": "A",
            "data": ch_a_by_name["m2_tr2_split_grounding.wenz"],
            "wasm_cross": tr2_res,
            "notes": (
                "与例 1 在 `wen_m0` 中共享同一 α-不变结构哈希 `b1774a82c4ba`（同型 `(s : T) (hb : P s) : P s := hb`），"
                "说明**核内结构同型不等于外部语义同真**；收窄后的 `tr2_act_law_split.wenc` 经三锁 WASM 实判为 `OPEN_LOCUS`（`INTACT`）。"
            ),
        },
        {
            "num": 4,
            "name": "snow_crab_concurrent_breach.wenc",
            "title": "雪蟹并发破护越写（Channel B L3 `.wenc`）",
            "channel": "B",
            "data": snow_res,
            "notes": (
                "含伪荐 `PREVENTING` 提案（`covert_erasure_capture`），三锁 WASM 独立忽略伪荐标、"
                "由写迹闭域与逆护掩码直推 `OBSTRUCTED`（`CROSSED_BOUNDARY_TARGET`），"
                "Lock B 回放输出具体 `refuting_paths`；`dropped_tokens=0`、`silent_guesses=0`、`wall_leaks=0`。"
            ),
        },
        {
            "num": 5,
            "name": "constitutional_brake.wenc",
            "title": "宪法刹车日落界与〔愿〕壁分离（Channel B L3 `.wenc`）",
            "channel": "B",
            "data": brake_res,
            "notes": (
                "**`DE-06` + `DE-30` + `独 ⊭` 诚实边界**：`Dao.Alignment.BrakeReview` 仅证正门槛下启刹票归零后"
                " `quorumRevoke` 永不可达、仅余日落 `tick` 解路且与无限连刹迹并存；"
                "试图将此 `〔愿〕` 条目降入 S1 `.wenz` 会触发 `WallLeakError`。三锁 WASM 仅检验动力学迹（`OPEN_LOCUS` / `INTACT`），"
                "绝不宣称定理或机判已证规范取舍。"
            ),
        },
    ]

    lines: list[str] = [
        "# 文言三体对照实测（`mojing` / `sanwen` / `jingshuo`）",
        "",
        "> 本文件由 `python3 -B -O wen/classical/verdict_bridge.py --write-style-comparison` 确定性生成。",
        "> 全部 `sexpr_equal`、内核回放与三锁 WASM 裁决均为实时计算结果（零伪造徽章、零浮动小数、零本机绝对路径）。",
        "",
        "## 总览表（5 项真实硬例）",
        "",
        "| # | 用例 | 通道 | `mojing` 字/词 | `sanwen` 字/词 | `jingshuo` 字/词 | 无损往返 | 实时内核 / WASM 裁决 |",
        "|---|---|---|---:|---:|---:|---|---|",
    ]

    for c in cases:
        if c["channel"] == "A":
            d = c["data"]
            st_m = d["styles"]["mojing"]
            st_s = d["styles"]["sanwen"]
            st_j = d["styles"]["jingshuo"]
            rt_all = all(d["styles"][s]["sexpr_equal"] for s in compiler.VALID_STYLES)
            k_all = (
                all(bool(d["styles"][s]["kernel_parity"]) for s in compiler.VALID_STYLES)
                if kernel_info["available"]
                else None
            )
            rt_badge = "✅ `sexpr_equal`" if rt_all else "❌ mismatch"
            if k_all is True:
                verdict_badge = f"✅ `wen_m0` 3/3 同核 (`{d['orig_explain']['face_hex'][:12]}`)"
            elif k_all is False:
                verdict_badge = "❌ `wen_m0` mismatch"
            else:
                verdict_badge = "⚠️ `wen_m0` 缺失"
            wc_cross = c["wasm_cross"]
            verdict_badge += f"；L3={wc_cross['derived_status']}"
            lines.append(
                f"| {c['num']} | `{c['name']}` | A (`.wenz`) "
                f"| {st_m['chars']}/{st_m['tokens']} "
                f"| {st_s['chars']}/{st_s['tokens']} "
                f"| {st_j['chars']}/{st_j['tokens']} "
                f"| {rt_badge} | {verdict_badge} |"
            )
        else:
            d = c["data"]
            ast = d["ast"]
            txts = {s: render_l3_style(ast, s) for s in compiler.VALID_STYLES}
            rt_badge = (
                "✅ AST + `WallLeakError` 隔〔愿〕"
                if d["normative_wall_separated"] and d["s1_lower_blocked_by_wall"]
                else "✅ AST 三零通过"
            )
            verdict_badge = (
                f"{'✅' if d['ok'] else '❌'} `{d['derived_status']}` / `{d['derived_airgap_cut_status']}` "
                f"(Lock A+A-V+B)"
            )
            if d["normative_wall_separated"]:
                verdict_badge += " · `〔愿〕` 分壁"
            lines.append(
                f"| {c['num']} | `{c['name']}` | B (`.wenc`) "
                f"| {len(txts['mojing'])}/{_count_surface_tokens(txts['mojing'])} "
                f"| {len(txts['sanwen'])}/{_count_surface_tokens(txts['sanwen'])} "
                f"| {len(txts['jingshuo'])}/{_count_surface_tokens(txts['jingshuo'])} "
                f"| {rt_badge} | {verdict_badge} |"
            )

    # Live lock inventory
    sample_locks = snow_res["locks"]
    lines.extend([
        "",
        "## 实跑内核与三锁 WASM 清单",
        "",
        f"- **Channel A 内核**："
        + (
            f"✅ `{kernel_info['binary_label']}`（`sha256:{kernel_info['binary_sha256_prefix']}`，`all_parity_ok={kernel_info['all_parity_ok']}`）"
            if kernel_info["available"]
            else "⚠️ 未找到预构建 `wen_m0` 二进制（未伪造回放结果）"
        ),
        f"- **Channel B Lock A**：`{sample_locks['lock_a']['name']}`（`{sample_locks['lock_a']['bytes']}` B，`sha256:{sample_locks['lock_a']['sha256_prefix']}`，`zero_imports={sample_locks['lock_a']['zero_imports']}`，`zero_floats={sample_locks['lock_a']['zero_floats']}`）",
        f"- **Channel B Lock A-Verified**：`{sample_locks['lock_a_verified']['name']}`（`{sample_locks['lock_a_verified']['bytes']}` B，`sha256:{sample_locks['lock_a_verified']['sha256_prefix']}`，`manifest_sha256_matched={sample_locks['lock_a_verified']['manifest_sha256_matched']}`，`rust_formal_refinement_proved={sample_locks['lock_a_verified']['rust_formal_refinement_proved']}`）",
        f"- **Channel B Lock B**：`{sample_locks['lock_b']['name']}`（`sha256:{sample_locks['lock_b']['sha256_prefix']}`，`Op 10` 回放，`s2_wall_enforced={sample_locks['lock_b']['s2_wall_enforced']}`）",
        "",
    ])

    # Detailed per-case side-by-side renderings
    for c in cases:
        lines.extend([
            f"## 例 {c['num']}：{c['title']}（`{c['name']}`）",
            "",
        ])
        if c["channel"] == "A":
            d = c["data"]
            wc_cross = c["wasm_cross"]
            lines.append(
                f"- **往返**：`mojing`={'✅' if d['styles']['mojing']['sexpr_equal'] else '❌'} · "
                f"`sanwen`={'✅' if d['styles']['sanwen']['sexpr_equal'] else '❌'} · "
                f"`jingshuo`={'✅' if d['styles']['jingshuo']['sexpr_equal'] else '❌'}"
            )
            if kernel_info["available"]:
                oe = d["orig_explain"]
                lines.append(
                    f"- **Live `wen_m0 explain`**：`face_hex={oe['face_hex'][:12]}` · "
                    f"`wall={oe['wall_labels']}` · `pure_li={oe['pure_li']}` · "
                    f"`stratum={oe['stratum']}` · `telescope_len={oe['telescope_len']}`"
                )
            lines.append(
                f"- **关联 L3 实判（`{wc_cross['file']}`）**：`{wc_cross['derived_status']}` / "
                f"`{wc_cross['derived_airgap_cut_status']}` · {_format_lock_badge(wc_cross['locks'])}"
            )
            lines.append(f"- **前提与量词保真注**：{c['notes']}")
            lines.append("")
            for st in compiler.VALID_STYLES:
                entry = d["styles"][st]
                lines.extend([
                    f"### {STYLE_LABELS_ZH[st]}（{entry['chars']} 字 / {entry['tokens']} 词）",
                    "```text",
                    entry["text"].rstrip("\n"),
                    "```",
                    "",
                ])
        else:
            d = c["data"]
            ast = d["ast"]
            lines.append(
                f"- **三零校验**：`dropped_tokens={d['three_zeros']['dropped_tokens']}` · "
                f"`silent_guesses={d['three_zeros']['silent_guesses']}` · "
                f"`wall_leaks={d['three_zeros']['wall_leaks']}` · wall=`〔{d['wall']}〕`"
            )
            lines.append(
                f"- **Live 三锁 WASM 裁决**：`{d['derived_status']}` / `{d['derived_airgap_cut_status']}` · "
                f"`integrity_verified={d['integrity_verified']}` · `can_certify_grounded={d['can_certify_grounded']}`"
            )
            lines.append(f"- **锁链明细**：{_format_lock_badge(d['locks'])}")
            if d["locks"]["lock_b"]["refuting_paths"]:
                lines.append(f"- **Lock B 反驳路径**：`{d['locks']['lock_b']['refuting_paths']}`")
            if d["normative_wall_separated"]:
                lines.append(
                    f"- **〔愿〕分壁保护**：`s1_lower_blocked_by_wall={d['s1_lower_blocked_by_wall']}` · "
                    f"`epistemic_status={d['epistemic_status']}`"
                )
            lines.append(f"- **前提与量词保真注**：{c['notes']}")
            lines.append("")
            for st in compiler.VALID_STYLES:
                rendered = render_l3_style(ast, st)
                lines.extend([
                    f"### {STYLE_LABELS_ZH[st]}（{len(rendered)} 字 / {_count_surface_tokens(rendered)} 词）",
                    "```text",
                    rendered.rstrip("\n"),
                    "```",
                    "",
                ])

    lines.extend([
        "## 给 Ren 的可读性校准提示（选定默认文风）",
        "",
        "三套表皮共享同一不可变 `Wen-Core AST` 与同一三锁 WASM 核，仅切换表层语体：",
        "",
        "1. **默认主视图偏好**：日常审阅更顺眼哪一套——",
        "   - 偏简洁密实、一眼扫完类型签名与壁界 → 选 **`mojing`（墨经律令体）**；",
        "   - 偏连贯好读、降低首次阅读的括号负担 → 选 **`sanwen`（浅近说理体）**；",
        "   - 偏先看结论摘要再展开完整无损细节 → 选 **`jingshuo`（经说双层体）**。",
        "2. **需微调处**：例如 `sanwen` 的 `设 ... 则 ... 证以 ...` 是否太长？`jingshuo` 的 `【标】` 行是否应隐藏双语英文后缀以进一步减噪？",
        "3. **红线确认**：`〔愿〕` 壁界（例 5 `constitutional_brake.wenc`）在三种体裁下均不得省略，且永不以机判替代人的规范取舍。",
        "",
    ])
    return "\n".join(lines)


def _cmd_main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="wen-classical-verdict-bridge",
        description="Channel A kernel parity & Channel B live Triple-WASM verdict bridge for wen/classical/",
    )
    parser.add_argument("--verify-all", action="store_true", help="Verify all examples/*.wenc + 36 laws + 20 SPEC-*")
    parser.add_argument("--channel-a", action="store_true", help="Round-trip all 4 fixtures across 3 styles + live wen_m0")
    parser.add_argument("--verify-file", type=Path, help="Verify a single L3 .wenc file via live WASM locks")
    parser.add_argument("--write-style-comparison", action="store_true", help="Deterministically write STYLE_COMPARISON.zh.md")
    parser.add_argument("--check-style-comparison", action="store_true", help="Verify committed STYLE_COMPARISON.zh.md matches fresh output")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args(argv)

    did_action = False
    exit_code = 0

    if args.channel_a:
        did_action = True
        ca = check_channel_a_fixtures()
        if args.json:
            print(json.dumps(ca, ensure_ascii=False, indent=2))
        else:
            lk = ca["live_kernel"]
            print(
                f"channel-a: {'PASS' if ca['ok'] else 'FAIL'} "
                f"sexpr_equal={ca['all_sexpr_equal']} "
                f"live_kernel={lk['binary_label'] if lk['available'] else 'missing'} "
                f"parity={lk['all_parity_ok']}"
            )
        if not ca["ok"]:
            exit_code = 1

    if args.verify_file is not None:
        did_action = True
        res = verify_l3_claim_via_wasm(args.verify_file)
        if args.json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(
                f"{res['file']}: {'PASS' if res['ok'] else 'FAIL'} "
                f"wall=〔{res['wall']}〕 status={res['derived_status']} "
                f"airgap={res['derived_airgap_cut_status']} "
                f"integrity={res['integrity_verified']}"
            )
        if not res["ok"]:
            exit_code = 1

    if args.verify_all:
        did_action = True
        res = verify_all_examples()
        if args.json:
            # Omit bulky ASTs in summary JSON
            summary = {
                "ok": res["ok"],
                "example_count": res["example_count"],
                "atlas": res["atlas"],
                "examples": [
                    {k: v for k, v in ex.items() if k != "ast"}
                    for ex in res["examples"]
                ],
            }
            print(json.dumps(summary, ensure_ascii=False, indent=2))
        else:
            for ex in res["examples"]:
                print(
                    f"[{'PASS' if ex['ok'] else 'FAIL'}] {ex['file']} "
                    f"wall=〔{ex['wall']}〕 status={ex['derived_status']} "
                    f"airgap={ex['derived_airgap_cut_status']} "
                    f"lockA={ex['locks']['lock_a']['ran']} "
                    f"lockAV={ex['locks']['lock_a_verified']['consensus']} "
                    f"lockB={ex['locks']['lock_b']['verdict']}"
                )
            at = res["atlas"]
            print(
                f"atlas: {'PASS' if at['ok'] else 'FAIL'} "
                f"laws={at['laws']['passed']}/{at['laws']['total']} "
                f"specimens={at['specimens']['passed']}/{at['specimens']['total']} "
                f"dropped_tokens={at['dropped_tokens']} silent_guesses={at['silent_guesses']}"
            )
        if not res["ok"]:
            exit_code = 1

    if args.write_style_comparison:
        did_action = True
        md = render_style_comparison_markdown()
        STYLE_COMPARISON_PATH.write_text(md, encoding="utf-8")
        print(f"wrote {STYLE_COMPARISON_PATH.relative_to(REPO_ROOT)} ({len(md)} chars)")

    if args.check_style_comparison:
        did_action = True
        fresh = render_style_comparison_markdown()
        committed = STYLE_COMPARISON_PATH.read_text(encoding="utf-8") if STYLE_COMPARISON_PATH.is_file() else ""
        if fresh == committed:
            print("style-comparison: PASS (byte-for-byte deterministic match)")
        else:
            print("style-comparison: FAIL (drift detected; rerun --write-style-comparison)")
            exit_code = 1

    if not did_action:
        parser.print_help()
        return 2
    return exit_code


if __name__ == "__main__":
    raise SystemExit(_cmd_main())
