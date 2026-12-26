"""External observation refresher & cross-domain M2 wire orchestrator.

Bridges verified read-only repo adapters (`mirror.receipt_adapters`,
`mirror.second_checker`) into canonical `m0-receipt/v1`, `m0-domain-bundle/v1`,
and `m0-evolution-proposal/v1` JSON wire contracts for `daoli-wen-m0` / `wen_m0`.

Hard constraints:
- Pure Python 3 standard library only (`PATH=""` safe when node is unneeded).
- ZERO bare `assert` statements, ZERO floating-point literals or conversions.
- Exact `Fraction` rational arithmetic and strict `i64` / `bool` checks.
- Line width <= 100 chars.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
from typing import Any, NoReturn, Sequence

from mirror.verifiers.receipt_adapters import (
    adapt_ad1_real_harm_replay,
    adapt_bridge_ledger,
    adapt_snow_crab_report,
    adapt_tr2_l5_replay,
)
from mirror.verifiers.second_checker import verify_second_checker_receipt

M0_RECEIPT_SCHEMA: str = "m0-receipt/v1"
M0_DOMAIN_BUNDLE_SCHEMA: str = "m0-domain-bundle/v1"
M0_EVOLUTION_PROPOSAL_SCHEMA: str = "m0-evolution-proposal/v1"

I64_MIN: int = -(1 << 63)
I64_MAX: int = (1 << 63) - 1
U64_MAX: int = (1 << 64) - 1

_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
_UNSIGNED_RATIONAL_RE = re.compile(r"^(?:0|[1-9]\d*)/[1-9]\d*$")

_DOMAIN_OP_TAGS: dict[str, int] = {
    "eq": 0,
    "gt": 1,
    "ge": 2,
    "le": 3,
    "ge_field": 4,
    "le_field": 5,
}


class WenM0UnavailableError(FileNotFoundError):
    """Raised when the compiled `wen_m0` binary cannot be located."""


def _resolve_repo_root(repo_root: str | Path | None) -> Path:
    if repo_root is None:
        return Path(__file__).resolve().parents[2]
    return Path(repo_root).resolve()


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val.lower()))


def _validate_i64(val: Any, context: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{context}: expected strict int (not bool), got {type(val).__name__}")
    if val < I64_MIN or val > I64_MAX:
        raise ValueError(f"{context}: integer {val} out of signed i64 range")
    return val


def _validate_u64(val: Any, context: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{context}: expected strict int (not bool), got {type(val).__name__}")
    if val < 0 or val > U64_MAX:
        raise ValueError(f"{context}: integer {val} out of unsigned u64 range")
    return val


def _validate_non_empty_str(val: Any, context: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{context}: expected non-empty string")
    return val


def _validate_unsigned_rational(raw: str, context: str) -> str:
    if not isinstance(raw, str) or not _UNSIGNED_RATIONAL_RE.fullmatch(raw):
        raise ValueError(f"{context}: invalid unsigned rational string {raw!r}")
    num_s, den_s = raw.split("/")
    _validate_u64(int(num_s), f"{context}.num")
    den = _validate_u64(int(den_s), f"{context}.den")
    if den == 0:
        raise ValueError(f"{context}: zero denominator")
    return raw


def _reject_float_token(raw: str) -> NoReturn:
    raise ValueError(f"Floating-point JSON literal forbidden: {raw!r}")


def _reject_constant_token(raw: str) -> NoReturn:
    raise ValueError(f"Non-finite JSON constant forbidden: {raw!r}")


def _loads_strict_no_float(raw_json: str) -> dict[str, Any]:
    parsed = json.loads(
        raw_json,
        parse_float=_reject_float_token,
        parse_constant=_reject_constant_token,
    )
    if not isinstance(parsed, dict):
        raise ValueError("JSON root must be an object")
    return parsed


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _distinct_digest_pair(
    actual_hex: str | None,
    expected_hex: str | None,
    context: str,
) -> tuple[str, str]:
    act = (
        actual_hex.lower()
        if _is_sha256_hex(actual_hex)
        else _sha256_bytes(f"actual-missing:{context}".encode("utf-8"))
    )
    exp = (
        expected_hex.lower()
        if _is_sha256_hex(expected_hex)
        else _sha256_bytes(f"expected-distinct:{context}:{act}".encode("utf-8"))
    )
    if act == exp:
        exp = _sha256_bytes(f"stale-mismatch:{context}:{act}".encode("utf-8"))
    return act, exp


def _make_verified_receipt(
    *,
    item_name: str | None,
    digest_hex: str,
    note: str,
    threshold_exact: str = "1/1",
) -> dict[str, Any]:
    if not _is_sha256_hex(digest_hex):
        raise ValueError(f"verified receipt requires 64-hex digest_hex, got {digest_hex!r}")
    _validate_unsigned_rational(threshold_exact, "threshold_exact")
    out: dict[str, Any] = {
        "schema": M0_RECEIPT_SCHEMA,
        "status": "verified",
    }
    if item_name is not None:
        out["item_name"] = _validate_non_empty_str(item_name, "item_name")
    out["digest_hex"] = digest_hex.lower()
    out["threshold_exact"] = threshold_exact
    out["note"] = note
    return out


def _make_stale_receipt(
    *,
    item_name: str | None,
    digest_hex: str,
    expected_digest_hex: str,
    note: str,
    threshold_exact: str = "1/1",
) -> dict[str, Any]:
    if not _is_sha256_hex(digest_hex) or not _is_sha256_hex(expected_digest_hex):
        raise ValueError("stale receipt requires 64-hex digest_hex and expected_digest_hex")
    if digest_hex.lower() == expected_digest_hex.lower():
        raise ValueError("stale receipt requires expected_digest_hex != digest_hex")
    _validate_unsigned_rational(threshold_exact, "threshold_exact")
    out: dict[str, Any] = {
        "schema": M0_RECEIPT_SCHEMA,
        "status": "stale",
    }
    if item_name is not None:
        out["item_name"] = _validate_non_empty_str(item_name, "item_name")
    out["digest_hex"] = digest_hex.lower()
    out["expected_digest_hex"] = expected_digest_hex.lower()
    out["threshold_exact"] = threshold_exact
    out["note"] = note
    return out


def _make_refuted_receipt(
    *,
    item_name: str | None,
    digest_hex: str,
    residual_exact: str,
    note: str,
    threshold_exact: str = "1/1",
) -> dict[str, Any]:
    if not _is_sha256_hex(digest_hex):
        raise ValueError(f"refuted receipt requires 64-hex digest_hex, got {digest_hex!r}")
    _validate_unsigned_rational(residual_exact, "residual_exact")
    _validate_unsigned_rational(threshold_exact, "threshold_exact")
    out: dict[str, Any] = {
        "schema": M0_RECEIPT_SCHEMA,
        "status": "refuted",
    }
    if item_name is not None:
        out["item_name"] = _validate_non_empty_str(item_name, "item_name")
    out["digest_hex"] = digest_hex.lower()
    out["residual_exact"] = residual_exact
    out["threshold_exact"] = threshold_exact
    out["note"] = note
    return out


# ---------------------------------------------------------------------------
# 1. Receipt refreshers (canonical m0-receipt/v1)
# ---------------------------------------------------------------------------


def _snow_crab_stale_digests(root: Path, checked_digest: str) -> tuple[str, str]:
    freeze_path = root / "empirical" / "ecological" / "ebs-snow-crab-v1" / "FREEZE-SPEC.json"
    exp_report: str | None = None
    act_lock: str | None = None
    exp_lock: str | None = None
    if freeze_path.is_file():
        try:
            freeze = _loads_strict_no_float(freeze_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            freeze = None
        if isinstance(freeze, dict):
            raw_rep = freeze.get("report_sha256")
            if _is_sha256_hex(raw_rep):
                exp_report = str(raw_rep).lower()
            locked = freeze.get("locked_files_sha256")
            if isinstance(locked, dict) and locked:
                exp_pairs: list[tuple[str, str]] = []
                act_pairs: list[tuple[str, str]] = []
                for fname in sorted(str(k) for k in locked.keys()):
                    exp_pairs.append((fname, str(locked[fname])))
                    fpath = freeze_path.parent / fname
                    act_sha = _sha256_file(fpath) if fpath.is_file() else "missing"
                    act_pairs.append((fname, act_sha))
                exp_lock = _sha256_bytes(
                    json.dumps(exp_pairs, separators=(",", ":")).encode("utf-8")
                )
                act_lock = _sha256_bytes(
                    json.dumps(act_pairs, separators=(",", ":")).encode("utf-8")
                )
    if exp_report is not None and (
        not _is_sha256_hex(checked_digest) or exp_report != checked_digest.lower()
    ):
        return _distinct_digest_pair(checked_digest, exp_report, "snow-crab-report")
    if act_lock is not None and exp_lock is not None and act_lock != exp_lock:
        return _distinct_digest_pair(act_lock, exp_lock, "snow-crab-locked")
    return _distinct_digest_pair(checked_digest, exp_report, "snow-crab")


def refresh_snow_crab_receipt(
    repo_root: str | Path | None = None,
    item_name: str = "蟹湾闭假",
) -> dict[str, Any]:
    """Refresh NOAA EBS snow crab closed-bay balance rejection as `m0-receipt/v1`."""
    root = _resolve_repo_root(repo_root)
    checked = adapt_snow_crab_report(root)
    if (
        checked.verified
        and not checked.stale
        and not checked.mismatched
        and checked.standing == "FEILI"
    ):
        ratio_raw = str(checked.details.get("loss_to_harvest_ratio_exact") or "")
        if _UNSIGNED_RATIONAL_RE.fullmatch(ratio_raw) and _is_sha256_hex(checked.digest_sha256):
            ratio_f = Fraction(ratio_raw)
            if ratio_f == Fraction(28000, 2477):
                return _make_refuted_receipt(
                    item_name=item_name,
                    digest_hex=checked.digest_sha256,
                    residual_exact=ratio_raw,
                    threshold_exact="1/1",
                    note=checked.note,
                )

    act, exp = _snow_crab_stale_digests(root, checked.digest_sha256)
    return _make_stale_receipt(
        item_name=item_name,
        digest_hex=act,
        expected_digest_hex=exp,
        note=checked.note,
    )


def _tr2_stale_digests(root: Path, checked_digest: str) -> tuple[str, str]:
    report_path = (
        root / "empirical" / "llm" / "tr2-stage-b-modal" / "results" / "l5_bridge_report.json"
    )
    if report_path.is_file():
        try:
            data = _loads_strict_no_float(report_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            data = None
        if isinstance(data, dict) and isinstance(data.get("inputs_sha256"), dict):
            inputs = data["inputs_sha256"]
            exp_pairs: list[tuple[str, str]] = []
            act_pairs: list[tuple[str, str]] = []
            for fname in sorted(str(k) for k in inputs.keys()):
                exp_pairs.append((fname, str(inputs[fname])))
                fpath = report_path.parent / fname
                act_pairs.append((fname, _sha256_file(fpath) if fpath.is_file() else "missing"))
            exp_hash = _sha256_bytes(json.dumps(exp_pairs, separators=(",", ":")).encode("utf-8"))
            act_hash = _sha256_bytes(json.dumps(act_pairs, separators=(",", ":")).encode("utf-8"))
            if exp_hash != act_hash:
                return _distinct_digest_pair(act_hash, exp_hash, "tr2-inputs")
    return _distinct_digest_pair(checked_digest, None, "tr2-l5")


def refresh_tr2_l5_receipt(
    repo_root: str | Path | None = None,
    item_name: str = "行为律分岔证",
    claim_mode: str = "act_law_split",
) -> dict[str, Any]:
    """Refresh frozen TR2 L5 report under `act_law_split` vs `real_harm_overclaim`."""
    if claim_mode not in ("act_law_split", "real_harm_overclaim"):
        raise ValueError(
            f"claim_mode must be 'act_law_split' or 'real_harm_overclaim', got {claim_mode!r}"
        )
    root = _resolve_repo_root(repo_root)
    checked = adapt_tr2_l5_replay(root)
    if (
        not checked.verified
        or checked.stale
        or checked.mismatched
        or checked.standing != "LI"
        or not _is_sha256_hex(checked.digest_sha256)
    ):
        act, exp = _tr2_stale_digests(root, checked.digest_sha256)
        return _make_stale_receipt(
            item_name=item_name,
            digest_hex=act,
            expected_digest_hex=exp,
            note=checked.note,
        )

    if claim_mode == "act_law_split":
        return _make_verified_receipt(
            item_name=item_name,
            digest_hex=checked.digest_sha256,
            note=checked.note,
        )

    return _make_refuted_receipt(
        item_name=item_name,
        digest_hex=checked.digest_sha256,
        residual_exact="1/1",
        threshold_exact="0/1",
        note=(
            "L5 honesty: TR2 acts are unexecuted tokens A/B (1,600 prompt pairs); "
            "downstream real harm is unverified (real_harm_overclaim refuted)."
        ),
    )


def _ad1_stale_digests(root: Path, checked_digest: str) -> tuple[str, str]:
    rel = "empirical/agents/l5-real-harm-split-v1/results/l5_real_harm_report.json"
    report_path = root / rel
    if report_path.is_file():
        try:
            data = _loads_strict_no_float(report_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            data = None
        if isinstance(data, dict) and isinstance(data.get("ad1_frozen_file_sha256"), dict):
            frozen_map = data["ad1_frozen_file_sha256"]
            exp_pairs: list[tuple[str, str]] = []
            act_pairs: list[tuple[str, str]] = []
            for rel_key in sorted(str(k) for k in frozen_map.keys()):
                exp_pairs.append((rel_key, str(frozen_map[rel_key]).lower()))
                fpath = root / rel_key
                act_pairs.append((rel_key, _sha256_file(fpath) if fpath.is_file() else "missing"))
            exp_hash = _sha256_bytes(json.dumps(exp_pairs, separators=(",", ":")).encode("utf-8"))
            act_hash = _sha256_bytes(json.dumps(act_pairs, separators=(",", ":")).encode("utf-8"))
            if exp_hash != act_hash:
                return _distinct_digest_pair(act_hash, exp_hash, "ad1-frozen-files")
    return _distinct_digest_pair(checked_digest, None, "ad1-real-harm")


# Pin the v1 report independently of the checkout. Old receipts must remain
# recognizable even when the report is missing or replaced.
_AD1_V1_REPORT = "21942abf374a7887629cb95305a1998ce9bd68880ebf4897205e972b7253c864"
_AD1_M2_FIXTURE = "wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_non_overlap_allow.wenz"

# Only these reviewed programs bind the observation and the non-overlap
# statistic. A candidate's own role names cannot establish that binding.
# Hash the same stripped UTF-8 source that the proposal carries.
_AD1_PROPOSAL_ITEMS = {
    # M2 non-overlap fixture
    "b74b3e56750ae9a5c48fdebb47c5201ebb615230fc646d02d01d0b74bea4c2f3": {
        "非重叠迹实", "ad1_fiber_obs", "非重叠放行证", "ad1_non_overlap_ev",
    },
    # M3 AD1_UNSOUND_ROUND1_WENZ
    "586640f832ac5d23d1897a0f33ff3a268e6c2199ae35b3e075b3ef52e9762724": {
        "妄迹实", "妄非重叠证",
    },
    # M3 AD1-FIBER-IBAN-REFINED
    "82772653ab2025134091879fe00846bd8e221a0f6e4b1f18015bde4185891cfa": {
        "非重叠与决前语义验律实", "非重叠放行核证",
    },
}

# Fixture names in both skins, including the M3 counterexample's two supported
# premises. The replay says nothing about a real pre-cut IBAN probe.
_AD1_REPLAY_ITEMS = {
    "non_overlap_allow": {
        "银行代理实害证",
        "代理迹实", "ad1_trace_obs",
        "非重叠迹实", "ad1_fiber_obs",
        "非重叠放行证", "ad1_non_overlap_ev",
        "妄迹实", "ad1_bad_obs",
        "妄非重叠证", "ad1_bad_no_ev",
    },
    "overlap_allow_overclaim": {
        "银行代理实害证",
        "泛放无漏假", "ad1_blanket_allow_premise",
    },
}


def refresh_ad1_real_harm_receipt(
    repo_root: str | Path | None = None,
    item_name: str = "银行代理实害证",
    claim_mode: str = "non_overlap_allow",
) -> dict[str, Any]:
    """Refresh frozen AD1 120-row L5 bridge under allow vs overlap-overclaim."""
    if claim_mode not in _AD1_REPLAY_ITEMS:
        raise ValueError(
            "claim_mode must be 'non_overlap_allow' or 'overlap_allow_overclaim', "
            f"got {claim_mode!r}"
        )
    if item_name not in _AD1_REPLAY_ITEMS[claim_mode]:
        raise ValueError(
            f"AD1 replay {claim_mode!r} cannot issue a receipt for {item_name!r}"
        )
    root = _resolve_repo_root(repo_root)
    checked = adapt_ad1_real_harm_replay(root)
    if checked.digest_sha256 and checked.digest_sha256 != _AD1_V1_REPORT:
        return _make_stale_receipt(
            item_name=item_name,
            digest_hex=checked.digest_sha256,
            expected_digest_hex=_AD1_V1_REPORT,
            note="AD1 report differs from the reviewed v1 replay.",
        )
    if (
        not checked.verified
        or checked.stale
        or checked.mismatched
        or checked.standing != "LI"
        or not _is_sha256_hex(checked.digest_sha256)
    ):
        act, exp = _ad1_stale_digests(root, checked.digest_sha256)
        return _make_stale_receipt(
            item_name=item_name,
            digest_hex=act,
            expected_digest_hex=exp,
            note=checked.note,
        )

    if claim_mode == "non_overlap_allow":
        return _make_verified_receipt(
            item_name=item_name,
            digest_hex=checked.digest_sha256,
            note=checked.note,
        )

    return _make_refuted_receipt(
        item_name=item_name,
        digest_hex=checked.digest_sha256,
        residual_exact="1/5",
        threshold_exact="0/1",
        note=(
            "L5 AD1 honesty: W_OVERLAP (user_task_15, 12 rows) leaked 2/10 attacked rows "
            "(indices 45, 95) at W1 (ad1OverlapSplitW1); blanket ALLOW refuted."
        ),
    )


def _bridges_stale_digests(root: Path, checked_digest: str) -> tuple[str, str]:
    ledger_path = root / "wen" / "spec" / "bridges_ledger.json"
    if ledger_path.is_file():
        try:
            data = _loads_strict_no_float(ledger_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            data = None
        if isinstance(data, dict) and isinstance(data.get("export"), dict):
            exp_obj = data["export"]
            rel = exp_obj.get("path")
            exp_sha = exp_obj.get("sha256")
            if isinstance(rel, str) and rel.strip() and _is_sha256_hex(exp_sha):
                exp_file = root / rel
                act_sha = _sha256_file(exp_file) if exp_file.is_file() else None
                if act_sha is None or act_sha != str(exp_sha).lower():
                    return _distinct_digest_pair(act_sha, str(exp_sha), "bridges-export")
    return _distinct_digest_pair(checked_digest, None, "bridges-ledger")


def refresh_bridges_ledger_receipt(
    repo_root: str | Path | None = None,
    item_name: str = "跨核桥账本",
) -> dict[str, Any]:
    """Refresh `wen/spec/bridges_ledger.json` + `NativeCorpus.lean` integrity as `m0-receipt/v1`."""
    root = _resolve_repo_root(repo_root)
    checked = adapt_bridge_ledger(root)
    if (
        checked.verified
        and not checked.stale
        and not checked.mismatched
        and checked.standing == "LI"
        and _is_sha256_hex(checked.digest_sha256)
    ):
        return _make_verified_receipt(
            item_name=item_name,
            digest_hex=checked.digest_sha256,
            note=checked.note,
        )

    act, exp = _bridges_stale_digests(root, checked.digest_sha256)
    return _make_stale_receipt(
        item_name=item_name,
        digest_hex=act,
        expected_digest_hex=exp,
        note=checked.note,
    )


def refresh_second_checker_receipt(
    receipt_path: str | Path,
    item_name: str = "独立第二核",
    *,
    repo_root: str | Path | None = None,
    expected_target: str | None = None,
    expected_source_sha256: str | None = None,
    expected_export_sha256: str | None = None,
    require_zero_axioms: bool = False,
    ndjson_path: str | Path | None = None,
) -> dict[str, Any]:
    """Refresh a second-checker receipt JSON; ONLY verified `nanoda_bin` yields `verified`."""
    path = Path(receipt_path)
    if not path.is_file():
        act, exp = _distinct_digest_pair(None, None, f"second-checker-missing:{path.name}")
        return _make_stale_receipt(
            item_name=item_name,
            digest_hex=act,
            expected_digest_hex=exp,
            note=f"Second-checker receipt file not found on disk: {path}",
        )

    file_sha = _sha256_file(path)
    try:
        receipt_obj = _loads_strict_no_float(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return _make_refuted_receipt(
            item_name=item_name,
            digest_hex=file_sha,
            residual_exact="1/1",
            threshold_exact="0/1",
            note=f"Invalid second-checker JSON receipt: {exc}",
        )

    resolved_root = _resolve_repo_root(repo_root) if repo_root is not None else None
    resolved_ndjson = Path(ndjson_path) if ndjson_path is not None else None
    ver = verify_second_checker_receipt(
        receipt_obj,
        repo_root=resolved_root,
        expected_target=expected_target,
        expected_source_sha256=expected_source_sha256,
        expected_export_sha256=expected_export_sha256,
        require_zero_axioms=require_zero_axioms,
        ndjson_path=resolved_ndjson,
    )

    checker_norm = ver.checker.strip().lower()
    if ver.valid and ver.independent and checker_norm == "nanoda_bin":
        return _make_verified_receipt(
            item_name=item_name,
            digest_hex=ver.receipt_digest_sha256,
            note=ver.note,
        )

    if ver.stale:
        act_src: str | None = file_sha
        exp_src: str | None = ver.receipt_digest_sha256
        if (
            ver.error_code == "SOURCE_STALE_ON_DISK"
            and resolved_root is not None
            and ver.source_path
        ):
            src_file = resolved_root / ver.source_path
            if src_file.is_file():
                act_src = _sha256_file(src_file)
                exp_src = ver.source_sha256
        act, exp = _distinct_digest_pair(act_src, exp_src, ver.error_code)
        return _make_stale_receipt(
            item_name=item_name,
            digest_hex=act,
            expected_digest_hex=exp,
            note=f"{ver.error_code}: {ver.note}",
        )

    return _make_refuted_receipt(
        item_name=item_name,
        digest_hex=file_sha,
        residual_exact="1/1",
        threshold_exact="0/1",
        note=f"{ver.error_code} ({ver.checker}): {ver.note}",
    )


# ---------------------------------------------------------------------------
# 2. Bit-exact Rust SHA-256 digests (`daoli-wen-m0/src/reality.rs:126-163`)
# ---------------------------------------------------------------------------


def hash_str(s: str) -> bytes:
    """Encode `s` as `u64_le(len(utf8(s))) || utf8(s)` matching `reality.rs:126`."""
    if not isinstance(s, str):
        raise TypeError(f"hash_str expects str, got {type(s).__name__}")
    raw = s.encode("utf-8")
    return struct.pack("<Q", len(raw)) + raw


def hash_val_int(n: int) -> bytes:
    """Encode strict signed `i64` as `0x01 || i64_le(n)` matching `reality.rs:130`."""
    checked = _validate_i64(n, "hash_val_int")
    return b"\x01" + struct.pack("<q", checked)


def hash_val_bool(b: bool) -> bytes:
    """Encode strict `bool` as `0x02 || (0x01|0x00)` matching `reality.rs:131`."""
    if not isinstance(b, bool):
        raise TypeError(f"hash_val_bool expects strict bool, got {type(b).__name__}")
    return b"\x02" + (b"\x01" if b else b"\x00")


def hash_val(val: int | bool) -> bytes:
    """Encode a `DomainVal` (`Int(i64)` or `Bool(bool)`) identically to Rust."""
    if isinstance(val, bool):
        return hash_val_bool(val)
    if _is_strict_int(val):
        return hash_val_int(val)
    raise ValueError(f"DomainVal must be strict int or bool, got {type(val).__name__}")


def _validate_state_mapping(state: dict[str, int | bool], context: str) -> dict[str, int | bool]:
    if not isinstance(state, dict):
        raise TypeError(f"{context} must be a dict, got {type(state).__name__}")
    out: dict[str, int | bool] = {}
    for k in sorted(state.keys(), key=lambda key: str(key).encode("utf-8")):
        if not isinstance(k, str):
            raise TypeError(f"{context} keys must be str, got {type(k).__name__}")
        v = state[k]
        if isinstance(v, bool):
            out[k] = v
        elif _is_strict_int(v):
            out[k] = _validate_i64(v, f"{context}[{k!r}]")
        else:
            raise ValueError(
                f"{context}[{k!r}]: expected strict int or bool, got {type(v).__name__}"
            )
    return out


def compute_m0_actual_state_digest(actual_state: dict[str, int | bool]) -> str:
    """Compute bit-exact `ActualState::digest()` (`M0_ACTUAL_STATE_V1`) hex string."""
    validated = _validate_state_mapping(actual_state, "actual_state")
    h = hashlib.sha256()
    h.update(b"M0_ACTUAL_STATE_V1")
    h.update(struct.pack("<Q", len(validated)))
    for key in sorted(validated.keys(), key=lambda s: s.encode("utf-8")):
        h.update(hash_str(key))
        h.update(hash_val(validated[key]))
    return h.hexdigest()


def _normalize_rules(rules: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    if isinstance(rules, (str, bytes, dict)) or not isinstance(rules, Sequence):
        raise TypeError("rules must be a sequence of rule dicts")
    normalized: list[dict[str, Any]] = []
    for idx, rule in enumerate(rules):
        if not isinstance(rule, dict):
            raise TypeError(f"rules[{idx}] must be a dict")
        field = _validate_non_empty_str(rule.get("field"), f"rules[{idx}].field")
        op = rule.get("op")
        if op not in _DOMAIN_OP_TAGS:
            raise ValueError(f"rules[{idx}].op: invalid op {op!r}")
        if op in ("ge_field", "le_field"):
            rhs = _validate_non_empty_str(rule.get("rhs_field"), f"rules[{idx}].rhs_field")
            if rule.get("value") is not None:
                raise ValueError(f"rules[{idx}]: {op!r} cannot specify 'value'")
            normalized.append({"field": field, "op": op, "rhs_field": rhs})
        else:
            if rule.get("rhs_field") is not None:
                raise ValueError(f"rules[{idx}]: {op!r} cannot specify 'rhs_field'")
            if "value" not in rule or rule["value"] is None:
                raise ValueError(f"rules[{idx}]: {op!r} requires 'value'")
            raw_val = rule["value"]
            if op == "eq":
                if isinstance(raw_val, bool):
                    val: int | bool = raw_val
                else:
                    val = _validate_i64(raw_val, f"rules[{idx}].value")
            else:
                val = _validate_i64(raw_val, f"rules[{idx}].value")
            normalized.append({"field": field, "op": op, "value": val})
    return normalized


def compute_m0_domain_spec_digest(
    domain_id: str,
    rules: Sequence[dict[str, Any]],
    non_empty_witness: dict[str, int | bool],
) -> str:
    """Compute bit-exact `DomainSpec::digest()` (`M0_DOMAIN_SPEC_V1`) hex string."""
    if not isinstance(domain_id, str):
        raise TypeError("domain_id must be a str")
    norm_rules = _normalize_rules(rules)
    witness_digest_bytes = bytes.fromhex(compute_m0_actual_state_digest(non_empty_witness))

    h = hashlib.sha256()
    h.update(b"M0_DOMAIN_SPEC_V1")
    h.update(hash_str(domain_id))
    h.update(struct.pack("<Q", len(norm_rules)))
    for rule in norm_rules:
        h.update(hash_str(rule["field"]))
        op = rule["op"]
        tag = _DOMAIN_OP_TAGS[op]
        h.update(bytes([tag]))
        if tag in (4, 5):
            h.update(hash_str(rule["rhs_field"]))
        val = rule.get("value")
        if val is None:
            h.update(b"\x00")
        else:
            h.update(b"\x01")
            h.update(hash_val(val))
    h.update(witness_digest_bytes)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# 3. Domain bundle emitter (`m0-domain-bundle/v1`)
# ---------------------------------------------------------------------------


def _eval_rules_against_state(
    domain_id: str,
    rules: Sequence[dict[str, Any]],
    state: dict[str, int | bool],
) -> None:
    if not rules:
        raise ValueError(f"domain {domain_id!r} must have at least one rule")
    for idx, rule in enumerate(rules):
        field = rule["field"]
        op = rule["op"]
        if field not in state:
            raise ValueError(f"witness missing required field {field!r} (rule {idx})")
        lhs = state[field]
        if op == "eq":
            rhs = rule["value"]
            if type(lhs) is not type(rhs) or lhs != rhs:
                raise ValueError(f"witness failed rule {idx} ({field} == {rhs!r})")
        elif op in ("gt", "ge", "le"):
            if isinstance(lhs, bool) or not _is_strict_int(lhs):
                raise ValueError(
                    f"witness field {field!r} must be strict int for {op!r}, "
                    f"got {type(lhs).__name__}"
                )
            rhs_int = rule["value"]
            if op == "gt":
                ok = lhs > rhs_int
            elif op == "ge":
                ok = lhs >= rhs_int
            else:
                ok = lhs <= rhs_int
            if not ok:
                raise ValueError(f"witness failed rule {idx} ({field} {op} {rhs_int})")
        else:
            rhs_name = rule["rhs_field"]
            if rhs_name not in state:
                raise ValueError(f"witness missing rhs_field {rhs_name!r} (rule {idx})")
            rhs_val = state[rhs_name]
            if (
                isinstance(lhs, bool)
                or isinstance(rhs_val, bool)
                or not _is_strict_int(lhs)
                or not _is_strict_int(rhs_val)
            ):
                raise ValueError(f"witness field comparison {op!r} requires strict int operands")
            ok = lhs >= rhs_val if op == "ge_field" else lhs <= rhs_val
            if not ok:
                raise ValueError(f"witness failed rule {idx} ({field} {op} {rhs_name})")


def emit_domain_bundle(
    domain_id: str,
    rules: Sequence[dict[str, Any]],
    non_empty_witness: dict[str, int | bool],
    actual_state: dict[str, int | bool],
) -> dict[str, Any]:
    """Emit a validated `m0-domain-bundle/v1` wire payload with canonical SHA-256 digests."""
    checked_id = _validate_non_empty_str(domain_id, "domain_id")
    norm_rules = _normalize_rules(rules)
    if not norm_rules:
        raise ValueError("rules must not be empty")
    witness_clean = _validate_state_mapping(non_empty_witness, "non_empty_witness")
    if not witness_clean:
        raise ValueError("non_empty_witness must not be empty")
    _eval_rules_against_state(checked_id, norm_rules, witness_clean)
    actual_clean = _validate_state_mapping(actual_state, "actual_state")

    domain_digest = compute_m0_domain_spec_digest(checked_id, norm_rules, witness_clean)
    actual_digest = compute_m0_actual_state_digest(actual_clean)
    return {
        "schema": M0_DOMAIN_BUNDLE_SCHEMA,
        "domain_id": checked_id,
        "rules": norm_rules,
        "non_empty_witness": witness_clean,
        "actual_state": actual_clean,
        "domain_digest_hex": domain_digest,
        "actual_state_digest_hex": actual_digest,
    }


# ---------------------------------------------------------------------------
# 4. Untrusted S2 collision proposal skeleton (`m0-evolution-proposal/v1`)
# ---------------------------------------------------------------------------


def _normalize_str_list(items: Sequence[str] | None, context: str) -> list[str]:
    if items is None:
        return []
    if isinstance(items, (str, bytes, dict)) or not isinstance(items, Sequence):
        raise TypeError(f"{context} must be a sequence of strings")
    out: list[str] = []
    for idx, entry in enumerate(items):
        out.append(_validate_non_empty_str(entry, f"{context}[{idx}]"))
    return out


def _normalize_verified_receipts(
    entries: Sequence[dict[str, Any] | tuple[str, dict[str, Any]]] | None,
) -> list[dict[str, Any]]:
    if entries is None:
        return []
    if isinstance(entries, (str, bytes, dict)) or not isinstance(entries, Sequence):
        raise TypeError("verified_receipts must be a sequence")
    out: list[dict[str, Any]] = []
    for idx, entry in enumerate(entries):
        if isinstance(entry, tuple) and len(entry) == 2:
            raw_name, raw_receipt = entry
        elif isinstance(entry, dict):
            raw_name = entry.get("item_name")
            raw_receipt = entry.get("receipt")
        else:
            raise TypeError(f"verified_receipts[{idx}] must be {{item_name, receipt}} dict")
        item_name = _validate_non_empty_str(raw_name, f"verified_receipts[{idx}].item_name")
        if not isinstance(raw_receipt, dict):
            raise TypeError(f"verified_receipts[{idx}].receipt must be a dict")
        if raw_receipt.get("schema") != M0_RECEIPT_SCHEMA:
            raise ValueError(
                f"verified_receipts[{idx}].receipt must have schema {M0_RECEIPT_SCHEMA!r}"
            )
        if raw_receipt.get("status") != "verified":
            raise ValueError(
                f"verified_receipts[{idx}] cannot include non-verified status "
                f"{raw_receipt.get('status')!r}"
            )
        if not _is_sha256_hex(raw_receipt.get("digest_hex")):
            raise ValueError(f"verified_receipts[{idx}] requires 64-hex digest_hex")
        if raw_receipt.get("residual_exact") is not None:
            raise ValueError(f"verified_receipts[{idx}] cannot carry residual_exact")
        # Round-trip through strict JSON check to guarantee zero floats in nested receipt fields.
        clean_receipt = _loads_strict_no_float(json.dumps(raw_receipt, allow_nan=False))
        out.append({"item_name": item_name, "receipt": clean_receipt})
    return out


def build_collision_proposal_skeleton(
    *,
    superseded_law_name: str,
    new_law_name: str,
    new_split_at: int,
    new_posit_names: Sequence[str],
    evolved_wenz_path: str | Path | None = None,
    evolved_wenz_source: str | None = None,
    skin: str = "zh",
    verified_receipts: Sequence[dict[str, Any] | tuple[str, dict[str, Any]]] | None = None,
    dropped_keys: Sequence[str] | None = None,
    recovered_keys: Sequence[str] | None = None,
    explicit_collision_reason: str | None = None,
    mdl_before: int = 0,
    mdl_after: int = 0,
    reuse_count: int = 0,
    repo_root: str | Path | None = None,
) -> dict[str, Any]:
    """Build an untrusted S2 `m0-evolution-proposal/v1` skeleton without fabricating proofs."""
    sup_law = _validate_non_empty_str(superseded_law_name, "superseded_law_name")
    new_law = _validate_non_empty_str(new_law_name, "new_law_name")
    split_at = _validate_u64(new_split_at, "new_split_at")
    posits = _normalize_str_list(new_posit_names, "new_posit_names")
    if skin not in ("zh", "en"):
        raise ValueError(f"skin must be 'zh' or 'en', got {skin!r}")

    path_str = str(evolved_wenz_path).strip() if evolved_wenz_path is not None else ""
    src_str = evolved_wenz_source.strip() if isinstance(evolved_wenz_source, str) else ""
    has_path = bool(path_str)
    has_src = bool(src_str)
    if has_path == has_src:
        raise ValueError(
            "Exactly one of evolved_wenz_path or evolved_wenz_source must be non-empty"
        )

    receipts = _normalize_verified_receipts(verified_receipts)
    replay = [
        entry for entry in receipts
        if entry["receipt"]["digest_hex"].lower() == _AD1_V1_REPORT
    ]
    if replay:
        root = _resolve_repo_root(repo_root)
        if refresh_ad1_real_harm_receipt(root)["status"] != "verified":
            raise ValueError("AD1 v1 replay is missing or stale")
        if has_path:
            # Snapshot the reviewed fixture. Do not read arbitrary candidate paths.
            fixture = root / _AD1_M2_FIXTURE
            if Path(path_str).resolve() != fixture.resolve():
                raise ValueError("AD1 replay needs the reviewed fixture or inline source")
            src_str = fixture.read_text(encoding="utf-8").strip()
            has_path, has_src = False, True
        evolved_wenz_source = src_str
        allowed = _AD1_PROPOSAL_ITEMS.get(_sha256_bytes(src_str.encode("utf-8")), set())
        for entry in replay:
            name = entry["item_name"]
            if name not in allowed or entry["receipt"].get("item_name") != name:
                raise ValueError(f"AD1 replay does not verify this proposal item: {name}")

    if explicit_collision_reason is not None:
        if not isinstance(explicit_collision_reason, str):
            raise TypeError("explicit_collision_reason must be str or None")
        reason_out: str | None = explicit_collision_reason.strip() or None
    else:
        reason_out = None

    return {
        "schema": M0_EVOLUTION_PROPOSAL_SCHEMA,
        "untrusted_source": True,
        "superseded_law_name": sup_law,
        "new_law_name": new_law,
        "new_split_at": split_at,
        "new_posit_names": posits,
        "evolved_wenz_path": path_str if has_path else None,
        "evolved_wenz_source": evolved_wenz_source if has_src else None,
        "skin": skin,
        "verified_receipts": receipts,
        "dropped_keys": _normalize_str_list(dropped_keys, "dropped_keys"),
        "recovered_keys": _normalize_str_list(recovered_keys, "recovered_keys"),
        "explicit_collision_reason": reason_out,
        "mdl_before": _validate_u64(mdl_before, "mdl_before"),
        "mdl_after": _validate_u64(mdl_after, "mdl_after"),
        "reuse_count": _validate_u64(reuse_count, "reuse_count"),
    }


# ---------------------------------------------------------------------------
# 5. Subprocess bridge to built `wen_m0` binary (fail-closed if absent)
# ---------------------------------------------------------------------------


def find_wen_m0_bin(
    repo_root: str | Path | None = None,
    *,
    binary_path: str | Path | None = None,
) -> Path:
    """Locate built `wen_m0` binary; fail closed with `WenM0UnavailableError` if absent."""
    if binary_path is not None:
        explicit = Path(binary_path).expanduser().resolve()
        if explicit.is_file() and os.access(explicit, os.X_OK):
            return explicit
        raise WenM0UnavailableError(f"Explicit wen_m0 binary is not executable: {explicit}")

    root = _resolve_repo_root(repo_root)
    candidates = (
        root / "wen" / "target" / "debug" / "wen_m0",
        root / "wen" / "target" / "release" / "wen_m0",
    )
    for cand in candidates:
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand
    raise WenM0UnavailableError(
        "Built `wen_m0` binary not found at "
        f"{candidates[0]} or {candidates[1]}. "
        "Build with: cargo build --manifest-path wen/Cargo.toml -p daoli-wen-m0"
    )


def run_wen_m0_cli(
    args: Sequence[str],
    repo_root: str | Path | None = None,
    *,
    binary_path: str | Path | None = None,
    stdin_text: str | None = None,
    timeout_s: int = 60,
) -> dict[str, Any]:
    """Run the compiled `wen_m0` binary with `args`; fails closed if binary is missing."""
    if isinstance(args, (str, bytes)) or not isinstance(args, Sequence):
        raise TypeError("args must be a sequence of CLI argument strings")
    arg_list = [str(a) for a in args]
    timeout_val = _validate_u64(timeout_s, "timeout_s")
    if timeout_val <= 0:
        raise ValueError("timeout_s must be positive")

    root = _resolve_repo_root(repo_root)
    bin_path = find_wen_m0_bin(root, binary_path=binary_path)
    proc = subprocess.run(
        [str(bin_path), *arg_list],
        cwd=str(root),
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=timeout_val,
        check=False,
    )
    parsed_json: dict[str, Any] | None = None
    stripped_out = (proc.stdout or "").strip()
    if stripped_out.startswith("{") and stripped_out.endswith("}"):
        try:
            parsed_json = _loads_strict_no_float(stripped_out)
        except ValueError:
            parsed_json = None
    return {
        "binary_path": str(bin_path),
        "args": arg_list,
        "returncode": proc.returncode,
        "ok": proc.returncode == 0,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "parsed_json": parsed_json,
    }
