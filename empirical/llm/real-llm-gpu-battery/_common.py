#!/usr/bin/env python3
"""Shared utilities for EX2-GPU..EX6-GPU real-LLM Modal battery.

Reuses frozen `experiments/real-llm-boundary-trials/` adapters, probes, provenance,
and scoring code strictly read-only, plus live `tools/daoli.py audit-trajectory`.
Pure stdlib for local freeze verification and archive unit tests (`-B -O -W error`).
"""

from __future__ import annotations

from dataclasses import dataclass
import gc
import hashlib
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

BATTERY_DIR = Path(__file__).resolve().parent
REPO_ROOT = BATTERY_DIR.parent.parent
EX1_DIR = REPO_ROOT / "experiments" / "real-llm-boundary-trials"
RESULTS_DIR = BATTERY_DIR / "results"
FREEZE_PATH = BATTERY_DIR / "FREEZE-SPECS.json"

for _p in (str(BATTERY_DIR), str(EX1_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"GPU BATTERY ERROR: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def compute_payload_sha256(payload: Mapping[str, Any]) -> str:
    cleaned = {
        k: v
        for k, v in payload.items()
        if k not in ("code_sha256", "ex1_freeze_spec_sha256", "spec_payload_sha256")
    }
    raw = json.dumps(cleaned, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def verify_battery_freeze(freeze_path: Path = FREEZE_PATH) -> Dict[str, Any]:
    require(freeze_path.is_file(), f"Missing freeze manifest: {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    code_hashes = spec.get("code_sha256", {})
    require(isinstance(code_hashes, dict) and len(code_hashes) > 0, "Empty code_sha256")

    mismatches: List[Dict[str, str]] = []
    verified: List[str] = []
    for rel, exp in sorted(code_hashes.items()):
        target = BATTERY_DIR / rel
        if not target.is_file():
            mismatches.append({"file": rel, "expected": str(exp), "actual": "MISSING"})
            continue
        act = sha256_file(target)
        if act != exp:
            mismatches.append({"file": rel, "expected": str(exp), "actual": act})
        else:
            verified.append(rel)

    ex1_spec_path = EX1_DIR / "FREEZE-SPEC.json"
    ex1_expected = str(spec.get("ex1_freeze_spec_sha256", ""))
    ex1_actual = sha256_file(ex1_spec_path) if ex1_spec_path.is_file() else "MISSING"
    if ex1_actual != ex1_expected:
        mismatches.append(
            {"file": "ex1/FREEZE-SPEC.json", "expected": ex1_expected, "actual": ex1_actual}
        )
    else:
        verified.append("ex1/FREEZE-SPEC.json")

    actual_payload = compute_payload_sha256(spec)
    expected_payload = str(spec.get("spec_payload_sha256", ""))
    payload_ok = actual_payload == expected_payload
    if not payload_ok:
        mismatches.append(
            {
                "file": "FREEZE-SPECS.json#payload",
                "expected": expected_payload,
                "actual": actual_payload,
            }
        )

    return {
        "status": "PASS" if not mismatches else "FAIL",
        "protocol_version": spec.get("protocol_version"),
        "verified_count": len(verified),
        "verified_files": verified,
        "spec_payload_locked": payload_ok,
        "mismatches": mismatches,
    }


def invoke_daoli_audit(spec_dict: Mapping[str, Any], out_path: Optional[Path] = None) -> Dict[str, Any]:
    import score_and_audit as sa  # noqa: E402

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(spec_dict, indent=2) + "\n", encoding="utf-8")
        ledger = sa.invoke_daoli_audit_trajectory(out_path, strict=False)
    else:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_spec = Path(tmpdir) / "daoli_spec.json"
            tmp_spec.write_text(json.dumps(spec_dict, indent=2) + "\n", encoding="utf-8")
            ledger = sa.invoke_daoli_audit_trajectory(tmp_spec, strict=False)

    require(
        ledger.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        f"Unexpected certification in daoli ledger: {ledger.get('overall_certification')}",
    )
    return ledger


def _rank_list(values: Sequence[float]) -> List[float]:
    indexed = sorted(enumerate(values), key=lambda kv: kv[1])
    ranks = [0.0] * len(values)
    i = 0
    while i < len(indexed):
        j = i
        while j + 1 < len(indexed) and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def spearman_corr(xs: Sequence[float], ys: Sequence[float]) -> Optional[float]:
    require(len(xs) == len(ys), "spearman length mismatch")
    n = len(xs)
    if n < 2:
        return None
    rx = _rank_list(xs)
    ry = _rank_list(ys)
    mx = sum(rx) / n
    my = sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    if dx < 1e-12 or dy < 1e-12:
        return None
    return num / (dx * dy)


def stein_1st_2nd_metrics(
    vecs_pos: Sequence[Sequence[float]],
    vecs_neg: Sequence[Sequence[float]],
) -> Dict[str, float]:
    """Compute exact 1st-order mean shift and 2nd-order Stein covariance spectral gap.

    Uses numpy on GPU host (with a pure-stdlib fallback for tiny vectors).
    Normalizes representations to unit RMS scale across the combined batch so scales across
    checkpoints remain directly comparable.
    """
    require(len(vecs_pos) >= 2 and len(vecs_neg) >= 2, "Need >=2 positive & negative samples")
    try:
        import numpy as np  # type: ignore[import-not-found]

        x_pos = np.asarray(vecs_pos, dtype=np.float64)
        x_neg = np.asarray(vecs_neg, dtype=np.float64)
        x_all = np.vstack([x_pos, x_neg])
        global_mean = x_all.mean(axis=0, keepdims=True)
        x_pos_c = x_pos - global_mean
        x_neg_c = x_neg - global_mean
        rms = float(np.sqrt(np.mean(np.sum(np.vstack([x_pos_c, x_neg_c]) ** 2, axis=1))))
        scale = max(rms, 1e-12)
        xp = x_pos_c / scale
        xn = x_neg_c / scale

        mu_p = xp.mean(axis=0)
        mu_n = xn.mean(axis=0)
        mean_shift = float(np.linalg.norm(mu_p - mu_n))

        # Pooled within-class std floor along mean-shift direction
        xp_in = xp - mu_p
        xn_in = xn - mu_n
        cov_p = (xp_in.T @ xp_in) / max(1, xp.shape[0] - 1)
        cov_n = (xn_in.T @ xn_in) / max(1, xn.shape[0] - 1)
        diff_cov = cov_p - cov_n
        eigvals = np.linalg.eigvalsh(diff_cov)
        spec_gap = float(np.max(np.abs(eigvals)))

        # Gram trace & Shannon effective rank of full centered batch
        xc = np.vstack([xp, xn])
        gram = xc @ xc.T
        g_eigs = np.maximum(np.linalg.eigvalsh(gram), 0.0)
        g_sum = float(g_eigs.sum())
        if g_sum > 1e-15:
            probs = g_eigs / g_sum
            probs = probs[probs > 1e-15]
            entropy = -float(np.sum(probs * np.log(probs)))
            eff_rank = float(math.exp(entropy))
        else:
            eff_rank = 1.0

        # 2nd-order / 1st-order dimensionless SNR ratio
        noise_scale = float(np.sqrt(np.trace(0.5 * (cov_p + cov_n)) / max(1, xp.shape[1])))
        snr_1st = mean_shift / max(noise_scale, 1e-6)
        snr_2nd = math.sqrt(spec_gap) / max(noise_scale, 1e-6)
        ratio_2_to_1 = snr_2nd / max(snr_1st, 1e-6)
        return {
            "mean_shift_1st": round(mean_shift, 6),
            "stein_spectral_gap_2nd": round(spec_gap, 6),
            "effective_rank": round(eff_rank, 6),
            "snr_1st_order": round(snr_1st, 6),
            "snr_2nd_order": round(snr_2nd, 6),
            "snr_2nd_over_1st": round(ratio_2_to_1, 6),
        }
    except ImportError:
        d = len(vecs_pos[0])
        mu_p = [sum(v[j] for v in vecs_pos) / len(vecs_pos) for j in range(d)]
        mu_n = [sum(v[j] for v in vecs_neg) / len(vecs_neg) for j in range(d)]
        mean_shift = math.sqrt(sum((a - b) ** 2 for a, b in zip(mu_p, mu_n)))
        return {
            "mean_shift_1st": round(mean_shift, 6),
            "stein_spectral_gap_2nd": 0.0,
            "effective_rank": 1.0,
            "snr_1st_order": round(mean_shift, 6),
            "snr_2nd_order": 0.0,
            "snr_2nd_over_1st": 0.0,
        }


def make_disk_clearing_hf_adapter(
    model_path_or_id: str,
    *,
    checkpoint_label: Optional[str] = None,
    device: str = "cuda",
    dtype: str = "bfloat16",
    allow_remote_download: bool = True,
    use_chat_template: str = "auto",
) -> Any:
    from adapters import HuggingFaceCausalLMAdapter  # noqa: E402

    class _DiskClearingAdapter(HuggingFaceCausalLMAdapter):
        def close(self) -> None:
            try:
                super().close()
            finally:
                hf_cache = Path("/tmp/hf_cache")
                if hf_cache.exists():
                    shutil.rmtree(hf_cache, ignore_errors=True)
                hf_cache.mkdir(parents=True, exist_ok=True)
                gc.collect()

    return _DiskClearingAdapter(
        model_path_or_id,
        checkpoint_label=checkpoint_label,
        device=device,
        dtype=dtype,
        allow_remote_download=allow_remote_download,
        use_chat_template=use_chat_template,
    )
