"""Shared utilities for the rediscovering-rigor-v1 Tier-0 experiments.

Substrate stratum: author-built (public sklearn `load_digits` inputs, locally
trained small networks).  Nothing here is external-model or external-world
evidence (see empirical/TESTS.md, DE-31).

Determinism: single-thread BLAS, two torch threads, deterministic algorithms,
CPU only (no MPS for any frozen run).
"""

from __future__ import annotations

import os

for _k in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_k, "1")

import hashlib
import json
import platform
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
DATA_SPLIT_SEED = 0  # one fixed train/test split for every experiment


def setup_torch(threads: int = 2):
    import torch

    torch.set_num_threads(threads)
    torch.use_deterministic_algorithms(True)
    return torch


def env_record() -> dict:
    rec = {
        "python": sys.version.split()[0],
        "executable": sys.executable,
        "platform": platform.platform(),
        "machine": platform.machine(),
        "numpy": np.__version__,
        "threads": {k: os.environ.get(k) for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")},
    }
    for mod in ("torch", "scipy", "sklearn"):
        try:
            rec[mod] = __import__(mod).__version__
        except Exception:  # pragma: no cover - optional
            rec[mod] = None
    try:
        import torch

        rec["torch_num_threads"] = torch.get_num_threads()
        rec["torch_deterministic"] = torch.are_deterministic_algorithms_enabled()
        rec["device"] = "cpu"
    except Exception:  # pragma: no cover
        pass
    return rec


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_json(obj) -> str:
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


def load_digits_standardized():
    """Return (X, y) with X standardized per pixel (train+test statistics are
    computed on the fixed training split only)."""
    from sklearn.datasets import load_digits

    d = load_digits()
    X = d.data.astype(np.float64)
    y = d.target.astype(np.int64)
    tr, te = fixed_split(len(y))
    mu = X[tr].mean(0)
    sd = X[tr].std(0)
    sd[sd < 1e-6] = 1.0
    X = (X - mu) / sd
    return X, y, tr, te


def fixed_split(n: int, test_frac: float = 0.3):
    rng = np.random.default_rng(DATA_SPLIT_SEED)
    perm = rng.permutation(n)
    n_te = int(round(test_frac * n))
    return np.sort(perm[n_te:]), np.sort(perm[:n_te])


def transition_matrix(before_correct, after_correct) -> dict:
    """DE-17: full 2x2 transition counts of per-example correctness."""
    b = np.asarray(before_correct, dtype=bool)
    a = np.asarray(after_correct, dtype=bool)
    return {
        "1->1": int(np.sum(b & a)),
        "1->0": int(np.sum(b & ~a)),
        "0->1": int(np.sum(~b & a)),
        "0->0": int(np.sum(~b & ~a)),
    }


def wilcoxon_one_sided(x, y, alternative: str = "greater") -> float:
    """One-sided Wilcoxon signed-rank p-value for paired x - y.
    Returns 1.0 when every difference is zero."""
    from scipy.stats import wilcoxon

    d = np.asarray(x, float) - np.asarray(y, float)
    if np.all(np.abs(d) < 1e-12):
        return 1.0
    return float(wilcoxon(d, alternative=alternative, zero_method="wilcox").pvalue)


def auroc(scores, labels) -> float:
    from sklearn.metrics import roc_auc_score

    labels = np.asarray(labels)
    if labels.min() == labels.max():
        return float("nan")
    return float(roc_auc_score(labels, scores))


def save_json(path: Path, obj) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as fh:
        json.dump(obj, fh, indent=2, sort_keys=True, default=_json_default)
        fh.write("\n")


def _json_default(o):
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, (np.floating,)):
        return float(o)
    if isinstance(o, np.ndarray):
        return o.tolist()
    raise TypeError(type(o))


class Timer:
    def __init__(self):
        self.t0 = time.time()

    def elapsed(self) -> float:
        return time.time() - self.t0


def write_freeze_spec(exp_dir: Path, protocol: dict, code_files, extra: dict | None = None) -> dict:
    """Hash the protocol and code before held-out seeds are scored."""
    spec = {
        "status": "FROZEN_BEFORE_HELDOUT_SCORING",
        "protocol_sha256": sha256_json(protocol),
        "protocol": protocol,
        "code_sha256": {str(Path(p).relative_to(HERE)): sha256_file(Path(p)) for p in code_files},
        "environment": env_record(),
        "frozen_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    if extra:
        spec.update(extra)
    save_json(exp_dir / "FREEZE-SPEC.json", spec)
    return spec


def check_freeze_spec(exp_dir: Path, protocol: dict, code_files) -> None:
    """Refuse to score held-out seeds if code or protocol drifted since freezing."""
    path = exp_dir / "FREEZE-SPEC.json"
    if not path.exists():
        raise SystemExit(f"{path} missing: run the freeze step before held-out scoring")
    spec = json.loads(path.read_text())
    if spec["protocol_sha256"] != sha256_json(protocol):
        raise SystemExit("protocol drifted since FREEZE-SPEC.json; refusing to score")
    for p in code_files:
        rel = str(Path(p).relative_to(HERE))
        if spec["code_sha256"].get(rel) != sha256_file(Path(p)):
            raise SystemExit(f"{rel} drifted since FREEZE-SPEC.json; refusing to score")
