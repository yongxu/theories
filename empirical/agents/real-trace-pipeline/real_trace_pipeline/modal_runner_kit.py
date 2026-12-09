"""Hardened Modal GPU runner helpers (`-B -O`-safe, pure Python stdlib).

Designed from Wave 1 operational lessons:
1. ``sanitize_pure_json`` strips ``str``/``int``/``float`` subclasses (e.g.
   ``torch.torch_version.TorchVersion``), ``Fraction``, ``Path``, tensors/arrays
   with ``.item()``/``.tolist()``, and round-trips through ``json.dumps``/``json.loads``
   so Modal's client unpickler never needs ``torch`` or ``numpy`` installed locally.
2. ``ShardCache`` persists each finished shard atomically (``tmp`` + ``fsync`` +
   ``os.replace``) keyed by experiment ID and ``freeze_sha256[:16]``, avoiding
   timeout rework across retries while automatically invalidating on re-freeze.
3. ``BudgetGuard`` enforces a hard cumulative USD cap before any GPU launch.
4. ``FreezeLock`` enforces SHA-256 pre-registration locks and ``验 ⊭`` / ``独 ⊭``
   firewall metadata before held-out execution.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any, Callable

OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"
NORMATIVE_BOUNDARY: str = "PARAM_INDEP_UNDECIDABLE"

DEFAULT_MODAL_RATES: dict[str, float] = {
    "L4": 0.80,
    "A10G": 1.10,
    "L40S": 1.95,
    "A100-40GB": 2.10,
    "A100-80GB": 2.50,
    "H100": 3.95,
}


class BudgetCapExceeded(RuntimeError):
    """Raised when estimated or actual GPU spend would exceed ``max_usd``."""


class FreezeVerificationError(RuntimeError):
    """Raised when ``FREEZE-SPEC.json`` is missing, malformed, or hash-mismatched."""


def _fraction_to_primitive(val: Fraction, fraction_as_float: bool) -> str | float | int:
    if val.denominator == 1:
        return int(val.numerator)
    if fraction_as_float:
        return float(val)
    return f"{val.numerator}/{val.denominator}"


def _convert_pure(obj: Any, *, fraction_as_float: bool = False) -> Any:
    if obj is None:
        return None
    if isinstance(obj, bool):
        return bool(obj)
    if isinstance(obj, str):
        # Convert subclasses (e.g. torch.torch_version.TorchVersion) to exact built-in str.
        return str(obj)
    if isinstance(obj, int):
        return int(obj)
    if isinstance(obj, float):
        if not math.isfinite(obj):
            return str(obj)
        return float(obj)
    if isinstance(obj, Fraction):
        return _fraction_to_primitive(obj, fraction_as_float)
    if isinstance(obj, Path):
        return str(obj)
    if isinstance(obj, bytes):
        return obj.decode("utf-8", errors="replace")
    if isinstance(obj, Mapping):
        return {
            str(k): _convert_pure(v, fraction_as_float=fraction_as_float)
            for k, v in obj.items()
        }
    if isinstance(obj, (set, frozenset)):
        return [
            _convert_pure(v, fraction_as_float=fraction_as_float)
            for v in sorted(obj, key=str)
        ]
    if isinstance(obj, Sequence):
        return [
            _convert_pure(v, fraction_as_float=fraction_as_float)
            for v in obj
        ]
    item_fn = getattr(obj, "item", None)
    if callable(item_fn):
        try:
            scalar = item_fn()
            if scalar is not obj:
                return _convert_pure(scalar, fraction_as_float=fraction_as_float)
        except Exception:
            pass
    tolist_fn = getattr(obj, "tolist", None)
    if callable(tolist_fn):
        try:
            seq = tolist_fn()
            if seq is not obj:
                return _convert_pure(seq, fraction_as_float=fraction_as_float)
        except Exception:
            pass
    return str(obj)


def sanitize_pure_json(obj: Any, *, fraction_as_float: bool = False) -> Any:
    """Convert arbitrary nested objects into JSON-round-tripped Python stdlib primitives."""
    converted = _convert_pure(obj, fraction_as_float=fraction_as_float)
    return json.loads(json.dumps(converted, ensure_ascii=False))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                return h.hexdigest()
            h.update(chunk)


def atomic_write_text(path: Path, text: str) -> None:
    """Write ``text`` durably via temporary sibling file, ``fsync``, and ``os.replace``."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    data = text.encode("utf-8")
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


@dataclass
class ShardCache:
    """Volume-safe atomic per-shard JSON cache keyed by ``freeze_sha256[:16]``."""

    root_dir: Path
    experiment_id: str
    freeze_sha256: str
    commit_fn: Callable[[], Any] | None = None

    def shard_dir(self) -> Path:
        prefix = (self.freeze_sha256 or "unfrozen")[:16]
        return Path(self.root_dir) / self.experiment_id / prefix

    def shard_path(self, shard_id: str) -> Path:
        safe_id = "".join(ch if (ch.isalnum() or ch in ("-", "_", ".")) else "_" for ch in shard_id)
        if not safe_id or safe_id in (".", ".."):
            raise ValueError(f"Invalid shard_id: {shard_id!r}")
        return self.shard_dir() / f"{safe_id}.json"

    def load(self, shard_id: str) -> Any | None:
        fp = self.shard_path(shard_id)
        if not fp.is_file():
            return None
        return json.loads(fp.read_text(encoding="utf-8"))

    def save(self, shard_id: str, payload: Any) -> Path:
        clean = sanitize_pure_json(payload)
        fp = self.shard_path(shard_id)
        atomic_write_text(fp, json.dumps(clean, indent=2, ensure_ascii=False) + "\n")
        if self.commit_fn is not None:
            self.commit_fn()
        return fp

    def get_or_compute(self, shard_id: str, compute_fn: Callable[[], Any]) -> tuple[Any, bool]:
        cached = self.load(shard_id)
        if cached is not None:
            return cached, True
        result = sanitize_pure_json(compute_fn())
        self.save(shard_id, result)
        return result, False


@dataclass
class BudgetGuard:
    """Enforces cumulative Modal GPU USD cap before launch and after execution."""

    max_usd: float
    gpu_hourly_rates: dict[str, float] = field(default_factory=lambda: dict(DEFAULT_MODAL_RATES))
    spent_usd: float = 0.0
    ledger: list[dict[str, Any]] = field(default_factory=list)

    def rate_for(self, gpu: str) -> float:
        if gpu not in self.gpu_hourly_rates:
            raise ValueError(f"Unknown GPU tier {gpu!r}; known tiers: {sorted(self.gpu_hourly_rates)}")
        return float(self.gpu_hourly_rates[gpu])

    def estimate_usd(self, gpu: str, gpu_seconds: float) -> float:
        if gpu_seconds < 0:
            raise ValueError(f"gpu_seconds must be >= 0, got {gpu_seconds}")
        return round(float(gpu_seconds) * (self.rate_for(gpu) / 3600.0), 4)

    def remaining_usd(self) -> float:
        return round(max(0.0, self.max_usd - self.spent_usd), 4)

    def check_before_launch(self, gpu: str, est_gpu_seconds: float, label: str = "") -> float:
        est = self.estimate_usd(gpu, est_gpu_seconds)
        projected = round(self.spent_usd + est, 4)
        if projected > self.max_usd + 1e-9:
            raise BudgetCapExceeded(
                f"Projected spend ${projected:.4f} USD ({label or gpu}: +${est:.4f}) "
                f"exceeds max_usd=${self.max_usd:.4f}"
            )
        return est

    def record_spend(self, gpu: str, actual_gpu_seconds: float, label: str = "") -> float:
        cost = self.estimate_usd(gpu, actual_gpu_seconds)
        self.spent_usd = round(self.spent_usd + cost, 4)
        self.ledger.append({
            "label": label or gpu,
            "gpu": gpu,
            "gpu_seconds": round(float(actual_gpu_seconds), 2),
            "estimated_usd": cost,
            "cumulative_usd": self.spent_usd,
        })
        if self.spent_usd > self.max_usd + 1e-9:
            raise BudgetCapExceeded(
                f"Recorded cumulative spend ${self.spent_usd:.4f} USD exceeds max_usd=${self.max_usd:.4f}"
            )
        return cost


@dataclass(frozen=True)
class FreezeLock:
    """Pre-registration SHA-256 lock reader/writer with Rule 2 firewall enforcement."""

    base_dir: Path
    freeze_filename: str = "FREEZE-SPEC.json"
    schema: str = "real-trace-freeze-v1"

    @property
    def freeze_path(self) -> Path:
        return Path(self.base_dir) / self.freeze_filename

    def write(self, rel_files: Sequence[str], *, metadata: Mapping[str, Any] | None = None) -> dict[str, Any]:
        hashes: dict[str, str] = {}
        for rel in rel_files:
            fp = Path(self.base_dir) / rel
            if not fp.is_file():
                raise FreezeVerificationError(f"Cannot freeze missing file: {fp}")
            hashes[rel] = sha256_file(fp)
        spec: dict[str, Any] = {
            "schema": self.schema,
            "file_sha256": hashes,
            "firewalls": {
                "model_world": OVERALL_CERTIFICATION,
                "is_ought": NORMATIVE_BOUNDARY,
            },
        }
        if metadata:
            spec["metadata"] = sanitize_pure_json(metadata)
        atomic_write_text(self.freeze_path, json.dumps(spec, indent=2, ensure_ascii=False) + "\n")
        return spec

    def verify(self) -> dict[str, Any]:
        if not self.freeze_path.is_file():
            raise FreezeVerificationError(f"Missing freeze spec: {self.freeze_path}")
        spec = json.loads(self.freeze_path.read_text(encoding="utf-8"))
        firewalls = spec.get("firewalls", {})
        if firewalls.get("model_world") != OVERALL_CERTIFICATION:
            raise FreezeVerificationError(
                f"Invalid firewall model_world={firewalls.get('model_world')!r}; expected {OVERALL_CERTIFICATION!r}"
            )
        if firewalls.get("is_ought") != NORMATIVE_BOUNDARY:
            raise FreezeVerificationError(
                f"Invalid firewall is_ought={firewalls.get('is_ought')!r}; expected {NORMATIVE_BOUNDARY!r}"
            )
        file_hashes = spec.get("file_sha256")
        if not isinstance(file_hashes, Mapping) or not file_hashes:
            raise FreezeVerificationError("FREEZE-SPEC.json file_sha256 must be a non-empty mapping")
        for rel, exp in file_hashes.items():
            fp = Path(self.base_dir) / rel
            if not fp.is_file():
                raise FreezeVerificationError(f"Frozen file missing: {fp}")
            got = sha256_file(fp)
            if got != exp:
                raise FreezeVerificationError(f"SHA-256 mismatch on {rel}: got {got} != expected {exp}")
        return spec

    def freeze_sha256(self) -> str:
        self.verify()
        return sha256_file(self.freeze_path)
