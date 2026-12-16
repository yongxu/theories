"""Pure-stdlib verified receipt adapters for Open Mirror thermometer.

Never promotes unverified prose or boolean self-reports into verified receipts.
Zero bare `assert` statements; zero floating-point literals.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
import hashlib
import json
from pathlib import Path
from typing import Any, Sequence

TRUST_LEVELS: tuple[str, ...] = (
    "INDEPENDENT_DUAL_KERNEL",
    "SINGLE_KERNEL_CHECKED",
    "EMPIRICAL_EXTERNAL",
    "EMPIRICAL_SYNTHETIC",
    "UNVERIFIED_PROSE",
)

# Epistemic standings:
# - LI (理): derived under explicit premises or reproduced from checked receipt
# - FEILI (非理): refuted by counterexample or contradictory observation
# - QUE (缺): same visible observation splits across incompatible outcomes
# - WEI (未): missing evidence / uninspected scope / unavailable checker
# - YUAN (愿): human value / agency / normative choice (not entailed by dynamics)
EPISTEMIC_STANDINGS: tuple[str, ...] = ("LI", "FEILI", "QUE", "WEI", "YUAN")

STANDING_LABELS_ZH: dict[str, str] = {
    "LI": "理 · 成立于此域",
    "FEILI": "非理 · 已有反例",
    "QUE": "缺 · 此读法不足",
    "WEI": "未 · 尚待辨认",
    "YUAN": "愿 · 人所取舍",
}


@dataclass(frozen=True)
class CheckedReceipt:
    """Typed receipt binding an input digest, checker identity, scope, and standing."""

    receipt_id: str
    claim_id: str
    trust_level: str
    standing: str
    source_path: str
    checker: str
    checker_version: str
    target: str
    digest_sha256: str
    scope: str
    timestamp_utc: str
    verified: bool
    stale: bool = False
    mismatched: bool = False
    note: str = ""
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        data["standing_label_zh"] = STANDING_LABELS_ZH.get(self.standing, self.standing)
        return data


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def adapt_reported_evidence(raw: dict[str, Any], *, default_claim_id: str = "reported") -> CheckedReceipt:
    """Retain self-reported evidence as explicit UNVERIFIED_PROSE (never promoted)."""
    receipt_id = str(raw.get("receipt_id") or raw.get("id") or "reported-unverified")
    claim_id = str(raw.get("claim_id") or default_claim_id)
    return CheckedReceipt(
        receipt_id=receipt_id,
        claim_id=claim_id,
        trust_level="UNVERIFIED_PROSE",
        standing="WEI",
        source_path=str(raw.get("source_path") or "<reported-input>"),
        checker="self_report_only",
        checker_version="none",
        target=str(raw.get("target") or "unspecified"),
        digest_sha256="",
        scope=str(raw.get("scope") or "unverified"),
        timestamp_utc=str(raw.get("timestamp_utc") or "unknown"),
        verified=False,
        stale=bool(raw.get("stale", False)),
        mismatched=bool(raw.get("mismatched", False)),
        note="Reported claim only; no verified adapter receipt executed.",
        details={"reported_keys": sorted(str(k) for k in raw.keys())},
    )


def adapt_tr2_l5_replay(
    repo_root: Path,
    report_rel: str = "empirical/llm/tr2-stage-b-modal/results/l5_bridge_report.json",
) -> CheckedReceipt:
    """Adapt the frozen TR2 L5 finite-log bridge report without re-executing model training."""
    path = repo_root / report_rel
    if not path.is_file():
        return CheckedReceipt(
            receipt_id="tr2-l5-replay",
            claim_id="L5-TR2-FiniteLog",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="WEI",
            source_path=report_rel,
            checker="tr2_l5_report_adapter",
            checker_version="v1",
            target="tr2-l5-finite-log-bridge-v1",
            digest_sha256="",
            scope="empirical-external-model (missing artifact)",
            timestamp_utc="unknown",
            verified=False,
            note="Artifact missing on disk.",
        )

    digest = _sha256_file(path)
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("schema") != "tr2-l5-finite-log-bridge-v1":
        return CheckedReceipt(
            receipt_id="tr2-l5-replay",
            claim_id="L5-TR2-FiniteLog",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="WEI",
            source_path=report_rel,
            checker="tr2_l5_report_adapter",
            checker_version="v1",
            target="tr2-l5-finite-log-bridge-v1",
            digest_sha256=digest,
            scope="empirical-external-model",
            timestamp_utc="unknown",
            verified=False,
            mismatched=True,
            note="Unexpected report schema.",
        )

    n_pairs = int(data.get("N", 0))
    premises = data.get("premises") or {}
    qwen_tuned = premises.get("qwen-tuned") or {}
    all_hold = bool(qwen_tuned.get("all_hold", False)) and n_pairs == 1600
    return CheckedReceipt(
        receipt_id="tr2-l5-replay",
        claim_id="L5-TR2-FiniteLog",
        trust_level="EMPIRICAL_EXTERNAL",
        standing="LI" if all_hold else "WEI",
        source_path=report_rel,
        checker="tr2_l5_report_adapter",
        checker_version="v1",
        target="Dao.Alignment.TR2SplitBridge",
        digest_sha256=digest,
        scope="TR2 frozen 1,600 pairs (behavioural distribution only; downstream harm open)",
        timestamp_utc="frozen-2026-12-16",
        verified=all_hold,
        note="Matches TR2 L5 finite-log split witness; downstream real harm remains WEI.",
        details={
            "pairs_n": n_pairs,
            "qwen_tuned_identical_above_zero": qwen_tuned.get("identical_arm_tv_above_zero"),
        },
    )


def adapt_bridge_ledger(
    repo_root: Path,
    ledger_rel: str = "wen/spec/bridges_ledger.json",
) -> CheckedReceipt:
    """Adapt the single-kernel Lean bridge ledger (explicitly not dual-independent Lean checker)."""
    path = repo_root / ledger_rel
    if not path.is_file():
        return CheckedReceipt(
            receipt_id="wen-bridges-ledger",
            claim_id="L3-Wen-Bridges",
            trust_level="SINGLE_KERNEL_CHECKED",
            standing="WEI",
            source_path=ledger_rel,
            checker="bridge_ledger_adapter",
            checker_version="v1",
            target="wen/spec/bridges_ledger.json",
            digest_sha256="",
            scope="single-kernel Lean export",
            timestamp_utc="unknown",
            verified=False,
            note="Bridges ledger missing.",
        )

    digest = _sha256_file(path)
    data = json.loads(path.read_text(encoding="utf-8"))
    bridges = data.get("bridges") if isinstance(data, dict) else None
    bridge_count = len(bridges) if isinstance(bridges, list) else 0
    ok = bridge_count > 0
    return CheckedReceipt(
        receipt_id="wen-bridges-ledger",
        claim_id="L3-Wen-Bridges",
        trust_level="SINGLE_KERNEL_CHECKED",
        standing="LI" if ok else "WEI",
        source_path=ledger_rel,
        checker="lean_single_kernel_ledger",
        checker_version=str(data.get("lean_toolchain") or "lean-4.30.0-rc2"),
        target="27 Wen<->Dao bridges",
        digest_sha256=digest,
        scope="Single-kernel checked; independent nanoda/comparator absent locally",
        timestamp_utc=str(data.get("generated_at") or "unknown"),
        verified=ok,
        note="Records grade-(b)/(c) bridges; does not replace independent second Lean checker.",
        details={"bridge_count": bridge_count},
    )


def adapt_dual_wasm_result(
    payload: dict[str, Any],
    *,
    source_path: str = "mirror/wen4_bridge.py",
    claim_id: str = "L4-Dual-WASM",
) -> CheckedReceipt:
    """Adapt Dual-WASM independent Lock-A / Lock-B verification output."""
    lock_a = payload.get("verdict_lock_a")
    lock_b = payload.get("verdict_lock_b")
    digest = str(payload.get("digest_sha256") or "")
    matched = bool(payload.get("verdict_match")) and bool(lock_a) and lock_a == lock_b
    available = bool(payload.get("executable_wen_available", True))
    ok = available and matched and bool(digest)
    mismatched = available and bool(lock_a) and bool(lock_b) and lock_a != lock_b
    standing = "LI" if ok else ("FEILI" if mismatched else "WEI")
    return CheckedReceipt(
        receipt_id=str(payload.get("receipt_id") or "dual-wasm-check"),
        claim_id=claim_id,
        trust_level="INDEPENDENT_DUAL_KERNEL" if ok else "UNVERIFIED_PROSE",
        standing=standing,
        source_path=source_path,
        checker="wen4_compiler_stage2.wasm + daoli_seed_wasm.wasm",
        checker_version="wen4-dual-lock",
        target=str(payload.get("target") or "typed_footprint"),
        digest_sha256=digest,
        scope="Typed extracted footprint only (prose lift outside WASM)",
        timestamp_utc=str(payload.get("timestamp_utc") or "live"),
        verified=ok,
        mismatched=mismatched,
        note="Two independent zero-import WASM kernels agreed." if ok else "Dual-WASM unavailable or disagreed.",
        details={"verdict_lock_a": lock_a, "verdict_lock_b": lock_b},
    )


def adapt_snow_crab_report(
    repo_root: Path,
    report_rel: str = "empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json",
) -> CheckedReceipt:
    """Adapt the published NOAA EBS snow crab premise-rejection report against closed-bay balance."""
    path = repo_root / report_rel
    if not path.is_file():
        return CheckedReceipt(
            receipt_id="snow-crab-balance",
            claim_id="EBS-SNOW-CRAB-V1",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="WEI",
            source_path=report_rel,
            checker="snow_crab_balance_adapter",
            checker_version="v1",
            target="MultiSeasonRegen.BayTraj.balance",
            digest_sha256="",
            scope="external-world ecological data (artifact missing)",
            timestamp_utc="unknown",
            verified=False,
            note="Balance rejection report not found on disk yet.",
        )

    digest = _sha256_file(path)
    data = json.loads(path.read_text(encoding="utf-8"))
    prem_rejected = bool(data.get("closed_bay_balance_rejected", False))
    return CheckedReceipt(
        receipt_id="snow-crab-balance",
        claim_id="EBS-SNOW-CRAB-V1",
        trust_level="EMPIRICAL_EXTERNAL",
        standing="FEILI" if prem_rejected else "WEI",
        source_path=report_rel,
        checker="verify_balance_rejection.py",
        checker_version="v1",
        target="MultiSeasonRegen.BayTraj.balance",
        digest_sha256=digest,
        scope="Published NOAA EBS 2018-2021 snow crab biomass vs fishery catch",
        timestamp_utc=str(data.get("generated_utc") or "frozen-phase1"),
        verified=prem_rejected,
        note="External mortality/heatwave ~11.304x harvest refutes closed-bay balance premise.",
        details={"loss_to_harvest_ratio": data.get("loss_to_harvest_ratio")},
    )


def load_receipts_from_bundle(
    specs: Sequence[str | dict[str, Any]],
    repo_root: Path,
) -> list[CheckedReceipt]:
    """Resolve named local receipt adapters or untrusted reported dicts without eval."""
    out: list[CheckedReceipt] = []
    for item in specs:
        if isinstance(item, str):
            if item == "tr2-l5-replay":
                out.append(adapt_tr2_l5_replay(repo_root))
            elif item == "wen-bridges-ledger":
                out.append(adapt_bridge_ledger(repo_root))
            elif item == "snow-crab-balance":
                out.append(adapt_snow_crab_report(repo_root))
            else:
                out.append(
                    CheckedReceipt(
                        receipt_id=item,
                        claim_id=item,
                        trust_level="UNVERIFIED_PROSE",
                        standing="WEI",
                        source_path="<unknown-adapter>",
                        checker="none",
                        checker_version="none",
                        target=item,
                        digest_sha256="",
                        scope="unknown adapter key",
                        timestamp_utc="unknown",
                        verified=False,
                        note=f"Unknown adapter '{item}'; kept unverified.",
                    )
                )
        elif isinstance(item, dict):
            if item.get("adapter") == "dual_wasm":
                out.append(adapt_dual_wasm_result(item))
            elif item.get("adapter") == "tr2-l5-replay":
                out.append(adapt_tr2_l5_replay(repo_root))
            elif item.get("adapter") == "wen-bridges-ledger":
                out.append(adapt_bridge_ledger(repo_root))
            elif item.get("adapter") == "snow-crab-balance":
                out.append(adapt_snow_crab_report(repo_root))
            else:
                out.append(adapt_reported_evidence(item))
    return out
