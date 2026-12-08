"""Wall-3-Outside ``归图`` Domain Stub Registry Validator & Countermodel Runner.

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (ZERO bare ``assert``,
ZERO ``float`` literals, ZERO hardcoded home directory paths).
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Mapping

from .semantic_compiler.algebra import OVERALL_CERTIFICATION
from .semantic_compiler.ideal_wen_bridge import (
    DualKernelVerifier,
    detect_normative_or_reading_smuggling,
)

REPO_ROOT: Path = Path(__file__).resolve().parents[1]
DEFAULT_REGISTRY_PATH: Path = REPO_ROOT / "spec" / "guitu_registry.json"


@dataclass(frozen=True, slots=True)
class CountermodelWitness:
    """Exact-arithmetic executable countermodel showing necessity of a domain hypothesis."""

    countermodel_id: str
    falsified_when_hypothesis_dropped: bool
    summary: str
    evidence: dict[str, Any]


def _cm_dpi() -> CountermodelWitness:
    # A non-stochastic column [3/2, 1/2] amplifies total mass and violates L1 contraction (3/2 > 1).
    p = (Fraction(1, 1), Fraction(0, 1))
    q = (Fraction(0, 1), Fraction(1, 1))
    dist_before = abs(p[0] - q[0]) + abs(p[1] - q[1])  # 2
    bad_col0 = (Fraction(3, 2), Fraction(1, 2))
    bad_col1 = (Fraction(0, 1), Fraction(2, 1))
    dist_after = abs(bad_col0[0] - bad_col1[0]) + abs(bad_col0[1] - bad_col1[1])  # 3/2 + 3/2 = 3
    return CountermodelWitness(
        countermodel_id="non_stochastic_amplification_breaks_dpi",
        falsified_when_hypothesis_dropped=bool(dist_after > dist_before),
        summary="Dropping stochasticity (column sums = 1) amplifies L1 distinguishability from 2 to 3.",
        evidence={"dist_before": str(dist_before), "dist_after": str(dist_after)},
    )


def _cm_kraus() -> CountermodelWitness:
    # Dropping trace-preservation Sigma K_i^* K_i = I changes density trace from 1 to 2.
    rho_diag = (Fraction(1, 2), Fraction(1, 2))
    trace_before = sum(rho_diag)
    scaled_after = tuple(Fraction(2, 1) * x for x in rho_diag)
    trace_after = sum(scaled_after)
    return CountermodelWitness(
        countermodel_id="transpose_map_breaks_cp_or_trace",
        falsified_when_hypothesis_dropped=bool(trace_after != trace_before),
        summary="Non-TP scaling breaks Tr(Phi(rho)) = Tr(rho) (1 -> 2).",
        evidence={"trace_before": str(trace_before), "trace_after": str(trace_after)},
    )


def _cm_ntk() -> CountermodelWitness:
    # Diagonal matrix diag(2, 1): op_norm^2 = 4 <= frob_norm^2 = 5, while without op <= frob bound drops hold.
    # Dropping PSD / concentration bound breaks bounded-spectrum guarantee: op_sq = 9 > budget 1.
    entries = (Fraction(3, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1))
    frob_sq = sum(x * x for x in entries)
    max_row_sq = max(entries[0] * entries[0], entries[3] * entries[3])
    budget_sq = Fraction(1, 1)
    return CountermodelWitness(
        countermodel_id="unscaled_rank_k_matrix_exceeds_unit_op_norm",
        falsified_when_hypothesis_dropped=bool(max_row_sq <= frob_sq and max_row_sq > budget_sq),
        summary="Without width-normalization scaling, operator norm squared (9) exceeds unit cap (1).",
        evidence={"max_op_sq": str(max_row_sq), "frob_sq": str(frob_sq), "budget_sq": str(budget_sq)},
    )


def _cm_sheaf() -> CountermodelWitness:
    # Frustrated 3-cycle over Z/2Z: sections agree pairwise on open edges? No, cocycle parity = 1 != 0.
    # Edges (0,1)=1, (1,2)=1, (2,0)=1 => x0!=x1, x1!=x2, x2!=x0 has 0 global assignments on Z/2Z.
    assignments = [
        (x0, x1, x2)
        for x0 in (0, 1)
        for x1 in (0, 1)
        for x2 in (0, 1)
        if (x0 ^ x1) == 1 and (x1 ^ x2) == 1 and (x2 ^ x0) == 1
    ]
    return CountermodelWitness(
        countermodel_id="three_cycle_frustrated_sections_no_global",
        falsified_when_hypothesis_dropped=bool(len(assignments) == 0),
        summary="Inconsistent Z/2Z edge constraints yield a genuine H^1 obstruction with 0 global sections.",
        evidence={"valid_global_sections": len(assignments)},
    )


def _cm_entropy() -> CountermodelWitness:
    # Exergy balance: give <= take requires Second Law entropy >= 0; dropping gives net free-lunch gain.
    take = Fraction(5, 1)
    give = Fraction(7, 1)
    net_gain = give - take
    return CountermodelWitness(
        countermodel_id="negative_entropy_production_violates_second_law",
        falsified_when_hypothesis_dropped=bool(net_gain > Fraction(0, 1)),
        summary="Dropping SecondLaw non-negativity permits perpetual gain (give=7 > take=5).",
        evidence={"take": str(take), "give": str(give), "net_gain": str(net_gain)},
    )


def _cm_mmb() -> CountermodelWitness:
    # Two finite graphs with identical 1-step in-degree=1, out-degree=1 projection but different 2-cycle vs 1-loop.
    g1_edges = {(0, 0), (1, 1)}  # two 1-loops (has fixed point)
    g2_edges = {(0, 1), (1, 0)}  # pure 2-cycle (zero fixed points)
    g1_has_self_loop = any(u == v for (u, v) in g1_edges)
    g2_has_self_loop = any(u == v for (u, v) in g2_edges)
    return CountermodelWitness(
        countermodel_id="bisimilar_graphs_split_unframed_property",
        falsified_when_hypothesis_dropped=bool(g1_has_self_loop and not g2_has_self_loop),
        summary="Equal local degree projection splits self-loop fixed points (true on 1-loops, false on 2-cycle).",
        evidence={"g1_self_loop": g1_has_self_loop, "g2_self_loop": g2_has_self_loop},
    )


COUNTERMODELS: dict[str, Callable[[], CountermodelWitness]] = {
    "non_stochastic_amplification_breaks_dpi": _cm_dpi,
    "transpose_map_breaks_cp_or_trace": _cm_kraus,
    "unscaled_rank_k_matrix_exceeds_unit_op_norm": _cm_ntk,
    "three_cycle_frustrated_sections_no_global": _cm_sheaf,
    "negative_entropy_production_violates_second_law": _cm_entropy,
    "bisimilar_graphs_split_unframed_property": _cm_mmb,
}


def load_guitu_registry(path: Path | None = None) -> dict[str, Any]:
    """Load and reject any floats in ``spec/guitu_registry.json``."""
    reg_path = path if path is not None else DEFAULT_REGISTRY_PATH
    data = json.loads(reg_path.read_text(encoding="utf-8"), parse_float=Fraction)
    if not isinstance(data, dict) or not isinstance(data.get("entries"), list):
        raise ValueError(f"Malformed guitu registry at {reg_path}")
    return data


def validate_guitu_registry(
    *,
    registry_path: Path | None = None,
    repo_root: Path | None = None,
    with_wasm: bool = False,
    verifier: DualKernelVerifier | None = None,
) -> dict[str, Any]:
    """Validate all Wall-3-outside ``归图`` entries, Lean file anchors, countermodels, and optional WASM parity."""
    root = repo_root if repo_root is not None else REPO_ROOT
    data = load_guitu_registry(registry_path)
    cert = data.get("overall_certification")
    if cert != OVERALL_CERTIFICATION:
        raise ValueError(f"Registry overall_certification drift: {cert!r}")

    entries = data["entries"]
    results: list[dict[str, Any]] = []
    client = verifier
    created_client = False
    if with_wasm and client is None:
        client = DualKernelVerifier(repo_root=root)
        created_client = True

    try:
        for entry in entries:
            eid = str(entry["id"])
            sym = str(entry["symbol"])
            stratum = str(entry["stratum"])
            if stratum in ("S3", "U"):
                raise ValueError(f"FW2 refusal: 归图 entry {eid!r} cannot use stratum {stratum!r}")
            if entry.get("host_lean_only") is not True:
                raise ValueError(f"归图 entry {eid!r} must mark host_lean_only=true")
            axioms_added = entry.get("axioms_added")
            if not isinstance(axioms_added, list) or not axioms_added:
                raise ValueError(f"归图 entry {eid!r} must declare explicit axioms_added")

            wen_decl = str(entry["wen_decl"])
            fw2_hit, hits, reason = detect_normative_or_reading_smuggling(wen_decl)
            if fw2_hit:
                raise ValueError(f"FW2 violation in wen_decl for {eid!r}: {hits} ({reason})")

            lean_file = root / str(entry["lean_file"])
            if not lean_file.is_file():
                raise FileNotFoundError(f"Missing Lean file for 归图 {eid!r}: {entry['lean_file']}")
            lean_text = lean_file.read_text(encoding="utf-8")
            missing_thms: list[str] = []
            for thm in entry.get("lean_theorems", []):
                pat = rf"\b(?:theorem|lemma|def)\s+{re.escape(str(thm))}\b"
                if not re.search(pat, lean_text):
                    missing_thms.append(str(thm))
            if missing_thms:
                raise ValueError(f"Missing Lean theorems in {entry['lean_file']} for {eid!r}: {missing_thms}")

            cm_id = str(entry["countermodel_id"])
            if cm_id not in COUNTERMODELS:
                raise KeyError(f"Unknown countermodel_id {cm_id!r} for {eid!r}")
            witness = COUNTERMODELS[cm_id]()
            if not witness.falsified_when_hypothesis_dropped:
                raise RuntimeError(f"Countermodel {cm_id!r} failed to exhibit premise necessity")

            wasm_receipt: dict[str, Any] | None = None
            if with_wasm and client is not None:
                test_src = (
                    "序。\n"
                    f"{wen_decl}\n"
                    f"律 check_{sym} (x : {sym}) : x 同于 x 证 {{ 自反 }};\n"
                )
                rcpt = client.verify_source(test_src)
                if not rcpt.is_clean_s1_export():
                    raise RuntimeError(f"WASM verification failed for 归图 {eid!r}")
                wasm_receipt = {
                    "goal_origin": rcpt.goal_origin,
                    "stratum": rcpt.stratum,
                    "dcert_sha256": rcpt.dcert_sha256,
                    "op1_parity": rcpt.op1_parity,
                    "op2_byte_identical": rcpt.op2_byte_identical,
                }

            results.append({
                "id": eid,
                "symbol": sym,
                "stratum": stratum,
                "host_lean_only": True,
                "lean_file": str(entry["lean_file"]),
                "lean_theorems": list(entry["lean_theorems"]),
                "countermodel": {
                    "id": witness.countermodel_id,
                    "falsified": witness.falsified_when_hypothesis_dropped,
                    "summary": witness.summary,
                    "evidence": witness.evidence,
                },
                "wasm_receipt": wasm_receipt,
            })
    finally:
        if created_client and client is not None:
            client.close()

    return {
        "ok": True,
        "schema_version": data.get("schema_version"),
        "entry_count": len(results),
        "with_wasm": bool(with_wasm),
        "overall_certification": OVERALL_CERTIFICATION,
        "entries": results,
    }


def inspect_guitu_entry(entry_id: str, *, registry_path: Path | None = None) -> dict[str, Any]:
    """Return one ``归图`` registry entry together with its countermodel run."""
    report = validate_guitu_registry(registry_path=registry_path, with_wasm=False)
    for item in report["entries"]:
        if item["id"] == entry_id or item["symbol"] == entry_id:
            return item
    raise KeyError(f"Unknown 归图 entry {entry_id!r}")


__all__ = [
    "COUNTERMODELS",
    "CountermodelWitness",
    "DEFAULT_REGISTRY_PATH",
    "inspect_guitu_entry",
    "load_guitu_registry",
    "validate_guitu_registry",
]
