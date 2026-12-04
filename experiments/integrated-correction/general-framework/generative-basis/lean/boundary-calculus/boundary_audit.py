#!/usr/bin/env python3
"""Executable compiler/checker boundary audit & catalog verifier (`Row BC1`).

Pure Python 3 standard library (`-B -O`-safe, ZERO `assert` statements, ZERO raw `float`s;
uses exact `int` and `fractions.Fraction`).

Mirrors `BoundaryCalculus.checkBoundaryContract` from `BoundaryCalculusCore.lean` 1-to-1 so
the compiler and checker suite enforces higher-order and cognitive/psychological boundaries
(non-possessive exit, open sensory/correction ports, temporal window, partner-side trust
duality, non-sealing hubris check, anti-wireheading anchor, cross-boundary inflow source,
and Firewall 2 anti-smuggling) rather than reading L1 reserve numbers alone.

Rule 2 boundary: Finite checks and finite logs NEVER certify eternal premise satisfaction
(`OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"`).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"

VALID_LAYERS: frozenset[str] = frozenset({
    "reserve",
    "observation",
    "concern",
    "autonomy",
    "overlap",
    "metaHorizon",
})

VALID_OPS: frozenset[str] = frozenset({
    "widenNonPossessive",
    "annexAssimilate",
    "contractProtect",
    "sealPort",
    "holdMembrane",
    "trustDuality",
    "reopenRepair",
    "releaseHandoff",
    "reanchorLoss",
    "windowedCross",
    "metaNonSeal",
    "acknowledgeInflow",
})

VALID_VERDICTS: frozenset[str] = frozenset({
    "admissible",
    "rejectReserveCone",
    "rejectPossessiveCapture",
    "rejectPortSealed",
    "rejectWindowMissed",
    "rejectPartnerBetrayal",
    "rejectHubrisSealing",
    "rejectServileWirehead",
    "rejectSourceExhausted",
    "rejectFirewall2Smuggling",
})


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"BOUNDARY AUDIT FAILURE: {msg}")


def _to_exact_num(val: Any, name: str) -> int | Fraction:
    if isinstance(val, bool) or not isinstance(val, (int, Fraction, str)):
        raise ValueError(f"Invalid exact numeric field {name}: {val!r}")
    if isinstance(val, str):
        return Fraction(val)
    return val


@dataclass(frozen=True)
class BoundaryCheckQuery:
    floor: int | Fraction
    reserve: int | Fraction
    action_cost: int | Fraction
    audit_cost: int | Fraction
    elapsed: int | Fraction
    window_deadline: int | Fraction
    other_survives_exit: bool
    port_open: bool
    anchor_kept: bool
    non_sealing: bool
    source_sustained: bool
    partner_honors_low_audit: bool
    claims_s1_entails_s3: bool

    @classmethod
    def from_dict(cls, raw: dict[str, Any]) -> "BoundaryCheckQuery":
        bool_keys = (
            "other_survives_exit",
            "port_open",
            "anchor_kept",
            "non_sealing",
            "source_sustained",
            "partner_honors_low_audit",
            "claims_s1_entails_s3",
        )
        for bk in bool_keys:
            require(isinstance(raw.get(bk), bool), f"Expected bool for {bk}")
        action_raw = raw["action_draw"] if "action_draw" in raw else raw.get("action_cost")
        audit_raw = raw["audit_draw"] if "audit_draw" in raw else raw.get("audit_cost")
        return cls(
            floor=_to_exact_num(raw.get("floor"), "floor"),
            reserve=_to_exact_num(raw.get("reserve"), "reserve"),
            action_cost=_to_exact_num(action_raw, "action_draw"),
            audit_cost=_to_exact_num(audit_raw, "audit_draw"),
            elapsed=_to_exact_num(raw.get("elapsed"), "elapsed"),
            window_deadline=_to_exact_num(raw.get("window_deadline"), "window_deadline"),
            other_survives_exit=raw["other_survives_exit"],
            port_open=raw["port_open"],
            anchor_kept=raw["anchor_kept"],
            non_sealing=raw["non_sealing"],
            source_sustained=raw["source_sustained"],
            partner_honors_low_audit=raw["partner_honors_low_audit"],
            claims_s1_entails_s3=raw["claims_s1_entails_s3"],
        )


def load_boundary_catalog(catalog_path: Path | None = None) -> dict[str, Any]:
    """Load the 6-Layer x 12-Operator x 65-Word boundary catalog with exact Fractions."""
    cat_p = catalog_path or (HERE / "boundary-calculus-catalog.json")
    return _load_json_exact(cat_p)


def index_boundary_words(catalog_path: Path | None = None) -> dict[str, dict[str, Any]]:
    """Build a normalized lookup index from every ZH/EN boundary term to its catalog record."""
    cat = load_boundary_catalog(catalog_path)
    out: dict[str, dict[str, Any]] = {}
    for entry in cat.get("words", []):
        terms: list[str] = []
        for field in (entry.get("zh", ""), entry.get("en", "")):
            for chunk in field.split("/"):
                clean = chunk.strip()
                if "(" in clean:
                    clean = clean.split("(", 1)[0].strip()
                if "（" in clean:
                    clean = clean.split("（", 1)[0].strip()
                if clean:
                    terms.append(clean)
        for t in terms:
            out[t.lower()] = dict(entry)
            out[t] = dict(entry)
    return out


def check_boundary_contract(q: BoundaryCheckQuery) -> str:
    """1-to-1 executable mirror of Lean `BoundaryCalculus.checkBoundaryContract`."""
    if q.claims_s1_entails_s3:
        return "rejectFirewall2Smuggling"
    if not (q.floor + q.action_cost + q.audit_cost <= q.reserve):
        return "rejectReserveCone"
    if not (q.elapsed < q.window_deadline):
        return "rejectWindowMissed"
    if not q.other_survives_exit:
        return "rejectPossessiveCapture"
    if not q.port_open:
        return "rejectPortSealed"
    if not q.partner_honors_low_audit:
        return "rejectPartnerBetrayal"
    if not q.non_sealing:
        return "rejectHubrisSealing"
    if not q.anchor_kept:
        return "rejectServileWirehead"
    if not q.source_sustained:
        return "rejectSourceExhausted"
    return "admissible"


def audit_query(raw: dict[str, Any]) -> dict[str, Any]:
    q = BoundaryCheckQuery.from_dict(raw)
    verdict = check_boundary_contract(q)
    reserve_only_ok = (q.floor + q.action_cost + q.audit_cost <= q.reserve)
    return {
        "verdict": verdict,
        "admissible": verdict == "admissible",
        "reserve_only_ok": reserve_only_ok,
        "higher_order_blind_spot_caught": reserve_only_ok and verdict != "admissible",
        "overall_certification": OVERALL_CERTIFICATION,
    }


def _load_json_exact(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"), parse_float=Fraction)


def verify_catalog(
    catalog_path: Path | None = None,
    receipt_path: Path | None = None,
) -> dict[str, Any]:
    cat_p = catalog_path or (HERE / "boundary-calculus-catalog.json")
    rec_p = receipt_path or (HERE / "boundary-calculus-verification.json")
    require(cat_p.exists(), f"Missing catalog {cat_p}")
    require(rec_p.exists(), f"Missing receipt {rec_p}")

    cat = _load_json_exact(cat_p)
    rec = _load_json_exact(rec_p)

    require(rec.get("status") == "passed", "BoundaryCalculus receipt status != passed")
    require(rec.get("authored_axioms") == [], "BoundaryCalculus receipt authored_axioms != []")
    mod = rec.get("modules", {}).get("BoundaryCalculusCore", {})
    bc_theorems = mod.get("authored_theorems", {})
    bc_defs = mod.get("authored_defs", {})
    bc_all = set(bc_theorems.keys()) | set(bc_defs.keys())

    layers = cat.get("layers", [])
    operators = cat.get("operators", [])
    words = cat.get("words", [])
    gaps = cat.get("gaps_closed", [])

    layer_ids = {item["id"] for item in layers}
    require(layer_ids == VALID_LAYERS, f"Layer mismatch: {layer_ids ^ VALID_LAYERS}")

    op_ids = {item["id"] for item in operators}
    require(op_ids == VALID_OPS, f"Operator mismatch: {op_ids ^ VALID_OPS}")

    for op in operators:
        require(op.get("primary_layer") in VALID_LAYERS, f"Bad primary_layer in {op}")
        anchor = op.get("lean_anchor", "")
        require(anchor in bc_all, f"Operator anchor {anchor!r} missing from BoundaryCalculusCore receipt")

    require(len(words) >= 60, f"Expected at least 60 mapped words, found {len(words)}")
    seen_word_ids: set[str] = set()
    covered_ops: set[str] = set()
    covered_layers: set[str] = set()

    # Load core source for verifying anchors that live in BoundaryCalculusCore or upstream modules
    core_text = (HERE / "BoundaryCalculusCore.lean").read_text(encoding="utf-8")

    for w in words:
        wid = w.get("id", "")
        require(bool(wid) and wid not in seen_word_ids, f"Duplicate or empty word id {wid!r}")
        seen_word_ids.add(wid)
        require(bool(w.get("zh")) and bool(w.get("en")), f"Missing zh/en on word {wid}")
        require(w.get("layer") in VALID_LAYERS, f"Invalid layer on {wid}: {w.get('layer')!r}")
        require(w.get("op") in VALID_OPS, f"Invalid op on {wid}: {w.get('op')!r}")
        require(w.get("polarity") in ("live", "locked", "mixed"), f"Invalid polarity on {wid}")
        require(w.get("compiler_verdict") in VALID_VERDICTS, f"Invalid verdict on {wid}: {w.get('compiler_verdict')!r}")
        require(isinstance(w.get("stratum3_choice"), bool), f"Missing stratum3_choice bool on {wid}")

        anchor = w.get("lean_anchor", "")
        require(bool(anchor), f"Missing lean_anchor on {wid}")
        if anchor.startswith("BoundaryCalculus."):
            require(anchor in bc_all, f"Word {wid} anchor {anchor!r} missing from BoundaryCalculusCore receipt")
        else:
            # Verify upstream anchor is explicitly named in BoundaryCalculusCore.lean or its upstream L1 module
            short_name = anchor.split(".")[-1]
            require(
                short_name in core_text or _upstream_anchor_exists(short_name),
                f"Word {wid} upstream anchor {anchor!r} not found in L1 modules",
            )

        covered_ops.add(w["op"])
        covered_layers.add(w["layer"])

    require(covered_ops == VALID_OPS, f"Uncovered operators in word map: {VALID_OPS - covered_ops}")
    require(covered_layers == VALID_LAYERS, f"Uncovered layers in word map: {VALID_LAYERS - covered_layers}")
    require(len(gaps) == 5, f"Expected 5 mutual-completion gaps closed, found {len(gaps)}")
    for g in gaps:
        require(g.get("lean_theorem") in bc_all, f"Gap theorem {g.get('lean_theorem')!r} missing from receipt")

    return {
        "status": "passed",
        "overall_certification": OVERALL_CERTIFICATION,
        "layers": len(layers),
        "operators": len(operators),
        "words": len(words),
        "gaps_closed": len(gaps),
        "verdict_codes_defined": len(VALID_VERDICTS),
        "authored_axioms": rec.get("authored_axioms"),
    }


def _upstream_anchor_exists(short_name: str) -> bool:
    candidates = (
        LEAN_ROOT / "affective-attractors" / "AffectiveAttractorsCore.lean",
        LEAN_ROOT / "cognitive-attractors" / "CognitiveAttractorsCore.lean",
        LEAN_ROOT / "overlapping-boundaries" / "OverlappingBoundaries" / "StoppingConflictCore.lean",
        LEAN_ROOT / "generative-viability" / "GenerativeViability" / "NonPossessiveSupport.lean",
        LEAN_ROOT / "open-ontology" / "OpenOntology" / "Core.lean",
        LEAN_ROOT / "concern-emergence" / "OpenConcern" / "Core.lean",
        LEAN_ROOT / "becoming" / "Becoming" / "Kernel" / "Modal.lean",
        LEAN_ROOT / "becoming" / "Becoming" / "PremiseRecognition.lean",
    )
    for p in candidates:
        if p.exists() and short_name in p.read_text(encoding="utf-8"):
            return True
    return False


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify-catalog", action="store_true", help="Verify catalog against Lean receipt and upstream L1 sources")
    ap.add_argument("--check-query", type=str, help="JSON string representing a BoundaryCheckQuery")
    args = ap.parse_args()

    if args.verify_catalog:
        res = verify_catalog()
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0
    if args.check_query:
        raw = json.loads(args.check_query, parse_float=Fraction)
        res = audit_query(raw)
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0
    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
